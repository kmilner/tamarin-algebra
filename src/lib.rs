//! Native linkage for the Lean solver. The Tamarin adapter owns initialization
//! and interprets the numeric ABI.
//!
//! Every declaration of the C bridge (`native/lean_unification.c`) is
//! generated from its definition there by `build.rs`: the functions named
//! `tamarin_lean_*` and the structs they exchange. A caller that declares one
//! by hand could disagree with the definition without any diagnostic, so the
//! Rust backend imports them from this crate only. The build also compiles the
//! bridge against the declarations that Lean generated for its exports, so the
//! chain from a Rust call to the Lean function is checked at both joints.
//!
//! # Safety
//! `tamarin_lean_initialize` is called exactly once per process before any
//! other function, and `tamarin_lean_thread_initialize` once on each thread
//! before it uses Lean; `tamarin_lean_thread_finalize` after that thread
//! released its last Lean object. Every pointer and slice must be readable
//! (or writable, for an output) for the supplied number of elements during
//! the call. A non-null returned `*mut c_void` is an owned Lean object that
//! the row readers borrow. Release it exactly once with `tamarin_lean_match_release`.
//! Never pass null to a row reader or to the release function.
//!
//! Each watched call needs exclusive access to a live [`InterruptWatch`].
//! Its `cancel` can be null. For cross-thread cancellation, set it to
//! [`std::sync::atomic::AtomicU8::as_ptr`] on a flag that outlives the call.
//! Request cancellation with `flag.store(1, Ordering::Relaxed)` and keep the
//! flag set until the call returns. The bridge uses relaxed atomic loads
//! and observes cancellation only at polls. A zero budget permits unlimited
//! polls. Each call resets `asked` and `stopped`. An interrupted call returns
//! null (or status 4 for `tamarin_lean_theory_unify_exists`), with `stopped`
//! equal to 1 for cancellation or 2 for budget exhaustion.
//!
//! # Semantic preconditions
//! For variants and unique reduction, retain a successful certificate for
//! the exact table passed to the call or supply the theorem's canonicality
//! premise separately. A successful wire variant check alone cannot prove it.
//! Matching permissions apply to numeric IDs across sorts. Use distinct IDs
//! for variables with different permissions. Freshen each answer against the
//! caller's live variables, sharing its renaming across bindings and values.
//!
//! # Reading replies
//! [`tamarin_lean_match_rows`] and [`tamarin_lean_match_row_size`] return
//! `usize::MAX` for an invalid index. [`tamarin_lean_match_row`] returns 0
//! on success, including empty separator rows, and 255 for invalid indices
//! or insufficient capacity. The length output is required even for an
//! empty row. With zero capacity the output buffer may be null.
//!
//! For [`tamarin_lean_theory_unify`], a lone `[1]` row means no solutions.
//! A `[0]` row indicates malformed input or a fresh identifier overflow.
//! [`tamarin_lean_theory_maude_variants`] reports a failed search or check
//! with a two-word `[3, reason]` row. The reason is advisory.

include!(concat!(env!("OUT_DIR"), "/bridge.rs"));

// What this build of the runtime checked, and of which Lean source
// (`build.rs`, `source_identity`).
include!(concat!(env!("OUT_DIR"), "/provenance.rs"));

impl WholeWordSlice {
    /// The slice must outlive every call that receives this value.
    pub fn new(words: &[u64]) -> Self {
        Self {
            data: words.as_ptr(),
            size: words.len(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_build_records_its_lean_source() {
        // One word: the source, then what chose the toolchain, if anything
        // other than the pinned toolchain under the default Lake.
        assert!(!LEAN_SOURCE.contains(char::is_whitespace), "{LEAN_SOURCE}");
        let mut parts = LEAN_SOURCE.split('+');
        let source = parts.next().unwrap();
        for part in parts {
            assert!(
                part.starts_with("toolchain:") || part.starts_with("lake:"),
                "{LEAN_SOURCE}"
            );
        }
        let (kind, rest) = source.split_once(':').unwrap();
        let hex = match kind {
            "git" => rest.strip_suffix("-dirty").unwrap_or(rest),
            "sha256" => rest,
            _ => panic!("{LEAN_SOURCE}"),
        };
        assert!(
            matches!(hex.len(), 40 | 64) && hex.bytes().all(|b| b.is_ascii_hexdigit()),
            "{LEAN_SOURCE}"
        );
    }

    #[test]
    fn cargo_links_the_lean_solver() {
        use std::ptr::{null, null_mut};
        use std::sync::atomic::{AtomicU8, Ordering};

        let none = WholeWordSlice::new(&[]);
        let flag = AtomicU8::new(0);
        let mut watch = InterruptWatch {
            cancel: flag.as_ptr(),
            budget: 0,
            asked: 0,
            stopped: 0,
        };
        // SAFETY: this test owns the process's only initialization. The
        // slices stay live across the call and the worker releases no
        // objects later.
        unsafe {
            assert_eq!(tamarin_lean_initialize(), 0);
            tamarin_lean_thread_initialize();
            // The table of the Diffie-Hellman builtin alone (flag 1) is
            // certified whatever the fuel (`theoryCertify_builtin`): 1 is
            // `CertifyVerdict.accepted`.
            let status = tamarin_lean_theory_certify(1, none, 0, null(), 0, none, 0);
            assert_eq!(status, 1);

            // Exercise both interruption conventions and reuse the same watch.
            flag.store(1, Ordering::Relaxed);
            let unify = |watch: &mut InterruptWatch| {
                tamarin_lean_theory_unify(0, none, 0, null(), 0, none, watch)
            };
            assert!(unify(&mut watch).is_null());
            assert_eq!((watch.asked, watch.stopped), (1, 1));
            assert_eq!(
                tamarin_lean_theory_unify_exists(0, none, 0, null(), 0, none, &mut watch),
                4
            );
            assert_eq!((watch.asked, watch.stopped), (1, 1));
            flag.store(0, Ordering::Relaxed);

            // The empty conjunction has one answer with no bindings.
            let reply = unify(&mut watch);
            assert!(!reply.is_null());
            assert_eq!(watch.stopped, 0);
            assert_eq!(tamarin_lean_match_count(reply), 1);
            assert_eq!(tamarin_lean_match_rows(reply, 0), 2);
            assert_eq!(tamarin_lean_match_rows(reply, 1), usize::MAX);
            assert_eq!(tamarin_lean_match_row_size(reply, 0, 0), 1);
            assert_eq!(tamarin_lean_match_row_size(reply, 0, 1), 0);
            assert_eq!(tamarin_lean_match_row_size(reply, 0, 2), usize::MAX);
            let mut len = usize::MAX;
            let mut word = 0;
            assert_eq!(
                tamarin_lean_match_row(reply, 0, 0, &mut word, 1, &mut len),
                0
            );
            assert_eq!((word, len), (1, 1));
            for (row, status) in [(1, 0), (0, 255), (2, 255)] {
                len = usize::MAX;
                assert_eq!(
                    tamarin_lean_match_row(reply, 0, row, null_mut(), 0, &mut len),
                    status
                );
                assert_eq!(len, 0);
            }
            tamarin_lean_match_release(reply);

            // A budget of one allows entry, then stops the AC search at its
            // first internal poll. The query comes from Tests/TheoryUnifyChecked.
            let sums = [
                WholeWordSlice::new(&[0, 0, 1]),
                WholeWordSlice::new(&[0, 1, 1]),
                WholeWordSlice::new(&[4, 1, 0, 1]),
                WholeWordSlice::new(&[0, 2, 2]),
                WholeWordSlice::new(&[0, 3, 2]),
                WholeWordSlice::new(&[4, 1, 3, 4]),
            ];
            watch.cancel = null();
            watch.budget = 1;
            let reply = tamarin_lean_theory_unify(
                2,
                none,
                0,
                sums.as_ptr(),
                sums.len(),
                WholeWordSlice::new(&[2, 5]),
                &mut watch,
            );
            assert!(reply.is_null());
            assert_eq!((watch.asked, watch.stopped), (2, 2));

            // Race a cancellation request against a real search. Either the
            // search finishes before a poll sees the request or the bridge
            // discards its reply. After join the next call must observe it.
            watch.budget = 0;
            watch.cancel = flag.as_ptr();
            let start = std::sync::Barrier::new(2);
            std::thread::scope(|scope| {
                scope.spawn(|| {
                    start.wait();
                    flag.store(1, Ordering::Relaxed);
                });
                start.wait();
                let reply = tamarin_lean_theory_unify(
                    2,
                    none,
                    0,
                    sums.as_ptr(),
                    sums.len(),
                    WholeWordSlice::new(&[2, 5]),
                    &mut watch,
                );
                if reply.is_null() {
                    assert_eq!(watch.stopped, 1);
                } else {
                    assert_eq!(watch.stopped, 0);
                    tamarin_lean_match_release(reply);
                }
            });
            assert!(unify(&mut watch).is_null());
            assert_eq!(watch.stopped, 1);
            watch.cancel = null();

            // No fuel to enumerate variants, even with an empty rule table.
            watch.budget = 0;
            let reply = tamarin_lean_theory_maude_variants(
                0,
                none,
                0,
                null(),
                0,
                none,
                null(),
                0,
                none,
                null(),
                0,
                0,
                null(),
                0,
                none,
                &mut watch,
            );
            assert!(!reply.is_null());
            let mut refusal = [0; 2];
            assert_eq!(
                tamarin_lean_match_row(reply, 0, 0, refusal.as_mut_ptr(), refusal.len(), &mut len),
                0
            );
            assert_eq!((len, refusal), (2, [3, 1]));
            tamarin_lean_match_release(reply);
            tamarin_lean_thread_finalize();
        }
    }
}
