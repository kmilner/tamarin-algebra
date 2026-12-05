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
//! the call. A returned `*mut c_void` is an owned Lean object that the row
//! readers borrow and `tamarin_lean_match_release` releases.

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
        let none = WholeWordSlice::new(&[]);
        // SAFETY: this test owns the process's only initialization. The
        // slices stay live across the call and the worker releases no
        // objects later.
        unsafe {
            assert_eq!(tamarin_lean_initialize(), 0);
            tamarin_lean_thread_initialize();
            // The table of the Diffie-Hellman builtin alone (flag 1) is
            // certified whatever the fuel (`theoryCertify_builtin`): 1 is
            // `CertifyVerdict.accepted`.
            let status = tamarin_lean_theory_certify(1, none, 0, std::ptr::null(), 0, none, 0);
            tamarin_lean_thread_finalize();
            assert_eq!(status, 1);
        }
    }
}
