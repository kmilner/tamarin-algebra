// Native regression checks. See README.md in this directory.
use tamarin_algebra_sys::*;

fn main() {
    assert!(PROOFS_CHECKED);
    println!("{LEAN_SOURCE}");
    let words = WholeWordSlice::new;
    let free = words(&[0, 0, 0]);
    let table = [words(&[2, 16])];
    let rule = words(&[0, 1]);
    let mut watch = InterruptWatch {
        cancel: std::ptr::null(),
        budget: 0,
        asked: 0,
        stopped: 0,
    };
    // SAFETY: one thread, initialized once, all borrowed arrays live through
    // their calls. Each non-null handle is read before its single release.
    unsafe {
        assert_eq!(tamarin_lean_initialize(), 0);
        tamarin_lean_thread_initialize();
        for first in [17, 18] {
            let row = [2, first];
            let extra = [words(&row), words(&[2, 16])];
            for (operation, expected) in [
                (
                    tamarin_lean_theory_path_reduce
                        as unsafe extern "C" fn(_, _, _, _, _, _, _, _, _, _, _) -> _,
                    vec![vec![0]],
                ),
                (tamarin_lean_theory_reduce, vec![vec![0]]),
            ] {
                let result = operation(
                    0,
                    free,
                    0,
                    table.as_ptr(),
                    1,
                    rule,
                    extra.as_ptr(),
                    2,
                    1,
                    8,
                    &mut watch,
                );
                assert_eq!(watch.stopped, 0);
                assert!(!result.is_null());
                assert_eq!(tamarin_lean_match_count(result), 1);
                assert_eq!(tamarin_lean_match_rows(result, 0), expected.len());
                for (index, value) in expected.iter().enumerate() {
                    let mut buf = [0; 3];
                    let mut size = 0;
                    assert_eq!(tamarin_lean_match_row_size(result, 0, index), value.len());
                    assert_eq!(
                        tamarin_lean_match_row(
                            result,
                            0,
                            index,
                            buf.as_mut_ptr(),
                            buf.len(),
                            &mut size
                        ),
                        0
                    );
                    assert_eq!(&buf[..size], value);
                }
                tamarin_lean_match_release(result);
            }
        }

        let empty = words(&[]);
        let no_rows = std::ptr::null();
        // All five-bit signatures, plus an unknown flag. Pairing requires DH.
        for flags in 0..=32 {
            let valid = flags < 32 && (flags & 4 == 0 || flags & 1 != 0);
            let verdict = tamarin_lean_theory_certify(flags, empty, 0, no_rows, 0, empty, 0);
            assert_eq!(verdict, u8::from(valid), "flags {flags}");
        }
        let fork = [words(&[2, 16]), words(&[2, 17]), words(&[2, 18])];
        let rules = words(&[0, 1, 0, 2]);
        assert_eq!(
            tamarin_lean_theory_certify(0, free, 0, fork.as_ptr(), 3, rules, 100),
            0
        );
        assert_eq!(
            tamarin_lean_theory_refute(0, free, 0, fork.as_ptr(), 3, rules, 10),
            1
        );

        // Exhaust a one-poll allowance on a nontrivial query. Reuse the
        // same watch on the empty conjunction to check the per-call reset.
        let sums = [
            words(&[0, 0, 1]),
            words(&[0, 1, 1]),
            words(&[4, 1, 0, 1]),
            words(&[0, 2, 2]),
            words(&[0, 3, 2]),
            words(&[4, 1, 3, 4]),
        ];
        watch.budget = 1;
        let spent = tamarin_lean_theory_unify(
            2,
            empty,
            0,
            sums.as_ptr(),
            sums.len(),
            words(&[2, 5]),
            &mut watch,
        );
        assert!(spent.is_null());
        assert_eq!((watch.stopped, watch.asked), (2, 2));
        watch.budget = 0;
        let result = tamarin_lean_theory_unify(0, empty, 0, no_rows, 0, empty, &mut watch);
        assert!(!result.is_null());
        assert_eq!(watch.stopped, 0);
        assert_eq!(tamarin_lean_match_rows(result, 0), 2);
        assert_eq!(tamarin_lean_match_row_size(result, 0, 1), 0);
        assert_eq!(tamarin_lean_match_row_size(result, 0, 2), usize::MAX);
        let mut size = 1;
        assert_eq!(
            tamarin_lean_match_row(result, 0, 1, &mut 0, 1, &mut size),
            0
        );
        assert_eq!(size, 0);
        tamarin_lean_match_release(result);

        // Compare both existential solvers with finite bag arithmetic.
        let mut count = 0;
        let dump = std::env::args().any(|arg| arg == "--bags");
        for x in 0..=3u64 {
            for y in 0..=3u64 {
                for fixed in 0..=2u64 {
                    if x + y + fixed == 0 {
                        continue;
                    }
                    for a in 0..=5u64 {
                        for b in 0..=5 - a {
                            if a + b == 0 {
                                continue;
                            }
                            // Variables 0 and 1, constants A and B, user AC symbol 16.
                            let mut rows =
                                vec![vec![0, 0, 2], vec![0, 1, 2], vec![2, 16], vec![2, 17]];
                            let lhs = product(&mut rows, [x, y, fixed, 0]);
                            let rhs = product(&mut rows, [0, 0, a, b]);
                            let roots = [lhs, rhs];
                            let nodes: Vec<_> = rows.iter().map(|row| words(row)).collect();
                            let expected = if possible(x, y, fixed, a, b) { 1 } else { 2 };
                            let matched = tamarin_lean_theory_match_exists(
                                0,
                                free,
                                1,
                                nodes.as_ptr(),
                                nodes.len(),
                                words(&roots),
                                words(&[0, 1]),
                            );
                            let unified = tamarin_lean_theory_unify_exists(
                                0,
                                free,
                                1,
                                nodes.as_ptr(),
                                nodes.len(),
                                words(&roots),
                                &mut watch,
                            );
                            assert_eq!(
                                (matched, unified),
                                (expected, expected),
                                "X^{x} Y^{y} A^{fixed} = A^{a} B^{b}"
                            );
                            if dump {
                                println!("bag {x} {y} {fixed} {a} {b} {matched} {unified}");
                            }
                            count += 1;
                        }
                    }
                }
            }
        }
        assert_eq!(count, 940);
        println!("{count} bag equations checked against both solvers");

        // Fixed before the call. This does not exercise concurrent writes.
        let cancel = std::sync::atomic::AtomicU8::new(1);
        watch.cancel = cancel.as_ptr();
        assert!(tamarin_lean_theory_unify(0, empty, 0, no_rows, 0, empty, &mut watch).is_null());
        assert_eq!(watch.stopped, 1);
        assert_eq!(
            tamarin_lean_theory_unify_exists(0, empty, 0, no_rows, 0, empty, &mut watch),
            4
        );
        assert_eq!(watch.stopped, 1);
        tamarin_lean_thread_finalize();
    }
}

// Build a binary product, allowing a single leaf but no unit.
fn product(rows: &mut Vec<Vec<u64>>, counts: [u64; 4]) -> u64 {
    counts
        .into_iter()
        .enumerate()
        .flat_map(|(i, n)| std::iter::repeat_n(i as u64, n as usize))
        .reduce(|lhs, rhs| {
            rows.push(vec![4, 16, lhs, rhs]);
            rows.len() as u64 - 1
        })
        .unwrap()
}

// Each occurring variable can only contribute a nonempty subbag of the
// ground RHS. Enumerate two images even when one is unused.
fn possible(x: u64, y: u64, fixed: u64, a: u64, b: u64) -> bool {
    let bags = (0..=a)
        .flat_map(|i| (0..=b).map(move |j| (i, j)))
        .filter(|&(i, j)| i + j > 0)
        .collect::<Vec<_>>();
    bags.iter().any(|&(i, j)| {
        bags.iter()
            .any(|&(k, l)| fixed + x * i + y * k == a && x * j + y * l == b)
    })
}
