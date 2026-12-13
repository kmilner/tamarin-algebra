//! Cross-repository regression tests for the second review. Run in the
//! repaired consumer as described in SECOND_REVIEW.md.
use tamarin_term::{
    algebra_backend::AlgebraBackend::{Native, ProvedOnly},
    algebra_session::AlgebraSession,
    function_symbols::{AcSym, pair_sym},
    lterm::{LNTerm, LSort, LVar, pub_term},
    maude_sig::{mset_maude_sig, pair_maude_sig},
    rewriting::Equal,
    subst_vfresh::LNSubstVFresh,
    term::{Term, f_app_ac, f_app_no_eq},
    vterm::Lit,
};
use tamarin_theory::tools::equation_store::EquationStore;

fn var(v: LVar) -> LNTerm {
    Term::Lit(Lit::Var(v))
}
#[test]
fn coverage() {
    let [x, y, z] = [1, 2, 3].map(|i| LVar::new("x", LSort::Msg, i));
    let a = pub_term("a");
    let h =
        AlgebraSession::start_with_backend("/nonexistent", mset_maude_sig(), ProvedOnly).unwrap();
    let eq = Equal {
        lhs: f_app_ac(AcSym::Union, vec![var(x), var(y)]),
        rhs: f_app_ac(AcSym::Union, vec![var(z), a.clone()]),
    };
    let mut family: Vec<_> = h
        .unify(&[eq])
        .unwrap()
        .into_iter()
        .map(LNSubstVFresh::from_list)
        .collect();
    assert_eq!(family.len(), 4);
    for extra in [false, true] {
        if extra {
            family.push(LNSubstVFresh::from_list(vec![
                (x, a.clone()),
                (y, a.clone()),
                (z, a.clone()),
            ]));
        }
        let mut s = EquationStore::empty();
        let id = s.add_disj(family.clone());
        let s = s.remove_permutations(&h, id, &x, &y, None).unwrap();
        let kept = &s.conj[0].substs;
        assert_eq!(kept.len(), 2 + usize::from(extra));
        let general = kept
            .iter()
            .any(|arm| matches!(arm.image_of(&z), Some(Term::Lit(Lit::Var(_)))));
        assert!(general);
        assert_eq!(kept.iter().any(|arm| arm.image_of(&z) == Some(&a)), extra);
        println!("extra {extra} kept {kept:?}");
    }
}
#[test]
fn kinds() {
    for b in [Native, ProvedOnly] {
        let h = AlgebraSession::start_with_backend("/nonexistent", pair_maude_sig(), b).unwrap();
        let eq = Equal {
            lhs: var(LVar::new("x", LSort::Msg, 1)),
            rhs: f_app_no_eq(
                pair_sym(),
                vec![var(LVar::new("i", LSort::Node, 2)), pub_term("a")],
            ),
        };
        let answers = h.unify(&[eq]).unwrap();
        assert!(answers.is_empty(), "{b:?} {answers:?}");
        println!("{b:?} {answers:?}");
    }
}
