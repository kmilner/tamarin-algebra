// Run with rustc --edition 2024 --test audit/provenance.rs.
include!("../build.rs");

#[test]
fn distribution_and_toolchain_identity() {
    use std::fs::{create_dir_all, write};
    let root = std::env::temp_dir().join(format!("algebra-provenance-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    for dir in ["lean/TamarinAlgebra", "lean/Tests", "src", "native"] {
        create_dir_all(root.join(dir)).unwrap();
    }
    for name in LEAN_ENTRIES {
        let path = root.join("lean").join(name);
        if !path.is_dir() {
            write(path, name).unwrap();
        }
    }
    for name in [
        "Cargo.toml",
        "build.rs",
        "src/lib.rs",
        "native/lean_unification.c",
        "lean/TamarinAlgebra/Implementation.lean",
    ] {
        write(root.join(name), "initial").unwrap();
    }
    let original = source_digest(&root);
    for name in [
        "src/lib.rs",
        "native/lean_unification.c",
        "lean/TamarinAlgebra/Implementation.lean",
    ] {
        write(root.join(name), "modified").unwrap();
        assert_ne!(original, source_digest(&root), "{name}");
        write(root.join(name), "initial").unwrap();
        assert_eq!(original, source_digest(&root));
    }
    let expected = root.join("toolchains/lean-toolchain");
    let other = root.join("elsewhere/lean-toolchain");
    create_dir_all(&expected).unwrap();
    create_dir_all(&other).unwrap();
    assert_eq!(toolchain_identity(&root, &expected, Some(&root), None), "");
    assert_eq!(
        toolchain_identity(&root, &other, Some(&root), None),
        "+toolchain:lean-toolchain"
    );
    std::fs::remove_dir_all(root).unwrap();
}
