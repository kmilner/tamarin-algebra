# tamarin-algebra

Lean specifications, executable solvers and proofs for Tamarin’s equational operations. The Cargo package `tamarin-algebra-sys` builds the solver from source and links it into the Rust prover through a numeric C ABI. The Tamarin-specific term conversion lives in `tamarin-term`.

## Build and verify

Native builds currently support x86_64 GNU/Linux. Install Rust, elan, a C toolchain and GNU binutils. Lake uses the toolchain pinned in `lean/lean-toolchain`.

```sh
cargo test --locked
cd lean
lake build TamarinCI TamarinRuntime TamarinProposers
lake env leanchecker --fresh TamarinCI
lake env lean --run Tests/ExportAudit.lean --sources . --unpinned TamarinProposers
```

`cargo build` elaborates the proof root and runs the export audit before it links the runtime, so a runtime whose contract exports lack their theorems, or with an export the manifest lists neither as contract nor as proposer, does not link. Set `TAMARIN_ALGEBRA_SKIP_PROOFS=1` to build only the runtime while experimenting; Cargo then warns that the proofs were not checked, but only for a path dependency. The build records what it checked, for every consumer: the constants `PROOFS_CHECKED` and `LEAN_SOURCE` of `tamarin-algebra-sys`, and the Cargo metadata `DEP_TAMARIN_ALGEBRA_PROOFS_CHECKED` and `DEP_TAMARIN_ALGEBRA_SOURCE`. `LEAN_SOURCE` is `git:<commit>` when the crate directory is the top of a Git work tree, as a Cargo Git checkout and a patched checkout or work tree are, with `-dirty` when a tracked file of the crate differs from that commit or an untracked file lies where the build sees it (in the entries of `lean/` the build links for Lake, in `native/` or in `src/`; untracked files elsewhere are left out, among them the `.cargo-ok` Cargo writes into every Git checkout). Without Git data it is `sha256:<hex>`, the SHA-256 of `ExportManifest.txt`, `SpecManifest.txt`, `BehaviourManifest.txt`, `TamarinCI.lean` and `TamarinRuntime.lean` of `lean/`, concatenated in that order. Then `+toolchain:<name>` follows where the Lean toolchain that built it (the directory `lean --print-prefix` names) is not the elan toolchain `lean/lean-toolchain` pins, which an elan override, `ELAN_TOOLCHAIN`, a linked or a system toolchain gives, and `+lake:<path>` where `TAMARIN_LAKE` chose the Lake binary. tamarin-rs prints both on the last line of `--version`, reads anything after the commit as another source than the pinned revision, and refuses in its backend gate a build without checked proofs or of another source. The kernel replay (`leanchecker --fresh`, about four minutes) runs in CI only.

Cargo consumers can pin this repository with a Git dependency. For local solver development, a Cargo patch can select a sibling checkout. The consumer’s lockfile records the selected source.

```sh
# From the tamarin-rs root, with tamarin-algebra checked out alongside it
cargo --config 'patch."https://github.com/kmilner/tamarin-algebra.git".tamarin-algebra-sys.path="../tamarin-algebra"' test -p tamarin-term --features lean-unification --test native_backend
```

The `lean-spec` job checks the fourteen contract exports against their contracts, requires every other export to be a listed proposer that no contract statement mentions, replays the whole environment in the kernel, audits the compiled modules from outside and exercises mutations of the proof gate. [Solver contracts and coverage](lean/README.md) · [Cargo build](build.rs) · [Review rules](.github/CODEOWNERS)

The import preserves the Lean and C source history from `kmilner/tamarin-rs` through commit `774b0c3`. The source repository’s MIT notice is in [LICENSE](LICENSE). The native Cargo package carries the original Rust package’s GPL-3.0 designation, with the license text in [COPYING](COPYING).
