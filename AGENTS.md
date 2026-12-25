# AGENTS.md

Certimesh checks triangle and tetrahedral meshes with exact arithmetic. The checker in `lean/` is written in Lean 4 and proved correct. `rust/` is a faster version for the command line, C, Python and Blender, and must give the same output. The folders are listed in [README.md](README.md#layout).

## Commands

Run these from the repository root.

| Purpose | Command |
|---|---|
| Set up a clone (Git hook, Rust dependencies) | `mise run setup` |
| Check Rust, as CI does | `scripts/check_rust.sh` |
| Check everything: proofs, both checkers, comparison tests, C, Python, Blender | `scripts/check_all.sh` |
| Fetch compiled Mathlib, before the first Lean build and after a Mathlib update | `(cd lean && lake exe cache get)` |
| Build the proofs | `(cd lean && lake build)` |
| Build the Lean program | `(cd lean && lake build certimesh)` |
| Check the meshes in `tests/` with the built Lean program | `python3 scripts/run_tests.py` (add `--rust` for the Rust one) |
| Compare the two built programs on 2000 random files | `python3 scripts/difftest.py 2000` |

- CI runs only `scripts/check_rust.sh` and a secret scan. A green CI says nothing about the proofs, the Lean program, or the C, Python and Blender tests.
- If `lake` is not found, run `export PATH="$HOME/.elan/bin:$PATH"`. `check_all.sh` does this itself.

## Rules

- Lean and Rust give the same bytes for the same file: JSON, text, error messages and exit code. Change both in one commit. The only exception is the operating system's message when a file cannot be opened.
- `lean/Certimesh/Spec/` defines what each check means, and no proof can show that the definition is the right one. When a proof does not go through, fix the checker or the proof, not the definition. An intended change of meaning also goes into `docs/checks.md` and `docs/proofs.md`.
- Do not use `sorry`, `admit`, `axiom` or `native_decide`. `check_all.sh` fails on the first three, even in a comment. It prints the axioms behind the main theorems without checking them, so read that list: only `propext`, `Classical.choice` and `Quot.sound` may appear.
- The Lean program links neither Mathlib nor the Lean compiler; with them it grows from about 4 MB to 94 MB. So `Check/`, `Parse/`, `Main.lean` and the `Mesh`, `Volume`, `Output` and `TetMesh` files of `Spec/` import no Mathlib, and `Main.lean` prints JSON itself instead of using `Lean.Data.Json`. `check_all.sh` only looks for packages such as Mathlib.
- Certimesh reports problems and does not repair meshes. No verdict uses rounding or a tolerance.
- Write "proved" only for what Lean checks, in documents, messages and the Blender panel. The parsers, the output, the Rust version and `blender/certimesh/between.py` are not proved. [docs/proofs.md](docs/proofs.md#what-is-trusted) lists what is trusted.
- Work out the results in `tests/expected.json` by hand; a checker's own output pasted there tests nothing. Add new meshes to `scripts/make_tests.py`, or to `scripts/make_tet_tests.py` for tetrahedra, and run the script. It leaves the existing files unchanged.
- A release needs the same new version in `rust/Cargo.toml`, `rust/python/pyproject.toml` and `blender/certimesh/blender_manifest.toml`, and an entry in `CHANGELOG.md`. Blender keeps an installed wheel whose file name has not changed, so with an old version number users keep the old checker.
- Leave `wheels` and `platforms` empty in `blender_manifest.toml`. `scripts/build_blender.sh` fills them in a copy.
- A Lean update changes these together: `lean/lean-toolchain`, `lean/lakefile.lean`, `lean/lake-manifest.json`, `lean/lean-windows.sha256` and the Mathlib version named in `docs/proofs.md`.
- In CI, use only actions owned by GitHub. Install other tools in a `run` step that verifies a checksum, as the Gitleaks step does.
- Put an `SPDX-License-Identifier: GPL-3.0-or-later` comment at the top of each source file.
- Pull requests are not accepted. Report bugs as issues, and a crash or a wrong OK as described in [SECURITY.md](SECURITY.md).

## Done

- A change to Rust alone that keeps the output the same: `scripts/check_rust.sh` passes.
- Any other change to code: `scripts/check_all.sh` passes and prints no axiom beyond the three above.
- `check_all.sh` skips the Blender tests when it finds no Blender, and the Windows comparison outside WSL. Report what was skipped.
