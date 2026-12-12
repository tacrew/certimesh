#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
set -eu
cd "$(dirname "$0")/../rust"

cargo fmt --all --check
cargo clippy --locked --workspace --release --all-targets -- -D warnings
# Keep both profiles and let cargo's exit status reach the caller directly.
cargo test --locked --workspace
cargo test --locked --workspace --release
cargo build --locked --workspace --release
python3 ../scripts/run_tests.py --rust
