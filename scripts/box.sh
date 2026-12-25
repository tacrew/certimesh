#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Runs a build or a test without the network, the home folder, Windows and other processes. Build scripts,
# macros and tests of our dependencies run with the user's rights: in here they find no keys and reach nobody.
# The sources, the tools and the downloaded packages are read-only.
# Fetch the packages before it (`cargo fetch --locked`, `go mod download`, `pnpm install`).
# On a CI runner (nothing to protect) and in Codex's sandbox (no network either, and it allows no second box)
# it runs the command as it is.
# Usage: scripts/box.sh <command>
set -euo pipefail
[[ -z "${CI:-}" && "${CODEX_SANDBOX_NETWORK_DISABLED:-0}" != 1 ]] || exec "$@"
repo=$(cd "$(dirname "$0")/.." && pwd)
write=(rust/target) # what a build writes; the first one also holds Go's build cache

# Only the tools: no shims, and nothing from Windows.
path=$(tr : '\n' <<< "$PATH" | grep -E "^$HOME/(\.local/share/mise/installs|\.cargo/bin)(/|$)" | paste -sd: || true)
box=(bwrap --die-with-parent --new-session --unshare-all --clearenv
    --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/sbin /sbin --symlink usr/lib /lib --symlink usr/lib64 /lib64
    --ro-bind /etc/alternatives /etc/alternatives --ro-bind /etc/ld.so.cache /etc/ld.so.cache --ro-bind /etc/ssl /etc/ssl
    --ro-bind /etc/hosts /etc/hosts --ro-bind /etc/nsswitch.conf /etc/nsswitch.conf
    --proc /proc --dev /dev --tmpfs /tmp --tmpfs "$HOME" --ro-bind "$repo" "$repo"
    --setenv HOME "$HOME" --setenv PATH "${path:+$path:}/usr/bin:/bin" --setenv LANG C.UTF-8
    --setenv CARGO_NET_OFFLINE true --setenv GOPROXY off --setenv GOTOOLCHAIN local --setenv GOFLAGS -mod=readonly
    --setenv GOMODCACHE "$HOME/.local/share/go/pkg/mod" --setenv GOCACHE "$repo/${write[0]}/go-cache")
for folder in .cargo/bin .cargo/registry .rustup .local/share/mise/installs .local/share/go/pkg/mod; do
    box+=(--ro-bind-try "$HOME/$folder" "$HOME/$folder")
done
while IFS= read -r file; do
    box+=(--ro-bind /dev/null "$file")
done < <(find "$repo" -maxdepth 2 -name '.env*' -type f)
for folder in "${write[@]}"; do
    mkdir -p "$repo/$folder"
    box+=(--bind "$repo/$folder" "$repo/$folder")
done
if [[ -n "${CARGO_TARGET_DIR:-}" ]]; then
    mkdir -p "$CARGO_TARGET_DIR"
    box+=(--bind "$CARGO_TARGET_DIR" "$CARGO_TARGET_DIR" --setenv CARGO_TARGET_DIR "$CARGO_TARGET_DIR")
fi
exec "${box[@]}" --chdir "$PWD" "$@"
