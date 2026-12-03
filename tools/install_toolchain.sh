#!/usr/bin/env bash
# Install the Lean toolchain named in lean/lean-toolchain and fetch the Mathlib cache.
# elan's own downloader is blocked by some proxied networks, so the toolchain
# archive is fetched with curl and registered with `elan toolchain link`.
# Needs: curl, python3 (with the `zstandard` module, installed on demand).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v elan >/dev/null; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
  bash /tmp/elan-init.sh -y --default-toolchain none
fi
TC="$(cat "$ROOT/lean/lean-toolchain")"          # e.g. leanprover/lean4:v4.37.0-rc2
VER="${TC##*:v}"
DEST="$HOME/lean-toolchains/lean-$VER-linux"
if ! elan toolchain list | grep -qF "$TC"; then
  if [ ! -d "$DEST" ]; then
    mkdir -p "$HOME/lean-toolchains"
    TMP="$(mktemp -d)"
    curl -sSfL -o "$TMP/lean.tar.zst" "https://releases.lean-lang.org/lean4/v$VER/lean-$VER-linux.tar.zst"
    python3 -c "import zstandard" 2>/dev/null || pip install -q zstandard
    python3 -I - "$TMP/lean.tar.zst" "$HOME/lean-toolchains" <<'PY'
import sys, tarfile, zstandard
with open(sys.argv[1], 'rb') as f:
    tarfile.open(fileobj=zstandard.ZstdDecompressor().stream_reader(f), mode='r|').extractall(sys.argv[2])
PY
    rm -rf "$TMP"
  fi
  elan toolchain link "$TC" "$DEST"
fi
cd "$ROOT/lean"
lake exe cache get
lake build
