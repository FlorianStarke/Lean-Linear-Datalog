#!/bin/sh
set -eu
cd "$(dirname "$0")"
# If elan cannot manage toolchain links in a read-only home, use the
# already installed pinned toolchain directly.
toolchain_dir="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.24.0-rc1/bin"
if [ -x "$toolchain_dir/lean" ] && [ -x "$toolchain_dir/lake" ]; then
  PATH="$toolchain_dir:$PATH"
  export PATH
fi
lean --version
lake build
lake build Challenge
lake env lean -Dexperimental.module=true --run Audit.lean
(
  cd Conservative
  lake build
  lake env lean Audit.lean
  lake env lean --run Replay.lean
)
