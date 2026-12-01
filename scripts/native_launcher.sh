#!/bin/sh
# Resolve the distributed tools even when invoked via a symlink on PATH.
set -eu
launcher=$0
while [ -L "$launcher" ]; do
    link=$(readlink "$launcher")
    case $link in
        /*) launcher=$link ;;
        *) launcher=$(dirname "$launcher")/$link ;;
    esac
done
root=$(CDPATH='' cd -P "$(dirname "$launcher")/.." && pwd -P)
ELAN_HOME="$root/share/vastitas"
VASTITAS_KERNEL_ROOT="$ELAN_HOME/lean-kernel"
VASTITAS_BUNDLED_OPENBLAS="$ELAN_HOME/openblas"
export VASTITAS_BUNDLED_OPENBLAS_SHA256='@OPENBLAS_SHA256@'
toolchain="$ELAN_HOME/toolchains/@TOOLCHAIN@"
for exe in "$root/libexec/vastitas" "$VASTITAS_KERNEL_ROOT/.lake/build/bin/vastitas-kernel" "$toolchain/bin/lean" \
    "$toolchain/bin/lake" "$toolchain/bin/leanc" "$toolchain/bin/leanchecker" "$toolchain/bin/nanoda_bin"; do
    if [ ! -x "$exe" ]; then
        echo "E_BUILD: missing executable in Vastitas distribution: $exe" >&2
        exit 1
    fi
done
unset VASTITAS_KERNEL LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_CC LAKE_HOME ELAN_TOOLCHAIN
PATH="$toolchain/bin:$PATH"
export ELAN_HOME VASTITAS_KERNEL_ROOT VASTITAS_BUNDLED_OPENBLAS PATH
exec "$root/libexec/vastitas" "$@"
