#!/bin/sh
# Regression test for the sv-lsp quickfix parser (autoload/svcheck.vim).
#
# Feeds a fixture in `sv-lsp check` output shape through svcheck#Parse and
# compares the produced quickfix items against
# test/quickfix_check.expected.txt. Self-contained: no sv-lsp binary and
# no UVM sources needed.
#
# Usage:  sh test/run_quickfix_test.sh   (override Vim binary with VIM=...)
set -u

VIM="${VIM:-vim}"
PLUGDIR=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
WORK=$(mktemp -d) || exit 2
trap 'rm -rf "$WORK"' EXIT

command -v "$VIM" >/dev/null 2>&1 || { echo "ERROR: Vim not found: $VIM"; exit 2; }

QF_RESULT="$WORK/actual.txt" "$VIM" -Nu NONE -n -es \
    -c "set rtp^=$PLUGDIR" \
    -S "$PLUGDIR/test/quickfix_check.vim" >/dev/null 2>&1

if [ ! -f "$WORK/actual.txt" ]; then
    echo "FAIL: parser test produced no result file (Vim error?)"
    exit 1
fi

if diff -u "$PLUGDIR/test/quickfix_check.expected.txt" "$WORK/actual.txt" >"$WORK/diff.txt"; then
    echo "PASS: quickfix parser items match expected ($(wc -l <"$WORK/actual.txt" | tr -d ' ') items)"
    exit 0
fi

echo "FAIL: quickfix parser items differ from expected:"
echo "----------------------------------------"
cat "$WORK/diff.txt"
echo "----------------------------------------"
exit 1
