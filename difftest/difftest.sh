#!/bin/sh
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
if [ $# -lt 2 ]; then
  echo "usage: difftest/difftest.sh p384|p256|b|v ASM_DIR [SEEDS]" >&2
  exit 2
fi
suite="$1"
asm_dir="$2"
seeds="${3:-50}"
case "$suite" in
  p384) define="" ;;
  p256) define="-DSUITE_P256" ;;
  b) define="-DSUITE_B" ;;
  v) define="-DSUITE_V" ;;
  *) echo "unknown suite $suite" >&2; exit 2 ;;
esac
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cc $define -E -P -o "$work/list.c" "$here/harness.c"
files="$(grep -o '"[a-z0-9_-]*", [a-z0-9_]*, [0-9]' "$work/list.c" | cut -d'"' -f2 | sort -u)"
objects=""
for stem in $files; do
  cc -c -o "$work/$stem.o" "$asm_dir/$stem.S"
  objects="$objects $work/$stem.o"
done
cc $define -O1 -o "$work/harness" "$here/harness.c" $objects
runner="$here/../.lake/build/bin/clams-arm-run"
failures=0
"$work/harness" --list > "$work/functions"
while read -r file symbol; do
  seed=1
  while [ "$seed" -le "$seeds" ]; do
    "$work/harness" "$symbol" "$seed" > "$work/native"
    inputs="$(head -1 "$work/native" | cut -d' ' -f2-)"
    if ! "$runner" "$asm_dir/$file.S" "$symbol" $inputs > "$work/lean" 2> "$work/lean.err"; then
      echo "LEAN FAILED $symbol seed $seed: $(cat "$work/lean.err")"
      failures=$((failures + 1))
    elif ! grep -q '^x0=' "$work/native"; then
      if [ "$(tail -n +2 "$work/native")" != "$(grep -v '^x0=' "$work/lean")" ]; then
        echo "MISMATCH $symbol seed $seed"
        failures=$((failures + 1))
      fi
    elif [ "$(tail -n +2 "$work/native")" != "$(cat "$work/lean")" ]; then
      echo "MISMATCH $symbol seed $seed"
      failures=$((failures + 1))
    fi
    seed=$((seed + 1))
  done
  echo "$symbol: $seeds seeds checked"
done < "$work/functions"
echo "mismatches: $failures"
[ "$failures" -eq 0 ]
