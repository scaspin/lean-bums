#!/bin/sh
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
asm_dir="$1"
seeds="${2:-50}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
objects=""
for stem in bignum_add_p384 bignum_sub_p384 bignum_neg_p384 bignum_nonzero_6 bignum_littleendian_6 \
    bignum_deamont_p384 bignum_tomont_p384 bignum_montmul_p384_alt bignum_montsqr_p384_alt bignum_montinv_p384; do
  cc -c -o "$work/$stem.o" "$asm_dir/$stem.S"
  objects="$objects $work/$stem.o"
done
cc -O1 -o "$work/harness" "$here/harness.c" $objects
runner="$here/../.lake/build/bin/clams-arm-run"
failures=0
for entry in bignum_add_p384:bignum_add_p384 bignum_sub_p384:bignum_sub_p384 \
    bignum_neg_p384:bignum_neg_p384 bignum_nonzero_6:bignum_nonzero_6 \
    bignum_littleendian_6:bignum_littleendian_6 bignum_littleendian_6:bignum_fromlebytes_6 \
    bignum_littleendian_6:bignum_tolebytes_6 bignum_deamont_p384:bignum_deamont_p384 \
    bignum_deamont_p384:bignum_deamont_p384_alt bignum_tomont_p384:bignum_tomont_p384 \
    bignum_tomont_p384:bignum_tomont_p384_alt bignum_montmul_p384_alt:bignum_montmul_p384_alt \
    bignum_montsqr_p384_alt:bignum_montsqr_p384_alt bignum_montinv_p384:bignum_montinv_p384; do
  file="${entry%%:*}"
  symbol="${entry##*:}"
  seed=1
  while [ "$seed" -le "$seeds" ]; do
    "$work/harness" "$symbol" "$seed" > "$work/native"
    inputs="$(head -1 "$work/native" | cut -d' ' -f2-)"
    "$runner" "$asm_dir/$file.S" "$symbol" $inputs > "$work/lean"
    if [ "$symbol" = bignum_nonzero_6 ]; then
      compare_native="$(tail -n +2 "$work/native")"
      compare_lean="$(cat "$work/lean")"
    else
      compare_native="$(tail -n +2 "$work/native" | grep -v '^x0=')"
      compare_lean="$(grep -v '^x0=' "$work/lean")"
    fi
    if [ "$compare_native" != "$compare_lean" ]; then
      echo "MISMATCH $symbol seed $seed"
      failures=$((failures + 1))
    fi
    seed=$((seed + 1))
  done
  echo "$symbol: $seeds seeds checked"
done
echo "mismatches: $failures"
[ "$failures" -eq 0 ]
