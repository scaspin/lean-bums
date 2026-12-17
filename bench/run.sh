#!/bin/sh
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
root="$here/.."
if [ $# -lt 2 ]; then
  echo "usage: bench/run.sh p384|p256|bn|sha1|beeu|ghash|ghashneon|sha256hw|mlkemreduce|mlkemntt|mldsantt|aes|sha256nohw|md5|gcm|gcm8x|vpaes ASM_DIR [OUT_DIR] [MEM_GB] [TIMEOUT_S] [STRIDE]" >&2
  exit 2
fi
suite="$1"
asm_dir="$2"
out_dir="${3:-$here/out/$suite}"
mem_gb="${4:-12}"
timeout_s="${5:-1200}"
stride="${6:-32}"
mem_kb=$((mem_gb * 1048576))
cd "$root"
lake build clams-bench-gen ClamsCert ClamsExamples > /dev/null
lean_bin="$(lake env which lean)"
mkdir -p "$out_dir"
out_dir="$(cd "$out_dir" && pwd)"

guarded() {
  name="$1"
  file="$2"
  log="$out_dir/$name.out"
  start=$(date +%s)
  LEAN_PATH="$(lake env printenv LEAN_PATH):$out_dir" /usr/bin/time -l "$lean_bin" "$file" > "$log" 2>&1 &
  wrapper=$!
  sleep 2
  pid=$(pgrep -f "$lean_bin $file" | tail -1 || true)
  status=done
  while [ -n "$pid" ] && kill -0 "$pid" 2>/dev/null; do
    rss=$(ps -o rss= -p "$pid" 2>/dev/null || echo 0)
    if [ "${rss:-0}" -gt "$mem_kb" ]; then kill "$pid"; status="killed>${mem_gb}GB"; break; fi
    if [ $(( $(date +%s) - start )) -gt "$timeout_s" ]; then kill "$pid"; status="killed>${timeout_s}s"; break; fi
    sleep 2
  done
  wait "$wrapper" || true
  end=$(date +%s)
  peak=$(grep 'maximum resident' "$log" | awk '{printf "%.1f", $1/1073741824}')
  errors=$(grep -c 'error' "$log" || true)
  axioms=$(grep -o "depends on axioms: \[.*\]" "$log" | head -1 || true)
  echo "$name: $status, wall $((end - start)) s, peak ${peak:-?} GB, errors ${errors}, ${axioms}"
}

case "$suite" in
  p384)
    lake exe clams-bench-gen "$asm_dir" "$out_dir"
    for name in K_line K_inv_128 K_inv_64 K_inv_32 K_inv_16 K_inv_8 K_inv_loop K_inv_search; do
      guarded "$name" "$out_dir/$name.lean"
    done
    ;;
  p256|bn|sha1|beeu|ghash|ghashneon|sha256hw|mlkemreduce|mlkemntt|mldsantt|aes|sha256nohw|md5|gcm|gcm8x|vpaes)
    case "$suite" in
      p256) tag=P256 ;; bn) tag=Bn ;; sha1) tag=Sha1 ;; beeu) tag=Beeu ;;
      ghash) tag=Ghash ;; ghashneon) tag=GhashNeon ;; sha256hw) tag=Sha256Hw ;; mlkemreduce) tag=MlkemReduce ;;
      mlkemntt) tag=MlkemNtt ;; mldsantt) tag=MldsaNtt ;; aes) tag=Aes ;; sha256nohw) tag=Sha256Nohw ;; md5) tag=Md5 ;;
      gcm) tag=Gcm ;; gcm8x) tag=Gcm8x ;; vpaes) tag=Vpaes ;;
    esac
    lake exe clams-bench-gen "$suite" "$asm_dir" "$out_dir" "$stride" || true
    LEAN_PATH="$(lake env printenv LEAN_PATH)" "$lean_bin" -o "$out_dir/${tag}_prog.olean" "$out_dir/${tag}_prog.lean"
    for file in "$out_dir/${tag}"_*.lean; do
      [ "$file" = "$out_dir/${tag}_prog.lean" ] && continue
      guarded "$(basename "$file" .lean)" "$file"
    done
    ;;
  *) echo "unknown suite $suite" >&2; exit 2 ;;
esac
