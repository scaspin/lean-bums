#!/bin/sh
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
root="$here/.."
if [ $# -lt 1 ]; then
  echo "usage: bench/run.sh ASM_DIR [OUT_DIR] [MEM_GB] [TIMEOUT_S]" >&2
  exit 2
fi
asm_dir="$1"
out_dir="${2:-$here/out}"
mem_gb="${3:-12}"
timeout_s="${4:-1200}"
mem_kb=$((mem_gb * 1048576))
cd "$root"
lake build clams-bench-gen ClamsCert ClamsExamples > /dev/null
lake exe clams-bench-gen "$asm_dir" "$out_dir"
lean_bin="$(lake env which lean)"
for name in K_line K_inv_128 K_inv_64 K_inv_32 K_inv_16 K_inv_8 K_inv_loop K_inv_search; do
  file="$out_dir/$name.lean"
  log="$out_dir/$name.out"
  start=$(date +%s)
  lake env /usr/bin/time -l "$lean_bin" "$file" > "$log" 2>&1 &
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
done
