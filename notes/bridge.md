# BUMS bridge

Using BUMS's loop summaries as the cut-point invariants that `ClamsCert.check` verifies, instead
of searching for them in Lean. BUMS proposes and Lean proves, so a wrong or over-strong BUMS
invariant costs a rejection, never soundness.

## Pipeline

1. `bums-check PLAYGROUND --emit-cuts DIR` (branch `lean-bridge` of
   [memory-safe-assembly](https://github.com/scaspin/memory-safe-assembly)) writes
   `DIR/<function>.cuts`. Each entry is the state BUMS installs when it summarizes a loop:
   - every register as an expression in the entry symbols and the loop counter `loopN_?`;
   - the summary's facts, the bounds it assumes, and the continuing condition.
2. `clams-bridge ASM_DIR DIR` (`tools/Bridge.lean`) translates each entry into an `Inv`:
   - **Position.** BUMS summarizes at the back-edge branch, but its facts already assume the
     loop continues. The cut therefore goes on the branch's continuing successor (the loop head).
   - **Expressions.** `lsr`/`%` by powers of two become `quot`/`quotOff` atoms. The loop counter
     becomes `var j`, with the first register that mentions it as pivot. Other loop symbols
     (`_trips`, offsets) are removed by equality substitution and Fourier–Motzkin. Anything
     non-linear is dropped.
   - **Contract facts** are added to every cut, because a cut's state starts from its own facts.
3. `check` runs with those cuts. If it fails, the bridge weakens: at the first arrival a cut does
   not subsume, it drops the facts the arrival does not entail. Registers are compared up to the
   arrival's facts. This repeats until `check` passes or nothing changes.
4. `clams-bridge ASM_DIR DIR SYMBOL` prints the translated cuts, the weakening, and the first
   failing step.

## Results (aws-lc AArch64, 84 contracts, 2026-12-17)

| | Verified |
|---|---|
| BUMS (Z3) | 82, plus 2 timeouts (`chacha20_poly1305_seal`/`open`) |
| Lean, own search (`clams-sweep`) | 70 |
| Lean, BUMS cuts only (`clams-bridge`) | 36 |

- **33 of the 36 have no summarized loops**, so they check with no cuts.
- **3 pass on BUMS's invariants:** `bn_add_words`, `bn_sub_words` and `gcm_ghash_neon`. All
  three need weakening, because BUMS's facts include "counter > 2" (it summarizes after watching
  a few iterations).
- **The bridge verifies nothing the Lean search does not.**

## Why the rest fail

- **Memory is not exported.** Only registers and facts are written, not stack slots or memory
  cells, so values spilled to the stack are lost at a cut. 32 of the 35 functions with cuts fail.
- **8 functions' cuts do not translate:** the GCM 8x kernels, `sha*_hw` and `beeu`. Not yet
  diagnosed; a likely cause is that no register is found to solve the counter from.
- **16 functions get no cuts and fail:** the ML-DSA kernels, ML-KEM basemul, Keccak and others.
  BUMS probably unrolls their fixed-count loops rather than summarizing them, and with no cut
  Lean cannot walk that far.

## Next

- **Hybrid cuts:** BUMS's cuts plus Lean's dense cuts wherever BUMS has none. This should get back
  at least the 70.
- **Export memory:** stack slots and memory cells.
- **Diagnose** the cuts that do not translate.
