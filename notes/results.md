# Results

Measured on Apple M-series; the latest entries are from 2026-12-09. Sections are in the order the
checker gained features (Steps B–H), so later sections supersede earlier counts.

P-384 numbers are with the Step B checker (path facts carried through every walk).

- **Hardware difftest:** 14 functions × 200 random inputs (montinv × 100), 0 mismatches.
- **Compiled check:** all 14 P-384 functions verified in under 0.4 s together. Negative controls are
  rejected: shrinking any buffer, a read-only output, or a stack reserve smaller than montinv's
  304-byte frame.
- **Kernel check** (`decide +kernel`, one theorem per piece, then `check_sound`):

| Input | Cut points | Certificate size | Wall | Peak memory |
|---|---|---|---|---|
| 13 straight-line functions (11–276 instructions) | none | 0 | 19 s for all 13 | 1.8 GB |
| montinv_p384 (1272 instructions, one loop), state every 128 instructions | 11 | 15 KB | 28 s | 2.8 GB |
| montinv, every 64 | 21 | 27 KB | 28 s | 2.8 GB |
| montinv, every 32 | 41 | 53 KB | 28 s | 2.9 GB |
| montinv, every 16 | 81 | 103 KB | 32 s | 3.0 GB |
| montinv, every 8 | 160 | 204 KB | 35 s | 3.2 GB |
| montinv, loop head only | 1 | 1 KB | killed at the 12 GB guard (before Step B: 81 s or killed, peak 12.2 GB) | > 12 GB |
| montinv, search inside the kernel | (searched) | 0 | killed above 12 GB | |

Wall times include elaborating the generated program and certificate terms.

**aws-lc P-256 (`p256-armv8-asm.S`).** The file parses to 1256 instructions, 28 of them NEON
(`unknown`, never reached by these functions), plus a 228-byte constant table. The 12 scalar
entry points call the internal `__ecp_nistz256_*` subroutines and read `Lpoly`, `Lord` and
`Lone_mont` through `adrp`. Hardware difftest: 12 functions × 50 inputs, 0 mismatches. The compiled
check finds cut points (dense stride 32) and the smallest stack reserve for each in at most 8 ms.
Negative controls are all rejected: a 24-byte result or operand, no data section, a 24-byte data
section, a 88-byte point, and a 256-byte reserve for `point_add`.

| Function | Reserve | Cut points | Wall | Peak memory |
|---|---|---|---|---|
| `mul_mont`, `sqr_mont`, `sub`, `neg`, `div_by_2`, `mul_by_2`, `mul_by_3` | 16–32 | 0–1 | 2 s each | ≤ 0.8 GB |
| `ord_mul_mont` (no branches) | 64 | 5 | 6 s | 1.0 GB |
| `ord_sqr_mont` (loop over `rep`) | 64 | 5 | 7 s | 1.1 GB |
| `point_double` | 224 | 4 | 10 s | 2.1 GB |
| `point_add_affine` | 400 | 6 | 16 s | 2.8 GB |
| `point_add` | 480 | 11 | 28 s | 2.5 GB |

**aws-lc symbolic-length loops and return conditions.** The contracts are the generated ones:
`n`-word buffers (`8·n` bytes, all lengths tied by `addInvariant`), `input_len / 64` blocks for
SHA-1, and a 0/1 result in `w0` for the bignum and BEEU functions. Hardware difftest (suite `b`):
4 functions × 50 inputs, 0 mismatches, covering `rev32`, `rbit` and `clz`. Negative controls are
all rejected: an output one word short, an operand length not tied to the output length, a
return bound of `[0, 0]`, a SHA-1 input one byte short, no `input_len ≥ 64` (the loop is a
do-while), a 16-byte SHA-1 context, 24-byte BEEU buffers, and stack reserves below each frame.

| Function | Loop invariant found | Reserve | Cut points | Search + check (compiled) | Kernel wall | Peak memory |
|---|---|---|---|---|---|---|
| `bn_add_words`, `bn_sub_words` | `v = x8`; pointers `p + 16·⌊n/2⌋ − 16·v`; `1 ≤ v ≤ ⌊n/2⌋` | 0 | 2 | 15–20 ms | 8 s each | 1.8 GB |
| `sha1_block_data_order_nohw` (1018 instructions, one loop) | `v = x2`; `input + 64·⌊len/64⌋ − 64·v`; `1 ≤ v ≤ ⌊len/64⌋` | 96 | 33 | 34 ms | 20 s | 1.1 GB |
| `beeu_mod_inverse_vartime` (three nested loops, fixed buffers) | joins only | 112 | 9 | 2 ms | 2 s | 0.5 GB |

**aws-lc NEON (Step C).** Suite `v` of the hardware difftest (`difftest/vecmem.S`) covers
`ld1`/`st1` with one to four registers, `ldr`/`str`/`ldur`/`stur`/`ldp`/`stp` of q/d/s/h/b
registers, pre- and post-index by immediate and by register, register offsets and stack spills:
50 inputs, 0 mismatches. On `vecmem.S` the exact contract verifies, and a source or
destination one byte short, or a 24-byte reserve, is rejected. `clams-sweep` over all 84 aws-lc
contracts takes 105 s compiled and verifies 37, up from 16 before NEON. The new ones are the
GHASH init/gmult functions, `sha256_block_data_order_hw` and 17 ML-KEM/ML-DSA kernels: NTT,
inverse NTT, basemul, reduce, tomont, caddq, chknorm, decompose, use_hint and z-unpack. Negative
controls for `sha256_block_data_order_hw` (input one byte short, no block minimum, a 31-byte
context, reserve 0) and `mlkem_poly_reduce_asm` (511- or 496-byte polynomial) are all rejected.

| Function | Reserve | Cut points | Search + check (compiled) | Kernel wall | Peak memory |
|---|---|---|---|---|---|
| `gcm_init_v8`, `gcm_gmult_v8`, `gcm_init_neon` | 0 | 1–5 | ≤ 1 ms | 2 s each | 0.5 GB |
| `sha256_block_data_order_hw` | 16 | 3 | 7 ms | 6 s | 1.2 GB |
| `mlkem_poly_reduce_asm` | 0 | 5 | 1 ms | 2 s | 0.5 GB |
| `mlkem_ntt_asm` (468 instructions) | 64 | 17 | 24 ms | 10 s | 1.0 GB |
| `mldsa_ntt_aarch64_asm` (584 instructions) | 64 | 21 | 39 ms | 14 s | 1.0 GB |

The other 47 fail for these reasons:
- 30 cannot prove a vector access in bounds. Examples are the AES round loops, which use a 32-bit
  round count read from the key, the GCM unroll-8 kernels, vpaes, `rej_uniform` and the
  P-256 `select_w5`/`w7` tables.
- 6 fail on a pair load in loops the search cannot type: `sha256`/`sha512_nohw` compare a pointer
  against an end pointer, md5 uses a 32-bit counter, and `bn_mul_mont` allocates stack of
  variable size.
- 2 are the AES key-setup abort paths, which return −1/−2 when an argument is null or `bits` is
  invalid. Excluding them needs non-null region facts and 32-bit compares.
- The remaining failures were instructions outside the model: `add x, sp, x`, `st3`, lane `ld1`,
  `and` with a `~` immediate, `adr`, `mrs` (Step E adds all but the last two). Two symbols, the
  chacha20-poly1305 functions, are missing from the asm.

**32-bit arithmetic and contract memory fields (Step D).** The abstract state also records, per
register, a linear term the register equals modulo 2^32 (`low`). The register gets the exact
value once facts bound that term below 2^32. 32-bit add, sub, compare, `orr`, `and`-mask, `eor`
and `movz` are tracked. Flag-setting compares and tests are remembered with their width.
Signed conditions are read as unsigned when both operands are known to be below 2^(n−1).
Branches whose learned facts are contradictory are pruned. A region whose length is at least 1
gives the fact `base ≥ 4096`, from `Region.WellPlaced`.

Contract memory fields (`addAbstractToMemory…`) become cells known at entry. A store keeps the
cells only if it lands inside the reserved stack frame, which `StackClear` keeps disjoint from
every declared region. Loop variables are now iteration counts: the pivot register is
`start + step·j`, and `j` is solved by exact division. `check_sound` still depends only on
[propext, Classical.choice, Quot.sound].

`clams-sweep` now verifies 41 of 84 in 16 s. The new ones are `aes_hw_set_encrypt_key`,
`aes_hw_encrypt`, `aes_hw_decrypt` and `gcm_gmult_neon`. In the suite `bench/run.sh aes` all
three AES functions are kernel-checked, each in 10–12 s at 3.0–3.2 GB. The controls for
`aes_hw_encrypt` are all rejected: input or output 15 bytes, a 228-byte key schedule, rounds up
to 16, odd rounds allowed, or rounds unknown. So are those for `aes_hw_decrypt`: a 228-byte key
schedule or rounds up to 16. The AES key-setup abort paths now verify. `aes_hw_set_decrypt_key`
still fails because a pointer-compare loop follows its internal call. The CBC/CTR32 modes fail
on `csel`-chosen strides.

**Loop invariants and more instructions (Step E).** The search now generalizes better:
- Floors are generated for every register that decreases, not only the pivot.
- "Room" facts relate two registers that share an atom.
- Ceilings come from the program's own limits (`tbz` bit positions, `cmp #imm`).
- Every candidate fact must hold both on entry and after one iteration.
- A loop head may carry up to 8 invariants, one per way of reaching it.
- Dense cuts are not placed where the flags are live.

New proved rules:
- `tbz`/`tbnz` facts.
- 32-bit `cbz`/`cbnz` facts.
- `cbz`/`cbnz` on a value known to be in [−2^64, 0).
- `csel` split on the tracked compare.
- `and` with a small mask, split into its possible values.
- `and` with a high mask, giving 2^k·⌊x/2^k⌋.
- `lsr` of a constant.
- Stack accesses at a symbolic offset that the facts bound.
- Fourier–Motzkin with gcd-tightened starting facts.

New instructions, all difftested on hardware:
- `ld2`–`ld4` and `st2`–`st4`.
- Single-lane `ld1`/`st1`.
- `add xd, sp, xm{, lsl #k}`.
- `~` in immediates.

`clams-sweep` verifies 53 of 84. The new ones are:
- the four ML-DSA pointwise functions;
- `gcm_ghash_neon`;
- `ecp_nistz256_select_w5`/`_w7`;
- `sha512_block_data_order_hw`;
- `mlkem_poly_mulcache_compute_asm`;
- `vpaes_decrypt`;
- `mlkem_poly_tobytes_asm`;
- `sha1_block_data_order_hw`.

The AES control "odd rounds allowed" is now accepted, and that is correct: for any rounds ≤ 14 the
loop reads at most 15 round keys (240 bytes). It is now expected to pass. A new negative control,
"odd rounds up to 15", reads 272 bytes and is rejected. All other bench suites and controls are
unchanged.

**Static data contents (Step F).** The checker now has a byte image of the data section:
- **Loads:** a 64-bit load, or a 32-bit load of at most 4 bytes, at a constant offset inside the
  image gets the little-endian constant.
- **Proof:** `Rel` carries "image bytes unchanged" as an invariant. Every write is shown to miss
  the image, using `ImageClear` together with the checker's own stack and region bounds.
- **Search, loops whose exit is decided by data:** when arrivals at a head differ by a large
  constant jump, or by different offsets into data, the head keeps one cut per data position
  (up to 8) instead of generalizing. An arrival that differs only in the outer loop's variable
  widens the cut it matches.
- **Search, stack-slot pivots:** a pivot can now be a stack slot, encoded as `32 + |offset|`.
  This covers the case where the outer loop's counter lives only in a stack slot. The proof
  does not depend on how pivots are solved.
- **Walk fuel:** walk fuel is now `4·size + 1`.

`sha256_block_data_order_nohw` and `sha512_block_data_order_nohw` now verify, so the sweep is at
55 of 84. Both walk the K table until its zero terminator; the inner loop gets one cut per
16-round block.

The new suite `bench/run.sh sha256nohw` kernel-checks `sha256_block_data_order_nohw` with
64 cuts in 71 s at 1.5 GB. It has five negative controls, all rejected:
- without data contents;
- the table terminator changed to 1;
- input `len−1`;
- context 31;
- reserve 128.

**32-bit counters over 64-bit lengths (Step G).** `md5_block_asm_data_order` counts blocks with
`subs w2, w2, #1; b.ne`, but `num` is a 64-bit `size_t`. The loop runs `((num − 1) mod 2³²) + 1`
times. That is at most `num` whenever `num ≥ 1`, so it is memory-safe. Inputs of 256 GiB or more
are simply processed short.

Three changes make this provable:
- **`low` is now a congruence:** `x mod 2³² = l mod 2³²`. Before, it also meant x itself was
  below 2³². A 32-bit write now records `bound = 2³² − 1`, and `promote` requires that bound.
- **Cut invariants carry `lows`:** `subsumes` checks them against `read32`. The search
  generalizes them (`quot(len, 64) − j`) and proposes lower bounds for them.
- **New `b.ne`/`b.eq` rule after a compare wider than its range:** if `a − b ≥ 0` is entailed,
  the not-equal side learns `a − b ≥ 1`. A nonzero residue means a nonzero value, and no upper
  bound is needed.

The sweep is at 56 of 84. The new suite `bench/run.sh md5` kernel-checks md5 with 22 cuts in
14 s at 1.0 GB. All four negative controls are rejected:
- no block minimum, where `num = 0` wraps to 2³² blocks;
- input `len−1`;
- context 12;
- reserve 64.

Failures that remain:
- AES CBC/CTR32 and the GCM kernels have last-iteration special cases.
- ChaCha's byte tail loop counts a negative index up to zero.
- vpaes_encrypt needs `x11` masked back into its table.
- The rej_uniform functions index a table with a `uaddlv` result.
- `adr` and `mrs`.

**AES kernels (Step H).** The sweep is at 70 of 84 with no regressions: all eight GCM kernels
(`aes_gcm_{enc,dec}_kernel`, `aesv8_gcm_8x_{enc,dec}_{128,192,256}`), `aes_hw_set_decrypt_key`,
`vpaes_encrypt` and `vpaes_set_{en,de}crypt_key` now verify. Every new rule is proved once in
`Sound.lean`; nothing is proved per function.
- **`quotOff a c d` atom:** `⌊(a + c)/d⌋`, with its two bound facts. A high mask of `len − 1`
  (`(len−1) & ~63`, the GCM main-loop end) is now exact.
- **Signed `b.lt`/`b.gt` imply not-equal** even when the operands are not known to be small.
- **Elimination order:** atoms with a unit-coefficient equality (`len = 16·q`, `out_len = len`) are
  eliminated first, so gcd tightening on `q` sees `len ≥ 64v + 177 ⇒ len ≥ 64v + 192`.
- **Data alignment and fit facts:** the entry state assumes `2^k·⌊D/2^k⌋ = D` and
  `0 ≤ D ≤ 2^64 − 1 − dataSize` for the data base `D`. `and`/`eor` of `D + c` with a mask that
  keeps every bit at or above the alignment are exact (`(D + c) & m = D + (c & m)` on the low
  bits). vpaes walks its tables with `and x11, x11, #~64`.
- **Single-bit `and`/`tst`:** `x & 2^j = 2^j⌊x/2^j⌋ − 2^(j+1)⌊x/2^(j+1)⌋`. When a non-flag `and`
  is enumerated into `{0, 2^j}`, the branch keeps that equation as a fact, so infeasible key-size
  paths die.
- **`eor` with an immediate** folds constants. **32-bit `lsl`/`lsr`** are modelled exactly.
- **Cut invariants carry memory cells:** a var-free cell (such as `keys+240 = rounds`) survives a
  cut if every arrival holds it. `subsumes` matches it up to `eqv`.
- **Return values bounded by facts:** `x0` passes the return condition when the facts confine it
  to the allowed range. `vpaes_set_decrypt_key` returns its zeroed round counter.

Contract change: the GCM kernel contracts now require `input.len() < 2^61` (in
`crypto-playground/src/aes.rs` and `src/ClamsExamples/AwsLc.lean`), because the kernels compute
`in_bits = len·8` in 64 bits.

Kernel checking: the vpaes certificates check in 36–213 s (peak 8.5 GB). The GCM certificates do
not check yet. `check` accepts them, but `decide +kernel` exceeds 12 GB on `aes_gcm_*_kernel` and
2400 s on the 8x kernels. The cost is in the loop-head cuts at `Lenc_main_loop`. Each of the eight
peeled invariants walks the whole ~470-instruction body, and the flags are live where in-body
cuts would go. Splitting the body with one invariant per arrival gives 938 cuts and still exceeds
2400 s.

Region disjointness: `Describes` now includes `RegionsDisjoint`. Two regions with different names,
at least one of them writable and both nonempty, do not overlap. Rust guarantees this, because a
`&mut` never aliases another live reference. No annotated function takes a raw pointer, and no
contract declares the same buffer twice. The checker uses the assumption in `afterStore`. A store
proved inside a writable region keeps every memory cell that is either arithmetically apart from
it or proved inside another region. `cellsApart_of` proves this once from `Ctx`, so `vpaes`
keeps `keys+240` (the round count) across stores to `output`.

`vpaes_cbc_encrypt` and `vpaes_ctr32_encrypt_blocks` still fail, for a different reason. Each
enters a two-block loop (`subs x17, x17, #32`) after zero or one single blocks. The search merges
both entries into one invariant `out + 16·v`, which loses the fact that `len − 16·v` is a
multiple of 32. The 32-byte store at the loop head then cannot be bounded.

**Coverage push (Step I).** The sweep is at 72 of 84 with no regressions. `KeccakF1600_hw` and
`CRYPTO_rndr_multiple8` are new. Every check peaks under 12 MB on one core.
- **`adr`** to a data label, and **text-section tables:** a `.quad`/`.long`/... run inside `.text`
  is moved into the data image at its pending `.align`, with its labels. Keccak's round-constant
  table lives there.
- **`mrs`** writes an unknown value and clears the flags (a `Havocs` step, like `vecToGpr`).
- **`ld1r`–`ld4r`** parse to element loads. Hardware difftest: `vec_replicate_shapes`, 50 seeds.
- **Low mask of an aligned data pointer:** `(D + c) & m` with `m < 2^k` and `D` aligned to `2^k`
  is the constant `c & m`.
- **`sub xd, sp, xm, lsl #k`** (`subSpReg`).
- **Cuts carry the pending compare:** `Inv.cmp`, matched by `subsumes` after instantiation, at heads
  where the flags are live across the loop (`cbnz` does not end the scan). ChaCha's main loop
  `subs x2, x2, #64 … b.lo` now verifies.
- **Search:** separate limits for ordinary cuts (8) and data-driven cuts (32); `jumps` also compares
  stack slots; down-counters get the pre-decrement floors `g − d ≥ 0` and `g − d − 1 ≥ 0`.

Failures that remain (12):
- ChaCha20_ctr32_{nohw,neon}: the byte tail loop needs two variables, the remaining length and
  the tail index, and the search unrolls it instead.
- vpaes_cbc_encrypt, vpaes_ctr32_encrypt_blocks: as above, one invariant per parity of `len/16`.
- gcm_ghash_v8: the pointer step is a `csel` of 0 or 16.
- mldsa_rej_uniform{,_eta2,_eta4}, mlkem_rej_uniform: table index and store step from a vector lane.
- bn_mul_mont: `and x22, x22, #-16` of `sp − 8·num`. Exact only if `Runs` assumes a 16-byte
  aligned entry `sp` (AAPCS64), which is not in the trusted statement yet.
- chacha20_poly1305_{seal,open}: parse now; the cut search does not finish in 900 s.

**Entry `sp` alignment (Step J).** `Runs` now assumes `sp ≡ 0 (mod 16)` at entry, as AAPCS64
requires of every caller. The initial state carries it as the fact `16·⌊sp/16⌋ − sp ≥ 0`.
- **Scaled high mask:** `(A + c + m·x) & ~(2^k − 1)`, where `A` has a proved `2^k` alignment fact
  and `m` divides both `2^k` and `c`, is `A + 2^k·⌊(x + c/m)/q⌋` (`m > 0`) or
  `A − 2^k·⌊(x + c/m + q − 1)/q⌋` (`m < 0`), with `q = 2^k/|m|`. Masking commutes with
  congruence mod 2^64 (`floor_cg`), so the value need not be known to be in range.
- **`lsl xd, xm, #k`** (an `orr` from `xzr`) is `2^k·xm` mod 2^64.
- **Symbolic stack pointer:** `stackSymFits` accepts an access when the facts bound the address and
  both stack pointers relative to the entry `sp`, without requiring constant offsets.

`bn_mul_mont` now gets through `sub x22, sp, x5, lsl #3; and x22, x22, #-16; mov sp, x22`
(the frame is `16·⌊(num + 9)/2⌋` bytes) and its first loop. It still fails in the nested
`bp`×`np` loops, which need two-variable invariants, like ChaCha's tail loop.

**Two-counter invariants (Step K).** The sweep is at 73 of 84 with no regressions;
`ChaCha20_ctr32_nohw` is new. All of it is in the search; `Check` and `Sound` are unchanged.
- **Carried and gap facts:** when `generalizeOuterWith` adds a second variable `v1` for an arrival
  whose step is one of its own loop variables `w`, the arrival's facts about `w` are rewritten in
  `v1`, and each existing variable gets the gap candidates `vj − e ≥ 0` and `e − vj ≥ 0`, where
  `e` is its instantiation in terms of `v1`. ChaCha's tail gets `v0 − 64·v1 ≥ 0` and
  `1 ≤ input_len − 64·v1 ≤ 63`.
- **Re-pivoting:** if the existing pivot register is the one that moves, another register that
  holds only that variable becomes the pivot. `instOf` solves pivots in order, substituting the
  variables already solved (the proof does not depend on how the instantiation is found).
- **Rising counters** get the ceiling candidates `g ≤ 0`, `g ≤ −1`, `g ≤ −m`.
- **Frames:** arrivals whose `sp` differs by a constant are never widened together.
- `flagsLiveAcross` scans the whole program, so loop bodies longer than 256 instructions keep
  their compare.

`ChaCha20_ctr32_neon` now gets through its tail and its 512-byte loop but fails in the scalar
loop it re-enters. `bn_mul_mont`'s inner-loop candidates subsume the arrival but their own walk
fails; that is the next thing to look at.

**Per-case invariants (Step L).** A loop whose safety depends on a parity, such as vpaes's
two-block loop that runs on `input_len ≡ 0` or `16 (mod 32)`, gets one invariant per case. The
checker already combines them, because `walk` accepts an arrival when any cut at its pc subsumes
it, and each cut is proved inductive by itself. Two states are in different cases when one has a
fact over `⌊x/2^k⌋` atoms whose negation the other entails. The search never widens or
generalizes across cases, and it ignores such pairs when deciding whether a head is data-driven.
Two more changes were needed:
- **`widen` keeps the better generalization.** When the arriving state carries a loop variable
  left over from a callee's cut, `widen` also tries `generalizeAt` and keeps whichever result
  holds more registers.
- **`entails` retries with the loop variables eliminated last.** Fourier–Motzkin with integer
  tightening depends on elimination order. Showing that the odd case's `x17 ≥ 1` means `x17 ≥ 32`
  needs the quotient atoms tightened before `v` goes. The proof covers any order.

`vpaes_cbc_encrypt` and `vpaes_ctr32_encrypt_blocks` verify.

**Cleanup and speed (Step M).** Same verdicts and reserves on all 83 functions; the sweep takes
693 s instead of 2622 s. Where the time went:
- The search re-walked every cut every round; walks are now cached while the loop heads are
  unchanged.
- After a store, every cell was tested against every region through Fourier–Motzkin. The store's
  host regions are now computed once, and the cheap test runs first: apart by a constant offset,
  or a separate region named in the cell's address.
- `accessOk` tries the regions the address names first; `stackSymFits` skips the after-sp queries
  when sp did not move; `entails` finds facts with an opposite once instead of once per atom.
- The sweep reused nothing from a failing attempt; it now reports the reason from the last
  attempt's cuts.

The hand-written Lean went from 9,530 to 8,656 lines. Most of the cut is in Sound.lean, through
generic closers in step_sound, a shared branch lemma, a width-uniform CmpOk and one lemma for
the vector memory cases. The tools now share one library, and the parser dispatches through
tables.
