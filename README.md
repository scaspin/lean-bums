# clams-lean

> **Under development.** This is a work-in-progress port of BUMS to Lean. Theorems, interfaces
> and results change often. BUMS itself, and the playground crates whose `check_mem_safe`
> annotations this project checks, live in
> [scaspin/memory-safe-assembly](https://github.com/scaspin/memory-safe-assembly).

A Lean 4 port of the CLAMS memory-safety contracts (the `check_mem_safe` annotations checked by
BUMS) together with:

- a concrete AArch64 semantics written from Arm's ASL pseudocode and differentially tested
  against real hardware;
- a symbolic checker for AArch64 functions with a machine-checked soundness theorem
  (`ClamsCert.check_sound`);
- a bridge from CLAMS contracts to google/anneal's assembly-boundary validity
  (`ClamsAnneal.safe_run_is_anneal_valid`).

The checker takes an optional certificate: abstract states at chosen program points ("cut points").
It can find those itself (`ClamsCert.search`), so the same checker covers both "certificate
from outside, checked in Lean" and "search inside Lean".

Lean `v4.35.0` (anneal's pin). No `sorry`. The soundness theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`. Nothing uses `native_decide` or `bv_decide`,
since both add a native-evaluation axiom.

## Layout

| Path | What it is |
|---|---|
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Lake project. `Trusted` and `Anneal` are built from `vendor/anneal` via `srcDir`. |
| `fetch-anneal.sh` | Clones google/anneal at the pinned commit `ed461310` into `vendor/anneal` (gitignored). Only `ClamsAnneal` needs it. |
| **`ClamsSpec/`** | **The specification.** Imports only `Init`, so it can sit inside anneal's trusted spec layer. |
| `ClamsSpec/Term.lean` | Contract expressions: `Term`, `Cmp`, exact `Int` semantics for every operator (`Bits.zext/sext/clz`, Euclidean `/` and `%` as in z3). |
| `ClamsSpec/Contract.lean` | `Contract` (regions, entry bindings, cells, element facts, invariants, return conditions, red zone, ...) and `Lowering`, a `StateM` with one function per BUMS builder call (`addRegion`, `addAbstractFrom`, `addInvariant`, `returnThroughPointer`, ...). Per-ISA argument registers, stack slots and callee-saved sets. |
| `ClamsSpec/Meaning.lean` | What a contract means. `Describes θ m` (the entry machine satisfies the contract under valuation `θ`), `Allows` (an access lies in the stack frame or in a declared extent with the right permission), `Returns` (return conditions plus callee-saved registers restored), `Contract.Safe`, and `Contract.SafeOnStack` (`Safe` plus `StackClear`: the callee may use `reserve` bytes below `sp`, and no caller buffer lies there). |
| **`ClamsExamples/`** | |
| `ClamsExamples/Checks.lean` | `decide` sanity checks on the spec: bit operations, argument placement, a small contract. |
| `ClamsExamples/Bignum.lean` | Generated, not hand-written: every `check_mem_safe` contract in `bignum-playground`, emitted by `bums-check --emit-lean` (73 contracts). |
| `ClamsExamples/AwsLc.lean` | Generated the same way from `crypto-playground` (aws-lc, AArch64): 84 contracts. |
| **`ClamsArm/`** | **The machine.** |
| `ClamsArm/Syntax.lean` | AArch64 instruction subset (`Instr`): add/sub (shifted, immediate, with carry), logical, movz/movk, conditional select/compare, madd/msub, umulh/smulh, variable shifts, extr, sbfx/ubfx, rev/rev16/rev32, rbit, clz, loads/stores (offset, pre- and post-index, pairs), vector loads/stores (`vecLoad`/`vecStore`: `ld1`/`st1` lists of up to four registers, and `ldr`/`str`/`ldur`/`stur`/`ldp`/`stp` of q/d/s/h/b registers), vector computation (`vecCompute`) and vector-to-register moves (`vecToGpr`), branches, `bl`, `ret`, `adrp` and the matching `add …@PAGEOFF`/`:lo12:` to a label in the file's data section, and `unknown` for any instruction outside the model. Register 31 is SP or ZR exactly as ASL decides per form. |
| `ClamsArm/Semantics.lean` | `exec : Instr → State → Option (State × List Access)`, following ASL. The program sits at `codeBase` and its data section at `dataBase`. `bl` writes `codeBase + 4·(pc+1)` to x30, `ret` jumps to the instruction x30 addresses, and `adrp`/page-offset `add` produce the page and in-page offset of `dataBase + offset` (the linker's result, not the PC-relative encoding). `unknown` has no semantics: a run that reaches it stops (`AddWithCarry`, `ConditionHolds`, `ShiftReg`, `X[]`/`SP[]`, little-endian memory). UNPREDICTABLE cases (writeback onto the transfer register, `ldp` with equal registers) return `none`. The state has 32 128-bit vector registers. Vector loads and stores move exact bytes (a 16-byte register as two 8-byte halves; narrower loads zero the rest of the register). `vecCompute` and `vecToGpr` have no `exec` semantics. They step through `Havocs` instead: `vecCompute` may set the vector registers to anything and changes nothing else, and `vecToGpr rd` may set `rd` to anything. Every load and store reports an `Access` with the stack pointer the frame rule uses. |
| `ClamsArm/Machine.lean` | Trusted glue for the theorem statement: `view` (machine state as a `MachineView`), `Steps` (finite executions; the `havoc` rule takes a `Havocs` step), `Runs p dataSize entry` (every prefix of a run from `entry`, with its exit state if it reaches a `ret` that leaves the program). Its assumptions about the loaded image: the caller's return address in x30 does not point into the program, and the data section `[dataBase, dataBase + dataSize)` does not wrap around 2^64. `programData dataSize` is the read-only extent of that data section; `view` exposes `dataBase` as the pseudo-register `$data`. |
| `ClamsArm/Parse.lean` | GNU-syntax assembly parser: `%%`-joined lines, labels, `#(16*8)+8` immediate arithmetic, aliases (`mov`, `cmp`, `cset`, `cneg`, `mul`, `lsl #k`/`lsl#k`, ...), Mach-O `@PAGE`/`@PAGEOFF` and ELF `:lo12:` relocations, and `.quad`/`.long`/`.short`/`.byte`/`.align` in data sections, which become the data image. An instruction with a vector operand goes to `vectorInstruction`. Memory forms become `vecLoad`/`vecStore`. A mnemonic on the vector-compute list becomes `vecCompute`, or `vecToGpr` when its destination is a general register. Anything else is an error. Instructions it cannot parse become `unknown` and are listed in `unsupported`. Not trusted: the theorems are about the parsed `Program`. |
| `ClamsArm/Run.lean`, `ClamsArmRun.lean` | Concrete interpreter and the `clams-arm-run` executable used by the difftest. It tabulates the vector registers after each step, because the closure chains it builds otherwise take exponential time. It stops at `vecCompute`, which has no `exec`. |
| **`ClamsCert/`** | **The checker and its proof.** |
| `ClamsCert/Lin.lean` | Affine terms over contract symbols, entry registers, entry `sp`, `codeBase`, `dataBase`, the opaque page `dataPage o` of `dataBase + o`, loop variables `var j`, and Euclidean quotients `quot a d` (`a / d`), with proved evaluation lemmas. |
| `ClamsCert/Facts.lean` | Path facts (affine terms known to be ≥ 0) and `entails`: Fourier–Motzkin elimination with gcd tightening, plus `d·(a/d) ≤ a ≤ d·(a/d) + d − 1` for each quotient atom, proved sound (`entails_sound`). Substitution of loop variables (`Lin.subst`, `Env.instantiate`). |
| `ClamsCert/Mem.lean` | Arithmetic modulo 2^64 (`Cg`) and byte-level memory lemmas: frame, read-after-write (proved bit by bit). |
| `ClamsCert/Check.lean` | The checker. Abstract state: registers as affine terms or unknown, `sp`, 8-byte stack spill slots, path facts, the operands of the last 64-bit `subs`/`cmp`, and per-register upper bounds. The initial facts come from the contract: region bases and length symbols are non-negative, each region fits below 2^64 and within the largest object size, and every `addInvariant` comparison holds. `cbz`/`cbnz` and `b.cond` after a tracked compare add facts to each successor; `lsr #k` and `and #(2^k−1)` of an in-range value give quotients and remainders; `cset` bounds its result by 1. Accesses must fall in the frame or in a declared region, either by constant offset (literal length) or by entailment from the facts (symbolic length). Reads from the data section must lie inside it. A vector access is checked as one access per 8-byte chunk. `vecCompute` leaves the abstract state unchanged, and `vecToGpr` forgets its destination. A register offset (`[xn, xm, lsl #k]` or post-index by `xm`) is `xm·2^k` when `xm` is known. `bl` is followed into the callee with x30 = `codeBase + 4·(pc+1)`. A `ret` whose x30 has that form continues inside the program. A `ret` whose x30 is the entry x30 returns to the caller and must have the callee-saved registers restored. Any other `ret` is rejected. A return to the caller must also meet every return condition, from a constant `x0` or a `cset` bound. `walk` explores the control-flow graph and stops at cut points, where the arriving state must be subsumed by the supplied `Inv`. An `Inv` may name loop variables: `pivots` lists the register whose arriving value each variable takes, and subsumption substitutes those values before comparing registers and entailing the invariant's facts. `check setup p entry cuts : Bool`. |
| `ClamsCert/Search.lean` | Finds cut-point invariants by a fixpoint over back-edge targets (`search`), or also every `stride` instructions outside called subroutines (`searchDense`; a cut inside a subroutine would have to join different return addresses). When the state after one iteration differs from the first arrival by constants, it generalizes: a register with a constant step becomes the loop variable, and every register whose step is a multiple of it becomes an affine function of that variable. Candidate facts about the variable (it has travelled from its start; for a falling counter also `v ≥ 0` and `v ≥ 1`) are then pruned until inductive (Houdini). Cuts downstream of a loop head are rebased onto a register that holds the variable. Otherwise it joins. Untrusted: its output goes through `check`. |
| `ClamsCert/Sound.lean` | **`check_sound : check setup p entry cuts = true → setup.contract.SafeOnStack setup.reserve (programData setup.dataSize) (Runs p setup.dataSize entry)`**, plus `check_of_parts` and `all_append_of` to split a check into separately kernel-checked pieces. |
| **`ClamsAnneal/`** | |
| `ClamsAnneal/Bridge.lean` | Relates `Contract.Safe` to anneal's `asmStackAccessValid` when declared regions are placed on exposed MIR allocations (`declared_access_valid`, `frame_access_valid`, `safe_run_is_anneal_valid`). |
| **`difftest/`** | |
| `difftest/harness.c`, `difftest/difftest.sh` | Runs each function of a suite (`p384`: s2n-bignum; `p256`: aws-lc `p256-armv8-asm`; `b`: aws-lc `bn_add_words`, `bn_sub_words`, `sha1_block_data_order_nohw`, `beeu_mod_inverse_vartime`; `v`: `difftest/vecmem.S`, every vector load/store shape aws-lc uses) natively and in `clams-arm-run` on random inputs and compares the output buffers, and `x0` where it is a result. |
| **`bench/`** | |
| `ClamsBench.lean` (`clams-bench-gen`) | Parses the asm, runs the compiled check and the negative controls, and writes the kernel-check files. |
| `ClamsSweep.lean` (`clams-sweep`) | `clams-sweep ASM_DIR` checks every contract in `ClamsExamples/AwsLc.lean` against the asm and prints the verdict, the smallest stack reserve and the time. For a failure it prints the first failing step. `clams-sweep ASM_DIR SYMBOL` prints the cut points, their facts and the walk from each cut. |
| `bench/run.sh` | Generates the files for a suite (`p384`, `p256`, `bn`, `sha1`, `beeu`, `ghash`, `ghashneon`, `sha256hw`, `mlkemreduce`, `mlkemntt`, `mldsantt`, `aes`, `sha256nohw`, `md5`, `gcm`, `gcm8x` or `vpaes`), then checks each with `lean` under a memory and time guard, reporting wall time, peak memory and the axioms of each `safe` theorem. |

## The theorem

For any `setup = ⟨contract, reserve, dataSize, image, dataAlign⟩`, program `p`, entry pc and cut points:

```
check setup p entry cuts = true →
  ∀ θ m, contract.Describes θ m → contract.StackClear θ m reserve →
  ImageClear contract θ m reserve image.length →
  ∀ b, Runs p dataSize dataAlign image entry m b →
    (∀ a ∈ b.accesses, contract.Allows θ m (programData dataSize θ m) a) ∧
    (∀ exit, b.exit = some exit → contract.Returns θ m exit)
```

Every access lies in the stack frame, in a declared region with the right permission, or (reads
only) in the program's own data section.

`image` is the data section's contents. `Runs` assumes that memory at the data base starts out
holding these bytes. `ImageClear` assumes that the image, if non-empty, overlaps neither
writable declared regions nor the stack frame from `sp − reserve` to `sp + stackArgumentBytes`.
That is what a loader gives for a read-only constant section. With these two assumptions, the
checker reads constants from the image. When `image = []` both assumptions are vacuous, and
`check_sound_without_image` gives the earlier statement:
`contract.SafeOnStack reserve (programData dataSize) (Runs p dataSize dataAlign [] entry)`.

`Runs` also assumes that the data base is a multiple of `2^dataAlign`. The parser sets `dataAlign`
to the largest `.align`/`.p2align`/`.balign` in the data sections, which is the alignment an
assembler gives the section.
`clams-sweep` tries without the image first and uses it only if needed, so only the functions
marked "with data contents" depend on it.

The trusted base is therefore `ClamsSpec`, `ClamsArm/Syntax.lean`, `ClamsArm/Semantics.lean`,
`ClamsArm/Machine.lean` and Lean's kernel. The parser, the search and BUMS are all outside it.

The checker currently handles AArch64 only, with no pointer-array rows. Vector computation is
a havoc step, so a verdict never depends on vector values. Return
conditions are supported for `x0` bounded by constants. It rejects anything else, so the theorem is
not affected.

## Build and run

```
./fetch-anneal.sh
lake build
```

The asm inputs come from the BUMS repository: `bums-check playgrounds/bignum-playground` runs the
playground's build script, which leaves the preprocessed s2n-bignum sources in
`target/bums-check/release/build/bignum-playground-*/out/`. `ClamsExamples/Bignum.lean` is
regenerated with `bums-check playgrounds/bignum-playground --emit-lean FILE`. The aws-lc sources
and `ClamsExamples/AwsLc.lean` come from `crypto-playground` the same way.

```
difftest/difftest.sh p384|p256|b ASM_DIR [SEEDS]
difftest/difftest.sh v difftest [SEEDS]
bench/run.sh p384|p256|bn|sha1|beeu|ghash|ghashneon|sha256hw|mlkemreduce|mlkemntt|mldsantt ASM_DIR [OUT_DIR] [MEM_GB] [TIMEOUT_S] [STRIDE]
```

`bench/run.sh` writes to `bench/out/SUITE/` by default (gitignored).

## Results (Apple M-series, 2026-12-09)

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
`crypto-playground/src/aes.rs` and `ClamsExamples/AwsLc.lean`), because the kernels compute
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


### What the numbers say

- **Straight-line code:** the certificate is empty and searching is free, so the two approaches coincide.
- **Loops:** the deciding factor is how far the kernel has to execute symbolically in one go, not
  how much arithmetic is involved. Lean's kernel evaluates lazily and keeps its reduction cache
  until a declaration ends. A walk of several hundred instructions builds a deeply shared
  unevaluated state and runs out of memory. A certificate with a state every 8–128 instructions
  keeps every walk short. Each piece is its own theorem, so the cache is freed in between and
  checking takes about 30 s at under 3.3 GB.
- **Search inside the kernel:** this needs the long walks, so it does not finish for montinv.
  Doing the search outside (compiled Lean, or BUMS) and checking the result in the kernel is the
  approach that scales. The search itself takes 8–184 ms compiled.
- **Certificate density:** below about 128 instructions, density barely changes time. Between
  stride 8 and stride 128 it changes certificate size 14× and time by about 25%.

## Gotchas

- Use `decide +kernel`. Plain `decide` first evaluates in the elaborator, which is much slower.
- Keep large checks in separate declarations. When combining pieces, nest `++` exactly as the
  combining proof does (`a ++ (b ++ c)` with nested `all_append_of`). With mismatched nesting,
  the definitional-equality check falls back to evaluating the walks.
- When `lean` is killed, its stdout is lost because it is buffered. Bisect by truncating the
  generated file.
