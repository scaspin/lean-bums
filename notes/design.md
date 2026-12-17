# Design

The modules, the soundness theorem and what is trusted.

## Modules

| Path | What it is |
|---|---|
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Lake project. Lean `v4.35.0`. |
| **`src/ClamsSpec/`** | **The specification.** Imports only `Init`. |
| `src/ClamsSpec/Term.lean` | Contract expressions: `Term`, `Cmp`, exact `Int` semantics for every operator (`Bits.zext/sext/clz`, Euclidean `/` and `%` as in z3). |
| `src/ClamsSpec/Contract.lean` | `Contract` (regions, entry bindings, cells, element facts, invariants, return conditions, red zone, ...) and `Lowering`, a `StateM` with one function per BUMS builder call (`addRegion`, `addAbstractFrom`, `addInvariant`, `returnThroughPointer`, ...). Per-ISA argument registers, stack slots and callee-saved sets. |
| `src/ClamsSpec/Meaning.lean` | What a contract means. `Describes θ m` (the entry machine satisfies the contract under valuation `θ`), `Allows` (an access lies in the stack frame or in a declared extent with the right permission), `Returns` (return conditions plus callee-saved registers restored), `Contract.Safe`, and `Contract.SafeOnStack` (`Safe` plus `StackClear`: the callee may use `reserve` bytes below `sp`, and no caller buffer lies there). |
| **`src/ClamsExamples/`** | |
| `src/ClamsExamples/Checks.lean` | `decide` sanity checks on the spec: bit operations, argument placement, a small contract. |
| `src/ClamsExamples/Bignum.lean` | Generated, not hand-written: every `check_mem_safe` contract in `bignum-playground`, emitted by `bums-check --emit-lean` (73 contracts). |
| `src/ClamsExamples/AwsLc.lean` | Generated the same way from `crypto-playground` (aws-lc, AArch64): 84 contracts. |
| **`src/ClamsArm/`** | **The machine.** |
| `src/ClamsArm/Syntax.lean` | AArch64 instruction subset (`Instr`): add/sub (shifted, immediate, with carry), logical, movz/movk, conditional select/compare, madd/msub, umulh/smulh, variable shifts, extr, sbfx/ubfx, rev/rev16/rev32, rbit, clz, loads/stores (offset, pre- and post-index, pairs), vector loads/stores (`vecLoad`/`vecStore`: `ld1`/`st1` lists of up to four registers, and `ldr`/`str`/`ldur`/`stur`/`ldp`/`stp` of q/d/s/h/b registers), vector computation (`vecCompute`) and vector-to-register moves (`vecToGpr`), branches, `bl`, `ret`, `adrp` and the matching `add …@PAGEOFF`/`:lo12:` to a label in the file's data section, and `unknown` for any instruction outside the model. Register 31 is SP or ZR exactly as ASL decides per form. |
| `src/ClamsArm/Semantics.lean` | `exec : Instr → State → Option (State × List Access)`, following ASL. The program sits at `codeBase` and its data section at `dataBase`. `bl` writes `codeBase + 4·(pc+1)` to x30, `ret` jumps to the instruction x30 addresses, and `adrp`/page-offset `add` produce the page and in-page offset of `dataBase + offset` (the linker's result, not the PC-relative encoding). `unknown` has no semantics: a run that reaches it stops (`AddWithCarry`, `ConditionHolds`, `ShiftReg`, `X[]`/`SP[]`, little-endian memory). UNPREDICTABLE cases (writeback onto the transfer register, `ldp` with equal registers) return `none`. The state has 32 128-bit vector registers. Vector loads and stores move exact bytes (a 16-byte register as two 8-byte halves; narrower loads zero the rest of the register). `vecCompute` and `vecToGpr` have no `exec` semantics. They step through `Havocs` instead: `vecCompute` may set the vector registers to anything and changes nothing else, and `vecToGpr rd` may set `rd` to anything. Every load and store reports an `Access` with the stack pointer the frame rule uses. |
| `src/ClamsArm/Machine.lean` | Trusted glue for the theorem statement: `view` (machine state as a `MachineView`), `Steps` (finite executions; the `havoc` rule takes a `Havocs` step), `Runs p dataSize entry` (every prefix of a run from `entry`, with its exit state if it reaches a `ret` that leaves the program). Its assumptions about the loaded image: the caller's return address in x30 does not point into the program, and the data section `[dataBase, dataBase + dataSize)` does not wrap around 2^64, and `sp` is 16-byte aligned at entry (AAPCS64). `programData dataSize` is the read-only extent of that data section; `view` exposes `dataBase` as the pseudo-register `$data`. |
| `src/ClamsArm/Parse.lean` | GNU-syntax assembly parser: `%%`-joined lines, labels, `#(16*8)+8` immediate arithmetic, aliases (`mov`, `cmp`, `cset`, `cneg`, `mul`, `lsl #k`/`lsl#k`, ...), Mach-O `@PAGE`/`@PAGEOFF` and ELF `:lo12:` relocations, and `.quad`/`.long`/`.short`/`.byte`/`.align` in data sections, which become the data image. The same directives inside `.text` (a constant table between functions) are moved into the data image, aligned to the pending `.align`, with their labels, so `adr`/`adrp` to them resolve to the data base. An instruction with a vector operand goes to `vectorInstruction`. Memory forms become `vecLoad`/`vecStore`. A mnemonic on the vector-compute list becomes `vecCompute`, or `vecToGpr` when its destination is a general register. Anything else is an error. Instructions it cannot parse become `unknown` and are listed in `unsupported`. Not trusted: the theorems are about the parsed `Program`. |
| `src/ClamsArm/Run.lean`, `tools/ArmRun.lean` | Concrete interpreter and the `clams-arm-run` executable used by the difftest. It tabulates the vector registers after each step, because the closure chains it builds otherwise take exponential time. It stops at `vecCompute`, which has no `exec`. |
| **`src/ClamsCert/`** | **The checker and its proof.** |
| `src/ClamsCert/Lin.lean` | Affine terms over contract symbols, entry registers, entry `sp`, `codeBase`, `dataBase`, the opaque page `dataPage o` of `dataBase + o`, loop variables `var j`, and Euclidean quotients `quot a d` (`a / d`), with proved evaluation lemmas. |
| `src/ClamsCert/Facts.lean` | Path facts (affine terms known to be ≥ 0) and `entails`: Fourier–Motzkin elimination with gcd tightening, plus `d·(a/d) ≤ a ≤ d·(a/d) + d − 1` for each quotient atom, proved sound (`entails_sound`). Substitution of loop variables (`Lin.subst`, `Env.instantiate`). |
| `src/ClamsCert/Mem.lean` | Arithmetic modulo 2^64 (`Cg`) and byte-level memory lemmas: frame, read-after-write (proved bit by bit). |
| `src/ClamsCert/Check.lean` | The checker. Abstract state: registers as affine terms or unknown, `sp`, 8-byte stack spill slots, path facts, the operands of the last 64-bit `subs`/`cmp`, and per-register upper bounds. The initial facts come from the contract: region bases and length symbols are non-negative, each region fits below 2^64 and within the largest object size, and every `addInvariant` comparison holds. `cbz`/`cbnz` and `b.cond` after a tracked compare add facts to each successor; `lsr #k` and `and #(2^k−1)` of an in-range value give quotients and remainders; `cset` bounds its result by 1. Accesses must fall in the frame or in a declared region, either by constant offset (literal length) or by entailment from the facts (symbolic length). Reads from the data section must lie inside it. A vector access is checked as one access per 8-byte chunk. `vecCompute` leaves the abstract state unchanged, and `vecToGpr` forgets its destination. A register offset (`[xn, xm, lsl #k]` or post-index by `xm`) is `xm·2^k` when `xm` is known. `bl` is followed into the callee with x30 = `codeBase + 4·(pc+1)`. A `ret` whose x30 has that form continues inside the program. A `ret` whose x30 is the entry x30 returns to the caller and must have the callee-saved registers restored. Any other `ret` is rejected. A return to the caller must also meet every return condition, from a constant `x0` or a `cset` bound. `walk` explores the control-flow graph and stops at cut points, where the arriving state must be subsumed by the supplied `Inv`. An `Inv` may name loop variables: `pivots` lists the register whose arriving value each variable takes, and subsumption substitutes those values before comparing registers and entailing the invariant's facts. `check setup p entry cuts : Bool`. |
| `src/ClamsCert/Search.lean` | Finds cut-point invariants by a fixpoint over back-edge targets (`search`), or also every `stride` instructions outside called subroutines (`searchDense`; a cut inside a subroutine would have to join different return addresses). When the state after one iteration differs from the first arrival by constants, it generalizes: a register with a constant step becomes the loop variable, and every register whose step is a multiple of it becomes an affine function of that variable. Candidate facts about the variable (it has travelled from its start; for a falling counter also `v ≥ 0` and `v ≥ 1`) are then pruned until inductive (Houdini). Cuts downstream of a loop head are rebased onto a register that holds the variable. Otherwise it joins. Untrusted: its output goes through `check`. |
| `src/ClamsCert/Sound.lean` | **`check_sound : check setup p entry cuts = true → setup.contract.SafeOnStack setup.reserve (programData setup.dataSize) (Runs p setup.dataSize entry)`**, plus `check_of_parts` and `all_append_of` to split a check into separately kernel-checked pieces. |
| **`difftest/`** | |
| `difftest/harness.c`, `difftest/difftest.sh` | Runs each function of a suite (`p384`: s2n-bignum; `p256`: aws-lc `p256-armv8-asm`; `b`: aws-lc `bn_add_words`, `bn_sub_words`, `sha1_block_data_order_nohw`, `beeu_mod_inverse_vartime`; `v`: `difftest/vecmem.S`, every vector load/store shape aws-lc uses) natively and in `clams-arm-run` on random inputs and compares the output buffers, and `x0` where it is a result. |
| **`tools/`, `bench/`** | |
| `tools/BenchGen.lean` (`clams-bench-gen`) | Parses the asm, runs the compiled check and the negative controls, and writes the kernel-check files. |
| `tools/Sweep.lean` (`clams-sweep`) | `clams-sweep ASM_DIR` checks every contract in `src/ClamsExamples/AwsLc.lean` against the asm and prints the verdict, the smallest stack reserve and the time. For a failure it prints the first failing step. `clams-sweep ASM_DIR SYMBOL` prints the cut points, their facts and the walk from each cut. |
| `bench/run.sh` | Generates the files for a suite (`p384`, `p256`, `bn`, `sha1`, `beeu`, `ghash`, `ghashneon`, `sha256hw`, `mlkemreduce`, `mlkemntt`, `mldsantt`, `aes`, `sha256nohw`, `md5`, `gcm`, `gcm8x` or `vpaes`), then checks each with `lean` under a memory and time guard, reporting wall time, peak memory and the axioms of each `safe` theorem. |

### Optional: anneal

`src/ClamsAnneal` is not part of the checker or its theorem and is not built by default.
`src/ClamsAnneal/fetch-anneal.sh` clones google/anneal at the pinned commit `ed461310` into
`vendor/anneal` (gitignored), and the lakefile builds its `Trusted` and `Anneal` libraries from
there for `lake build ClamsAnneal`.

| Path | What it is |
|---|---|
| `src/ClamsAnneal/Bridge.lean` | Relates `Contract.Safe` to anneal's `asmStackAccessValid` when declared regions are placed on exposed MIR allocations (`declared_access_valid`, `frame_access_valid`, `safe_run_is_anneal_valid`). |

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
assembler gives the section. It also assumes that `sp` is a multiple of 16 at entry, which the
AArch64 procedure call standard (AAPCS64) requires of every caller.
`clams-sweep` tries without the image first and uses it only if needed, so only the functions
marked "with data contents" depend on it.

The trusted base is therefore `ClamsSpec`, `src/ClamsArm/Syntax.lean`, `src/ClamsArm/Semantics.lean`,
`src/ClamsArm/Machine.lean` and Lean's kernel. The parser, the search and BUMS are all outside it.

The checker currently handles AArch64 only, with no pointer-array rows. Vector computation is
a havoc step, so a verdict never depends on vector values. Return
conditions are supported for `x0` bounded by constants. It rejects anything else, so the theorem is
not affected.
