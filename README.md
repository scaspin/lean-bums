# lean-bums

> **Under development.** Interfaces, theorems and results change often.

A Lean 4 port of [BUMS](https://github.com/scaspin/memory-safe-assembly), the memory-safety checker
for hand-written assembly. It has three parts:

- **Contracts.** The CLAMS contracts BUMS checks (`check_mem_safe` annotations), with their meaning.
- **AArch64 semantics.** Written from Arm's ASL pseudocode and differentially tested against hardware.
- **A proved checker.** `ClamsCert.check_sound`: if `check` accepts a function, every run that
  starts in a state the contract describes accesses only the stack frame, declared regions, or (for
  reads) its own data section, and returns with callee-saved registers restored.

No `sorry`. The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Layout

| Path | Contents |
|---|---|
| `src/ClamsSpec` | Contracts and what they mean. Imports only `Init`. |
| `src/ClamsArm` | AArch64 syntax, semantics, runs, and an (untrusted) assembly parser. |
| `src/ClamsCert` | The checker, the loop-invariant search, and the soundness proof. |
| `src/ClamsExamples` | Contracts generated from the BUMS playgrounds (`bums-check --emit-lean`). |
| `tools/` | Executables: `clams-sweep`, `clams-bridge`, `clams-bench-gen`, `clams-arm-run`. |
| `bench/`, `difftest/` | Kernel-check benchmarks; differential tests against hardware. |
| `notes/` | [Design and theorem](notes/design.md), [results](notes/results.md), [kernel checking](notes/kernel-checking.md), [BUMS bridge](notes/bridge.md). |

Trusted: `src/ClamsSpec`, `src/ClamsArm/{Syntax,Semantics,Machine}.lean` and Lean's kernel.

## Build

```
lake build
```

## Run

The assembly comes from the BUMS repository: running `bums-check` on a playground leaves the
preprocessed sources in `target/bums-check/release/build/<playground>-*/out/`.

```
lake exe clams-sweep ASM_DIR             # check every aws-lc contract
lake exe clams-sweep ASM_DIR SYMBOL      # cut points and the first failing step for one function
lake exe clams-bridge ASM_DIR CUTS_DIR   # check with loop invariants from bums-check --emit-cuts
bench/run.sh SUITE ASM_DIR               # kernel-check a suite under a memory and time guard
difftest/difftest.sh SUITE ASM_DIR       # compare the semantics with the hardware
```

## Optional: anneal

`src/ClamsAnneal` relates a safe run to google/anneal's assembly-boundary validity. Nothing else
depends on it. To build it, run `src/ClamsAnneal/fetch-anneal.sh` and then `lake build ClamsAnneal`.

## Status

The compiled checker verifies 70 of the 84 aws-lc AArch64 contracts. See
[notes/results.md](notes/results.md).
