# Kernel checking

What it costs to check certificates with `decide +kernel`, and how to keep it affordable.

## What the numbers say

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
