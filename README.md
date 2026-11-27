# exact-integer-kernels

Machine-checked arithmetic of integer kernels built from bit shifts, in Lean 4 with Mathlib.

Low-bit quantized operands are often rebuilt in native integer width by appending shared bits,
shifting and saturating. This repository proves exactly what those integer operations compute,
including when they are exact (no rounding, no saturation), how shifts compose, the size of the
rounding error, and the exact bits-per-weight accounting of the stored codes.

Every statement below is proved by the Lean kernel. No file contains `sorry`, and every theorem
depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Labels: **[L]** new theorem or construction proved in Lean; **[L-known]** Lean formalization of a known result; **refuted** counterexample proved in Lean; **open** precise statement not resolved here.

## Contents

| Module | Statement | Status |
|--------|-----------|--------|
| `ShiftReduction` | `R d v = ⌊v / 2^d⌋ = v >>> d` | [L-known] |
| | `R a (R b v) = R (a + b) v`: consecutive shifts fuse into one | [L-known] |
| | `R d (2^l z) = 2^(l-d) z` for `d ≤ l` (exact), and `R d (2^l z) = R (d - l) z` for `d ≥ l` | [L-known] |
| | `0 ≤ v - 2^d R d v < 2^d` (truncation), and round-to-nearest error `≤ 2^(d-1)` | [L-known] |
| `SharedBitCodes` | `z = 2^m q + a` with an `x`-bit code `q` and `a ∈ [0, 2^m)` is an `(x+m)`-bit signed integer | [L-known] |
| | exact decoding `q = z / 2^m`, `a = z % 2^m`, and injectivity of `(q, a) ↦ z` | [L-known] |
| | the kernel `clip_t(⌊⌊2^l z / 2^r⌋ / 2^δ⌋)` equals `clip_t(⌊2^l z / 2^(r+δ)⌋)` | [L-known] |
| | effective factor law: if `r + δ ≤ l` and the value fits in `t` bits, the kernel is exactly `2^(l-r-δ) z` | [L] |
| | if `r + δ ≥ l`, the kernel is one floor shift of `z` by `r + δ - l` bits, then saturation | [L] |
| `GroupCorrection` | `∑ (ρ q_k + r_g(k)) ξ_k = ρ ∑ q_k ξ_k + ∑_g r_g ∑_(k∈g) ξ_k` in any commutative ring | [L-known] |
| | product count `K + K/y` for `K` weights in groups of `y` | [L-known] |
| `BitBudget` | storage `x + (m + n)/y` bits per weight; `2 + 2/4 = 5/2`, `4 + 4/8 = 9/2` | [L-known] |
| | 1-bit codes fit in `6/5` bpw iff `y ≥ 5(m + n)` | [L] |
| | with a 1-bit base, scales, refinements and indices share at most `1/5` bpw | [L] |
| | a 16-bit scale fits in that `1/5` bpw iff groups have at least 80 weights | [L] |
| | 16-bit scales per 128 weights, a 7-bit index and 1 refinement bit allow at most a fraction `3/320` of refined weights | [L] |

Open questions, not addressed here:

- **open**: tight error bounds for chains of kernels when saturation is active.
- **open**: the choice of `(m, n, y)` that minimizes reconstruction error at a fixed bit budget. That
  depends on the weight distribution, which these exact laws do not model.

## Reproduce

```bash
lake exe cache get   # prebuilt Mathlib
lake build
scripts/audit.sh     # #print axioms for every theorem; fails on sorry, warnings or extra axioms
```

Pinned toolchain: `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`
(commit `0df444a360eaa60ab8c11dca51a86af692955474`).

## Related work

Shared-bit codes and shift-and-clip kernels of this form appear in *Shifter Quantization: Compact
Representations for Native Integer Computation* (arXiv:2611.33080). That paper evaluates them
empirically. This repository is independent of it and proves the exact laws.

## License

MIT
