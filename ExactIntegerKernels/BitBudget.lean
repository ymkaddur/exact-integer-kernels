import Mathlib

/-!
# Exact bit budgets of shared-bit codes and refinement schemes

Storage of shared-bit codes: `x`-bit codes, plus `m` shared bits and `n` shift bits per group of
`y` weights, cost `x + (m + n) / y` bits per weight (`bpw`). A general scheme with a `b`-bit base, an
`s`-bit scale per group of `g` weights, and a fraction `f` of weights refined by `r` extra bits plus an
`i`-bit index costs `b + s / g + f (r + i)` bits per weight (`budget`).

All statements are exact rational arithmetic:
* `bpw_examples`: `2 + (1+1)/4 = 5/2` and `4 + (2+2)/8 = 9/2`;
* `one_bit_codes_budget`: 1-bit codes fit in `6/5` bpw iff `y ≥ 5 (m + n)`;
* `one_bit_leaves_one_fifth`: with a 1-bit base, scales, refinements and indices share at most
  `1/5` bpw;
* `fp16_scale_min_group`: a 16-bit scale alone needs groups of at least 80 weights to fit;
* `fp16_scales_128`: with 16-bit scales per 128 weights and a 7-bit index plus 1 refinement bit, at
  most a fraction `3/320` (below 0.94 %) of the weights can be refined within `6/5` bpw.
-/

namespace ExactIntegerKernels

/-- Bits per weight of shared-bit codes. -/
def bpw (x m n y : ℚ) : ℚ := x + (m + n) / y

theorem bpw_examples : bpw 2 1 1 4 = 5 / 2 ∧ bpw 4 2 2 8 = 9 / 2 := by
  unfold bpw; constructor <;> norm_num

/-- 1-bit codes fit in `6/5` bits per weight iff the group size is at least `5 (m + n)`. -/
theorem one_bit_codes_budget (m n y : ℚ) (hy : 0 < y) : bpw 1 m n y ≤ 6 / 5 ↔ 5 * (m + n) ≤ y := by
  unfold bpw
  constructor
  · intro h
    have h' : (m + n) / y ≤ 1 / 5 := by linarith
    rw [div_le_iff₀ hy] at h'
    linarith
  · intro h
    have h' : (m + n) / y ≤ 1 / 5 := by
      rw [div_le_iff₀ hy]; linarith
    linarith

/-- Bits per weight of a base-plus-refinement scheme. -/
def budget (b s g f r i : ℚ) : ℚ := b + s / g + f * (r + i)

/-- With a 1-bit base, at most `1/5` bpw is left for scales, refinements and indices. -/
theorem one_bit_leaves_one_fifth (s g f r i : ℚ) (h : budget 1 s g f r i ≤ 6 / 5) :
    s / g + f * (r + i) ≤ 1 / 5 := by
  unfold budget at h; linarith

/-- A 16-bit scale per group fits in the `1/5` bpw left by a 1-bit base iff the group has at least
80 weights. -/
theorem fp16_scale_min_group (g : ℚ) (hg : 0 < g) : (16 : ℚ) / g ≤ 1 / 5 ↔ 80 ≤ g := by
  rw [div_le_iff₀ hg]
  constructor <;> intro h <;> linarith

/-- 16-bit scales per 128 weights leave `3/40` bpw; with a 7-bit index and one refinement bit, the
refined fraction is at most `3/320`. -/
theorem fp16_scales_128 (f : ℚ) : budget 1 16 128 f 1 7 ≤ 6 / 5 ↔ f ≤ 3 / 320 := by
  unfold budget
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

end ExactIntegerKernels
