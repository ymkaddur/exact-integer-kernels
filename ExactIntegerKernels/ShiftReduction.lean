import Mathlib

/-!
# Floor shift reduction on integers

`R d v = ⌊v / 2^d⌋`, the arithmetic right shift by `d` bits.

* `R_eq_shiftRight`: `R d v = v >>> d`.
* `R_R`: reductions compose additively, `R a (R b v) = R (a + b) v`, so two consecutive shifts can
  always be fused into one.
* `R_two_pow_mul`, `R_align`, `R_two_pow_mul_ge`: a reduction is exact on multiples of `2^d`, and
  aligning by `l` bits then reducing by `d` bits is an exact multiplication by `2^(l - d)` when
  `d ≤ l`, and a single floor reduction by `d - l` bits otherwise.
* `R_sandwich`, `R_error`: the floor sandwich and the one-sided truncation error
  `0 ≤ v - 2^d R d v < 2^d`.
* `RN_error`: round-to-nearest `RN d v = R d (v + 2^(d-1))` has error at most `2^(d-1)`.
-/

namespace ExactIntegerKernels

/-- Floor reduction by `d` bits: `R d v = ⌊v / 2^d⌋`. -/
def R (d : ℕ) (v : ℤ) : ℤ := v / 2 ^ d

/-- `R d v` is the arithmetic right shift `v >>> d`. -/
theorem R_eq_shiftRight (d : ℕ) (v : ℤ) : R d v = v >>> d :=
  (Int.shiftRight_eq_div_pow v d).symm

/-- Reductions compose additively. -/
theorem R_R (a b : ℕ) (v : ℤ) : R a (R b v) = R (a + b) v := by
  unfold R
  rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add, add_comm]

/-- A reduction by `d` bits is exact on multiples of `2^d`. -/
theorem R_two_pow_mul (d : ℕ) (z : ℤ) : R d (2 ^ d * z) = z := by
  unfold R
  exact Int.mul_ediv_cancel_left z (by positivity)

/-- Aligning by `l` bits then reducing by `d ≤ l` bits multiplies exactly by `2^(l - d)`. -/
theorem R_align (l d : ℕ) (h : d ≤ l) (z : ℤ) : R d (2 ^ l * z) = 2 ^ (l - d) * z := by
  have e : (2 : ℤ) ^ l * z = 2 ^ d * (2 ^ (l - d) * z) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
  rw [e, R_two_pow_mul]

/-- Aligning by `l` bits then reducing by `d ≥ l` bits is one floor reduction by `d - l` bits. -/
theorem R_two_pow_mul_ge (l d : ℕ) (h : l ≤ d) (z : ℤ) : R d (2 ^ l * z) = R (d - l) z := by
  have e : d = (d - l) + l := by omega
  calc R d (2 ^ l * z) = R ((d - l) + l) (2 ^ l * z) := by rw [← e]
    _ = R (d - l) (R l (2 ^ l * z)) := (R_R _ _ _).symm
    _ = R (d - l) z := by rw [R_two_pow_mul]

/-- Floor sandwich: `2^d R d v ≤ v < 2^d R d v + 2^d`. -/
theorem R_sandwich (d : ℕ) (v : ℤ) : 2 ^ d * R d v ≤ v ∧ v < 2 ^ d * R d v + 2 ^ d := by
  unfold R
  have hp : (0 : ℤ) < 2 ^ d := by positivity
  have h1 := Int.ediv_mul_le v hp.ne'
  have h2 := Int.lt_ediv_add_one_mul_self v hp
  constructor
  · linarith [mul_comm (v / 2 ^ d) (2 ^ d)]
  · linarith [show (v / 2 ^ d + 1) * 2 ^ d = 2 ^ d * (v / 2 ^ d) + 2 ^ d by ring]

/-- One-sided truncation error: `0 ≤ v - 2^d R d v < 2^d`. -/
theorem R_error (d : ℕ) (v : ℤ) : 0 ≤ v - 2 ^ d * R d v ∧ v - 2 ^ d * R d v < 2 ^ d := by
  obtain ⟨h1, h2⟩ := R_sandwich d v
  constructor <;> linarith

/-- Round to nearest by `d` bits: `RN d v = R d (v + 2^(d-1))`. -/
def RN (d : ℕ) (v : ℤ) : ℤ := R d (v + 2 ^ (d - 1))

/-- Round to nearest has error at most `2^(d-1)` for `d ≥ 1`. -/
theorem RN_error (d : ℕ) (hd : 1 ≤ d) (v : ℤ) : |2 ^ d * RN d v - v| ≤ 2 ^ (d - 1) := by
  obtain ⟨h1, h2⟩ := R_sandwich d (v + 2 ^ (d - 1))
  have e : (2 : ℤ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  unfold RN
  rw [e] at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith

end ExactIntegerKernels
