import Mathlib

/-!
# Shared-bit codes and the shift-and-clip integer kernel

A low-bit signed code `q` (an `x`-bit integer) and an `m`-bit value `a` shared by a group of weights
reconstruct the native-width operand `z = 2^m q + a`. The integer kernel aligns by `l` bits, reduces
by a per-group shift `r` and a final shift `δ`, and saturates to `t` bits:
`P = clip_t (⌊⌊2^l z / 2^r⌋ / 2^δ⌋)`.

* `recon_range`: `z` is an `(x + m)`-bit signed integer;
* `recon_decode`, `recon_injective`: `q = z / 2^m` and `a = z % 2^m`, so the reconstruction loses
  nothing and the code is recovered exactly from the operand;
* `kernel_fuse`: the two reductions fuse into one shift by `r + δ`;
* `kernel_exact`: when `r + δ ≤ l` and the result fits in `t` bits, the kernel is the exact product
  `2^(l - r - δ) z` (no rounding, no saturation): the effective factor law;
* `kernel_floor`: when `r + δ ≥ l`, the kernel is a single floor shift of `z` by `r + δ - l` bits,
  followed by the clip.
-/

namespace ExactIntegerKernels

/-- Floor reduction by `d` bits (as in `ShiftReduction`; restated so the module stands alone). -/
def Rs (d : ℕ) (v : ℤ) : ℤ := v / 2 ^ d

theorem Rs_Rs (a b : ℕ) (v : ℤ) : Rs a (Rs b v) = Rs (a + b) v := by
  unfold Rs
  rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add, add_comm]

theorem Rs_two_pow_mul (d : ℕ) (z : ℤ) : Rs d (2 ^ d * z) = z := by
  unfold Rs
  exact Int.mul_ediv_cancel_left z (by positivity)

/-- Shared-bit reconstruction of the native operand: `z = 2^m q + a`. -/
def recon (m : ℕ) (q a : ℤ) : ℤ := 2 ^ m * q + a

/-- With `-2^(x-1) ≤ q < 2^(x-1)` and `0 ≤ a < 2^m`, the operand satisfies
`-2^(x+m-1) ≤ z < 2^(x+m-1)`. -/
theorem recon_range (x m : ℕ) (hx : 1 ≤ x) {q a : ℤ}
    (hq : -2 ^ (x - 1) ≤ q ∧ q < 2 ^ (x - 1)) (ha : 0 ≤ a ∧ a < 2 ^ m) :
    -2 ^ (x + m - 1) ≤ recon m q a ∧ recon m q a < 2 ^ (x + m - 1) := by
  have e : (2 : ℤ) ^ (x + m - 1) = 2 ^ m * 2 ^ (x - 1) := by
    rw [← pow_add]; congr 1; omega
  have hm : (0 : ℤ) < 2 ^ m := by positivity
  unfold recon
  rw [e]
  have hq1 : q + 1 ≤ 2 ^ (x - 1) := Int.add_one_le_iff.mpr hq.2
  have l1 := mul_le_mul_of_nonneg_left hq.1 hm.le
  have l2 := mul_le_mul_of_nonneg_left hq1 hm.le
  constructor
  · nlinarith
  · nlinarith

/-- Exact decoding: the code is `z / 2^m` and the shared value is `z % 2^m`. -/
theorem recon_decode (m : ℕ) (q : ℤ) {a : ℤ} (ha : 0 ≤ a ∧ a < 2 ^ m) :
    recon m q a / 2 ^ m = q ∧ recon m q a % 2 ^ m = a := by
  unfold recon
  have hp : (0 : ℤ) < 2 ^ m := by positivity
  exact (Int.ediv_emod_unique hp).mpr ⟨by ring, ha.1, ha.2⟩

/-- The reconstruction is injective on codes with shared values in `[0, 2^m)`. -/
theorem recon_injective (m : ℕ) {q a q' a' : ℤ} (ha : 0 ≤ a ∧ a < 2 ^ m)
    (ha' : 0 ≤ a' ∧ a' < 2 ^ m) (h : recon m q a = recon m q' a') : q = q' ∧ a = a' := by
  obtain ⟨h1, h2⟩ := recon_decode m q ha
  obtain ⟨h1', h2'⟩ := recon_decode m q' ha'
  rw [h] at h1 h2
  exact ⟨h1.symm.trans h1', h2.symm.trans h2'⟩

/-- Saturation to the `t`-bit signed range `[-2^(t-1), 2^(t-1) - 1]`. -/
def clip (t : ℕ) (v : ℤ) : ℤ := max (-2 ^ (t - 1)) (min v (2 ^ (t - 1) - 1))

/-- Saturation is the identity on the representable range. -/
theorem clip_of_mem {t : ℕ} {v : ℤ} (h1 : -2 ^ (t - 1) ≤ v) (h2 : v ≤ 2 ^ (t - 1) - 1) :
    clip t v = v := by
  unfold clip
  rw [min_eq_left h2, max_eq_right h1]

/-- The integer kernel: align by `l`, reduce by `r` then by `δ`, saturate to `t` bits. -/
def kernel (t l r δ : ℕ) (z : ℤ) : ℤ := clip t (Rs δ (Rs r (2 ^ l * z)))

/-- The two reductions fuse into one shift by `r + δ`. -/
theorem kernel_fuse (t l r δ : ℕ) (z : ℤ) : kernel t l r δ z = clip t (Rs (r + δ) (2 ^ l * z)) := by
  unfold kernel
  rw [Rs_Rs, add_comm]

/-- Effective factor law: if `r + δ ≤ l` and `2^(l - r - δ) z` fits in `t` bits, the kernel is that
exact product, with no rounding and no saturation. -/
theorem kernel_exact (t l r δ : ℕ) (z : ℤ) (h : r + δ ≤ l)
    (h1 : -2 ^ (t - 1) ≤ 2 ^ (l - (r + δ)) * z) (h2 : 2 ^ (l - (r + δ)) * z ≤ 2 ^ (t - 1) - 1) :
    kernel t l r δ z = 2 ^ (l - (r + δ)) * z := by
  have e : (2 : ℤ) ^ l * z = 2 ^ (r + δ) * (2 ^ (l - (r + δ)) * z) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
  rw [kernel_fuse, e, Rs_two_pow_mul, clip_of_mem h1 h2]

/-- When `r + δ ≥ l`, the kernel is one floor shift of `z` by `r + δ - l` bits, then the clip. -/
theorem kernel_floor (t l r δ : ℕ) (z : ℤ) (h : l ≤ r + δ) :
    kernel t l r δ z = clip t (Rs (r + δ - l) z) := by
  have e : r + δ = (r + δ - l) + l := by omega
  rw [kernel_fuse]
  congr 1
  calc Rs (r + δ) (2 ^ l * z) = Rs ((r + δ - l) + l) (2 ^ l * z) := by rw [← e]
    _ = Rs (r + δ - l) (Rs l (2 ^ l * z)) := (Rs_Rs _ _ _).symm
    _ = Rs (r + δ - l) z := by rw [Rs_two_pow_mul]

/-- Worked instance: alignment `l = 2`, group shift `r = 1`, final shift `δ = 1`, 8-bit target. The
effective factor is `2^(2 - 1 - 1) = 1`, so the operands `-3, -1, 1, 3` pass through unchanged. -/
theorem kernel_instance :
    kernel 8 2 1 1 (-3) = -3 ∧ kernel 8 2 1 1 (-1) = -1 ∧ kernel 8 2 1 1 1 = 1 ∧
      kernel 8 2 1 1 3 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end ExactIntegerKernels
