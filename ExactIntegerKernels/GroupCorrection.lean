import Mathlib

/-!
# Group-correction identity for code-domain dot products

Weights of the form `w_k = ρ q_k + r_(g k)`, a per-weight integer code `q_k` with a common factor `ρ`
plus a correction `r_g` shared by the group `g = g k`, give the exact identity

`∑_k w_k ξ_k = ρ ∑_k q_k ξ_k + ∑_g r_g (∑_(k ∈ g) ξ_k)`.

So a dot product against such weights costs one code product per weight plus one correction
product per group, and the weights never need to be materialized. The identity holds in any
commutative ring, in particular over `ℤ`: it is an exact law of the integer kernel, not an
approximation. `group_correction_counts` records the product count `K + G` for `K` weights in `G`
groups.
-/

namespace ExactIntegerKernels

open Finset

/-- The exact group-correction identity. -/
theorem group_correction {K G α : Type*} [Fintype K] [Fintype G] [DecidableEq G] [CommRing α]
    (ρ : α) (q ξ : K → α) (r : G → α) (g : K → G) :
    ∑ k, (ρ * q k + r (g k)) * ξ k =
      ρ * ∑ k, q k * ξ k + ∑ j, r j * ∑ k ∈ univ.filter (fun k => g k = j), ξ k := by
  simp only [add_mul, sum_add_distrib, mul_sum, mul_assoc]
  congr 1
  rw [← sum_fiberwise univ g (fun k => r (g k) * ξ k)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k hk => ?_
  rw [(mem_filter.mp hk).2]

/-- Product count of the corrected form: with `G` groups of `y` weights (`K = y G`), the code
products and the correction products total `K + G = K + K / y`. -/
theorem group_correction_counts (y G : ℕ) (hy : 0 < y) : y * G + G = y * G + y * G / y := by
  rw [Nat.mul_div_cancel_left G hy]

end ExactIntegerKernels
