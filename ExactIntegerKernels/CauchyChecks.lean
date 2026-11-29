import Mathlib

/-! Finite-field checks of a positional vector by reciprocal evaluation. -/

namespace CauchyChecks

open Polynomial
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K]

def sample (s : Finset K) (v : K → K) (x : K) : K := ∑ j ∈ s, v j / (x-j)

def numerator (s : Finset K) (v : K → K) : K[X] :=
  ∑ j ∈ s, C (v j) * ∏ k ∈ s.erase j, (X-C k)

theorem pole_value (s : Finset K) (v : K → K) {i : K} (hi : i ∈ s) :
    (numerator s v).eval i = v i * ∏ k ∈ s.erase i, (i-k) := by
  classical
  simp only [numerator, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    have him : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
    rw [Finset.prod_eq_zero him (sub_self i), mul_zero]
  · exact fun h => (h hi).elim

theorem degree_bound (s : Finset K) (v : K → K) :
    (numerator s v).natDegree ≤ s.card-1 := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simp [Finset.card_erase_of_mem hi]

theorem numerator_nonzero {s : Finset K} {v : K → K} {i : K} (hi : i ∈ s) (hv : v i ≠ 0) :
    numerator s v ≠ 0 := by
  intro hz
  have h := pole_value s v hi
  rw [hz, eval_zero] at h
  exact mul_ne_zero hv (Finset.prod_ne_zero_iff.mpr fun k hk =>
    sub_ne_zero.mpr (Finset.mem_erase.mp hk).1.symm) h.symm

theorem clear_denominators (s : Finset K) (v : K → K) {x : K} (hx : x ∉ s) :
    (numerator s v).eval x = sample s v x * ∏ j ∈ s, (x-j) := by
  classical
  simp only [numerator, sample, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hni : x-i ≠ 0 := sub_ne_zero.mpr fun he => hx (by simpa only [he] using hi)
  rw [← Finset.prod_erase_mul _ _ hi]
  field_simp [hni]

/-- A nonzero difference supported on s vanishes at at most s.card - 1 nonpoles. -/
theorem zero_count {s t : Finset K} {v : K → K} (outside : ∀ x ∈ t, x ∉ s)
    (nz : ∃ i ∈ s, v i ≠ 0) :
    (t.filter fun x => sample s v x = 0).card ≤ s.card-1 := by
  classical
  obtain ⟨i, hi, hv⟩ := nz
  have subset : (t.filter fun x => sample s v x = 0) ⊆ (numerator s v).roots.toFinset := by
    intro x hx
    obtain ⟨ht,hzero⟩ := Finset.mem_filter.mp hx
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots (numerator_nonzero hi hv)).mpr
    rw [IsRoot, clear_denominators s v (outside x ht), hzero, zero_mul]
  exact (Finset.card_le_card subset).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (degree_bound s v)))

omit [DecidableEq K] in
theorem sample_sub (s : Finset K) (u v : K → K) (x : K) :
    sample s (fun j => u j-v j) x = sample s u x - sample s v x := by
  simp only [sample, sub_div, Finset.sum_sub_distrib]

/-- Two explanations of the same received word, each with at most e corrupt coordinates,
agree at every source position if the number of checks covers the candidate support plus 2e. -/
theorem unique_with_corrupt_checks {s t : Finset K} {u v received : K → K} {e : ℕ}
    (outside : ∀ x ∈ t, x ∉ s) (size : s.card+2*e ≤ t.card)
    (hu : (t.filter fun x => sample s u x ≠ received x).card ≤ e)
    (hv : (t.filter fun x => sample s v x ≠ received x).card ≤ e) :
    ∀ i ∈ s, u i = v i := by
  classical
  intro i hi
  by_contra hne
  let agree := t.filter fun x => sample s (fun j => u j-v j) x = 0
  let badU := t.filter fun x => sample s u x ≠ received x
  let badV := t.filter fun x => sample s v x ≠ received x
  have bound : agree.card ≤ s.card-1 := zero_count outside ⟨i,hi,sub_ne_zero.mpr hne⟩
  have cover : t ⊆ (agree ∪ badU) ∪ badV := by
    intro x hx
    by_cases hux : sample s u x = received x
    · by_cases hvx : sample s v x = received x
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hx, by rw [sample_sub, hux, hvx, sub_self]⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hvx⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hux⟩))
  have hcount := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  change badU.card ≤ e at hu
  change badV.card ≤ e at hv
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i,hi⟩
  omega

end
end CauchyChecks
