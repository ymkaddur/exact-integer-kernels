import Mathlib

/-! Exact action descriptions and the timing of one scalar demand on a finite group. -/
namespace TranslatedKernels

variable {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [Field K]

/-- A coefficient vector and a right multiplication table generate an entire operator. -/
def read (c x : G → K) (i : G) : K := ∑ g, c g * x (i*g)

def probe (z : G) (j : G) : K := if j=z then 1 else 0

theorem probe_recovers (c : G → K) (i g : G) : read c (probe (i*g)) i = c g := by
  simp [read, probe, mul_ite]

/-- One fixed output separates all kernels if every input is admissible. -/
theorem single_reader_exact (c d : G → K) (i : G) :
    (∀ x, read c x i = read d x i) ↔ c=d := by
  constructor
  · intro h
    funext g
    simpa only [probe_recovers] using h (probe (i*g))
  · rintro rfl x
    rfl

theorem early_least [Fintype K] (i : G) :
    IsLeast {n : ℕ | ∃ (send : (G → K) → Fin n) (dec : (G → K) → Fin n → K),
      ∀ c x, dec x (send c) = read c x i} (Fintype.card K ^ Fintype.card G) := by
  classical
  let e := Fintype.equivFinOfCardEq (Fintype.card_fun (α := G) (β := K))
  constructor
  · exact ⟨e,fun x label => read (e.symm label) x i,fun c _ => by simp⟩
  · rintro n ⟨send,dec,ok⟩
    have inj : Function.Injective send := by
      intro c d h
      apply (single_reader_exact c d i).mp
      intro x
      rw [← ok c x, ← ok d x,h]
    simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective send inj

theorem late_least [Fintype K] (i : G) :
    IsLeast {n : ℕ | ∃ (send : (G → K) → (G → K) → Fin n) (dec : (G → K) → Fin n → K),
      ∀ c x, dec x (send c x) = read c x i} (Fintype.card K) := by
  classical
  let e := Fintype.equivFin K
  constructor
  · exact ⟨fun c x => e (read c x i),fun _ a => e.symm a,fun _ _ => by simp⟩
  · rintro n ⟨send,dec,ok⟩
    let x : G → K := probe (i*1)
    let label : K → Fin n := fun u => send (fun _ => u) x
    have ret (u : K) : dec x (label u) = u :=
      (ok (fun _ => u) x).trans (probe_recovers (fun _ => u) i 1)
    have inj : Function.Injective label := by
      intro u v h
      exact (ret u).symm.trans ((congrArg (dec x) h).trans (ret v))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective label inj

omit [Fintype G] [DecidableEq G] in
def shift (g : G) : (G → K) ≃ₗ[K] (G → K) where
  toFun x i := x (i*g)
  invFun x i := x (i*g⁻¹)
  left_inv x := by funext i; simp [mul_assoc]
  right_inv x := by funext i; simp [mul_assoc]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype G] [DecidableEq G] in
theorem shift_comp (g h : G) (x : G → K) : shift g (shift h x) = shift (g*h) x := by
  funext i
  exact congrArg x (mul_assoc i g h)

theorem one_atom (g : G) (x : G → K) (i : G) : read (probe g) x i = shift g x i := by
  simp [read,probe,ite_mul,shift]

end TranslatedKernels
