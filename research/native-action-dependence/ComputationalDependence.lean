import Std

namespace Nexus.ComputationalDependence

def laneAction (ordinary endpoint value : Int) : Int :=
  if value = -128 then endpoint * value else ordinary * value

def ordinaryPart (value : Int) : Int := if value = -128 then 0 else value
def endpointPart (value : Int) : Int := if value = -128 then value else 0

/-- Signed byte negation may wrap at -128. Preserve the two coefficients separately. -/
theorem laneAction_split (a b x : Int) :
    laneAction a b x = a * ordinaryPart x + b * endpointPart x := by
  by_cases h : x = -128 <;> simp [laneAction, ordinaryPart, endpointPart, h]

/-- A transfer within one accumulator class is safe if it preserves both integer sums. -/
theorem twoLaneTrace_eq (a b x y x' y' : Int)
    (ho : ordinaryPart x + ordinaryPart y = ordinaryPart x' + ordinaryPart y')
    (he : endpointPart x + endpointPart y = endpointPart x' + endpointPart y') :
    laneAction a b x + laneAction a b y = laneAction a b x' + laneAction a b y' := by
  simp only [laneAction_split]
  have ho' := congrArg (fun q => a * q) ho
  have he' := congrArg (fun q => b * q) he
  simp only [Int.mul_add] at ho' he'
  omega

variable {World Obs Program Output : Type}

/-- Programs include their online queries and their resource contract. One program must
work across the entire fiber that the paid prefix leaves unresolved. -/
theorem controller_iff_common_success
    (observe : World → Obs) (success : World → Program → Prop) :
    (∃ run : Obs → Program, ∀ w, success w (run (observe w))) ↔
    (∀ s, ∃ p, ∀ w, observe w = s → success w p) := by
  classical
  constructor
  · intro ⟨run, safe⟩ s
    refine ⟨run s, ?_⟩
    intro w hw
    rw [← hw]
    exact safe w
  · intro cover
    exact ⟨fun s => Classical.choose (cover s),
      fun w => Classical.choose_spec (cover (observe w)) w rfl⟩

/-- For three indistinguishable worlds, successive pair tests all pass while the
common success set is empty. Success of program p in world w means p ≠ w. -/
theorem pairs_do_not_ensure_common_success :
    (∀ w₁ w₂ : Fin 3, ∃ p : Fin 3, p ≠ w₁ ∧ p ≠ w₂) ∧
      ¬ (∃ p : Fin 3, ∀ w : Fin 3, p ≠ w) := by
  decide

/-- An exact readout cannot discard a distinction that changes the protected output. -/
theorem no_readout_of_colliding_worlds (observe : World → Obs) (target : World → Output)
    (x y : World) (ho : observe x = observe y) (ht : target x ≠ target y) :
    ¬ (∃ readout : Obs → Output, ∀ w, readout (observe w) = target w) := by
  intro ⟨readout, correct⟩
  apply ht
  rw [← correct x, ← correct y, ho]

/-- An unobserved scalar coefficient with allowed values 0 and 1 already forces a query
for nonzero activation. Integer identity, before finite-precision scheduling. -/
theorem all_weights_independent_iff_zero (active : Int) :
    (∀ a b : Int, a * active = b * active) ↔ active = 0 := by
  constructor
  · intro h
    have collision := h 1 0
    simpa using collision
  · intro h
    simp [h]

#print axioms laneAction_split
#print axioms twoLaneTrace_eq
#print axioms controller_iff_common_success
#print axioms pairs_do_not_ensure_common_success
#print axioms no_readout_of_colliding_worlds
#print axioms all_weights_independent_iff_zero

end Nexus.ComputationalDependence
