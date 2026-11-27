import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-! An integer output row uses a single indexed input, a coefficient and an offset. -/
namespace AffineRows

structure Code (I O : Type*) where
  source : O → I
  scale : O → ℤ
  offset : O → ℤ

def act {I O : Type*} (c : Code I O) (x : I → ℤ) (o : O) : ℤ :=
  c.scale o * x (c.source o) + c.offset o

def compose {I J O : Type*} (c : Code J O) (b : Code I J) : Code I O where
  source o := b.source (c.source o)
  scale o := c.scale o * b.scale (c.source o)
  offset o := c.scale o * b.offset (c.source o) + c.offset o

theorem act_compose {I J O : Type*} (c : Code J O) (b : Code I J) (x : I → ℤ) :
    act (compose c b) x = act c (act b x) := by
  funext o
  simp only [act,compose]
  ring

theorem accumulator_bound {I O : Type*} (c : Code I O) (x : I → ℤ) (o : O) :
    |act c x o| ≤ |c.scale o| * |x (c.source o)| + |c.offset o| := by
  simpa [act,abs_mul] using abs_add_le (c.scale o * x (c.source o)) (c.offset o)

/-- The sum of two independent coordinates has no single-source affine code. -/
theorem two_sources_required :
    ¬ ∃ i : Bool, ∃ a b : ℤ, ∀ x : Bool → ℤ, x false + x true = a*x i+b := by
  rintro ⟨i,a,b,h⟩
  have hz := h (fun _ => 0)
  simp at hz
  cases i with
  | false =>
    have he := h (fun z => if z then 1 else 0)
    simp [← hz] at he
  | true =>
    have he := h (fun z => if z then 0 else 1)
    simp [← hz] at he

end AffineRows
