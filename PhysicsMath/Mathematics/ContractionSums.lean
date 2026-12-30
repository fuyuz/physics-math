module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# A sum over two index sets of a product of two contractions

`∑_{x,y} (∑_α s_α f_α(x) g_α(y)) (∑_β s_β f'_β(x) g'_β(y))` factorizes for each pair `α, β` into a
sum over `x` and a sum over `y`.

## Main results
- `sum_contraction_mul`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- A sum over two index sets of a product of two contractions factorizes. -/
theorem sum_contraction_mul {κ X Y R : Type*} [Fintype κ] [Fintype X] [Fintype Y] [CommSemiring R]
    (s : κ → R) (f f' : κ → X → R) (g g' : κ → Y → R) :
    ∑ x, ∑ y, (∑ α, s α * f α x * g α y) * (∑ β, s β * f' β x * g' β y)
      = ∑ α, ∑ β, s α * s β * (∑ x, f α x * f' β x) * (∑ y, g α y * g' β y) := by
  have h : ∀ x y, (∑ α, s α * f α x * g α y) * (∑ β, s β * f' β x * g' β y)
      = ∑ α, ∑ β, s α * s β * (f α x * f' β x) * (g α y * g' β y) := fun x y => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hfac : ∀ α β, s α * s β * (∑ x, f α x * f' β x) * (∑ y, g α y * g' β y)
      = ∑ x, ∑ y, s α * s β * (f α x * f' β x) * (g α y * g' β y) := fun α β => by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [h, hfac, ← Fintype.sum_prod_type']
  exact Finset.sum_bij' (fun z _ => (z.2.2.1, z.2.2.2, z.1, z.2.1))
    (fun z _ => (z.2.2.1, z.2.2.2, z.1, z.2.1)) (by simp) (by simp) (by simp) (by simp) (by simp)

end PhysicsMath.Mathematics
