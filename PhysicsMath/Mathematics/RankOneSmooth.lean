module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The operator `|a⟩⟨b|` depends smoothly on `a` and `b`

Pure mathematics; no physical assumption is used.

## Main results
- `contDiff_rankOne`
-/

@[expose] public section

open InnerProductSpace
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `|a x⟩⟨b x|` is as smooth in `x` as `a` and `b`. -/
theorem contDiff_rankOne {n : ℕ∞ω} {a b : X → H} (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) :
    ContDiff ℝ n fun x => rankOne ℂ (a x) (b x) := by
  have h : IsBoundedBilinearMap ℝ fun p : H × H => rankOne ℂ p.1 p.2 :=
    { add_left := fun x y z => by simp
      smul_left := fun c x y => by
        rw [← Complex.coe_smul c x, map_smul, smul_apply, Complex.coe_smul]
      add_right := fun x y z => by simp
      smul_right := fun c x y => by
        rw [← Complex.coe_smul c y, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
      bound := ⟨1, one_pos, fun x y => by rw [one_mul, norm_rankOne]⟩ }
  exact h.contDiff.comp (ha.prodMk hb)

end PhysicsMath.Mathematics
