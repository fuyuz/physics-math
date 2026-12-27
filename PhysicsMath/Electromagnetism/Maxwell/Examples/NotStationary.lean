module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.Electromagnetism.Maxwell.ThreeVector

/-!
# Example: a potential that is not stationary

The scalar potential `φ = x²` has `∇ · E = -2`, so it does not make the vacuum action stationary.
The principle of stationary action therefore restricts the potential: it does not hold for every
smooth potential.

## Main results
- `not_isStationary_quadratic`: `φ = x²` is not stationary for `J = 0`
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Maxwell

/-- The potential `A_μ = (x², 0, 0, 0)`, where `x = x¹`. -/
noncomputable def quadraticPotential : Potential :=
  fun x => Pi.single 0 (x 1 ^ 2)

theorem partialDeriv_comp_apply_one {f : ℝ → ℝ} {f' : ℝ} {x : FourVector}
    (hf : HasDerivAt f f' (x 1)) (μ : Fin 4) :
    partialDeriv μ (fun y => f (y 1)) x = f' * (Pi.single μ 1 : Fin 4 → ℝ) 1 := by
  have h := hf.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x)
  rw [partialDeriv, show (fun y : FourVector => f (y 1)) = f ∘ fun y => y 1 from rfl, h.fderiv]
  simp

theorem electricField_quadratic (x : FourVector) :
    electricField quadraticPotential x = ![-(2 * x 1), 0, 0] := by
  have h : ∀ μ : Fin 4, partialDeriv μ (fun y => quadraticPotential y 0) x
      = 2 * x 1 * (Pi.single μ 1 : Fin 4 → ℝ) 1 := by
    intro μ
    simp only [quadraticPotential, Pi.single_eq_same]
    exact partialDeriv_comp_apply_one (f := fun s => s ^ 2)
      (by simpa using hasDerivAt_pow 2 (x 1)) μ
  have h0 : ∀ i : Fin 3, (fun y => quadraticPotential y i.succ) = fun _ => 0 := fun i =>
    funext fun y => Pi.single_eq_of_ne (Fin.succ_ne_zero i) _
  funext i
  simp only [electricField, fieldStrength, h0, h, partialDeriv_const, zero_sub]
  fin_cases i <;> simp

/-- The potential `φ = x²` does not make the vacuum action stationary. -/
theorem not_isStationary_quadratic : ¬IsStationary 0 quadraticPotential := by
  intro h
  have h0 := h.gauss 0
  have hfun : ∀ i : Fin 3, (fun y => electricField quadraticPotential y i)
      = fun y => (![-(2 * y 1), 0, 0] : Fin 3 → ℝ) i := fun i =>
    funext fun y => congrFun (electricField_quadratic y) i
  have hd : partialDeriv 1 (fun y : FourVector => -(2 * y 1)) 0 = -2 := by
    have hder : HasDerivAt (fun s : ℝ => -(2 * s)) (-2) ((0 : FourVector) 1) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).fun_neg
    simpa using partialDeriv_comp_apply_one hder 1
  simp [spatialDiv, hfun, chargeDensity, Fin.sum_univ_three, hd] at h0

end PhysicsMath.Electromagnetism.Maxwell
