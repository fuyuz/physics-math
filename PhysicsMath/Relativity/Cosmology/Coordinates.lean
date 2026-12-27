module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhysicsMath.Mathematics.PseudoRiemannian.Calculus

/-!
# Partial derivatives of functions of the coordinates `(x⁰, r, θ, φ)`

Lemmas for the components of symmetric metrics, which are products of functions of one coordinate.
Pure calculus; no physical assumption is used.

## Main results
- `partialDeriv_coord`: the partial derivatives of `F (y k)`
- `partialDeriv_coord_mul`, `partialDeriv_coord_mul₃`: the same for products of such functions

## References
- R. M. Wald, *General Relativity*, §3.4
-/

@[expose] public section

open PhysicsMath.Mathematics

namespace PhysicsMath.Relativity.Cosmology

variable {n : ℕ} {y : Fin n → ℝ} {F G K : ℝ → ℝ} {F' G' K' : ℝ} {i j k : Fin n}

private theorem hasFDerivAt_coord (hF : HasDerivAt F F' (y k)) :
    HasFDerivAt (fun z : Fin n → ℝ => F (z k))
      (F' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) y :=
  hF.comp_hasFDerivAt y (hasFDerivAt_apply k y)

/-- `∂_c F (y^k)` is `F'` for `c = k` and vanishes otherwise. -/
theorem partialDeriv_coord (hF : HasDerivAt F F' (y k)) (c : Fin n) :
    partialDeriv c (fun z => F (z k)) y = if c = k then F' else 0 := by
  rw [partialDeriv, (hasFDerivAt_coord hF).fderiv]
  simp [Pi.single_apply, eq_comm]

/-- The product rule for `F (y^i) G (y^j)`. -/
theorem partialDeriv_coord_mul (hF : HasDerivAt F F' (y i)) (hG : HasDerivAt G G' (y j))
    (c : Fin n) :
    partialDeriv c (fun z => F (z i) * G (z j)) y
      = (if c = i then F' else 0) * G (y j) + F (y i) * (if c = j then G' else 0) := by
  rw [partialDeriv_mul (hasFDerivAt_coord hF).differentiableAt
    (hasFDerivAt_coord hG).differentiableAt, partialDeriv_coord hF, partialDeriv_coord hG]

/-- The product rule for `F (y^i) G (y^j) K (y^k)`. -/
theorem partialDeriv_coord_mul₃ (hF : HasDerivAt F F' (y i)) (hG : HasDerivAt G G' (y j))
    (hK : HasDerivAt K K' (y k)) (c : Fin n) :
    partialDeriv c (fun z => F (z i) * G (z j) * K (z k)) y
      = ((if c = i then F' else 0) * G (y j) + F (y i) * (if c = j then G' else 0)) * K (y k)
        + F (y i) * G (y j) * (if c = k then K' else 0) := by
  rw [partialDeriv_mul (f := fun z => F (z i) * G (z j)) (g := fun z => K (z k))
    ((hasFDerivAt_coord hF).differentiableAt.fun_mul (hasFDerivAt_coord hG).differentiableAt)
    (hasFDerivAt_coord hK).differentiableAt, partialDeriv_coord_mul hF hG, partialDeriv_coord hK]

end PhysicsMath.Relativity.Cosmology
