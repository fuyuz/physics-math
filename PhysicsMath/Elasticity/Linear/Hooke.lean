module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.Elasticity.Linear.Basic

/-!
# Hooke's law

The stress is the derivative of the strain energy with respect to the displacement gradient. For the
energy of an isotropic body it is `isotropicStress lam mu G = lam (tr G) 1 + mu (G + Gᵀ)`. No
physical assumption is used.

## Main results
- `hasDerivAt_hookeEnergy`: the derivative of `W` at `G` in the direction `H` is `σ_ij H_ij`

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §2, §4
-/

@[expose] public section

open PhysicsMath.ContinuumMechanics
open scoped Matrix

namespace PhysicsMath.Elasticity.Linear

/-- The energy is a polynomial of degree two in the step `s` along `H`. -/
theorem hookeEnergy_add_smul (lam mu : ℝ) (G H : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) :
    hookeEnergy lam mu (G + s • H)
      = hookeEnergy lam mu G + s * (∑ i, ∑ j, isotropicStress lam mu G i j * H i j)
        + s ^ 2 * hookeEnergy lam mu H := by
  simp only [hookeEnergy, strain, isotropicStress, Matrix.trace_fin_three, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul,
    Fin.sum_univ_three, Fin.reduceEq, ite_true, ite_false]
  ring

/-- **Hooke's law**: the derivative of the strain energy at `G` in the direction `H` is
`∑_ij σ_ij H_ij` with the stress `σ = isotropicStress lam mu G`. -/
theorem hasDerivAt_hookeEnergy (lam mu : ℝ) (G H : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ => hookeEnergy lam mu (G + s • H))
      (∑ i, ∑ j, isotropicStress lam mu G i j * H i j) 0 := by
  rw [funext (hookeEnergy_add_smul lam mu G H)]
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
      (∑ i, ∑ j, isotropicStress lam mu G i j * H i j)).const_add (hookeEnergy lam mu G)).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (hookeEnergy lam mu H))

end PhysicsMath.Elasticity.Linear
