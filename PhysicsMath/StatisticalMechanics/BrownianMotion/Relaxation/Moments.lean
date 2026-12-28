module

public import PhysicsMath.Mathematics.QuadraticGrowth
public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.InvarianceStrongFriction
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Relaxation.Contraction

/-!
# The Boltzmann distribution of a uniformly convex potential

If `F = -∇U` and `(∇U(x) - ∇U(y))·(x - y) ≥ λ|x - y|²` with `λ > 0`, the potential grows at least
quadratically. Therefore `e^{-U/T}` is integrable, so that the Boltzmann distribution `∝ e^{-U/T}`
exists, and all its moments are finite.

## Physical assumptions
None. The potential is an input that is of class `C¹` and uniformly convex, `T > 0`.

## Main results
- `integrable_boltzmannWeight_of_uniformlyConvex`
- `integrable_norm_pow_positionGibbs`

## References
- D. Bakry, M. Émery, *Diffusions hypercontractives*, Lecture Notes in Mathematics **1123**, 177
  (1985)
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {d : ℕ} {U : (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → Fin d → ℝ} {T lam : ℝ}

/-- The derivative of the potential in terms of the force: `dU(x) v = -F(x)·v`. -/
theorem fderiv_apply_eq_neg_sum_force (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1))
    (x v : Fin d → ℝ) : fderiv ℝ U x v = -∑ i, F x i * v i := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, hFU]
  ring

/-- **A uniformly convex potential grows at least quadratically**:
`U(x) ≥ U(0) - F(0)·x + λ|x|²/2`. -/
theorem le_potential_of_uniformlyConvex (hU : Differentiable ℝ U)
    (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) (hc : IsUniformlyConvexForce lam F)
    (x : Fin d → ℝ) : U 0 + ∑ i, -F 0 i * x i + lam / 2 * ∑ i, x i ^ 2 ≤ U x := by
  have h := add_fderiv_add_le_of_fderiv_monotone (lam := lam) hU (fun x y => ?_) x
  · simp only [fderiv_apply_eq_neg_sum_force hFU 0, ← Finset.sum_neg_distrib] at h
    simpa only [neg_mul] using h
  have heq : fderiv ℝ U x (x - y) - fderiv ℝ U y (x - y)
      = -∑ i, (F x i - F y i) * (x i - y i) := by
    simp only [fderiv_apply_eq_neg_sum_force hFU, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [heq]
  linear_combination hc x y

/-- The moments of the Boltzmann weight of a uniformly convex potential are finite. -/
theorem integrable_norm_pow_mul_boltzmannWeight (hT : 0 < T) (hlam : 0 < lam)
    (hU : ContDiff ℝ 1 U) (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1))
    (hc : IsUniformlyConvexForce lam F) (n : ℕ) :
    Integrable fun x => ‖x‖ ^ n * boltzmannWeight T U x := by
  have h := integrable_norm_pow_mul_exp_neg (V := fun x => U x / T)
    (hU.continuous.div_const T) (a := lam / (2 * T)) (c := U 0 / T)
    (b := fun i => -F 0 i / T) (by positivity) (fun x => ?_) n
  · simpa only [boltzmannWeight, neg_div] using h
  have h := div_le_div_of_nonneg_right
    (le_potential_of_uniformlyConvex (hU.differentiable one_ne_zero) hFU hc x) hT.le
  have hsum : ∑ i, -F 0 i / T * x i = (∑ i, -F 0 i * x i) / T := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  linear_combination h

/-- **The Boltzmann distribution of a uniformly convex potential exists**: `e^{-U/T}` is
integrable. -/
theorem integrable_boltzmannWeight_of_uniformlyConvex (hT : 0 < T) (hlam : 0 < lam)
    (hU : ContDiff ℝ 1 U) (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1))
    (hc : IsUniformlyConvexForce lam F) : Integrable (boltzmannWeight T U) := by
  simpa using integrable_norm_pow_mul_boltzmannWeight hT hlam hU hFU hc 0

/-- **The Boltzmann distribution of a uniformly convex potential has all moments.** -/
theorem integrable_norm_pow_positionGibbs (hT : 0 < T) (hlam : 0 < lam) (hU : ContDiff ℝ 1 U)
    (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1)) (hc : IsUniformlyConvexForce lam F)
    (n : ℕ) : Integrable (fun x => ‖x‖ ^ n) (positionGibbs T U) := by
  refine (integrable_tilted_iff
    (integrable_boltzmannWeight_of_uniformlyConvex hT hlam hU hFU hc) _).2 ?_
  simp only [smul_eq_mul, mul_comm (Real.exp _)]
  exact integrable_norm_pow_mul_boltzmannWeight hT hlam hU hFU hc n

end PhysicsMath.StatisticalMechanics.BrownianMotion
