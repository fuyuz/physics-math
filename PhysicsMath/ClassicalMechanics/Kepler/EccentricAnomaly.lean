module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Kepler's equation

For an eccentricity `|e| < 1` Kepler's equation `u - e sin u = M` has exactly one solution `u` for
every mean anomaly `M`. This **eccentric anomaly** is a differentiable function of `M` with
derivative `1/(1 - e cos u)`. No physics is used in this file.

## Main results
- `eccentricAnomaly_kepler`: `u - e sin u = M`
- `hasDerivAt_eccentricAnomaly`: the derivative
- `eccentricAnomaly_add_int_mul_two_pi`: `u(M + 2πn) = u(M) + 2πn`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §15
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.ClassicalMechanics.Kepler

variable {e : ℝ}

/-- `1 - e cos u` is positive for `|e| < 1`. -/
theorem one_sub_mul_cos_pos (he : |e| < 1) (u : ℝ) : 0 < 1 - e * cos u := by
  have h : |e * cos u| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one u)).trans_lt he
  linarith [le_abs_self (e * cos u)]

/-- The derivative of the left side of Kepler's equation. -/
theorem hasDerivAt_sub_mul_sin (e u : ℝ) :
    HasDerivAt (fun u => u - e * sin u) (1 - e * cos u) u :=
  (hasDerivAt_id u).sub ((hasDerivAt_sin u).const_mul e)

/-- For `|e| < 1` the left side of Kepler's equation increases strictly. -/
theorem strictMono_sub_mul_sin (he : |e| < 1) : StrictMono fun u => u - e * sin u :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_sub_mul_sin e) (one_sub_mul_cos_pos he)

/-- The left side of Kepler's equation takes every value. -/
theorem surjective_sub_mul_sin (e : ℝ) : Function.Surjective fun u => u - e * sin u := by
  have hb : ∀ u, |e * sin u| ≤ |e| := fun u => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one u)
  refine Continuous.surjective (by fun_prop) ?_ ?_
  · have hle : ∀ u, u + -|e| ≤ u - e * sin u := fun u => by
      linarith [(le_abs_self _).trans (hb u)]
    exact tendsto_atTop_mono hle (tendsto_atTop_add_const_right _ _ tendsto_id)
  · have hle : ∀ u, u - e * sin u ≤ u + |e| := fun u => by
      linarith [(neg_le_abs _).trans (hb u)]
    exact tendsto_atBot_mono hle (tendsto_atBot_add_const_right _ _ tendsto_id)

open scoped Classical in
/-- The **eccentric anomaly** `u`: the solution of Kepler's equation `u - e sin u = M`. It has this
meaning for `|e| < 1`; otherwise it is defined to be `0`. -/
noncomputable def eccentricAnomaly (e M : ℝ) : ℝ :=
  if h : |e| < 1 then
    ((strictMono_sub_mul_sin h).orderIsoOfSurjective _ (surjective_sub_mul_sin e)).symm M
  else 0

/-- **Kepler's equation**: `u - e sin u = M`. -/
theorem eccentricAnomaly_kepler (he : |e| < 1) (M : ℝ) :
    eccentricAnomaly e M - e * sin (eccentricAnomaly e M) = M := by
  rw [eccentricAnomaly, dite_eq_left he]
  exact StrictMono.orderIsoOfSurjective_self_symm_apply
    (fun u => u - e * sin u) (strictMono_sub_mul_sin he) (surjective_sub_mul_sin e) M

/-- The solution of Kepler's equation is unique. -/
theorem eccentricAnomaly_eq (he : |e| < 1) {u M : ℝ} (h : u - e * sin u = M) :
    eccentricAnomaly e M = u :=
  (strictMono_sub_mul_sin he).injective ((eccentricAnomaly_kepler he M).trans h.symm)

/-- The eccentric anomaly is a continuous function of the mean anomaly. -/
theorem continuous_eccentricAnomaly (he : |e| < 1) : Continuous (eccentricAnomaly e) := by
  unfold eccentricAnomaly
  simp only [dite_eq_left he]
  exact OrderIso.continuous _

/-- `du/dM = 1/(1 - e cos u)`. -/
theorem hasDerivAt_eccentricAnomaly (he : |e| < 1) (M : ℝ) :
    HasDerivAt (eccentricAnomaly e) (1 - e * cos (eccentricAnomaly e M))⁻¹ M :=
  HasDerivAt.of_local_left_inverse (continuous_eccentricAnomaly he).continuousAt
    (hasDerivAt_sub_mul_sin e _) (one_sub_mul_cos_pos he _).ne'
    (Eventually.of_forall (eccentricAnomaly_kepler he))

/-- After one period `2π` of the mean anomaly the eccentric anomaly has grown by `2π`. -/
theorem eccentricAnomaly_add_int_mul_two_pi (he : |e| < 1) (M : ℝ) (n : ℤ) :
    eccentricAnomaly e (M + n * (2 * π)) = eccentricAnomaly e M + n * (2 * π) := by
  refine eccentricAnomaly_eq he ?_
  rw [sin_add_int_mul_two_pi]
  linear_combination eccentricAnomaly_kepler he M

end PhysicsMath.ClassicalMechanics.Kepler
