module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The hyperbolic form of Kepler's equation

For an eccentricity `e > 1` and a number `σ` with `|σ| ≤ 1` the equation
`e sinh u + σ u = M` has exactly one solution `u` for every `M`. This **hyperbolic anomaly** is a
differentiable function of `M` with derivative `1/(e cosh u + σ)`, and it tends to `±∞` with `M`.
No physics is used in this file.

## Main results
- `hyperbolicAnomaly_kepler`: `e sinh u + σ u = M`
- `hasDerivAt_hyperbolicAnomaly`: the derivative
- `tendsto_hyperbolicAnomaly_atTop`, `tendsto_hyperbolicAnomaly_atBot`
- `tendsto_tanh_atTop`, `tendsto_tanh_atBot`, `tendsto_inv_cosh_atTop`, `tendsto_inv_cosh_atBot`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §15
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.ClassicalMechanics.Scattering

variable {e σ : ℝ}

/-- `e cosh u + σ` is positive for `e > 1` and `|σ| ≤ 1`. -/
theorem mul_cosh_add_pos (he : 1 < e) (hσ : |σ| ≤ 1) (u : ℝ) : 0 < e * cosh u + σ := by
  have h1 : e * 1 ≤ e * cosh u := mul_le_mul_of_nonneg_left (one_le_cosh u) (by linarith)
  have h2 := neg_le_of_abs_le hσ
  linarith

/-- The derivative of the left side of the equation. -/
theorem hasDerivAt_mul_sinh_add (e σ u : ℝ) :
    HasDerivAt (fun u => e * sinh u + σ * u) (e * cosh u + σ) u := by
  have h := ((hasDerivAt_sinh u).const_mul e).add ((hasDerivAt_id u).const_mul σ)
  rw [mul_one] at h
  exact h

theorem strictMono_mul_sinh_add (he : 1 < e) (hσ : |σ| ≤ 1) :
    StrictMono fun u => e * sinh u + σ * u :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_mul_sinh_add e σ) (mul_cosh_add_pos he hσ)

theorem surjective_mul_sinh_add (he : 1 < e) (hσ : |σ| ≤ 1) :
    Function.Surjective fun u => e * sinh u + σ * u := by
  have he1 : 0 < e - 1 := sub_pos.2 he
  have hσu : ∀ u, |σ * u| ≤ |u| := fun u => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hσ
  refine Continuous.surjective (by fun_prop) ?_ ?_
  · have hle : ∀ᶠ u in atTop, (e - 1) * u ≤ e * sinh u + σ * u := by
      filter_upwards [eventually_ge_atTop 0] with u hu
      have h1 : e * u ≤ e * sinh u :=
        mul_le_mul_of_nonneg_left (self_le_sinh_iff.2 hu) (by linarith)
      have h2 := neg_le_of_abs_le ((hσu u).trans_eq (abs_of_nonneg hu))
      linarith
    exact tendsto_atTop_mono' _ hle (tendsto_id.const_mul_atTop he1)
  · have hle : ∀ᶠ u in atBot, e * sinh u + σ * u ≤ (e - 1) * u := by
      filter_upwards [eventually_le_atBot 0] with u hu
      have h1 : e * sinh u ≤ e * u :=
        mul_le_mul_of_nonneg_left (sinh_le_self_iff.2 hu) (by linarith)
      have h2 := le_of_abs_le ((hσu u).trans_eq (abs_of_nonpos hu))
      linarith
    exact tendsto_atBot_mono' _ hle (tendsto_id.const_mul_atBot he1)

open scoped Classical in
/-- The **hyperbolic anomaly** `u`: the solution of `e sinh u + σ u = M`. It has this meaning for
`e > 1` and `|σ| ≤ 1`; otherwise it is defined to be `0`. -/
noncomputable def hyperbolicAnomaly (e σ M : ℝ) : ℝ :=
  if h : 1 < e ∧ |σ| ≤ 1 then
    ((strictMono_mul_sinh_add h.1 h.2).orderIsoOfSurjective _
      (surjective_mul_sinh_add h.1 h.2)).symm M
  else 0

theorem hyperbolicAnomaly_eq_symm (he : 1 < e) (hσ : |σ| ≤ 1) :
    hyperbolicAnomaly e σ = ((strictMono_mul_sinh_add he hσ).orderIsoOfSurjective _
      (surjective_mul_sinh_add he hσ)).symm := by
  funext M
  exact dite_eq_left ⟨he, hσ⟩

/-- **The equation** `e sinh u + σ u = M`. -/
theorem hyperbolicAnomaly_kepler (he : 1 < e) (hσ : |σ| ≤ 1) (M : ℝ) :
    e * sinh (hyperbolicAnomaly e σ M) + σ * hyperbolicAnomaly e σ M = M := by
  rw [hyperbolicAnomaly_eq_symm he hσ]
  exact StrictMono.orderIsoOfSurjective_self_symm_apply (fun u => e * sinh u + σ * u)
    (strictMono_mul_sinh_add he hσ) (surjective_mul_sinh_add he hσ) M

/-- The solution is unique. -/
theorem hyperbolicAnomaly_eq (he : 1 < e) (hσ : |σ| ≤ 1) {u M : ℝ}
    (h : e * sinh u + σ * u = M) : hyperbolicAnomaly e σ M = u :=
  (strictMono_mul_sinh_add he hσ).injective ((hyperbolicAnomaly_kepler he hσ M).trans h.symm)

theorem continuous_hyperbolicAnomaly (he : 1 < e) (hσ : |σ| ≤ 1) :
    Continuous (hyperbolicAnomaly e σ) := by
  rw [hyperbolicAnomaly_eq_symm he hσ]
  exact OrderIso.continuous _

/-- `du/dM = 1/(e cosh u + σ)`. -/
theorem hasDerivAt_hyperbolicAnomaly (he : 1 < e) (hσ : |σ| ≤ 1) (M : ℝ) :
    HasDerivAt (hyperbolicAnomaly e σ) (e * cosh (hyperbolicAnomaly e σ M) + σ)⁻¹ M :=
  HasDerivAt.of_local_left_inverse (continuous_hyperbolicAnomaly he hσ).continuousAt
    (hasDerivAt_mul_sinh_add e σ _) (mul_cosh_add_pos he hσ _).ne'
    (Eventually.of_forall (hyperbolicAnomaly_kepler he hσ))

theorem tendsto_hyperbolicAnomaly_atTop (he : 1 < e) (hσ : |σ| ≤ 1) :
    Tendsto (hyperbolicAnomaly e σ) atTop atTop := by
  rw [hyperbolicAnomaly_eq_symm he hσ]
  exact OrderIso.tendsto_atTop _

theorem tendsto_hyperbolicAnomaly_atBot (he : 1 < e) (hσ : |σ| ≤ 1) :
    Tendsto (hyperbolicAnomaly e σ) atBot atBot := by
  rw [hyperbolicAnomaly_eq_symm he hσ]
  exact OrderIso.tendsto_atBot _

/-! ### Limits of hyperbolic functions -/

theorem tendsto_cosh_atTop : Tendsto cosh atTop atTop := by
  refine tendsto_atTop_mono (fun x => ?_) (tendsto_exp_atTop.atTop_div_const two_pos)
  rw [cosh_eq]
  have := (exp_pos (-x)).le
  linarith

theorem tendsto_inv_cosh_atTop : Tendsto (fun x => (cosh x)⁻¹) atTop (𝓝 0) :=
  tendsto_cosh_atTop.inv_tendsto_atTop

theorem tendsto_inv_cosh_atBot : Tendsto (fun x => (cosh x)⁻¹) atBot (𝓝 0) := by
  have h := tendsto_inv_cosh_atTop.comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, cosh_neg] using h

theorem tendsto_tanh_atTop : Tendsto tanh atTop (𝓝 1) := by
  have h : ∀ x, tanh x = 1 - exp (-x) * (cosh x)⁻¹ := fun x => by
    have hc := (cosh_pos x).ne'
    rw [tanh_eq_sinh_div_cosh, ← cosh_sub_sinh]
    field_simp
    ring
  have h0 := (tendsto_exp_neg_atTop_nhds_zero.mul tendsto_inv_cosh_atTop).const_sub (1 : ℝ)
  rw [mul_zero, sub_zero] at h0
  exact h0.congr fun x => (h x).symm

theorem tendsto_tanh_atBot : Tendsto tanh atBot (𝓝 (-1)) := by
  have h := (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg
  simpa only [Function.comp_def, tanh_neg, neg_neg] using h

end PhysicsMath.ClassicalMechanics.Scattering
