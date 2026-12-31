module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The function `u / (1 - e^{-u})`

`g(u) = u / (1 - e^{-u})`, with `g(0) = 1`, is the reciprocal of `∫_0^1 e^{-us} ds`. It is
continuous, positive and strictly increasing, `g(u) - g(-u) = u`, it grows like `u` for large `u`
and vanishes for `u → -∞`. (`g(-u)` is the generating function of Bernoulli's numbers.) Pure
analysis; no physical assumption is used.

## Main definitions
- `expQuotient`

## Main results
- `expQuotient_of_ne`, `expQuotient_zero`, `integral_exp_neg_mul`
- `continuous_expQuotient`, `expQuotient_pos`, `strictMono_expQuotient`
- `expQuotient_sub_neg`, `expQuotient_neg`
- `tendsto_expQuotient_div_atTop`, `tendsto_expQuotient_atBot`
-/

@[expose] public section

open Real Filter intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **The function** `g(u) = u / (1 - e^{-u})`, `g(0) = 1`, as `(∫_0^1 e^{-us} ds)⁻¹`. -/
noncomputable def expQuotient (u : ℝ) : ℝ := (∫ s in (0 : ℝ)..1, exp (-(u * s)))⁻¹

private theorem integral_exp_neg_mul_pos (u : ℝ) : 0 < ∫ s in (0 : ℝ)..1, exp (-(u * s)) :=
  intervalIntegral_pos_of_pos (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun _ => exp_pos _) one_pos

/-- `g` is positive. -/
theorem expQuotient_pos (u : ℝ) : 0 < expQuotient u := inv_pos.2 (integral_exp_neg_mul_pos u)

/-- `∫_0^1 e^{-us} ds = 1 / g(u)`. -/
theorem integral_exp_neg_mul (u : ℝ) :
    ∫ s in (0 : ℝ)..1, exp (-(u * s)) = (expQuotient u)⁻¹ :=
  (inv_inv _).symm

/-- `g(0) = 1`. -/
theorem expQuotient_zero : expQuotient 0 = 1 := by
  simp [expQuotient]

/-- `g(u) = u / (1 - e^{-u})` for `u ≠ 0`. -/
theorem expQuotient_of_ne {u : ℝ} (hu : u ≠ 0) : expQuotient u = u / (1 - exp (-u)) := by
  have h : ∫ s in (0 : ℝ)..1, exp (-(u * s)) = (1 - exp (-u)) / u := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => -exp (-(u * s)) / u) (exp (-(u * s))) s := fun s _ => by
      refine (((((hasDerivAt_id s).const_mul u).neg.exp).neg).div_const u).congr_deriv ?_
      simp only [Pi.neg_apply, id_eq, mul_one]
      field_simp
    rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_one, mul_zero, neg_zero, exp_zero]
    ring
  rw [expQuotient, h, inv_div]

/-- `g` is continuous. -/
theorem continuous_expQuotient : Continuous expQuotient := by
  have h : Continuous fun u : ℝ => ∫ s in (0 : ℝ)..1, exp (-(u * s)) :=
    continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  exact h.inv₀ fun u => (integral_exp_neg_mul_pos u).ne'

/-- `g` is strictly increasing. -/
theorem strictMono_expQuotient : StrictMono expQuotient := fun u v h => by
  refine inv_strictAnti₀ (integral_exp_neg_mul_pos v) ?_
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt one_pos
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    (fun s hs => exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h.le hs.1.le)))
    ⟨1, Set.right_mem_Icc.2 zero_le_one, exp_lt_exp.2 (by simpa using h)⟩

/-- `g(-u) = e^{-u} g(u)`. -/
theorem expQuotient_neg (u : ℝ) : expQuotient (-u) = exp (-u) * expQuotient u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have h1 : 1 - exp (-u) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hu (neg_eq_zero.1 ((exp_eq_one_iff _).1 h.symm))
  have h2 : 1 - exp u ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hu ((exp_eq_one_iff _).1 h.symm)
  have e : exp (-u) * exp u = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rw [expQuotient_of_ne (neg_ne_zero.2 hu), expQuotient_of_ne hu, neg_neg, mul_div_assoc',
    div_eq_div_iff h2 h1]
  linear_combination u * e

/-- `g(u) - g(-u) = u`. -/
theorem expQuotient_sub_neg (u : ℝ) : expQuotient u - expQuotient (-u) = u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have h1 : 1 - exp (-u) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hu (neg_eq_zero.1 ((exp_eq_one_iff _).1 h.symm))
  rw [expQuotient_neg, expQuotient_of_ne hu]
  field_simp

/-- `g(u)/u → 1` for `u → ∞`. -/
theorem tendsto_expQuotient_div_atTop :
    Tendsto (fun u => expQuotient u / u) atTop (𝓝 1) := by
  have h : Tendsto (fun u : ℝ => (1 - exp (-u))⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
    (tendsto_exp_neg_atTop_nhds_zero.const_sub 1).inv₀ (by norm_num)
  rw [sub_zero, inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [expQuotient_of_ne hu.ne', div_right_comm, div_self hu.ne', one_div]

/-- `g(u) → 0` for `u → -∞`. -/
theorem tendsto_expQuotient_atBot : Tendsto expQuotient atBot (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u * exp (-u)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun u : ℝ => u * exp (-u) * (expQuotient u / u)) atTop (𝓝 (0 * 1)) :=
    h1.mul tendsto_expQuotient_div_atTop
  rw [zero_mul] at h2
  have h3 : Tendsto (fun u : ℝ => expQuotient (-u)) atTop (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    rw [expQuotient_neg]
    field_simp
  simpa [Function.comp_def] using h3.comp tendsto_neg_atBot_atTop

end PhysicsMath.Mathematics
