module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Mathematics.PositivePartRpow

/-!
# A periodic bump

A continuously differentiable, even, nonnegative function with the period `L` that is concentrated
within `δ` of the multiples of `L` and has a given integral over a period:
a multiple of `max(cos(2πx/L) - cos(2πδ/L), 0)²`. Pure analysis; no physical assumption is used.

## Main results
- `exists_periodic_bump`
-/

@[expose] public section

open Real MeasureTheory

namespace PhysicsMath.Mathematics

/-- **A periodic bump** of integral `m` over a period that vanishes for `δ ≤ |x| ≤ L/2`. -/
theorem exists_periodic_bump {L δ m : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδL : δ ≤ L / 2)
    (hm : 0 ≤ m) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ Function.Periodic ψ L ∧ Function.Even ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      (∫ x in (0 : ℝ)..L, ψ x) = m ∧ ∀ x, δ ≤ |x| → |x| ≤ L / 2 → ψ x = 0 := by
  set κ := 2 * π / L with hκ
  have κ0 : 0 < κ := div_pos two_pi_pos hL
  have κL : κ * L = 2 * π := div_mul_cancel₀ _ hL.ne'
  have half : κ * (L / 2) = π := by
    rw [← mul_div_assoc, κL]
    ring
  set c := cos (κ * δ) with hc
  set g : ℝ → ℝ := fun x => max (cos (κ * x) - c) 0 ^ (2 : ℝ) with hg
  have dg : ∀ x, HasDerivAt g
      (2 * max (cos (κ * x) - c) 0 ^ ((2 : ℝ) - 1) * (-sin (κ * x) * κ)) x := fun x => by
    have u : HasDerivAt (fun x => κ * x) κ x := by simpa using (hasDerivAt_id x).const_mul κ
    exact (hasDerivAt_max_zero_rpow one_lt_two _).comp x (u.cos.sub_const c)
  have g1 : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (dg x).differentiableAt, ?_⟩
    rw [funext fun x => (dg x).deriv]
    have e : (2 : ℝ) - 1 = 1 := by norm_num
    simp only [e, rpow_one]
    fun_prop
  have g0 : ∀ x, 0 ≤ g x := fun x => rpow_nonneg (le_max_right _ _) _
  have gp : Function.Periodic g L := fun x => by
    simp only [hg, mul_add, κL, cos_add_two_pi]
  have ge : Function.Even g := fun x => by simp only [hg, mul_neg, cos_neg]
  have cδ : c < 1 := by
    have h1 : κ * δ ≤ π := half ▸ mul_le_mul_of_nonneg_left hδL κ0.le
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 (mul_pos κ0 hδ)
    rwa [cos_zero] at this
  have I0 : 0 < ∫ x in (0 : ℝ)..L, g x := by
    refine intervalIntegral.integral_pos hL g1.continuous.continuousOn (fun x _ => g0 x)
      ⟨0, Set.left_mem_Icc.2 hL.le, ?_⟩
    have : 0 < max (cos (κ * 0) - c) 0 := by
      rw [mul_zero, cos_zero]
      exact lt_max_of_lt_left (sub_pos.2 cδ)
    exact rpow_pos_of_pos this _
  refine ⟨fun x => m / (∫ x in (0 : ℝ)..L, g x) * g x, contDiff_const.mul g1,
    fun x => by simp only [gp x], fun x => by simp only [ge x],
    fun x => mul_nonneg (div_nonneg hm I0.le) (g0 x), ?_, fun x h1 h2 => ?_⟩
  · rw [intervalIntegral.integral_const_mul, div_mul_cancel₀ _ I0.ne']
  · have le : cos (κ * x) ≤ c := by
      have e : cos (κ * x) = cos (κ * |x|) := by
        rw [← abs_of_pos κ0, ← abs_mul, cos_abs, abs_of_pos κ0]
      rw [e]
      exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg κ0.le hδ.le)
        (half ▸ mul_le_mul_of_nonneg_left h2 κ0.le) (mul_le_mul_of_nonneg_left h1 κ0.le)
    have z : g x = 0 := by
      simp only [hg, max_eq_right (sub_nonpos.2 le), zero_rpow two_ne_zero]
    simp only [z, mul_zero]

end PhysicsMath.Mathematics
