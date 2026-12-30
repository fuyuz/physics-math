module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sums of random phases

If the phases `φ_1, …, φ_N` are independent and uniformly distributed on a period, then the mean of
`|∑ exp(iφ_j)|²` is `N`: the intensities add, not the amplitudes.

## Main results
- `uniformPhase`: the uniform probability measure on `(0, 2π]`
- `integral_normSq_sum_exp`: `∫ |∑ exp(iφ_j)|² = N`
-/

@[expose] public section

open MeasureTheory Complex
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- The uniform probability measure on the phases `(0, 2π]`. -/
noncomputable def uniformPhase : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

instance : IsProbabilityMeasure uniformPhase := by
  constructor
  rw [uniformPhase, _root_.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    smul_eq_mul, ENNReal.inv_mul_cancel]
  · exact (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
  · exact ENNReal.ofReal_ne_top

/-- The mean of `exp(iφ)` over a period vanishes. -/
theorem integral_exp_uniformPhase : ∫ φ, cexp (I * φ) ∂uniformPhase = 0 := by
  have h : ∫ φ in (0 : ℝ)..2 * Real.pi, cexp (I * φ) = 0 := by
    rw [integral_exp_mul_complex I_ne_zero,
      show I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * I by push_cast; ring, exp_two_pi_mul_I]
    simp
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
  rw [uniformPhase, integral_smul_measure, h, smul_zero]

private theorem integrable_exp_sub {ι : Type*} [Fintype ι] (j k : ι) :
    Integrable (fun φ : ι → ℝ => cexp (I * φ j) * conj (cexp (I * φ k)))
      (Measure.pi fun _ : ι => uniformPhase) := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun φ => ?_)
  rw [norm_mul, RCLike.norm_conj, norm_exp_I_mul_ofReal, norm_exp_I_mul_ofReal, one_mul]

/-- Different independent phases are uncorrelated. -/
private theorem integral_exp_mul_conj_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (j k : ι) :
    ∫ φ : ι → ℝ, cexp (I * φ j) * conj (cexp (I * φ k))
      ∂(Measure.pi fun _ : ι => uniformPhase) = if j = k then 1 else 0 := by
  split_ifs with h
  · subst h
    have e : ∀ u : ℝ, cexp (I * u) * conj (cexp (I * u)) = 1 := fun u => by
      rw [mul_conj, normSq_eq_norm_sq, norm_exp_I_mul_ofReal, one_pow, ofReal_one]
    simp [e]
  · set f : ι → ℝ → ℂ := fun l u =>
      if l = j then cexp (I * u) else if l = k then conj (cexp (I * u)) else 1 with hf
    have e : ∀ φ : ι → ℝ, cexp (I * φ j) * conj (cexp (I * φ k)) = ∏ l, f l (φ l) := by
      intro φ
      rw [Fintype.prod_eq_mul j k h]
      · simp [hf, Ne.symm h]
      · intro l hl
        simp [hf, hl.1, hl.2]
    simp only [e]
    rw [integral_fintype_prod_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hf, integral_exp_uniformPhase]

/-- **Intensities add**: for independent uniformly distributed phases the mean of
`|∑ exp(iφ_j)|²` is the number of terms. -/
theorem integral_normSq_sum_exp (ι : Type*) [Fintype ι] :
    ∫ φ : ι → ℝ, normSq (∑ j, cexp (I * φ j)) ∂(Measure.pi fun _ : ι => uniformPhase)
      = Fintype.card ι := by
  classical
  have h : ∫ φ : ι → ℝ, ((normSq (∑ j, cexp (I * φ j)) : ℝ) : ℂ)
      ∂(Measure.pi fun _ : ι => uniformPhase) = (Fintype.card ι : ℂ) := by
    simp only [← mul_conj, map_sum, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => integrable_exp_sub j k]
    simp_rw [integral_finsetSum _ fun k _ => integrable_exp_sub _ k, integral_exp_mul_conj_exp]
    simp
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

end PhysicsMath.Mathematics
