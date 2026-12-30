module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The integral identity of Rayleigh

For `φ'' = (μ² − q/(U − c)) φ` with real `U`, `q`, `μ` and `Im c ≠ 0`, multiplying by `φ̄` and
integrating by parts gives two real identities. Pure analysis; no physical assumption is used.

## Main results
- `conj_mul_deriv_sub_eq`
- `eq_zero_of_integral_sq_eq_zero`: a solution whose derivative has a vanishing square integral and
  that vanishes at one end vanishes
-/

@[expose] public section

open Set Complex intervalIntegral MeasureTheory
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- **The identity of Rayleigh**: with `Q = |φ|²/|U − c|²`,
`[φ̄ φ']₀ᴸ = ∫(|φ'|² + μ²|φ|²) − ∫q (U − Re c) Q − i (Im c) ∫q Q`. -/
theorem conj_mul_deriv_sub_eq {L μ : ℝ} {c : ℂ} {U q : ℝ → ℝ} {φ : ℝ → ℂ} (hL : 0 ≤ L)
    (hc : c.im ≠ 0) (hU : Continuous U) (hq : Continuous q) (hφ : ContDiff ℝ 2 φ)
    (heq : ∀ z ∈ Icc 0 L, deriv (deriv φ) z = (μ ^ 2 - q z / (U z - c)) * φ z) :
    conj (φ L) * deriv φ L - conj (φ 0) * deriv φ 0
      = (((∫ z in (0 : ℝ)..L, (normSq (deriv φ z) + μ ^ 2 * normSq (φ z)))
          - ∫ z in (0 : ℝ)..L, q z * (U z - c.re) * (normSq (φ z) / normSq (U z - c)) : ℝ) : ℂ)
        - ((c.im * ∫ z in (0 : ℝ)..L, q z * (normSq (φ z) / normSq (U z - c)) : ℝ) : ℂ) * I := by
  have φ1 := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) φ from hφ)).2.2
  have dφ : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have ddφ : Differentiable ℝ (deriv φ) := φ1.differentiable one_ne_zero
  have cddφ : Continuous (deriv (deriv φ)) := φ1.continuous_deriv_one
  have ne : ∀ z, (U z : ℂ) - c ≠ 0 := fun z e => hc (by
    have := congrArg Complex.im e
    simpa using this)
  have nne : ∀ z, normSq ((U z : ℂ) - c) ≠ 0 := fun z => (normSq_pos.2 (ne z)).ne'
  have cU : Continuous fun z => (U z : ℂ) - c :=
    (continuous_ofReal.comp hU).sub continuous_const
  set Q : ℝ → ℝ := fun z => normSq (φ z) / normSq ((U z : ℂ) - c) with hQ
  have cQ : Continuous Q := (continuous_normSq.comp dφ.continuous).div
    (continuous_normSq.comp cU) nne
  set A : ℝ → ℝ := fun z => normSq (deriv φ z) + μ ^ 2 * normSq (φ z) with hA
  have cA : Continuous A := (continuous_normSq.comp ddφ.continuous).add
    (continuous_const.mul (continuous_normSq.comp dφ.continuous))
  have cB : Continuous fun z => q z * (U z - c.re) * Q z :=
    (hq.mul (hU.sub continuous_const)).mul cQ
  have cC : Continuous fun z => q z * Q z := hq.mul cQ
  have d : ∀ z, HasDerivAt (fun z => conj (φ z) * deriv φ z)
      (conj (deriv φ z) * deriv φ z + conj (φ z) * deriv (deriv φ) z) z := fun z => by
    have h : HasDerivAt (fun z => conj (φ z)) (conj (deriv φ z)) z :=
      conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z (dφ z).hasDerivAt
    exact h.mul (ddφ z).hasDerivAt
  have cd : Continuous fun z =>
      conj (deriv φ z) * deriv φ z + conj (φ z) * deriv (deriv φ) z :=
    ((continuous_conj.comp ddφ.continuous).mul ddφ.continuous).add
      ((continuous_conj.comp dφ.continuous).mul cddφ)
  rw [← integral_eq_sub_of_hasDerivAt (fun z _ => d z) (cd.intervalIntegrable _ _)]
  have pt : ∀ z ∈ uIcc 0 L, conj (deriv φ z) * deriv φ z + conj (φ z) * deriv (deriv φ) z
      = ((A z - q z * (U z - c.re) * Q z : ℝ) : ℂ) - ((c.im * (q z * Q z) : ℝ) : ℂ) * I := by
    intro z hz
    rw [uIcc_of_le hL] at hz
    have inv : ((U z : ℂ) - c)⁻¹ = (((U z - c.re : ℝ) : ℂ) + (c.im : ℂ) * I)
        / (normSq ((U z : ℂ) - c) : ℂ) := by
      rw [inv_def, div_eq_mul_inv, ofReal_inv]
      congr 1
      apply Complex.ext <;> simp
    have m : ∀ w : ℂ, conj w * w = (normSq w : ℂ) := fun w => by
      rw [mul_comm, mul_conj]
    rw [heq z hz, div_eq_mul_inv, inv]
    simp only [hA, hQ]
    push_cast
    rw [← m (φ z), ← m (deriv φ z)]
    ring
  have r1 : IntervalIntegrable (fun z => ((A z - q z * (U z - c.re) * Q z : ℝ) : ℂ))
      volume 0 L := (continuous_ofReal.comp (cA.sub cB)).intervalIntegrable _ _
  have r2 : IntervalIntegrable (fun z => ((c.im * (q z * Q z) : ℝ) : ℂ) * I) volume 0 L :=
    ((continuous_ofReal.comp (continuous_const.mul cC)).mul continuous_const).intervalIntegrable
      _ _
  rw [integral_congr pt, intervalIntegral.integral_sub r1 r2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (cA.intervalIntegrable _ _) (cB.intervalIntegrable _ _)]

/-- A differentiable function with `φ(0) = 0` and `∫₀ᴸ (|φ'|² + μ²|φ|²) = 0` vanishes on
`[0, L]`. -/
theorem eq_zero_of_integral_sq_eq_zero {L μ : ℝ} {φ : ℝ → ℂ} (hL : 0 < L) (hφ : ContDiff ℝ 1 φ)
    (h0 : φ 0 = 0)
    (hi : ∫ z in (0 : ℝ)..L, (normSq (deriv φ z) + μ ^ 2 * normSq (φ z)) = 0) :
    ∀ z ∈ Icc 0 L, φ z = 0 := by
  have dφ : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  set A : ℝ → ℝ := fun z => normSq (deriv φ z) + μ ^ 2 * normSq (φ z) with hA
  have cA : Continuous A := (continuous_normSq.comp hφ.continuous_deriv_one).add
    (continuous_const.mul (continuous_normSq.comp dφ.continuous))
  have A0 : ∀ z, 0 ≤ A z := fun z =>
    add_nonneg (normSq_nonneg _) (mul_nonneg (sq_nonneg _) (normSq_nonneg _))
  have dzero : ∀ z ∈ Icc 0 L, deriv φ z = 0 := by
    intro z hz
    have hz0 : A z = 0 := by
      by_contra hne
      have := integral_pos hL cA.continuousOn (fun w _ => A0 w)
        ⟨z, hz, lt_of_le_of_ne (A0 z) (Ne.symm hne)⟩
      exact this.ne' hi
    exact normSq_eq_zero.1 ((add_eq_zero_iff_of_nonneg (normSq_nonneg _)
      (mul_nonneg (sq_nonneg μ) (normSq_nonneg _))).1 hz0).1
  intro z hz
  rw [constant_of_has_deriv_right_zero (a := 0) (b := L) dφ.continuous.continuousOn
    (fun w hw => by
      have d := (dφ w).hasDerivAt
      rw [dzero w (Ico_subset_Icc_self hw)] at d
      exact d.hasDerivWithinAt) z hz, h0]

end PhysicsMath.Mathematics
