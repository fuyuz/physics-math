module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import PhysicsMath.Mathematics.WeakFokkerPlanck

/-!
# An integrable function is not harmonic

A function `ρ` on `ℝ^d`, `d ≥ 1`, that is integrable and weakly harmonic, `∫ ρ Δφ = 0` for every
`φ` that is `C²` with compact support, has integral `0`. Take `φ(x) = |x|² χ(x/R)` with a cutoff
`χ`: then `Δφ` stays bounded and tends to `2d` as `R → ∞`. Pure analysis; no physical assumption is
used.

## Main results
- `integral_eq_zero_of_weakly_harmonic`
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **An integrable weakly harmonic function on `ℝ^d`, `d ≥ 1`, has integral `0`.** -/
theorem integral_eq_zero_of_weakly_harmonic {d : ℕ} [NeZero d] {ρ : (Fin d → ℝ) → ℝ}
    (hρ : Integrable ρ)
    (h : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x, (∑ j, fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1) (Pi.single j 1)) * ρ x = 0) :
    ∫ x, ρ x = 0 := by
  -- the cutoff
  set χ : ContDiffBump (0 : Fin d → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hχ
  have hχ2 : ContDiff ℝ 2 χ := χ.contDiff
  have hD1 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ2.fderiv_right (by norm_num)
  have hDc : Continuous (fderiv ℝ χ) := hD1.continuous
  have hHc : Continuous (fderiv ℝ (fderiv ℝ χ)) := hD1.continuous_fderiv one_ne_zero
  have hD0 : ∀ x ∉ tsupport χ, fderiv ℝ χ x = 0 := fun x hx => fderiv_of_notMem_tsupport ℝ hx
  have hH0 : ∀ x ∉ tsupport χ, fderiv ℝ (fderiv ℝ χ) x = 0 := fun x hx =>
    fderiv_of_notMem_tsupport ℝ fun hmem => hx (tsupport_fderiv_subset ℝ hmem)
  obtain ⟨⟨M1, hM1⟩, -⟩ := exists_bound_and_uniformContinuous_of_eq_zero
    (F := (Fin d → ℝ) →L[ℝ] ℝ) hDc χ.hasCompactSupport.isCompact hD0
  obtain ⟨⟨M2, hM2⟩, -⟩ := exists_bound_and_uniformContinuous_of_eq_zero
    (F := (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) hHc χ.hasCompactSupport.isCompact hH0
  have hM10 : 0 ≤ M1 := le_trans (norm_nonneg (fderiv ℝ χ 0)) (hM1 0)
  have hM20 : 0 ≤ M2 := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ χ) 0)) (hM2 0)
  set q : (Fin d → ℝ) → ℝ := fun x => ∑ i, x i ^ 2 with hq
  have hqc : ContDiff ℝ 2 q := ContDiff.sum fun i _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff).pow 2
  set φ : ℕ → (Fin d → ℝ) → ℝ := fun n x => χ (((n : ℝ) + 1)⁻¹ • x) * q x with hφ
  have hφc : ∀ n, ContDiff ℝ 2 (φ n) := fun n =>
    (hχ2.comp (contDiff_const_smul _)).mul hqc
  have hφs : ∀ n, HasCompactSupport (φ n) := fun n =>
    (χ.hasCompactSupport.comp_smul (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0))).mul_right
  -- the second derivative of `φ n`
  have hdq : ∀ (x : Fin d → ℝ) (j : Fin d), fderiv ℝ q x (Pi.single j 1) = 2 * x j := by
    intro x j
    have h1 : HasFDerivAt q (∑ i, (2 * x i) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin d => ℝ) i) x := by
      have h2 : ∀ i ∈ Finset.univ, HasFDerivAt (fun x : Fin d → ℝ => x i ^ 2)
          ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := by
        intro i _
        have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
          (x := x)).pow 2
        simpa using this
      have h3 := HasFDerivAt.sum h2
      rwa [show (∑ i, fun x : Fin d → ℝ => x i ^ 2) = q from by
        funext x
        simp [hq, Finset.sum_apply]] at h3
    rw [h1.fderiv]
    simp [Pi.single_apply]
  have hqd : Differentiable ℝ q := hqc.differentiable two_ne_zero
  have hq1 : ContDiff ℝ 1 (fderiv ℝ q) := hqc.fderiv_right (by norm_num)
  have hddq : ∀ (x : Fin d → ℝ) (j : Fin d),
      fderiv ℝ (fderiv ℝ q) x (Pi.single j 1) (Pi.single j 1) = 2 := by
    intro x j
    have h1 : fderiv ℝ (fun y => fderiv ℝ q y (Pi.single j 1)) x (Pi.single j 1) = 2 := by
      have h2 : HasFDerivAt (fun y : Fin d → ℝ => 2 * y j)
          ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt).const_mul 2
      rw [show (fun y => fderiv ℝ q y (Pi.single j 1)) = fun y => 2 * y j from
        funext fun y => hdq y j, h2.fderiv]
      simp
    rw [fderiv_clm_apply (hq1.differentiable one_ne_zero x) (differentiableAt_const _)] at h1
    simpa using h1
  have hsecond : ∀ (n : ℕ) (x : Fin d → ℝ) (j : Fin d),
      fderiv ℝ (fderiv ℝ (φ n)) x (Pi.single j 1) (Pi.single j 1)
        = 2 * χ (((n : ℝ) + 1)⁻¹ • x)
          + 4 * x j * (((n : ℝ) + 1)⁻¹ * fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x) (Pi.single j 1))
          + q x * (((n : ℝ) + 1)⁻¹ ^ 2
            * fderiv ℝ (fderiv ℝ χ) (((n : ℝ) + 1)⁻¹ • x) (Pi.single j 1) (Pi.single j 1)) := by
    intro n x j
    set a := ((n : ℝ) + 1)⁻¹ with ha
    set e : Fin d → ℝ := Pi.single j 1 with he
    have hsm : ∀ y : Fin d → ℝ, HasFDerivAt (fun y : Fin d → ℝ => a • y)
        (a • ContinuousLinearMap.id ℝ (Fin d → ℝ)) y := fun y =>
      (hasFDerivAt_id y).const_smul a
    have hfirst : (fun y => fderiv ℝ (φ n) y e)
        = fun y => χ (a • y) * (2 * y j) + q y * (a * fderiv ℝ χ (a • y) e) := by
      funext y
      have h1 := ((hχ2.differentiable two_ne_zero (a • y)).hasFDerivAt.comp y (hsm y)).mul
        (hqd y).hasFDerivAt
      have hqe : fderiv ℝ q y e = 2 * y j := hdq y j
      rw [show φ n = (χ ∘ fun y => a • y) * q from rfl, h1.fderiv]
      simp [hqe]
    have h2 : fderiv ℝ (fderiv ℝ (φ n)) x e e = fderiv ℝ (fun y => fderiv ℝ (φ n) y e) x e := by
      have h1 : ContDiff ℝ 1 (fderiv ℝ (φ n)) := (hφc n).fderiv_right (by norm_num)
      rw [fderiv_clm_apply (h1.differentiable one_ne_zero x) (differentiableAt_const _)]
      simp
    have hA := (hχ2.differentiable two_ne_zero (a • x)).hasFDerivAt.comp x (hsm x)
    have hB : HasFDerivAt (fun y : Fin d → ℝ => 2 * y j)
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt).const_mul 2
    have hC0 : DifferentiableAt ℝ (fun z => fderiv ℝ χ z e) (a • x) :=
      (hD1.differentiable one_ne_zero _).clm_apply (differentiableAt_const _)
    have hC1 : fderiv ℝ (fun z => fderiv ℝ χ z e) (a • x) e
            = fderiv ℝ (fderiv ℝ χ) (a • x) e e := by
      rw [fderiv_clm_apply (hD1.differentiable one_ne_zero _) (differentiableAt_const _)]
      simp
    have hC := (hC0.hasFDerivAt.comp x (hsm x)).const_mul a
    have hsum := (hA.mul hB).add ((hqd x).hasFDerivAt.mul hC)
    rw [h2, hfirst, show (fun y => χ (a • y) * (2 * y j) + q y * (a * fderiv ℝ χ (a • y) e))
      = (χ ∘ fun y => a • y) * (fun y => 2 * y j)
        + q * fun y => a * ((fun z => fderiv ℝ χ z e) ∘ fun y => a • y) y from rfl, hsum.fderiv]
    have hej : e j = 1 := by simp [he]
    have hqe : fderiv ℝ q x e = 2 * x j := hdq x j
    simp [hqe, hej, hC1]
    ring
  -- bounds that do not depend on `n`
  set C := (d : ℝ) * (2 + 8 * M1 + 4 * d * M2) with hC
  have hbound : ∀ n x, |∑ j, fderiv ℝ (fderiv ℝ (φ n)) x (Pi.single j 1) (Pi.single j 1)| ≤ C := by
    intro n x
    have hC' : C = ∑ _j : Fin d, (2 + 8 * M1 + 4 * d * M2) := by
      simp [hC]
      ring
    rw [hC']
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [hsecond]
    set R := (n : ℝ) + 1 with hR
    have hR0 : 0 < R := by positivity
    have he : ‖(Pi.single j 1 : Fin d → ℝ)‖ = 1 := by
      rw [Pi.norm_single, norm_one]
    have hfar : 2 * R < ‖x‖ → R⁻¹ • x ∉ tsupport χ := by
      intro hx hmem
      rw [χ.tsupport_eq, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hR0] at hmem
      simp only [hχ] at hmem
      linarith
    have h1 : |2 * χ (R⁻¹ • x)| ≤ 2 := by
      rw [abs_mul, abs_two, abs_of_nonneg χ.nonneg]
      linarith [χ.le_one (x := R⁻¹ • x)]
    have h2 : |4 * x j * (R⁻¹ * fderiv ℝ χ (R⁻¹ • x) (Pi.single j 1))| ≤ 8 * M1 := by
      rcases le_or_gt ‖x‖ (2 * R) with hx | hx
      · have hxj : |x j| ≤ 2 * R := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm x j).trans hx
        have hD : |fderiv ℝ χ (R⁻¹ • x) (Pi.single j 1)| ≤ M1 := by
          have := (fderiv ℝ χ (R⁻¹ • x)).le_of_opNorm_le (hM1 _) (Pi.single j 1)
          rwa [he, mul_one, Real.norm_eq_abs] at this
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4),
          abs_of_nonneg (inv_nonneg.2 hR0.le)]
        have h3 : 4 * |x j| * (R⁻¹ * |fderiv ℝ χ (R⁻¹ • x) (Pi.single j 1)|)
            ≤ 4 * (2 * R) * (R⁻¹ * M1) := by gcongr
        refine h3.trans_eq ?_
        field_simp
        ring
      · rw [fderiv_of_notMem_tsupport ℝ (hfar hx)]
        simp [hM10]
    have h3 : |q x * (R⁻¹ ^ 2
        * fderiv ℝ (fderiv ℝ χ) (R⁻¹ • x) (Pi.single j 1) (Pi.single j 1))| ≤ 4 * d * M2 := by
      rcases le_or_gt ‖x‖ (2 * R) with hx | hx
      · have hq0 : 0 ≤ q x := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hqle : q x ≤ d * (2 * R) ^ 2 := by
          have : ∀ i, x i ^ 2 ≤ (2 * R) ^ 2 := fun i => by
            refine sq_le_sq.2 ?_
            rw [abs_of_pos (by positivity : 0 < 2 * R), ← Real.norm_eq_abs]
            exact (norm_le_pi_norm x i).trans hx
          refine (Finset.sum_le_sum fun i _ => this i).trans_eq ?_
          simp
        have hH : |fderiv ℝ (fderiv ℝ χ) (R⁻¹ • x) (Pi.single j 1) (Pi.single j 1)| ≤ M2 := by
          have h4 := (fderiv ℝ (fderiv ℝ χ) (R⁻¹ • x)).le_opNorm₂ (Pi.single j 1) (Pi.single j 1)
          rw [he, mul_one, mul_one, Real.norm_eq_abs] at h4
          exact h4.trans (hM2 (R⁻¹ • x))
        rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (sq_nonneg R⁻¹)]
        have h6 : q x * (R⁻¹ ^ 2
            * |fderiv ℝ (fderiv ℝ χ) (R⁻¹ • x) (Pi.single j 1) (Pi.single j 1)|)
            ≤ d * (2 * R) ^ 2 * (R⁻¹ ^ 2 * M2) := by gcongr
        refine h6.trans_eq ?_
        field_simp
        ring
      · rw [fderiv_of_notMem_tsupport ℝ fun hmem => hfar hx (tsupport_fderiv_subset ℝ hmem)]
        simp only [zero_apply, mul_zero, abs_zero]
        positivity
    exact (abs_add_three _ _ _).trans (add_le_add (add_le_add h1 h2) h3)
  have hlim : ∀ x : Fin d → ℝ, Tendsto
      (fun n => ∑ j, fderiv ℝ (fderiv ℝ (φ n)) x (Pi.single j 1) (Pi.single j 1)) atTop
      (𝓝 (2 * d)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx : ‖x‖ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hin : ((n : ℝ) + 1)⁻¹ • x ∈ ball (0 : Fin d → ℝ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_lt_iff₀ (by positivity), mul_one]
      exact hx
    have hone : χ =ᶠ[𝓝 (((n : ℝ) + 1)⁻¹ • x)] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hin] with y hy
      exact χ.one_of_mem_closedBall (ball_subset_closedBall hy)
    have h1 : fderiv ℝ χ =ᶠ[𝓝 (((n : ℝ) + 1)⁻¹ • x)] fun _ => 0 := by
      refine hone.fderiv.trans (Eventually.of_forall fun y => ?_)
      exact fderiv_const_apply _
    have h2 : fderiv ℝ (fderiv ℝ χ) (((n : ℝ) + 1)⁻¹ • x) = 0 := by
      rw [h1.fderiv_eq]
      exact fderiv_const_apply _
    simp only [hsecond, hone.eq_of_nhds, h1.eq_of_nhds, h2, zero_apply, mul_zero, add_zero]
    simp [mul_comm]
  have hmain : Tendsto (fun n => ∫ x, (∑ j, fderiv ℝ (fderiv ℝ (φ n)) x (Pi.single j 1)
      (Pi.single j 1)) * ρ x) atTop (𝓝 (∫ x, 2 * d * ρ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * ‖ρ x‖) (fun n => ?_)
      (hρ.norm.const_mul C) (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => (hlim x).mul_const _)
    · have h1 : ContDiff ℝ 1 (fderiv ℝ (φ n)) := (hφc n).fderiv_right (by norm_num)
      have h2 : Continuous (fderiv ℝ (fderiv ℝ (φ n))) := h1.continuous_fderiv one_ne_zero
      exact (continuous_finsetSum _ fun j _ => (h2.clm_apply continuous_const).clm_apply
        continuous_const).aestronglyMeasurable.mul hρ.aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbound n x) (norm_nonneg _)
  have h0 : ∫ x, 2 * d * ρ x = 0 :=
    tendsto_nhds_unique hmain
      (tendsto_const_nhds.congr fun n => (h (φ n) (hφc n) (hφs n)).symm)
  rw [integral_const_mul] at h0
  have hd : (2 : ℝ) * d ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne d))
  exact (mul_eq_zero.1 h0).resolve_left hd

end PhysicsMath.Mathematics
