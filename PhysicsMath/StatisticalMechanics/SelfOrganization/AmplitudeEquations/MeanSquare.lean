module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.Mathematics.LayerInequalities
public import PhysicsMath.Mathematics.LogisticComparison
public import PhysicsMath.Mathematics.NormSqDeriv
public import PhysicsMath.Mathematics.PeriodicDeriv
public import PhysicsMath.Mathematics.PlaneDerivatives
public import PhysicsMath.Mathematics.SecondDerivativeAtMaximum
public import PhysicsMath.StatisticalMechanics.SelfOrganization.AmplitudeEquations.Equation

/-!
# Solutions of the complex equation of Ginzburg and Landau stay bounded in the mean

For periodic solutions `d/dt ∫|A|² = 2 ∫(|A|² - |∂ₓA|² - |A|⁴)`, so the mean `m` of `|A|²` over a
period obeys `m' ≤ 2(m - m²)`: it lies below the logistic solution, and `limsup m ≤ 1`, for all
`b` and `c`. For `b = c = 0` also the maximum of `|A|` does not grow beyond `1`.

The solutions here are smooth and satisfy the equation from the time `0` on; their existence is a
hypothesis.

`IsGinzburgLandauSolution` of `Equation.lean` asks for the equation at all times, but for
smoothness in space only; with smoothness in time and space it is a solution in the sense of this
file (`IsGinzburgLandauSolution.forward`). Neither notion contains the other.

## Physical assumptions
None.

## Main definitions
- `IsForwardGinzburgLandauSolution`, `meanSquare`

## Main results
- `IsForwardGinzburgLandauSolution.hasDerivAt_integral_normSq`
- `IsForwardGinzburgLandauSolution.meanSquare_le`
- `IsForwardGinzburgLandauSolution.limsup_meanSquare_le_one`
- `IsForwardGinzburgLandauSolution.normSq_le_of_real`: the maximum principle for `b = c = 0`

## Not covered
Existence of solutions; bounds of the maximum for other `b`, `c`.

## References
- I. S. Aranson, L. Kramer, *The world of the complex Ginzburg-Landau equation*,
  Rev. Mod. Phys. **74**, 99 (2002), doi 10.1103/RevModPhys.74.99
-/

@[expose] public section

open Complex MeasureTheory Set Filter intervalIntegral
open scoped ComplexConjugate Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {b c L t : ℝ} {A : ℝ → ℝ → ℂ}

/-- `A(t, x)` is a smooth solution of `∂ₜA = A + (1 + ib) ∂ₓ²A - (1 + ic) |A|² A` from the time
`0` on. -/
structure IsForwardGinzburgLandauSolution (b c : ℝ) (A : ℝ → ℝ → ℂ) : Prop where
  /-- `A` is twice continuously differentiable in time and space. -/
  contDiff : ContDiff ℝ 2 (Function.uncurry A)
  /-- The equation. -/
  equation : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun s => A s x)
    (A t x + (1 + I * b) * iteratedDeriv 2 (A t) x - (1 + I * c) * normSq (A t x) * A t x) t

/-- A smooth solution for all times is one from the time `0` on. -/
theorem IsGinzburgLandauSolution.forward (h : IsGinzburgLandauSolution b c A)
    (hA : ContDiff ℝ 2 (Function.uncurry A)) : IsForwardGinzburgLandauSolution b c A :=
  ⟨hA, fun t _ x => h.equation t x⟩

/-- The stationary patterns `R e^{iqx}`, `R² = 1 - q²`, are solutions in this sense. -/
theorem isForwardGinzburgLandauSolution_roll {q R : ℝ} (hR : R ^ 2 = 1 - q ^ 2) :
    IsForwardGinzburgLandauSolution 0 0 (fun t x => (R : ℂ) * carrierWave q 0 t x) := by
  have h := (isGinzburgLandauSolution_planeWave_iff (b := 0) (c := 0) (Ω := 0)).2
    (Or.inr ⟨hR, by ring⟩)
  refine h.forward ?_
  have e : Function.uncurry (fun t x => (R : ℂ) * carrierWave q 0 t x)
      = fun p => (R : ℂ) * carrierWave q 0 0 p.2 := funext fun p => by
    simp [Function.uncurry, carrierWave]
  rw [e]
  exact contDiff_const.mul ((contDiff_carrierWave q 0 0).comp contDiff_snd)

/-- The mean of `|A|²` over a period. -/
noncomputable def meanSquare (L : ℝ) (A : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, normSq (A t x)) / L

namespace IsForwardGinzburgLandauSolution

theorem contDiff_slice (h : IsForwardGinzburgLandauSolution b c A) (t : ℝ) :
    ContDiff ℝ 2 (A t) :=
  h.contDiff.comp (contDiff_prodMk_right t)

private theorem time (h : IsForwardGinzburgLandauSolution b c A) :
    ∃ D : ℝ × ℝ → ℂ, Continuous D ∧ ∀ s x, HasDerivAt (fun s => A s x) (D (s, x)) s := by
  refine ⟨fun p => fderiv ℝ (Function.uncurry A) p (1, 0),
    (h.contDiff.continuous_fderiv two_ne_zero).clm_apply continuous_const, fun s x => ?_⟩
  exact (h.contDiff.differentiable two_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt
    (f := fun s => (s, x)) s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))

private theorem space (h : IsForwardGinzburgLandauSolution b c A) (t : ℝ) :
    (∀ x, HasDerivAt (A t) (deriv (A t) x) x) ∧
      (∀ x, HasDerivAt (deriv (A t)) (iteratedDeriv 2 (A t) x) x) ∧
      Continuous (deriv (A t)) ∧ Continuous (iteratedDeriv 2 (A t)) := by
  have c2 := h.contDiff_slice t
  have c1 : ContDiff ℝ 1 (deriv (A t)) := (c2.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
  have e : iteratedDeriv 2 (A t) = deriv (deriv (A t)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [e]
  exact ⟨fun x => (c2.differentiable two_ne_zero x).hasDerivAt,
    fun x => (c1.differentiable one_ne_zero x).hasDerivAt, c1.continuous,
    c1.continuous_deriv le_rfl⟩

/-- **The balance of `∫|A|²`**: `d/dt ∫|A|² = 2 ∫(|A|² - |∂ₓA|² - |A|⁴)`. -/
theorem hasDerivAt_integral_normSq (h : IsForwardGinzburgLandauSolution b c A)
    (hp : ∀ t, 0 ≤ t → Function.Periodic (A t) L) (ht : 0 ≤ t) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..L, normSq (A s x))
      (2 * ∫ x in (0 : ℝ)..L, (normSq (A t x) - normSq (deriv (A t) x)
        - normSq (A t x) ^ 2)) t := by
  obtain ⟨D, Dc, dD⟩ := h.time
  obtain ⟨d0, d1, c1, c2⟩ := h.space t
  have c0 := (h.contDiff_slice t).continuous
  have d := hasDerivAt_intervalIntegral_of_continuous (a := 0) (b := L)
    (F := fun s x => normSq (A s x)) (F' := fun s x => 2 * (conj (A s x) * D (s, x)).re)
    (fun s => continuous_normSq.comp (h.contDiff_slice s).continuous)
    (by
      have a := h.contDiff.continuous
      unfold Function.uncurry at a ⊢
      fun_prop)
    (fun s x => hasDerivAt_normSq_comp (dD s x)) t
  refine d.congr_deriv ?_
  have per : A t L = A t 0 := by simpa using hp t ht 0
  have per' : deriv (A t) L = deriv (A t) 0 := by
    simpa using periodic_deriv (hp t ht) 0
  -- integration by parts
  have parts : ∫ x in (0 : ℝ)..L, conj (A t x) * iteratedDeriv 2 (A t) x
      = -∫ x in (0 : ℝ)..L, (normSq (deriv (A t) x) : ℂ) := by
    have dc : ∀ x, HasDerivAt (fun x => conj (A t x)) (conj (deriv (A t) x)) x := fun x =>
      conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (d0 x)
    rw [integral_mul_deriv_eq_deriv_mul (fun x _ => dc x) (fun x _ => d1 x)
      ((continuous_conj.comp c1).intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    simp only [per, per', sub_self, zero_sub, normSq_eq_conj_mul_self]
  have i : ∀ {f : ℝ → ℂ}, Continuous f → IntervalIntegrable f volume 0 L := fun hf =>
    hf.intervalIntegrable _ _
  have cr : Continuous fun x => conj (A t x) * iteratedDeriv 2 (A t) x :=
    (continuous_conj.comp c0).mul c2
  have cn : Continuous fun x => normSq (A t x) := continuous_normSq.comp c0
  have cn' : Continuous fun x => normSq (deriv (A t) x) := continuous_normSq.comp c1
  set J := ∫ x in (0 : ℝ)..L, conj (A t x) * iteratedDeriv 2 (A t) x with hJ
  set K := ∫ x in (0 : ℝ)..L, normSq (deriv (A t) x) with hK
  have JK : J = -(K : ℂ) := by rw [parts, intervalIntegral.integral_ofReal]
  have point : (fun x => 2 * (conj (A t x) * D (t, x)).re)
      = fun x => 2 * (normSq (A t x) - normSq (A t x) ^ 2)
        + 2 * reCLM ((1 + I * b) * (conj (A t x) * iteratedDeriv 2 (A t) x)) := by
    funext x
    rw [(dD t x).unique (h.equation t ht x)]
    simp only [reCLM_apply, normSq_apply, mul_re, mul_im, add_re, add_im, sub_re, sub_im,
      conj_re, conj_im, one_re, one_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have k1 : Continuous fun x => 2 * (normSq (A t x) - normSq (A t x) ^ 2) :=
    continuous_const.mul (cn.sub (cn.pow 2))
  have k2 : Continuous fun x => (1 + I * b) * (conj (A t x) * iteratedDeriv 2 (A t) x) :=
    continuous_const.mul cr
  have k3 : Continuous fun x =>
      2 * reCLM ((1 + I * b) * (conj (A t x) * iteratedDeriv 2 (A t) x)) :=
    continuous_const.mul (reCLM.continuous.comp k2)
  have re : ∫ x in (0 : ℝ)..L, reCLM ((1 + I * b) * (conj (A t x) * iteratedDeriv 2 (A t) x))
      = -K := by
    rw [reCLM.intervalIntegral_comp_comm (i k2), intervalIntegral.integral_const_mul, ← hJ, JK]
    simp
  have split : (fun x => normSq (A t x) - normSq (deriv (A t) x) - normSq (A t x) ^ 2)
      = fun x => (normSq (A t x) - normSq (A t x) ^ 2) - normSq (deriv (A t) x) :=
    funext fun x => by ring
  have k4 : Continuous fun x => normSq (A t x) - normSq (A t x) ^ 2 := cn.sub (cn.pow 2)
  rw [point, integral_add (k1.intervalIntegrable _ _) (k3.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, re, split,
    integral_sub (k4.intervalIntegrable _ _) (cn'.intervalIntegrable _ _), ← hK]
  ring

/-- **The mean of `|A|²` lies below the logistic solution**,
`m(t) ≤ m(0) e^{2t}/(1 + m(0)(e^{2t} - 1))`, for all `b` and `c`. -/
theorem meanSquare_le (h : IsForwardGinzburgLandauSolution b c A) (hL : 0 < L)
    (hp : ∀ t, 0 ≤ t → Function.Periodic (A t) L) (ht : 0 ≤ t) :
    meanSquare L A t ≤ meanSquare L A 0 * Real.exp (2 * t)
      / (1 + meanSquare L A 0 * (Real.exp (2 * t) - 1)) := by
  refine le_logistic_of_hasDerivAt ht
    (fun s hs => (h.hasDerivAt_integral_normSq hp hs).div_const L)
    (fun s _ => div_nonneg (integral_nonneg hL.le fun _ _ => normSq_nonneg _) hL.le)
    fun s hs => ?_
  obtain ⟨-, -, c1, -⟩ := h.space s
  have cn : Continuous fun x => normSq (A s x) :=
    continuous_normSq.comp (h.contDiff_slice s).continuous
  have cn' : Continuous fun x => normSq (deriv (A s) x) := continuous_normSq.comp c1
  have cs := sq_intervalIntegral_le cn hL.le
  rw [sub_zero] at cs
  have le : ∫ x in (0 : ℝ)..L, (normSq (A s x) - normSq (deriv (A s) x) - normSq (A s x) ^ 2)
      ≤ (∫ x in (0 : ℝ)..L, normSq (A s x)) - ∫ x in (0 : ℝ)..L, normSq (A s x) ^ 2 := by
    have k : Continuous fun x => normSq (A s x) - normSq (A s x) ^ 2 := cn.sub (cn.pow 2)
    have k' : Continuous fun x =>
        normSq (A s x) - normSq (deriv (A s) x) - normSq (A s x) ^ 2 :=
      (cn.sub cn').sub (cn.pow 2)
    have c2 : Continuous fun x => normSq (A s x) ^ 2 := cn.pow 2
    rw [← integral_sub (cn.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    exact integral_mono_on hL.le (k'.intervalIntegrable _ _) (k.intervalIntegrable _ _)
      fun x _ => by linarith [normSq_nonneg (deriv (A s) x)]
  unfold meanSquare
  set I₁ := ∫ x in (0 : ℝ)..L, normSq (A s x)
  set I₂ := ∫ x in (0 : ℝ)..L, normSq (A s x) ^ 2
  have h4 : (I₁ / L) ^ 2 ≤ I₂ / L := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hL 2) hL]
    have := mul_le_mul_of_nonneg_right cs hL.le
    linarith
  calc 2 * (∫ x in (0 : ℝ)..L, (normSq (A s x) - normSq (deriv (A s) x)
          - normSq (A s x) ^ 2)) / L
      ≤ 2 * (I₁ - I₂) / L := by gcongr
    _ = 2 * (I₁ / L - I₂ / L) := by ring
    _ ≤ 2 * (I₁ / L - (I₁ / L) ^ 2) := by linarith

/-- **The mean of `|A|²` is eventually at most `1`.** -/
theorem limsup_meanSquare_le_one (h : IsForwardGinzburgLandauSolution b c A) (hL : 0 < L)
    (hp : ∀ t, 0 ≤ t → Function.Periodic (A t) L) : limsup (meanSquare L A) atTop ≤ 1 := by
  have nonneg : ∀ t, 0 ≤ meanSquare L A t := fun t =>
    div_nonneg (integral_nonneg hL.le fun _ _ => normSq_nonneg _) hL.le
  have le : ∀ᶠ t in atTop, meanSquare L A t ≤ (1 - Real.exp (-(2 * t)))⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    refine (h.meanSquare_le hL hp ht.le).trans ?_
    set m := meanSquare L A 0
    have m0 : 0 ≤ m := nonneg 0
    have E : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.2 (by linarith)
    have E1 : 0 < Real.exp (2 * t) - 1 := sub_pos.2 E
    have e : (1 - Real.exp (-(2 * t)))⁻¹ = Real.exp (2 * t) / (Real.exp (2 * t) - 1) := by
      rw [Real.exp_neg]
      field_simp
    have den : 0 < 1 + m * (Real.exp (2 * t) - 1) := by positivity
    rw [e, div_le_div_iff₀ den E1]
    have := Real.exp_pos (2 * t)
    linarith
  have lim : Tendsto (fun t : ℝ => (1 - Real.exp (-(2 * t)))⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(2 * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    simpa using (h1.const_sub 1).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have low : IsCoboundedUnder (· ≤ ·) atTop (meanSquare L A) :=
    isCoboundedUnder_le_of_le atTop (x := 0) nonneg
  exact (limsup_le_limsup le low lim.isBoundedUnder_le).trans_eq lim.limsup_eq

/-- **The maximum principle** for the real equation: a periodic solution that starts with
`|A|² ≤ M`, where `M ≥ 1`, keeps this bound. -/
theorem normSq_le_of_real (h : IsForwardGinzburgLandauSolution 0 0 A) (hL : 0 < L)
    (hp : ∀ t, 0 ≤ t → Function.Periodic (A t) L) {M : ℝ} (hM : 1 ≤ M)
    (h0 : ∀ x, normSq (A 0 x) ≤ M) (ht : 0 ≤ t) (x : ℝ) : normSq (A t x) ≤ M := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- the maximum of `|A|² - ε s` on a period and `[0, t]`
  set ε := η / (t + 1) with hε
  have ε0 : 0 < ε := div_pos hη (by linarith)
  have εt : ε * t ≤ η := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hη.le
  set v : ℝ × ℝ → ℝ := fun p => normSq (A p.1 p.2) - ε * p.1 with hv
  have vc : Continuous v :=
    (continuous_normSq.comp h.contDiff.continuous).sub (continuous_const.mul continuous_fst)
  obtain ⟨⟨s, y⟩, hmem, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (s := Icc 0 t ×ˢ Icc 0 L) ⟨(0, 0), ⟨le_rfl, ht⟩, ⟨le_rfl, hL.le⟩⟩ vc.continuousOn
  have hs := hmem.1
  have red : ∀ s' ∈ Icc 0 t, ∀ z, v (s', z) ≤ v (s, y) := by
    intro s' hs' z
    obtain ⟨z', hz', e⟩ := (hp s' hs'.1).exists_mem_Ico₀ hL z
    have : v (s', z) = v (s', z') := by simp only [hv, e]
    rw [this]
    exact hmax (show (s', z') ∈ Icc 0 t ×ˢ Icc 0 L from ⟨hs', Ico_subset_Icc_self hz'⟩)
  have top : v (s, y) ≤ M := by
    by_contra hc
    rw [not_le] at hc
    have s0 : 0 < s := by
      rcases hs.1.lt_or_eq with h1 | h1
      · exact h1
      have : v (s, y) = normSq (A 0 y) := by
        have s0' : s = 0 := h1.symm
        simp [hv, s0']
      linarith [h0 y]
    have big : 1 < normSq (A s y) := by
      have : v (s, y) ≤ normSq (A s y) := by
        have := mul_nonneg ε0.le hs.1
        simp only [hv]
        linarith
      linarith
    obtain ⟨d0, d1, c1, -⟩ := h.space s
    set w : ℝ → ℝ := fun z => normSq (A s z) with hw
    have dw : ∀ z, HasDerivAt w (2 * (conj (A s z) * deriv (A s) z).re) z := fun z =>
      hasDerivAt_normSq_comp (d0 z)
    have dw' : HasDerivAt (fun z => 2 * (conj (A s z) * deriv (A s) z).re)
        (2 * (normSq (deriv (A s) y) + (conj (A s y) * iteratedDeriv 2 (A s) y).re)) y := by
      have dc : HasDerivAt (fun z => conj (A s z)) (conj (deriv (A s) y)) y :=
        conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y (d0 y)
      refine ((reCLM.hasFDerivAt.comp_hasDerivAt y (dc.fun_mul (d1 y))).const_mul
        2).congr_deriv ?_
      simp only [reCLM_apply, add_re, normSq_apply, mul_re, conj_re, conj_im]
      ring
    have second : normSq (deriv (A s) y) + (conj (A s y) * iteratedDeriv 2 (A s) y).re ≤ 0 := by
      have loc : IsLocalMax w y := Eventually.of_forall fun z => by
        have := red s hs z
        simp only [hv] at this
        simp only [hw]
        linarith
      have := deriv_deriv_nonpos_of_isLocalMax (dw y).continuousAt loc
      rw [funext fun z => (dw z).deriv, dw'.deriv] at this
      linarith
    -- the derivative in time at the maximum
    obtain ⟨D, -, dD⟩ := h.time
    have dt := hasDerivAt_normSq_comp (dD s y)
    have left : ε ≤ 2 * (conj (A s y) * D (s, y)).re := by
      have dv := dt.sub ((hasDerivAt_id s).const_mul ε)
      rw [mul_one] at dv
      have lim := (hasDerivAt_iff_tendsto_slope.1 dv).mono_left
        (nhdsLT_le_nhdsNE s)
      have pos : 0 ≤ 2 * (conj (A s y) * D (s, y)).re - ε := by
        refine ge_of_tendsto lim ?_
        filter_upwards [Ioo_mem_nhdsLT s0] with z hz
        rw [slope_def_field]
        refine div_nonneg_of_nonpos ?_ (by linarith [hz.2])
        have := red z ⟨hz.1.le, hz.2.le.trans hs.2⟩ y
        simp only [hv] at this
        simp only [Pi.sub_apply, id_eq]
        linarith
      linarith
    have eq : (conj (A s y) * D (s, y)).re
        = normSq (A s y) - normSq (A s y) ^ 2
          + (conj (A s y) * iteratedDeriv 2 (A s) y).re := by
      rw [(dD s y).unique (h.equation s hs.1 y)]
      simp only [ofReal_zero, mul_zero, add_zero, one_mul, normSq_apply, mul_re, mul_im, add_re,
        add_im, sub_re, sub_im, conj_re, conj_im, ofReal_re, ofReal_im]
      ring
    have : normSq (A s y) - normSq (A s y) ^ 2 ≤ 0 := by nlinarith
    linarith [normSq_nonneg (deriv (A s) y)]
  have := red t ⟨ht, le_rfl⟩ x
  simp only [hv] at this
  linarith

end IsForwardGinzburgLandauSolution

end PhysicsMath.StatisticalMechanics.SelfOrganization
