module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.Langevin
public import PhysicsMath.Mathematics.LayerCalculus

/-!
# Thermal fluctuations of a single magnetic particle (Brown's equation)

A particle of magnetic moment `μ` with the energy `V(z)`, `z = m_z`, in a random field. The
distribution `p(z, t)` obeys

  `∂_t p = ∂_z ((1 - z²)(D ∂_z p + c V' p))`,  `c = αγ/((1 + α²)μ)`.

The Boltzmann distribution `e^{-V/T}` is stationary exactly if `D = cT`: the strength of the noise
follows from the damping. Then the relative entropy to it does not increase. In a field `B` the
mean of `z` in equilibrium is the Langevin function `L(μB/T)`, and without energy the mean decays
as `e^{-2Dt}`.

## Physical assumptions
The equation of Brown (the Fokker-Planck equation of the stochastic Gilbert equation for an energy
with axial symmetry) is an input that describes the model. It is not derived here.
`T` is the temperature in units of energy.

Not covered: the derivation from the stochastic equation, the existence of solutions, and energies
without axial symmetry.

## Main definitions
- `brownFlux D c V p z`, `IsBrownSolution D c V p`, `relativeEntropy V T p`, `meanMagnetization p`

## Main results
- `boltzmann_stationary_iff`: fluctuation and dissipation
- `antitoneOn_relativeEntropy`
- `mean_boltzmann_field`
- `IsBrownSolution.mean_free`, `isBrownSolution_free`

## References
- W. F. Brown, *Thermal Fluctuations of a Single-Domain Particle*, Phys. Rev. **130**, 1677 (1963)
-/

@[expose] public section

open Real MeasureTheory Set Filter Function PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- `(1 - z²)(D ∂_z p + c V' p)`: the probability current, up to its sign. -/
noncomputable def brownFlux (D c : ℝ) (V p : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 - z ^ 2) * (D * deriv p z + c * deriv V z * p z)

/-- A twice continuously differentiable solution of Brown's equation for `t > 0`. -/
structure IsBrownSolution (D c : ℝ) (V : ℝ → ℝ) (p : ℝ → ℝ → ℝ) : Prop where
  /-- The distribution is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 ↿p
  /-- The equation holds on `[-1, 1]`. -/
  equation : ∀ t, 0 < t → ∀ z ∈ Icc (-1 : ℝ) 1,
    HasDerivAt (fun s => p s z) (deriv (brownFlux D c V (p t)) z) t

/-- The entropy of `p` relative to `e^{-V/T}`: `∫ p log (p e^{V/T})`. -/
noncomputable def relativeEntropy (V : ℝ → ℝ) (T : ℝ) (p : ℝ → ℝ) : ℝ :=
  ∫ z in (-1 : ℝ)..1, p z * log (p z * exp (V z / T))

/-- `∫ z p(z) dz`. -/
noncomputable def meanMagnetization (p : ℝ → ℝ) : ℝ := ∫ z in (-1 : ℝ)..1, z * p z

variable {D c T : ℝ} {V q : ℝ → ℝ} {p : ℝ → ℝ → ℝ}

private theorem contDiff_brownFlux (hV : ContDiff ℝ 2 V) (hq : ContDiff ℝ 2 q) (D c : ℝ) :
    ContDiff ℝ 1 (brownFlux D c V q) := by
  have hq' : ContDiff ℝ 1 (deriv q) := hq.deriv'
  have hV' : ContDiff ℝ 1 (deriv V) := hV.deriv'
  have hq1 : ContDiff ℝ 1 q := hq.of_le one_le_two
  unfold brownFlux
  fun_prop

private theorem brownFlux_one (D c : ℝ) (V q : ℝ → ℝ) : brownFlux D c V q 1 = 0 := by
  simp [brownFlux]

private theorem brownFlux_neg_one (D c : ℝ) (V q : ℝ → ℝ) : brownFlux D c V q (-1) = 0 := by
  simp [brownFlux]

/-- **Fluctuation and dissipation**: for a potential that is not constant, `e^{-V/T}` is
stationary exactly if `D = cT`. -/
theorem boltzmann_stationary_iff (hV : ContDiff ℝ 2 V) (hT : T ≠ 0)
    (hne : ∃ z ∈ Ioo (-1 : ℝ) 1, deriv V z ≠ 0) :
    (∀ z ∈ Ioo (-1 : ℝ) 1, deriv (brownFlux D c V fun y => exp (-V y / T)) z = 0)
      ↔ D = c * T := by
  set q : ℝ → ℝ := fun y => exp (-V y / T) with hq
  have hqc : ContDiff ℝ 2 q := (hV.neg.div_const T).exp
  have hF : ∀ z, brownFlux D c V q z = (1 - z ^ 2) * ((c - D / T) * deriv V z * q z) := fun z => by
    have h : HasDerivAt q (q z * (-deriv V z / T)) z :=
      ((hV.differentiable two_ne_zero z).hasDerivAt.neg.div_const T).exp
    rw [brownFlux, h.deriv]
    ring
  constructor
  · intro h
    have hFc := contDiff_brownFlux hV hqc D c
    have h0 : ∀ z ∈ Icc (-1 : ℝ) 1, brownFlux D c V q z = brownFlux D c V q (-1) := by
      intro z hz
      refine constant_of_has_deriv_right_zero (a := -1) (b := 1) hFc.continuous.continuousOn
        (fun y hy => ?_) z hz
      have hd : ∀ y ∈ Ioo (-1 : ℝ) 1, deriv (brownFlux D c V q) y = 0 := h
      have hy' : deriv (brownFlux D c V q) y = 0 := by
        have hcl : Icc (-1 : ℝ) 1 ⊆ {y | deriv (brownFlux D c V q) y = 0} := by
          rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
          exact closure_minimal hd (isClosed_eq (hFc.continuous_deriv le_rfl) continuous_const)
        exact hcl (Ico_subset_Icc_self hy)
      exact hy' ▸ (hFc.differentiable one_ne_zero y).hasDerivAt.hasDerivWithinAt
    obtain ⟨z, hz, hV0⟩ := hne
    have h1 := h0 z (Ioo_subset_Icc_self hz)
    rw [brownFlux_neg_one, hF] at h1
    have h2 : 1 - z ^ 2 ≠ 0 := by
      have : z ^ 2 < 1 := by
        rw [sq_lt_one_iff_abs_lt_one, abs_lt]
        exact hz
      linarith
    have h3 : c - D / T = 0 := by
      simpa [h2, hV0, q, (exp_pos _).ne'] using h1
    rw [sub_eq_zero] at h3
    rw [h3, div_mul_cancel₀ _ hT]
  · intro h z _
    have e : brownFlux D c V q = fun _ => 0 := by
      funext y
      rw [hF, h, mul_div_cancel_right₀ _ hT, sub_self, zero_mul, zero_mul, mul_zero]
    rw [e, deriv_const]

/-- The time derivative of a smooth distribution, continuous in both variables. -/
private theorem hasDerivAt_time (h : ContDiff ℝ 2 ↿p) :
    Continuous ↿(fun s z => fderiv ℝ ↿p (s, z) (1, 0)) ∧
      ∀ s z, HasDerivAt (fun r => p r z) (fderiv ℝ ↿p (s, z) (1, 0)) s := by
  refine ⟨(h.continuous_fderiv two_ne_zero).clm_apply continuous_const, fun s z => ?_⟩
  exact ((h.differentiable two_ne_zero (s, z)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s z)))

private theorem contDiff_slice (h : ContDiff ℝ 2 ↿p) (t : ℝ) : ContDiff ℝ 2 (p t) :=
  h.comp (contDiff_const.prodMk contDiff_id)

/-- The derivative of the relative entropy: `-D ∫ (1 - z²) p (∂_z p/p + V'/T)²`. -/
private theorem hasDerivAt_relativeEntropy (h : IsBrownSolution D c V p) (hV : ContDiff ℝ 2 V)
    (hT : T ≠ 0) (hD : D = c * T) (hpos : ∀ t, 0 < t → ∀ z ∈ Icc (-1 : ℝ) 1, 0 < p t z)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => relativeEntropy V T (p s))
      (-∫ z in (-1 : ℝ)..1,
        D * ((1 - z ^ 2) * (p t z * (deriv (p t) z / p t z + deriv V z / T) ^ 2))) t := by
  set pt : ℝ → ℝ → ℝ := fun s z => fderiv ℝ ↿p (s, z) (1, 0) with hpt
  obtain ⟨hptc, hptd⟩ := hasDerivAt_time h.contDiff
  have hpc : Continuous ↿p := h.contDiff.continuous
  have hVc : Continuous V := hV.continuous
  have huIcc : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  -- an integrand that equals the one of the entropy where `p > 0`
  set F : ℝ → ℝ → ℝ := fun s z => p s z * (log (p s z) + V z / T) with hF
  set F' : ℝ → ℝ → ℝ := fun s z => pt s z * (log (p s z) + V z / T + 1) with hF'
  have hδ : 0 < t / 2 := half_pos ht
  have hsub : ∀ s ∈ Metric.closedBall t (t / 2), 0 < s := fun s hs => by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs
    linarith [hs.1]
  have heq : ∀ s, 0 < s → relativeEntropy V T (p s) = ∫ z in (-1 : ℝ)..1, F s z := fun s hs => by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [huIcc] at hz
    simp only [hF]
    rw [log_mul (hpos s hs z hz).ne' (exp_pos _).ne', log_exp]
  have hF'c : ContinuousOn ↿F' (Metric.closedBall t (t / 2) ×ˢ Icc (-1 : ℝ) 1) := by
    refine hptc.continuousOn.mul ((ContinuousOn.add ?_ ?_).add continuousOn_const)
    · exact hpc.continuousOn.log fun x hx => (hpos _ (hsub _ hx.1) _ hx.2).ne'
    · exact ((hVc.comp continuous_snd).div_const T).continuousOn
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t (t / 2)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn hF'c
  have hFm : ∀ s, Measurable (F s) := fun s => by
    have h1 : Measurable (p s) := (contDiff_slice h.contDiff s).continuous.measurable
    exact h1.mul (h1.log.add (hVc.measurable.div_const T))
  have hFi : ContinuousOn (F t) (uIcc (-1 : ℝ) 1) := by
    rw [huIcc]
    have h1 := (contDiff_slice h.contDiff t).continuous
    exact h1.continuousOn.mul ((h1.continuousOn.log fun z hz => (hpos t ht z hz).ne').add
      (hVc.div_const T).continuousOn)
  have hF't : ContinuousOn (F' t) (Icc (-1 : ℝ) 1) :=
    hF'c.comp (Continuous.prodMk_right t).continuousOn
      fun z hz => ⟨Metric.mem_closedBall_self hδ.le, hz⟩
  have hmem : uIoc (-1 : ℝ) 1 ⊆ Icc (-1) 1 := huIcc ▸ uIoc_subset_uIcc
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (x₀ := t) (a := -1) (b := 1) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds t hδ)
    (Eventually.of_forall fun s => (hFm s).aestronglyMeasurable)
    hFi.intervalIntegrable
    ((hF't.mono hmem).aestronglyMeasurable measurableSet_uIoc)
    (ae_of_all _ fun z hz s hs => hC (s, z) ⟨hs, hmem hz⟩)
    intervalIntegrable_const
    (ae_of_all _ fun z hz s hs => by
      have h0 := (hpos s (hsub s hs) z (hmem hz)).ne'
      refine ((hptd s z).mul (((hptd s z).log h0).add_const (V z / T))).congr_deriv ?_
      simp only [hF', hpt]
      field_simp)).2
  have hev : (fun s => relativeEntropy V T (p s)) =ᶠ[𝓝 t] fun s => ∫ z in (-1 : ℝ)..1, F s z := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using heq s hs
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  -- integration by parts
  set J := brownFlux D c V (p t) with hJ
  have hq := contDiff_slice h.contDiff t
  have hJc := contDiff_brownFlux hV hq D c
  set u : ℝ → ℝ := fun z => log (p t z) + V z / T + 1 with hu
  set u' : ℝ → ℝ := fun z => deriv (p t) z / p t z + deriv V z / T with hu'
  have hud : ∀ z ∈ uIcc (-1 : ℝ) 1, HasDerivAt u (u' z) z := fun z hz => by
    rw [huIcc] at hz
    exact (((hq.differentiable two_ne_zero z).hasDerivAt.log (hpos t ht z hz).ne').add
      ((hV.differentiable two_ne_zero z).hasDerivAt.div_const T)).add_const 1
  have hu'c : ContinuousOn u' (uIcc (-1 : ℝ) 1) := by
    rw [huIcc]
    exact ((hq.continuous_deriv one_le_two).continuousOn.div hq.continuous.continuousOn
      fun z hz => (hpos t ht z hz).ne').add
      ((hV.continuous_deriv one_le_two).div_const T).continuousOn
  have h1 : ∫ z in (-1 : ℝ)..1, F' t z = ∫ z in (-1 : ℝ)..1, u z * deriv J z := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [huIcc] at hz
    have e : pt t z = deriv J z := (hptd t z).unique (h.equation t ht z hz)
    simp only [hF', hu, e]
    ring
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1) (u := u)
    (v := J) (u' := u') (v' := deriv J) hud
    (fun z _ => (hJc.differentiable one_ne_zero z).hasDerivAt) hu'c.intervalIntegrable
    ((hJc.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [h1, h2, hJ, brownFlux_one, brownFlux_neg_one, mul_zero, mul_zero, sub_zero, zero_sub]
  congr 1
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [huIcc] at hz
  have h0 := (hpos t ht z hz).ne'
  simp only [hu', brownFlux, hD]
  field_simp

/-- **The relative entropy to the Boltzmann distribution does not increase** along positive
solutions, if `D = cT ≥ 0`. -/
theorem antitoneOn_relativeEntropy (h : IsBrownSolution D c V p) (hV : ContDiff ℝ 2 V)
    (hT : T ≠ 0) (hD : D = c * T) (hD0 : 0 ≤ D)
    (hpos : ∀ t, 0 < t → ∀ z ∈ Icc (-1 : ℝ) 1, 0 < p t z) :
    AntitoneOn (fun t => relativeEntropy V T (p t)) (Ioi 0) := by
  have hd := fun t (ht : 0 < t) => hasDerivAt_relativeEntropy h hV hT hD hpos ht
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Ioi] at ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at ht
    rw [(hd t ht).deriv, neg_nonpos]
    refine intervalIntegral.integral_nonneg (by norm_num) fun z hz => ?_
    have h1 : 0 ≤ 1 - z ^ 2 := by
      have : z ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_le]
        exact hz
      linarith
    exact mul_nonneg hD0 (mul_nonneg h1 (mul_nonneg (hpos t ht z hz).le (sq_nonneg _)))

/-- **In a field `B` the mean of `z` in equilibrium is `L(μB/T)`**, with the Langevin function
`L`; the energy is `V(z) = -μBz`. -/
theorem mean_boltzmann_field (μ B T : ℝ) :
    (∫ z in (-1 : ℝ)..1, z * exp (-(-(μ * B * z)) / T))
        / (∫ z in (-1 : ℝ)..1, exp (-(-(μ * B * z)) / T)) = langevin (μ * B / T) := by
  have e : ∀ z : ℝ, exp (-(-(μ * B * z)) / T) = exp (μ * B / T * z) := fun z => by
    rw [neg_neg]
    congr 1
    ring
  have h1 : ∫ z in (-1 : ℝ)..1, z * exp (-(-(μ * B * z)) / T) = expMoment 1 (μ * B / T) := by
    simp only [expMoment, pow_one, e]
  have h0 : ∫ z in (-1 : ℝ)..1, exp (-(-(μ * B * z)) / T) = expMoment 0 (μ * B / T) := by
    simp only [expMoment, pow_zero, one_mul, e]
  rw [h1, h0, integral_mul_exp_eq_langevin, mul_div_cancel_right₀ _ (expMoment_zero_pos _).ne']

/-- **Without energy the mean magnetization decays as `e^{-2Dt}`.** -/
theorem IsBrownSolution.mean_free (h : IsBrownSolution D c (fun _ => 0) p) {t : ℝ} (ht : 0 ≤ t) :
    meanMagnetization (p t) = meanMagnetization (p 0) * exp (-(2 * D * t)) := by
  set pt : ℝ → ℝ → ℝ := fun s z => fderiv ℝ ↿p (s, z) (1, 0) with hpt
  obtain ⟨hptc, hptd⟩ := hasDerivAt_time h.contDiff
  have hpc : Continuous ↿p := h.contDiff.continuous
  have huIcc : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hF : Continuous (uncurry fun s z => z * p s z) := continuous_snd.mul hpc
  have hd : ∀ s, HasDerivAt (fun s => meanMagnetization (p s))
      (∫ z in (-1 : ℝ)..1, z * pt s z) s := fun s =>
    hasDerivAt_intervalIntegral_of_continuous_uncurry (F := fun s z => z * p s z)
      (F' := fun s z => z * pt s z) hF (continuous_snd.mul hptc)
      (fun s z => (hptd s z).const_mul z) _ _ _
  have hode : ∀ s, 0 < s → ∫ z in (-1 : ℝ)..1, z * pt s z = -(2 * D) * meanMagnetization (p s) := by
    intro s hs
    have hq := contDiff_slice h.contDiff s
    set J := brownFlux D c (fun _ => 0) (p s) with hJ
    have hJc : ContDiff ℝ 1 J := contDiff_brownFlux contDiff_const hq D c
    have hqd : ∀ z, HasDerivAt (p s) (deriv (p s) z) z := fun z =>
      (hq.differentiable two_ne_zero z).hasDerivAt
    have hq' : Continuous (deriv (p s)) := hq.continuous_deriv one_le_two
    have h1 : ∫ z in (-1 : ℝ)..1, z * pt s z = ∫ z in (-1 : ℝ)..1, z * deriv J z := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [huIcc] at hz
      have e : pt s z = deriv J z := (hptd s z).unique (h.equation s hs z hz)
      simp only [e]
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
      (u := fun z => z) (v := J) (u' := fun _ => 1) (v' := deriv J) (fun z _ => hasDerivAt_id z)
      (fun z _ => (hJc.differentiable one_ne_zero z).hasDerivAt) intervalIntegrable_const
      ((hJc.continuous_deriv le_rfl).intervalIntegrable _ _)
    have h3 : ∫ z in (-1 : ℝ)..1, J z = D * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) * deriv (p s) z := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => ?_
      simp only [hJ, brownFlux, deriv_const', mul_zero, zero_mul, add_zero]
      ring
    have h4 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
      (u := fun z => 1 - z ^ 2) (v := p s) (u' := fun z => -(2 * z)) (v' := deriv (p s))
      (fun z _ => by simpa using (hasDerivAt_pow 2 z).const_sub 1) (fun z _ => hqd z)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hq'.intervalIntegrable _ _)
    have h5 : ∫ z in (-1 : ℝ)..1, -(2 * z) * p s z = -2 * meanMagnetization (p s) := by
      rw [meanMagnetization, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => ?_
      ring
    rw [h1, h2]
    simp only [one_mul]
    rw [h3, h4, h5, hJ, brownFlux_one, brownFlux_neg_one]
    ring
  -- `e^{2Dt} m(t)` is constant
  set g : ℝ → ℝ := fun s => meanMagnetization (p s) * exp (2 * D * s) with hg
  have hgd : ∀ s, HasDerivAt g ((∫ z in (-1 : ℝ)..1, z * pt s z) * exp (2 * D * s)
      + meanMagnetization (p s) * (exp (2 * D * s) * (2 * D))) s := fun s => by
    have h1 : HasDerivAt (fun s => 2 * D * s) (2 * D) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * D)
    exact (hd s).mul h1.exp
  have hconst : g t = g 0 := by
    refine constant_of_has_deriv_right_zero (a := 0) (b := t)
      (fun s _ => (hgd s).continuousAt.continuousWithinAt) (fun s hs => ?_) t
      (right_mem_Icc.2 ht)
    have hzero : ∀ s ∈ Ici (0 : ℝ), (∫ z in (-1 : ℝ)..1, z * pt s z) * exp (2 * D * s)
        + meanMagnetization (p s) * (exp (2 * D * s) * (2 * D)) = 0 := by
      have hc : Continuous fun s => (∫ z in (-1 : ℝ)..1, z * pt s z) * exp (2 * D * s)
          + meanMagnetization (p s) * (exp (2 * D * s) * (2 * D)) := by
        have h1 : Continuous fun s => ∫ z in (-1 : ℝ)..1, z * pt s z :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun s z => z * pt s z) (continuous_snd.mul hptc) _ _
        have h2 : Continuous fun s => meanMagnetization (p s) :=
          continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
        fun_prop
      have hsub : Ioi (0 : ℝ) ⊆ {s | (∫ z in (-1 : ℝ)..1, z * pt s z) * exp (2 * D * s)
          + meanMagnetization (p s) * (exp (2 * D * s) * (2 * D)) = 0} := fun s hs => by
        rw [mem_ofPred_eq, hode s hs]
        ring
      rw [← closure_Ioi (0 : ℝ)]
      exact closure_minimal hsub (isClosed_eq hc continuous_const)
    exact (hzero s hs.1 ▸ hgd s).hasDerivWithinAt
  simp only [hg, mul_zero, exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- A solution without energy: `p = 1/2 + a z e^{-2Dt}`. -/
theorem isBrownSolution_free (D c a : ℝ) :
    IsBrownSolution D c (fun _ => 0) fun t z => 1 / 2 + a * z * exp (-(2 * D * t)) := by
  refine ⟨?_, fun t _ z _ => ?_⟩
  · change ContDiff ℝ 2 fun x : ℝ × ℝ => 1 / 2 + a * x.2 * exp (-(2 * D * x.1))
    fun_prop
  have e : brownFlux D c (fun _ => 0) (fun y => 1 / 2 + a * y * exp (-(2 * D * t)))
      = fun y => (1 - y ^ 2) * (D * (a * exp (-(2 * D * t)))) := by
    funext y
    have h : HasDerivAt (fun y => 1 / 2 + a * y * exp (-(2 * D * t)))
          (a * exp (-(2 * D * t))) y := by
      simpa using (((hasDerivAt_id y).const_mul a).mul_const (exp (-(2 * D * t)))).const_add (1 / 2)
    simp only [brownFlux, h.deriv, deriv_const', mul_zero, zero_mul, add_zero]
  have h1 : HasDerivAt (fun y => (1 - y ^ 2) * (D * (a * exp (-(2 * D * t)))))
      (-(2 * z) * (D * (a * exp (-(2 * D * t))))) z := by
    simpa using ((hasDerivAt_pow 2 z).const_sub 1).mul_const (D * (a * exp (-(2 * D * t))))
  have h2 : HasDerivAt (fun s => -(2 * D * s)) (-(2 * D)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * D)).fun_neg
  rw [e, h1.deriv]
  refine ((h2.exp.const_mul (a * z)).const_add (1 / 2)).congr_deriv ?_
  ring

end PhysicsMath.CondensedMatter.Micromagnetism
