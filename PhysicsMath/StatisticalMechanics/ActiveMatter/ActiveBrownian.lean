module

public import Mathlib.Probability.Independence.Integration
public import PhysicsMath.StatisticalMechanics.ActiveMatter.RunAndTumbleDisplacement
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Diffusion

/-!
# The active Brownian particle in the plane

A particle moves in the plane with the constant speed `v` in the direction `n = (cos θ, sin θ)`,
and the angle does a Brownian motion, `θ = θ₀ + √(2 D_r) B`. A translational noise
`√(2 D_T) (W₁, W₂)` may be added to the position. Then

`⟨n(t) · n(s)⟩ = e^{-D_r |t-s|}`,
`⟨|x(t) - x(0)|²⟩ = (2v²/D_r²) (D_r t - 1 + e^{-D_r t}) + 4 D_T t`,

and for long times the particle diffuses with the constant `D_T + v²/(2 D_r)`. Without
translational noise the mean square displacement is that of a run-and-tumble particle with the
tumbling rate `D_r/2`.

## Physical assumptions
The equations `θ = θ₀ + √(2 D_r) B` and `x' = v n(θ)` plus noise are the description of the
particle. The Brownian motions are those of the postulate of Brownian motion (`IsRandomForce`).

Not covered: the distribution of the position, and particles in potentials or with
interactions.

## Main definitions
- `activeAngle`, `activeDisplacement₁`, `activeDisplacement₂`

## Main results
- `integral_direction_correlation`
- `integral_sq_activeDisplacement`, `integral_sq_activeDisplacement_noise`
- `tendsto_activeBrownian_diffusion`

## References
- M. E. Cates, J. Tailleur, *Motility-Induced Phase Separation*, Annu. Rev. Condens. Matter Phys.
  **6**, 219 (2015)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Topology

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

open BrownianMotion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B W₁ W₂ : ℝ≥0 → Ω → ℝ}
  {v Dr DT θ₀ s t : ℝ}

/-- The angle of the direction of motion, `θ(t) = θ₀ + √(2 D_r) B(t)`. -/
noncomputable def activeAngle (θ₀ Dr : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  θ₀ + √(2 * Dr) * B t.toNNReal ω

/-- The first component `v ∫₀ᵗ cos θ` of the self-propelled displacement. -/
noncomputable def activeDisplacement₁ (v θ₀ Dr : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  v * ∫ s in 0..t, cos (activeAngle θ₀ Dr B s ω)

/-- The second component `v ∫₀ᵗ sin θ` of the self-propelled displacement. -/
noncomputable def activeDisplacement₂ (v θ₀ Dr : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  v * ∫ s in 0..t, sin (activeAngle θ₀ Dr B s ω)

private theorem continuous_angle (h : IsRandomForce B P) (ω : Ω) :
    Continuous fun t => activeAngle θ₀ Dr B t ω :=
  continuous_const.add (continuous_const.mul ((h.continuous ω).comp continuous_real_toNNReal))

private theorem measurable_angle (h : IsRandomForce B P) :
    Measurable (uncurry fun t ω => activeAngle θ₀ Dr B t ω) :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun t ω => activeAngle θ₀ Dr B t ω) (continuous_angle h) fun t =>
    (measurable_const.add ((h.measurable t.toNNReal).const_mul _)).stronglyMeasurable).measurable

/-- **The directions lose their memory**: `⟨n(t) · n(s)⟩ = e^{-D_r |t-s|}`. -/
theorem integral_direction_correlation (h : IsRandomForce B P) (hDr : 0 ≤ Dr) (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    ∫ ω, cos (activeAngle θ₀ Dr B t ω) * cos (activeAngle θ₀ Dr B s ω)
        + sin (activeAngle θ₀ Dr B t ω) * sin (activeAngle θ₀ Dr B s ω) ∂P
      = exp (-Dr * |t - s|) := by
  have hlaw := h.brownian.toIsPreBrownianReal.hasLaw_sub t.toNNReal s.toNNReal
  set c := √(2 * Dr) with hc
  have e : ∀ ω, cos (activeAngle θ₀ Dr B t ω) * cos (activeAngle θ₀ Dr B s ω)
      + sin (activeAngle θ₀ Dr B t ω) * sin (activeAngle θ₀ Dr B s ω)
      = cos (c * (B t.toNNReal - B s.toNNReal) ω) := fun ω => by
    rw [← cos_sub]
    simp only [activeAngle, ← hc, Pi.sub_apply]
    ring_nf
  simp only [e]
  have hchar : ∀ w : ℝ≥0, ∫ x, cos (c * x) ∂gaussianReal 0 w = exp (-(c ^ 2 * w / 2)) := by
    intro w
    have h1 := charFun_gaussianReal (μ := 0) (v := w) c
    rw [charFun_apply_real] at h1
    have hi : Integrable (fun x : ℝ => Complex.exp (c * x * Complex.I)) (gaussianReal 0 w) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    have h2 := congrArg Complex.re h1
    rw [← RCLike.re_eq_complex_re, ← integral_re hi] at h2
    simp only [RCLike.re_eq_complex_re, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re] at h2
    rw [h2]
    simp [Complex.exp_re, ← Complex.ofReal_pow, mul_comm]
  have := hlaw.integral_comp (f := fun x => cos (c * x)) (by fun_prop)
  simp only [comp_def] at this
  rw [this, hchar, hc, sq_sqrt (by linarith)]
  have hdist : (nnDist (t.toNNReal : ℝ) (s.toNNReal : ℝ) : ℝ) = |t - s| := by
    rw [coe_nnDist, Real.dist_eq, Real.coe_toNNReal _ ht, Real.coe_toNNReal _ hs]
  congr 1
  change -(2 * Dr * (nnDist (t.toNNReal : ℝ) (s.toNNReal : ℝ) : ℝ) / 2) = -Dr * |t - s|
  rw [hdist]
  ring

/-- **The mean square displacement of the active Brownian particle** is that of a run-and-tumble
particle with the rate `D_r/2`. -/
theorem integral_sq_activeDisplacement (h : IsRandomForce B P)
    (hDr : 0 ≤ Dr) (ht : 0 ≤ t) :
    ∫ ω, activeDisplacement₁ v θ₀ Dr B t ω ^ 2 + activeDisplacement₂ v θ₀ Dr B t ω ^ 2 ∂P
      = runAndTumbleMeanSquare v (Dr / 2) t := by
  have := h.brownian.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  set μ : Measure ℝ := volume.restrict (Ioc 0 t) with hμ
  have hfin : IsFiniteMeasure μ := by
    rw [hμ]
    infer_instance
  set θ := fun s ω => activeAngle θ₀ Dr B s ω with hθ
  set G : Ω → ℝ × ℝ → ℝ := fun ω z =>
    cos (θ z.1 ω) * cos (θ z.2 ω) + sin (θ z.1 ω) * sin (θ z.2 ω) with hG
  have hθm : Measurable (uncurry θ) := measurable_angle h
  have hGm : Measurable (uncurry G) := by
    have h1 : Measurable fun p : Ω × (ℝ × ℝ) => θ p.2.1 p.1 :=
      hθm.comp (measurable_snd.fst.prodMk measurable_fst)
    have h2 : Measurable fun p : Ω × (ℝ × ℝ) => θ p.2.2 p.1 :=
      hθm.comp (measurable_snd.snd.prodMk measurable_fst)
    exact ((measurable_cos.comp h1).mul (measurable_cos.comp h2)).add
      ((measurable_sin.comp h1).mul (measurable_sin.comp h2))
  have hGi : Integrable (uncurry G) (P.prod (μ.prod μ)) :=
    Integrable.of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      simp only [uncurry, hG, ← cos_sub, norm_eq_abs, abs_cos_le_one])
  have hsq : ∀ ω, activeDisplacement₁ v θ₀ Dr B t ω ^ 2 + activeDisplacement₂ v θ₀ Dr B t ω ^ 2
      = v ^ 2 * ∫ z, G ω z ∂μ.prod μ := fun ω => by
    have hc : Continuous fun s => θ s ω := continuous_angle h ω
    have hi : ∀ f : ℝ → ℝ, Continuous f → (∀ x, |f x| ≤ 1) →
        Integrable (fun z : ℝ × ℝ => f (θ z.1 ω) * f (θ z.2 ω)) (μ.prod μ) := fun f hf hb => by
      have hfi : Integrable (fun s => f (θ s ω)) μ :=
        Integrable.of_bound (hf.comp hc).aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _)
      exact hfi.mul_prod hfi
    simp only [hG]
    rw [integral_add (hi cos continuous_cos abs_cos_le_one) (hi sin continuous_sin abs_sin_le_one),
      integral_prod_mul (fun s => cos (θ s ω)) (fun s => cos (θ s ω)),
      integral_prod_mul (fun s => sin (θ s ω)) (fun s => sin (θ s ω))]
    simp only [activeDisplacement₁, activeDisplacement₂, intervalIntegral.integral_of_le ht,
      hθ, hμ]
    ring
  have hcorr : ∀ᵐ z ∂μ.prod μ, ∫ ω, G ω z ∂P = exp (-Dr * |z.1 - z.2|) := by
    rw [hμ, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    exact integral_direction_correlation h hDr hz.2.1.le hz.1.1.le
  simp only [hsq]
  rw [integral_const_mul, integral_integral_swap hGi, integral_congr_ae hcorr,
    runAndTumbleMeanSquare, integral_prod]
  · simp only [intervalIntegral.integral_of_le ht, hμ, mul_div_cancel₀ Dr two_ne_zero]
  · refine (hGi.integral_prod_right).congr ?_
    exact hcorr

/-- Without translational noise: `⟨|x(t) - x(0)|²⟩ = (2v²/D_r²) (D_r t - 1 + e^{-D_r t})`. -/
theorem integral_sq_activeDisplacement_eq (h : IsRandomForce B P)
    (hDr : 0 < Dr) (ht : 0 ≤ t) :
    ∫ ω, activeDisplacement₁ v θ₀ Dr B t ω ^ 2 + activeDisplacement₂ v θ₀ Dr B t ω ^ 2 ∂P
      = 2 * v ^ 2 / Dr ^ 2 * (Dr * t - 1 + exp (-Dr * t)) := by
  rw [integral_sq_activeDisplacement h hDr.le ht,
    runAndTumbleMeanSquare_eq v (div_pos hDr two_pos).ne' ht,
    mul_div_cancel₀ Dr two_ne_zero]
  have := hDr.ne'
  field_simp
  ring

private theorem moments_brownian {W : ℝ≥0 → Ω → ℝ} (h : IsRandomForce W P) (ht : 0 ≤ t) :
    MemLp (W t.toNNReal) 2 P ∧ ∫ ω, W t.toNNReal ω ∂P = 0 ∧ ∫ ω, W t.toNNReal ω ^ 2 ∂P = t :=
  moments_of_hasLaw_gaussian ht (h.brownian.toIsPreBrownianReal.hasLaw_eval _)

/-- One component with translational noise: the self-propulsion and the noise add their mean
squares, since they are independent and the noise has the mean `0`. -/
private theorem integral_sq_component (h : IsRandomForce B P)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsRandomForce W P)
    (hind : ∀ s : ℝ≥0, IndepFun (B s) (W t.toNNReal) P) (ht : 0 ≤ t) (hDT : 0 ≤ DT)
    {f : ℝ → ℝ} (hf : Continuous f) (hf1 : ∀ x, |f x| ≤ 1) :
    Integrable (fun ω => (v * ∫ s in 0..t, f (activeAngle θ₀ Dr B s ω)) ^ 2) P ∧
      Integrable (fun ω => (v * (∫ s in 0..t, f (activeAngle θ₀ Dr B s ω))
        + √(2 * DT) * W t.toNNReal ω) ^ 2) P ∧
      ∫ ω, (v * (∫ s in 0..t, f (activeAngle θ₀ Dr B s ω)) + √(2 * DT) * W t.toNNReal ω) ^ 2 ∂P
        = (∫ ω, (v * ∫ s in 0..t, f (activeAngle θ₀ Dr B s ω)) ^ 2 ∂P) + 2 * DT * t := by
  have := h.brownian.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hW2, hW1, hWsq⟩ := moments_brownian hW ht
  set μ : Measure ℝ := volume.restrict (Ioc 0 t) with hμ
  have hfin : IsFiniteMeasure μ := by
    rw [hμ]
    infer_instance
  set F : Ω → ℝ → ℝ := fun ω s => f (activeAngle θ₀ Dr B s ω) with hF
  have hFm : Measurable (uncurry F) :=
    hf.measurable.comp ((measurable_angle h).comp measurable_swap)
  set A : Ω → ℝ := fun ω => v * ∫ s in 0..t, F ω s with hA
  have hAm : AEStronglyMeasurable A P := by
    have : A = fun ω => v * ∫ s, F ω s ∂μ := funext fun ω => by
      simp only [hA, intervalIntegral.integral_of_le ht, hμ]
    rw [this]
    exact (hFm.stronglyMeasurable.integral_prod_right'.const_mul v).aestronglyMeasurable
  have hAb : ∀ ω, ‖A ω‖ ≤ |v| * t := fun ω => by
    rw [hA, norm_mul, norm_eq_abs v]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg v)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun s _ => ?_).trans ?_
    · exact hf1 _
    · rw [one_mul, sub_zero, abs_of_nonneg ht]
  have hA2 : MemLp A 2 P := MemLp.of_bound hAm _ (ae_of_all _ hAb)
  -- the cross term vanishes
  have hcross : ∫ ω, A ω * W t.toNNReal ω ∂P = 0 := by
    have hWi : Integrable (W t.toNNReal) P := hW2.integrable one_le_two
    have hGi : Integrable (uncurry fun ω s => F ω s * W t.toNNReal ω) (P.prod μ) := by
      have h1 : Integrable (fun p : Ω × ℝ => W t.toNNReal p.1) (P.prod μ) := hWi.comp_fst μ
      refine h1.bdd_mul (c := 1) hFm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      exact hf1 _
    have h0 : ∀ s, ∫ ω, F ω s * W t.toNNReal ω ∂P = 0 := fun s => by
      have hi : IndepFun (fun ω => F ω s) (W t.toNNReal) P := by
        have hg : Measurable fun x => f (θ₀ + √(2 * Dr) * x) :=
          hf.measurable.comp (measurable_const.add (measurable_id.const_mul _))
        exact (hind s.toNNReal).comp hg measurable_id
      have hm : Measurable fun ω => F ω s := hFm.comp measurable_prodMk_right
      rw [hi.integral_fun_mul_eq_mul_integral hm.aestronglyMeasurable hW2.aestronglyMeasurable,
        hW1, mul_zero]
    have e : ∀ ω, A ω * W t.toNNReal ω = v * ∫ s, F ω s * W t.toNNReal ω ∂μ := fun ω => by
      rw [hA, integral_mul_const, mul_assoc, intervalIntegral.integral_of_le ht]
    simp only [e]
    rw [integral_const_mul, integral_integral_swap hGi]
    simp only [h0, integral_zero, mul_zero]
  have i1 : Integrable (fun ω => A ω ^ 2) P := hA2.integrable_sq
  have i2 : Integrable (fun ω => 2 * √(2 * DT) * (A ω * W t.toNNReal ω)) P :=
    (hA2.integrable_mul hW2).const_mul _
  have i3 : Integrable (fun ω => √(2 * DT) ^ 2 * W t.toNNReal ω ^ 2) P :=
    hW2.integrable_sq.const_mul _
  have e : (fun ω => (A ω + √(2 * DT) * W t.toNNReal ω) ^ 2)
      = fun ω => A ω ^ 2 + 2 * √(2 * DT) * (A ω * W t.toNNReal ω)
        + √(2 * DT) ^ 2 * W t.toNNReal ω ^ 2 := funext fun ω => by ring
  refine ⟨i1, ?_, ?_⟩
  · change Integrable (fun ω => (A ω + √(2 * DT) * W t.toNNReal ω) ^ 2) P
    rw [e]
    exact (i1.add i2).add i3
  · change ∫ ω, (A ω + √(2 * DT) * W t.toNNReal ω) ^ 2 ∂P = (∫ ω, A ω ^ 2 ∂P) + 2 * DT * t
    rw [e, integral_add (i1.fun_add i2) i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, hcross, hWsq, sq_sqrt (by linarith), mul_zero, add_zero]

/-- **With translational noise** the mean square displacement grows by `4 D_T t`. The two noises
of the position are Brownian motions that are independent of the noise of the angle. -/
theorem integral_sq_activeDisplacement_noise (h : IsRandomForce B P)
    (h₁ : IsRandomForce W₁ P) (h₂ : IsRandomForce W₂ P)
    (i₁ : ∀ s : ℝ≥0, IndepFun (B s) (W₁ t.toNNReal) P)
    (i₂ : ∀ s : ℝ≥0, IndepFun (B s) (W₂ t.toNNReal) P) (hDr : 0 ≤ Dr) (hDT : 0 ≤ DT)
    (ht : 0 ≤ t) :
    ∫ ω, (activeDisplacement₁ v θ₀ Dr B t ω + √(2 * DT) * W₁ t.toNNReal ω) ^ 2
        + (activeDisplacement₂ v θ₀ Dr B t ω + √(2 * DT) * W₂ t.toNNReal ω) ^ 2 ∂P
      = runAndTumbleMeanSquare v (Dr / 2) t + 4 * DT * t := by
  have := h.brownian.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨c1, n1, e1⟩ := integral_sq_component (v := v) (θ₀ := θ₀) (Dr := Dr) h h₁ i₁ ht hDT
    continuous_cos abs_cos_le_one
  obtain ⟨c2, n2, e2⟩ := integral_sq_component (v := v) (θ₀ := θ₀) (Dr := Dr) h h₂ i₂ ht hDT
    continuous_sin abs_sin_le_one
  rw [← integral_sq_activeDisplacement (θ₀ := θ₀) (v := v) h hDr ht]
  unfold activeDisplacement₁ activeDisplacement₂
  rw [integral_add n1 n2, e1, e2, integral_add c1 c2]
  ring

/-- **The effective diffusion constant** `D_T + v²/(2 D_r)`: the mean square displacement of
the particle divided by `4t` tends to it. -/
theorem tendsto_activeBrownian_diffusion (h : IsRandomForce B P) (h₁ : IsRandomForce W₁ P)
    (h₂ : IsRandomForce W₂ P) (i₁ : ∀ s t : ℝ≥0, IndepFun (B s) (W₁ t) P)
    (i₂ : ∀ s t : ℝ≥0, IndepFun (B s) (W₂ t) P) (hDr : 0 < Dr) (hDT : 0 ≤ DT) :
    Tendsto (fun t => (∫ ω,
        (activeDisplacement₁ v θ₀ Dr B t ω + √(2 * DT) * W₁ t.toNNReal ω) ^ 2
          + (activeDisplacement₂ v θ₀ Dr B t ω + √(2 * DT) * W₂ t.toNNReal ω) ^ 2 ∂P) / (4 * t))
      atTop (𝓝 (DT + v ^ 2 / (2 * Dr))) := by
  have hl := ((tendsto_runAndTumbleMeanSquare_long v (div_pos hDr two_pos)).div_const 2).add_const
    DT
  rw [mul_div_cancel₀ Dr two_ne_zero, div_div, mul_comm Dr, add_comm] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [integral_sq_activeDisplacement_noise h h₁ h₂ (fun s => i₁ s _) (fun s => i₂ s _) hDr.le
    hDT ht.le]
  have := ht.ne'
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.ActiveMatter
