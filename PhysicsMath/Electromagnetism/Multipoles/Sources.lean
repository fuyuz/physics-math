module

public import PhysicsMath.Electromagnetism.GuidedWaves.MeanValues
public import PhysicsMath.Electromagnetism.Radiation.Poynting
public import PhysicsMath.Electromagnetism.Radiation.Retarded
public import PhysicsMath.Mathematics.ComplexFields
public import PhysicsMath.Mathematics.FarField

/-!
# Radiation of an extended source

A monochromatic source of bounded extent with the current `Re (j(y) e^{-iωt})` and the charge
`Re (ρ(y) e^{-iωt})` radiates. With the Fourier transform `ĵ(κ) = ∫ j(y) e^{-iκ·y} dy` the far
field of the retarded solution in the direction `n` is
`r E → Re ((iω/4π)(ĵ - n (n·ĵ)) e^{-iωτ})`, `r B → Re ((iω/4π) n × ĵ e^{-iωτ})` with `ĵ = ĵ(ωn)`
at the retarded time `τ = t - r`, and the mean power per solid angle is `ω² |n × ĵ(ωn)|²/(32π²)`.

## Physical assumptions
- **Maxwell's equations** with a given source, through the retarded solution
  (`Radiation/Retarded.lean`, `solvesMaxwell_retardedSolution`).
- **A given current** in the source: `ρ` and `j` are `C²`, vanish for `|y| > R`, and conserve
  charge, `∇·j = iωρ`. The back reaction of the field on the source is not considered.

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `IsMonochromaticSource ω R ρ j`, `sourceCurrent ω ρ j`
- `waveIntegral ω g x = ∫ e^{iω|x-y|} g(y)/(4π|x-y|) dy`, `sourceTransform g κ`

## Main results
- `solvesMaxwell_source`
- `electricField_source`, `magneticField_source`: the exact fields
- `tendsto_waveIntegral`
- `tendsto_poynting_source`, `average_power_source`

## References
- J. D. Jackson, *Classical Electrodynamics*, §9.1
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §66, §67
-/

@[expose] public section

open MeasureTheory Filter Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open PhysicsMath.Electromagnetism.Radiation PhysicsMath.Electromagnetism.GuidedWaves
open scoped Topology Real

namespace PhysicsMath.Electromagnetism.Multipoles

variable {ω R : ℝ} {ρ g : Space → ℂ} {j : Space → Fin 3 → ℂ} {n : Space}

/-- The amplitudes `ρ`, `j` of a monochromatic source of the angular frequency `ω` inside the ball
of radius `R`. -/
structure IsMonochromaticSource (ω R : ℝ) (ρ : Space → ℂ) (j : Space → Fin 3 → ℂ) : Prop where
  contDiff_charge : ContDiff ℝ 2 ρ
  contDiff_current : ∀ k, ContDiff ℝ 2 fun y => j y k
  charge_eq_zero : ∀ y, R < radius y → ρ y = 0
  current_eq_zero : ∀ y, R < radius y → j y = 0
  /-- Conservation of charge, `∂_t ρ + ∇·j = 0`. -/
  continuity : ∀ y, ∑ i, partialDeriv i (fun z => j z i) y = I * ω * ρ y

/-- The real function `Re (g(y) e^{-iωt})` on spacetime. -/
noncomputable def harmonic (ω : ℝ) (g : Space → ℂ) : FourVector → ℝ :=
  fun x => (g (Fin.tail x) * cexp (-(I * ω * x 0))).re

/-- The current `(Re ρe^{-iωt}, Re je^{-iωt})`. -/
noncomputable def sourceCurrent (ω : ℝ) (ρ : Space → ℂ) (j : Space → Fin 3 → ℂ) : Current :=
  fun x => Fin.cons (harmonic ω ρ x) fun i => harmonic ω (fun y => j y i) x

/-- The outgoing wave integral `∫ e^{iω|x-y|} g(y)/(4π|x-y|) dy`. -/
noncomputable def waveIntegral (ω : ℝ) (g : Space → ℂ) (x : Space) : ℂ :=
  ∫ y, (newtonKernel (x - y) : ℂ) * cexp (I * ω * radius (x - y)) * g y

/-- The Fourier transform `∫ e^{-iκ·y} g(y) dy`. -/
noncomputable def sourceTransform (g : Space → ℂ) (κ : Space) : ℂ :=
  ∫ y, cexp (-(I * (κ ⬝ᵥ y : ℝ))) * g y

private noncomputable def complexWave (ω : ℝ) (g : Space → ℂ) : FourVector → ℂ :=
  fun x => g (Fin.tail x) * cexp (-(I * ω * x 0))

private noncomputable def tailL : FourVector →L[ℝ] Space :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

private theorem tailL_apply (x : FourVector) : tailL x = Fin.tail x :=
  rfl

private theorem hasFDerivAt_complexWave {x : FourVector} (hg : DifferentiableAt ℝ g (Fin.tail x)) :
    HasFDerivAt (complexWave ω g)
      (g (Fin.tail x) • (cexp (-(I * ω * x 0))
          • -((I * ω) • ofRealCLM.comp (ContinuousLinearMap.proj 0)))
        + cexp (-(I * ω * x 0)) • (fderiv ℝ g (Fin.tail x)).comp tailL) x := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x
  have he := ((ofRealCLM.hasFDerivAt.comp x h0).const_mul (I * ω)).neg.cexp
  have ht : HasFDerivAt (fun y => g (Fin.tail y)) ((fderiv ℝ g (Fin.tail x)).comp tailL) x :=
    hg.hasFDerivAt.comp x tailL.hasFDerivAt
  exact ht.mul he

private theorem contDiff_complexWave {m : WithTop ℕ∞} (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (complexWave ω g) :=
  (hg.comp tailL.contDiff).mul (contDiff_const.mul
    (ofRealCLM.contDiff.comp (contDiff_pi.1 contDiff_id (0 : Fin 4)))).neg.cexp

private theorem partialDeriv_harmonic_zero (hg : Differentiable ℝ g) :
    partialDeriv 0 (harmonic ω g) = harmonic ω fun y => -(I * ω) * g y := by
  funext x
  have h : HasFDerivAt (harmonic ω g) _ x :=
    reCLM.hasFDerivAt.comp x (hasFDerivAt_complexWave (ω := ω) (hg _))
  have e : tailL (Pi.single 0 1) = 0 := by
    funext i
    simp [tailL, (Fin.succ_ne_zero i)]
  rw [partialDeriv, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
    _root_.neg_apply, ContinuousLinearMap.proj_apply, ofRealCLM_apply, Pi.single_eq_same, e,
    map_zero, smul_zero, add_zero, reCLM_apply, harmonic]
  congr 1
  simp
  ring

private theorem partialDeriv_harmonic_succ (hg : Differentiable ℝ g) (i : Fin 3) :
    partialDeriv i.succ (harmonic ω g) = harmonic ω (partialDeriv i g) := by
  funext x
  have h : HasFDerivAt (harmonic ω g) _ x :=
    reCLM.hasFDerivAt.comp x (hasFDerivAt_complexWave (ω := ω) (hg _))
  have e : tailL (Pi.single i.succ 1) = Pi.single i 1 := by
    funext k
    simp [tailL, Pi.single_apply]
  have e0 : (Pi.single i.succ 1 : FourVector) 0 = 0 := by simp [(Fin.succ_ne_zero i).symm]
  rw [partialDeriv, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
    _root_.neg_apply, ContinuousLinearMap.proj_apply, ofRealCLM_apply, e, e0, ofReal_zero,
    mul_zero, neg_zero, zero_add, reCLM_apply, harmonic, partialDeriv, smul_eq_mul]
  rw [mul_comm]

private theorem contDiff_harmonic {m : WithTop ℕ∞} (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (harmonic ω g) :=
  reCLM.contDiff.comp (contDiff_complexWave hg)

private theorem spatiallySupported_complexWave (hs : ∀ y, R < radius y → g y = 0) :
    SpatiallySupported (complexWave ω g) R := fun x hx => by
  rw [complexWave, hs _ hx, zero_mul]

private theorem spatiallySupported_harmonic (hs : ∀ y, R < radius y → g y = 0) :
    SpatiallySupported (harmonic ω g) R := fun x hx => by
  rw [harmonic, hs _ hx, zero_mul, zero_re]

/-- The retarded potential of a monochromatic source is the outgoing wave integral. -/
theorem retardedPotential_harmonic (hg : Continuous g) (hs : ∀ y, R < radius y → g y = 0)
    (x : FourVector) :
    retardedPotential (harmonic ω g) x
      = (waveIntegral ω g (Fin.tail x) * cexp (-(I * ω * x 0))).re := by
  have hc : Continuous (complexWave ω g) := by
    have : Continuous fun x : FourVector => g (Fin.tail x) := hg.comp tailL.continuous
    unfold complexWave
    fun_prop
  have hi := integrable_retarded hc (spatiallySupported_complexWave (ω := ω) hs) x
  have h1 : retardedPotential (harmonic ω g) x = (retardedPotential (complexWave ω g) x).re := by
    rw [retardedPotential, retardedPotential, ← reCLM_apply, ← reCLM.integral_comp_comm hi]
    simp only [map_smul]
    rfl
  have h2 : retardedPotential (complexWave ω g) x
      = waveIntegral ω g (Fin.tail x) * cexp (-(I * ω * x 0)) := by
    rw [waveIntegral, ← integral_mul_const, retardedPotential,
      ← integral_sub_left_eq_self (fun y => (newtonKernel (Fin.tail x - y) : ℂ)
        * cexp (I * ω * radius (Fin.tail x - y)) * g y * cexp (-(I * ω * x 0))) volume
        (Fin.tail x)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have e : -(I * ω * ((x 0 - radius z : ℝ) : ℂ))
        = I * ω * radius z + -(I * ω * x 0) := by
      push_cast
      ring
    simp only [complexWave, tail_sub, tail_lightShift, Pi.sub_apply, lightShift_zero_apply,
      sub_sub_cancel, real_smul, e, exp_add]
    ring
  rw [h1, h2]

/-- **The source radiates the retarded solution of Maxwell's equations.** -/
theorem solvesMaxwell_source (h : IsMonochromaticSource ω R ρ j) :
    SolvesMaxwell (sourceCurrent ω ρ j) (retardedSolution (sourceCurrent ω ρ j)) := by
  have hJ : ContDiff ℝ 2 (sourceCurrent ω ρ j) := by
    refine contDiff_pi.2 fun μ => ?_
    refine Fin.cases ?_ (fun i => ?_) μ
    · exact contDiff_harmonic h.contDiff_charge
    · exact contDiff_harmonic (h.contDiff_current i)
  have hs : SpatiallySupported (sourceCurrent ω ρ j) R := fun x hx => by
    funext μ
    refine Fin.cases ?_ (fun i => ?_) μ
    · exact spatiallySupported_harmonic h.charge_eq_zero x hx
    · exact spatiallySupported_harmonic (g := fun y => j y i)
        (fun y hy => by rw [h.current_eq_zero y hy, Pi.zero_apply]) x hx
  refine solvesMaxwell_retardedSolution hJ hs fun x => ?_
  have dρ := h.contDiff_charge.differentiable two_ne_zero
  have dj := fun i => (h.contDiff_current i).differentiable two_ne_zero
  rw [Fin.sum_univ_succ]
  have e0 : (fun y => sourceCurrent ω ρ j y 0) = harmonic ω ρ := rfl
  have e1 : ∀ i : Fin 3, (fun y => sourceCurrent ω ρ j y i.succ)
      = harmonic ω fun y => j y i := fun i => rfl
  simp only [e0, e1, partialDeriv_harmonic_zero dρ, partialDeriv_harmonic_succ (dj _), harmonic]
  rw [← re_sum, ← Finset.sum_mul, h.continuity, ← add_re, ← add_mul, neg_mul, neg_add_cancel,
    zero_mul, zero_re]

private theorem retardedSolution_zero :
    (fun y => retardedSolution (sourceCurrent ω ρ j) y 0)
      = retardedPotential (harmonic ω ρ) := by
  funext y
  simp [retardedSolution, metricSign, sourceCurrent]

private theorem retardedSolution_succ (i : Fin 3) :
    (fun y => retardedSolution (sourceCurrent ω ρ j) y i.succ)
      = fun y => -retardedPotential (harmonic ω fun z => j z i) y := by
  funext y
  have e : metricSign i.succ = -1 := by fin_cases i <;> rfl
  simp only [retardedSolution, e, neg_one_mul]
  rfl

/-- The derivative of the retarded potential of a monochromatic source. -/
private theorem partialDeriv_retarded_harmonic (hg : ContDiff ℝ 2 g)
    (hs : ∀ y, R < radius y → g y = 0) (μ : Fin 4) (x : FourVector) :
    partialDeriv μ (retardedPotential (harmonic ω g)) x
      = retardedPotential (partialDeriv μ (harmonic ω g)) x := by
  rw [partialDeriv_retardedPotential (contDiff_harmonic (hg.of_le one_le_two))
    (spatiallySupported_harmonic hs)]

private theorem eq_zero_of_partialDeriv (hs : ∀ y, R < radius y → g y = 0) (i : Fin 3) :
    ∀ y, R < radius y → partialDeriv i g y = 0 := by
  intro y hy
  have : g =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_radius).mem_nhds hy] with z hz
    exact hs z hz
  rw [partialDeriv_congr_of_eventuallyEq this, partialDeriv_const]

private theorem partialDeriv_succ_retarded (hg : ContDiff ℝ 2 g)
    (hs : ∀ y, R < radius y → g y = 0) (i : Fin 3) (x : FourVector) :
    partialDeriv i.succ (retardedPotential (harmonic ω g)) x
      = (waveIntegral ω (partialDeriv i g) (Fin.tail x) * cexp (-(I * ω * x 0))).re := by
  rw [partialDeriv_retarded_harmonic hg hs, partialDeriv_harmonic_succ
    (hg.differentiable two_ne_zero)]
  exact retardedPotential_harmonic (continuous_partialDeriv (hg.of_le one_le_two))
    (eq_zero_of_partialDeriv hs i) x

/-- **The electric field**: `E = Re ((iω H j - H ∇ρ) e^{-iωt})` with the wave integral `H`. -/
theorem electricField_source (h : IsMonochromaticSource ω R ρ j) (x : FourVector) (i : Fin 3) :
    electricField (retardedSolution (sourceCurrent ω ρ j)) x i
      = ((I * ω * waveIntegral ω (fun y => j y i) (Fin.tail x)
          - waveIntegral ω (partialDeriv i ρ) (Fin.tail x)) * cexp (-(I * ω * x 0))).re := by
  have hji : ∀ y, R < radius y → j y i = 0 := fun y hy => by
    rw [h.current_eq_zero y hy, Pi.zero_apply]
  have hj := h.contDiff_current i
  have e1 : partialDeriv 0 (retardedPotential (harmonic ω fun z => j z i)) x
      = (-(I * ω) * waveIntegral ω (fun y => j y i) (Fin.tail x) * cexp (-(I * ω * x 0))).re := by
    have hc : Continuous fun y => -(I * ω) * j y i := continuous_const.mul hj.continuous
    rw [partialDeriv_retarded_harmonic hj hji, partialDeriv_harmonic_zero
      (hj.differentiable two_ne_zero), retardedPotential_harmonic hc
      (fun y hy => by rw [hji y hy, mul_zero])]
    have e : waveIntegral ω (fun y => -(I * ω) * j y i) (Fin.tail x)
        = -(I * ω) * waveIntegral ω (fun y => j y i) (Fin.tail x) := by
      rw [waveIntegral, waveIntegral, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)
    rw [e]
  have hn : partialDeriv 0 (fun y => -retardedPotential (harmonic ω fun z => j z i) y) x
      = -partialDeriv 0 (retardedPotential (harmonic ω fun z => j z i)) x :=
    partialDeriv_neg ..
  rw [electricField, fieldStrength, retardedSolution_succ, retardedSolution_zero, hn, e1,
    partialDeriv_succ_retarded h.contDiff_charge h.charge_eq_zero, ← neg_re, ← sub_re]
  congr 1
  ring

/-- **The magnetic field**: `B_k = Re ((H ∂_a j_b - H ∂_b j_a) e^{-iωt})`. -/
theorem magneticField_source (h : IsMonochromaticSource ω R ρ j) (x : FourVector) (k : Fin 3) :
    magneticField (retardedSolution (sourceCurrent ω ρ j)) x k
      = ((waveIntegral ω (partialDeriv (k + 1) fun y => j y (k + 2)) (Fin.tail x)
          - waveIntegral ω (partialDeriv (k + 2) fun y => j y (k + 1)) (Fin.tail x))
            * cexp (-(I * ω * x 0))).re := by
  have key : ∀ a b : Fin 3,
      fieldStrength (retardedSolution (sourceCurrent ω ρ j)) x b.succ a.succ
        = ((waveIntegral ω (partialDeriv a fun y => j y b) (Fin.tail x)
          - waveIntegral ω (partialDeriv b fun y => j y a) (Fin.tail x))
            * cexp (-(I * ω * x 0))).re := by
    intro a b
    have hz : ∀ c : Fin 3, ∀ y, R < radius y → j y c = 0 := fun c y hy => by
      rw [h.current_eq_zero y hy, Pi.zero_apply]
    have hn : ∀ (μ : Fin 4) (c : Fin 3),
        partialDeriv μ (fun y => -retardedPotential (harmonic ω fun z => j z c) y) x
          = -partialDeriv μ (retardedPotential (harmonic ω fun z => j z c)) x :=
      fun μ c => partialDeriv_neg ..
    rw [fieldStrength, retardedSolution_succ, retardedSolution_succ, hn, hn,
      partialDeriv_succ_retarded (h.contDiff_current a) (hz a),
      partialDeriv_succ_retarded (h.contDiff_current b) (hz b), sub_mul, sub_re]
    ring
  fin_cases k
  · exact key 1 2
  · exact key 2 0
  · exact key 0 1

/-! ### The far field -/

private theorem radius_of_unit (hn : n ⬝ᵥ n = 1) : radius n = 1 := by
  rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]

/-- **The wave integral far away**: `r e^{-iωr} H g(rn) → ĝ(ωn)/(4π)`. -/
theorem tendsto_waveIntegral (ω : ℝ) (hg : Continuous g) (hs : ∀ y, R < radius y → g y = 0)
    (hn : n ⬝ᵥ n = 1) :
    Tendsto (fun r : ℝ => (r : ℂ) * cexp (-(I * ω * r)) * waveIntegral ω g (r • n)) atTop
      (𝓝 ((4 * π : ℂ)⁻¹ * sourceTransform g (ω • n))) := by
  have hn1 := radius_of_unit hn
  have hgi : Integrable g := by
    refine hg.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_closedBall (0 : Space) (√3 * |R|)) fun y hy => hs y ?_)
    by_contra hc
    refine hy (mem_closedBall_zero_iff.2 ?_)
    refine (norm_le_radius y).trans ((not_lt.1 hc).trans ((le_abs_self R).trans ?_))
    exact le_mul_of_one_le_left (abs_nonneg R) (Real.one_le_sqrt.2 (by norm_num))
  set F : ℝ → Space → ℂ := fun r y => (r : ℂ) * cexp (-(I * ω * r))
    * ((newtonKernel (r • n - y) : ℂ) * cexp (I * ω * radius (r • n - y)) * g y) with hF
  set G : Space → ℂ := fun y => (4 * π : ℂ)⁻¹ * (cexp (-(I * ((ω • n) ⬝ᵥ y : ℝ))) * g y) with hG
  have e : ∀ r : ℝ, (r : ℂ) * cexp (-(I * ω * r)) * waveIntegral ω g (r • n) = ∫ y, F r y :=
    fun r => by
      rw [waveIntegral, ← integral_const_mul]
  have eG : (4 * π : ℂ)⁻¹ * sourceTransform g (ω • n) = ∫ y, G y := by
    simp only [hG, sourceTransform, integral_const_mul]
  have eF : ∀ (r : ℝ) (y : Space), F r y = ((r / radius (r • n - y) * (4 * π)⁻¹ : ℝ) : ℂ)
      * cexp (I * ω * ((radius (r • n - y) - r : ℝ) : ℂ)) * g y := fun r y => by
    have h : I * ω * ((radius (r • n - y) - r : ℝ) : ℂ)
        = -(I * ω * r) + I * ω * radius (r • n - y) := by
      push_cast
      ring
    rw [h, exp_add]
    simp only [hF, newtonKernel]
    push_cast
    ring
  simp only [e, eG]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => 2 * (4 * π)⁻¹ * ‖g y‖) ?_ ?_ (hgi.norm.const_mul _) (ae_of_all _ fun y => ?_)
  · refine Eventually.of_forall fun r => ?_
    have hm : Measurable fun y : Space => radius (r • n - y) :=
      (continuous_radius.comp (continuous_const.sub continuous_id)).measurable
    refine Measurable.aestronglyMeasurable ?_
    rw [show F r = _ from funext (eF r)]
    exact ((measurable_ofReal.comp ((hm.const_div r).mul_const _)).mul
      (measurable_const.mul (measurable_ofReal.comp (hm.sub_const r))).cexp).mul hg.measurable
  · filter_upwards [eventually_ge_atTop (2 * |R|), eventually_gt_atTop 0] with r hr hr0
    refine ae_of_all _ fun y => ?_
    rcases lt_or_ge R (radius y) with hy | hy
    · simp [eF, hs y hy]
    have hd : r / 2 ≤ radius (r • n - y) := by
      have h1 := radius_sub_le_radius_sub (r • n) y
      rw [radius_smul, hn1, mul_one, abs_of_pos hr0] at h1
      have h2 := hy.trans (le_abs_self R)
      linarith
    have hd0 : 0 < radius (r • n - y) := (half_pos hr0).trans_le hd
    have hq : r / radius (r • n - y) ≤ 2 := by
      rw [div_le_iff₀ hd0]
      linarith
    have he : ‖cexp (I * ω * ((radius (r • n - y) - r : ℝ) : ℂ))‖ = 1 := by
      rw [show I * ω * ((radius (r • n - y) - r : ℝ) : ℂ)
        = I * ((ω * (radius (r • n - y) - r) : ℝ) : ℂ) by push_cast; ring, norm_exp_I_mul_ofReal]
    rw [eF, norm_mul, norm_mul, he, mul_one, norm_real,
      Real.norm_of_nonneg (mul_nonneg (div_nonneg hr0.le hd0.le) (by positivity))]
    gcongr
  · have h1 : Tendsto (fun r => r / radius (r • n - y)) atTop (𝓝 1) := by
      have := (tendsto_radius_smul_sub_div hn1 y).inv₀ one_ne_zero
      simpa only [inv_div, inv_one] using this
    have h2 := tendsto_radius_smul_sub_sub hn1 y
    have h3 : Tendsto (fun r => ((r / radius (r • n - y) * (4 * π)⁻¹ : ℝ) : ℂ)
        * cexp (I * ω * ((radius (r • n - y) - r : ℝ) : ℂ)) * g y) atTop
        (𝓝 (((1 * (4 * π)⁻¹ : ℝ) : ℂ) * cexp (I * ω * ((-(n ⬝ᵥ y) : ℝ) : ℂ)) * g y)) :=
      (((continuous_ofReal.tendsto _).comp (h1.mul_const _)).mul
        ((((continuous_ofReal.tendsto _).comp h2).const_mul _).cexp)).mul_const _
    have elim : ((1 * (4 * π)⁻¹ : ℝ) : ℂ) * cexp (I * ω * ((-(n ⬝ᵥ y) : ℝ) : ℂ)) * g y = G y := by
      have h : I * ω * ((-(n ⬝ᵥ y) : ℝ) : ℂ) = -(I * ((ω • n) ⬝ᵥ y : ℝ)) := by
        rw [smul_dotProduct, smul_eq_mul]
        push_cast
        ring
      rw [h]
      simp only [hG]
      push_cast
      ring
    rw [elim] at h3
    simpa only [eF] using h3

/-- The transform of a derivative: `(∂_i g)^(κ) = iκ_i ĝ(κ)`. -/
theorem sourceTransform_partialDeriv (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g)
    (i : Fin 3) (κ : Space) :
    sourceTransform (partialDeriv i g) κ = I * κ i * sourceTransform g κ := by
  set L : Space →L[ℝ] ℝ := ∑ k, κ k • ContinuousLinearMap.proj k with hL
  have eL : ∀ y, L y = κ ⬝ᵥ y := fun y => by
    simp [hL, dotProduct]
  set χ : Space → ℂ := fun y => cexp (-(I * (L y : ℂ))) with hχ
  have hχ1 : ContDiff ℝ 1 χ := (contDiff_const.mul (ofRealCLM.contDiff.comp L.contDiff)).neg.cexp
  have dχ : ∀ y, partialDeriv i χ y = χ y * -(I * κ i) := fun y => by
    have h : HasFDerivAt χ _ y :=
      ((ofRealCLM.hasFDerivAt.comp y L.hasFDerivAt).const_mul I).neg.cexp
    have e : L (Pi.single i 1) = κ i := by
      rw [eL, dotProduct_single, mul_one]
    rw [partialDeriv, h.fderiv]
    simp [e, hχ]
  have h := integral_partialDeriv_mul_complex hg hgs hχ1 i
  simp only [dχ, ← mul_assoc] at h
  rw [integral_mul_const] at h
  have e1 : ∫ y, partialDeriv i g y * χ y = sourceTransform (partialDeriv i g) κ := by
    simp only [sourceTransform, hχ, eL, mul_comm]
  have e2 : ∫ y, g y * χ y = sourceTransform g κ := by
    simp only [sourceTransform, hχ, eL, mul_comm]
  rw [e1, e2] at h
  linear_combination h

theorem IsMonochromaticSource.compact_charge (h : IsMonochromaticSource ω R ρ j) :
    HasCompactSupport ρ := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) |R|) fun y hy =>
    h.charge_eq_zero y ?_
  by_contra hc
  exact hy (mem_closedBall_zero_iff.2
    ((norm_le_radius y).trans ((not_lt.1 hc).trans (le_abs_self R))))

theorem IsMonochromaticSource.compact_current (h : IsMonochromaticSource ω R ρ j) (k : Fin 3) :
    HasCompactSupport fun y => j y k := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) |R|) fun y hy => ?_
  have : R < radius y := by
    by_contra hc
    exact hy (mem_closedBall_zero_iff.2
      ((norm_le_radius y).trans ((not_lt.1 hc).trans (le_abs_self R))))
  rw [h.current_eq_zero y this, Pi.zero_apply]

/-- Conservation of charge for the transforms: `ρ̂ = n · ĵ` at `κ = ωn`. -/
theorem sourceTransform_charge (h : IsMonochromaticSource ω R ρ j) (hω : ω ≠ 0) (n : Space) :
    sourceTransform ρ (ω • n)
      = ∑ i, (n i : ℂ) * sourceTransform (fun y => j y i) (ω • n) := by
  have hc : Continuous fun y : Space => cexp (-(I * ((ω • n) ⬝ᵥ y : ℝ))) := by
    have : Continuous fun y : Space => (ω • n) ⬝ᵥ y := by
      unfold dotProduct
      fun_prop
    fun_prop
  have hi : ∀ i, Integrable fun y =>
      cexp (-(I * ((ω • n) ⬝ᵥ y : ℝ))) * partialDeriv i (fun z => j z i) y := fun i =>
    (hc.mul (continuous_partialDeriv ((h.contDiff_current i).of_le one_le_two))
      ).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (h.compact_current i)).mul_left
  have e : ∑ i, sourceTransform (partialDeriv i fun z => j z i) (ω • n)
      = I * ω * sourceTransform ρ (ω • n) := by
    simp only [sourceTransform]
    rw [← integral_finsetSum _ fun i _ => hi i, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [← Finset.mul_sum, h.continuity]
    ring
  simp only [fun i => sourceTransform_partialDeriv ((h.contDiff_current i).of_le one_le_two)
    (h.compact_current i) i (ω • n)] at e
  have hIω : I * (ω : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hω)
  refine mul_left_cancel₀ hIω ?_
  rw [← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, ofReal_mul]
  ring

/-- The amplitude `(iω/4π)(ĵ - n (n·ĵ))` of the far electric field, `ĵ = ĵ(ωn)`. -/
noncomputable def farElectric (ω : ℝ) (j : Space → Fin 3 → ℂ) (n : Space) : Fin 3 → ℂ :=
  fun i => I * ω / (4 * π) * (sourceTransform (fun y => j y i) (ω • n)
    - (n i : ℂ) * ∑ k, (n k : ℂ) * sourceTransform (fun y => j y k) (ω • n))

/-- The amplitude `(iω/4π) n × ĵ` of the far magnetic field. -/
noncomputable def farMagnetic (ω : ℝ) (j : Space → Fin 3 → ℂ) (n : Space) : Fin 3 → ℂ :=
  (I * ω / (4 * π)) • ((fun i => (n i : ℂ)) ⨯₃ fun i => sourceTransform (fun y => j y i) (ω • n))

private theorem tendsto_re_phase {H : ℝ → ℂ} {a : ℂ} (ω τ : ℝ)
    (hH : Tendsto (fun r : ℝ => (r : ℂ) * cexp (-(I * ω * r)) * H r) atTop (𝓝 a)) :
    Tendsto (fun r : ℝ => r * (H r * cexp (-(I * ω * ((τ + r : ℝ) : ℂ)))).re) atTop
      (𝓝 (a * cexp (-(I * ω * τ))).re) := by
  refine ((continuous_re.tendsto _).comp (hH.mul_const (cexp (-(I * ω * τ))))).congr fun r => ?_
  rw [Function.comp_apply, ← re_ofReal_mul]
  congr 1
  have : -(I * ω * ((τ + r : ℝ) : ℂ)) = -(I * ω * r) + -(I * ω * τ) := by
    push_cast
    ring
  rw [this, exp_add]
  ring

/-- **The far fields** at the retarded time `τ`: `r E → Re (e∞ e^{-iωτ})` and
`r B → Re (b∞ e^{-iωτ})`. -/
theorem tendsto_far_fields (h : IsMonochromaticSource ω R ρ j) (hω : ω ≠ 0) (hn : n ⬝ᵥ n = 1)
    (τ : ℝ) :
    Tendsto (fun r => r • electricField (retardedSolution (sourceCurrent ω ρ j))
        (Fin.cons (τ + r) (r • n))) atTop (𝓝 (realField ω (farElectric ω j n) τ)) ∧
    Tendsto (fun r => r • magneticField (retardedSolution (sourceCurrent ω ρ j))
        (Fin.cons (τ + r) (r • n))) atTop (𝓝 (realField ω (farMagnetic ω j n) τ)) := by
  have hz : ∀ c : Fin 3, ∀ y, R < radius y → j y c = 0 := fun c y hy => by
    rw [h.current_eq_zero y hy, Pi.zero_apply]
  have c1 := fun c => (h.contDiff_current c).of_le one_le_two
  have ρ1 := h.contDiff_charge.of_le one_le_two
  have dj : ∀ a b : Fin 3, Tendsto (fun r : ℝ => (r : ℂ) * cexp (-(I * ω * r))
        * waveIntegral ω (partialDeriv a fun y => j y b) (r • n)) atTop
      (𝓝 ((4 * π : ℂ)⁻¹ * (I * ((ω * n a : ℝ) : ℂ)
        * sourceTransform (fun y => j y b) (ω • n)))) := fun a b => by
    have := tendsto_waveIntegral ω (continuous_partialDeriv (c1 b) (i := a))
      (eq_zero_of_partialDeriv (hz b) a) hn
    rwa [sourceTransform_partialDeriv (c1 b) (h.compact_current b)] at this
  constructor
  · refine tendsto_pi_nhds.2 fun i => ?_
    have h1 := tendsto_waveIntegral ω (c1 i).continuous (hz i) hn
    have h2 := tendsto_waveIntegral ω (continuous_partialDeriv ρ1 (i := i))
      (eq_zero_of_partialDeriv h.charge_eq_zero i) hn
    rw [sourceTransform_partialDeriv ρ1 h.compact_charge, sourceTransform_charge h hω] at h2
    have h3 := (h1.const_mul (I * ω)).sub h2
    have h4 := tendsto_re_phase (H := fun r => I * ω * waveIntegral ω (fun y => j y i) (r • n)
      - waveIntegral ω (partialDeriv i ρ) (r • n)) ω τ (h3.congr fun r => by ring)
    have e : I * ω * ((4 * π : ℂ)⁻¹ * sourceTransform (fun y => j y i) (ω • n))
        - (4 * π : ℂ)⁻¹ * (I * ((ω • n) i : ℂ)
          * ∑ k, (n k : ℂ) * sourceTransform (fun y => j y k) (ω • n))
        = farElectric ω j n i := by
      rw [farElectric, Pi.smul_apply, smul_eq_mul, ofReal_mul]
      ring
    rw [e] at h4
    refine h4.congr fun r => ?_
    rw [Pi.smul_apply, smul_eq_mul, electricField_source h]
    simp only [Fin.tail_cons, Fin.cons_zero]
  · refine tendsto_pi_nhds.2 fun k => ?_
    have h3 := (dj (k + 1) (k + 2)).sub (dj (k + 2) (k + 1))
    have h4 := tendsto_re_phase (H := fun r =>
      waveIntegral ω (partialDeriv (k + 1) fun y => j y (k + 2)) (r • n)
        - waveIntegral ω (partialDeriv (k + 2) fun y => j y (k + 1)) (r • n)) ω τ
      (h3.congr fun r => by ring)
    have e : (4 * π : ℂ)⁻¹ * (I * ((ω * n (k + 1) : ℝ) : ℂ)
          * sourceTransform (fun y => j y (k + 2)) (ω • n))
        - (4 * π : ℂ)⁻¹ * (I * ((ω * n (k + 2) : ℝ) : ℂ)
          * sourceTransform (fun y => j y (k + 1)) (ω • n))
        = farMagnetic ω j n k := by
      rw [farMagnetic, Pi.smul_apply, smul_eq_mul, ofReal_mul, ofReal_mul, cross_apply]
      fin_cases k <;> simp <;> ring
    rw [e] at h4
    refine h4.congr fun r => ?_
    rw [Pi.smul_apply, smul_eq_mul, magneticField_source h]
    simp only [Fin.tail_cons, Fin.cons_zero]

/-- **The flux per solid angle**: `r² S·n` tends to `(Re e∞e^{-iωτ} × Re b∞e^{-iωτ})·n`. -/
theorem tendsto_poynting_source (h : IsMonochromaticSource ω R ρ j) (hω : ω ≠ 0)
    (hn : n ⬝ᵥ n = 1) (τ : ℝ) :
    Tendsto (fun r => r ^ 2 * (poyntingVector (retardedSolution (sourceCurrent ω ρ j))
        (Fin.cons (τ + r) (r • n)) ⬝ᵥ n)) atTop
      (𝓝 ((realField ω (farElectric ω j n) τ ⨯₃ realField ω (farMagnetic ω j n) τ) ⬝ᵥ n)) := by
  obtain ⟨hE, hB⟩ := tendsto_far_fields h hω hn τ
  have hc : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (p.1 ⨯₃ p.2) ⬝ᵥ n := by
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    fun_prop
  refine ((hc.tendsto _).comp (hE.prodMk_nhds hB)).congr fun r => ?_
  have e : ∀ A : Potential, ∀ x, poyntingVector A x = electricField A x ⨯₃ magneticField A x :=
    fun A x => (cross_apply ..).symm
  simp only [Function.comp, e, map_smul, LinearMap.smul_apply, smul_dotProduct, smul_eq_mul]
  ring

/-- **The mean power per solid angle** is `ω² |n × ĵ(ωn)|²/(32π²)`. -/
theorem average_power_source (j : Space → Fin 3 → ℂ) (hω : ω ≠ 0) (n : Space) :
    (2 * π / ω)⁻¹ * ∫ τ in (0 : ℝ)..2 * π / ω,
        (realField ω (farElectric ω j n) τ ⨯₃ realField ω (farMagnetic ω j n) τ) ⬝ᵥ n
      = ω ^ 2 / (32 * π ^ 2) * ∑ i, normSq
        (((fun i => (n i : ℂ)) ⨯₃ fun i => sourceTransform (fun y => j y i) (ω • n)) i) := by
  set e := farElectric ω j n with he
  set b := farMagnetic ω j n with hb
  set J : Fin 3 → ℂ := fun i => sourceTransform (fun y => j y i) (ω • n) with hJ
  have hi : ∀ i : Fin 3, IntervalIntegrable
      (fun t => (realField ω e t ⨯₃ realField ω b t) i * n i) volume 0 (2 * π / ω) := fun i => by
    have h : ∀ (a : Fin 3 → ℂ) (k : Fin 3), Continuous fun t => realField ω a t k := fun a k => by
      unfold realField
      fun_prop
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.mul ?_ continuous_const
    fin_cases i <;> exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
  simp only [dotProduct]
  rw [intervalIntegral.integral_finsetSum fun i _ => hi i, Finset.mul_sum]
  simp only [intervalIntegral.integral_mul_const, ← mul_assoc, average_flux hω]
  have key : ∑ i, (e ⨯₃ star b) i * (n i : ℂ)
      = ((ω ^ 2 / (16 * π ^ 2) : ℝ) : ℂ)
        * ∑ i, ((fun i => (n i : ℂ)) ⨯₃ J) i * starRingEnd ℂ (((fun i => (n i : ℂ)) ⨯₃ J) i) := by
    simp only [he, hb, farElectric, farMagnetic, ← hJ, Fin.sum_univ_three, cross_apply,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, RCLike.star_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_mul, map_sub, map_div₀, conj_I, conj_ofReal,
      map_ofNat]
    have hJ' : ∀ i, sourceTransform (fun y => j y i) (ω • n) = J i := fun i => rfl
    simp only [hJ']
    push_cast
    linear_combination (-((ω : ℂ) ^ 2 / (16 * (π : ℂ) ^ 2))
      * ((n 1 * J 2 - n 2 * J 1) * (n 1 * starRingEnd ℂ (J 2) - n 2 * starRingEnd ℂ (J 1))
        + (n 2 * J 0 - n 0 * J 2) * (n 2 * starRingEnd ℂ (J 0) - n 0 * starRingEnd ℂ (J 2))
        + (n 0 * J 1 - n 1 * J 0) * (n 0 * starRingEnd ℂ (J 1) - n 1 * starRingEnd ℂ (J 0)))) * I_sq
  have h' := congrArg re key
  rw [re_ofReal_mul] at h'
  simp only [re_sum, re_mul_ofReal, mul_conj, ofReal_re] at h'
  have e' : ∑ i, meanFlux e b i * n i = (∑ i, ((e ⨯₃ star b) i).re * n i) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [meanFlux, div_mul_eq_mul_div]
  rw [e', h']
  ring

end PhysicsMath.Electromagnetism.Multipoles
