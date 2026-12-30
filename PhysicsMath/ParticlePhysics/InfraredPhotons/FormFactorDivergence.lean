module

public import PhysicsMath.Mathematics.InfraredIntegrals
public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.Ward
public import PhysicsMath.ParticlePhysics.InfraredPhotons.FormFactor
public import PhysicsMath.ParticlePhysics.InfraredPhotons.SoftFactor

/-!
# The infrared divergence of the form factor of the charge

The renormalized form factor `F₁(q²) - F₁(0)` of one loop has no limit for a vanishing mass `M`
of the photon: `F₁(q²) - F₁(0) + (α/2π) f(q²) log(m²/M²)` converges. So the cross section of
elastic scattering, without the emission of real photons, has no limit for a massless photon.

## Physical assumptions
Those of `Vertex.lean`.

## Main results
- `tendsto_subtractedFormFactor_add_log`: **`F₁(q²) - F₁(0) + (α/2π) f log(m²/M²)` converges**
- `tendsto_subtractedFormFactor_div_log`, `tendsto_subtractedFormFactor_atBot`

## References
- D. R. Yennie, S. C. Frautschi, H. Suura, *The infrared divergence phenomena and high-energy
  processes*, Ann. Phys. 13, 379 (1961)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §6.4
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.InfraredPhotons

open Complex MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.RadiativeCorrections
  PhysicsMath.ParticlePhysics.ElectronSelfEnergy
open scoped Real Topology

variable {m M q2 : ℝ}

/-! ### The photon without mass

In the variables `z = 1 - u`, `y = u s` the denominator is `u² c + (1 - u) M²` with
`c = m² - q² s (1 - s)`. -/

private theorem integrand_rescaled (m M q2 s u : ℝ) :
    feynmanMass m M q2 (u * s) (1 - u)
        = u ^ 2 * (m ^ 2 - q2 * (s * (1 - s))) + (1 - u) * M ^ 2
      ∧ chargeNumerator m q2 (u * s) (1 - u)
        = q2 - 2 * m ^ 2 + u * ((u + 2) * m ^ 2 - q2 * (1 - u * (s * (1 - s)))) := by
  constructor
  · unfold feynmanMass
    ring
  · unfold chargeNumerator
    ring

/-- The part of the integrand that stays bounded for `M → 0`. -/
private noncomputable def boundedPart (m q2 M : ℝ) (p : ℝ × ℝ) : ℝ :=
  let c := m ^ 2 - q2 * (p.1 * (1 - p.1))
  let u := p.2
  let D := u ^ 2 * c + (1 - u) * M ^ 2
  let D₀ := u ^ 2 * m ^ 2 + (1 - u) * M ^ 2
  (q2 - 2 * m ^ 2) * (u / D - u / (u ^ 2 * c + M ^ 2))
    - (-(2 * m ^ 2)) * (u / D₀ - u / (u ^ 2 * m ^ 2 + M ^ 2))
    + ((u + 2) * m ^ 2 - q2 * (1 - u * (p.1 * (1 - p.1)))) * (u ^ 2 / D)
    - (u + 2) * m ^ 2 * (u ^ 2 / D₀)
    - u * (Real.log D - Real.log D₀)

private theorem abs_boundedPart_le (hm : 0 < m) (hq : q2 ≤ 0) (hM : 0 < M) {p : ℝ × ℝ}
    (hp : p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :
    |boundedPart m q2 M p| ≤ (2 * m ^ 2 - q2) / m ^ 2 + 2 * m ^ 2 / m ^ 2
      + (3 * m ^ 2 - q2) / m ^ 2 + 3 * m ^ 2 / m ^ 2 + Real.log (1 - q2 / m ^ 2) := by
  obtain ⟨s, u⟩ := p
  obtain ⟨hs, hu⟩ := hp
  dsimp only at hs hu
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have hM2 : 0 < M ^ 2 := pow_pos hM 2
  have hu0 : 0 < u := hu.1
  have h1u : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have ha0 : 0 ≤ s * (1 - s) := mul_nonneg hs.1.le (sub_nonneg.2 hs.2)
  have ha1 : s * (1 - s) ≤ 1 := (mul_le_of_le_one_left (sub_nonneg.2 hs.2) hs.2).trans
    (by linarith [hs.1])
  have hua : u * (s * (1 - s)) ≤ 1 := (mul_le_of_le_one_left ha0 hu.2).trans ha1
  have hua0 : 0 ≤ u * (s * (1 - s)) := mul_nonneg hu0.le ha0
  unfold boundedPart
  dsimp only
  set c := m ^ 2 - q2 * (s * (1 - s)) with hc
  have hcm : m ^ 2 ≤ c := le_sub_self_iff _ |>.2 (mul_nonpos_of_nonpos_of_nonneg hq ha0)
  have hc0 : 0 < c := hm2.trans_le hcm
  set D := u ^ 2 * c + (1 - u) * M ^ 2 with hD
  set D₀ := u ^ 2 * m ^ 2 + (1 - u) * M ^ 2 with hD₀
  have hu2 : 0 < u ^ 2 := pow_pos hu0 2
  have hD₀0 : 0 < D₀ := add_pos_of_pos_of_nonneg (mul_pos hu2 hm2) (mul_nonneg h1u hM2.le)
  have hD₀D : D₀ ≤ D := add_le_add (mul_le_mul_of_nonneg_left hcm hu2.le) le_rfl
  have hD0 : 0 < D := hD₀0.trans_le hD₀D
  have hb1 : |u / D - u / (u ^ 2 * c + M ^ 2)| ≤ (m ^ 2)⁻¹ :=
    (abs_div_sub_div_le hc0 hM2 hu).trans (inv_anti₀ hm2 hcm)
  have hb2 : |u / D₀ - u / (u ^ 2 * m ^ 2 + M ^ 2)| ≤ (m ^ 2)⁻¹ :=
    abs_div_sub_div_le hm2 hM2 hu
  have hquot : ∀ E : ℝ, 0 < E → u ^ 2 * m ^ 2 ≤ E → |u ^ 2 / E| ≤ (m ^ 2)⁻¹ := by
    intro E hE h
    rw [abs_of_nonneg (div_nonneg hu2.le hE.le), inv_eq_one_div, div_le_div_iff₀ hE hm2, one_mul]
    exact h
  have hD₀l : u ^ 2 * m ^ 2 ≤ D₀ := le_add_of_nonneg_right (mul_nonneg h1u hM2.le)
  have hb3 := hquot D hD0 (hD₀l.trans hD₀D)
  have hb4 := hquot D₀ hD₀0 hD₀l
  have hlog : |u * (Real.log D - Real.log D₀)| ≤ Real.log (1 - q2 / m ^ 2) := by
    have hl : 0 ≤ Real.log D - Real.log D₀ := sub_nonneg.2 (Real.log_le_log hD₀0 hD₀D)
    rw [abs_of_nonneg (mul_nonneg hu0.le hl)]
    refine (mul_le_of_le_one_left hl hu.2).trans ?_
    rw [← Real.log_div hD0.ne' hD₀0.ne']
    refine Real.log_le_log (div_pos hD0 hD₀0) ?_
    rw [div_le_iff₀ hD₀0]
    have e : D = D₀ + u ^ 2 * m ^ 2 * (-(q2 / m ^ 2) * (s * (1 - s))) := by
      rw [hD, hD₀, hc]
      field_simp
      ring
    have h0 : 0 ≤ -(q2 / m ^ 2) := neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg hq hm2.le)
    have h1 : u ^ 2 * m ^ 2 * (-(q2 / m ^ 2) * (s * (1 - s))) ≤ D₀ * -(q2 / m ^ 2) :=
      mul_le_mul hD₀l (mul_le_of_le_one_right h0 ha1) (mul_nonneg h0 ha0) hD₀0.le
    rw [e]
    linear_combination h1
  have hn : |(u + 2) * m ^ 2 - q2 * (1 - u * (s * (1 - s)))| ≤ 3 * m ^ 2 - q2 := by
    have h1 : q2 * (1 - u * (s * (1 - s))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.2 hua)
    have h2 : q2 * 1 ≤ q2 * (1 - u * (s * (1 - s))) :=
      mul_le_mul_of_nonpos_left (by linarith) hq
    have h3 : (u + 2) * m ^ 2 ≤ 3 * m ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hu.2]) hm2.le
    have h4 : 0 ≤ (u + 2) * m ^ 2 := mul_nonneg (by linarith) hm2.le
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hn0 : |(u + 2) * m ^ 2| ≤ 3 * m ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) hm2.le)]
    exact mul_le_mul_of_nonneg_right (by linarith [hu.2]) hm2.le
  have hN : |q2 - 2 * m ^ 2| ≤ 2 * m ^ 2 - q2 := by
    rw [abs_of_nonpos (by linarith), neg_sub]
  have hN0 : |-(2 * m ^ 2)| ≤ 2 * m ^ 2 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have prod : ∀ a x A : ℝ, |a| ≤ A → |x| ≤ (m ^ 2)⁻¹ → |a * x| ≤ A / m ^ 2 := by
    intro a x A ha hx
    rw [abs_mul, div_eq_mul_inv]
    exact mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha)
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (prod _ _ _ hN hb1) (prod _ _ _ hN0 hb2))) (prod _ _ _ hn hb3)))
      (prod _ _ _ hn0 hb4))) hlog)

/-- The limit of the bounded part for `M → 0`. -/
private theorem tendsto_boundedPart (hm : 0 < m) (hq : q2 ≤ 0) {p : ℝ × ℝ}
    (hp : p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :
    Tendsto (fun M => boundedPart m q2 M p) (𝓝 0) (𝓝 (boundedPart m q2 0 p)) := by
  obtain ⟨s, u⟩ := p
  obtain ⟨hs, hu⟩ := hp
  dsimp only at hs hu
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have hu2 : 0 < u ^ 2 := pow_pos hu.1 2
  have hc : 0 < m ^ 2 - q2 * (s * (1 - s)) :=
    sub_pos.2 ((mul_nonpos_of_nonpos_of_nonneg hq
      (mul_nonneg hs.1.le (sub_nonneg.2 hs.2))).trans_lt hm2)
  have h1 : u ^ 2 * (m ^ 2 - q2 * (s * (1 - s))) + (1 - u) * (0 : ℝ) ^ 2 ≠ 0 := by
    rw [zero_pow two_ne_zero, mul_zero, add_zero]
    exact (mul_pos hu2 hc).ne'
  have h2 : u ^ 2 * m ^ 2 + (1 - u) * (0 : ℝ) ^ 2 ≠ 0 := by
    rw [zero_pow two_ne_zero, mul_zero, add_zero]
    exact (mul_pos hu2 hm2).ne'
  have h3 : u ^ 2 * (m ^ 2 - q2 * (s * (1 - s))) + (0 : ℝ) ^ 2 ≠ 0 := by
    rw [zero_pow two_ne_zero, add_zero]
    exact (mul_pos hu2 hc).ne'
  have h4 : u ^ 2 * m ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
    rw [zero_pow two_ne_zero, add_zero]
    exact (mul_pos hu2 hm2).ne'
  have c1 : ContinuousAt (fun M : ℝ => u ^ 2 * (m ^ 2 - q2 * (s * (1 - s))) + (1 - u) * M ^ 2)
      0 := by fun_prop
  have c2 : ContinuousAt (fun M : ℝ => u ^ 2 * m ^ 2 + (1 - u) * M ^ 2) 0 := by fun_prop
  have c3 : ContinuousAt (fun M : ℝ => u ^ 2 * (m ^ 2 - q2 * (s * (1 - s))) + M ^ 2) 0 := by
    fun_prop
  have c4 : ContinuousAt (fun M : ℝ => u ^ 2 * m ^ 2 + M ^ 2) 0 := by fun_prop
  refine ContinuousAt.tendsto ?_
  unfold boundedPart
  dsimp only
  exact ((((continuousAt_const.mul ((continuousAt_const.div c1 h1).sub
    (continuousAt_const.div c3 h3))).sub (continuousAt_const.mul
    ((continuousAt_const.div c2 h2).sub (continuousAt_const.div c4 h4)))).add
    (continuousAt_const.mul (continuousAt_const.div c1 h1))).sub
    (continuousAt_const.mul (continuousAt_const.div c2 h2))).sub
    (continuousAt_const.mul ((c1.log h1).sub (c2.log h2)))

/-- **The infrared divergence**: `F₁(q²) - F₁(0) + (α/2π) f log(m²/M²)` has a limit for
`M → 0+`. -/
theorem tendsto_subtractedFormFactor_add_log (α : ℝ) (hm : 0 < m) (hq : q2 ≤ 0) :
    ∃ L : ℝ, Tendsto (fun M => subtractedFormFactor α m M q2
      + α / (2 * π) * infraredFunction m q2 * Real.log (m ^ 2 / M ^ 2)) (𝓝[>] 0) (𝓝 L) := by
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  set c : ℝ → ℝ := fun s => m ^ 2 - q2 * (s * (1 - s)) with hc
  have hcc : Continuous c := by
    rw [hc]
    fun_prop
  have hcpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < c s := fun s hs =>
    infraredDenominator_pos hm hq hs
  set Q : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 with hQ
  have hQm : MeasurableSet Q := measurableSet_Ioc.prod measurableSet_Ioc
  have hQfin : volume Q < ⊤ :=
    (measure_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQfin.ne
  have hcont : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f (Icc 0 1 ×ˢ Icc 0 1) → IntegrableOn f Q :=
    fun hf => (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hbm : ∀ M, Measurable (boundedPart m q2 M) := by
    intro M
    unfold boundedPart
    fun_prop
  -- the bounded part converges
  have hB : Tendsto (fun M => ∫ p in Q, boundedPart m q2 M p) (𝓝[>] 0)
      (𝓝 (∫ p in Q, boundedPart m q2 0 p)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ =>
      (2 * m ^ 2 - q2) / m ^ 2 + 2 * m ^ 2 / m ^ 2
        + (3 * m ^ 2 - q2) / m ^ 2 + 3 * m ^ 2 / m ^ 2 + Real.log (1 - q2 / m ^ 2))
      (Eventually.of_forall fun M => (hbm M).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with M hM
      filter_upwards [ae_restrict_mem hQm] with p hp
      exact abs_boundedPart_le hm hq hM hp
    · filter_upwards [ae_restrict_mem hQm] with p hp
      exact (tendsto_boundedPart hm hq hp).mono_left nhdsWithin_le_nhds
  -- the other part is elementary
  set A : ℝ → ℝ → ℝ := fun M s =>
    (q2 - 2 * m ^ 2) / (2 * c s) * Real.log ((c s + M ^ 2) / m ^ 2)
      + Real.log ((m ^ 2 + M ^ 2) / m ^ 2) with hA
  have hAc : Tendsto (fun M => ∫ s in (0 : ℝ)..1, A M s) (𝓝[>] 0)
      (𝓝 (∫ s in (0 : ℝ)..1, A 0 s)) := by
    set A' : ℝ → ℝ → ℝ := fun M s =>
      (q2 - 2 * m ^ 2) / (2 * max (m ^ 2) (c s))
          * Real.log ((max (m ^ 2) (c s) + M ^ 2) / m ^ 2)
        + Real.log ((m ^ 2 + M ^ 2) / m ^ 2) with hA'
    have hmax : ∀ s, 0 < max (m ^ 2) (c s) := fun s => hm2.trans_le (le_max_left _ _)
    have hmc : Continuous fun p : ℝ × ℝ => max (m ^ 2) (c p.2) :=
      continuous_const.max (hcc.comp continuous_snd)
    have hjoint : Continuous (Function.uncurry A') := by
      refine Continuous.add (Continuous.mul ?_ ?_) ?_
      · exact continuous_const.div (continuous_const.mul hmc) fun p =>
          (mul_pos two_pos (hmax _)).ne'
      · exact Continuous.log ((hmc.add (continuous_fst.pow 2)).div_const _) fun p =>
          (div_pos (add_pos_of_pos_of_nonneg (hmax _) (sq_nonneg _)) hm2).ne'
      · exact Continuous.log ((continuous_const.add (continuous_fst.pow 2)).div_const _) fun p =>
          (div_pos (add_pos_of_pos_of_nonneg hm2 (sq_nonneg _)) hm2).ne'
    have hAA : ∀ M, ∫ s in (0 : ℝ)..1, A M s = ∫ s in (0 : ℝ)..1, A' M s := by
      intro M
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      have h : m ^ 2 ≤ c s := le_sub_self_iff _ |>.2
        (mul_nonpos_of_nonpos_of_nonneg hq (mul_nonneg hs.1 (sub_nonneg.2 hs.2)))
      simp only [hA, hA', max_eq_right h]
    simp only [hAA]
    exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0
      1).tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨α / (2 * π) * ((∫ s in (0 : ℝ)..1, A 0 s) + ∫ p in Q, boundedPart m q2 0 p), ?_⟩
  refine ((hAc.add hB).const_mul (α / (2 * π))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 0 < M)
  have hM2 : 0 < M ^ 2 := pow_pos hM 2
  -- the integral over the triangle in the new variables
  set h : ℝ × ℝ → ℝ := fun r =>
    chargeNumerator m q2 r.1 r.2 / feynmanMass m M q2 r.1 r.2
      - chargeNumerator m 0 r.1 r.2 / feynmanMass m M 0 r.1 r.2
      - (Real.log (feynmanMass m M q2 r.1 r.2) - Real.log (feynmanMass m M 0 r.1 r.2)) with hh
  set S : ℝ × ℝ → ℝ := fun p =>
    (q2 - 2 * m ^ 2) * (p.2 / (p.2 ^ 2 * c p.1 + M ^ 2))
      - (-(2 * m ^ 2)) * (p.2 / (p.2 ^ 2 * m ^ 2 + M ^ 2)) with hS
  have hsplit : ∀ p : ℝ × ℝ, p.2 * h (p.2 * p.1, 1 - p.2) = S p + boundedPart m q2 M p := by
    rintro ⟨s, u⟩
    obtain ⟨e1, e2⟩ := integrand_rescaled m M q2 s u
    obtain ⟨e3, e4⟩ := integrand_rescaled m M 0 s u
    simp only [zero_mul, sub_zero, zero_sub] at e3 e4
    simp only [hh, hS, boundedPart, hc, e1, e2, e3, e4]
    ring
  have hden : ∀ b : ℝ → ℝ, Continuous b → (∀ s ∈ Icc (0 : ℝ) 1, 0 < b s) →
      ContinuousOn (fun p : ℝ × ℝ => p.2 / (p.2 ^ 2 * b p.1 + M ^ 2)) (Icc 0 1 ×ˢ Icc 0 1) := by
    intro b hb hb0
    refine continuous_snd.continuousOn.div
      (((continuous_snd.pow 2).mul (hb.comp continuous_fst)).add continuous_const).continuousOn
      fun p hp => ?_
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (hb0 _ hp.1).le) hM2).ne'
  have hSi : IntegrableOn S Q := hcont
    ((continuousOn_const.mul (hden c hcc hcpos)).sub
      (continuousOn_const.mul (hden (fun _ => m ^ 2) continuous_const fun _ _ => hm2)))
  have hBi : IntegrableOn (boundedPart m q2 M) Q := by
    refine Integrable.mono' (integrable_const ((2 * m ^ 2 - q2) / m ^ 2 + 2 * m ^ 2 / m ^ 2
      + (3 * m ^ 2 - q2) / m ^ 2 + 3 * m ^ 2 / m ^ 2 + Real.log (1 - q2 / m ^ 2)))
      (hbm M).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hQm] with p hp
    exact abs_boundedPart_le hm hq hM hp
  have hhi : IntegrableOn h unitTriangle := by
    have hΔ : ∀ p ≤ (0 : ℝ), ∀ r ∈ unitTriangle, feynmanMass m M p r.1 r.2 ≠ 0 := by
      intro p hp r hr
      refine (lt_of_lt_of_le ?_ (le_feynmanMass hp m M hr)).ne'
      exact mul_pos (by norm_num) (lt_min hm2 hM2)
    refine ContinuousOn.integrableOn_compact isCompact_unitTriangle ?_
    exact ((((continuous_chargeNumerator _ _).continuousOn.div
      (continuous_feynmanMass _ _ _).continuousOn (hΔ q2 hq)).sub
      ((continuous_chargeNumerator _ _).continuousOn.div
        (continuous_feynmanMass _ _ _).continuousOn (hΔ 0 le_rfl))).sub
      (((continuous_feynmanMass _ _ _).continuousOn.log (hΔ q2 hq)).sub
        ((continuous_feynmanMass _ _ _).continuousOn.log (hΔ 0 le_rfl))))
  have htri : ∫ r in unitTriangle, h r
      = (∫ p in Q, S p) + ∫ p in Q, boundedPart m q2 M p := by
    rw [setIntegral_unitTriangle_rescale hhi, ← integral_add hSi hBi]
    · simp only [hsplit, hQ]
    · simp only [hsplit]
      exact hSi.add hBi
  -- the integral of the singular part
  have hSv : ∫ p in Q, S p = (∫ s in (0 : ℝ)..1, A M s)
      - infraredFunction m q2 * Real.log (m ^ 2 / M ^ 2) := by
    have hS' : Integrable S ((volume.restrict (Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Ioc (0 : ℝ) 1))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hinner : ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in Ioc (0 : ℝ) 1, S (s, u)
        = A M s + Real.log (m ^ 2 / M ^ 2)
          * ((q2 - 2 * m ^ 2) / 2 * (c s)⁻¹ + 1) := by
      intro s hs
      have hcs := hcpos s hs
      have hi : ∀ b : ℝ, 0 < b → IntervalIntegrable (fun u => u / (u ^ 2 * b + M ^ 2))
          volume 0 1 := fun b hb =>
        (continuous_id.div (by fun_prop) fun u =>
          (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg u) hb.le) hM2).ne').intervalIntegrable
          _ _
      rw [← intervalIntegral.integral_of_le zero_le_one]
      simp only [hS]
      rw [intervalIntegral.integral_sub ((hi _ hcs).const_mul _) ((hi _ hm2).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_div_sq_mul_add hcs hM2, integral_div_sq_mul_add hm2 hM2]
      have h1 : 0 < c s + M ^ 2 := add_pos hcs hM2
      have h2 : 0 < m ^ 2 + M ^ 2 := add_pos hm2 hM2
      simp only [hA]
      rw [Real.log_div h1.ne' hM2.ne', Real.log_div h2.ne' hM2.ne',
        Real.log_div h1.ne' hm2.ne', Real.log_div h2.ne' hm2.ne', Real.log_div hm2.ne' hM2.ne']
      have := hcs.ne'
      have := hm.ne'
      field_simp
      ring
    rw [hQ, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hS',
      ← intervalIntegral.integral_of_le zero_le_one]
    have hcinv : IntervalIntegrable (fun s => (c s)⁻¹) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact hcc.continuousOn.inv₀ fun s hs => (hcpos s hs).ne'
    have hAi : IntervalIntegrable (A M) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.add (ContinuousOn.mul ?_ ?_) continuousOn_const
      · exact continuousOn_const.div (continuousOn_const.mul hcc.continuousOn)
          fun s hs => (mul_pos two_pos (hcpos s hs)).ne'
      · exact ((hcc.continuousOn.add continuousOn_const).div_const _).log fun s hs =>
          (div_pos (add_pos (hcpos s hs) hM2) hm2).ne'
    have hf : infraredFunction m q2
        = (m ^ 2 - q2 / 2) * (∫ s in (0 : ℝ)..1, (c s)⁻¹) - 1 := by
      rw [infraredFunction, ← intervalIntegral.integral_const_mul]
      simp only [hc, div_eq_mul_inv]
    have hfin : ∫ s in (0 : ℝ)..1, ((q2 - 2 * m ^ 2) / 2 * (c s)⁻¹ + 1)
        = -infraredFunction m q2 := by
      rw [intervalIntegral.integral_add (hcinv.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        one_smul, hf]
      ring
    rw [intervalIntegral.integral_congr (g := fun s => A M s + Real.log (m ^ 2 / M ^ 2)
          * ((q2 - 2 * m ^ 2) / 2 * (c s)⁻¹ + 1))
        (fun s hs => hinner s (by rwa [uIcc_of_le zero_le_one] at hs)),
      intervalIntegral.integral_add hAi
        (((hcinv.const_mul _).add intervalIntegrable_const).const_mul _),
      intervalIntegral.integral_const_mul, hfin]
    ring
  have hdef : subtractedFormFactor α m M q2 = α / (2 * π) * ∫ r in unitTriangle, h r := rfl
  rw [hdef, htri, hSv]
  ring

private theorem tendsto_log_sq_div_sq (hm : 0 < m) :
    Tendsto (fun M => Real.log (m ^ 2 / M ^ 2)) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun M : ℝ => m ^ 2 * (M⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero).const_mul_atTop
      (pow_pos hm 2)
  refine (Real.tendsto_log_atTop.comp h).congr fun M => ?_
  simp only [Function.comp_apply, inv_pow, div_eq_mul_inv]

/-- `(F₁(q²) - F₁(0))/log(m²/M²) → -(α/2π) f` for `M → 0+`. -/
theorem tendsto_subtractedFormFactor_div_log (α : ℝ) (hm : 0 < m) (hq : q2 ≤ 0) :
    Tendsto (fun M => subtractedFormFactor α m M q2 / Real.log (m ^ 2 / M ^ 2)) (𝓝[>] 0)
      (𝓝 (-(α / (2 * π) * infraredFunction m q2))) := by
  obtain ⟨L, hL⟩ := tendsto_subtractedFormFactor_add_log α hm hq
  have hlog := tendsto_log_sq_div_sq hm
  have h := (hL.mul hlog.inv_tendsto_atTop).sub_const (α / (2 * π) * infraredFunction m q2)
  rw [mul_zero, zero_sub] at h
  refine h.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with M hM
  rw [Pi.inv_apply, ← div_eq_mul_inv, add_div, mul_div_assoc, div_self hM.ne', mul_one,
    add_sub_cancel_right]

/-- **The elastic form factor has no limit for a massless photon**: with momentum transfer,
`F₁(q²) - F₁(0) → -∞`. -/
theorem tendsto_subtractedFormFactor_atBot {α : ℝ} (hα : 0 < α) (hm : 0 < m) (hq : q2 < 0) :
    Tendsto (fun M => subtractedFormFactor α m M q2) (𝓝[>] 0) atBot := by
  have h := tendsto_subtractedFormFactor_div_log α hm hq.le
  have hlog := tendsto_log_sq_div_sq hm
  have hneg : -(α / (2 * π) * infraredFunction m q2) < 0 :=
    neg_neg_of_pos (mul_pos (div_pos hα Real.two_pi_pos) (infraredFunction_pos hm hq))
  refine (hlog.atTop_mul_neg hneg h).congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with M hM
  rw [mul_div_cancel₀ _ hM.ne']

end PhysicsMath.ParticlePhysics.InfraredPhotons
