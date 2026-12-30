module

public import PhysicsMath.Mathematics.RegulatedLimits
public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.Ward

/-!
# The form factor of the charge for a massive photon

The form factor `F₁(q²)` of one loop (`Vertex.lean`), computed with a photon of mass `M`. The
difference `F₁(q²) - F₁(0)`, which is the renormalized form factor, has a limit for `ε → 0+` and
then `Λ → ∞`, but not for `M → 0` (`FormFactorDivergence.lean`).

## Physical assumptions
Those of `Vertex.lean`.

## Main definitions
- `formFactorOneLimit α m M Λ q2`: the limit of `F₁ - 1` for `ε → 0+`
- `subtractedFormFactor α m M q2`: the limit of `F₁(q²) - F₁(0)` for `Λ → ∞`

## Main results
- `tendsto_formFactorOne`, `tendsto_formFactorOneLimit_sub`: the two limits exist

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

/-- The numerator of the form factor of the charge, `(y+z)(1-y) q² + (1 - 4z + z²) m²`. -/
def chargeNumerator (m q2 y z : ℝ) : ℝ :=
  (y + z) * (1 - y) * q2 + (1 - 4 * z + z ^ 2) * m ^ 2

/-- **The limit of `F₁ - 1` for `ε → 0+`.** -/
noncomputable def formFactorOneLimit (α m M Λ q2 : ℝ) : ℝ :=
  α / (2 * π) * ∫ r in unitTriangle,
    (chargeNumerator m q2 r.1 r.2
        * ((feynmanMass m M q2 r.1 r.2)⁻¹ - (feynmanMass m Λ q2 r.1 r.2)⁻¹)
      + (Real.log (feynmanMass m Λ q2 r.1 r.2) - Real.log (feynmanMass m M q2 r.1 r.2)))

/-- **The limit of `F₁(q²) - F₁(0)` for `Λ → ∞`.** -/
noncomputable def subtractedFormFactor (α m M q2 : ℝ) : ℝ :=
  α / (2 * π) * ∫ r in unitTriangle,
    (chargeNumerator m q2 r.1 r.2 / feynmanMass m M q2 r.1 r.2
      - chargeNumerator m 0 r.1 r.2 / feynmanMass m M 0 r.1 r.2
      - (Real.log (feynmanMass m M q2 r.1 r.2) - Real.log (feynmanMass m M 0 r.1 r.2)))

variable {m M Λ q2 : ℝ}

theorem continuous_feynmanMass (m M q2 : ℝ) :
    Continuous fun r : ℝ × ℝ => feynmanMass m M q2 r.1 r.2 := by
  unfold feynmanMass
  fun_prop

theorem continuous_chargeNumerator (m q2 : ℝ) :
    Continuous fun r : ℝ × ℝ => chargeNumerator m q2 r.1 r.2 := by
  unfold chargeNumerator
  fun_prop

/-- For a massive photon `Δ` has a positive minimum on the triangle. -/
theorem le_feynmanMass (hq : q2 ≤ 0) (m M : ℝ) {r : ℝ × ℝ} (hr : r ∈ unitTriangle) :
    3 / 4 * min (m ^ 2) (M ^ 2) ≤ feynmanMass m M q2 r.1 r.2 := by
  obtain ⟨hy, hz, hyz⟩ := hr
  set c := min (m ^ 2) (M ^ 2) with hc
  have hc0 : 0 ≤ c := le_min (sq_nonneg _) (sq_nonneg _)
  have h1 : 0 ≤ (1 - r.1 - r.2) * r.1 := mul_nonneg (by linarith) hy
  have h2 := mul_nonpos_of_nonneg_of_nonpos h1 hq
  have h3 := mul_le_mul_of_nonneg_left (min_le_left _ _ : c ≤ m ^ 2) (sq_nonneg (1 - r.2))
  have h4 := mul_le_mul_of_nonneg_left (min_le_right _ _ : c ≤ M ^ 2) hz
  have h5 := mul_le_mul_of_nonneg_right
    (show 3 / 4 ≤ (1 - r.2) ^ 2 + r.2 by linarith [sq_nonneg (r.2 - 1 / 2)]) hc0
  unfold feynmanMass
  linarith

private theorem le_feynmanMass_mono (hM : 0 ≤ M) (hΛ : M ≤ Λ) (m q2 : ℝ) {r : ℝ × ℝ}
    (hr : r ∈ unitTriangle) : feynmanMass m M q2 r.1 r.2 ≤ feynmanMass m Λ q2 r.1 r.2 := by
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hΛ 2) hr.2.1
  unfold feynmanMass
  linarith

/-- `Δ > 0` on the triangle for a massive photon and `q² ≤ 0`. -/
theorem feynmanMass_pos (hm : 0 < m) (hM : 0 < M) (hq : q2 ≤ 0) {r : ℝ × ℝ}
    (hr : r ∈ unitTriangle) : 0 < feynmanMass m M q2 r.1 r.2 :=
  (mul_pos (by norm_num) (lt_min (pow_pos hm 2) (pow_pos hM 2))).trans_le (le_feynmanMass hq m M hr)

/-- **`F₁ - 1` has a limit for `ε → 0+`**, for a massive photon. -/
theorem tendsto_formFactorOne (α : ℝ) (hm : 0 < m) (hM : 0 < M) (hΛ : 0 < Λ) (hq : q2 ≤ 0) :
    Tendsto (fun ε => formFactorOne α m M Λ ε q2) (𝓝[>] 0)
      (𝓝 (formFactorOneLimit α m M Λ q2 : ℂ)) := by
  set N : ℝ × ℝ → ℝ := fun r => chargeNumerator m q2 r.1 r.2 with hN
  have hNc : Continuous N := continuous_chargeNumerator m q2
  have hci : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f unitTriangle →
      IntegrableOn f unitTriangle := fun hf => hf.integrableOn_compact isCompact_unitTriangle
  have hΔc : ∀ M' : ℝ, ContinuousOn (fun r : ℝ × ℝ => feynmanMass m M' q2 r.1 r.2) unitTriangle :=
    fun M' => (continuous_feynmanMass _ _ _).continuousOn
  have hpos : ∀ M' : ℝ, 0 < M' → ∀ r ∈ unitTriangle, 0 < feynmanMass m M' q2 r.1 r.2 :=
    fun M' h r hr => feynmanMass_pos hm h hq hr
  -- the term with the poles
  have h1 : ∀ M' : ℝ, 0 < M' → Tendsto (fun ε : ℝ => ∫ r in unitTriangle,
        (N r : ℂ) * ((feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I)⁻¹) (𝓝[>] 0)
      (𝓝 ((∫ r in unitTriangle, N r * (feynmanMass m M' q2 r.1 r.2)⁻¹ : ℝ) : ℂ)) := fun M' h =>
    tendsto_setIntegral_mul_inv_sub_mul_I isCompact_unitTriangle hNc.continuousOn (hΔc M')
      (hpos M' h)
  -- the logarithms
  have h2 : ∀ M' : ℝ, 0 < M' → Tendsto (fun ε : ℝ => ∫ r in unitTriangle,
        Complex.log ((feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I)) (𝓝[>] 0)
      (𝓝 ((∫ r in unitTriangle, Real.log (feynmanMass m M' q2 r.1 r.2) : ℝ) : ℂ)) := fun M' h =>
    tendsto_setIntegral_log_sub_mul_I isCompact_unitTriangle (hΔc M') (hpos M' h)
  have lim := ((((h1 M hM).sub (h1 Λ hΛ)).const_mul ((α : ℂ) / (2 * π))).add
    ((((h2 Λ hΛ).sub (h2 M hM)).const_mul (2 * π : ℂ)).const_mul ((α : ℂ) / (4 * π ^ 2))))
  have hinvc : ∀ M' : ℝ, 0 < M' →
      ContinuousOn (fun r : ℝ × ℝ => (feynmanMass m M' q2 r.1 r.2)⁻¹) unitTriangle :=
    fun M' h => (hΔc M').inv₀ fun r hr => (hpos M' h r hr).ne'
  have hlogc : ∀ M' : ℝ, 0 < M' →
      ContinuousOn (fun r : ℝ × ℝ => Real.log (feynmanMass m M' q2 r.1 r.2)) unitTriangle :=
    fun M' h => (hΔc M').log fun r hr => (hpos M' h r hr).ne'
  have i1 : ∀ M' : ℝ, 0 < M' →
      IntegrableOn (fun r : ℝ × ℝ => N r * (feynmanMass m M' q2 r.1 r.2)⁻¹) unitTriangle :=
    fun M' h => hci (hNc.continuousOn.mul (hinvc M' h))
  have i2 : ∀ M' : ℝ, 0 < M' →
      IntegrableOn (fun r : ℝ × ℝ => Real.log (feynmanMass m M' q2 r.1 r.2)) unitTriangle :=
    fun M' h => hci (hlogc M' h)
  have value : (α : ℂ) / (2 * π)
        * (((∫ r in unitTriangle, N r * (feynmanMass m M q2 r.1 r.2)⁻¹ : ℝ) : ℂ)
          - ((∫ r in unitTriangle, N r * (feynmanMass m Λ q2 r.1 r.2)⁻¹ : ℝ) : ℂ))
      + (α : ℂ) / (4 * π ^ 2) * (2 * π
        * (((∫ r in unitTriangle, Real.log (feynmanMass m Λ q2 r.1 r.2) : ℝ) : ℂ)
          - ((∫ r in unitTriangle, Real.log (feynmanMass m M q2 r.1 r.2) : ℝ) : ℂ)))
      = (formFactorOneLimit α m M Λ q2 : ℂ) := by
    have e : formFactorOneLimit α m M Λ q2 = α / (2 * π)
        * (((∫ r in unitTriangle, N r * (feynmanMass m M q2 r.1 r.2)⁻¹)
            - ∫ r in unitTriangle, N r * (feynmanMass m Λ q2 r.1 r.2)⁻¹)
          + ((∫ r in unitTriangle, Real.log (feynmanMass m Λ q2 r.1 r.2))
            - ∫ r in unitTriangle, Real.log (feynmanMass m M q2 r.1 r.2))) := by
      have j1 : IntegrableOn (fun r : ℝ × ℝ => N r * (feynmanMass m M q2 r.1 r.2)⁻¹
          - N r * (feynmanMass m Λ q2 r.1 r.2)⁻¹) unitTriangle := (i1 M hM).sub (i1 Λ hΛ)
      have j2 : IntegrableOn (fun r : ℝ × ℝ => Real.log (feynmanMass m Λ q2 r.1 r.2)
          - Real.log (feynmanMass m M q2 r.1 r.2)) unitTriangle := (i2 Λ hΛ).sub (i2 M hM)
      rw [← integral_sub (i1 M hM) (i1 Λ hΛ), ← integral_sub (i2 Λ hΛ) (i2 M hM),
        ← integral_add j1 j2, formFactorOneLimit]
      simp only [hN, mul_sub]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [e]
    push_cast
    field_simp
    ring
  rw [value] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hne : ∀ (M' : ℝ) (r : ℝ × ℝ), (feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I ∈ slitPlane :=
    fun _ _ => ofReal_sub_mul_I_mem_slitPlane _ hε
  have hΔε : ∀ M' : ℝ, Continuous fun r : ℝ × ℝ => (feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I :=
    fun M' => (continuous_ofReal.comp (continuous_feynmanMass _ _ _)).sub continuous_const
  have p : ∀ M' : ℝ, IntegrableOn (fun r : ℝ × ℝ =>
      (N r : ℂ) * ((feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I)⁻¹) unitTriangle := fun M' =>
    ((continuous_ofReal.comp hNc).mul ((hΔε M').inv₀ fun r =>
      slitPlane_ne_zero (hne M' r))).continuousOn.integrableOn_compact isCompact_unitTriangle
  have l : ∀ M' : ℝ, IntegrableOn (fun r : ℝ × ℝ =>
      Complex.log ((feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I)) unitTriangle := fun M' =>
    ((hΔε M').clog (hne M')).continuousOn.integrableOn_compact isCompact_unitTriangle
  have e1 : ∫ r in unitTriangle, (N r : ℂ) * regulatedPole m M Λ ε q2 r.1 r.2
      = (∫ r in unitTriangle, (N r : ℂ) * ((feynmanMass m M q2 r.1 r.2 : ℂ) - ε * I)⁻¹)
        - ∫ r in unitTriangle, (N r : ℂ) * ((feynmanMass m Λ q2 r.1 r.2 : ℂ) - ε * I)⁻¹ := by
    rw [← integral_sub (p M) (p Λ)]
    simp only [regulatedPole, mul_sub]
  have e2 : ∫ r in unitTriangle,
        radialRemainder (feynmanMass m M q2 r.1 r.2) (feynmanMass m Λ q2 r.1 r.2) ε
      = 2 * π * ((∫ r in unitTriangle,
            Complex.log ((feynmanMass m Λ q2 r.1 r.2 : ℂ) - ε * I))
          - ∫ r in unitTriangle, Complex.log ((feynmanMass m M q2 r.1 r.2 : ℂ) - ε * I)) := by
    rw [← integral_sub (l Λ) (l M), ← integral_const_mul]
    simp only [radialRemainder_eq _ _ hε]
  rw [← e1, ← e2]
  rfl

/-- The terms of `F₁(q²) - F₁(0)` that contain the cut-off `Λ`. -/
private noncomputable def cutoffDifference (m q2 Λ : ℝ) (r : ℝ × ℝ) : ℝ :=
  (Real.log (feynmanMass m Λ q2 r.1 r.2) - Real.log (feynmanMass m Λ 0 r.1 r.2))
    - (chargeNumerator m q2 r.1 r.2 / feynmanMass m Λ q2 r.1 r.2
      - chargeNumerator m 0 r.1 r.2 / feynmanMass m Λ 0 r.1 r.2)

/-- The integral of the terms with the cut-off vanishes as `Λ → ∞`. -/
private theorem tendsto_integral_cutoffDifference (hm : 0 < m) (hM : 0 < M) (hq : q2 ≤ 0) :
    Tendsto (fun Λ => ∫ r in unitTriangle, cutoffDifference m q2 Λ r) atTop (𝓝 0) := by
  set c : ℝ := 3 / 4 * min (m ^ 2) (M ^ 2) with hc
  have hc0 : 0 < c := mul_pos (by norm_num) (lt_min (pow_pos hm 2) (pow_pos hM 2))
  have hci : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f unitTriangle →
      IntegrableOn f unitTriangle := fun hf => hf.integrableOn_compact isCompact_unitTriangle
  have hΔ : ∀ p ≤ (0 : ℝ), ∀ Λ, M ≤ Λ → ∀ r ∈ unitTriangle, c ≤ feynmanMass m Λ p r.1 r.2 :=
    fun p hp Λ hΛ r hr =>
      (le_feynmanMass hp m M hr).trans (le_feynmanMass_mono hM.le hΛ m p hr)
  set G : ℝ → ℝ × ℝ → ℝ := fun Λ r => cutoffDifference m q2 Λ r with hG
  set bound : ℝ × ℝ → ℝ := fun r => -q2 / c + (|chargeNumerator m q2 r.1 r.2| / c
    + |chargeNumerator m 0 r.1 r.2| / c) with hbound
  have hdiff : ∀ Λ r, r ∈ unitTriangle →
      feynmanMass m Λ q2 r.1 r.2 - feynmanMass m Λ 0 r.1 r.2
          = -((1 - r.1 - r.2) * r.1 * q2)
        ∧ 0 ≤ -((1 - r.1 - r.2) * r.1 * q2) ∧ -((1 - r.1 - r.2) * r.1 * q2) ≤ -q2 := by
    intro Λ r hr
    obtain ⟨hy, hz, hyz⟩ := hr
    have h0 : 0 ≤ (1 - r.1 - r.2) * r.1 := mul_nonneg (by linarith) hy
    have h1 : (1 - r.1 - r.2) * r.1 ≤ 1 :=
      (mul_le_of_le_one_left hy (by linarith)).trans (by linarith)
    refine ⟨?_, neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos h0 hq),
      neg_le_neg ?_⟩
    · unfold feynmanMass
      ring
    · have := mul_le_mul_of_nonpos_right h1 hq
      rwa [one_mul] at this
  have hzero : Tendsto (fun Λ => ∫ r in unitTriangle, G Λ r) atTop
      (𝓝 (∫ _ in unitTriangle, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun Λ => ?_
      have h : ∀ p, Measurable fun r : ℝ × ℝ => feynmanMass m Λ p r.1 r.2 := fun p =>
        (continuous_feynmanMass _ _ _).measurable
      change AEStronglyMeasurable (fun r => cutoffDifference m q2 Λ r) _
      unfold cutoffDifference
      exact (((h _).log.sub (h _).log).sub
        (((continuous_chargeNumerator _ _).measurable.div (h _)).sub
          ((continuous_chargeNumerator _ _).measurable.div (h _)))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop M] with Λ hΛ
      filter_upwards [ae_restrict_mem measurableSet_unitTriangle] with r hr
      have a := hΔ q2 hq Λ hΛ r hr
      have b := hΔ 0 le_rfl Λ hΛ r hr
      obtain ⟨e, d0, d1⟩ := hdiff Λ r hr
      have hlog : |Real.log (feynmanMass m Λ q2 r.1 r.2)
          - Real.log (feynmanMass m Λ 0 r.1 r.2)| ≤ -q2 / c := by
        refine (abs_log_sub_log_le_div hc0 a b).trans (div_le_div_of_nonneg_right ?_ hc0.le)
        rw [e, abs_of_nonneg d0]
        exact d1
      have hfrac : ∀ N Δ : ℝ, c ≤ Δ → |N / Δ| ≤ |N| / c := fun N Δ h => by
        rw [abs_div, abs_of_pos (hc0.trans_le h)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hc0 h
      change ‖cutoffDifference m q2 Λ r‖ ≤ _
      rw [Real.norm_eq_abs, cutoffDifference]
      exact (abs_sub _ _).trans (add_le_add hlog ((abs_sub _ _).trans
        (add_le_add (hfrac _ _ a) (hfrac _ _ b))))
    · refine hci (Continuous.continuousOn ?_)
      exact continuous_const.add
        (((continuous_chargeNumerator _ _).abs.div_const c).add
          ((continuous_chargeNumerator _ _).abs.div_const c))
    · filter_upwards [ae_restrict_mem measurableSet_unitTriangle,
        ae_restrict_of_ae (show ∀ᵐ r : ℝ × ℝ, r.2 ≠ 0 by
          rw [Measure.volume_eq_prod]
          exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))] with r hr hz
      have hz0 : 0 < r.2 := lt_of_le_of_ne hr.2.1 hz.symm
      have htop : ∀ p : ℝ, Tendsto (fun Λ => feynmanMass m Λ p r.1 r.2) atTop atTop := fun p => by
        unfold feynmanMass
        exact tendsto_atTop_add_const_left _ _
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hz0)
      have hfrac : ∀ N p : ℝ,
          Tendsto (fun Λ => N / feynmanMass m Λ p r.1 r.2) atTop (𝓝 0) := fun N p =>
        tendsto_const_nhds.div_atTop (htop p)
      have hd : Tendsto (fun Λ => Real.log (feynmanMass m Λ q2 r.1 r.2)
          - Real.log (feynmanMass m Λ 0 r.1 r.2)) atTop (𝓝 0) := by
        set e : ℝ := -((1 - r.1 - r.2) * r.1 * q2) with he
        refine ((Real.tendsto_log_comp_add_sub_log e).comp (htop 0)).congr fun Λ => ?_
        rw [Function.comp_apply, sub_eq_iff_eq_add'.1 (hdiff Λ r hr).1]
      have := hd.sub ((hfrac (chargeNumerator m q2 r.1 r.2) q2).sub
        (hfrac (chargeNumerator m 0 r.1 r.2) 0))
      rwa [sub_zero, sub_zero] at this
  rw [integral_zero] at hzero
  exact hzero

/-- **`F₁(q²) - F₁(0)` has a limit for `Λ → ∞`.** -/
theorem tendsto_formFactorOneLimit_sub (α : ℝ) (hm : 0 < m) (hM : 0 < M) (hq : q2 ≤ 0) :
    Tendsto (fun Λ => formFactorOneLimit α m M Λ q2 - formFactorOneLimit α m M Λ 0) atTop
      (𝓝 (subtractedFormFactor α m M q2)) := by
  set c : ℝ := 3 / 4 * min (m ^ 2) (M ^ 2) with hc
  have hc0 : 0 < c := mul_pos (by norm_num) (lt_min (pow_pos hm 2) (pow_pos hM 2))
  have hci : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f unitTriangle →
      IntegrableOn f unitTriangle := fun hf => hf.integrableOn_compact isCompact_unitTriangle
  have hΔ : ∀ p ≤ (0 : ℝ), ∀ Λ, M ≤ Λ → ∀ r ∈ unitTriangle, c ≤ feynmanMass m Λ p r.1 r.2 :=
    fun p hp Λ hΛ r hr =>
      (le_feynmanMass hp m M hr).trans (le_feynmanMass_mono hM.le hΛ m p hr)
  have hinvc : ∀ p ≤ (0 : ℝ), ∀ Λ, M ≤ Λ →
      ContinuousOn (fun r : ℝ × ℝ => (feynmanMass m Λ p r.1 r.2)⁻¹) unitTriangle :=
    fun p hp Λ hΛ => (continuous_feynmanMass _ _ _).continuousOn.inv₀ fun r hr =>
      (hc0.trans_le (hΔ p hp Λ hΛ r hr)).ne'
  have hlogc : ∀ p ≤ (0 : ℝ), ∀ Λ, M ≤ Λ →
      ContinuousOn (fun r : ℝ × ℝ => Real.log (feynmanMass m Λ p r.1 r.2)) unitTriangle :=
    fun p hp Λ hΛ => (continuous_feynmanMass _ _ _).continuousOn.log fun r hr =>
      (hc0.trans_le (hΔ p hp Λ hΛ r hr)).ne'
  have hzero := tendsto_integral_cutoffDifference hm hM hq
  set G : ℝ → ℝ × ℝ → ℝ := fun Λ r => cutoffDifference m q2 Λ r with hG
  set R : ℝ × ℝ → ℝ := fun r =>
    chargeNumerator m q2 r.1 r.2 / feynmanMass m M q2 r.1 r.2
      - chargeNumerator m 0 r.1 r.2 / feynmanMass m M 0 r.1 r.2
      - (Real.log (feynmanMass m M q2 r.1 r.2) - Real.log (feynmanMass m M 0 r.1 r.2)) with hR
  have h := (hzero.const_add (∫ r in unitTriangle, R r)).const_mul (α / (2 * π))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop M] with Λ hΛ
  set F : ℝ → ℝ × ℝ → ℝ := fun p r => chargeNumerator m p r.1 r.2
        * ((feynmanMass m M p r.1 r.2)⁻¹ - (feynmanMass m Λ p r.1 r.2)⁻¹)
      + (Real.log (feynmanMass m Λ p r.1 r.2) - Real.log (feynmanMass m M p r.1 r.2)) with hF
  have hFi : ∀ p ≤ (0 : ℝ), IntegrableOn (F p) unitTriangle := fun p hp =>
    hci (((continuous_chargeNumerator _ _).continuousOn.mul
      ((hinvc p hp M le_rfl).sub (hinvc p hp Λ hΛ))).add
      ((hlogc p hp Λ hΛ).sub (hlogc p hp M le_rfl)))
  have hRi : IntegrableOn R unitTriangle := by
    refine hci ?_
    exact (((continuous_chargeNumerator _ _).continuousOn.mul (hinvc q2 hq M le_rfl)).sub
      ((continuous_chargeNumerator _ _).continuousOn.mul (hinvc 0 le_rfl M le_rfl))).sub
      ((hlogc q2 hq M le_rfl).sub (hlogc 0 le_rfl M le_rfl))
  have hGi : IntegrableOn (G Λ) unitTriangle := by
    refine hci ?_
    change ContinuousOn (fun r => cutoffDifference m q2 Λ r) unitTriangle
    unfold cutoffDifference
    exact ((hlogc q2 hq Λ hΛ).sub (hlogc 0 le_rfl Λ hΛ)).sub
      (((continuous_chargeNumerator _ _).continuousOn.mul (hinvc q2 hq Λ hΛ)).sub
        ((continuous_chargeNumerator _ _).continuousOn.mul (hinvc 0 le_rfl Λ hΛ)))
  have e : ∀ p, formFactorOneLimit α m M Λ p = α / (2 * π) * ∫ r in unitTriangle, F p r :=
    fun p => rfl
  rw [e, e, ← mul_sub, ← integral_add hRi hGi, ← integral_sub (hFi q2 hq) (hFi 0 le_rfl)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [hR, hG, hF, cutoffDifference]
  ring

end PhysicsMath.ParticlePhysics.InfraredPhotons
