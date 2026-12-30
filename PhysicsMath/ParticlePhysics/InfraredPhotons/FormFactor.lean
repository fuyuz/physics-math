module

public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.Ward

/-!
# The form factor of the charge for a massive photon

The form factor `F₁(q²)` of one loop (`Vertex.lean`), computed with a photon of mass `M`. The
difference `F₁(q²) - F₁(0)`, which is the renormalized form factor, has a limit for `ε → 0+` and
then `Λ → ∞`, but not for `M → 0`:
which is shown in `FormFactorDivergence.lean`.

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

private theorem continuous_radialRemainder_feynmanMass (m M Λ q2 : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun r : ℝ × ℝ =>
      radialRemainder (feynmanMass m M q2 r.1 r.2) (feynmanMass m Λ q2 r.1 r.2) ε := by
  simp only [radialRemainder_eq _ _ hε]
  have h : ∀ M' : ℝ, Continuous fun r : ℝ × ℝ =>
      Complex.log ((feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I) := fun M' =>
    Continuous.clog ((continuous_ofReal.comp (continuous_feynmanMass _ _ _)).sub
      continuous_const) fun _ => ofReal_sub_mul_I_mem_slitPlane _ hε
  exact continuous_const.mul ((h Λ).sub (h M))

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

private theorem feynmanMass_le (hq : q2 ≤ 0) (m M : ℝ) {r : ℝ × ℝ} (hr : r ∈ unitTriangle) :
    feynmanMass m M q2 r.1 r.2 ≤ m ^ 2 + M ^ 2 - q2 := by
  obtain ⟨hy, hz, hyz⟩ := hr
  have h1 : (1 - r.1 - r.2) * r.1 ≤ 1 := by
    refine (mul_le_of_le_one_left hy (by linarith)).trans (by linarith)
  have h2 := mul_le_mul_of_nonpos_right h1 hq
  have h3 : (1 - r.2) ^ 2 * m ^ 2 ≤ m ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
  have h4 : r.2 * M ^ 2 ≤ M ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  unfold feynmanMass
  linarith

private theorem norm_log_sub_mul_I_le {c B Δ ε : ℝ} (hc : 0 < c) (h1 : c ≤ Δ) (h2 : Δ ≤ B)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖Complex.log ((Δ : ℂ) - ε * I)‖ ≤ |Real.log c| + |Real.log (B + 1)| + π := by
  set z : ℂ := (Δ : ℂ) - ε * I with hz
  have hre : z.re = Δ := by simp [hz]
  have hlow : c ≤ ‖z‖ := by
    have h := re_le_norm z
    rw [hre] at h
    exact h1.trans h
  have hupp : ‖z‖ ≤ B + 1 := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_real, Real.norm_of_nonneg (hc.le.trans h1)]
      exact h2
    · rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hε]
      exact hε1
  have a := Real.log_le_log hc hlow
  have b := Real.log_le_log (hc.trans_le hlow) hupp
  have h3 : |Real.log ‖z‖| ≤ |Real.log c| + |Real.log (B + 1)| := by
    have c1 := neg_abs_le (Real.log c)
    have c2 := le_abs_self (Real.log (B + 1))
    have c3 := abs_nonneg (Real.log c)
    have c4 := abs_nonneg (Real.log (B + 1))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [log_re, log_im]
  exact add_le_add h3 (abs_arg_le_pi z)

/-- **`F₁ - 1` has a limit for `ε → 0+`**, for a massive photon. -/
theorem tendsto_formFactorOne (α : ℝ) (hm : 0 < m) (hM : 0 < M) (hΛ : M ≤ Λ) (hq : q2 ≤ 0) :
    Tendsto (fun ε => formFactorOne α m M Λ ε q2) (𝓝[>] 0)
      (𝓝 (formFactorOneLimit α m M Λ q2 : ℂ)) := by
  set c : ℝ := 3 / 4 * min (m ^ 2) (M ^ 2) with hc
  have hc0 : 0 < c := mul_pos (by norm_num) (lt_min (pow_pos hm 2) (pow_pos hM 2))
  have hΔ : ∀ r ∈ unitTriangle, c ≤ feynmanMass m M q2 r.1 r.2
      ∧ c ≤ feynmanMass m Λ q2 r.1 r.2 := fun r hr =>
    ⟨le_feynmanMass hq m M hr,
      (le_feynmanMass hq m M hr).trans (le_feynmanMass_mono hM.le hΛ m q2 hr)⟩
  set N : ℝ × ℝ → ℝ := fun r => chargeNumerator m q2 r.1 r.2 with hN
  have hNc : Continuous N := continuous_chargeNumerator m q2
  have hnum : ∀ r : ℝ × ℝ,
      ((((r.1 + r.2) * (1 - r.1) * q2 + (1 - 4 * r.2 + r.2 ^ 2) * m ^ 2 : ℝ)) : ℂ)
        = (N r : ℂ) := fun r => rfl
  have hae := ae_restrict_mem (μ := volume) measurableSet_unitTriangle
  -- the two limits under the integral
  have hinv : ∀ Δ : ℝ, 0 < Δ → Tendsto (fun ε : ℝ => ((Δ : ℂ) - ε * I)⁻¹) (𝓝[>] 0)
      (𝓝 ((Δ⁻¹ : ℝ) : ℂ)) := by
    intro Δ hΔ0
    have h : Tendsto (fun ε : ℝ => (Δ : ℂ) - ε * I) (𝓝 0) (𝓝 ((Δ : ℂ) - (0 : ℝ) * I)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [ofReal_zero, zero_mul, sub_zero] at h
    rw [ofReal_inv]
    exact (h.inv₀ (ofReal_ne_zero.2 hΔ0.ne')).mono_left nhdsWithin_le_nhds
  have hlog : ∀ Δ : ℝ, 0 < Δ → Tendsto (fun ε : ℝ => Complex.log ((Δ : ℂ) - ε * I)) (𝓝[>] 0)
      (𝓝 (Real.log Δ : ℂ)) := by
    intro Δ hΔ0
    have h : Tendsto (fun ε : ℝ => (Δ : ℂ) - ε * I) (𝓝 0) (𝓝 ((Δ : ℂ) - (0 : ℝ) * I)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [ofReal_zero, zero_mul, sub_zero] at h
    rw [ofReal_log hΔ0.le]
    exact (h.clog (ofReal_mem_slitPlane.2 hΔ0)).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun ε => ∫ r in unitTriangle, (N r : ℂ) * regulatedPole m M Λ ε q2 r.1 r.2)
      (𝓝[>] 0) (𝓝 (∫ r in unitTriangle, (N r : ℂ)
        * ((((feynmanMass m M q2 r.1 r.2)⁻¹ : ℝ) : ℂ)
          - (((feynmanMass m Λ q2 r.1 r.2)⁻¹ : ℝ) : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => |N r| * (c⁻¹ + c⁻¹))
      ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have h : ∀ M' : ℝ, Measurable fun r : ℝ × ℝ =>
          ((feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I)⁻¹ := fun M' =>
        ((measurable_ofReal.comp (continuous_feynmanMass _ _ _).measurable).sub_const _).inv
      exact ((measurable_ofReal.comp hNc.measurable).mul
        ((h M).sub (h Λ))).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => ?_
      filter_upwards [hae] with r hr
      have hb : ∀ Δ : ℝ, c ≤ Δ → ‖((Δ : ℂ) - ε * I)⁻¹‖ ≤ c⁻¹ := by
        intro Δ h
        rw [norm_inv]
        refine inv_anti₀ hc0 (h.trans ?_)
        have hre : ((Δ : ℂ) - ε * I).re = Δ := by simp
        have h' := re_le_norm ((Δ : ℂ) - ε * I)
        rwa [hre] at h'

      rw [norm_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hb _ (hΔ r hr).1) (hb _ (hΔ r hr).2))) (abs_nonneg _)
    · exact (hNc.abs.mul continuous_const).continuousOn.integrableOn_compact
        isCompact_unitTriangle
    · filter_upwards [hae] with r hr
      exact ((hinv _ (hc0.trans_le (hΔ r hr).1)).sub
        (hinv _ (hc0.trans_le (hΔ r hr).2))).const_mul _
  have h2 : Tendsto (fun ε => ∫ r in unitTriangle,
        radialRemainder (feynmanMass m M q2 r.1 r.2) (feynmanMass m Λ q2 r.1 r.2) ε)
      (𝓝[>] 0) (𝓝 (∫ r in unitTriangle, 2 * π *
        ((Real.log (feynmanMass m Λ q2 r.1 r.2) : ℂ)
          - (Real.log (feynmanMass m M q2 r.1 r.2) : ℂ)))) := by
    set B : ℝ := |Real.log c| + |Real.log (m ^ 2 + Λ ^ 2 - q2 + 1)| + π with hB
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * π * (B + B))
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (continuous_radialRemainder_feynmanMass m M Λ q2 hε).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      filter_upwards [hae] with r hr
      have hMΛ : M ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hM.le hΛ 2
      have hup : feynmanMass m M q2 r.1 r.2 ≤ m ^ 2 + Λ ^ 2 - q2 :=
        (feynmanMass_le hq m M hr).trans (by linarith)
      have h2π : ‖(2 * π : ℂ)‖ = 2 * π := by
        rw [norm_mul, RCLike.norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [radialRemainder_eq _ _ hε.1, norm_mul, h2π]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
        Real.two_pi_pos.le
      · exact norm_log_sub_mul_I_le hc0 (hΔ r hr).2 (feynmanMass_le hq m Λ hr) hε.1.le hε.2.le
      · exact norm_log_sub_mul_I_le hc0 (hΔ r hr).1 hup hε.1.le hε.2.le
    · filter_upwards [hae] with r hr
      refine (((hlog _ (hc0.trans_le (hΔ r hr).2)).sub
        (hlog _ (hc0.trans_le (hΔ r hr).1))).const_mul (2 * π : ℂ)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (radialRemainder_eq _ _ hε).symm
  have h := (h1.const_mul ((α : ℂ) / (2 * π))).add (h2.const_mul ((α : ℂ) / (4 * π ^ 2)))
  have hfun : (fun ε => formFactorOne α m M Λ ε q2) = fun ε =>
      (α : ℂ) / (2 * π) * (∫ r in unitTriangle, (N r : ℂ) * regulatedPole m M Λ ε q2 r.1 r.2)
        + (α : ℂ) / (4 * π ^ 2) * ∫ r in unitTriangle,
          radialRemainder (feynmanMass m M q2 r.1 r.2) (feynmanMass m Λ q2 r.1 r.2) ε := by
    funext ε
    simp only [formFactorOne, hnum]
  rw [hfun]
  convert h using 2
  have hci : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f unitTriangle →
      IntegrableOn f unitTriangle := fun hf => hf.integrableOn_compact isCompact_unitTriangle
  have hinvc : ∀ M' : ℝ, (∀ r ∈ unitTriangle, c ≤ feynmanMass m M' q2 r.1 r.2) →
      ContinuousOn (fun r : ℝ × ℝ => (feynmanMass m M' q2 r.1 r.2)⁻¹) unitTriangle :=
    fun M' h => (continuous_feynmanMass _ _ _).continuousOn.inv₀ fun r hr =>
      (hc0.trans_le (h r hr)).ne'
  have hlogc : ∀ M' : ℝ, (∀ r ∈ unitTriangle, c ≤ feynmanMass m M' q2 r.1 r.2) →
      ContinuousOn (fun r : ℝ × ℝ => Real.log (feynmanMass m M' q2 r.1 r.2)) unitTriangle :=
    fun M' h => (continuous_feynmanMass _ _ _).continuousOn.log fun r hr =>
      (hc0.trans_le (h r hr)).ne'
  have i1 : IntegrableOn (fun r : ℝ × ℝ => N r
      * ((feynmanMass m M q2 r.1 r.2)⁻¹ - (feynmanMass m Λ q2 r.1 r.2)⁻¹)) unitTriangle :=
    hci (hNc.continuousOn.mul ((hinvc M fun r hr => (hΔ r hr).1).sub
      (hinvc Λ fun r hr => (hΔ r hr).2)))
  have i2 : IntegrableOn (fun r : ℝ × ℝ => Real.log (feynmanMass m Λ q2 r.1 r.2)
      - Real.log (feynmanMass m M q2 r.1 r.2)) unitTriangle :=
    hci ((hlogc Λ fun r hr => (hΔ r hr).2).sub (hlogc M fun r hr => (hΔ r hr).1))
  have e1 : ∫ r in unitTriangle, (N r : ℂ) * ((((feynmanMass m M q2 r.1 r.2)⁻¹ : ℝ) : ℂ)
        - (((feynmanMass m Λ q2 r.1 r.2)⁻¹ : ℝ) : ℂ))
      = ((∫ r in unitTriangle, N r
        * ((feynmanMass m M q2 r.1 r.2)⁻¹ - (feynmanMass m Λ q2 r.1 r.2)⁻¹) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [ofReal_mul, ofReal_sub]
  have e2 : ∫ r in unitTriangle, 2 * π * ((Real.log (feynmanMass m Λ q2 r.1 r.2) : ℂ)
        - (Real.log (feynmanMass m M q2 r.1 r.2) : ℂ))
      = 2 * π * ((∫ r in unitTriangle, (Real.log (feynmanMass m Λ q2 r.1 r.2)
          - Real.log (feynmanMass m M q2 r.1 r.2)) : ℝ) : ℂ) := by
    rw [integral_const_mul, ← integral_complex_ofReal]
    simp only [ofReal_sub]
  rw [e1, e2, formFactorOneLimit, integral_add i1 i2]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  ring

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
  set G : ℝ → ℝ × ℝ → ℝ := fun Λ r =>
    (Real.log (feynmanMass m Λ q2 r.1 r.2) - Real.log (feynmanMass m Λ 0 r.1 r.2))
      - (chargeNumerator m q2 r.1 r.2 / feynmanMass m Λ q2 r.1 r.2
        - chargeNumerator m 0 r.1 r.2 / feynmanMass m Λ 0 r.1 r.2) with hG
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
      exact (((h _).log.sub (h _).log).sub
        (((continuous_chargeNumerator _ _).measurable.div (h _)).sub
          ((continuous_chargeNumerator _ _).measurable.div (h _)))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop M] with Λ hΛ
      filter_upwards [ae_restrict_mem measurableSet_unitTriangle] with r hr
      have a := hΔ q2 hq Λ hΛ r hr
      have b := hΔ 0 le_rfl Λ hΛ r hr
      obtain ⟨e, d0, d1⟩ := hdiff Λ r hr
      have ha := hc0.trans_le a
      have hb := hc0.trans_le b
      have hlog : |Real.log (feynmanMass m Λ q2 r.1 r.2)
          - Real.log (feynmanMass m Λ 0 r.1 r.2)| ≤ -q2 / c := by
        have hle : feynmanMass m Λ 0 r.1 r.2 ≤ feynmanMass m Λ q2 r.1 r.2 := by linarith
        rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hb hle))]
        have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
        rw [Real.log_div ha.ne' hb.ne', div_sub_one hb.ne'] at h
        exact h.trans (div_le_div₀ (neg_nonneg.2 hq) (by linarith) hc0 b)
      have hfrac : ∀ N Δ : ℝ, c ≤ Δ → |N / Δ| ≤ |N| / c := fun N Δ h => by
        rw [abs_div, abs_of_pos (hc0.trans_le h)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hc0 h
      rw [Real.norm_eq_abs]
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
        have h1 : Tendsto (fun Λ => 1 + e / feynmanMass m Λ 0 r.1 r.2) atTop (𝓝 1) := by
          simpa using (hfrac e 0).const_add 1
        have h2 := h1.log one_ne_zero
        rw [Real.log_one] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_ge_atTop M] with Λ hΛ
        have ha := (hc0.trans_le (hΔ q2 hq Λ hΛ r hr)).ne'
        have hb := (hc0.trans_le (hΔ 0 le_rfl Λ hΛ r hr)).ne'
        rw [← Real.log_div ha hb]
        congr 1
        rw [sub_eq_iff_eq_add'.1 (hdiff Λ r hr).1, add_div, div_self hb]
      have := hd.sub ((hfrac (chargeNumerator m q2 r.1 r.2) q2).sub
        (hfrac (chargeNumerator m 0 r.1 r.2) 0))
      rwa [sub_zero, sub_zero] at this
  rw [integral_zero] at hzero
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
    exact ((hlogc q2 hq Λ hΛ).sub (hlogc 0 le_rfl Λ hΛ)).sub
      (((continuous_chargeNumerator _ _).continuousOn.mul (hinvc q2 hq Λ hΛ)).sub
        ((continuous_chargeNumerator _ _).continuousOn.mul (hinvc 0 le_rfl Λ hΛ)))
  have e : ∀ p, formFactorOneLimit α m M Λ p = α / (2 * π) * ∫ r in unitTriangle, F p r :=
    fun p => rfl
  rw [e, e, ← mul_sub, ← integral_add hRi hGi, ← integral_sub (hFi q2 hq) (hFi 0 le_rfl)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [hR, hG, hF]
  ring

end PhysicsMath.ParticlePhysics.InfraredPhotons
