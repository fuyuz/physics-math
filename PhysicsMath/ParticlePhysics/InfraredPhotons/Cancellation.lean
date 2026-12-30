module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.ThreeMomentumPhaseSpace
public import PhysicsMath.ParticlePhysics.InfraredPhotons.Emission
public import PhysicsMath.ParticlePhysics.InfraredPhotons.FormFactorDivergence
public import PhysicsMath.ParticlePhysics.InfraredPhotons.SoftPhotonProbability

/-!
# The cancellation of the infrared divergences

With a photon of mass `M`, both the elastic scattering and the scattering with one soft photon
depend on `log M²`: the form factor gives `2 (F₁(q²) - F₁(0))` in the cross section of the
elastic scattering, and a detector with the resolution `E` adds the probability to emit a photon
of energy below `E`. The sum stays finite for `M → 0`, and it depends on the resolution like
`(α/π) f log(E²/m²)`, that is, `-(α/π) f log(m²/E²)` (Bloch–Nordsieck). The computation is made
in the frame `𝐩' = -𝐩`.

## Physical assumptions
Those of `FormFactor.lean` and `Emission.lean`. The massive photon has the three polarizations of
a vector meson; their sum is `-j·j` because `j·k = 0`, which is an input here.

## Main definitions
- `softPhotonProbability e m M p p' E`, defined in `SoftPhotonProbability.lean`

## Main results
- `tendsto_softPhotonProbability_sub_log`: `P - (α/π) f log(E²/M²)` converges, and the limit
  does not depend on `E`
- `tendsto_cancellation`: **`2 (F₁(q²) - F₁(0)) + P` has a limit for `M → 0+`**

## References
- F. Bloch, A. Nordsieck, *Note on the Radiation Field of the Electron*, Phys. Rev. 52, 54 (1937)
- D. R. Yennie, S. C. Frautschi, H. Suura, *The infrared divergence phenomena and high-energy
  processes*, Ann. Phys. 13, 379 (1961)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §6.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.InfraredPhotons

open MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.RadiativeCorrections
open scoped Real Topology RealInnerProductSpace ENNReal

variable {m : ℝ} {b : Momentum}

/-- `∫₀^K r²/ω³ dr = arsinh(K/M) - K/√(K² + M²)`. -/
private theorem integral_sq_div_cube {M K : ℝ} (hM : 0 < M) :
    ∫ r in (0 : ℝ)..K, r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3
      = Real.arsinh (K / M) - K / √(K ^ 2 + M ^ 2) := by
  have hpos : ∀ r : ℝ, 0 < r ^ 2 + M ^ 2 := fun r =>
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hM 2)
  have hsq : ∀ r : ℝ, √(1 + (r / M) ^ 2) = √(r ^ 2 + M ^ 2) / M := by
    intro r
    have h : 1 + (r / M) ^ 2 = (r ^ 2 + M ^ 2) / M ^ 2 := by
      field_simp
      ring
    rw [h, Real.sqrt_div (hpos r).le, Real.sqrt_sq hM.le]
  have hd : ∀ r ∈ uIcc 0 K, HasDerivAt (fun r => Real.arsinh (r / M) - r / √(r ^ 2 + M ^ 2))
      (r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3) r := by
    intro r _
    have hs : 0 < √(r ^ 2 + M ^ 2) := Real.sqrt_pos.2 (hpos r)
    have hs2 : √(r ^ 2 + M ^ 2) ^ 2 = r ^ 2 + M ^ 2 := Real.sq_sqrt (hpos r).le
    have h1 : HasDerivAt (fun r => √(r ^ 2 + M ^ 2)) (r / √(r ^ 2 + M ^ 2)) r := by
      have h : HasDerivAt (fun r : ℝ => r ^ 2 + M ^ 2) (2 * r) r := by
        refine ((hasDerivAt_id r).pow 2 |>.add_const (M ^ 2)).congr_deriv ?_
        simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      refine (h.sqrt (hpos r).ne').congr_deriv ?_
      rw [mul_div_mul_left _ _ two_ne_zero]
    refine (((hasDerivAt_id r).div_const M).arsinh.sub
      ((hasDerivAt_id r).div h1 hs.ne')).congr_deriv ?_
    simp only [id, hsq, smul_eq_mul]
    have := hM.ne'
    have := hs.ne'
    field_simp
    ring
  have hc : Continuous fun r : ℝ => r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3 :=
    Continuous.div (by fun_prop) (by fun_prop) fun r =>
      (pow_pos (Real.sqrt_pos.2 (hpos r)) 3).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [zero_div, Real.arsinh_zero, sub_self, sub_zero]

/-- At the speed of light the mean over the directions is `2 f`. -/
theorem angularMean_one (hm : 0 < m) (b : Momentum) :
    angularMean m b 1 = 2 * infraredFunction m (momentumTransfer m (-b) b) := by
  rw [angularMean, ← mean_neg_minkowski_softCurrent hm (-b) b]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
  have h := neg_minkowski_softCurrent_frame hm b 0 one_pos hn
  have hk : fourMomentum 0 (WithLp.toLp 2 ((1 : ℝ) • n)) = photonDirection n := by
    have h0 : particleEnergy 0 (WithLp.toLp 2 n) = 1 := by
      have h1 := norm_toLp_smul hn (zero_le_one' ℝ)
      rw [one_smul] at h1
      rw [particleEnergy, h1, shellEnergy_zero_left zero_le_one]
    rw [one_smul]
    funext μ
    fin_cases μ
    exacts [h0, rfl, rfl, rfl]
  rw [hk] at h
  simp only [one_pow, zero_pow two_ne_zero, add_zero, Real.sqrt_one, div_one] at h
  exact h.symm

/-- The difference to the speed of light is integrable over all momenta, for the photon of unit
mass. -/
private theorem integrableOn_sq_div_cube_mul_angularMean_sub (hm : 0 < m) (b : Momentum) :
    IntegrableOn (fun t => t ^ 2 / √(t ^ 2 + 1) ^ 3
      * (angularMean m b (t / √(t ^ 2 + 1)) - angularMean m b 1)) (Ioi 0) := by
  set D : ℝ := 12 * particleEnergy m b ^ 2 * ‖b‖ ^ 2 / m ^ 4 with hD
  have hs : ∀ t : ℝ, 0 < √(t ^ 2 + 1) := fun t =>
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos)
  have hβ1 : ∀ t : ℝ, 0 ≤ t → t / √(t ^ 2 + 1) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg ht (hs t).le, (div_le_one (hs t)).2
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right zero_le_one))⟩
  have hgm : Measurable fun t => t ^ 2 / √(t ^ 2 + 1) ^ 3
      * (angularMean m b (t / √(t ^ 2 + 1)) - angularMean m b 1) := by
    have h : Measurable fun t : ℝ => t / √(t ^ 2 + 1) := by fun_prop
    exact (by fun_prop : Measurable fun t : ℝ => t ^ 2 / √(t ^ 2 + 1) ^ 3).mul
      (((measurable_angularMean m b).comp h).sub_const _)
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul D).integrableOn)
    hgm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have h := abs_angularMean_sub_le hm b (hβ1 t ht.le)
  have hs2 : √(t ^ 2 + 1) ^ 2 = t ^ 2 + 1 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) zero_le_one)
  have h1β : 1 - (t / √(t ^ 2 + 1)) ^ 2 = (1 + t ^ 2)⁻¹ := by
    rw [div_pow, hs2]
    have : t ^ 2 + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg t) one_pos).ne'
    rw [add_comm 1 (t ^ 2)]
    field_simp
    ring
  have hle : t ^ 2 / √(t ^ 2 + 1) ^ 3 ≤ 1 := by
    rw [div_le_one (pow_pos (hs t) 3)]
    have ht1 : t ≤ √(t ^ 2 + 1) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right zero_le_one)
    have h1s : (1 : ℝ) ≤ √(t ^ 2 + 1) :=
      Real.le_sqrt_of_sq_le (by rw [one_pow]; exact le_add_of_nonneg_left (sq_nonneg _))
    refine (pow_le_pow_left₀ ht.le ht1 2).trans ?_
    exact pow_le_pow_right₀ h1s (by norm_num)
  have h0 : 0 ≤ t ^ 2 / √(t ^ 2 + 1) ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg (hs t).le 3)
  rw [h1β, ← hD] at h
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans h

/-- The probability split into its value for the speed of light, which is elementary, and a
rest that converges for a vanishing mass of the photon. -/
private theorem softPhotonProbability_eq_split (e : ℝ) (hm : 0 < m) (b : Momentum) {M E : ℝ}
    (hM : 0 < M) (hME : M < E) :
    softPhotonProbability e m M (-b) b E = e ^ 2 / (4 * π) / π
      * (angularMean m b 1 * (∫ r in (0 : ℝ)..√(E ^ 2 - M ^ 2), r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3)
        + ∫ t in (0 : ℝ)..√(E ^ 2 - M ^ 2) / M, t ^ 2 / √(t ^ 2 + 1) ^ 3
          * (angularMean m b (t / √(t ^ 2 + 1)) - angularMean m b 1)) := by
  set K := √(E ^ 2 - M ^ 2) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  set g : ℝ → ℝ := fun t => t ^ 2 / √(t ^ 2 + 1) ^ 3
    * (angularMean m b (t / √(t ^ 2 + 1)) - angularMean m b 1) with hg
  have hsq : ∀ r : ℝ, √((r / M) ^ 2 + 1) = √(r ^ 2 + M ^ 2) / M := by
    intro r
    have h : (r / M) ^ 2 + 1 = (r ^ 2 + M ^ 2) / M ^ 2 := by
      field_simp
    rw [h, Real.sqrt_div (add_nonneg (sq_nonneg _) (sq_nonneg _)), Real.sqrt_sq hM.le]
  have hω0 : ∀ r : ℝ, 0 < √(r ^ 2 + M ^ 2) := fun r =>
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hM 2))
  -- the substitution `r = M t`
  have hsub : ∫ t in (0 : ℝ)..K / M, g t
      = ∫ r in (0 : ℝ)..K, r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3
        * (angularMean m b (r / √(r ^ 2 + M ^ 2)) - angularMean m b 1) := by
    have h := intervalIntegral.integral_comp_div (a := 0) (b := K) g hM.ne'
    rw [zero_div, smul_eq_mul] at h
    have e : ∫ r in (0 : ℝ)..K, g (r / M) = M * ∫ r in (0 : ℝ)..K,
        r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3
          * (angularMean m b (r / √(r ^ 2 + M ^ 2)) - angularMean m b 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      have := (hω0 r).ne'
      have := hM.ne'
      have hβ : r / M / (√(r ^ 2 + M ^ 2) / M) = r / √(r ^ 2 + M ^ 2) := by
        field_simp
      simp only [hg, hsq, hβ]
      field_simp
    rw [e] at h
    exact (mul_left_cancel₀ hM.ne' h).symm
  have hw : Continuous fun r : ℝ => r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3 :=
    Continuous.div (by fun_prop) (by fun_prop) fun r => (pow_pos (hω0 r) 3).ne'
  have hdiff : IntervalIntegrable (fun r => r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3
      * (angularMean m b (r / √(r ^ 2 + M ^ 2)) - angularMean m b 1)) volume 0 K := by
    set D : ℝ := 12 * particleEnergy m b ^ 2 * ‖b‖ ^ 2 / m ^ 4 with hD
    have h : Measurable fun r : ℝ => r / √(r ^ 2 + M ^ 2) := by fun_prop
    have hbi : IntervalIntegrable (fun r => |r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3| * D) volume 0 K :=
      (hw.abs.mul continuous_const).intervalIntegrable _ _
    refine hbi.mono_fun'
      (hw.measurable.mul (((measurable_angularMean m b).comp h).sub_const
        _)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun r hr => ?_)
    have hr' := uIoc_subset_uIcc hr
    rw [uIcc_of_le hK0] at hr'
    have hβ : r / √(r ^ 2 + M ^ 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr'.1 (hω0 r).le, (div_le_one (hω0 r)).2
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_angularMean_sub_le hm b hβ).trans ?_) (abs_nonneg _)
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))
  rw [softPhotonProbability_eq_radial e hm b hM hME, ← hK, hsub,
    ← intervalIntegral.integral_const_mul (angularMean m b 1),
    ← intervalIntegral.integral_add ((hw.intervalIntegrable _ _).const_mul _) hdiff]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  ring

/-- **The probability of a soft photon diverges like `(α/π) f log(E²/M²)`**, and the finite part
does not depend on `E`. -/
theorem tendsto_softPhotonProbability_sub_log (e : ℝ) (hm : 0 < m) (b : Momentum) :
    ∃ C : ℝ, ∀ E, 0 < E → Tendsto (fun M => softPhotonProbability e m M (-b) b E
        - e ^ 2 / (4 * π) / π * infraredFunction m (momentumTransfer m (-b) b)
          * Real.log (E ^ 2 / M ^ 2)) (𝓝[>] 0) (𝓝 C) := by
  set f := infraredFunction m (momentumTransfer m (-b) b) with hf
  set a : ℝ := e ^ 2 / (4 * π) / π with ha
  have h1 : angularMean m b 1 = 2 * f := angularMean_one hm b
  set g : ℝ → ℝ := fun t => t ^ 2 / √(t ^ 2 + 1) ^ 3
    * (angularMean m b (t / √(t ^ 2 + 1)) - angularMean m b 1) with hg
  have hgi : IntegrableOn g (Ioi 0) := integrableOn_sq_div_cube_mul_angularMean_sub hm b
  refine ⟨a * (2 * f * (Real.log 2 - 1) + ∫ t in Ioi (0 : ℝ), g t), fun E hE => ?_⟩
  set K : ℝ → ℝ := fun M => √(E ^ 2 - M ^ 2) with hK
  have hKt : Tendsto K (𝓝[>] 0) (𝓝 E) := by
    have h : Continuous K := by
      rw [hK]
      fun_prop
    have h0 := h.tendsto 0
    have e0 : K 0 = E := by
      rw [hK]
      simp [Real.sqrt_sq hE.le]
    rw [e0] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hKM : Tendsto (fun M => K M / M) (𝓝[>] 0) atTop := by
    have h := tendsto_inv_nhdsGT_zero.atTop_mul_pos hE hKt
    refine h.congr fun M => ?_
    rw [inv_mul_eq_div]
  have hmain : Tendsto (fun M => a * (2 * f * (Real.log (K M + E) - K M / E - Real.log E)
      + ∫ t in (0 : ℝ)..K M / M, g t)) (𝓝[>] 0)
      (𝓝 (a * (2 * f * (Real.log 2 - 1) + ∫ t in Ioi (0 : ℝ), g t))) := by
    have h1' : Tendsto (fun M => Real.log (K M + E) - K M / E - Real.log E) (𝓝[>] 0)
        (𝓝 (Real.log 2 - 1)) := by
      have h := (((hKt.add_const E).log (add_pos hE hE).ne').sub (hKt.div_const E)).sub_const
        (Real.log E)
      have e0 : Real.log (E + E) - E / E - Real.log E = Real.log 2 - 1 := by
        rw [← two_mul, Real.log_mul two_ne_zero hE.ne', div_self hE.ne']
        ring
      rwa [e0] at h
    exact ((h1'.const_mul (2 * f)).add
      (intervalIntegral_tendsto_integral_Ioi 0 hgi hKM)).const_mul a
  refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hE] with M hM
  obtain ⟨hM0, hME⟩ := hM
  have hK0 : 0 ≤ K M := Real.sqrt_nonneg _
  have hKE : K M ^ 2 + M ^ 2 = E ^ 2 := by
    rw [hK]
    dsimp only
    rw [Real.sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ hM0.le hME.le 2)), sub_add_cancel]
  have hars : Real.arsinh (K M / M) = Real.log (K M + E) - Real.log M := by
    have h : √(1 + (K M / M) ^ 2) = E / M := by
      have e : 1 + (K M / M) ^ 2 = (E / M) ^ 2 := by
        rw [div_pow, div_pow, ← hKE]
        field_simp
        ring
      rw [e, Real.sqrt_sq (div_nonneg hE.le hM0.le)]
    rw [Real.arsinh, h, ← add_div,
      Real.log_div (add_pos_of_nonneg_of_pos hK0 hE).ne' hM0.ne']
  have hlog : Real.log (E ^ 2 / M ^ 2) = 2 * (Real.log E - Real.log M) := by
    rw [← div_pow, Real.log_pow, Real.log_div hE.ne' hM0.ne', Nat.cast_ofNat]
  have hP : softPhotonProbability e m M (-b) b E
      = a * (angularMean m b 1 * (∫ r in (0 : ℝ)..K M, r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3)
        + ∫ t in (0 : ℝ)..K M / M, g t) := softPhotonProbability_eq_split e hm b hM0 hME
  rw [hP, h1, integral_sq_div_cube hM0, hars, hKE, Real.sqrt_sq hE.le, hlog]
  ring

/-- **The cancellation of the infrared divergences**: the correction `2 (F₁(q²) - F₁(0))` of the
elastic cross section plus the probability of a photon of energy below `E` has a limit for
`M → 0+`, which depends on the resolution `E` like `(α/π) f log(E²/m²)`. -/
theorem tendsto_cancellation (e : ℝ) (hm : 0 < m) (b : Momentum) :
    ∃ C : ℝ, ∀ E, 0 < E → Tendsto
      (fun M => 2 * subtractedFormFactor (e ^ 2 / (4 * π)) m M (momentumTransfer m (-b) b)
        + softPhotonProbability e m M (-b) b E) (𝓝[>] 0)
      (𝓝 (C + e ^ 2 / (4 * π) / π * infraredFunction m (momentumTransfer m (-b) b)
        * Real.log (E ^ 2 / m ^ 2))) := by
  obtain ⟨C, hC⟩ := tendsto_softPhotonProbability_sub_log e hm b
  obtain ⟨L, hL⟩ := tendsto_subtractedFormFactor_add_log (e ^ 2 / (4 * π)) hm
    (momentumTransfer_nonpos m (-b) b)
  refine ⟨2 * L + C, fun E hE => ?_⟩
  refine ((hL.const_mul 2).add (hC E hE)).add_const _ |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 0 < M)
  have h1 : Real.log (E ^ 2 / M ^ 2) = Real.log (E ^ 2 / m ^ 2) + Real.log (m ^ 2 / M ^ 2) := by
    rw [Real.log_div (pow_ne_zero _ hE.ne') (pow_ne_zero _ hM.ne'),
      Real.log_div (pow_ne_zero _ hE.ne') (pow_ne_zero _ hm.ne'),
      Real.log_div (pow_ne_zero _ hm.ne') (pow_ne_zero _ hM.ne')]
    ring
  have := Real.pi_ne_zero
  rw [h1]
  field_simp
  ring

end PhysicsMath.ParticlePhysics.InfraredPhotons
