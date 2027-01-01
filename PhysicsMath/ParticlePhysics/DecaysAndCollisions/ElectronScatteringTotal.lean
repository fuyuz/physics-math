module

public import PhysicsMath.Mathematics.AngularBallIntegrals
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.ElectronScattering

/-!
# There is no total cross section of Møller and Bhabha scattering

The photon has no mass, so the amplitude of the exchange has a pole in the forward direction, and
the integral of its square over all angles diverges: the golden rule holds for no number `σ`.

## Physical assumptions
Those of `ElectronScattering.lean`.

## Main results
- `not_isCrossSection_of_forward_pole`: a squared amplitude `≥ c/(1 - cos θ)²` has no cross
  section
- `not_isCrossSection_moller`, `not_isCrossSection_bhabha`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex MeasureTheory Set Metric Real PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.DiracEquation
open scoped RealInnerProductSpace

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ}

/-- The integral over the ball of radius `R` of `c₀/(4R²(1 - cos θ)²)`, restricted to the cosines
in `[0, c]`, is `(π c₀ R/6) c/(1 - c)`. -/
private theorem integral_closedBall_pole_window {c c₀ R C : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hR0 : 0 < R) {u : Momentum} (hu : ‖u‖ = 1)
    (hFm : Measurable (Function.uncurry fun r z : ℝ =>
      if r ≤ R ∧ z ∈ Icc 0 c then c₀ / (4 * R ^ 2 * (1 - z) ^ 2) else 0))
    (hFb : ∀ r z : ℝ, 0 < r → z ∈ Icc (-1 : ℝ) 1 →
      r ^ 2 * |if r ≤ R ∧ z ∈ Icc 0 c then c₀ / (4 * R ^ 2 * (1 - z) ^ 2) else 0| ≤ C)
    (hc₀ : 0 < c₀) :
    ∫ p in closedBall (0 : Momentum) R,
        (if ‖p‖ ≤ R ∧ ⟪u, p⟫ / ‖p‖ ∈ Icc 0 c then c₀ / (4 * R ^ 2 * (1 - ⟪u, p⟫ / ‖p‖) ^ 2)
          else 0)
      = π * c₀ * R / 6 * (c / (1 - c)) := by
  set f : ℝ → ℝ := fun z => c₀ / (4 * R ^ 2 * (1 - z) ^ 2) with hf
  set F : ℝ → ℝ → ℝ := fun r z => if r ≤ R ∧ z ∈ Icc 0 c then f z else 0 with hF
  change ∫ p in closedBall (0 : Momentum) R, F ‖p‖ (⟪u, p⟫ / ‖p‖) = _
  have hz : ∀ r ∈ uIcc 0 R, r ^ 2 * ∫ z in (-1 : ℝ)..1, F r z
      = r ^ 2 * (c₀ / (4 * R ^ 2) * (c / (1 - c))) := by
    intro r hr
    rw [uIcc_of_le hR0.le] at hr
    congr 1
    have h1 : ∫ z in (-1 : ℝ)..1, F r z = ∫ z in (0 : ℝ)..c, f z := by
      rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le hc0,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      have e : F r = (Icc 0 c).indicator f := by
        funext z
        simp only [hF, hr.2, true_and, indicator_apply]
      rw [e, setIntegral_indicator measurableSet_Icc,
        inter_eq_right.2 (Icc_subset_Icc (by norm_num) hc1.le)]
    have hd' : ∀ z ∈ uIcc 0 c, HasDerivAt (fun z => c₀ / (4 * R ^ 2) * (1 - z)⁻¹) (f z) z := by
      intro z hz
      rw [uIcc_of_le hc0] at hz
      have h2 : (1 - z) ≠ 0 := by linarith [hz.2]
      refine ((((hasDerivAt_id' z).const_sub 1).fun_inv h2).const_mul
        (c₀ / (4 * R ^ 2))).congr_deriv ?_
      simp only [hf]
      field_simp
    rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt hd']
    · have h2 : (1 - c) ≠ 0 := (sub_pos.2 hc1).ne'
      rw [sub_zero, inv_one]
      field_simp
      ring
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const
        (by fun_prop) fun z hz => ?_)
      rw [uIcc_of_le hc0] at hz
      have h2 : (1 - z) ≠ 0 := by linarith [hz.2]
      exact mul_ne_zero (by positivity) (pow_ne_zero 2 h2)
  rw [(closedBall_angle hFm hu hR0.le hFb).2.2, intervalIntegral.integral_congr hz, intervalIntegral.integral_mul_const,
    integral_pow]
  have h2 : (1 - c) ≠ 0 := (sub_pos.2 hc1).ne'
  have := hR0.ne'
  push_cast
  field_simp
  ring

/-- **A forward pole admits no cross section**: if the squared amplitude is nonnegative and at
least `c₀/(1 - cos θ)²` in the forward hemisphere, the golden rule holds for no `σ`. -/
theorem not_isCrossSection_of_forward_pole {s c₀ σ : ℝ} (hs : 0 < s) (hc₀ : 0 < c₀)
    {u : Momentum} (hu : ‖u‖ = 1) {W : Momentum → Momentum → ℝ}
    (h0 : ∀ p : Momentum, p ≠ 0 → ‖p‖ ≤ √s / 2 → 0 ≤ W p (-p))
    (hW : ∀ p : Momentum, p ≠ 0 → ‖p‖ ≤ √s / 2 → ⟪u, p⟫ / ‖p‖ ∈ Ico (0 : ℝ) 1 →
      c₀ / (1 - ⟪u, p⟫ / ‖p‖) ^ 2 ≤ W p (-p)) :
    ¬ IsCrossSection s 0 0 W σ := by
  intro h
  set R : ℝ := √s / 2 with hR
  have hR0 : 0 < R := div_pos (sqrt_pos.2 hs) two_pos
  set density : Momentum → ℝ := fun p => W p (-p) / (4 * ‖p‖ * ‖p‖) with hd
  have hint : IntegrableOn density (closedBall 0 R) := by
    have h1 := h.integrable √s
    simp only [particleEnergy_massless, norm_neg] at h1
    refine h1.mono_set fun p hp => ?_
    rw [mem_closedBall_zero_iff, hR] at hp
    rw [mem_ofPred_eq]
    linarith
  have hne : ∀ᵐ p ∂volume.restrict (closedBall (0 : Momentum) R), p ≠ 0 ∧ ‖p‖ ≤ R := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : Momentum)),
      ae_restrict_mem measurableSet_closedBall] with p hp hpR
    exact ⟨hp, mem_closedBall_zero_iff.1 hpR⟩
  set I : ℝ := ∫ p in closedBall (0 : Momentum) R, density p with hI
  have hI0 : 0 ≤ I := by
    refine integral_nonneg_of_ae (hne.mono fun p hp => ?_)
    exact div_nonneg (h0 p hp.1 hp.2) (by positivity)
  -- the integral over the angles below the cosine `c`
  have hbound : ∀ c : ℝ, 0 ≤ c → c < 1 → π * c₀ * R / 6 * (c / (1 - c)) ≤ I := by
    intro c hc0 hc1
    set f : ℝ → ℝ := fun z => c₀ / (4 * R ^ 2 * (1 - z) ^ 2) with hf
    set F : ℝ → ℝ → ℝ := fun r z => if r ≤ R ∧ z ∈ Icc 0 c then f z else 0 with hF
    have hfm : Measurable f := by
      rw [hf]
      fun_prop
    have hFm : Measurable (Function.uncurry F) :=
      Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_Icc.preimage measurable_snd)) (hfm.comp measurable_snd) measurable_const
    have hf0 : ∀ z, 0 ≤ f z := fun z =>
      div_nonneg hc₀.le (mul_nonneg (by positivity) (sq_nonneg _))
    have hfb : ∀ z ∈ Icc 0 c, f z ≤ c₀ / (4 * R ^ 2 * (1 - c) ^ 2) := by
      intro z hz
      have h1 : 0 < 1 - c := sub_pos.2 hc1
      exact div_le_div_of_nonneg_left hc₀.le (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h1.le (by linarith [hz.2]) 2) (by positivity))
    have hFb : ∀ r z, 0 < r → z ∈ Icc (-1 : ℝ) 1 →
        r ^ 2 * |F r z| ≤ c₀ / (4 * (1 - c) ^ 2) := by
      intro r z hr _
      have h1 : 0 < 1 - c := sub_pos.2 hc1
      simp only [hF]
      split_ifs with hz
      swap
      · rw [abs_zero, mul_zero]
        positivity
      rw [abs_of_nonneg (hf0 z)]
      refine (mul_le_mul (pow_le_pow_left₀ hr.le hz.1 2) (hfb z hz.2) (hf0 z)
        (sq_nonneg _)).trans (le_of_eq ?_)
      field_simp
    have hball := closedBall_angle hFm hu hR0.le hFb
    have hmono : ∫ p in closedBall (0 : Momentum) R, F ‖p‖ (⟪u, p⟫ / ‖p‖) ≤ I := by
      refine integral_mono_ae hball.1 hint (hne.mono fun p hp => ?_)
      simp only [hF, hd]
      split_ifs with hz
      swap
      · exact div_nonneg (h0 p hp.1 hp.2) (by positivity)
      have hz1 : ⟪u, p⟫ / ‖p‖ < 1 := hz.2.2.trans_lt hc1
      have h1 : 0 < 1 - ⟪u, p⟫ / ‖p‖ := sub_pos.2 hz1
      have h2 := hW p hp.1 hp.2 ⟨hz.2.1, hz1⟩
      have h3 : 0 < ‖p‖ := norm_pos_iff.2 hp.1
      have h4 : 4 * ‖p‖ * ‖p‖ ≤ 4 * R ^ 2 := by
        nlinarith [mul_le_mul hp.2 hp.2 h3.le hR0.le]
      have e : f (⟪u, p⟫ / ‖p‖) = c₀ / (1 - ⟪u, p⟫ / ‖p‖) ^ 2 / (4 * R ^ 2) := by
        simp only [hf]
        rw [div_div, mul_comm (4 * R ^ 2)]
      rw [e]
      exact div_le_div₀ (h0 p hp.1 hp.2) h2 (by positivity) h4
    have hval : ∫ p in closedBall (0 : Momentum) R, F ‖p‖ (⟪u, p⟫ / ‖p‖)
        = π * c₀ * R / 6 * (c / (1 - c)) :=
      integral_closedBall_pole_window hc0 hc1 hR0 hu hFm hFb hc₀
    exact hval ▸ hmono
  -- which exceeds every number
  set K : ℝ := π * c₀ * R / 6 with hK
  have hK0 : 0 < K := by positivity
  set t : ℝ := (I + 1) / K with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hK0.le
  have h1 := hbound (t / (t + 1)) (div_nonneg ht0 (by linarith))
    ((div_lt_one (by linarith)).2 (lt_add_one t))
  have h2 : t / (t + 1) / (1 - t / (t + 1)) = t := by
    have : t + 1 ≠ 0 := by linarith
    field_simp
    ring
  have h3 : K * t = I + 1 := by
    rw [ht]
    field_simp
  rw [h2, h3] at h1
  linarith

/-- **There is no total cross section of Møller scattering**: without a restriction of the angle
the golden rule holds for no `σ`. -/
theorem not_isCrossSection_moller (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) {e s σ : ℝ}
    (he : e ≠ 0) (hs : 0 < s) {k : Momentum} (hk : ‖k‖ = √s / 2) {u₁ u₂ : Fin 2 → m → ℂ}
    {u₃ u₄ : Momentum → Fin 2 → m → ℂ} (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k) u₁)
    (h₂ : IsSpinorPair γ 0 (fourMomentum 0 (-k)) u₂)
    (h₃ : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u₃ p))
    (h₄ : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (u₄ q)) :
    ¬ IsCrossSection s 0 0 (mollerSquare univ γ e k u₁ u₂ u₃ u₄) σ := by
  have hk0 : 0 < ‖k‖ := hk ▸ div_pos (sqrt_pos.2 hs) two_pos
  set u : Momentum := ‖k‖⁻¹ • k with hu
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 hk0)
  have hc : ∀ p : Momentum, ⟪u, p⟫ / ‖p‖ = ⟪k, p⟫ / (‖k‖ * ‖p‖) := fun p => by
    rw [hu, real_inner_smul_left]
    ring
  have he4 : 0 < e ^ 4 := by positivity
  have hW : ∀ p : Momentum, p ≠ 0 → mollerSquare univ γ e k u₁ u₂ u₃ u₄ p (-p)
      = e ^ 4 * mollerAngle (⟪u, p⟫ / ‖p‖) := fun p hp => by
    rw [mollerSquare_eq h hcard e (norm_pos_iff.1 hk0) hp _ h₁ h₂ h₃ h₄,
      ite_eq_left (mem_univ _), hc]
  refine not_isCrossSection_of_forward_pole (c₀ := 4 * e ^ 4) hs (by positivity) hu1
    (fun p hp _ => ?_) (fun p hp _ hz => ?_)
  · have h1 : |⟪u, p⟫ / ‖p‖| ≤ 1 := by
      rw [abs_div, abs_norm]
      refine (div_le_one (norm_pos_iff.2 hp)).2 ((abs_real_inner_le_norm u p).trans ?_)
      rw [hu1, one_mul]
    have h2 := abs_le.1 h1
    rw [hW p hp, mollerAngle]
    have h3 : 0 ≤ (1 - ⟪u, p⟫ / ‖p‖) * (1 + ⟪u, p⟫ / ‖p‖) :=
      mul_nonneg (by linarith [h2.2]) (by linarith [h2.1])
    positivity
  · rw [hW p hp, mollerAngle]
    generalize ⟪u, p⟫ / ‖p‖ = z at hz ⊢
    have h1 : 0 < 1 - z := sub_pos.2 hz.2
    have h2 : 0 < 1 + z := by linarith [hz.1]
    have h3 : 4 / (1 - z) ^ 2 ≤ (4 + (1 + z) ^ 2) / (1 - z) ^ 2 :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
    have h4 : 0 ≤ (4 + (1 - z) ^ 2) / (1 + z) ^ 2 := by positivity
    have h5 : 0 ≤ 8 / ((1 - z) * (1 + z)) := div_nonneg (by norm_num) (mul_pos h1 h2).le
    rw [show 4 * e ^ 4 / (1 - z) ^ 2 = e ^ 4 * (4 / (1 - z) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) he4.le

/-- **There is no total cross section of Bhabha scattering.** -/
theorem not_isCrossSection_bhabha (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) {e s σ : ℝ}
    (he : e ≠ 0) (hs : 0 < s) {k : Momentum} (hk : ‖k‖ = √s / 2) {u₁ v₂ : Fin 2 → m → ℂ}
    {u₃ v₄ : Momentum → Fin 2 → m → ℂ} (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k) u₁)
    (h₂ : IsSpinorPair γ 0 (fourMomentum 0 (-k)) v₂)
    (h₃ : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u₃ p))
    (h₄ : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (v₄ q)) :
    ¬ IsCrossSection s 0 0 (bhabhaSquare univ γ e k u₁ v₂ u₃ v₄) σ := by
  have hk0 : 0 < ‖k‖ := hk ▸ div_pos (sqrt_pos.2 hs) two_pos
  set u : Momentum := ‖k‖⁻¹ • k with hu
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 hk0)
  have hc : ∀ p : Momentum, ⟪u, p⟫ / ‖p‖ = ⟪k, p⟫ / (‖k‖ * ‖p‖) := fun p => by
    rw [hu, real_inner_smul_left]
    ring
  have he4 : 0 < e ^ 4 := by positivity
  refine not_isCrossSection_of_forward_pole (c₀ := 8 * e ^ 4) hs (by positivity) hu1
    (fun p _ _ => ?_) (fun p hp hpk hz => ?_)
  · rw [bhabhaSquare, ite_eq_left (mem_univ _)]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _)
  · rw [bhabhaSquare_eq h hcard e (norm_pos_iff.1 hk0) hp _ h₁ h₂ h₃ h₄ (hc p ▸ ne_of_lt hz.2),
      ite_eq_left (mem_univ _), ← hc, bhabhaAngle]
    have hρ0 : 0 ≤ ‖p‖ / ‖k‖ := by positivity
    have hρ1 : ‖p‖ / ‖k‖ ≤ 1 := (div_le_one hk0).2 (hk ▸ hpk)
    generalize ‖p‖ / ‖k‖ = ρ at hρ0 hρ1 ⊢
    generalize ⟪u, p⟫ / ‖p‖ = z at hz ⊢
    have h1 : 0 < 1 - z := sub_pos.2 hz.2
    have hz0 := hz.1
    have hB : 0 ≤ (1 + z) ^ 2 / (1 - z) := div_nonneg (sq_nonneg _) h1.le
    have hAB : 4 / (1 - z) ^ 2 + (1 + z) ^ 2 / (1 - z)
        ≤ (4 + (1 + z) ^ 2) / (1 - z) ^ 2 := by
      have e1 : (4 + (1 + z) ^ 2) / (1 - z) ^ 2
          = 4 / (1 - z) ^ 2 + (1 + z) ^ 2 / (1 - z) + z * (1 + z) ^ 2 / (1 - z) ^ 2 := by
        field_simp
        ring
      rw [e1]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hz0 (sq_nonneg _)) (sq_nonneg _))
    have h2 := mul_le_of_le_one_left hB hρ1
    have h3 : 0 ≤ ρ ^ 2 * (((1 + z) ^ 2 + (1 - z) ^ 2) / 4) := by positivity
    rw [show 8 * e ^ 4 / (1 - z) ^ 2 = 2 * e ^ 4 * (4 / (1 - z) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
