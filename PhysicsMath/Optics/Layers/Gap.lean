module

public import PhysicsMath.Optics.Layers.Crystal

/-!
# The gaps of a one-dimensional crystal

Around the frequency at which both layers of the period are a quarter wave thick there is a gap,
in which the transmission through `N` periods decreases exponentially with `N`.

## Physical assumptions
Those of `Reflection.lean`; for the transmission both half spaces carry propagating waves.

## Main results
- `eventually_not_boundedCrystalWave`: **there is a gap** around the frequency at which
  `φ₁ = φ₂ = π/2`, whenever `Y₁ ≠ Y₂`
- `exists_norm_transmission_le_geometric`: in a gap, `|t_N| ≤ C ρ^N` with `ρ < 1`

## References
- M. Born, E. Wolf, *Principles of Optics*
- E. Yablonovitch, *Inhibited Spontaneous Emission in Solid-State Physics and Electronics*,
  Phys. Rev. Lett. 58, 2059 (1987)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.Optics.Interfaces Filter
open scoped Matrix Topology ComplexConjugate

namespace PhysicsMath.Optics.Layers

variable {ω q : ℝ}

/-- A propagating wave has `p = √(εμω² - q²)`. -/
private theorem p_eq_sqrt {R : Region ω q} (hR : R.Propagating) :
    R.p = (√(R.M.ε * R.M.μ * ω ^ 2 - q ^ 2) : ℝ) := by
  have h := R.dispersion
  rw [hR.p_eq] at h
  have h' : q ^ 2 + R.p.re ^ 2 = R.M.ε * R.M.μ * ω ^ 2 := by exact_mod_cast h
  rw [← h', add_sub_cancel_left, Real.sqrt_sq hR.re_pos.le]
  exact hR.p_eq

/-- **A gap opens around the frequency of the quarter-wave condition**: if at the frequency `ω₀`
both layers have `p d = π/2` and their admittances differ, then at all frequencies near `ω₀` the
periodic structure with these materials and thicknesses has no bounded wave. -/
theorem eventually_not_boundedCrystalWave {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (σ : Polarization)
    (K₁ K₂ : Layer ω₀ q) (hK₁ : K₁.toRegion.Propagating) (hK₂ : K₂.toRegion.Propagating)
    (h₁ : K₁.p * K₁.d = (Real.pi / 2 : ℝ)) (h₂ : K₂.p * K₂.d = (Real.pi / 2 : ℝ))
    (hY : admittance σ K₁.toRegion ≠ admittance σ K₂.toRegion) :
    ∀ᶠ ω in 𝓝 ω₀, ∀ L₁ L₂ : Layer ω q, L₁.M = K₁.M → L₂.M = K₂.M → L₁.d = K₁.d → L₂.d = K₂.d →
      L₁.toRegion.Propagating → L₂.toRegion.Propagating → ¬HasBoundedCrystalWave σ L₁ L₂ := by
  -- `Δ` as a function of the frequency
  set P : Medium → ℝ → ℝ := fun M w => √(M.ε * M.μ * w ^ 2 - q ^ 2) with hP
  set κ : Medium → ℝ := fun M => match σ with
    | .s => M.μ
    | .p => M.ε with hκ
  set Y : Medium → ℝ → ℝ := fun M w => P M w / (w * κ M) with hYdef
  set G : ℝ → ℝ := fun w => Real.cos (P K₁.M w * K₁.d) * Real.cos (P K₂.M w * K₂.d)
    - (Y K₁.M w / Y K₂.M w + Y K₂.M w / Y K₁.M w) / 2
      * (Real.sin (P K₁.M w * K₁.d) * Real.sin (P K₂.M w * K₂.d)) with hG
  have hκp : ∀ M : Medium, 0 < κ M := by
    intro M
    cases σ
    · exact M.μ_pos
    · exact M.ε_pos
  have hκ0 : ∀ M : Medium, κ M ≠ 0 := fun M => (hκp M).ne'
  have hadm : ∀ {w : ℝ} (R : Region w q), R.Propagating → admittance σ R = (Y R.M w : ℝ) := by
    intro w R hR
    cases σ
    all_goals
      simp only [admittance, hYdef, hκ, hP, ofReal_div, ofReal_mul]
      rw [← p_eq_sqrt hR]
  have hΔ : ∀ {w : ℝ}, w ≠ 0 → ∀ L₁ L₂ : Layer w q, L₁.M = K₁.M → L₂.M = K₂.M → L₁.d = K₁.d →
      L₂.d = K₂.d → L₁.toRegion.Propagating → L₂.toRegion.Propagating →
      halfTrace σ L₁ L₂ = (G w : ℝ) := by
    intro w hw L₁ L₂ m1 m2 d1 d2 r1 r2
    have p1 : L₁.p = (P K₁.M w : ℝ) := by rw [p_eq_sqrt r1, ← m1]
    have p2 : L₂.p = (P K₂.M w : ℝ) := by rw [p_eq_sqrt r2, ← m2]
    rw [halfTrace_eq hw, hadm _ r1, hadm _ r2, p1, p2, m1, m2, d1, d2, hG]
    push_cast
    ring
  -- its value at `ω₀`
  have hP0 : ∀ (K : Layer ω₀ q), K.toRegion.Propagating → 0 < P K.M ω₀ := by
    intro K hK
    have h := p_eq_sqrt hK
    have := hK.re_pos
    rw [h, ofReal_re] at this
    exact this
  have hY0 : ∀ (K : Layer ω₀ q), K.toRegion.Propagating → Y K.M ω₀ ≠ 0 := fun K hK =>
    div_ne_zero (hP0 K hK).ne' (mul_ne_zero hω₀ (hκ0 _))
  have hφ : ∀ (K : Layer ω₀ q), K.toRegion.Propagating → K.p * K.d = (Real.pi / 2 : ℝ) →
      P K.M ω₀ * K.d = Real.pi / 2 := by
    intro K hK hd
    rw [p_eq_sqrt hK, ← ofReal_mul, ofReal_inj] at hd
    exact hd
  have hG0 : 1 < |G ω₀| := by
    set x := Y K₁.M ω₀ / Y K₂.M ω₀ with hx
    have hx0 : 0 < x := by
      have e : x = P K₁.M ω₀ * κ K₂.M / (P K₂.M ω₀ * κ K₁.M) := by
        rw [hx, hYdef]
        have := (hP0 K₂ hK₂).ne'
        have := hκ0 K₁.M
        have := hκ0 K₂.M
        field_simp
      rw [e]
      exact div_pos (mul_pos (hP0 K₁ hK₁) (hκp _)) (mul_pos (hP0 K₂ hK₂) (hκp _))
    have hx1 : x ≠ 1 := by
      intro h
      apply hY
      rw [hadm _ hK₁, hadm _ hK₂, ofReal_inj]
      exact (div_eq_one_iff_eq (hY0 K₂ hK₂)).1 h
    have e : G ω₀ = -((x + x⁻¹) / 2) := by
      simp only [hG, hφ K₁ hK₁ h₁, hφ K₂ hK₂ h₂, Real.cos_pi_div_two, Real.sin_pi_div_two, hx,
        inv_div]
      ring
    have h2 : 2 < x + x⁻¹ := by
      have e : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by
        field_simp
        ring
      have := div_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hx1)) hx0
      linarith
    rw [e, abs_neg, abs_of_pos (by linarith)]
    linarith
  -- continuity
  have hc : ContinuousAt G ω₀ := by
    have hPc : ∀ M, ContinuousAt (P M) ω₀ := fun M => by
      simp only [hP]
      fun_prop
    have hYc : ∀ M, ContinuousAt (Y M) ω₀ := fun M =>
      (hPc M).div (continuousAt_id.mul continuousAt_const) (mul_ne_zero hω₀ (hκ0 M))
    have h1 := (hPc K₁.M).mul_const K₁.d
    have h2 := (hPc K₂.M).mul_const K₂.d
    have hcos : ∀ {f : ℝ → ℝ}, ContinuousAt f ω₀ → ContinuousAt (fun w => Real.cos (f w)) ω₀ :=
      fun hf => Real.continuous_cos.continuousAt.comp hf
    have hsin : ∀ {f : ℝ → ℝ}, ContinuousAt f ω₀ → ContinuousAt (fun w => Real.sin (f w)) ω₀ :=
      fun hf => Real.continuous_sin.continuousAt.comp hf
    exact ((hcos h1).mul (hcos h2)).sub (((((hYc K₁.M).div (hYc K₂.M) (hY0 K₂ hK₂)).add
      ((hYc K₂.M).div (hYc K₁.M) (hY0 K₁ hK₁))).div_const 2).mul ((hsin h1).mul (hsin h2)))
  filter_upwards [hc.abs.eventually_const_lt hG0, eventually_ne_nhds hω₀]
    with w hw hw0 L₁ L₂ m1 m2 d1 d2 r1 r2 hb
  rw [exists_boundedCrystalWave_iff hw0, hΔ hw0 L₁ L₂ m1 m2 d1 d2 r1 r2, ofReal_re] at hb
  exact absurd hb (not_le.2 hw)

/-- **The transmission through `N` periods decreases exponentially** in a gap. -/
theorem exists_norm_transmission_le_geometric (hω : 0 < ω) (σ : Polarization)
    {L₁ L₂ : Layer ω q} {R S : Region ω q} (hR : R.Propagating) (hS : S.Propagating)
    (hgap : 1 < |(halfTrace σ L₁ L₂).re|) :
    ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ N : ℕ, ‖transmissionAmplitude σ (periodic [L₁, L₂] N) R S‖ ≤ C * ρ ^ N := by
  obtain ⟨y0, hy0, e0⟩ := admittance_propagating hω σ hR
  obtain ⟨ys, hys, es⟩ := admittance_propagating hω σ hS
  set M := stackMatrix σ [L₁, L₂] with hM
  have hl : IsLossless M := isLossless_stackMatrix hω.ne' σ [L₁, L₂]
  have h2 : 2 < |2 * (halfTrace σ L₁ L₂).re| := by
    rw [abs_mul, abs_two]
    linarith
  have htr : M.trace = (2 * (halfTrace σ L₁ L₂).re : ℝ) := trace_eq_halfTrace hω.ne' σ L₁ L₂
  obtain ⟨l, hl1, hs⟩ := exists_eigenvalues_of_two_lt htr h2
  have hlc : (l : ℂ) ≠ 0 := by
    refine ofReal_ne_zero.2 fun h => ?_
    rw [h, abs_zero] at hl1
    linarith
  have hln : ‖(l : ℂ)‖ = |l| := by rw [norm_real, Real.norm_eq_abs]
  -- the denominator as a linear function of the matrix
  set F : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    (y0 : ℂ) • (Matrix.entryLinearMap ℂ ℂ 0 0 + (ys : ℂ) • Matrix.entryLinearMap ℂ ℂ 0 1)
      + (Matrix.entryLinearMap ℂ ℂ 1 0 + (ys : ℂ) • Matrix.entryLinearMap ℂ ℂ 1 1) with hF
  have hFA : ∀ A, F A = y0 * (A 0 0 + A 0 1 * ys) + (A 1 0 + A 1 1 * ys) := by
    intro A
    simp only [hF, LinearMap.add_apply, LinearMap.smul_apply, Matrix.entryLinearMap_apply,
      smul_eq_mul]
    ring
  have hFD : ∀ N, denominator σ (periodic [L₁, L₂] N) R S = F (M ^ N) := fun N => by
    rw [hFA]
    simp only [denominator, inputU, inputV, stackMatrix_periodic, e0, es, hM]
  have hFM : F (M - (l : ℂ)⁻¹ • 1) ≠ 0 := by
    have h1 : F 1 = y0 + ys := by simp [hFA]
    rw [map_sub, map_smul, h1, smul_eq_mul, sub_ne_zero, hFA]
    exact hl.input_ne_inv_mul hl1 hs.symm hy0 hys
  obtain ⟨c, hc, hcF⟩ := exists_mul_pow_le_norm_apply_pow hl.det_eq_one hs
    (mul_inv_cancel₀ hlc) (hln ▸ hl1) F hFM
    fun N => hFD N ▸ denominator_ne_zero hω σ _ hR hS
  have hl' : 0 < |l| := one_pos.trans hl1
  refine ⟨2 * y0 / c, |l|⁻¹, inv_nonneg.2 hl'.le, inv_lt_one_of_one_lt₀ hl1, fun N => ?_⟩
  have h1 : c * |l| ^ N ≤ ‖denominator σ (periodic [L₁, L₂] N) R S‖ := by
    rw [hFD, ← hln]
    exact hcF N
  have h2 : ‖(2 : ℂ) * y0‖ = 2 * y0 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hy0.le, RCLike.norm_ofNat]
  rw [transmissionAmplitude, norm_div, e0, h2]
  refine (div_le_div_of_nonneg_left (mul_nonneg zero_le_two hy0.le)
    (mul_pos hc (pow_pos hl' N)) h1).trans_eq ?_
  rw [inv_pow]
  field_simp

end PhysicsMath.Optics.Layers
