module

public import PhysicsMath.QuantumMechanics.PotentialScattering.ScatteringLength

/-!
# Low energies: Bethe's formula for the effective range

For `k → 0` the phase shift is governed by the scattering length `a_s`. With
`v_k = cos kr + cot δ sin kr`, `v₀ = 1 - r/a_s` and the regular solutions normalized so that
`u = v` outside the range, Bethe's formula

`k cot δ = -1/a_s + k² ∫₀^a (v_k v₀ - u_k u₀) dr`

is exact, and gives `k cot δ = -1/a_s + r₀ k²/2 + o(k²)` with the **effective range**
`r₀ = 2 ∫₀^a (v₀² - u₀²) dr`.

## Physical assumptions
Those of `RegularSolution.lean`.

## Main definitions
- `ShortRangePotential.effectiveRange P a_s`
- `sWaveCrossSection k δ`: `4π sin²δ/k²`

## Main results
- `bethe_formula`, `tendsto_effectiveRange`
- `tendsto_sWaveCrossSection`: the cross section tends to `4π a_s²`
- `tendsto_sWaveCrossSection_resonance`: at a zero-energy resonance it is `4π/k²` in leading order

## Not covered
The higher terms of the effective range expansion, and the expansion for `a_s = 0`.

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §133
- H. A. Bethe, *Theory of the Effective Range in Nuclear Scattering*, Phys. Rev. **76**, 38 (1949)
-/

@[expose] public section

open Set Real MeasureTheory Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics

/-- The **cross section of the s-wave** `4π sin²δ/k²`. -/
noncomputable def sWaveCrossSection (k δ : ℝ) : ℝ := 4 * π * sin δ ^ 2 / k ^ 2

namespace ShortRangePotential

variable (P : ShortRangePotential)

/-- The regular solution inside the range as a continuous function of the wave number and the
radius. -/
private noncomputable def uc (k r : ℝ) : ℝ := P.u (k ^ 2) (max 0 (min r P.range))

private noncomputable def duc (k r : ℝ) : ℝ := P.du (k ^ 2) (max 0 (min r P.range))

private theorem continuous_uc_duc :
    Continuous fun p : ℝ × ℝ => (P.uc p.1 p.2, P.duc p.1 p.2) := by
  refine P.continuousOn_u_du.comp_continuous
    (f := fun p : ℝ × ℝ => (p.1 ^ 2, max 0 (min p.2 P.range))) (by fun_prop) fun p => ?_
  exact ⟨mem_univ _, le_max_left _ _, max_le P.range_pos.le (min_le_right _ _)⟩

private theorem uc_of_mem {k r : ℝ} (hr : r ∈ Icc 0 P.range) : P.uc k r = P.u (k ^ 2) r := by
  rw [uc, min_eq_left hr.2, max_eq_right hr.1]

/-- `A sin δ` and `k A cos δ` as continuous functions of `k`. -/
private noncomputable def sc (k : ℝ) : ℝ :=
  P.uc k P.range * cos (k * P.range) - P.duc k P.range * (P.range * sinc (k * P.range))

private noncomputable def cc (k : ℝ) : ℝ :=
  P.uc k P.range * (k * sin (k * P.range)) + P.duc k P.range * cos (k * P.range)

private theorem continuous_sc : Continuous P.sc := by
  have h := P.continuous_uc_duc.comp (f := fun k : ℝ => (k, P.range)) (by fun_prop)
  have h1 : Continuous fun k => P.uc k P.range := h.fst
  have h2 : Continuous fun k => P.duc k P.range := h.snd
  unfold sc
  fun_prop

private theorem continuous_cc : Continuous P.cc := by
  have h := P.continuous_uc_duc.comp (f := fun k : ℝ => (k, P.range)) (by fun_prop)
  have h1 : Continuous fun k => P.uc k P.range := h.fst
  have h2 : Continuous fun k => P.duc k P.range := h.snd
  unfold cc
  fun_prop

private theorem range_mem : P.range ∈ Icc 0 P.range := ⟨P.range_pos.le, le_rfl⟩

private theorem sc_cc_eq {k : ℝ} (hk : k ≠ 0) :
    P.sc k = P.sinCoeff k ∧ P.cc k = k * P.cosCoeff k := by
  have e1 := P.uc_of_mem (k := k) P.range_mem
  have e2 : P.duc k P.range = P.du (k ^ 2) P.range := by
    rw [duc, min_self, max_eq_right P.range_pos.le]
  have e3 : P.range * sinc (k * P.range) = sin (k * P.range) / k := by
    rw [sinc_of_ne_zero (mul_ne_zero hk P.range_pos.ne')]
    field_simp [P.range_pos.ne']
  refine ⟨?_, ?_⟩
  · rw [sc, sinCoeff, e1, e2, e3]
    ring
  · rw [cc, cosCoeff, e1, e2]
    field_simp

private theorem sc_zero : P.sc 0 = P.u 0 P.range - P.du 0 P.range * P.range := by
  simp [sc, uc, duc, P.range_pos.le]

private theorem cc_zero : P.cc 0 = P.du 0 P.range := by
  simp [cc, duc, P.range_pos.le]

private theorem sc_zero_of_isScatteringLength {a : ℝ} (h : P.IsScatteringLength a) :
    P.du 0 P.range ≠ 0 ∧ P.sc 0 = -(P.du 0 P.range * a) := by
  obtain ⟨hc, ha⟩ := (P.isScatteringLength_iff).1 h
  refine ⟨hc, ?_⟩
  rw [sc_zero, ha]
  field_simp
  ring

/-- The square of the sine of the phase shift in terms of the values at the edge. -/
private theorem sin_sq_eq {k δ : ℝ} (hk : 0 < k) (h : P.IsPhaseShift k δ) :
    sin δ ^ 2 = P.sc k ^ 2 / (P.sc k ^ 2 + (P.cc k / k) ^ 2) ∧ P.sc k = P.sinCoeff k
      ∧ (sin δ ≠ 0 → P.sinCoeff k ≠ 0 ∧ cot δ = P.cc k / k / P.sinCoeff k) := by
  obtain ⟨A, hA, hs, hc⟩ := (P.isPhaseShift_iff hk).1 h
  obtain ⟨es, ec⟩ := P.sc_cc_eq hk.ne'
  have ec' : P.cc k / k = P.cosCoeff k := by rw [ec, mul_div_cancel_left₀ _ hk.ne']
  refine ⟨?_, es, fun hsin => ?_⟩
  · have e : (A * sin δ) ^ 2 + (A * cos δ) ^ 2 = A ^ 2 := by
      linear_combination A ^ 2 * sin_sq_add_cos_sq δ
    rw [es, ec', hs, hc, e]
    field_simp
  · refine ⟨hs ▸ mul_ne_zero hA.ne' hsin, ?_⟩
    rw [ec', hs, hc, cot_eq_cos_div_sin]
    field_simp

/-! ### The cross section at low energies -/

/-- **At low energies the cross section is `4π a²`** with the scattering length `a`. -/
theorem tendsto_sWaveCrossSection {a : ℝ} (h : P.IsScatteringLength a) {δ : ℝ → ℝ}
    (hδ : ∀ k > 0, P.IsPhaseShift k (δ k)) :
    Tendsto (fun k => sWaveCrossSection k (δ k)) (𝓝[>] 0) (𝓝 (4 * π * a ^ 2)) := by
  obtain ⟨hc, hs⟩ := P.sc_zero_of_isScatteringLength h
  have hden : (0 * P.sc 0) ^ 2 + P.cc 0 ^ 2 ≠ 0 := by
    rw [zero_mul, zero_pow two_ne_zero, zero_add, cc_zero]
    exact pow_ne_zero 2 hc
  have hlim : Tendsto (fun k => 4 * π * (P.sc k ^ 2 / ((k * P.sc k) ^ 2 + P.cc k ^ 2)))
      (𝓝 0) (𝓝 (4 * π * (P.sc 0 ^ 2 / ((0 * P.sc 0) ^ 2 + P.cc 0 ^ 2)))) :=
    (((P.continuous_sc.tendsto 0).pow 2).div (((tendsto_id.mul (P.continuous_sc.tendsto 0)).pow
      2).add ((P.continuous_cc.tendsto 0).pow 2)) hden).const_mul _
  have val : P.sc 0 ^ 2 / ((0 * P.sc 0) ^ 2 + P.cc 0 ^ 2) = a ^ 2 := by
    rw [zero_mul, zero_pow two_ne_zero, zero_add, cc_zero, hs]
    field_simp
  rw [val] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
  have key : (k * P.sc k) ^ 2 + P.cc k ^ 2 = k ^ 2 * (P.sc k ^ 2 + (P.cc k / k) ^ 2) := by
    field_simp
  rw [sWaveCrossSection, (P.sin_sq_eq hk (hδ k hk)).1, key]
  field_simp

/-- At a zero-energy resonance the slope at the edge is small against the wave number. -/
theorem tendsto_du_div_of_resonance (h : P.IsZeroEnergyResonance) :
    Tendsto (fun k => P.du (k ^ 2) P.range / k) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := P.exists_norm_u_sub_le 0
  refine squeeze_zero_norm' (a := fun k => |C| * k) ?_
    (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left
      nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with k hk
  have hk2 : |k ^ 2 - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg (sq_nonneg k)]
    exact pow_le_one₀ hk.1.le hk.2.le
  have h1 := (norm_snd_le _).trans (hC (k ^ 2) hk2 P.range ⟨P.range_pos.le, le_rfl⟩)
  rw [show P.du 0 P.range = 0 from h, sub_zero, sub_zero, abs_of_nonneg (sq_nonneg k),
    Real.norm_eq_abs] at h1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hk.1, div_le_iff₀ hk.1]
  calc |P.du (k ^ 2) P.range| ≤ C * k ^ 2 := h1
    _ ≤ |C| * k ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg k)
    _ = |C| * k * k := by ring

/-- **The unitary limit**: at a zero-energy resonance the cross section is `4π/k²` in leading
order. -/
theorem tendsto_sWaveCrossSection_resonance (h : P.IsZeroEnergyResonance) {δ : ℝ → ℝ}
    (hδ : ∀ k > 0, P.IsPhaseShift k (δ k)) :
    Tendsto (fun k => sWaveCrossSection k (δ k) / (4 * π / k ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hsc0 : P.sc 0 ≠ 0 := by
    rw [sc_zero, h, zero_mul, sub_zero]
    exact (P.u_du_ne_zero 0 P.range).resolve_right (not_not.2 h)
  have hq : Tendsto (fun k => P.cc k / k) (𝓝[>] 0) (𝓝 0) := by
    have hdu : Tendsto (fun k => P.duc k P.range / k) (𝓝[>] 0) (𝓝 0) := by
      refine (P.tendsto_du_div_of_resonance h).congr fun k => ?_
      rw [duc, min_self, max_eq_right P.range_pos.le]
    have h1 := P.continuous_uc_duc.comp (f := fun k : ℝ => (k, P.range)) (by fun_prop)
    have huc : Continuous fun k => P.uc k P.range := h1.fst
    have hsin : Continuous fun k => P.uc k P.range * sin (k * P.range) := by fun_prop
    have := ((hsin.tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).add
      (hdu.mul (((show Continuous fun k => cos (k * P.range) by fun_prop).tendsto' 0 1
        (by simp)).mono_left nhdsWithin_le_nhds))
    rw [zero_mul, add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    rw [cc]
    field_simp
  have hlim := (((P.continuous_sc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).pow
    2).div ((((P.continuous_sc.tendsto 0).mono_left nhdsWithin_le_nhds).pow 2).add (hq.pow 2))
    (by simpa using hsc0)
  rw [zero_pow two_ne_zero, add_zero, div_self (pow_ne_zero 2 hsc0)] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
  rw [Pi.div_apply, ← (P.sin_sq_eq hk (hδ k hk)).1, sWaveCrossSection]
  field_simp

/-! ### Bethe's formula -/

/-- The integrand `v_k v₀ - u_k u₀` of Bethe's formula, continuous in `k`. -/
private noncomputable def betheIntegrand (a k r : ℝ) : ℝ :=
  (cos (k * r) + P.cc k / P.sc k * (r * sinc (k * r))) * (1 - r / a)
    - P.uc k r / P.sc k * (P.uc 0 r / P.sc 0)

/-- **The effective range** `r₀ = 2 ∫₀^a (v₀² - u₀²) dr`, with `v₀ = 1 - r/a_s` and the
zero-energy solution normalized to `u₀ = v₀` outside the range. -/
noncomputable def effectiveRange (a : ℝ) : ℝ :=
  2 * ∫ r in (0 : ℝ)..P.range,
    ((1 - r / a) ^ 2 - (P.u 0 r / (P.u 0 P.range - P.du 0 P.range * P.range)) ^ 2)

variable {P}

/-- At zero energy the normalized solution is `1 - r/a` outside the range. -/
theorem u_zero_div_eq {a r : ℝ} (h : P.IsScatteringLength a) (ha : a ≠ 0) (hr : P.range ≤ r) :
    P.u 0 r / (P.u 0 P.range - P.du 0 P.range * P.range) = 1 - r / a := by
  obtain ⟨hc, hs⟩ := P.sc_zero_of_isScatteringLength h
  obtain ⟨-, e⟩ := (P.isScatteringLength_iff).1 h
  have eu : P.u 0 P.range = P.du 0 P.range * (P.range - a) := by
    rw [e]
    field_simp
    ring
  rw [← sc_zero, hs, (P.u_zero_outside hr).1, eu]
  field_simp
  ring

/-- **Bethe's formula**, exact at every energy with `sin δ ≠ 0`:
`k cot δ = -1/a_s + k² ∫₀^a (v_k v₀ - u_k u₀) dr`, where `u_k = u/(A sin δ)` is the regular
solution that equals `v_k = cos kr + cot δ sin kr` outside the range. -/
theorem bethe_formula {a k δ : ℝ} (h : P.IsScatteringLength a) (ha : a ≠ 0) (hk : 0 < k)
    (hδ : P.IsPhaseShift k δ) (hsin : sin δ ≠ 0) :
    k * cot δ = -(1 / a) + k ^ 2 * ∫ r in (0 : ℝ)..P.range,
      ((cos (k * r) + cot δ * sin (k * r)) * (1 - r / a)
        - P.u (k ^ 2) r / P.sinCoeff k
          * (P.u 0 r / (P.u 0 P.range - P.du 0 P.range * P.range))) := by
  obtain ⟨-, es, hcot⟩ := P.sin_sq_eq hk hδ
  obtain ⟨hS, ec⟩ := hcot hsin
  have eC : P.cc k / k = P.cosCoeff k := by
    rw [(P.sc_cc_eq hk.ne').2, mul_div_cancel_left₀ _ hk.ne']
  rw [eC] at ec
  obtain ⟨hc, hs0⟩ := P.sc_zero_of_isScatteringLength h
  obtain ⟨-, ea⟩ := (P.isScatteringLength_iff).1 h
  set S0 := P.u 0 P.range - P.du 0 P.range * P.range with hS0
  have eS0 : S0 = -(P.du 0 P.range * a) := by rw [hS0, ← sc_zero, hs0]
  have hS00 : S0 ≠ 0 := by
    rw [eS0]
    exact neg_ne_zero.2 (mul_ne_zero hc ha)
  have eu0 : P.u 0 P.range = P.du 0 P.range * (P.range - a) := by
    rw [ea]
    field_simp
    ring
  -- the integral of the two solutions
  have hu : k ^ 2 * ∫ r in (0 : ℝ)..P.range, P.u (k ^ 2) r / P.sinCoeff k * (P.u 0 r / S0)
      = (P.u (k ^ 2) P.range * P.du 0 P.range - P.du (k ^ 2) P.range * P.u 0 P.range)
        / (P.sinCoeff k * S0) := by
    have w := P.integral_mul_u_u P (k ^ 2) 0 P.range_pos.le
    simp only [sub_zero, sub_sub_cancel] at w
    rw [intervalIntegral.integral_const_mul] at w
    rw [← w]
    have : ∀ r, P.u (k ^ 2) r / P.sinCoeff k * (P.u 0 r / S0)
        = P.u (k ^ 2) r * P.u 0 r / (P.sinCoeff k * S0) := fun r => by
      rw [div_mul_div_comm]
    simp only [this, intervalIntegral.integral_div]
    ring
  -- the integral of the two free waves
  have hv : k ^ 2 * ∫ r in (0 : ℝ)..P.range,
        (cos (k * r) + cot δ * sin (k * r)) * (1 - r / a)
      = ((cos (k * P.range) + cot δ * sin (k * P.range)) * -(1 / a)
          - (-(k * sin (k * P.range)) + cot δ * (k * cos (k * P.range))) * (1 - P.range / a))
        - (-(1 / a) - cot δ * k) := by
    rw [← intervalIntegral.integral_const_mul]
    have d : ∀ r, HasDerivAt (fun r => (cos (k * r) + cot δ * sin (k * r)) * -(1 / a)
          - (-(k * sin (k * r)) + cot δ * (k * cos (k * r))) * (1 - r / a))
        (k ^ 2 * ((cos (k * r) + cot δ * sin (k * r)) * (1 - r / a))) r := by
      intro r
      have i : HasDerivAt (fun r => k * r) k r := by
        simpa using (hasDerivAt_id' r).const_mul k
      have v0 : HasDerivAt (fun r => 1 - r / a) (-(1 / a)) r :=
        ((hasDerivAt_id' r).div_const a).const_sub 1
      refine (((i.cos.add (i.sin.const_mul (cot δ))).mul_const (-(1 / a))).sub
        ((((i.sin.const_mul k).neg.add ((i.cos.const_mul k).const_mul (cot δ)))).mul
          v0)).congr_deriv ?_
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have hi1 : IntervalIntegrable
      (fun r => (cos (k * r) + cot δ * sin (k * r)) * (1 - r / a)) volume 0 P.range :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable
      (fun r => P.u (k ^ 2) r / P.sinCoeff k * (P.u 0 r / S0)) volume 0 P.range :=
    (((P.continuous_u _).div_const _).mul ((P.continuous_u _).div_const _)).intervalIntegrable
      _ _
  rw [intervalIntegral.integral_sub hi1 hi2, mul_sub, hv, hu]
  have o := P.u_outside hk.ne' (le_refl P.range)
  rw [o.1, o.2, eu0, eS0, ec]
  field_simp
  ring

/-- **The effective range expansion**: `k cot δ = -1/a_s + r₀ k²/2 + o(k²)`. -/
theorem tendsto_effectiveRange {a : ℝ} (h : P.IsScatteringLength a) (ha : a ≠ 0) {δ : ℝ → ℝ}
    (hδ : ∀ k > 0, P.IsPhaseShift k (δ k)) :
    Tendsto (fun k => (k * cot (δ k) - (-(1 / a) + P.effectiveRange a / 2 * k ^ 2)) / k ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hc, hs0⟩ := P.sc_zero_of_isScatteringLength h
  have hsc0 : P.sc 0 ≠ 0 := by
    rw [hs0]
    exact neg_ne_zero.2 (mul_ne_zero hc ha)
  have hne : ∀ᶠ k in 𝓝 (0 : ℝ), P.sc k ≠ 0 := P.continuous_sc.continuousAt.eventually_ne hsc0
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hne
  -- the integral as a continuous function on a neighbourhood of zero
  have hcont : ContinuousOn (fun k => ∫ r in (0 : ℝ)..P.range, P.betheIntegrand a k r)
      (Metric.ball 0 ρ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (k : Metric.ball (0 : ℝ) ρ) r => P.betheIntegrand a k r) ?_ _ _
    have hk : Continuous fun p : Metric.ball (0 : ℝ) ρ × ℝ => (p.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have h1 := P.continuous_uc_duc.comp
      (f := fun p : Metric.ball (0 : ℝ) ρ × ℝ => ((p.1 : ℝ), p.2)) (hk.prodMk continuous_snd)
    have h2 := P.continuous_uc_duc.comp (f := fun p : Metric.ball (0 : ℝ) ρ × ℝ => ((0 : ℝ), p.2))
      (continuous_const.prodMk continuous_snd)
    have huc : Continuous fun p : Metric.ball (0 : ℝ) ρ × ℝ => P.uc p.1 p.2 := h1.fst
    have hu0 : Continuous fun p : Metric.ball (0 : ℝ) ρ × ℝ => P.uc 0 p.2 := h2.fst
    have hsc : Continuous fun p : Metric.ball (0 : ℝ) ρ × ℝ => P.sc p.1 := P.continuous_sc.comp hk
    have hcc : Continuous fun p : Metric.ball (0 : ℝ) ρ × ℝ => P.cc p.1 := P.continuous_cc.comp hk
    have hsn : ∀ p : Metric.ball (0 : ℝ) ρ × ℝ, P.sc p.1 ≠ 0 := fun p => hball _ p.1.2
    have hcos : Continuous fun p : Metric.ball (0 : ℝ) ρ × ℝ => cos (p.1 * p.2) := by fun_prop
    have hsinc : Continuous fun p : Metric.ball (0 : ℝ) ρ × ℝ => p.2 * sinc (p.1 * p.2) := by
      fun_prop
    exact ((hcos.add ((hcc.div hsc hsn).mul hsinc)).mul
      (continuous_const.sub (continuous_snd.div_const a))).sub
      ((huc.div hsc hsn).mul (hu0.div_const _))
  have h0 : (∫ r in (0 : ℝ)..P.range, P.betheIntegrand a 0 r) = P.effectiveRange a / 2 := by
    rw [effectiveRange, mul_div_cancel_left₀ _ two_ne_zero]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le P.range_pos.le] at hr
    have e : P.cc 0 / P.sc 0 = -(1 / a) := by
      rw [cc_zero, hs0]
      field_simp
    simp only [betheIntegrand, zero_mul, cos_zero, sinc_zero, mul_one, e]
    rw [P.uc_of_mem hr, zero_pow two_ne_zero, sc_zero]
    ring
  have hlim : Tendsto (fun k => (∫ r in (0 : ℝ)..P.range, P.betheIntegrand a k r)
      - P.effectiveRange a / 2) (𝓝[>] 0) (𝓝 0) := by
    have := (hcont.continuousAt (Metric.ball_mem_nhds 0 hρ)).tendsto
    rw [h0] at this
    simpa using (this.mono_left nhdsWithin_le_nhds).sub_const (P.effectiveRange a / 2)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hρ)] with k (hk : 0 < k) hkb
  have es := (P.sc_cc_eq hk.ne').1
  have hsin : sin (δ k) ≠ 0 := fun h0 => by
    have e := (P.sin_sq_eq hk (hδ k hk)).1
    rw [h0, zero_pow two_ne_zero] at e
    have hpos : 0 < P.sc k ^ 2 := pow_two_pos_of_ne_zero (hball k hkb)
    exact (div_pos hpos (add_pos_of_pos_of_nonneg hpos (sq_nonneg _))).ne e
  have key := bethe_formula h ha hk (hδ k hk) hsin
  have eI : (∫ r in (0 : ℝ)..P.range, P.betheIntegrand a k r)
      = ∫ r in (0 : ℝ)..P.range, ((cos (k * r) + cot (δ k) * sin (k * r)) * (1 - r / a)
        - P.u (k ^ 2) r / P.sinCoeff k
          * (P.u 0 r / (P.u 0 P.range - P.du 0 P.range * P.range))) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le P.range_pos.le] at hr
    have e : P.cc k / P.sc k * (r * sinc (k * r)) = cot (δ k) * sin (k * r) := by
      rw [((P.sin_sq_eq hk (hδ k hk)).2.2 hsin).2, es]
      by_cases hr0 : r = 0
      · simp [hr0]
      rw [sinc_of_ne_zero (mul_ne_zero hk.ne' hr0)]
      field_simp
    simp only [betheIntegrand, e]
    rw [P.uc_of_mem hr, P.uc_of_mem hr, zero_pow two_ne_zero, sc_zero, es]
  rw [eI, key]
  field_simp
  ring

end ShortRangePotential

end PhysicsMath.QuantumMechanics.PotentialScattering
