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

/-- `A sin δ` and `k A cos δ` as continuous functions of `k`. -/
private noncomputable def sc (k : ℝ) : ℝ :=
  P.u (k ^ 2) P.range * cos (k * P.range)
    - P.du (k ^ 2) P.range * (P.range * sinc (k * P.range))

private noncomputable def cc (k : ℝ) : ℝ :=
  P.u (k ^ 2) P.range * (k * sin (k * P.range)) + P.du (k ^ 2) P.range * cos (k * P.range)

private theorem continuous_sc : Continuous P.sc := by
  have h1 := P.continuous_u_range (continuous_pow 2)
  have h2 := P.continuous_du_range (continuous_pow 2)
  unfold sc
  fun_prop

private theorem continuous_cc : Continuous P.cc := by
  have h1 := P.continuous_u_range (continuous_pow 2)
  have h2 := P.continuous_du_range (continuous_pow 2)
  unfold cc
  fun_prop

private theorem sc_cc_eq {k : ℝ} (hk : k ≠ 0) :
    P.sc k = P.sinCoeff k ∧ P.cc k = k * P.cosCoeff k := by
  have e : P.range * sinc (k * P.range) = sin (k * P.range) / k := by
    rw [sinc_of_ne_zero (mul_ne_zero hk P.range_pos.ne')]
    field_simp [P.range_pos.ne']
  refine ⟨?_, ?_⟩
  · rw [sc, sinCoeff, e]
    ring
  · rw [cc, cosCoeff]
    field_simp

private theorem sc_zero : P.sc 0 = P.u 0 P.range - P.du 0 P.range * P.range := by
  simp [sc]

private theorem cc_zero : P.cc 0 = P.du 0 P.range := by
  simp [cc]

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
  have h1 := (norm_snd_le _).trans (hC (k ^ 2) hk2 P.range P.range_mem_Icc)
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
    have huc := P.continuous_u_range (continuous_pow 2)
    have hsin : Continuous fun k => P.u (k ^ 2) P.range * sin (k * P.range) := by fun_prop
    have := ((hsin.tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).add
      ((P.tendsto_du_div_of_resonance h).mul
        (((show Continuous fun k => cos (k * P.range) by fun_prop).tendsto' 0 1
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
    - P.u (k ^ 2) (P.clamp r) / P.sc k * (P.u 0 (P.clamp r) / P.sc 0)

/-- **The effective range** `r₀ = 2 ∫₀^a (v₀² - u₀²) dr`, with `v₀ = 1 - r/a_s` and the
zero-energy solution normalized to `u₀ = v₀` outside the range. -/
noncomputable def effectiveRange (a : ℝ) : ℝ :=
  2 * ∫ r in (0 : ℝ)..P.range,
    ((1 - r / a) ^ 2 - (P.u 0 r / (P.u 0 P.range - P.du 0 P.range * P.range)) ^ 2)

variable {P}

/-- The integral of a free wave against the free wave `1 - r/a` of zero energy. -/
private theorem integral_freeWave_mul_line {k a : ℝ} (c R : ℝ) :
    k ^ 2 * ∫ r in (0 : ℝ)..R, (cos (k * r) + c * sin (k * r)) * (1 - r / a)
      = ((cos (k * R) + c * sin (k * R)) * -(1 / a)
          - (-(k * sin (k * R)) + c * (k * cos (k * R))) * (1 - R / a))
        - (-(1 / a) - c * k) := by
  rw [← intervalIntegral.integral_const_mul]
  have d : ∀ r, HasDerivAt (fun r => (cos (k * r) + c * sin (k * r)) * -(1 / a)
        - (-(k * sin (k * r)) + c * (k * cos (k * r))) * (1 - r / a))
      (k ^ 2 * ((cos (k * r) + c * sin (k * r)) * (1 - r / a))) r := by
    intro r
    have i : HasDerivAt (fun r => k * r) k r := by
      simpa using (hasDerivAt_id' r).const_mul k
    have v0 : HasDerivAt (fun r => 1 - r / a) (-(1 / a)) r :=
      ((hasDerivAt_id' r).div_const a).const_sub 1
    refine (((i.cos.add (i.sin.const_mul c)).mul_const (-(1 / a))).sub
      ((((i.sin.const_mul k).neg.add ((i.cos.const_mul k).const_mul c))).mul v0)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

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
  have hv := integral_freeWave_mul_line (k := k) (a := a) (cot δ) P.range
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

private theorem continuousOn_integral_betheIntegrand (a : ℝ) :
    ContinuousOn (fun k => ∫ r in (0 : ℝ)..P.range, P.betheIntegrand a k r)
      {k | P.sc k ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine P.continuous_integral_of_clamp
    (F := fun (k : {k | P.sc k ≠ 0}) r => P.betheIntegrand a k r) ?_
  have hk : Continuous fun p : {k | P.sc k ≠ 0} × ℝ => (p.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  have hr : Continuous fun p : {k | P.sc k ≠ 0} × ℝ => P.clamp p.2 :=
    P.continuous_clamp.comp continuous_snd
  have huc := P.continuous_u_clamp (hk.pow 2)
    (hr : Continuous fun p : {k | P.sc k ≠ 0} × ℝ => P.clamp p.2)
  have hu0 := P.continuous_u_clamp (continuous_const (y := (0 : ℝ))) hr
  have hsc : Continuous fun p : {k | P.sc k ≠ 0} × ℝ => P.sc p.1 := P.continuous_sc.comp hk
  have hcc : Continuous fun p : {k | P.sc k ≠ 0} × ℝ => P.cc p.1 := P.continuous_cc.comp hk
  have hsn : ∀ p : {k | P.sc k ≠ 0} × ℝ, P.sc p.1 ≠ 0 := fun p => p.1.2
  have hcos : Continuous fun p : {k | P.sc k ≠ 0} × ℝ => cos (p.1 * P.clamp p.2) := by fun_prop
  have hsinc : Continuous fun p : {k | P.sc k ≠ 0} × ℝ =>
      P.clamp p.2 * sinc (p.1 * P.clamp p.2) := by fun_prop
  exact ((hcos.add ((hcc.div hsc hsn).mul hsinc)).mul
    (continuous_const.sub (hr.div_const a))).sub ((huc.div hsc hsn).mul (hu0.div_const _))

private theorem integral_betheIntegrand_zero {a : ℝ} (h : P.IsScatteringLength a)
    (ha : a ≠ 0) :
    (∫ r in (0 : ℝ)..P.range, P.betheIntegrand a 0 r) = P.effectiveRange a / 2 := by
  obtain ⟨hc, hs0⟩ := P.sc_zero_of_isScatteringLength h
  rw [effectiveRange, mul_div_cancel_left₀ _ two_ne_zero]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le P.range_pos.le] at hr
  have e : P.cc 0 / P.sc 0 = -(1 / a) := by
    rw [cc_zero, hs0]
    field_simp
  simp only [betheIntegrand, zero_mul, cos_zero, sinc_zero, mul_one, e]
  rw [P.clamp_of_mem hr, sc_zero]
  ring

/-- Where `A sin δ ≠ 0`, Bethe's formula in terms of the continuous integrand. -/
private theorem mul_cot_eq_integral_betheIntegrand {a k δ : ℝ} (h : P.IsScatteringLength a)
    (ha : a ≠ 0) (hk : 0 < k) (hδ : P.IsPhaseShift k δ) (hsc : P.sc k ≠ 0) :
    k * cot δ = -(1 / a) + k ^ 2 * ∫ r in (0 : ℝ)..P.range, P.betheIntegrand a k r := by
  have es := (P.sc_cc_eq hk.ne').1
  have hsin : sin δ ≠ 0 := fun h0 => by
    have e := (P.sin_sq_eq hk hδ).1
    rw [h0, zero_pow two_ne_zero] at e
    have hpos : 0 < P.sc k ^ 2 := pow_two_pos_of_ne_zero hsc
    exact (div_pos hpos (add_pos_of_pos_of_nonneg hpos (sq_nonneg _))).ne e
  rw [bethe_formula h ha hk hδ hsin]
  congr 2
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le P.range_pos.le] at hr
  have e : P.cc k / P.sc k * (r * sinc (k * r)) = cot δ * sin (k * r) := by
    rw [((P.sin_sq_eq hk hδ).2.2 hsin).2, es]
    by_cases hr0 : r = 0
    · simp [hr0]
    rw [sinc_of_ne_zero (mul_ne_zero hk.ne' hr0)]
    field_simp
  simp only [betheIntegrand, e]
  rw [P.clamp_of_mem hr, sc_zero, es]

/-- **The effective range expansion**: `k cot δ = -1/a_s + r₀ k²/2 + o(k²)`. -/
theorem tendsto_effectiveRange {a : ℝ} (h : P.IsScatteringLength a) (ha : a ≠ 0) {δ : ℝ → ℝ}
    (hδ : ∀ k > 0, P.IsPhaseShift k (δ k)) :
    Tendsto (fun k => (k * cot (δ k) - (-(1 / a) + P.effectiveRange a / 2 * k ^ 2)) / k ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hc, hs0⟩ := P.sc_zero_of_isScatteringLength h
  have hsc0 : P.sc 0 ≠ 0 := by
    rw [hs0]
    exact neg_ne_zero.2 (mul_ne_zero hc ha)
  have hmem : {k | P.sc k ≠ 0} ∈ 𝓝 (0 : ℝ) := P.continuous_sc.continuousAt.eventually_ne hsc0
  have hlim : Tendsto (fun k => (∫ r in (0 : ℝ)..P.range, P.betheIntegrand a k r)
      - P.effectiveRange a / 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((P.continuousOn_integral_betheIntegrand a).continuousAt hmem).tendsto
    rw [P.integral_betheIntegrand_zero h ha] at this
    simpa using (this.mono_left nhdsWithin_le_nhds).sub_const (P.effectiveRange a / 2)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with k (hk : 0 < k) hkb
  rw [mul_cot_eq_integral_betheIntegrand h ha hk (hδ k hk) hkb]
  field_simp
  ring

end ShortRangePotential

end PhysicsMath.QuantumMechanics.PotentialScattering
