module

public import PhysicsMath.QuantumMechanics.PotentialScattering.ScatteringLength

/-!
# Low energies: Bethe's formula for the effective range, and weakly bound states

For `k → 0` the phase shift is governed by the scattering length `a_s`. With
`v_k = cos kr + cot δ sin kr`, `v₀ = 1 - r/a_s` and the regular solutions normalized so that
`u = v` outside the range, Bethe's formula

`k cot δ = -1/a_s + k² ∫₀^a (v_k v₀ - u_k u₀) dr`

is exact, and gives `k cot δ = -1/a_s + r₀ k²/2 + o(k²)` with the **effective range**
`r₀ = 2 ∫₀^a (v₀² - u₀²) dr`. A bound state `e^{-κr}` obeys a formula of the same kind, so that a
weakly bound state has `κ ≈ 1/a_s`: its energy `-ħ²/(2m a_s²)` does not depend on the shape of
the potential.

## Physical assumptions
Those of `RegularSolution.lean`. A bound state is a regular solution of negative energy that tends
to zero.

## Main definitions
- `ShortRangePotential.effectiveRange P a_s`
- `sWaveCrossSection k δ`: `4π sin²δ/k²`
- `ShortRangePotential.IsBoundState P κ`

## Main results
- `bethe_formula`, `tendsto_effectiveRange`
- `tendsto_sWaveCrossSection`: the cross section tends to `4π a_s²`
- `tendsto_sWaveCrossSection_resonance`: at a zero-energy resonance it is `4π/k²` in leading order
- `isBoundState_iff_tendsto`, `boundState_identity`
- `exists_abs_sub_inv_le`: `|κ - 1/a_s| ≤ C κ²`, uniformly in the potential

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

/-- **The unitary limit**: at a zero-energy resonance the cross section is `4π/k²` in leading
order. -/
theorem tendsto_sWaveCrossSection_resonance (h : P.IsZeroEnergyResonance) {δ : ℝ → ℝ}
    (hδ : ∀ k > 0, P.IsPhaseShift k (δ k)) :
    Tendsto (fun k => sWaveCrossSection k (δ k) / (4 * π / k ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hsc0 : P.sc 0 ≠ 0 := by
    rw [sc_zero, h, zero_mul, sub_zero]
    exact (P.u_du_ne_zero 0 P.range).resolve_right (not_not.2 h)
  have hq : Tendsto (fun k => P.cc k / k) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C, hC⟩ := P.exists_norm_u_sub_le 0
    have hdu : Tendsto (fun k => P.duc k P.range / k) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun k => |C| * k) ?_
        (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left
          nhdsWithin_le_nhds)
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with k hk
      have hk2 : |k ^ 2 - 0| ≤ 1 := by
        rw [sub_zero, abs_of_nonneg (sq_nonneg k)]
        exact pow_le_one₀ hk.1.le hk.2.le
      have h1 := (norm_snd_le _).trans (hC (k ^ 2) hk2 P.range P.range_mem)
      rw [show P.du 0 P.range = 0 from h, sub_zero, sub_zero, abs_of_nonneg (sq_nonneg k),
        Real.norm_eq_abs] at h1
      have e : P.duc k P.range = P.du (k ^ 2) P.range := by
        rw [duc, min_self, max_eq_right P.range_pos.le]
      rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hk.1, div_le_iff₀ hk.1]
      calc |P.du (k ^ 2) P.range| ≤ C * k ^ 2 := h1
        _ ≤ |C| * k ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg k)
        _ = |C| * k * k := by ring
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

/-! ### Bound states -/

variable (P)

/-- **A bound s-state** with the decay constant `κ` (energy `-ħ²κ²/2m`): the regular solution
joins the decaying exponential at the edge of the potential. -/
def IsBoundState (κ : ℝ) : Prop :=
  0 < κ ∧ P.du (-κ ^ 2) P.range = -κ * P.u (-κ ^ 2) P.range

theorem u_neg_outside {κ r : ℝ} (hκ : κ ≠ 0) (hr : P.range ≤ r) :
    P.u (-κ ^ 2) r = P.u (-κ ^ 2) P.range * cosh (κ * (r - P.range))
      + P.du (-κ ^ 2) P.range * (sinh (κ * (r - P.range)) / κ) :=
  ((P.isRegular _).solution.eqOn_Ici
    (isSecondOrderSolution_real_cosh P.range (P.u (-κ ^ 2) P.range) (P.du (-κ ^ 2) P.range) hκ)
    (P.isRegularCoefficient _) (b := P.range)
    (fun x hx => by rw [P.eq_zero x hx, zero_sub, neg_neg]) (by simp) (by simp)).1 hr

/-- A bound state is a regular solution that tends to zero. -/
theorem isBoundState_iff_tendsto {κ : ℝ} (hκ : 0 < κ) :
    P.IsBoundState κ ↔ Tendsto (P.u (-κ ^ 2)) atTop (𝓝 0) := by
  set α := P.u (-κ ^ 2) P.range with hα
  set β := P.du (-κ ^ 2) P.range with hβ
  have E : ∀ r, P.range ≤ r → P.u (-κ ^ 2) r
      = (α + β / κ) / 2 * rexp (κ * (r - P.range))
        + (α - β / κ) / 2 * rexp (-(κ * (r - P.range))) := fun r hr => by
    rw [P.u_neg_outside hκ.ne' hr, ← hα, ← hβ, cosh_eq, sinh_eq]
    ring
  have hx : Tendsto (fun r => κ * (r - P.range)) atTop atTop :=
    Tendsto.const_mul_atTop hκ (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hdecay : Tendsto (fun r => (α - β / κ) / 2 * rexp (-(κ * (r - P.range)))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp hx).const_mul ((α - β / κ) / 2)
  have key : Tendsto (P.u (-κ ^ 2)) atTop (𝓝 0) ↔ α + β / κ = 0 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hne
      have h1 : Tendsto (fun r => (α + β / κ) / 2 * rexp (κ * (r - P.range))) atTop (𝓝 0) := by
        have := h.sub hdecay
        rw [sub_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop P.range] with r hr
        rw [E r hr, add_sub_cancel_right]
      have h2 := h1.div_atTop (tendsto_exp_atTop.comp hx)
      have h3 : Tendsto (fun _ : ℝ => (α + β / κ) / 2) atTop (𝓝 0) :=
        h2.congr fun r => mul_div_cancel_right₀ _ (exp_ne_zero _)
      exact hne (by simpa using tendsto_nhds_unique tendsto_const_nhds h3)
    · refine hdecay.congr' ?_
      filter_upwards [eventually_ge_atTop P.range] with r hr
      rw [E r hr, h]
      ring
  rw [key, IsBoundState, ← hα, ← hβ, and_iff_right hκ]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]
    field_simp
    ring
  · field_simp at h
    linear_combination h

variable {P}

theorem IsBoundState.u_ne_zero {κ : ℝ} (h : P.IsBoundState κ) : P.u (-κ ^ 2) P.range ≠ 0 :=
  fun h0 => (P.u_du_ne_zero (-κ ^ 2) P.range).elim (fun h1 => h1 h0)
    fun h1 => h1 (by rw [h.2, h0, mul_zero])

/-- **The exact relation** between a bound state and the scattering length:
`κ a_s - 1 = κ² ∫₀^a (e^{-κr} (a_s - r) - u_κ ũ₀) dr`, where `u_κ = e^{-κr}` and `ũ₀ = a_s - r`
outside the range. -/
theorem boundState_identity {a κ : ℝ} (h : P.IsScatteringLength a) (hb : P.IsBoundState κ) :
    κ * a - 1 = κ ^ 2 * ∫ r in (0 : ℝ)..P.range,
      (rexp (-(κ * r)) * (a - r)
        - (rexp (-(κ * P.range)) / P.u (-κ ^ 2) P.range * P.u (-κ ^ 2) r)
          * (-(P.u 0 r) / P.du 0 P.range)) := by
  obtain ⟨hc, ea⟩ := (P.isScatteringLength_iff).1 h
  have eu0 : P.u 0 P.range = P.du 0 P.range * (P.range - a) := by
    rw [ea]
    field_simp
    ring
  set N := rexp (-(κ * P.range)) / P.u (-κ ^ 2) P.range with hN
  have hu : κ ^ 2 * ∫ r in (0 : ℝ)..P.range,
        N * P.u (-κ ^ 2) r * (-(P.u 0 r) / P.du 0 P.range)
      = rexp (-(κ * P.range)) * (1 + κ * (P.range - a)) := by
    have w := P.integral_mul_u_u P (-κ ^ 2) 0 P.range_pos.le
    have e : ∀ r, ((P.U r - 0) - (P.U r - -κ ^ 2)) * (P.u (-κ ^ 2) r * P.u 0 r)
        = -κ ^ 2 * (P.u (-κ ^ 2) r * P.u 0 r) := fun r => by ring
    simp only [e, intervalIntegral.integral_const_mul] at w
    have e' : ∀ r, N * P.u (-κ ^ 2) r * (-(P.u 0 r) / P.du 0 P.range)
        = -(N / P.du 0 P.range) * (P.u (-κ ^ 2) r * P.u 0 r) := fun r => by ring
    simp only [e', intervalIntegral.integral_const_mul]
    have : κ ^ 2 * (-(N / P.du 0 P.range) * ∫ r in (0 : ℝ)..P.range, P.u (-κ ^ 2) r * P.u 0 r)
        = N / P.du 0 P.range * (-κ ^ 2 * ∫ r in (0 : ℝ)..P.range,
          P.u (-κ ^ 2) r * P.u 0 r) := by ring
    rw [this, w, hb.2, eu0, hN]
    have := hb.u_ne_zero
    field_simp
    ring
  have hv : κ ^ 2 * ∫ r in (0 : ℝ)..P.range, rexp (-(κ * r)) * (a - r)
      = rexp (-(κ * P.range)) * (1 + κ * (P.range - a)) + (κ * a - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    have d : ∀ r, HasDerivAt (fun r => rexp (-(κ * r)) * (1 - κ * (a - r)))
        (κ ^ 2 * (rexp (-(κ * r)) * (a - r))) r := by
      intro r
      have i : HasDerivAt (fun r => -(κ * r)) (-κ) r := by
        simpa using ((hasDerivAt_id' r).const_mul κ).fun_neg
      have j : HasDerivAt (fun r => 1 - κ * (a - r)) κ r := by
        simpa using (((hasDerivAt_id' r).const_sub a).const_mul κ).const_sub 1
      exact (i.exp.mul j).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)
      (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, neg_zero, exp_zero, sub_zero]
    ring
  have hu_c : Continuous (P.u (-κ ^ 2)) := P.continuous_u _
  have hu0_c : Continuous (P.u 0) := P.continuous_u _
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), mul_sub, hv, hu]
  ring

/-- **A weakly bound state is the same for all potentials**: for potentials of range `R` with
`|U| ≤ M` there is a constant `C` such that a bound state with a small decay constant `κ` has
`a_s > 0` and `|κ - 1/a_s| ≤ C κ²`. So its energy is `-ħ²/(2m a_s²)` in leading order. -/
theorem exists_abs_sub_inv_le (R M : ℝ) (hR : 0 < R) :
    ∃ C κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : ShortRangePotential, P.range = R → (∀ r ∈ Icc 0 R, |P.U r| ≤ M) →
      ∀ κ a, κ ≤ κ₀ → P.IsBoundState κ → P.IsScatteringLength a →
        0 < a ∧ |κ - 1 / a| ≤ C * κ ^ 2 := by
  set B := rexp (max 1 (M + 1) * R) with hB
  set D := R * ((R + 1) * (1 + B ^ 2)) with hD
  have hB0 : 0 < B := exp_pos _
  have hD0 : 0 < D := by positivity
  refine ⟨4 * D, min 1 (1 / (2 * (D + 1))), lt_min one_pos (by positivity), ?_⟩
  intro P hPR hU κ a hκ hb hs
  have hκ0 : 0 < κ := hb.1
  have hκ1 : κ ≤ 1 := hκ.trans (min_le_left _ _)
  have hDκ : D * κ ≤ 1 / 2 := by
    have h1 : κ * (2 * (D + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hκ.trans (min_le_right _ _))
    nlinarith
  have key := boundState_identity hs hb
  -- bounds for the two solutions
  have hR' : ∀ r ∈ Icc 0 R, r ∈ Icc 0 P.range := fun r hr => hPR ▸ hr
  have hbound : ∀ e : ℝ, |e| ≤ 1 → ∀ r ∈ Icc 0 R,
      |P.u e r| ≤ ‖(P.u e R, P.du e R)‖ * B := by
    intro e he r hr
    have hW : ∀ x ∈ Icc 0 R, |P.extension x - e| ≤ M + 1 := fun x hx => by
      rw [P.extension_of_le (hR' x hx).2]
      exact (abs_sub _ _).trans (add_le_add (hU x hx) he)
    have h1 := norm_le_mul_exp_of_end (P.inside_spec e).1
      (P.continuous_extension.sub continuous_const) hW r hr
    have hRm : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
    rw [← (P.u_eq_inside e (hR' r hr)).1, ← (P.u_eq_inside e (hR' r hr)).2,
      ← (P.u_eq_inside e (hR' R hRm)).1, ← (P.u_eq_inside e (hR' R hRm)).2] at h1
    refine (norm_fst_le (P.u e r, P.du e r)).trans (h1.trans ?_)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hr.1) (zero_le_one.trans (le_max_left _ _))
  have hint : ∀ r ∈ Icc 0 R, ‖rexp (-(κ * r)) * (a - r)
      - (rexp (-(κ * P.range)) / P.u (-κ ^ 2) P.range * P.u (-κ ^ 2) r)
          * (-(P.u 0 r) / P.du 0 P.range)‖ ≤ (R + 1) * (1 + B ^ 2) * (1 + |a|) := by
    intro r hr
    have hE : ∀ x, 0 ≤ x → rexp (-(κ * x)) ≤ 1 := fun x hx =>
      exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ0.le hx))
    set N := rexp (-(κ * P.range)) / P.u (-κ ^ 2) P.range with hN
    have hu1 : |N * P.u (-κ ^ 2) r| ≤ B := by
      have he : |(-κ ^ 2)| ≤ 1 := by
        rw [abs_neg, abs_of_nonneg (sq_nonneg κ)]
        exact pow_le_one₀ hκ0.le hκ1
      have h1 := hbound _ he r hr
      have h2 : ‖(P.u (-κ ^ 2) R, P.du (-κ ^ 2) R)‖ ≤ |P.u (-κ ^ 2) R| := by
        rw [← hPR, Prod.norm_def, hb.2, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos hκ0]
        exact max_le le_rfl (mul_le_of_le_one_left (abs_nonneg _) hκ1)
      have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 hB0.le)
      have hne := abs_pos.2 hb.u_ne_zero
      rw [← hPR] at h3
      rw [abs_mul, hN, abs_div, abs_of_pos (exp_pos _), div_mul_eq_mul_div, div_le_iff₀ hne]
      calc rexp (-(κ * P.range)) * |P.u (-κ ^ 2) r|
          ≤ 1 * (|P.u (-κ ^ 2) P.range| * B) :=
            mul_le_mul (hE _ P.range_pos.le) h3 (abs_nonneg _) zero_le_one
        _ = B * |P.u (-κ ^ 2) P.range| := by ring
    have hu2 : |-(P.u 0 r) / P.du 0 P.range| ≤ (|a| + R + 1) * B := by
      obtain ⟨hc, ea⟩ := (P.isScatteringLength_iff).1 hs
      have eu0 : P.u 0 P.range = P.du 0 P.range * (P.range - a) := by
        rw [ea]
        field_simp
        ring
      have h1 := hbound 0 (by simp) r hr
      have h2 : ‖(P.u 0 R, P.du 0 R)‖ ≤ |P.du 0 P.range| * (|a| + R + 1) := by
        rw [← hPR, Prod.norm_def, eu0, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have h4 : |P.range - a| ≤ |a| + P.range + 1 := by
          have := abs_sub P.range a
          rw [abs_of_pos P.range_pos] at this
          linarith
        refine max_le (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)) ?_
        exact le_mul_of_one_le_right (abs_nonneg _)
          (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) P.range_pos.le))
      rw [abs_div, abs_neg, div_le_iff₀ (abs_pos.2 hc)]
      calc |P.u 0 r| ≤ |P.du 0 P.range| * (|a| + R + 1) * B :=
            h1.trans (mul_le_mul_of_nonneg_right h2 hB0.le)
        _ = (|a| + R + 1) * B * |P.du 0 P.range| := by ring
    have h1 : |rexp (-(κ * r)) * (a - r)| ≤ |a| + R := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      have h2 := abs_sub a r
      rw [abs_of_nonneg hr.1] at h2
      calc rexp (-(κ * r)) * |a - r| ≤ 1 * (|a| + R) :=
            mul_le_mul (hE _ hr.1) (h2.trans (by linarith [hr.2])) (abs_nonneg _) zero_le_one
        _ = |a| + R := one_mul _
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (N * P.u (-κ ^ 2) r)]
    refine (add_le_add h1 (mul_le_mul hu1 hu2 (abs_nonneg _) hB0.le)).trans ?_
    have ha0 := abs_nonneg a
    have e : (R + 1) * (1 + B ^ 2) * (1 + |a|) - (|a| + R + B * ((|a| + R + 1) * B))
        = 1 + R * |a| + B ^ 2 * (R * |a|) := by ring
    have : 0 ≤ 1 + R * |a| + B ^ 2 * (R * |a|) := by positivity
    linarith
  have hI : |κ * a - 1| ≤ D * κ ^ 2 * (1 + |a|) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := P.range)
      (C := (R + 1) * (1 + B ^ 2) * (1 + |a|)) (f := fun r => rexp (-(κ * r)) * (a - r)
      - (rexp (-(κ * P.range)) / P.u (-κ ^ 2) P.range * P.u (-κ ^ 2) r)
          * (-(P.u 0 r) / P.du 0 P.range)) (fun r hr => by
        rw [uIoc_of_le P.range_pos.le, hPR] at hr
        exact hint r (Ioc_subset_Icc_self hr))
    rw [sub_zero, abs_of_pos P.range_pos, Real.norm_eq_abs] at h1
    rw [key, abs_mul, abs_of_nonneg (sq_nonneg κ)]
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg κ)).trans_eq ?_
    rw [hD, hPR]
    ring
  have hDκ2 : D * κ ^ 2 ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hκ1 (mul_nonneg hD0.le hκ0.le)]
  have hDκa : D * κ ^ 2 * |a| ≤ κ * |a| / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hDκ (mul_nonneg hκ0.le (abs_nonneg a))]
  have hI' := abs_le.1 hI
  have ha : 0 < a := by
    by_contra h0
    rw [not_lt] at h0
    rw [abs_of_nonpos h0] at hI' hDκa
    nlinarith [hI'.1, mul_nonpos_of_nonneg_of_nonpos hκ0.le h0]
  rw [abs_of_pos ha] at hI hI' hDκa
  have hlo : 1 / 3 ≤ κ * a := by nlinarith [hI'.1]
  have hhi : κ * a ≤ 3 := by nlinarith [hI'.2]
  refine ⟨ha, ?_⟩
  have e : κ - 1 / a = (κ * a - 1) / a := by field_simp
  rw [e, abs_div, abs_of_pos ha, div_le_iff₀ ha]
  refine hI.trans ?_
  have h1 : 1 + a ≤ 4 * a := by
    have : 1 ≤ 3 * a := by nlinarith [mul_le_mul_of_nonneg_right hκ1 ha.le]
    linarith
  calc D * κ ^ 2 * (1 + a) ≤ D * κ ^ 2 * (4 * a) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hD0.le (sq_nonneg κ))
    _ = 4 * D * κ ^ 2 * a := by ring

end ShortRangePotential

end PhysicsMath.QuantumMechanics.PotentialScattering
