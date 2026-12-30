module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import PhysicsMath.QuantumMechanics.PotentialScattering.ContinuousPhase

/-!
# Wigner's bound on the energy derivative of the phase shift

With the wave `ũ = u/A = sin(kr + δ)` outside the range,

`dδ/dk = -a + sin(2(ka + δ))/(2k) + 2 ∫₀^a ũ² dr`,

so `dδ/dk ≥ -a + sin(2(ka + δ))/(2k)`. The time delay of a wave packet of velocity `v = ħk/m` is
`2ħ dδ/dE = (2/v) dδ/dk`: a wave cannot leave the potential before it has arrived, apart from a
term of the order of its wavelength.

## Physical assumptions
Those of `RegularSolution.lean`; `E = ħ²k²/2m`, and the time delay is `2ħ dδ/dE`.

## Main results
- `hasDerivAt_phase`: Wigner's formula
- `le_deriv_phase`: Wigner's bound
- `hasDerivAt_timeDelay`: the time delay

## References
- E. P. Wigner, *Lower Limit for the Energy Derivative of the Scattering Phase Shift*,
  Phys. Rev. **98**, 145 (1955)
-/

@[expose] public section

open Set Real MeasureTheory Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics

namespace ShortRangePotential

variable (P : ShortRangePotential)

/-- The Wronskian identity for two wave numbers in terms of the normalized solutions. -/
private theorem wronskian_identity {k l : ℝ} (hk : 0 < k) (hl : 0 < l) :
    (k ^ 2 - l ^ 2) * ∫ r in (0 : ℝ)..P.range,
        P.u (k ^ 2) r / P.amplitude k * (P.u (l ^ 2) r / P.amplitude l)
      = l * sin (k * P.range + P.phase k) * cos (l * P.range + P.phase l)
        - k * cos (k * P.range + P.phase k) * sin (l * P.range + P.phase l) := by
  have w := P.integral_mul_u_u P (k ^ 2) (l ^ 2) P.range_pos.le
  have e : ∀ r, ((P.U r - l ^ 2) - (P.U r - k ^ 2)) * (P.u (k ^ 2) r * P.u (l ^ 2) r)
      = (k ^ 2 - l ^ 2) * (P.u (k ^ 2) r * P.u (l ^ 2) r) := fun r => by ring
  simp only [e, intervalIntegral.integral_const_mul] at w
  have hu : ∀ m > 0, P.u (m ^ 2) P.range = P.amplitude m * sin (m * P.range + P.phase m) :=
    fun m hm => P.u_eq_amplitude_sin hm le_rfl
  have hv : ∀ m > 0, P.du (m ^ 2) P.range
      = P.amplitude m * m * cos (m * P.range + P.phase m) :=
    fun m hm => du_of_phase (fun _ hr => P.u_eq_amplitude_sin hm hr) le_rfl
  have e' : ∀ r, P.u (k ^ 2) r / P.amplitude k * (P.u (l ^ 2) r / P.amplitude l)
      = P.u (k ^ 2) r * P.u (l ^ 2) r / (P.amplitude k * P.amplitude l) := fun r =>
    div_mul_div_comm _ _ _ _
  simp only [e', intervalIntegral.integral_div]
  rw [← mul_div_assoc, w, hu k hk, hu l hl, hv k hk, hv l hl]
  have := (P.amplitude_pos hk.ne').ne'
  have := (P.amplitude_pos hl.ne').ne'
  field_simp

/-- **Wigner's formula** for the derivative of the phase:
`dδ/dk = -a + sin(2(ka + δ))/(2k) + 2 ∫₀^a ũ² dr` with `ũ = sin(kr + δ)` outside. -/
theorem hasDerivAt_phase {k : ℝ} (hk : 0 < k) :
    HasDerivAt P.phase (-P.range + sin (2 * (k * P.range + P.phase k)) / (2 * k)
      + 2 * ∫ r in (0 : ℝ)..P.range, (P.u (k ^ 2) r / P.amplitude k) ^ 2) k := by
  set α : ℝ → ℝ := fun l => l * P.range + P.phase l with hα
  have hαc : ContinuousOn α (Ioi 0) :=
    (continuousOn_id.mul continuousOn_const).add P.continuousOn_phase
  -- the normalized solution is continuous in the wave number
  set W : ℝ → ℝ → ℝ := fun l r => P.u (l ^ 2) (max 0 (min r P.range)) / P.amplitude l
  have hmem : ∀ r, max 0 (min r P.range) ∈ Icc 0 P.range := fun r =>
    ⟨le_max_left _ _, max_le P.range_pos.le (min_le_right _ _)⟩
  have hpos : Ioi (0 : ℝ) ∈ 𝓝 k := Ioi_mem_nhds hk
  set I : ℝ → ℝ := fun l => ∫ r in (0 : ℝ)..P.range, W k r * W l r with hI
  have hIc : ContinuousOn I (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (l : Ioi (0 : ℝ)) r => W k r * W l r) ?_ 0 P.range
    have hl : Continuous fun p : Ioi (0 : ℝ) × ℝ => (p.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have hcl : Continuous fun p : Ioi (0 : ℝ) × ℝ => max 0 (min p.2 P.range) := by fun_prop
    have h1 := P.continuousOn_u_du.comp_continuous
      (f := fun p : Ioi (0 : ℝ) × ℝ => ((p.1 : ℝ) ^ 2, max 0 (min p.2 P.range)))
      ((hl.pow 2).prodMk hcl) fun p => ⟨mem_univ _, hmem _⟩
    have h2 := P.continuousOn_u_du.comp_continuous
      (f := fun p : Ioi (0 : ℝ) × ℝ => (k ^ 2, max 0 (min p.2 P.range)))
      (continuous_const.prodMk hcl) fun p => ⟨mem_univ _, hmem _⟩
    have h3 := P.continuousOn_u_du.comp_continuous
      (f := fun p : Ioi (0 : ℝ) × ℝ => ((p.1 : ℝ) ^ 2, P.range))
      ((hl.pow 2).prodMk continuous_const) fun _ => ⟨mem_univ _, P.range_pos.le, le_rfl⟩
    have hu1 : Continuous fun p : Ioi (0 : ℝ) × ℝ =>
        P.u ((p.1 : ℝ) ^ 2) (max 0 (min p.2 P.range)) := h1.fst
    have hu2 : Continuous fun p : Ioi (0 : ℝ) × ℝ => P.u (k ^ 2) (max 0 (min p.2 P.range)) :=
      h2.fst
    have ha : Continuous fun p : Ioi (0 : ℝ) × ℝ => P.amplitude p.1 := by
      have e1 : Continuous fun p : Ioi (0 : ℝ) × ℝ => P.u ((p.1 : ℝ) ^ 2) P.range := h3.fst
      have e2 : Continuous fun p : Ioi (0 : ℝ) × ℝ => P.du ((p.1 : ℝ) ^ 2) P.range := h3.snd
      exact continuous_sqrt.comp ((e1.pow 2).add ((e2.div hl fun p => ne_of_gt p.1.2).pow 2))
    exact (hu2.div_const _).mul (hu1.div ha fun p => (P.amplitude_pos (ne_of_gt p.1.2)).ne')
  set G : ℝ → ℝ := fun l => 2 * I l + sin (α k + α l) / (k + l) with hG
  have hGc : ContinuousAt G k := by
    have h1 := hIc.continuousAt hpos
    have h2 := hαc.continuousAt hpos
    have h3 : k + k ≠ 0 := (add_pos hk hk).ne'
    exact (continuousAt_const.mul h1).add
      ((continuous_sin.continuousAt.comp (continuousAt_const.add h2)).div
        (continuousAt_const.add continuousAt_id) h3)
  -- the identity for the sine of the difference
  have hsin : ∀ l > 0, sin (α l - α k) = (l - k) * G l := by
    intro l hl
    have w := P.wronskian_identity hk hl
    have eI : ∫ r in (0 : ℝ)..P.range,
        P.u (k ^ 2) r / P.amplitude k * (P.u (l ^ 2) r / P.amplitude l) = I l := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le P.range_pos.le] at hr
      simp only [W, min_eq_left hr.2, max_eq_right hr.1]
    rw [eI, show k * P.range + P.phase k = α k from rfl,
      show l * P.range + P.phase l = α l from rfl] at w
    have hkl : k + l ≠ 0 := (add_pos hk hl).ne'
    have trig : ∀ x y J : ℝ, (k ^ 2 - l ^ 2) * J = l * sin x * cos y - k * cos x * sin y →
        (k + l) * sin (y - x) = (k + l) * ((l - k) * (2 * J)) + (l - k) * sin (x + y) := by
      intro x y J h
      rw [sin_sub, sin_add]
      linear_combination 2 * h
    refine mul_left_cancel₀ hkl ((trig _ _ _ w).trans ?_)
    simp only [hG]
    field_simp
  -- hence the derivative of `ka + δ`
  have hF : HasDerivAt (fun l => (l - k) * G l) (G k) k := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hGc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l (hl : l ≠ k)
    rw [slope_def_field, sub_self, zero_mul, sub_zero,
      mul_div_cancel_left₀ _ (sub_ne_zero.2 hl)]
  have harc : HasDerivAt (fun l => arcsin ((l - k) * G l)) (G k) k := by
    have h0 : (k - k) * G k = 0 := by rw [sub_self, zero_mul]
    have h1 : HasDerivAt arcsin 1 ((k - k) * G k) := by
      rw [h0]
      simpa using hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    exact (h1.comp k hF).congr_deriv (one_mul _)
  have hα' : HasDerivAt α (G k) k := by
    have h1 : HasDerivAt (fun l => α k + arcsin ((l - k) * G l)) (G k) k := harc.const_add _
    refine h1.congr_of_eventuallyEq ?_
    have near : ∀ᶠ l in 𝓝 k, α l - α k ∈ Ioo (-(π / 2)) (π / 2) := by
      have hc := (hαc.continuousAt hpos).sub (continuousAt_const (y := α k))
      refine hc.eventually_mem (Ioo_mem_nhds ?_ ?_) <;> simp [pi_pos]
    filter_upwards [near, hpos] with l hl hl0
    rw [← hsin l hl0, arcsin_sin hl.1.le hl.2.le, add_sub_cancel]
  have hδ : HasDerivAt P.phase (G k - 1 * P.range) k :=
    (hα'.sub ((hasDerivAt_id' k).mul_const P.range)).congr_of_eventuallyEq
      (Eventually.of_forall fun l => by simp [hα])
  refine hδ.congr_deriv ?_
  have eI : I k = ∫ r in (0 : ℝ)..P.range, (P.u (k ^ 2) r / P.amplitude k) ^ 2 := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le P.range_pos.le] at hr
    simp only [W, min_eq_left hr.2, max_eq_right hr.1, sq]
  rw [hG]
  simp only
  rw [eI, one_mul, show α k + α k = 2 * (k * P.range + P.phase k) by simp only [hα]; ring,
    show k + k = 2 * k by ring]
  ring

/-- **Wigner's bound**: `dδ/dk ≥ -a + sin(2(ka + δ))/(2k)`. -/
theorem le_deriv_phase {k : ℝ} (hk : 0 < k) :
    -P.range + sin (2 * (k * P.range + P.phase k)) / (2 * k) ≤ deriv P.phase k := by
  rw [(P.hasDerivAt_phase hk).deriv]
  exact le_add_of_nonneg_right (mul_nonneg zero_le_two
    (intervalIntegral.integral_nonneg P.range_pos.le fun _ _ => sq_nonneg _))

/-- **The time delay** `2ħ dδ/dE` is `(2/v) dδ/dk` with the velocity `v = ħk/m`. -/
theorem hasDerivAt_timeDelay {m ħ k : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hk : 0 < k) :
    HasDerivAt (fun E => 2 * ħ * P.phase (√(2 * m * E) / ħ))
      (2 / (ħ * k / m) * deriv P.phase k) (ħ ^ 2 * k ^ 2 / (2 * m)) := by
  set E := ħ ^ 2 * k ^ 2 / (2 * m) with hE
  have hE' : 2 * m * E = (ħ * k) ^ 2 := by
    rw [hE]
    field_simp
  have hs : √(2 * m * E) = ħ * k := by rw [hE', sqrt_sq (mul_pos hħ hk).le]
  have h1 : HasDerivAt (fun E => √(2 * m * E) / ħ) (m / (ħ ^ 2 * k)) E := by
    have h0 : 2 * m * E ≠ 0 := by
      rw [hE']
      exact pow_ne_zero 2 (mul_pos hħ hk).ne'
    refine ((((hasDerivAt_id' E).const_mul (2 * m)).sqrt h0).div_const ħ).congr_deriv ?_
    rw [hs]
    field_simp
  have h2 : √(2 * m * E) / ħ = k := by rw [hs, mul_div_cancel_left₀ _ hħ.ne']
  have h3 : HasDerivAt P.phase (deriv P.phase k) (√(2 * m * E) / ħ) := by
    rw [h2]
    exact (P.hasDerivAt_phase hk).differentiableAt.hasDerivAt
  refine ((h3.comp E h1).const_mul (2 * ħ)).congr_deriv ?_
  field_simp

end ShortRangePotential

end PhysicsMath.QuantumMechanics.PotentialScattering
