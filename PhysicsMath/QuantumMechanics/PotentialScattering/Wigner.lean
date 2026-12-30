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
  have hpos : Ioi (0 : ℝ) ∈ 𝓝 k := Ioi_mem_nhds hk
  set I : ℝ → ℝ := fun l => ∫ r in (0 : ℝ)..P.range,
    P.u (k ^ 2) r / P.amplitude k * (P.u (l ^ 2) r / P.amplitude l) with hI
  have hIc : ContinuousOn I (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine P.continuous_integral_of_clamp (F := fun (l : Ioi (0 : ℝ)) r =>
      P.u (k ^ 2) r / P.amplitude k * (P.u ((l : ℝ) ^ 2) r / P.amplitude l)) ?_
    have hl : Continuous fun p : Ioi (0 : ℝ) × ℝ => (p.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have hA : Continuous fun p : Ioi (0 : ℝ) × ℝ => P.amplitude p.1 := by
      have e1 := P.continuous_u_range (hl.pow 2)
      have e2 := P.continuous_du_range (hl.pow 2)
      exact continuous_sqrt.comp ((e1.pow 2).add ((e2.div hl fun p => ne_of_gt p.1.2).pow 2))
    exact ((P.continuous_u_clamp continuous_const continuous_snd).div_const _).mul
      ((P.continuous_u_clamp (hl.pow 2) continuous_snd).div hA
        fun p => (P.amplitude_pos (ne_of_gt p.1.2)).ne')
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
    rw [show ∫ r in (0 : ℝ)..P.range,
          P.u (k ^ 2) r / P.amplitude k * (P.u (l ^ 2) r / P.amplitude l) = I l from rfl,
      show k * P.range + P.phase k = α k from rfl,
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
  have hα' : HasDerivAt α (G k) k :=
    hasDerivAt_of_sin_sub_eq (hαc.continuousAt hpos) hGc (by
      filter_upwards [hpos] with l hl using hsin l hl)
  have hδ : HasDerivAt P.phase (G k - 1 * P.range) k :=
    (hα'.sub ((hasDerivAt_id' k).mul_const P.range)).congr_of_eventuallyEq
      (Eventually.of_forall fun l => by simp [hα])
  refine hδ.congr_deriv ?_
  have eI : I k = ∫ r in (0 : ℝ)..P.range, (P.u (k ^ 2) r / P.amplitude k) ^ 2 := by
    simp only [hI, sq]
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
