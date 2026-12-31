module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Conversion of photons into axions in a magnetic field

A beam of light along `z` in a transverse magnetic field `B` mixes with an axion field through the
coupling `g a E·B`. For slowly varying amplitudes `ψ = (photon, axion)` obeys
`i ψ' = [[Δ_γ, Δ_M], [Δ_M, Δ_a]] ψ` (Sikivie; Raffelt, Stodolsky) with `Δ_M = g B/2`,
`Δ_a = -m²/(2ω)` and `Δ_γ = -ω_p²/(2ω)`. Starting with a photon, the probability to find an axion
after the path `L` is

`P = (4 Δ_M²/Δ²) sin²(Δ L/2)`, `Δ² = (Δ_γ - Δ_a)² + 4 Δ_M²`.

It is at most `(g B L/2)²` and close to it for a short path; complete conversion is possible only
if `m = ω_p`. In a "light through a wall" experiment the probability is the product of two such
probabilities.

The axion is a **hypothetical** particle: it has not been observed.

## Physical assumptions
The equations of the slowly varying amplitudes, with constant coefficients (a homogeneous field
and plasma), are an **input**; they are the approximation for a wave much shorter than the other
lengths of the problem and are not derived here from `Electrodynamics.lean`.

## Main definitions
- `IsMixingSolution Δγ Δa ΔM A a`, `conversionProbability Δγ Δa ΔM L`

## Main results
- `exists_mixingSolution`, `IsMixingSolution.normSq_add_normSq`
- `normSq_axion`, `normSq_photon_add_probability`
- `conversionProbability_le_sq`, `tendsto_conversionProbability_div_sq`
- `exists_conversionProbability_eq_one_iff`, `shifts_eq_iff`
- `light_through_wall`

## References
- P. Sikivie, *Experimental Tests of the "Invisible" Axion*, Phys. Rev. Lett. **51**, 1415 (1983),
  doi 10.1103/PhysRevLett.51.1415
- G. Raffelt, L. Stodolsky, *Mixing of the photon with low-mass particles*, Phys. Rev. D **37**,
  1237 (1988), doi 10.1103/PhysRevD.37.1237
-/

@[expose] public section

open Real Complex Filter
open scoped Topology ComplexConjugate

namespace PhysicsMath.ParticlePhysics.Axions

variable {Δγ Δa ΔM L : ℝ} {A a : ℝ → ℂ}

/-- **The equations of mixing** `i A' = Δ_γ A + Δ_M a`, `i a' = Δ_M A + Δ_a a` for the amplitudes
of the photon `A` and of the axion `a` along the path. -/
structure IsMixingSolution (Δγ Δa ΔM : ℝ) (A a : ℝ → ℂ) : Prop where
  /-- The equation of the photon amplitude. -/
  photon : ∀ z, HasDerivAt A (-I * (Δγ * A z + ΔM * a z)) z
  /-- The equation of the axion amplitude. -/
  axion : ∀ z, HasDerivAt a (-I * (ΔM * A z + Δa * a z)) z

/-- Half of the splitting `Δ` of the two waves. -/
noncomputable def halfSplitting (Δγ Δa ΔM : ℝ) : ℝ := √(((Δγ - Δa) / 2) ^ 2 + ΔM ^ 2)

/-- The probability of conversion `(4 Δ_M²/Δ²) sin²(Δ L/2)`. -/
noncomputable def conversionProbability (Δγ Δa ΔM L : ℝ) : ℝ :=
  ΔM ^ 2 / halfSplitting Δγ Δa ΔM ^ 2 * Real.sin (halfSplitting Δγ Δa ΔM * L) ^ 2

private theorem sq_halfSplitting (Δγ Δa ΔM : ℝ) :
    halfSplitting Δγ Δa ΔM ^ 2 = ((Δγ - Δa) / 2) ^ 2 + ΔM ^ 2 :=
  sq_sqrt (by positivity)

private theorem eq_zero_of_halfSplitting_eq_zero (h : halfSplitting Δγ Δa ΔM = 0) :
    (Δγ - Δa) / 2 = 0 ∧ ΔM = 0 := by
  have h1 := sq_halfSplitting Δγ Δa ΔM
  rw [h, zero_pow two_ne_zero, eq_comm, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff] at h1
  exact h1

/-- The formula in the form `(4 Δ_M²/Δ²) sin²(Δ L/2)` with `Δ² = (Δ_γ - Δ_a)² + 4 Δ_M²`. -/
theorem conversionProbability_eq (Δγ Δa ΔM L : ℝ) :
    let Δ := √((Δγ - Δa) ^ 2 + 4 * ΔM ^ 2)
    conversionProbability Δγ Δa ΔM L = 4 * ΔM ^ 2 / Δ ^ 2 * Real.sin (Δ * L / 2) ^ 2 := by
  intro Δ
  have h : Δ = 2 * halfSplitting Δγ Δa ΔM := by
    have h4 : (Δγ - Δa) ^ 2 + 4 * ΔM ^ 2 = 4 * (((Δγ - Δa) / 2) ^ 2 + ΔM ^ 2) := by ring
    have h2 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
    simp only [Δ, halfSplitting]
    rw [h4, sqrt_mul zero_le_four, h2]
  rw [conversionProbability, h]
  congr 1
  · ring
  · ring_nf

/-! ### The solution -/

private theorem hasDerivAt_phase (s z : ℝ) :
    HasDerivAt (fun z : ℝ => Complex.exp (-I * (s * z)))
      (-I * s * Complex.exp (-I * (s * z))) z := by
  have h := (((hasDerivAt_id z).ofReal_comp.const_mul (s : ℂ)).const_mul (-I)).cexp
  simp only [id_eq, ofReal_one, mul_one] at h
  exact h.congr_deriv (by ring)

/-- **There is a solution that starts with a photon.** -/
theorem exists_mixingSolution (Δγ Δa ΔM : ℝ) :
    ∃ A a : ℝ → ℂ, IsMixingSolution Δγ Δa ΔM A a ∧ A 0 = 1 ∧ a 0 = 0
      ∧ ∀ z, normSq (a z) = conversionProbability Δγ Δa ΔM z := by
  set k := halfSplitting Δγ Δa ΔM with hk
  set s : ℝ := (Δγ + Δa) / 2 with hs
  set d : ℝ := (Δγ - Δa) / 2 with hd
  set u : ℝ := d / k with hu
  set v : ℝ := ΔM / k with hv
  have hk2 : k ^ 2 = d ^ 2 + ΔM ^ 2 := sq_halfSplitting Δγ Δa ΔM
  -- the two relations, also valid for `k = 0`
  have h1 : u * k = d ∧ v * k = ΔM ∧ u * d + v * ΔM = k := by
    rcases eq_or_ne k 0 with h | h
    · obtain ⟨h1, h2⟩ := eq_zero_of_halfSplitting_eq_zero (hk ▸ h)
      rw [← hd] at h1
      simp [hu, hv, h, h1, h2]
    · refine ⟨div_mul_cancel₀ d h, div_mul_cancel₀ ΔM h, ?_⟩
      rw [hu, hv]
      field_simp
      linear_combination -hk2
  obtain ⟨huk, hvk, hsum⟩ := h1
  have hγ : Δγ = s + d := by rw [hs, hd]; ring
  have ha : Δa = s - d := by rw [hs, hd]; ring
  set A : ℝ → ℂ := fun z => (Real.cos (k * z) - I * u * Real.sin (k * z))
    * Complex.exp (-I * (s * z)) with hA
  set a : ℝ → ℂ := fun z => -(I * v * Real.sin (k * z)) * Complex.exp (-I * (s * z)) with haa
  have hc : ∀ z, HasDerivAt (fun z : ℝ => (Real.cos (k * z) : ℂ))
      ((-Real.sin (k * z) * k : ℝ) : ℂ) z := fun z => by
    have h := ((hasDerivAt_id z).const_mul k).cos.ofReal_comp
    simpa only [id_eq, mul_one] using h
  have hsn : ∀ z, HasDerivAt (fun z : ℝ => (Real.sin (k * z) : ℂ))
      ((Real.cos (k * z) * k : ℝ) : ℂ) z := fun z => by
    have h := ((hasDerivAt_id z).const_mul k).sin.ofReal_comp
    simpa only [id_eq, mul_one] using h
  have hukC : (u : ℂ) * k = d := by exact_mod_cast huk
  have hvkC : (v : ℂ) * k = ΔM := by exact_mod_cast hvk
  have hsumC : (u : ℂ) * d + v * ΔM = k := by exact_mod_cast hsum
  refine ⟨A, a, ⟨fun z => ?_, fun z => ?_⟩, ?_, ?_, fun z => ?_⟩
  · refine (((hc z).sub ((hsn z).const_mul (I * u))).mul (hasDerivAt_phase s z)).congr_deriv ?_
    simp only [hA, haa, hγ, Pi.sub_apply]
    push_cast
    linear_combination (-(I * Complex.exp (-I * (s * z)) * Complex.cos (k * z))) * hukC
      + (Complex.exp (-I * (s * z)) * Complex.sin (k * z)) * hsumC
      - (Complex.exp (-I * (s * z)) * Complex.sin (k * z) * (u * d + v * ΔM)) * I_sq
  · refine ((((hsn z).const_mul (I * v)).neg).mul (hasDerivAt_phase s z)).congr_deriv ?_
    simp only [hA, haa, ha, Pi.neg_apply]
    push_cast
    linear_combination (I ^ 2 * Complex.exp (-I * (s * z)) * Complex.sin (k * z) * u
        - I * Complex.exp (-I * (s * z)) * Complex.cos (k * z)) * hvkC
      - (I ^ 2 * Complex.exp (-I * (s * z)) * Complex.sin (k * z) * v) * hukC
  · simp [hA]
  · simp [haa]
  · have hph : normSq (Complex.exp (-I * (s * z))) = 1 := by
      have h : -I * (s * z) = ((-(s * z) : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [h, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
    simp only [haa, normSq_mul, normSq_neg, normSq_I, one_mul, hph, mul_one, normSq_ofReal]
    rw [conversionProbability, ← hk, hv]
    ring

/-! ### Conservation and uniqueness -/

private theorem IsMixingSolution.hasDerivAt_norm (h : IsMixingSolution Δγ Δa ΔM A a) (z : ℝ) :
    HasDerivAt (fun z => ‖A z‖ ^ 2 + ‖a z‖ ^ 2) 0 z := by
  refine ((h.photon z).norm_sq.add (h.axion z).norm_sq).congr_deriv ?_
  simp only [Complex.inner, mul_re, add_re, add_im, mul_im, neg_re, neg_im, I_re, I_im, ofReal_re,
    ofReal_im, conj_re, conj_im]
  ring

/-- **The total probability is constant.** -/
theorem IsMixingSolution.normSq_add_normSq (h : IsMixingSolution Δγ Δa ΔM A a) (z : ℝ) :
    normSq (A z) + normSq (a z) = normSq (A 0) + normSq (a 0) := by
  simp only [normSq_eq_norm_sq]
  exact is_const_of_deriv_eq_zero (fun z => (h.hasDerivAt_norm z).differentiableAt)
    (fun z => (h.hasDerivAt_norm z).deriv) z 0

/-- The equations are linear. -/
theorem IsMixingSolution.sub_smul {B b : ℝ → ℂ} (h : IsMixingSolution Δγ Δa ΔM A a)
    (h' : IsMixingSolution Δγ Δa ΔM B b) (c : ℂ) :
    IsMixingSolution Δγ Δa ΔM (fun z => A z - c * B z) (fun z => a z - c * b z) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · exact ((h.photon z).sub ((h'.photon z).const_mul c)).congr_deriv (by ring)
  · exact ((h.axion z).sub ((h'.axion z).const_mul c)).congr_deriv (by ring)

private theorem IsMixingSolution.eq_smul {B b : ℝ → ℂ} (h : IsMixingSolution Δγ Δa ΔM A a)
    (h' : IsMixingSolution Δγ Δa ΔM B b) {c : ℂ} (hA : A 0 = c * B 0) (ha : a 0 = c * b 0)
    (z : ℝ) : A z = c * B z ∧ a z = c * b z := by
  have h0 := (h.sub_smul h' c).normSq_add_normSq z
  simp only [hA, ha, sub_self, map_zero, add_zero] at h0
  rw [add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _), normSq_eq_zero,
    normSq_eq_zero, sub_eq_zero, sub_eq_zero] at h0
  exact h0

/-- **The probability of conversion** of a photon into an axion, for every solution that starts
with a photon. -/
theorem normSq_axion (h : IsMixingSolution Δγ Δa ΔM A a) (hA : A 0 = 1) (ha : a 0 = 0) (z : ℝ) :
    normSq (a z) = conversionProbability Δγ Δa ΔM z := by
  obtain ⟨B, b, h', hB, hb, hP⟩ := exists_mixingSolution Δγ Δa ΔM
  have h1 := h.eq_smul h' (c := 1) (by rw [hA, hB, one_mul]) (by rw [ha, hb, mul_zero]) z
  rw [h1.2, one_mul, hP]

/-- The photon survives with the probability `1 - P`. -/
theorem normSq_photon_add_probability (h : IsMixingSolution Δγ Δa ΔM A a) (hA : A 0 = 1)
    (ha : a 0 = 0) (z : ℝ) : normSq (A z) + conversionProbability Δγ Δa ΔM z = 1 := by
  rw [← normSq_axion h hA ha, h.normSq_add_normSq, hA, ha, map_one, map_zero, add_zero]

/-! ### Properties of the probability -/

/-- **At most `(Δ_M L)² = (g B L/2)²`.** -/
theorem conversionProbability_le_sq (Δγ Δa ΔM L : ℝ) :
    conversionProbability Δγ Δa ΔM L ≤ (ΔM * L) ^ 2 := by
  set k := halfSplitting Δγ Δa ΔM with hk
  rcases eq_or_ne k 0 with h | h
  · rw [conversionProbability, ← hk, h]
    simp [sq_nonneg]
  have h1 : Real.sin (k * L) ^ 2 ≤ (k * L) ^ 2 := sq_le_sq.2 abs_sin_le_abs
  rw [conversionProbability, ← hk]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp

/-- **For a short path the bound is reached**: `P/(Δ_M L)² → 1`. -/
theorem tendsto_conversionProbability_div_sq (hM : ΔM ≠ 0) (Δγ Δa : ℝ) :
    Tendsto (fun L => conversionProbability Δγ Δa ΔM L / (ΔM * L) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  set k := halfSplitting Δγ Δa ΔM with hk
  have hk0 : k ≠ 0 := fun h => hM (eq_zero_of_halfSplitting_eq_zero (hk ▸ h)).2
  have h1 : Tendsto (fun L => sinc (k * L) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous fun L => sinc (k * L) ^ 2 :=
      (continuous_sinc.comp (continuous_const_mul k)).pow 2
    have h := hc.tendsto' 0 1 (by simp)
    exact h.mono_left nhdsWithin_le_nhds
  refine h1.congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)
  have hL0 : L ≠ 0 := hL
  dsimp only
  rw [conversionProbability, ← hk, sinc_of_ne_zero (mul_ne_zero hk0 hL0)]
  field_simp

/-- **Complete conversion is possible only without splitting of the diagonal terms.** -/
theorem exists_conversionProbability_eq_one_iff (hM : ΔM ≠ 0) :
    (∃ L, conversionProbability Δγ Δa ΔM L = 1) ↔ Δγ = Δa := by
  set k := halfSplitting Δγ Δa ΔM with hk
  have hk0 : k ≠ 0 := fun h => hM (eq_zero_of_halfSplitting_eq_zero (hk ▸ h)).2
  have hk2 : k ^ 2 = ((Δγ - Δa) / 2) ^ 2 + ΔM ^ 2 := sq_halfSplitting Δγ Δa ΔM
  constructor
  · rintro ⟨L, hL⟩
    rw [conversionProbability, ← hk] at hL
    have h1 : ΔM ^ 2 / k ^ 2 ≤ 1 :=
      (div_le_one (pow_two_pos_of_ne_zero hk0)).2 (hk2 ▸ le_add_of_nonneg_left (sq_nonneg _))
    have h2 : 1 ≤ ΔM ^ 2 / k ^ 2 :=
      hL.ge.trans (mul_le_of_le_one_right (by positivity) (sin_sq_le_one _))
    have h5 := (div_eq_one_iff_eq (pow_ne_zero 2 hk0)).1 (le_antisymm h1 h2)
    have h3 : ((Δγ - Δa) / 2) ^ 2 = 0 := by linarith
    have h4 := sq_eq_zero_iff.1 h3
    linarith
  · intro h
    have h1 : k ^ 2 = ΔM ^ 2 := by
      rw [hk2, h]
      ring
    refine ⟨π / 2 / k, ?_⟩
    rw [conversionProbability, ← hk, mul_div_cancel₀ _ hk0, Real.sin_pi_div_two, ← h1,
      div_self (pow_ne_zero 2 hk0), one_pow, mul_one]

/-- With `Δ_γ = -ω_p²/(2ω)` and `Δ_a = -m²/(2ω)` this is the **resonance** `m² = ω_p²`. -/
theorem shifts_eq_iff {ω : ℝ} (hω : ω ≠ 0) (m ωp : ℝ) :
    -ωp ^ 2 / (2 * ω) = -m ^ 2 / (2 * ω) ↔ m ^ 2 = ωp ^ 2 := by
  rw [div_left_inj₀ (mul_ne_zero two_ne_zero hω), neg_inj, eq_comm]

/-- **Light through a wall**: a photon beam converts over the length `L₁`, the wall stops the
photons but not the axions, and these convert back over the length `L₂`. -/
theorem light_through_wall {B b : ℝ → ℂ} (h₁ : IsMixingSolution Δγ Δa ΔM A a) (hA : A 0 = 1)
    (ha : a 0 = 0) {L₁ L₂ : ℝ} (h₂ : IsMixingSolution Δγ Δa ΔM B b) (hB : B 0 = 0)
    (hb : b 0 = a L₁) :
    normSq (B L₂)
      = conversionProbability Δγ Δa ΔM L₁ * conversionProbability Δγ Δa ΔM L₂ := by
  -- the solution that starts with an axion, from the one with the two shifts exchanged
  obtain ⟨C, c, h', hC, hc, hP⟩ := exists_mixingSolution Δa Δγ ΔM
  have hsw : IsMixingSolution Δγ Δa ΔM c C := by
    refine ⟨fun z => (h'.axion z).congr_deriv (by ring),
      fun z => (h'.photon z).congr_deriv (by ring)⟩
  have h3 := h₂.eq_smul hsw (c := a L₁) (by rw [hB, hc, mul_zero]) (by rw [hb, hC, mul_one]) L₂
  have hsym : conversionProbability Δa Δγ ΔM L₂ = conversionProbability Δγ Δa ΔM L₂ := by
    have hk : halfSplitting Δa Δγ ΔM = halfSplitting Δγ Δa ΔM := by
      rw [halfSplitting, halfSplitting, ← neg_sub Δγ, neg_div, neg_sq]
    rw [conversionProbability, conversionProbability, hk]
  rw [h3.1, normSq_mul, normSq_axion h₁ hA ha, hP, hsym]

end PhysicsMath.ParticlePhysics.Axions
