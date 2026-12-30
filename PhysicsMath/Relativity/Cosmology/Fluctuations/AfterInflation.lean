module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import PhysicsMath.Mathematics.FrozenSolutions
public import PhysicsMath.Relativity.Cosmology.Fluctuations.DeSitterModes

/-!
# After inflation: particles from the vacuum and the fate of long waves

Exponential expansion `a = -1/(H η)` ends at `η₁ < 0` and goes over into the radiation era, in
which `a` is linear in `η`, with continuous `a` and `a'`. There `a'' = 0` and the modes of a
massless field (in particular of gravitational waves) oscillate as `e^(∓ikη)`. The mode that
was the vacuum of inflation, continued with continuous `u` and `u'`, is `α f + β f̄` with the
plane wave `f` and `|β|² = 1/(4 (k η₁)⁴)`: the vacuum of inflation contains this number of
particles of the later kind. Their energy per logarithmic interval of `k`, for two polarizations,
does not depend on `k`.

A wave that enters the radiation era frozen, `h → h₀`, is `h = h₀ sin(kη)/(kη)`: it is constant
before it enters the horizon and falls as `1/a` afterwards.

## Inputs
The expansion, given, with a sudden transition between the two eras, which is an approximation
that is good for wavelengths much longer than the duration of the transition; the energies at
large `k` are wrong. The mode equation (`ModeEquation.lean`) and the quantization of a mode
(`ModeOscillator.lean`). The results are exact for these inputs.

## Main definitions
- `radiationAfterInflation H η₁`: `a = (η - 2 η₁)/(H η₁²)`

## Main results
- `radiationAfterInflation_matches`: `a` and `a'` are continuous at `η₁`
- `particles_after_inflation`: `|α|² - |β|² = 1`, `|β|² = 1/(4 (k η₁)⁴)`, and the energy per
  logarithmic interval is `H⁴ a(η₁)⁴/(4π²)`
- `exists_mode_after_inflation`
- `eq_sin_div_of_tendsto`: the frozen wave of the radiation era

## Not covered
A smooth end of inflation, reheating, the later matter era.

## References
- L. Parker, *Quantized Fields and Particle Creation in Expanding Universes. I*, Phys. Rev. 183,
  1057 (1969)
- V. A. Rubakov, M. V. Sazhin, A. V. Veryaskin, *Graviton creation in the inflationary universe
  and the grand unification scale*, Phys. Lett. B 115, 189 (1982)
- L. F. Abbott, M. B. Wise, *Constraints on generalized inflationary cosmologies*, Nucl. Phys. B
  244, 541 (1984)
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics
open scoped Topology ComplexConjugate Real

namespace PhysicsMath.Relativity.Cosmology

/-- The radiation era that follows exponential expansion at `η₁ < 0`:
`a = (η - 2 η₁)/(H η₁²)` for `η > 2 η₁`. -/
noncomputable def radiationAfterInflation (H η₁ : ℝ) (hH : 0 < H) (hη₁ : η₁ < 0) : ScaleFactor where
  times := Ioi (2 * η₁)
  isOpen_times := isOpen_Ioi
  toFun η := (η - 2 * η₁) / (H * η₁ ^ 2)
  smooth := ((contDiff_id.sub contDiff_const).div_const _).contDiffOn
  pos _ hη := div_pos (sub_pos.2 hη) (mul_pos hH (sq_pos_of_neg hη₁))

variable {H η₁ k : ℝ}

/-- **The scale factor and its derivative are continuous** at the end of inflation. -/
theorem radiationAfterInflation_matches (hH : 0 < H) (hη₁ : η₁ < 0) :
    (radiationAfterInflation H η₁ hH hη₁).toFun η₁ = (deSitterScaleFactor H hH).toFun η₁ ∧
      deriv (radiationAfterInflation H η₁ hH hη₁).toFun η₁
        = deriv (deSitterScaleFactor H hH).toFun η₁ := by
  have h0 := hη₁.ne
  have h1 := hH.ne'
  change (η₁ - 2 * η₁) / (H * η₁ ^ 2) = -(H * η₁)⁻¹ ∧
    deriv (fun η => (η - 2 * η₁) / (H * η₁ ^ 2)) η₁ = deriv (fun η => -(H * η)⁻¹) η₁
  constructor
  · field_simp
    ring
  · have d1 : HasDerivAt (fun η => (η - 2 * η₁) / (H * η₁ ^ 2)) (1 / (H * η₁ ^ 2)) η₁ :=
      ((hasDerivAt_id η₁).sub_const _).div_const _
    have d2 : HasDerivAt (fun η => -(H * η)⁻¹) (1 / (H * η₁ ^ 2)) η₁ := by
      refine ((((hasDerivAt_id η₁).const_mul H).fun_inv (mul_ne_zero h1 h0)).fun_neg).congr_deriv
        ?_
      simp only [id_eq]
      field_simp
    rw [d1.deriv, d2.deriv]

/-- In the radiation era the modes are those of flat space: `k² - a''/a = k²`. -/
theorem modeCoefficient_radiationAfterInflation (hH : 0 < H) (hη₁ : η₁ < 0) (k η : ℝ) :
    modeCoefficient (radiationAfterInflation H η₁ hH hη₁) 0 k η = k ^ 2 := by
  have h : deriv (deriv (radiationAfterInflation H η₁ hH hη₁).toFun) η = 0 := by
    change deriv (deriv fun η => (η - 2 * η₁) / (H * η₁ ^ 2)) η = 0
    have : (deriv fun η => (η - 2 * η₁) / (H * η₁ ^ 2)) = fun _ => 1 / (H * η₁ ^ 2) :=
      funext fun s => (((hasDerivAt_id s).sub_const _).div_const _).deriv
    rw [this, deriv_const]
  rw [modeCoefficient, h]
  simp

/-- The coefficient of the plane wave `f` in the continuation of the mode of inflation. -/
private noncomputable def alpha (k η₁ : ℝ) : ℂ :=
  -Complex.I * (bunchDavies k η₁ * conj (-(Complex.I * k) * planeWaveMode k η₁)
    - bunchDaviesDeriv k η₁ * conj (planeWaveMode k η₁))

/-- The coefficient of the conjugate wave `f̄`. -/
private noncomputable def beta (k η₁ : ℝ) : ℂ :=
  -Complex.I * (planeWaveMode k η₁ * bunchDaviesDeriv k η₁
    - -(Complex.I * k) * planeWaveMode k η₁ * bunchDavies k η₁)

private theorem normSq_beta (hk : 0 < k) (hη₁ : η₁ < 0) :
    Complex.normSq (beta k η₁) = 1 / (4 * (k * η₁) ^ 4) := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  have hη' : (η₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη₁.ne
  have e : beta k η₁ = planeWaveMode k η₁ * planeWaveMode k η₁ * ((1 / (k * η₁ ^ 2) : ℝ) : ℂ) := by
    rw [beta, bunchDaviesDeriv, bunchDavies]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq, Complex.I_pow_three]
    ring
  rw [e, map_mul, map_mul, normSq_planeWaveMode hk, Complex.normSq_ofReal]
  have := hk.ne'
  have := hη₁.ne
  field_simp
  ring

private theorem matching (hk : 0 < k) :
    alpha k η₁ * planeWaveMode k η₁ + beta k η₁ * conj (planeWaveMode k η₁) = bunchDavies k η₁ ∧
      alpha k η₁ * (-(Complex.I * k) * planeWaveMode k η₁)
          + beta k η₁ * conj (-(Complex.I * k) * planeWaveMode k η₁)
        = bunchDaviesDeriv k η₁ := by
  have hW := modeWronskian_planeWaveMode hk η₁
  rw [modeWronskian] at hW
  simp only [alpha, beta]
  constructor
  · linear_combination (-Complex.I * bunchDavies k η₁) * hW - bunchDavies k η₁ * Complex.I_mul_I
  · linear_combination (-Complex.I * bunchDaviesDeriv k η₁) * hW
      - bunchDaviesDeriv k η₁ * Complex.I_mul_I

/-- **The mode of inflation continues into the radiation era**: there is a solution there with the
value and the derivative of the mode of Bunch and Davies at `η₁`. -/
theorem exists_mode_after_inflation (hH : 0 < H) (hη₁ : η₁ < 0) (hk : 0 < k) :
    ∃ u v : ℝ → ℂ, IsOscillatorSolutionOn
        (modeCoefficient (radiationAfterInflation H η₁ hH hη₁) 0 k) (Ioi η₁) u v ∧
      Tendsto u (𝓝[>] η₁) (𝓝 (bunchDavies k η₁)) ∧
      Tendsto v (𝓝[>] η₁) (𝓝 (bunchDaviesDeriv k η₁)) := by
  have hf := isOscillatorSolution_planeWaveMode k (Ioi η₁)
  have hs := (hf.const_mul (alpha k η₁)).add (hf.conjugate.const_mul (beta k η₁))
  refine ⟨_, _, hs.congr_coeff fun η _ =>
    (modeCoefficient_radiationAfterInflation hH hη₁ k η).symm, ?_, ?_⟩
  all_goals
    have hc : ∀ η, ContinuousAt (planeWaveMode k) η := fun η =>
      (hasDerivAt_planeWaveMode k η).continuousAt
  · rw [← (matching hk).1]
    refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
    exact (continuousAt_const.mul (hc _)).add
      (continuousAt_const.mul (Complex.continuous_conj.continuousAt.comp (hc _)))
  · rw [← (matching hk).2]
    refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
    exact (continuousAt_const.mul (continuousAt_const.mul (hc _))).add
      (continuousAt_const.mul (Complex.continuous_conj.continuousAt.comp
        (continuousAt_const.mul (hc _))))

/-- **Particles from inflation.** Every solution in the radiation era with the value and the
derivative of the vacuum mode of inflation at `η₁` is `α f + β f̄` with the plane wave `f`, where
`|α|² - |β|² = 1` and `|β|² = 1/(4 (k η₁)⁴)` is the number of particles in the vacuum of
inflation (`vacuumExpectation_number`). Their energy per logarithmic interval of `k`, for two
polarizations, `2 (k³/2π²) k |β|²`, is `H⁴ a(η₁)⁴/(4π²)` for all `k`. -/
theorem particles_after_inflation (hH : 0 < H) (hη₁ : η₁ < 0) (hk : 0 < k) {u v : ℝ → ℂ}
    (h : IsOscillatorSolutionOn (modeCoefficient (radiationAfterInflation H η₁ hH hη₁) 0 k)
      (Ioi η₁) u v)
    (hu : Tendsto u (𝓝[>] η₁) (𝓝 (bunchDavies k η₁)))
    (hv : Tendsto v (𝓝[>] η₁) (𝓝 (bunchDaviesDeriv k η₁))) :
    ∃ α β : ℂ, (∀ η ∈ Ioi η₁, u η = α * planeWaveMode k η + β * conj (planeWaveMode k η) ∧
        v η = α * (-(Complex.I * k) * planeWaveMode k η)
          + β * conj (-(Complex.I * k) * planeWaveMode k η)) ∧
      Complex.normSq α - Complex.normSq β = 1 ∧
      vacuumExpectation (bogoliubovRaising α β ∘ₗ bogoliubovLowering α β)
        = ((1 / (4 * (k * η₁) ^ 4) : ℝ) : ℂ) ∧
      2 * (k ^ 3 / (2 * π ^ 2)) * (k * Complex.normSq β)
        = H ^ 4 * (deSitterScaleFactor H hH).toFun η₁ ^ 4 / (4 * π ^ 2) := by
  have hf := isOscillatorSolution_planeWaveMode k (Ioi η₁)
  have h' := h.congr_coeff (p := fun _ => k ^ 2) fun η _ =>
    modeCoefficient_radiationAfterInflation hH hη₁ k η
  have hW : ∀ x ∈ Ioi η₁, modeWronskian (planeWaveMode k)
      (fun η => -(Complex.I * k) * planeWaveMode k η) x = Complex.I := fun x _ =>
    modeWronskian_planeWaveMode hk x
  have hcomb : ∀ η ∈ Ioi η₁, u η = alpha k η₁ * planeWaveMode k η
        + beta k η₁ * conj (planeWaveMode k η) ∧
      v η = alpha k η₁ * (-(Complex.I * k) * planeWaveMode k η)
        + beta k η₁ * conj (-(Complex.I * k) * planeWaveMode k η) := by
    intro η hη
    have hc : ContinuousAt (planeWaveMode k) η₁ := (hasDerivAt_planeWaveMode k η₁).continuousAt
    have t1 : Tendsto (planeWaveMode k) (𝓝[>] η₁) (𝓝 (planeWaveMode k η₁)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun x => -(Complex.I * k) * planeWaveMode k x) (𝓝[>] η₁)
        (𝓝 (-(Complex.I * k) * planeWaveMode k η₁)) := t1.const_mul _
    have c1 := (Complex.continuous_conj.tendsto _).comp t1
    have c2 := (Complex.continuous_conj.tendsto _).comp t2
    have ta : Tendsto (fun x => -Complex.I * (u x * conj (-(Complex.I * k) * planeWaveMode k x)
        - v x * conj (planeWaveMode k x))) (𝓝[>] η₁) (𝓝 (alpha k η₁)) :=
      ((hu.mul c2).sub (hv.mul c1)).const_mul _
    have tb : Tendsto (fun x => -Complex.I * (planeWaveMode k x * v x
        - -(Complex.I * k) * planeWaveMode k x * u x)) (𝓝[>] η₁) (𝓝 (beta k η₁)) :=
      ((t1.mul hv).sub (t2.mul hu)).const_mul _
    have key : ∀ᶠ x in 𝓝[>] η₁, _ := eventually_nhdsWithin_of_forall fun x (hx : x ∈ Ioi η₁) =>
      hf.exists_eq_combination h' isOpen_Ioi isPreconnected_Ioi hW hx η hη
    constructor
    · exact tendsto_nhds_unique (tendsto_const_nhds.congr' (key.mono fun x hx => hx.1))
        ((ta.mul_const _).add (tb.mul_const _))
    · exact tendsto_nhds_unique (tendsto_const_nhds.congr' (key.mono fun x hx => hx.2))
        ((ta.mul_const _).add (tb.mul_const _))
  have hab : Complex.normSq (alpha k η₁) - Complex.normSq (beta k η₁) = 1 := by
    have h1 := modeWronskian_combination (u := planeWaveMode k)
      (v := fun η => -(Complex.I * k) * planeWaveMode k η) (c := alpha k η₁) (d := beta k η₁) η₁
    have h2 : modeWronskian
        (fun x => alpha k η₁ * planeWaveMode k x + beta k η₁ * conj (planeWaveMode k x))
        (fun x => alpha k η₁ * (-(Complex.I * k) * planeWaveMode k x)
          + beta k η₁ * conj (-(Complex.I * k) * planeWaveMode k x)) η₁
        = modeWronskian (bunchDavies k) (bunchDaviesDeriv k) η₁ := by
      simp only [modeWronskian, (matching (η₁ := η₁) hk).1, (matching (η₁ := η₁) hk).2]
    rw [h2, modeWronskian_bunchDavies hk hη₁, modeWronskian_planeWaveMode hk] at h1
    have h3 : ((Complex.normSq (alpha k η₁) - Complex.normSq (beta k η₁) : ℝ) : ℂ) = 1 := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [one_mul, ← h1]
    exact_mod_cast h3
  refine ⟨alpha k η₁, beta k η₁, hcomb, hab, ?_, ?_⟩
  · rw [vacuumExpectation_number, normSq_beta hk hη₁]
  · change _ = H ^ 4 * (-(H * η₁)⁻¹) ^ 4 / (4 * π ^ 2)
    rw [normSq_beta hk hη₁]
    have := hk.ne'
    have := hH.ne'
    have := hη₁.ne
    field_simp

/-- **The frozen wave in the radiation era** `a = C η`: the only solution of
`(a² h')' + k² a² h = 0` with a finite limit `h₀` at the beginning is `h₀ sin(kη)/(kη)`; hence
`a h = C h₀ sin(kη)/k` oscillates with a constant amplitude. -/
theorem eq_sin_div_of_tendsto {C h₀ : ℝ} (hC : 0 < C) (hk : k ≠ 0) {f π' : ℝ → ℝ}
    (h : IsFluxSolutionOn (fun η => (linearScaleFactor C hC).toFun η ^ 2) (k ^ 2) (Ioi 0) f π')
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 h₀)) :
    ∀ η ∈ Ioi (0 : ℝ), f η = h₀ * (Real.sin (k * η) / (k * η)) := by
  -- `u = a f` is a harmonic oscillator
  have hu : IsOscillatorSolutionOn (fun _ => k ^ 2) (Ioi 0) (fun η => C * η * f η)
      fun η => C * f η + π' η / (C * η) := by
    refine ⟨fun η (hη : 0 < η) => ?_, fun η (hη : 0 < η) => ?_⟩
    all_goals
      have hη' := hη.ne'
      have hC' := hC.ne'
      have df : HasDerivAt f (((C * η) ^ 2)⁻¹ • π' η) η := h.hasDerivAt η hη
      have dp : HasDerivAt π' (-(k ^ 2 * (C * η) ^ 2) • f η) η := h.hasDerivAt_flux η hη
      have da : HasDerivAt (fun η => C * η) C η := by
        simpa using (hasDerivAt_id η).const_mul C
    · refine (da.fun_mul df).congr_deriv ?_
      rw [smul_eq_mul]
      field_simp
    · refine ((df.const_mul C).fun_add (dp.fun_div da (mul_pos hC hη).ne')).congr_deriv ?_
      simp only [smul_eq_mul]
      field_simp
      ring
  have hsin : ∀ x : ℝ, HasDerivAt (fun η => Real.sin (k * η)) (k * Real.cos (k * x)) x :=
    fun x => by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul k).sin
  have hcos : ∀ x : ℝ, HasDerivAt (fun η => Real.cos (k * η)) (-(k * Real.sin (k * x))) x :=
    fun x => by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul k).cos
  have hs : IsOscillatorSolutionOn (fun _ => k ^ 2) (Ioi 0) (fun η => Real.sin (k * η))
      fun η => k * Real.cos (k * η) := by
    refine ⟨fun x _ => hsin x, fun x _ => ((hcos x).const_mul k).congr_deriv ?_⟩
    rw [smul_eq_mul]
    ring
  have hc : IsOscillatorSolutionOn (fun _ => k ^ 2) (Ioi 0) (fun η => Real.cos (k * η))
      fun η => -(k * Real.sin (k * η)) := by
    refine ⟨fun x _ => hcos x, fun x _ => ((hsin x).const_mul k).fun_neg.congr_deriv ?_⟩
    rw [smul_eq_mul]
    ring
  -- the two constant Wronskians with the sine and the cosine
  have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := one_pos
  set A := (C * 1 * f 1) * (k * Real.cos (k * 1))
    - (C * f 1 + π' 1 / (C * 1)) * Real.sin (k * 1) with hA
  set B := (C * 1 * f 1) * -(k * Real.sin (k * 1))
    - (C * f 1 + π' 1 / (C * 1)) * Real.cos (k * 1) with hB
  have hrep : ∀ η ∈ Ioi (0 : ℝ),
      k * (C * η * f η) = A * Real.cos (k * η) - B * Real.sin (k * η) := by
    intro η hη
    have w1 := hu.wronskian_eq hs isOpen_Ioi isPreconnected_Ioi h1 hη
    have w2 := hu.wronskian_eq hc isOpen_Ioi isPreconnected_Ioi h1 hη
    rw [← hA] at w1
    rw [← hB] at w2
    rw [w1, w2]
    linear_combination (-(k * (C * η * f η))) * Real.sin_sq_add_cos_sq (k * η)
  have hA0 : A = 0 := by
    have l1 : Tendsto (fun η => k * (C * η * f η)) (𝓝[>] 0) (𝓝 (k * (C * 0 * h₀))) :=
      (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C).mul h0).const_mul k
    have l2 : Tendsto (fun η => A * Real.cos (k * η) - B * Real.sin (k * η)) (𝓝[>] 0)
        (𝓝 (A * Real.cos (k * 0) - B * Real.sin (k * 0))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have := tendsto_nhds_unique (l1.congr' (eventually_nhdsWithin_of_forall hrep)) l2
    simpa using this.symm
  have hf : ∀ η ∈ Ioi (0 : ℝ), f η = -B / C * Real.sinc (k * η) := by
    intro η (hη : 0 < η)
    have e := hrep η hη
    rw [hA0, zero_mul, zero_sub] at e
    rw [Real.sinc_of_ne_zero (mul_ne_zero hk hη.ne')]
    have hC' := hC.ne'
    have hη' := hη.ne'
    field_simp
    linear_combination e
  have hB0 : -B / C = h₀ := by
    have l : Tendsto (fun η => -B / C * Real.sinc (k * η)) (𝓝[>] 0)
        (𝓝 (-B / C * Real.sinc (k * 0))) :=
      (Continuous.tendsto (continuous_const.mul
        (Real.continuous_sinc.comp (continuous_const.mul continuous_id))) 0).mono_left
        nhdsWithin_le_nhds
    rw [mul_zero, Real.sinc_zero, mul_one] at l
    exact tendsto_nhds_unique (l.congr' (eventually_nhdsWithin_of_forall
      fun η hη => (hf η hη).symm)) h0
  intro η hη
  rw [hf η hη, hB0, Real.sinc_of_ne_zero (mul_ne_zero hk (ne_of_gt hη))]

/-- The wave `h₀ sin(kη)/(kη)` does solve the equation and has the limit `h₀`. -/
theorem isFluxSolution_sin_div {C : ℝ} (hC : 0 < C) (hk : k ≠ 0) (h₀ : ℝ) :
    IsFluxSolutionOn (fun η => (linearScaleFactor C hC).toFun η ^ 2) (k ^ 2) (Ioi 0)
        (fun η => h₀ * (Real.sin (k * η) / (k * η)))
        (fun η => (C * η) ^ 2 * (h₀ * ((Real.cos (k * η) * k * (k * η)
          - Real.sin (k * η) * k) / (k * η) ^ 2))) ∧
      Tendsto (fun η => h₀ * (Real.sin (k * η) / (k * η))) (𝓝[>] 0) (𝓝 h₀) := by
  have hkη : ∀ η : ℝ, HasDerivAt (fun η => k * η) k η := fun η => by
    simpa using (hasDerivAt_id η).const_mul k
  constructor
  · refine ⟨fun η (hη : 0 < η) => ?_, fun η (hη : 0 < η) => ?_⟩
    all_goals
      have h1 : k * η ≠ 0 := mul_ne_zero hk hη.ne'
      have h2 : (C * η) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hC.ne' hη.ne')
    · refine (((hkη η).sin.fun_div (hkη η) h1).const_mul h₀).congr_deriv ?_
      change _ = ((C * η) ^ 2)⁻¹ • _
      rw [smul_eq_mul, inv_mul_cancel_left₀ h2]
    · have d1 : HasDerivAt (fun η => (C * η) ^ 2) (2 * C ^ 2 * η) η := by
        refine (((hasDerivAt_id η).const_mul C).fun_pow 2).congr_deriv ?_
        simp only [id_eq]
        push_cast
        ring
      have d2 := (((((hkη η).cos.mul_const k).fun_mul (hkη η)).fun_sub
        ((hkη η).sin.mul_const k)).fun_div ((hkη η).fun_pow 2)
        (pow_ne_zero 2 h1)).const_mul h₀
      refine (d1.fun_mul d2).congr_deriv ?_
      change _ = -(k ^ 2 * (C * η) ^ 2) • _
      rw [smul_eq_mul]
      have := hk
      have := hη.ne'
      push_cast
      field_simp
      ring
  · have l : Tendsto (fun η => h₀ * Real.sinc (k * η)) (𝓝[>] 0) (𝓝 (h₀ * Real.sinc (k * 0))) :=
      (Continuous.tendsto (continuous_const.mul
        (Real.continuous_sinc.comp (continuous_const.mul continuous_id))) 0).mono_left
        nhdsWithin_le_nhds
    rw [mul_zero, Real.sinc_zero, mul_one] at l
    refine l.congr' (eventually_nhdsWithin_of_forall fun η hη => ?_)
    rw [Real.sinc_of_ne_zero (mul_ne_zero hk (ne_of_gt hη))]

end PhysicsMath.Relativity.Cosmology
