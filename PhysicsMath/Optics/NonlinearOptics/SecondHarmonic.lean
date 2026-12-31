module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import PhysicsMath.Mathematics.AutonomousUniqueness
public import PhysicsMath.Mathematics.ConstantOfDerivZero
public import PhysicsMath.Mathematics.Tanhc

/-!
# Second harmonic generation

A wave of frequency `ω` with the slowly varying amplitude `A₁(z)` and its second harmonic with the
amplitude `A₂(z)` obey `A₁' = iκ A₂ Ā₁ e^{-iΔz}` and `A₂' = iκ A₁² e^{iΔz}`, where
`Δ = 2k(ω) - k(2ω)` is the mismatch of the wave numbers.

## Physical assumptions
The **equations for slowly varying amplitudes** of two plane waves in a medium with a polarization
of second order are an input. They are an approximation of Maxwell's equations that neglects the
second derivatives of the amplitudes, the backward waves and the other harmonics, and they are
normalized so that `|A₁|² + |A₂|²` is proportional to the energy flux.

## Main results
- `IsSecondHarmonic.energy_eq`: conservation of energy
- `IsSecondHarmonic.hamiltonian_eq`: a second conserved quantity
- `isSecondHarmonic_complete`, `IsSecondHarmonic.eq_complete`, `tendsto_complete`: for `Δ = 0`
  the pump is converted completely
- `normSq_undepleted`: without depletion `|A₂|² = κ²|A₀|⁴L² sinc²(ΔL/2)`

## References
- J. A. Armstrong, N. Bloembergen, J. Ducuing, P. S. Pershan, *Interactions between Light Waves in
  a Nonlinear Dielectric*, Phys. Rev. **127**, 1918 (1962)
- P. A. Franken, A. E. Hill, C. W. Peters, G. Weinreich, *Generation of Optical Harmonics*,
  Phys. Rev. Lett. **7**, 118 (1961)
-/

@[expose] public section

open Complex Filter PhysicsMath.Mathematics
open scoped ComplexConjugate Topology ContDiff

namespace PhysicsMath.Optics.NonlinearOptics

/-- The phase factor `e^{iΔz}` of the mismatch of the wave numbers. -/
noncomputable def mismatchPhase (Δ z : ℝ) : ℂ := Complex.exp (Complex.I * Δ * z)

theorem hasDerivAt_mismatchPhase (Δ z : ℝ) :
    HasDerivAt (mismatchPhase Δ) (Complex.I * Δ * mismatchPhase Δ z) z := by
  have h := ((hasDerivAt_id z).ofReal_comp.const_mul (Complex.I * Δ)).cexp
  simp only [id_eq, Complex.ofReal_one, mul_one] at h
  exact h.congr_deriv (mul_comm _ _)

theorem conj_mismatchPhase (Δ z : ℝ) : conj (mismatchPhase Δ z) = mismatchPhase (-Δ) z := by
  rw [mismatchPhase, mismatchPhase, ← Complex.exp_conj]
  simp

/-- The **equations of second harmonic generation** for the amplitudes of the fundamental wave
`A₁` and of the second harmonic `A₂`. -/
structure IsSecondHarmonic (κ Δ : ℝ) (A₁ A₂ : ℝ → ℂ) : Prop where
  /-- `A₁' = iκ A₂ Ā₁ e^{-iΔz}`. -/
  fundamental : ∀ z, HasDerivAt A₁
    (Complex.I * κ * A₂ z * conj (A₁ z) * conj (mismatchPhase Δ z)) z
  /-- `A₂' = iκ A₁² e^{iΔz}`. -/
  harmonic : ∀ z, HasDerivAt A₂ (Complex.I * κ * A₁ z ^ 2 * mismatchPhase Δ z) z

variable {κ Δ : ℝ} {A₁ A₂ : ℝ → ℂ}

/-- The derivative of `|f|²` is `2 Re (f̄ f')`. -/
theorem hasDerivAt_normSq_comp {f : ℝ → ℂ} {f' : ℂ} {z : ℝ} (hf : HasDerivAt f f' z) :
    HasDerivAt (fun z => normSq (f z)) (2 * (conj (f z) * f').re) z := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt z hf
  have him := imCLM.hasFDerivAt.comp_hasDerivAt z hf
  have h := (hre.mul hre).add (him.mul him)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    simp [normSq_apply])).congr_deriv ?_
  simp only [reCLM_apply, imCLM_apply, Function.comp_apply, mul_re, conj_re, conj_im]
  ring

/-- **Conservation of energy**: `|A₁|² + |A₂|²` is constant. -/
theorem IsSecondHarmonic.energy_eq (h : IsSecondHarmonic κ Δ A₁ A₂) (z w : ℝ) :
    normSq (A₁ z) + normSq (A₂ z) = normSq (A₁ w) + normSq (A₂ w) := by
  have hd : ∀ z, HasDerivAt (fun z => normSq (A₁ z) + normSq (A₂ z)) 0 z := by
    intro z
    refine ((hasDerivAt_normSq_comp (h.fundamental z)).add
      (hasDerivAt_normSq_comp (h.harmonic z))).congr_deriv ?_
    have e : conj (A₁ z) * (Complex.I * κ * A₂ z * conj (A₁ z) * conj (mismatchPhase Δ z))
        = -conj (conj (A₂ z) * (Complex.I * κ * A₁ z ^ 2 * mismatchPhase Δ z)) := by
      simp only [map_mul, map_pow, conj_conj, conj_I, conj_ofReal]
      ring
    rw [e, neg_re, conj_re]
    ring
  exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) z w

/-- The second conserved quantity `κ Re (A₁² Ā₂ e^{iΔz}) - (Δ/2)|A₂|²`. -/
noncomputable def harmonicHamiltonian (κ Δ : ℝ) (A₁ A₂ : ℝ → ℂ) (z : ℝ) : ℝ :=
  κ * (A₁ z ^ 2 * conj (A₂ z) * mismatchPhase Δ z).re - Δ / 2 * normSq (A₂ z)

/-- **The second conserved quantity** is constant. -/
theorem IsSecondHarmonic.hamiltonian_eq (h : IsSecondHarmonic κ Δ A₁ A₂) (z w : ℝ) :
    harmonicHamiltonian κ Δ A₁ A₂ z = harmonicHamiltonian κ Δ A₁ A₂ w := by
  have hd : ∀ z, HasDerivAt (harmonicHamiltonian κ Δ A₁ A₂) 0 z := by
    intro z
    set e := mismatchPhase Δ z with he
    have h2 := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z (h.harmonic z)
    have hw := (((h.fundamental z).pow 2).mul h2).mul (hasDerivAt_mismatchPhase Δ z)
    have hr := reCLM.hasFDerivAt.comp_hasDerivAt z hw
    have hf := (hr.const_mul κ).sub ((hasDerivAt_normSq_comp (h.harmonic z)).const_mul (Δ / 2))
    refine hf.congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, ContinuousLinearEquiv.coe_coe,
      conjCLE_apply, reCLM_apply]
    rw [← he]
    have unit : conj e * e = 1 := by
      rw [← normSq_eq_conj_mul_self, he, mismatchPhase, normSq_eq_norm_sq, Complex.norm_exp]
      simp
    set a := A₁ z
    set b := A₂ z
    set w := a ^ 2 * conj b * e with hw'
    set R : ℝ := κ * (2 * normSq a * normSq b - normSq a ^ 2) with hR
    have key : ((2 : ℕ) * a ^ (2 - 1) * (Complex.I * κ * b * conj a * conj e) * conj b
          + a ^ 2 * conj (Complex.I * κ * a ^ 2 * e)) * e
        + a ^ 2 * conj b * (Complex.I * Δ * e)
        = Complex.I * (R + Δ * w) := by
      simp only [map_mul, map_pow, conj_I, conj_ofReal, hR, hw']
      push_cast
      rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
      linear_combination (2 * Complex.I * κ * a * conj a * b * conj b
        - Complex.I * κ * a ^ 2 * conj a ^ 2) * unit
    have im : (conj b * (Complex.I * κ * a ^ 2 * e)).re = -(κ * w.im) := by
      have : conj b * (Complex.I * κ * a ^ 2 * e) = (κ : ℂ) * (Complex.I * w) := by
        rw [hw']
        ring
      rw [this, re_ofReal_mul, I_mul_re, mul_neg]
    rw [key, im, I_mul_re, add_im, ofReal_im, im_ofReal_mul]
    ring
  exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) z w

/-! ### Perfect phase matching -/

/-- The pump `A₀ sech (κA₀z)` of complete conversion. -/
noncomputable def pumpProfile (κ A₀ z : ℝ) : ℂ := ((A₀ * (Real.cosh (κ * A₀ * z))⁻¹ : ℝ) : ℂ)

/-- The second harmonic `iA₀ tanh (κA₀z)`. -/
noncomputable def harmonicProfile (κ A₀ z : ℝ) : ℂ :=
  Complex.I * ((A₀ * Real.tanh (κ * A₀ * z) : ℝ) : ℂ)

/-- **Complete conversion**: for `Δ = 0` the fields `A₀ sech (κA₀z)` and `iA₀ tanh (κA₀z)` solve
the equations. -/
theorem isSecondHarmonic_complete (κ A₀ : ℝ) :
    IsSecondHarmonic κ 0 (pumpProfile κ A₀) (harmonicProfile κ A₀) := by
  have hm : ∀ z, mismatchPhase 0 z = 1 := fun z => by simp [mismatchPhase]
  have hu : ∀ z, HasDerivAt (fun z => κ * A₀ * z) (κ * A₀) z := fun z => by
    simpa using (hasDerivAt_id z).const_mul (κ * A₀)
  constructor <;> intro z
  · have h := (((hasDerivAt_inv_cosh _).comp z (hu z)).const_mul A₀).ofReal_comp
    refine h.congr_deriv ?_
    rw [hm, map_one, mul_one, pumpProfile, harmonicProfile, conj_ofReal, Real.tanh_eq_sinh_div_cosh]
    have hI := Complex.I_sq
    have c : (Complex.cosh ((κ : ℂ) * A₀ * z)) ≠ 0 := by
      have := ofReal_ne_zero.2 (Real.cosh_pos (κ * A₀ * z)).ne'
      simpa using this
    push_cast
    field_simp
    rw [hI]
    ring
  · have h := ((((hasDerivAt_tanh_one_sub_sq _).comp z (hu z)).const_mul A₀).ofReal_comp).const_mul
      Complex.I
    refine h.congr_deriv ?_
    have e : 1 - Real.tanh (κ * A₀ * z) ^ 2 = (Real.cosh (κ * A₀ * z))⁻¹ ^ 2 := by
      have c := (Real.cosh_pos (κ * A₀ * z)).ne'
      have h := Real.cosh_sq_sub_sinh_sq (κ * A₀ * z)
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp
      linear_combination h
    rw [hm, mul_one, pumpProfile, e]
    push_cast
    ring

/-- The right side of the equations for `Δ = 0` as a vector field on `ℂ × ℂ`. -/
private noncomputable def shgField (κ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.I * κ * p.2 * conj p.1, Complex.I * κ * p.1 ^ 2)

private theorem contDiff_shgField (κ : ℝ) : ContDiff ℝ 1 (shgField κ) := by
  have hc : ContDiff ℝ 1 fun p : ℂ × ℂ => conj p.1 := conjCLE.contDiff.comp contDiff_fst
  exact ((contDiff_const.mul contDiff_snd).mul hc).prodMk
    (contDiff_const.mul (contDiff_fst.pow 2))

/-- **There is no other solution**: for `Δ = 0` a solution that starts with `A₁ = A₀` and
`A₂ = 0` is the one of complete conversion. -/
theorem IsSecondHarmonic.eq_complete {A₀ : ℝ} (h : IsSecondHarmonic κ 0 A₁ A₂) (h1 : A₁ 0 = A₀)
    (h2 : A₂ 0 = 0) : A₁ = pumpProfile κ A₀ ∧ A₂ = harmonicProfile κ A₀ := by
  have flow : ∀ {B₁ B₂ : ℝ → ℂ}, IsSecondHarmonic κ 0 B₁ B₂ →
      ∀ z, HasDerivAt (fun z => (B₁ z, B₂ z)) (shgField κ (B₁ z, B₂ z)) z := by
    intro B₁ B₂ hB z
    have hm : mismatchPhase 0 z = 1 := by simp [mismatchPhase]
    have a := hB.fundamental z
    have b := hB.harmonic z
    rw [hm, map_one, mul_one] at a
    rw [hm, mul_one] at b
    exact a.prodMk b
  have e := eq_of_hasDerivAt_contDiff (contDiff_shgField κ) (flow h)
    (flow (isSecondHarmonic_complete κ A₀)) (t₀ := 0) (by
      simp [h1, h2, pumpProfile, harmonicProfile])
  exact ⟨funext fun z => congrArg Prod.fst (congrFun e z),
    funext fun z => congrArg Prod.snd (congrFun e z)⟩

/-- **The conversion is complete** far along the crystal: the fundamental wave disappears and the
second harmonic carries the whole energy. -/
theorem tendsto_complete {κ A₀ : ℝ} (h : 0 < κ * A₀) :
    Tendsto (fun z => normSq (pumpProfile κ A₀ z)) atTop (𝓝 0) ∧
      Tendsto (fun z => normSq (harmonicProfile κ A₀ z)) atTop (𝓝 (A₀ ^ 2)) := by
  have hu : Tendsto (fun z => κ * A₀ * z) atTop atTop := tendsto_id.const_mul_atTop h
  have hsq : Tendsto (fun z => Real.tanh (κ * A₀ * z) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_tanh_atTop.comp hu).pow 2
  have hh : ∀ z, normSq (harmonicProfile κ A₀ z) = A₀ ^ 2 * Real.tanh (κ * A₀ * z) ^ 2 := by
    intro z
    rw [harmonicProfile, map_mul, normSq_I, one_mul, normSq_ofReal]
    ring
  have h2 : Tendsto (fun z => normSq (harmonicProfile κ A₀ z)) atTop (𝓝 (A₀ ^ 2)) := by
    simp only [hh]
    simpa using hsq.const_mul (A₀ ^ 2)
  refine ⟨?_, h2⟩
  have he : ∀ z, normSq (pumpProfile κ A₀ z) = A₀ ^ 2 - normSq (harmonicProfile κ A₀ z) := by
    intro z
    have e := (isSecondHarmonic_complete κ A₀).energy_eq z 0
    have z0 : normSq (pumpProfile κ A₀ 0) + normSq (harmonicProfile κ A₀ 0) = A₀ ^ 2 := by
      simp [pumpProfile, harmonicProfile, sq]
    linarith
  simp only [he]
  have h3 := h2.const_sub (A₀ ^ 2)
  rwa [sub_self] at h3

/-! ### Without depletion of the pump -/

/-- **Without depletion**, with a constant pump `A₀` and no second harmonic at the start,
`|A₂(L)|² = κ²|A₀|⁴L² (sin(ΔL/2)/(ΔL/2))²`. -/
theorem normSq_undepleted {κ Δ : ℝ} {A₀ : ℂ} {A₂ : ℝ → ℂ}
    (h : ∀ z, HasDerivAt A₂ (Complex.I * κ * A₀ ^ 2 * mismatchPhase Δ z) z) (h0 : A₂ 0 = 0)
    (L : ℝ) : normSq (A₂ L) = κ ^ 2 * normSq A₀ ^ 2 * L ^ 2 * Real.sinc (Δ * L / 2) ^ 2 := by
  by_cases hΔ : Δ = 0
  · subst hΔ
    have hd : ∀ z, HasDerivAt (fun z : ℝ => A₂ z - Complex.I * κ * A₀ ^ 2 * z) 0 z := by
      intro z
      refine ((h z).sub ((hasDerivAt_id z).ofReal_comp.const_mul
        (Complex.I * κ * A₀ ^ 2))).congr_deriv ?_
      simp [mismatchPhase]
    have e := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
      (fun z => (hd z).deriv) L 0
    simp only [h0, Complex.ofReal_zero, mul_zero, sub_zero, sub_eq_zero] at e
    rw [e, zero_mul, zero_div, Real.sinc_zero]
    simp only [map_mul, map_pow, normSq_I, normSq_ofReal]
    ring
  have hΔ' : (Δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hΔ
  have hd : ∀ z, HasDerivAt (fun z => A₂ z - κ * A₀ ^ 2 / Δ * mismatchPhase Δ z) 0 z := by
    intro z
    refine ((h z).sub ((hasDerivAt_mismatchPhase Δ z).const_mul
      (κ * A₀ ^ 2 / Δ))).congr_deriv ?_
    field_simp
    ring
  have e := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) L 0
  have m0 : mismatchPhase Δ 0 = 1 := by simp [mismatchPhase]
  simp only [h0, m0, mul_one, zero_sub] at e
  have eA : A₂ L = κ * A₀ ^ 2 / Δ * (mismatchPhase Δ L - 1) := by
    linear_combination e
  have hn : normSq (mismatchPhase Δ L - 1) = 4 * Real.sin (Δ * L / 2) ^ 2 := by
    have em : mismatchPhase Δ L = Complex.exp (((Δ * L : ℝ) : ℂ) * Complex.I) := by
      rw [mismatchPhase]
      congr 1
      push_cast
      ring
    have hc : Real.cos (Δ * L) = 1 - 2 * Real.sin (Δ * L / 2) ^ 2 := by
      have h := Real.cos_two_mul' (Δ * L / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h
      rw [h]
      linear_combination Real.cos_sq_add_sin_sq (Δ * L / 2)
    rw [em, normSq_apply, sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, one_re,
      one_im, sub_zero]
    linear_combination Real.sin_sq_add_cos_sq (Δ * L) - 2 * hc
  rw [eA, map_mul, map_div₀, map_mul, map_pow, normSq_ofReal, normSq_ofReal, hn]
  by_cases hL : L = 0
  · simp [hL]
  rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero hΔ hL) two_ne_zero)]
  field_simp
  ring

end PhysicsMath.Optics.NonlinearOptics
