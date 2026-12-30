module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.MatrixOperatorDerivative
public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.QuantumMechanics.DrivenSystems.Floquet

/-!
# Rabi's resonance

A spin with the level splitting `ħω₀` in a rotating field,

`H t = (ħω₀/2) σ_z + (ħΩ/2) (cos ωt σ_x + sin ωt σ_y)`.

In the frame that rotates with the field the Hamiltonian does not depend on the time, so the
propagator is explicit. The probability that a spin that starts up is down at the time `t` is

`Ω² / (Ω² + Δ²) · sin² (½ √(Ω² + Δ²) t)`,  `Δ = ω₀ - ω`.

At resonance, `Δ = 0`, even a weak field turns the spin over completely. The mean of this
probability over long times is a Lorentzian in `ω` with the half width `Ω` at half maximum.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian; its propagator solves
`iħ U' = H t U`, `U 0 = 1`.

## Inputs
A spin in a constant field and a rotating field. The rotating field is exact here, no
rotating-wave approximation is made.

## Main definitions
- `rabiHamiltonian ħ ω₀ Ω ω`, `rabiFrequency Δ Ω`

## Main results
- `propagator_rabiHamiltonian`: the propagator
- `rabi_transition_probability`: **Rabi's formula**
- `rabi_flip_at_resonance`: the flip is complete at `t = π / Ω`
- `tendsto_rabi_time_average`: the Lorentzian
- `rabi_energy_not_conserved_stroboscopically`: the energy is not conserved once per period

## Not covered
A linearly polarized field (which needs the rotating-wave approximation), relaxation and
dephasing.

## References
- I. I. Rabi, *Space Quantization in a Gyrating Magnetic Field*, Phys. Rev. **51**, 652 (1937)
-/

@[expose] public section

open Matrix Complex Filter intervalIntegral
open scoped InnerProductSpace Topology

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

/-- The matrix of the Hamiltonian of a spin in a rotating field. -/
noncomputable def rabiMatrix (ħ ω₀ Ω ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((ħ * ω₀ / 2 : ℝ) : ℂ) • pauliSigma 2
    + ((ħ * Ω / 2 : ℝ) : ℂ) • ((Real.cos (ω * t) : ℂ) • pauliSigma 0
      + (Real.sin (ω * t) : ℂ) • pauliSigma 1)

theorem isHermitian_rabiMatrix (ħ ω₀ Ω ω t : ℝ) : (rabiMatrix ħ ω₀ Ω ω t).IsHermitian := by
  have h : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := fun r => Complex.conj_ofReal r
  exact IsSelfAdjoint.add ((h _).smul (isHermitian_pauliSigma 2))
    ((h _).smul (IsSelfAdjoint.add ((h _).smul (isHermitian_pauliSigma 0))
      ((h _).smul (isHermitian_pauliSigma 1))))

/-- **The Hamiltonian** `(ħω₀/2) σ_z + (ħΩ/2)(cos ωt σ_x + sin ωt σ_y)`. -/
noncomputable def rabiHamiltonian (ħ ω₀ Ω ω : ℝ) :
    ℝ → Observable (EuclideanSpace ℂ (Fin 2)) := fun t =>
  ⟨toEuclideanCLM (𝕜 := ℂ) (rabiMatrix ħ ω₀ Ω ω t), by
    rw [selfAdjoint.mem_iff, ← map_star, star_eq_conjTranspose,
      (isHermitian_rabiMatrix ħ ω₀ Ω ω t).eq]⟩

/-- The Hamiltonian is continuous in time. -/
theorem continuous_rabiHamiltonian (ħ ω₀ Ω ω : ℝ) :
    Continuous fun t => (rabiHamiltonian ħ ω₀ Ω ω t :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  refine continuous_toEuclideanCLM ?_
  unfold rabiMatrix
  fun_prop

/-- The Hamiltonian has the period `2π/ω` of the field. -/
theorem periodic_rabiHamiltonian (ħ ω₀ Ω : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (rabiHamiltonian ħ ω₀ Ω ω) (2 * Real.pi / ω) := by
  intro t
  have h : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
    field_simp
  refine Subtype.ext ?_
  simp only [rabiHamiltonian, rabiMatrix, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The frequency `√(Ω² + Δ²)` of the Rabi oscillations. -/
noncomputable def rabiFrequency (Δ Ω : ℝ) : ℝ := √(Ω ^ 2 + Δ ^ 2)

theorem sq_rabiFrequency (Δ Ω : ℝ) : rabiFrequency Δ Ω ^ 2 = Ω ^ 2 + Δ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The function `sin (λt/2) / λ` of the rotating-frame propagator. -/
private noncomputable def rabiSine (lam t : ℝ) : ℝ := Real.sin (lam * t / 2) / lam

/-- The propagator: the rotation `e^{-iωt σ_z/2}` into the laboratory frame times the propagator
`cos (λt/2) - i sin (λt/2) (Ω σ_x + Δ σ_z) / λ` of the rotating frame. -/
noncomputable def rabiUnitary (ω₀ Ω ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let lam := rabiFrequency (ω₀ - ω) Ω
  !![cexp (-(I * ω * t / 2)), 0; 0, cexp (I * ω * t / 2)]
    * ((Real.cos (lam * t / 2) : ℂ) • 1
      - (I * (Real.sin (lam * t / 2) / lam : ℝ))
        • ((Ω : ℂ) • pauliSigma 0 + ((ω₀ - ω : ℝ) : ℂ) • pauliSigma 2))

/-- The entries of `rabiUnitary`. -/
private theorem rabiUnitary_eq (ω₀ Ω ω t : ℝ) :
    rabiUnitary ω₀ Ω ω t =
      !![cexp (-(I * ω * t / 2)) * (Real.cos (rabiFrequency (ω₀ - ω) Ω * t / 2)
            - I * (((ω₀ - ω : ℝ) : ℂ) * rabiSine (rabiFrequency (ω₀ - ω) Ω) t)),
          cexp (-(I * ω * t / 2))
            * (-(I * ((Ω : ℂ) * rabiSine (rabiFrequency (ω₀ - ω) Ω) t)));
        cexp (I * ω * t / 2) * (-(I * ((Ω : ℂ) * rabiSine (rabiFrequency (ω₀ - ω) Ω) t))),
          cexp (I * ω * t / 2) * (Real.cos (rabiFrequency (ω₀ - ω) Ω * t / 2)
            + I * (((ω₀ - ω : ℝ) : ℂ) * rabiSine (rabiFrequency (ω₀ - ω) Ω) t))] := by
  set lam := rabiFrequency (ω₀ - ω) Ω with hlam
  set c : ℂ := ((Real.cos (lam * t / 2) : ℝ) : ℂ) with hc
  set s : ℂ := ((rabiSine lam t : ℝ) : ℂ) with hs
  have h : (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        - (I * (Real.sin (lam * t / 2) / lam : ℝ))
          • ((Ω : ℂ) • pauliSigma 0 + ((ω₀ - ω : ℝ) : ℂ) • pauliSigma 2)
      = !![c - I * (((ω₀ - ω : ℝ) : ℂ) * s), -(I * ((Ω : ℂ) * s));
          -(I * ((Ω : ℂ) * s)), c + I * (((ω₀ - ω : ℝ) : ℂ) * s)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma, hs, rabiSine] <;> ring
  unfold rabiUnitary
  change !![cexp (-(I * ω * t / 2)), 0; 0, cexp (I * ω * t / 2)]
    * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (I * (Real.sin (lam * t / 2) / lam : ℝ))
      • ((Ω : ℂ) • pauliSigma 0 + ((ω₀ - ω : ℝ) : ℂ) • pauliSigma 2)) = _
  rw [h, mul_fin_two]
  simp only [zero_mul, add_zero, zero_add]

private theorem hasDerivAt_rabiCos (lam t : ℝ) :
    HasDerivAt (fun t => (Real.cos (lam * t / 2) : ℂ))
      (-((lam : ℂ) ^ 2 * rabiSine lam t / 2)) t := by
  have h := ((((hasDerivAt_id t).const_mul lam).div_const 2).cos).ofReal_comp
  refine h.congr_deriv ?_
  rcases eq_or_ne lam 0 with rfl | hl
  · simp
  · have : (lam : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
    simp only [rabiSine, id_eq]
    push_cast
    field_simp

private theorem hasDerivAt_mul_rabiSine {K lam : ℝ} (hK : lam = 0 → K = 0) (t : ℝ) :
    HasDerivAt (fun t => (K : ℂ) * rabiSine lam t)
      ((K : ℂ) * Real.cos (lam * t / 2) / 2) t := by
  rcases eq_or_ne lam 0 with hl | hl
  · simp only [hK hl, ofReal_zero, zero_mul, zero_div]
    exact hasDerivAt_const _ _
  have h := (((((hasDerivAt_id t).const_mul lam).div_const 2).sin).div_const lam).ofReal_comp
  refine (h.const_mul (K : ℂ)).congr_deriv ?_
  have : (lam : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
  simp only [id_eq]
  push_cast
  field_simp

/-- `rabiUnitary` solves `U' = -(i/ħ) H t U`. -/
private theorem hasDerivAt_rabiUnitary {ħ : ℝ} (hħ : ħ ≠ 0) (ω₀ Ω ω t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => rabiUnitary ω₀ Ω ω s i j)
      (((-(I / ħ)) • rabiMatrix ħ ω₀ Ω ω t * rabiUnitary ω₀ Ω ω t) i j) t := by
  set lam := rabiFrequency (ω₀ - ω) Ω with hlam
  set Δ := ω₀ - ω with hΔ
  have h0 : lam = 0 → Δ = 0 ∧ Ω = 0 := fun h => by
    have h1 := sq_rabiFrequency Δ Ω
    rw [← hlam, h] at h1
    constructor <;> nlinarith [sq_nonneg Δ, sq_nonneg Ω]
  have hsq : (lam : ℂ) ^ 2 = (Ω : ℂ) ^ 2 + (Δ : ℂ) ^ 2 := by
    rw [hlam]
    exact_mod_cast sq_rabiFrequency Δ Ω
  have hc := hasDerivAt_rabiCos lam t
  have hsΔ := hasDerivAt_mul_rabiSine (K := Δ) (fun h => (h0 h).1) t
  have hsΩ := hasDerivAt_mul_rabiSine (K := Ω) (fun h => (h0 h).2) t
  have he : ∀ a : ℂ, HasDerivAt (fun s : ℝ => cexp (a * s)) (cexp (a * t) * a) t := fun a => by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_mul a).cexp
  have hm : HasDerivAt (fun s : ℝ => cexp (-(I * ω * s / 2)))
      (cexp (-(I * ω * t / 2)) * (-(I * ω / 2))) t := by
    have e : ∀ s : ℝ, -(I * ω * s / 2) = -(I * ω / 2) * s := fun s => by ring
    simp only [e]
    exact he _
  have hp : HasDerivAt (fun s : ℝ => cexp (I * ω * s / 2))
      (cexp (I * ω * t / 2) * (I * ω / 2)) t := by
    have e : ∀ s : ℝ, I * ω * s / 2 = I * ω / 2 * s := fun s => by ring
    simp only [e]
    exact he _
  have hrot : cexp (-(I * ω * t)) * cexp (I * ω * t / 2) = cexp (-(I * ω * t / 2)) := by
    rw [← Complex.exp_add]
    ring_nf
  have hrot' : cexp (I * ω * t) * cexp (-(I * ω * t / 2)) = cexp (I * ω * t / 2) := by
    rw [← Complex.exp_add]
    ring_nf
  have hcos : (Real.cos (ω * t) : ℂ) - I * Real.sin (ω * t) = cexp (-(I * ω * t)) := by
    rw [show -(I * ω * t) = ((-(ω * t) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hsin : (Real.cos (ω * t) : ℂ) + I * Real.sin (ω * t) = cexp (I * ω * t) := by
    rw [show I * ω * t = ((ω * t : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin]
    ring
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
  have h01 : ((-(I / ħ)) • rabiMatrix ħ ω₀ Ω ω t) 0 1 = -(I * Ω / 2) * cexp (-(I * ω * t)) := by
    rw [← hcos]
    simp [rabiMatrix, pauliSigma]
    field_simp
    ring
  have h10 : ((-(I / ħ)) • rabiMatrix ħ ω₀ Ω ω t) 1 0 = -(I * Ω / 2) * cexp (I * ω * t) := by
    rw [← hsin]
    simp [rabiMatrix, pauliSigma]
    field_simp
  have h00 : ((-(I / ħ)) • rabiMatrix ħ ω₀ Ω ω t) 0 0 = -(I * ω₀ / 2) := by
    simp [rabiMatrix, pauliSigma]
    field_simp
  have h11 : ((-(I / ħ)) • rabiMatrix ħ ω₀ Ω ω t) 1 1 = I * ω₀ / 2 := by
    simp [rabiMatrix, pauliSigma]
    field_simp
  have hω₀ : (ω₀ : ℂ) = Δ + ω := by
    rw [hΔ]
    push_cast
    ring
  simp only [rabiUnitary_eq, ← hΔ, ← hlam]
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, h00, h01, h10, h11]
  · refine (hm.mul (hc.sub (hsΔ.const_mul I))).congr_deriv ?_
    simp only [Pi.sub_apply]
    rw [← hrot, hsq, hω₀]
    linear_combination (-(cexp (-(I * ω * t)) * cexp (I * ω * t / 2)
      * ((Ω : ℂ) ^ 2 * rabiSine lam t + (Δ : ℂ) ^ 2 * rabiSine lam t) / 2)) * I_sq
  · refine (hm.mul (hsΩ.const_mul I).neg).congr_deriv ?_
    simp only [Pi.neg_apply]
    rw [← hrot, hω₀]
    ring_nf
  · refine (hp.mul (hsΩ.const_mul I).neg).congr_deriv ?_
    simp only [Pi.neg_apply]
    rw [← hrot', hω₀]
    ring_nf
  · refine (hp.mul (hc.add (hsΔ.const_mul I))).congr_deriv ?_
    simp only [Pi.add_apply]
    rw [← hrot', hsq, hω₀]
    linear_combination (-(cexp (I * ω * t) * cexp (-(I * ω * t / 2))
      * ((Ω : ℂ) ^ 2 * rabiSine lam t + (Δ : ℂ) ^ 2 * rabiSine lam t) / 2)) * I_sq

/-- **The propagator of a spin in a rotating field.** -/
theorem propagator_rabiHamiltonian {ħ : ℝ} (hħ : ħ ≠ 0) (ω₀ Ω ω t : ℝ) :
    propagator ħ (rabiHamiltonian ħ ω₀ Ω ω) t
      = toEuclideanCLM (𝕜 := ℂ) (rabiUnitary ω₀ Ω ω t) := by
  refine (congrFun (eq_propagator (continuous_rabiHamiltonian ħ ω₀ Ω ω)
    (Y := fun t => toEuclideanCLM (𝕜 := ℂ) (rabiUnitary ω₀ Ω ω t)) ?_ fun s => ?_) t).symm
  · have h : rabiUnitary ω₀ Ω ω 0 = 1 := by
      ext i j
      rw [rabiUnitary_eq]
      fin_cases i <;> fin_cases j <;> simp [rabiSine]
    rw [h, map_one]
  · refine (hasDerivAt_toEuclideanCLM (hasDerivAt_rabiUnitary hħ ω₀ Ω ω s)).congr_deriv ?_
    rw [map_mul, map_smul]
    rfl

/-- The spin state up, `σ_z = 1`. -/
noncomputable def spinUp : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

/-- The spin state down, `σ_z = -1`. -/
noncomputable def spinDown : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

private theorem inner_single_toEuclideanCLM (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ⟪(EuclideanSpace.single i 1 : EuclideanSpace ℂ (Fin 2)),
        toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single j 1)⟫_ℂ = M i j := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  change (M *ᵥ Pi.single j 1) i = M i j
  rw [mulVec_single_one]
  rfl

/-- **Rabi's formula**: the probability of the spin flip at the time `t` is
`Ω² / (Ω² + Δ²) · sin² (½ √(Ω² + Δ²) t)` with the detuning `Δ = ω₀ - ω`. -/
theorem rabi_transition_probability {ħ : ℝ} (hħ : ħ ≠ 0) (ω₀ Ω ω t : ℝ) :
    ‖⟪spinDown, propagator ħ (rabiHamiltonian ħ ω₀ Ω ω) t spinUp⟫_ℂ‖ ^ 2
      = Ω ^ 2 / (Ω ^ 2 + (ω₀ - ω) ^ 2)
        * Real.sin (rabiFrequency (ω₀ - ω) Ω * t / 2) ^ 2 := by
  have h1 : ‖cexp (I * ω * t / 2)‖ = 1 := by
    rw [show I * ω * t / 2 = ((ω * t / 2 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have h2 : rabiUnitary ω₀ Ω ω t 1 0
      = cexp (I * ω * t / 2) * (-(I * ((Ω : ℂ) * rabiSine (rabiFrequency (ω₀ - ω) Ω) t))) := by
    rw [rabiUnitary_eq]
    rfl
  rw [spinDown, spinUp, propagator_rabiHamiltonian hħ, inner_single_toEuclideanCLM, h2, norm_mul,
    h1, one_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, ← ofReal_mul, norm_real,
    Real.norm_eq_abs, sq_abs, rabiSine, ← sq_rabiFrequency]
  ring

/-- **At resonance the flip is complete** at `t = π/Ω`, however weak the field is. -/
theorem rabi_flip_at_resonance {ħ Ω : ℝ} (hħ : ħ ≠ 0) (hΩ : Ω ≠ 0) (ω : ℝ) :
    ‖⟪spinDown, propagator ħ (rabiHamiltonian ħ ω Ω ω) (Real.pi / Ω) spinUp⟫_ℂ‖ ^ 2 = 1 := by
  have h : rabiFrequency 0 Ω = |Ω| := by
    rw [rabiFrequency, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  rw [rabi_transition_probability hħ, sub_self, h, zero_pow two_ne_zero, add_zero,
    div_self (pow_ne_zero 2 hΩ), one_mul]
  rcases abs_cases Ω with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e, show Ω * (Real.pi / Ω) / 2 = Real.pi / 2 by field_simp, Real.sin_pi_div_two, one_pow]
  · rw [e, show -Ω * (Real.pi / Ω) / 2 = -(Real.pi / 2) by field_simp, Real.sin_neg,
      Real.sin_pi_div_two]
    norm_num

/-- The mean of `sin² (λt/2)` over long times is `1/2`. -/
private theorem tendsto_average_sin_sq {lam : ℝ} (hl : lam ≠ 0) :
    Tendsto (fun τ : ℝ => τ⁻¹ * ∫ t in (0 : ℝ)..τ, Real.sin (lam * t / 2) ^ 2) atTop
      (𝓝 (1 / 2)) := by
  have hint : ∀ τ : ℝ, ∫ t in (0 : ℝ)..τ, Real.sin (lam * t / 2) ^ 2
      = τ / 2 - Real.sin (lam * τ) / (2 * lam) := fun τ => by
    have hd : ∀ t : ℝ, HasDerivAt (fun t => t / 2 - Real.sin (lam * t) / (2 * lam))
        (Real.sin (lam * t / 2) ^ 2) t := fun t => by
      refine (((hasDerivAt_id t).div_const 2).sub
        ((((hasDerivAt_id t).const_mul lam).sin).div_const (2 * lam))).congr_deriv ?_
      have h := Real.cos_two_mul' (lam * t / 2)
      rw [show 2 * (lam * t / 2) = lam * t by ring] at h
      simp only [id_eq, h, Real.cos_sq']
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t => Real.sin (lam * t / 2) ^ 2).intervalIntegrable _ _)]
    simp
  have h0 : Tendsto (fun τ : ℝ => τ⁻¹ * (Real.sin (lam * τ) / (2 * lam))) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.zero_mul_isBoundedUnder_le ?_
    refine isBoundedUnder_of ⟨1 / |2 * lam|, fun τ => ?_⟩
    rw [Function.comp_apply, Real.norm_eq_abs, abs_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
  have h := h0.const_sub (1 / 2)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with τ hτ
  rw [hint]
  field_simp

/-- **The resonance line**: the flip probability, averaged over long times, is the Lorentzian
`Ω² / (2 (Ω² + (ω₀ - ω)²))` in the frequency `ω` of the field. -/
theorem tendsto_rabi_time_average {ħ : ℝ} (hħ : ħ ≠ 0) (ω₀ Ω ω : ℝ) :
    Tendsto (fun τ : ℝ => τ⁻¹ * ∫ t in (0 : ℝ)..τ,
        ‖⟪spinDown, propagator ħ (rabiHamiltonian ħ ω₀ Ω ω) t spinUp⟫_ℂ‖ ^ 2) atTop
      (𝓝 (Ω ^ 2 / (2 * (Ω ^ 2 + (ω₀ - ω) ^ 2)))) := by
  simp only [rabi_transition_probability hħ, intervalIntegral.integral_const_mul]
  rcases eq_or_ne (rabiFrequency (ω₀ - ω) Ω) 0 with h | h
  · have h1 : Ω ^ 2 + (ω₀ - ω) ^ 2 = 0 := by rw [← sq_rabiFrequency, h, zero_pow two_ne_zero]
    simp [h1]
  have h2 := (tendsto_average_sin_sq h).const_mul (Ω ^ 2 / (Ω ^ 2 + (ω₀ - ω) ^ 2))
  rw [div_mul_div_comm, mul_one, mul_comm _ (2 : ℝ)] at h2
  exact h2.congr fun τ => by ring

/-- **The energy is not conserved once per period.** At resonance with `ω = 2Ω` the period of the
field is `π/Ω`, the flip is complete after one period, and the energy of a spin that starts up has
changed its sign. -/
theorem rabi_energy_not_conserved_stroboscopically {ħ Ω : ℝ} (hħ : ħ ≠ 0) (hΩ : Ω ≠ 0) :
    let Ham := rabiHamiltonian ħ (2 * Ω) Ω (2 * Ω)
    Function.Periodic Ham (Real.pi / Ω) ∧
      expectation (Ham 0 : _ →L[ℂ] _) spinUp = ħ * Ω ∧
      expectation (Ham (Real.pi / Ω) : _ →L[ℂ] _) (propagator ħ Ham (Real.pi / Ω) spinUp)
        = -(ħ * Ω) := by
  intro Ham
  have hper : Function.Periodic Ham (Real.pi / Ω) := by
    have h := periodic_rabiHamiltonian ħ (2 * Ω) Ω (mul_ne_zero two_ne_zero hΩ)
    rwa [show 2 * Real.pi / (2 * Ω) = Real.pi / Ω by field_simp] at h
  have hsin : Real.sin (|Ω| * (Real.pi / Ω) / 2) ^ 2 = 1
      ∧ Real.cos (|Ω| * (Real.pi / Ω) / 2) = 0 := by
    rcases abs_cases Ω with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e, show Ω * (Real.pi / Ω) / 2 = Real.pi / 2 by field_simp]
      simp
    · rw [e, show -Ω * (Real.pi / Ω) / 2 = -(Real.pi / 2) by field_simp]
      simp
  have hfreq : rabiFrequency (2 * Ω - 2 * Ω) Ω = |Ω| := by
    rw [rabiFrequency, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  have h0 : expectation (Ham 0 : _ →L[ℂ] _) spinUp = ħ * Ω := by
    change (⟪spinUp, toEuclideanCLM (𝕜 := ℂ) (rabiMatrix ħ (2 * Ω) Ω (2 * Ω) 0) spinUp⟫_ℂ).re = _
    rw [spinUp, inner_single_toEuclideanCLM]
    simp [rabiMatrix, pauliSigma]
    ring
  refine ⟨hper, h0, ?_⟩
  set c : ℂ := rabiUnitary (2 * Ω) Ω (2 * Ω) (Real.pi / Ω) 1 0 with hc
  have hstate : propagator ħ Ham (Real.pi / Ω) spinUp = c • spinDown := by
    have h00 : rabiUnitary (2 * Ω) Ω (2 * Ω) (Real.pi / Ω) 0 0 = 0 := by
      rw [rabiUnitary_eq]
      simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one, hfreq, hsin.2]
      simp
    change propagator ħ (rabiHamiltonian ħ (2 * Ω) Ω (2 * Ω)) (Real.pi / Ω) spinUp = _
    rw [propagator_rabiHamiltonian hħ, spinUp, spinDown]
    ext i
    change (rabiUnitary (2 * Ω) Ω (2 * Ω) (Real.pi / Ω) *ᵥ Pi.single 0 1) i = _
    rw [mulVec_single_one]
    fin_cases i <;> simp [h00, hc]
  have hnorm : ‖c‖ ^ 2 = 1 := by
    have h := rabi_flip_at_resonance hħ hΩ (2 * Ω)
    change ‖⟪spinDown, propagator ħ Ham (Real.pi / Ω) spinUp⟫_ℂ‖ ^ 2 = 1 at h
    rw [hstate, inner_smul_right, inner_self_eq_norm_sq_to_K, spinDown, PiLp.norm_single,
      norm_one] at h
    simpa using h
  have h1 : expectation (Ham 0 : _ →L[ℂ] _) spinDown = -(ħ * Ω) := by
    change (⟪spinDown, toEuclideanCLM (𝕜 := ℂ) (rabiMatrix ħ (2 * Ω) Ω (2 * Ω) 0)
      spinDown⟫_ℂ).re = _
    rw [spinDown, inner_single_toEuclideanCLM]
    simp [rabiMatrix, pauliSigma]
    ring
  have hT : Ham (Real.pi / Ω) = Ham 0 := by simpa using hper 0
  rw [hT, hstate, expectation, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_mul', ← ofReal_pow, hnorm, ofReal_one, one_mul]
  exact h1

end PhysicsMath.QuantumMechanics.DrivenSystems
