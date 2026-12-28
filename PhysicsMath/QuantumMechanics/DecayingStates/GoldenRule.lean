module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import PhysicsMath.QuantumMechanics.DecayingStates.WeakCoupling

/-!
# Fermi's golden rule

One discrete level coupled to a continuum with the spectral density `J`:
`∫ |g(x)|² f(E(x)) dμ = ∫ J(E) f(E) dE`. If `J` is continuous and the memory kernel is integrable,
Fourier inversion gives `2 Re G = 2πħ J(ε₀)`. Hence in the limit of weak coupling the probability
to stay in the level is

`|a(τ/λ²)|² → e^{-(2π/ħ) J(ε₀) τ} |a(0)|²`,

a decay with the rate `(2π/ħ) λ² J(ε₀)`: the density of the coupling to the states of the same
energy.

## Physical assumptions
The Schrödinger equation; the Hamiltonian of `Basic.lean` is an input.

## Main definitions
- `FriedrichsModel.HasSpectralDensity`

## Main results
- `FriedrichsModel.two_mul_re_integral_kernelEntry`: **`2 Re G = 2πħ J(ε₀)`**
- `FriedrichsModel.tendsto_norm_sq_amplitude`: **Fermi's golden rule**

## References
- P. A. M. Dirac, *The quantum theory of the emission and absorption of radiation*, Proc. R. Soc.
  Lond. A **114**, 243 (1927)
- V. Weisskopf, E. Wigner, *Berechnung der natürlichen Linienbreite auf Grund der Diracschen
  Lichttheorie*, Z. Phys. **63**, 54 (1930)
- L. van Hove, *Quantum-mechanical perturbations giving rise to a statistical transport equation*,
  Physica **21**, 517 (1954)
-/

@[expose] public section

open MeasureTheory Complex ContinuousLinearMap Filter Set
open scoped InnerProductSpace ComplexConjugate Topology Real FourierTransform

namespace PhysicsMath.QuantumMechanics.DecayingStates

open Foundations

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

namespace FriedrichsModel

variable (M : FriedrichsModel Unit X μ) (ħ : ℝ)

/-- The coupling to the continuum has the **spectral density** `J`:
`∫ |g(x)|² f(E(x)) dμ = ∫ J(E) f(E) dE` for every bounded continuous `f`. -/
structure HasSpectralDensity (J : ℝ → ℝ) : Prop where
  continuous : Continuous J
  integrable : Integrable J
  integral_eq : ∀ f : ℝ → ℂ, Continuous f → (∃ C, ∀ e, ‖f e‖ ≤ C) →
    ∫ x, (‖M.form () x‖ ^ 2 : ℂ) * f (M.energy x) ∂μ = ∫ e, (J e : ℂ) * f e

variable {M ħ} {J : ℝ → ℝ}

/-- The kernel of one level is the Fourier transform of the spectral density. -/
theorem kernelEntry_eq_fourier (hħ : 0 < ħ) (hJ : M.HasSpectralDensity J) (u : ℝ) :
    M.kernelEntry ħ u () () = 𝓕 (fun ω => (J (M.level + ω) : ℂ)) (u / (2 * π * ħ)) := by
  set f : ℝ → ℂ := fun e => cexp ((-((e - M.level) * u / ħ) : ℝ) * I) with hf
  have h1 : M.kernelEntry ħ u () () = ∫ x, (‖M.form () x‖ ^ 2 : ℂ) * f (M.energy x) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hf, conj_mul']
  have h2 := hJ.integral_eq f (by fun_prop) ⟨1, fun e => (norm_exp_ofReal_mul_I _).le⟩
  rw [h1, h2, Real.fourier_real_eq_integral_exp_smul,
    ← integral_add_left_eq_self (fun e => (J e : ℂ) * f e) M.level]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have : -2 * π * ω * (u / (2 * π * ħ)) = -((M.level + ω - M.level) * u / ħ) := by
    have := Real.pi_ne_zero
    field_simp
    ring
  simp only [hf, smul_eq_mul, this]
  ring

theorem kernelEntry_neg (u : ℝ) :
    M.kernelEntry ħ (-u) () () = conj (M.kernelEntry ħ u () ()) := by
  rw [kernelEntry, kernelEntry, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [map_mul, map_mul, conj_conj, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I,
    mul_comm (M.form () x)]
  congr 2
  push_cast
  ring

theorem kernel_single (u : ℝ) :
    M.kernel ħ u (EuclideanSpace.single () 1) () = M.kernelEntry ħ u () () := by
  simp [kernel_apply]

theorem integrableOn_kernelEntry (hK : IntegrableOn (M.kernel ħ) (Ioi 0)) :
    IntegrableOn (fun u => M.kernelEntry ħ u () ()) (Ioi 0) := by
  have := (EuclideanSpace.proj (𝕜 := ℂ) ()).integrable_comp
    ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ Unit)
      (EuclideanSpace.single () 1)).integrable_comp hK)
  refine this.congr (ae_of_all _ fun u => ?_)
  exact kernel_single u

theorem decayIntegral_apply (hK : IntegrableOn (M.kernel ħ) (Ioi 0))
    (a : EuclideanSpace ℂ Unit) :
    M.decayIntegral ħ a = (∫ u in Ioi 0, M.kernelEntry ħ u () ()) • a := by
  ext ⟨⟩
  have h1 : M.decayIntegral ħ a = ∫ u in Ioi 0, M.kernel ħ u a :=
    ContinuousLinearMap.integral_apply hK a
  have h2 : (∫ u in Ioi 0, M.kernel ħ u a) () = ∫ u in Ioi 0, M.kernel ħ u a () :=
    ((EuclideanSpace.proj (𝕜 := ℂ) ()).integral_comp_comm
      ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ Unit) a).integrable_comp hK)).symm
  rw [h1, h2, PiLp.smul_apply, smul_eq_mul, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp [kernel_apply]

/-- **`2 Re G = 2πħ J(ε₀)`**: the integral of the memory kernel is given by the spectral density
at the energy of the level. -/
theorem two_mul_re_integral_kernelEntry (hħ : 0 < ħ) (hJ : M.HasSpectralDensity J)
    (hK : IntegrableOn (M.kernel ħ) (Ioi 0)) :
    2 * (∫ u in Ioi 0, M.kernelEntry ħ u () ()).re = 2 * π * ħ * J M.level := by
  set k : ℝ → ℂ := fun u => M.kernelEntry ħ u () () with hk
  set h : ℝ → ℂ := fun ω => (J (M.level + ω) : ℂ) with hh
  have hkI := integrableOn_kernelEntry hK
  have hneg : ∀ u, k (-u) = conj (k u) := fun u => kernelEntry_neg u
  have hkN : IntegrableOn k (Iic 0) := by
    have h1 : IntegrableOn (fun u => k (-u)) (Ioi 0) := by
      simp only [hneg]
      exact (conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hkI
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have := h1.comp_neg
    rw [neg_Ioi, neg_zero] at this
    simpa only [neg_neg] using this
  have hkint : Integrable k := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hkN.union hkI
  have htotal : ∫ u, k u = ((2 * (∫ u in Ioi 0, k u).re : ℝ) : ℂ) := by
    have h1 : ∫ u in Iic 0, k u = conj (∫ u in Ioi 0, k u) := by
      rw [← integral_conj, ← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
      simp only [hneg]
    rw [← intervalIntegral.integral_Iic_add_Ioi hkN hkI, h1, add_comm, add_conj]
  -- Fourier inversion at `0`
  have hhc : Continuous h := by
    have := hJ.continuous
    fun_prop
  have hhI : Integrable h := (hJ.integrable.comp_add_left M.level).ofReal
  have h2πħ : (2 * π * ħ) ≠ 0 := by positivity
  have hF : ∀ u, k u = 𝓕 h (u / (2 * π * ħ)) := fun u => kernelEntry_eq_fourier hħ hJ u
  have hFI : Integrable (𝓕 h) := by
    have : (𝓕 h) = fun w => k (w * (2 * π * ħ)) := by
      funext w
      rw [hF, mul_div_cancel_right₀ _ h2πħ]
    rw [this]
    exact hkint.comp_mul_right' h2πħ
  have hinv : ∫ w, 𝓕 h w = h 0 := by
    have h1 := congrFun (hhc.fourierInv_fourier_eq hhI hFI) 0
    rw [Real.fourierInv_eq'] at h1
    simpa using h1
  have hsum : ∫ u, k u = ((2 * π * ħ * J M.level : ℝ) : ℂ) := by
    simp only [hF]
    rw [Measure.integral_comp_div (𝓕 h) (2 * π * ħ), hinv, abs_of_pos (by positivity), hh]
    simp only [add_zero]
    rw [real_smul]
    push_cast
    ring
  exact ofReal_injective (htotal.symm.trans hsum)

/-- The limit of one level: `c(τ) = e^{-τ (iδ/ħ + G/ħ²)} b₀`. -/
theorem limitAmplitude_eq_exp (hK : IntegrableOn (M.kernel ħ) (Ioi 0))
    (b₀ : EuclideanSpace ℂ Unit) (τ : ℝ) :
    M.limitAmplitude ħ b₀ τ = cexp (-(τ * (I / ħ * M.shift ()
      + ((ħ : ℂ) ^ 2)⁻¹ * ∫ u in Ioi 0, M.kernelEntry ħ u () ()))) • b₀ := by
  set w := I / ħ * M.shift () + ((ħ : ℂ) ^ 2)⁻¹ * ∫ u in Ioi 0, M.kernelEntry ħ u () () with hw
  have hW : ∀ a, M.limitGenerator ħ a = w • a := by
    intro a
    have hS : M.shiftOperator a = (M.shift () : ℂ) • a := by
      ext ⟨⟩
      simp [shiftOperator_apply]
    rw [limitGenerator, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, hS,
      decayIntegral_apply hK, smul_smul, smul_smul, ← add_smul]
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => cexp (s * w) • M.limitAmplitude ħ b₀ s) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => cexp (s * w)) (cexp (s * w) * w) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.mul_const w).cexp
    refine (h1.smul (M.hasDerivAt_limitAmplitude ħ b₀ s)).congr_deriv ?_
    rw [hW, smul_neg, smul_smul, neg_add_cancel]
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    τ 0
  simp only [limitAmplitude_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h
  conv_rhs => rw [← h]
  rw [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

/-- **Fermi's golden rule**: in the limit of weak coupling the probability to stay in the level
decays as `e^{-(2π/ħ) J(ε₀) τ}`, with `τ = λ² t`. -/
theorem tendsto_norm_sq_amplitude (hJ : M.HasSpectralDensity J)
    (hK : IntegrableOn (M.kernel ħ) (Ioi 0)) {ψ : ℝ → ℝ → Space Unit μ}
    {b₀ : EuclideanSpace ℂ Unit}
    (hψ : ∀ lam, IsSchrodingerEvolution ħ (M.hamiltonian lam) (ψ lam))
    (h0 : ∀ lam, ψ lam 0 = discreteState b₀) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun lam => ‖(ψ lam (τ / lam ^ 2)).fst‖ ^ 2) (𝓝[≠] 0)
      (𝓝 (Real.exp (-(2 * π / ħ * J M.level * τ)) * ‖b₀‖ ^ 2)) := by
  have hħ : 0 < ħ := (hψ 0).hbar_pos
  have h := ((M.tendstoUniformlyOn_amplitude ħ hK hψ h0 τ).tendsto_at ⟨hτ, le_rfl⟩).norm.pow 2
  have h1 : ∀ lam, ‖M.amplitude ħ (ψ lam) (τ / lam ^ 2)‖ = ‖(ψ lam (τ / lam ^ 2)).fst‖ := by
    intro lam
    rw [amplitude, norm_smul, norm_exp_ofReal_mul_I, one_mul]
  have h2 : ‖M.limitAmplitude ħ b₀ τ‖ ^ 2
      = Real.exp (-(2 * π / ħ * J M.level * τ)) * ‖b₀‖ ^ 2 := by
    have hre := two_mul_re_integral_kernelEntry hħ hJ hK
    set G := ∫ u in Ioi 0, M.kernelEntry ħ u () () with hG
    have hw : (-(τ * (I / ħ * M.shift () + ((ħ : ℂ) ^ 2)⁻¹ * G))).re
        = -(τ * (G.re / ħ ^ 2)) := by
      have e1 : I / ħ * M.shift () = ((M.shift () / ħ : ℝ) : ℂ) * I := by
        push_cast
        ring
      have e2 : ((ħ : ℂ) ^ 2)⁻¹ * G = (((ħ ^ 2)⁻¹ : ℝ) : ℂ) * G := by push_cast; ring
      rw [e1, e2, neg_re, re_ofReal_mul, add_re, re_ofReal_mul, re_ofReal_mul, I_re, mul_zero,
        zero_add, inv_mul_eq_div]
    rw [limitAmplitude_eq_exp hK, norm_smul, mul_pow, ← hG, norm_exp, hw, ← Real.exp_natCast_mul]
    congr 2
    have : G.re = π * ħ * J M.level := by linarith
    rw [this]
    push_cast
    field_simp
  rw [h2] at h
  simpa only [h1] using h

end FriedrichsModel

end PhysicsMath.QuantumMechanics.DecayingStates
