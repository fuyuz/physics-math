module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# The Fourier integral of a function in `L¹ ∩ L²`

For `g` integrable and square integrable the integral `∫ e^{2πiξx} g(ξ) dξ` is the `L²` Fourier
transform of `g`, so it has the same `L²` norm (Plancherel). Pure analysis; no physical assumption
is used.

## Main results
- `fourier_derivCLM_apply`
- `fourierInv_toLp_ae_eq`
- `integral_norm_sq_fourierInv`: **Plancherel for the integral** of a function in `L¹ ∩ L²`
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform
open scoped ContDiff SchwartzMap ENNReal Real

namespace PhysicsMath.Mathematics

variable {g : ℝ → ℂ}

/-- The Fourier transform of the derivative of a Schwartz function. -/
theorem fourier_derivCLM_apply (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    (𝓕 (derivCLM ℂ ℂ g) : 𝓢(ℝ, ℂ)) ξ
      = (2 * π * Complex.I * ξ) * (𝓕 g : 𝓢(ℝ, ℂ)) ξ := by
  have e : ⇑(derivCLM ℂ ℂ g) = deriv g := funext fun x => derivCLM_apply ℂ g x
  have hd : Integrable (deriv g) := e ▸ (derivCLM ℂ ℂ g).integrable
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, e,
    Real.fourier_deriv g.integrable g.differentiable hd]
  simp only [smul_eq_mul]

/-- The Fourier integral of an integrable function is continuous. -/
theorem continuous_fourierInv_of_integrable (hg : Integrable g) : Continuous (𝓕⁻ g) := by
  have e : 𝓕⁻ g = fun x => 𝓕 g (-x) := funext fun x => Real.fourierInv_eq_fourier_neg g x
  have h : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (L := innerₗ ℝ) continuous_inner hg
  rw [e]
  exact h.comp continuous_neg

/-- The `L²` Fourier transform of a function in `L¹ ∩ L²` is given by the Fourier integral. -/
theorem fourierInv_toLp_ae_eq (h1 : Integrable g) (h2 : MemLp g 2) :
    ((𝓕⁻ (h2.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  set G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (h2.toLp g) with hG
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp G).locallyIntegrable one_le_two)
    (continuous_fourierInv_of_integrable h1).locallyIntegrable fun ψ hψ hc => ?_
  have hc' : HasCompactSupport fun x => (ψ x : ℂ) := hc.comp_left Complex.ofReal_zero
  set φ : 𝓢(ℝ, ℂ) := hc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψ) with hφ
  have hφx : ∀ x, φ x = (ψ x : ℂ) := fun x => rfl
  -- the left side, as tempered distributions
  have hA : ∫ x, φ x • G x = ∫ x, (𝓕⁻ φ) x • g x := by
    rw [← Lp.toTemperedDistribution_apply G φ, hG,
      ← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  -- the right side, by Fubini's theorem
  have hB : ∫ x, (𝓕⁻ φ) x • g x = ∫ x, φ x • 𝓕⁻ g x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ ℝ)
      (e := Real.fourierChar) (μ := volume) (ν := volume) (f := φ) (g := g)
      Real.continuous_fourierChar (by
        simp only [LinearMap.neg_apply, innerₗ_apply_apply]
        fun_prop) φ.integrable h1
    have key : ∀ (f : ℝ → ℂ) (x : ℝ), 𝓕⁻ f x
        = VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ) f x := by
      intro f x
      rw [Real.fourierInv_eq, VectorFourier.fourierIntegral]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [LinearMap.neg_apply, innerₗ_apply_apply, neg_neg]
    have e : (-innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = -innerₗ ℝ := by
      refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
      simp only [LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply_apply, real_inner_comm]
    have e1 : ∀ x, (𝓕⁻ φ) x = VectorFourier.fourierIntegral Real.fourierChar volume
        (-innerₗ ℝ) φ x := fun x => by rw [SchwartzMap.fourierInv_coe, key]
    have e2 : ∀ x, 𝓕⁻ g x = VectorFourier.fourierIntegral Real.fourierChar volume
        (-innerₗ ℝ).flip g x := fun x => by rw [e, key]
    simp only [e1, e2]
    exact h
  calc ∫ x, ψ x • G x = ∫ x, φ x • G x := by
        simp only [hφx, Complex.real_smul, smul_eq_mul]
    _ = ∫ x, φ x • 𝓕⁻ g x := hA.trans hB
    _ = ∫ x, ψ x • 𝓕⁻ g x := by
        simp only [hφx, Complex.real_smul, smul_eq_mul]

/-- **Plancherel's theorem** for the Fourier integral of a function in `L¹ ∩ L²`. -/
theorem integral_norm_sq_fourierInv (h1 : Integrable g) (h2 : MemLp g 2) :
    ∫ x, ‖𝓕⁻ g x‖ ^ 2 = ∫ ξ, ‖g ξ‖ ^ 2 := by
  have key : ∀ f : Lp ℂ 2 (volume : Measure ℝ), ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    intro f
    have h := L2.inner_def (𝕜 := ℂ) f f
    rw [inner_self_eq_norm_sq_to_K] at h
    have e : (fun x => inner ℂ (f x) (f x)) = fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      funext x
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [e, integral_complex_ofReal] at h
    exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)
  have h3 : ‖(𝓕⁻ (h2.toLp g) : Lp ℂ 2 (volume : Measure ℝ))‖ = ‖h2.toLp g‖ :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map _
  have h4 := congrArg (· ^ 2) h3
  simp only [key] at h4
  calc ∫ x, ‖𝓕⁻ g x‖ ^ 2
      = ∫ x, ‖(𝓕⁻ (h2.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [fourierInv_toLp_ae_eq h1 h2] with x hx
        rw [hx]
    _ = ∫ x, ‖(h2.toLp g) x‖ ^ 2 := h4
    _ = ∫ ξ, ‖g ξ‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [h2.coeFn_toLp] with x hx
        rw [hx]

end PhysicsMath.Mathematics
