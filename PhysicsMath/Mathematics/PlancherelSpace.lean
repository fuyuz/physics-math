module

public import PhysicsMath.Mathematics.CoulombSingularity

/-!
# Plancherel's theorem for the Fourier integral in several dimensions

For `g` integrable and square integrable on a finite-dimensional real inner product space, the
integral `∫ e^{2πi⟨ξ,x⟩} g(ξ) dξ` has the same `L²` norm as `g`. `FourierLpTwo.lean` is the
statement on the line. Pure analysis; no physical assumption is used.

## Main results
- `integral_norm_sq_fourierInv_space`
-/

@[expose] public section

open MeasureTheory FourierTransform
open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Plancherel's theorem** for the Fourier integral of a function in `L¹ ∩ L²`. -/
theorem integral_norm_sq_fourierInv_space {g : E → ℂ} (h1 : Integrable g) (h2 : MemLp g 2) :
    ∫ x, ‖𝓕⁻ g x‖ ^ 2 = ∫ ξ, ‖g ξ‖ ^ 2 := by
  have key : ∀ f : Lp ℂ 2 (volume : Measure E), ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    intro f
    have h := L2.inner_def (𝕜 := ℂ) f f
    rw [inner_self_eq_norm_sq_to_K] at h
    have e : ∀ x, inner ℂ (f x) (f x) = ((‖f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    simp only [e] at h
    rw [integral_complex_ofReal] at h
    exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)
  set u := h2.toLp g with hu
  have ae : u =ᵐ[volume] g := h2.coeFn_toLp
  have same : 𝓕⁻ (u : E → ℂ) = 𝓕⁻ g := by
    funext x
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    exact integral_congr_ae (ae.mono fun ξ h => by dsimp only; rw [h])
  have inv := coeFn_fourierUnitary_symm u (h1.congr ae.symm)
  rw [same] at inv
  have n := key (fourierUnitary.symm u)
  rw [LinearIsometryEquiv.norm_map, key u] at n
  rw [integral_congr_ae (g := fun ξ => ‖g ξ‖ ^ 2) (ae.mono fun ξ h => by dsimp only; rw [h])]
    at n
  rw [n]
  exact integral_congr_ae (inv.mono fun x h => by dsimp only; rw [h])

end PhysicsMath.Mathematics
