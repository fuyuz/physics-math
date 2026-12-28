module

public import PhysicsMath.Thermodynamics.StateFunctions.Postulates

/-!
# The Clausius–Clapeyron equation

The slope of the curve on which two phases of a substance coexist. Each phase is described by its
molar Gibbs energy `g(T, p)`, with molar entropy `s = -∂g/∂T` and molar volume `v = ∂g/∂p`
(compare `IsFundamentalRelation.of_coords_Tp_gibbsEnergy`).

## Physical assumptions
- Coexistence (`IsCoexistence`): the molar Gibbs energies of the two phases are equal on the curve.

## Main results
- `clausiusClapeyron`: `p'(T) (v₁ - v₂) = s₁ - s₂`
- `clausiusClapeyron_latentHeat`: `p'(T) = L / (T Δv)` with the latent heat `L = T (s₁ - s₂)`

## References
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., §9.3
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, Part 1, §82
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.StateFunctions

open Mathematics

variable {g₁ g₂ : ℝ × ℝ → ℝ} {pc : ℝ → ℝ} {T₀ p' : ℝ}

/-- The molar entropy `s = -∂g/∂T` of a phase with molar Gibbs energy `g(T, p)`. -/
noncomputable def molarEntropy (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := -fstDeriv g x

/-- The molar volume `v = ∂g/∂p` of a phase with molar Gibbs energy `g(T, p)`. -/
noncomputable def molarVolume (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := sndDeriv g x

/-- The derivative of `g` along the curve `p = pc T`. -/
theorem hasDerivAt_along_curve {g : ℝ × ℝ → ℝ} (hg : DifferentiableAt ℝ g (T₀, pc T₀))
    (hpc : HasDerivAt pc p' T₀) :
    HasDerivAt (fun τ => g (τ, pc τ))
      (-molarEntropy g (T₀, pc T₀) + p' * molarVolume g (T₀, pc T₀)) T₀ := by
  refine (hg.hasFDerivAt.comp_hasDerivAt T₀ ((hasDerivAt_id T₀).prodMk hpc)).congr_deriv ?_
  rw [fderiv_apply_eq_partial]
  simp [molarEntropy, molarVolume]

/-- **Clausius–Clapeyron equation**: `p'(T) (v₁ - v₂) = s₁ - s₂`. -/
theorem clausiusClapeyron (hco : IsCoexistence g₁ g₂ pc T₀)
    (hg₁ : DifferentiableAt ℝ g₁ (T₀, pc T₀)) (hg₂ : DifferentiableAt ℝ g₂ (T₀, pc T₀))
    (hpc : HasDerivAt pc p' T₀) :
    p' * (molarVolume g₁ (T₀, pc T₀) - molarVolume g₂ (T₀, pc T₀))
      = molarEntropy g₁ (T₀, pc T₀) - molarEntropy g₂ (T₀, pc T₀) := by
  have := (hasDerivAt_along_curve hg₁ hpc).unique
    ((hasDerivAt_along_curve hg₂ hpc).congr_of_eventuallyEq hco)
  linear_combination this

/-- The latent heat `L = T (s₁ - s₂)` per mole, taken up in the passage from phase `2` to
phase `1` at the temperature `T` and pressure `p`. -/
noncomputable def latentHeat (g₁ g₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  x.1 * (molarEntropy g₁ x - molarEntropy g₂ x)

/-- **Clausius–Clapeyron equation** with the latent heat: `p'(T) = L / (T Δv)`. -/
theorem clausiusClapeyron_latentHeat (hco : IsCoexistence g₁ g₂ pc T₀)
    (hg₁ : DifferentiableAt ℝ g₁ (T₀, pc T₀)) (hg₂ : DifferentiableAt ℝ g₂ (T₀, pc T₀))
    (hpc : HasDerivAt pc p' T₀) (hT : T₀ ≠ 0)
    (hv : molarVolume g₁ (T₀, pc T₀) ≠ molarVolume g₂ (T₀, pc T₀)) :
    p' = latentHeat g₁ g₂ (T₀, pc T₀)
      / (T₀ * (molarVolume g₁ (T₀, pc T₀) - molarVolume g₂ (T₀, pc T₀))) := by
  rw [eq_div_iff (mul_ne_zero hT (sub_ne_zero.2 hv)), latentHeat]
  linear_combination T₀ * clausiusClapeyron hco hg₁ hg₂ hpc

end PhysicsMath.Thermodynamics.StateFunctions
