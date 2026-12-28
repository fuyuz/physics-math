module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import PhysicsMath.Thermodynamics.StateFunctions.ClausiusClapeyron

/-!
# Example: two coexisting phases

The molar Gibbs energies `g₁ = 0` and `g₂ = p - T` are equal on the curve `p = T`. They show that
the coexistence condition can be satisfied, with different entropies and volumes.

## Main results
- `coexistence_example`: coexistence, `Δs ≠ 0` and `Δv ≠ 0`
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.StateFunctions

open Mathematics

/-- **Consistency** of the coexistence condition. -/
theorem coexistence_example (T₀ : ℝ) :
    IsCoexistence (fun _ => 0) (fun x => x.2 - x.1) id T₀ ∧
      molarEntropy (fun _ => 0) (T₀, T₀) ≠ molarEntropy (fun x => x.2 - x.1) (T₀, T₀) ∧
      molarVolume (fun _ => 0) (T₀, T₀) ≠ molarVolume (fun x => x.2 - x.1) (T₀, T₀) := by
  have h : HasFDerivAt (fun x : ℝ × ℝ => x.2 - x.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) (T₀, T₀) :=
    hasFDerivAt_snd.sub hasFDerivAt_fst
  refine ⟨Filter.Eventually.of_forall fun τ => by simp, ?_, ?_⟩
  · simp [molarEntropy, fstDeriv, h.fderiv]
  · simp [molarVolume, sndDeriv, h.fderiv]

end PhysicsMath.Thermodynamics.StateFunctions
