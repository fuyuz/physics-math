module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.Basic
public import PhysicsMath.QuantumMechanics.MixedStates.Basic
public import PhysicsMath.StatisticalMechanics.LinearResponse.Evolution

/-!
# The current of a crystal whose Hamiltonian changes slowly

Independent electrons in one dimension: at each crystal momentum `k` the density matrix `ρ_k`
evolves with the Hamiltonian `K (k, 2π t / T)`, where `λ = 2π t / T` runs through a cycle in the
time `T`. The current in electrons per time is `(1/ħ) ∫₀^{2π} dk/2π tr (ρ_k(t) ∂_k K)`.

## Physical assumptions
The current `(1/ħ) tr (ρ ∂_k K)` of a momentum is an input, the same as in
`StatisticalMechanics/LinearResponse/HallResponse.lean`. The family `K` describes the system.

## Main definitions
- `pumpHamiltonian K T k`: the Hamiltonian `t ↦ K (k, 2π t / T)`
- `pumpCurrent ħ K T ρ t`: the current at the time `t`
- `transportedCharge ħ K T ρ t`: its integral from `0` to `t`
- `operatorCurvature P`: `tr (P [∂_k P, ∂_λ P])`

## References
- D. J. Thouless, *Quantization of particle transport*, Phys. Rev. B **27**, 6083 (1983)
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real Topology

namespace PhysicsMath.CondensedMatter.ChargePumps

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.AdiabaticTheorem PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : ℝ × ℝ → Observable H} {P : ℝ × ℝ → H →L[ℂ] H}

/-- The Hamiltonian at the momentum `k` for a cycle that lasts the time `T`: `t ↦ K (k, 2πt/T)`. -/
noncomputable def pumpHamiltonian (K : ℝ × ℝ → Observable H) (T k : ℝ) : ℝ → Observable H :=
  slowHamiltonian (fun s => K (k, 2 * π * s)) T

/-- **The current** at the time `t`, in electrons per time, of the states `ρ k`:
`(1/ħ) ∫₀^{2π} dk/2π tr (ρ_k(t) ∂_k K (k, 2πt/T))`. -/
noncomputable def pumpCurrent (ħ : ℝ) (K : ℝ × ℝ → Observable H) (T : ℝ)
    (ρ : ℝ → ℝ → H →L[ℂ] H) (t : ℝ) : ℝ :=
  (1 / ħ) * ∫ k in (0 : ℝ)..2 * π,
    (tr (ρ k t * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * t / T) (1, 0))).re / (2 * π)

/-- **The transported charge** from the time `0` to the time `t`, in electrons. -/
noncomputable def transportedCharge (ħ : ℝ) (K : ℝ × ℝ → Observable H) (T : ℝ)
    (ρ : ℝ → ℝ → H →L[ℂ] H) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, pumpCurrent ħ K T ρ s

/-- The curvature `tr (P [∂_k P, ∂_λ P])` of the projections. -/
noncomputable def operatorCurvature (P : ℝ × ℝ → H →L[ℂ] H) (q : ℝ × ℝ) : ℂ :=
  tr (P q * (fderiv ℝ P q (1, 0) * fderiv ℝ P q (0, 1)
    - fderiv ℝ P q (0, 1) * fderiv ℝ P q (1, 0)))

section Trace

variable [FiniteDimensional ℂ H]

/-- The trace as a continuous linear map. -/
noncomputable def traceCLM : (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.trace ℂ H ∘ₗ ContinuousLinearMap.coeLM ℂ)

omit [CompleteSpace H] in
theorem traceCLM_apply (A : H →L[ℂ] H) : traceCLM A = tr A := rfl

end Trace

end PhysicsMath.CondensedMatter.ChargePumps
