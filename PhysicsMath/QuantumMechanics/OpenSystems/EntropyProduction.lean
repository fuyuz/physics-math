module

public import PhysicsMath.QuantumMechanics.Entropy.Gibbs
public import PhysicsMath.QuantumMechanics.Information.DataProcessing
public import PhysicsMath.QuantumMechanics.OpenSystems.Postulates

/-!
# The second law: entropy production

If `σ` is a stationary state of an evolution without memory, the relative entropy `D(f t ρ ‖ σ)`
never increases. This is the data processing inequality. If `σ` is the Gibbs state of a Hamiltonian
at the inverse temperature `β`, the free energy `⟨H⟩ - S/β` never increases, and the entropy
production `ΔS - β Δ⟨H⟩` is never negative (Spohn). `Δ⟨H⟩` is the heat taken from the surroundings.

## Not covered
The rate of the entropy production, that is, the derivative in time.

## Main results
- `IsMemorylessEvolution.antitone_relativeEntropy`
- `IsMemorylessEvolution.antitone_freeEnergy`
- `IsMemorylessEvolution.entropyProduction_nonneg`: **Spohn's inequality**

## References
- H. Spohn, *Entropy production for quantum dynamical semigroups*, J. Math. Phys. 19, 1227 (1978)
- H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems* (2002), §3.3
-/

@[expose] public section

open scoped NNReal

namespace PhysicsMath.QuantumMechanics.OpenSystems

open Foundations MixedStates MixedStates.DensityOperator Channels Entropy Information

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {f : ℝ≥0 → DensityOperator H → DensityOperator H}

/-- **The relative entropy to a stationary state never increases.** -/
theorem IsMemorylessEvolution.antitone_relativeEntropy (hf : IsMemorylessEvolution f)
    {σ ρ : DensityOperator H} (hσ : ∀ t, f t σ = σ) (hρ : SupportedOn ρ σ) :
    Antitone fun t => relativeEntropy (f t ρ) σ := fun s t hst => by
  have h := supportedOn_apply (hf.physical s) hρ
  rw [hσ] at h
  have h1 := relativeEntropy_apply_le (hf.physical (t - s)) h
  rwa [hσ, ← hf.semigroup, tsub_add_cancel_of_le hst] at h1

variable [Nontrivial H] (Ham : Observable H) (β : ℝ)

/-- **The entropy production is never negative** (Spohn): if the Gibbs state is stationary, then
between any two times `s ≤ t` the entropy grows at least by `β` times the heat taken from the
surroundings. -/
theorem IsMemorylessEvolution.entropyProduction_nonneg (hf : IsMemorylessEvolution f)
    (hσ : ∀ t, f t (gibbsState Ham β) = gibbsState Ham β) (ρ : DensityOperator H) {s t : ℝ≥0}
    (hst : s ≤ t) :
    β * ((f t ρ).expectation (Ham : H →L[ℂ] H) - (f s ρ).expectation (Ham : H →L[ℂ] H))
      ≤ vonNeumannEntropy (f t ρ) - vonNeumannEntropy (f s ρ) := by
  have h := hf.antitone_relativeEntropy hσ (supportedOn_gibbsState Ham β ρ) hst
  simp only [relativeEntropy_gibbsState] at h
  linarith

/-- **The free energy never increases** if the Gibbs state at a positive temperature is
stationary. -/
theorem IsMemorylessEvolution.antitone_freeEnergy (hf : IsMemorylessEvolution f) (hβ : 0 < β)
    (hσ : ∀ t, f t (gibbsState Ham β) = gibbsState Ham β) (ρ : DensityOperator H) :
    Antitone fun t => freeEnergy Ham β (f t ρ) := fun s t hst => by
  have h := hf.antitone_relativeEntropy hσ (supportedOn_gibbsState Ham β ρ) hst
  have h1 := freeEnergy_sub_freeEnergy_gibbsState Ham β hβ.ne' (f t ρ)
  have h2 := freeEnergy_sub_freeEnergy_gibbsState Ham β hβ.ne' (f s ρ)
  have h3 := div_le_div_of_nonneg_right h hβ.le
  simp only
  linarith

end PhysicsMath.QuantumMechanics.OpenSystems
