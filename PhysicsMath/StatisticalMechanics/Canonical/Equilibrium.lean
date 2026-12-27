module

public import Mathlib.Analysis.Convex.Topology
public import PhysicsMath.StatisticalMechanics.Canonical.Composite
public import PhysicsMath.StatisticalMechanics.Canonical.Thermodynamics
public import PhysicsMath.Thermodynamics.Equilibrium.Exchange

/-!
# Finite systems as thermodynamic systems

The only extensive quantity of a finite system with fixed energies is the mean energy, so the space
of extensive quantities is `ℝ`, and the entropy is `maxEntropy E`. This connects the principle of
maximum entropy with the postulates of `Thermodynamics/Equilibrium/`.

## Which postulates follow
- **Concavity** holds (`concaveOn_maxEntropy`).
- **Second law**: joining two systems does not decrease the entropy (`maxEntropy_add_le`).
- **Equilibrium** under exchange of energy is equality of `β = dS/dU`
  (`isExchangeEquilibrium_maxEntropy_iff`), so `Thermodynamics/Equilibrium/` applies.
- **Extensivity** does not hold for one finite system: the possible energies are bounded and do not
  form a cone. It holds for `n` independent copies (`maxEntropy_copies`).
- **Positive temperature** holds only for `β > 0`.

## Main definitions
- `thermalEnergies E`: the mean energies of the canonical distributions
- `copiesEnergy E n`: the energies of `n` independent copies

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §9
-/

@[expose] public section

open Real Set Filter
open scoped Topology
open PhysicsMath.Thermodynamics.Equilibrium

namespace PhysicsMath.StatisticalMechanics.Canonical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {E : ι → ℝ} {E' : κ → ℝ}

/-- The mean energies of the canonical distributions. -/
noncomputable def thermalEnergies (E : ι → ℝ) : Set ℝ :=
  range fun β => meanEnergy E (canonical E β)

/-- A canonical mean energy is a possible mean energy. -/
theorem thermalEnergies_subset_energyRange (E : ι → ℝ) : thermalEnergies E ⊆ energyRange E := by
  rintro _ ⟨β, rfl⟩
  exact ⟨_, isDistribution_canonical E β, rfl⟩

/-- The canonical mean energies form an interval. -/
theorem convex_thermalEnergies (E : ι → ℝ) : Convex ℝ (thermalEnergies E) :=
  (isPreconnected_range (continuous_meanEnergy_canonical E)).convex

/-- If the energy is not constant, the canonical mean energies form an open set. -/
theorem isOpen_thermalEnergies (hE : ∃ i j, E i ≠ E j) : IsOpen (thermalEnergies E) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨β, rfl⟩
  have h := strictAnti_meanEnergy_canonical hE
  refine mem_of_superset (Ioo_mem_nhds (h (lt_add_one β)) (h (sub_one_lt β))) ?_
  exact Ioo_subset_Icc_self.trans
    (intermediate_value_univ (β + 1) (β - 1) (continuous_meanEnergy_canonical E))

/-- `dS/dU = β` for the largest entropy. -/
theorem hasDerivAt_maxEntropy (hE : ∃ i j, E i ≠ E j) (β : ℝ) :
    HasDerivAt (maxEntropy E) β (meanEnergy E (canonical E β)) := by
  classical
  have hmem : thermalEnergies E ∈ 𝓝 (meanEnergy E (canonical E β)) :=
    (isOpen_thermalEnergies hE).mem_nhds ⟨β, rfl⟩
  have hex : ∀ u, ∃ p : ι → ℝ, u ∈ thermalEnergies E → IsEquilibrium E u p := fun u => by
    by_cases hu : u ∈ thermalEnergies E
    · obtain ⟨p, hp⟩ :=
        exists_isEquilibrium_of_mem_energyRange (thermalEnergies_subset_energyRange E hu)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose p hp using hex
  have h := hasDerivAt_entropy_of_isEquilibrium hE β (p := p) (by
    filter_upwards [hmem] with u hu
    exact hp u hu)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with u hu
  exact (hp u hu).maxEntropy_eq

/-- **Thermal equilibrium**: in the sense of thermodynamics, two finite systems that exchange energy
are in equilibrium if and only if their values of `β` agree. -/
theorem isExchangeEquilibrium_maxEntropy_iff (hE : ∃ i j, E i ≠ E j) (hE' : ∃ i j, E' i ≠ E' j)
    (β₁ β₂ : ℝ) :
    IsExchangeEquilibrium (thermalEnergies E) (thermalEnergies E') (maxEntropy E) (maxEntropy E') ⊤
        (meanEnergy E (canonical E β₁)) (meanEnergy E' (canonical E' β₂))
      ↔ β₁ = β₂ := by
  have h₁ := hasDerivAt_maxEntropy hE β₁
  have h₂ := hasDerivAt_maxEntropy hE' β₂
  rw [isExchangeEquilibrium_iff (isOpen_thermalEnergies hE) (isOpen_thermalEnergies hE')
    ((concaveOn_maxEntropy E).subset (thermalEnergies_subset_energyRange E)
      (convex_thermalEnergies E))
    ((concaveOn_maxEntropy E').subset (thermalEnergies_subset_energyRange E')
      (convex_thermalEnergies E'))
    ⟨β₁, rfl⟩ ⟨β₂, rfl⟩ h₁.differentiableAt h₂.differentiableAt]
  rw [h₁.hasFDerivAt.fderiv, h₂.hasFDerivAt.fderiv]
  refine ⟨fun h => ?_, fun h _ _ => by rw [h]⟩
  simpa using h 1 Submodule.mem_top

/-- The energies `∑ E (x k)` of `n` independent copies of a system. -/
def copiesEnergy (E : ι → ℝ) (n : ℕ) (x : Fin n → ι) : ℝ :=
  ∑ k, E (x k)

omit [Nonempty ι] in
/-- The partition function of `n` copies is the `n`-th power. -/
theorem partitionFunction_copiesEnergy (E : ι → ℝ) (n : ℕ) (β : ℝ) :
    partitionFunction (copiesEnergy E n) β = partitionFunction E β ^ n := by
  classical
  simp only [partitionFunction, copiesEnergy, Finset.mul_sum, exp_sum]
  exact (Fintype.sum_pow (fun i => exp (-β * E i)) n).symm

/-- The mean energy of `n` copies is `n` times that of one. -/
theorem meanEnergy_canonical_copiesEnergy (E : ι → ℝ) (n : ℕ) (β : ℝ) :
    meanEnergy (copiesEnergy E n) (canonical (copiesEnergy E n) β)
      = n * meanEnergy E (canonical E β) := by
  have h := hasDerivAt_log_partitionFunction (copiesEnergy E n) β
  simp only [partitionFunction_copiesEnergy, log_pow] at h
  have h' := (hasDerivAt_log_partitionFunction E β).const_mul (n : ℝ)
  have := h.unique h'
  rwa [mul_neg, neg_inj] at this

/-- The entropy of `n` copies is `n` times that of one. -/
theorem entropy_canonical_copiesEnergy (E : ι → ℝ) (n : ℕ) (β : ℝ) :
    entropy (canonical (copiesEnergy E n) β) = n * entropy (canonical E β) := by
  rw [entropy_canonical, entropy_canonical, meanEnergy_canonical_copiesEnergy,
    partitionFunction_copiesEnergy, log_pow]
  ring

/-- **Extensivity** for independent copies: `S_n (n U) = n S_1 (U)`. -/
theorem maxEntropy_copies (E : ι → ℝ) (n : ℕ) (β : ℝ) :
    maxEntropy (copiesEnergy E n) (n * meanEnergy E (canonical E β))
      = n * maxEntropy E (meanEnergy E (canonical E β)) := by
  rw [← meanEnergy_canonical_copiesEnergy, maxEntropy_canonical, maxEntropy_canonical,
    entropy_canonical_copiesEnergy]

end PhysicsMath.StatisticalMechanics.Canonical
