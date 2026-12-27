module

public import PhysicsMath.Thermodynamics.HeatEngines.AbsoluteTemperature

/-!
# Internal energy and entropy

Because any two states of a system are joined by a reversible process, the first law for cycles
gives a state function `U`, and Clausius' inequality a state function `S`.

## Physical assumptions
`IsProcessSystem` (`Postulates.lean`), with the first law for cycles for the internal energy and an
absolute temperature for the entropy.

## Main results
- `IsProcessSystem.exists_internalEnergy`: `U y - U x = ∑ Q - W` for every process
- `IsProcessSystem.exists_entropy`: `∑ Q θ / T θ ≤ S y - S x`, with equality if reversible
- `IsProcessSystem.internalEnergy_unique`, `IsProcessSystem.entropy_unique`: up to a constant
- `IsEntropy.le_of_adiabatic`: entropy does not decrease in an adiabatic process

## Not covered
- The states themselves are labels: no temperature, pressure or volume of the system is assumed.
- A continuum of reservoirs, and the matter of the reservoirs themselves. The entropy of the
  reservoirs is not considered.

## References
- E. Fermi, *Thermodynamics*, §11–§12
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.HeatEngines

variable {Θ X : Type*} {P : Set (Record Θ)} {Proc : X → X → Set (Record Θ)} {T : Θ → ℝ}

/-- **Internal energy**: its change in any process is the heat absorbed minus the work
delivered. -/
def IsInternalEnergy (Proc : X → X → Set (Record Θ)) (U : X → ℝ) : Prop :=
  ∀ x y, ∀ a ∈ Proc x y, U y - U x = totalHeat a.1 - a.2

/-- **Entropy** for the temperature `T` of the reservoirs: its change in any process is at least
Clausius' sum, with equality if the process is reversible. -/
structure IsEntropy (Proc : X → X → Set (Record Θ)) (T : Θ → ℝ) (S : X → ℝ) : Prop where
  le : ∀ x y, ∀ a ∈ Proc x y, clausiusSum T a.1 ≤ S y - S x
  eq_of_reversible : ∀ x y, ∀ a ∈ Proc x y, -a ∈ Proc y x → S y - S x = clausiusSum T a.1

/-- **The internal energy exists.** -/
theorem IsProcessSystem.exists_internalEnergy (hP : IsProcessSystem P Proc)
    (h1 : SatisfiesFirstLaw P) : ∃ U : X → ℝ, IsInternalEnergy Proc U := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, fun x => (h.false x).elim⟩
  choose r hr hr' using fun x => hP.connected x₀ x
  refine ⟨fun x => totalHeat (r x).1 - (r x).2, fun x y a ha => ?_⟩
  have h := h1 _ (hP.cycle x₀ (hP.comp (hP.comp (hr x) ha) (hr' y)))
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, totalHeat_add,
    totalHeat_neg] at h
  linarith

/-- **The entropy exists.** -/
theorem IsProcessSystem.exists_entropy (hP : IsProcessSystem P Proc)
    (hT : IsAbsoluteTemperature P T) : ∃ S : X → ℝ, IsEntropy Proc T S := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, fun x => (h.false x).elim, fun x => (h.false x).elim⟩
  choose r hr hr' using fun x => hP.connected x₀ x
  have hle : ∀ x y, ∀ a ∈ Proc x y,
      clausiusSum T a.1 ≤ clausiusSum T (r y).1 - clausiusSum T (r x).1 := by
    intro x y a ha
    have h := hT.clausius _ (hP.cycle x₀ (hP.comp (hP.comp (hr x) ha) (hr' y)))
    simp only [Prod.fst_add, Prod.fst_neg, clausiusSum_add, clausiusSum_neg] at h
    linarith
  refine ⟨fun x => clausiusSum T (r x).1, hle, fun x y a ha ha' => ?_⟩
  have h := hle y x _ ha'
  rw [Prod.fst_neg, clausiusSum_neg] at h
  linarith [hle x y a ha]

/-- The internal energy is unique up to a constant. -/
theorem IsProcessSystem.internalEnergy_unique (hP : IsProcessSystem P Proc) {U U' : X → ℝ}
    (hU : IsInternalEnergy Proc U) (hU' : IsInternalEnergy Proc U') :
    ∃ C : ℝ, ∀ x, U' x = U x + C := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => (h.false x).elim⟩
  refine ⟨U' x₀ - U x₀, fun x => ?_⟩
  obtain ⟨a, ha, -⟩ := hP.connected x₀ x
  linarith [hU _ _ _ ha, hU' _ _ _ ha]

/-- The entropy is unique up to a constant. The inequality alone determines it. -/
theorem IsProcessSystem.entropy_unique (hP : IsProcessSystem P Proc) {S S' : X → ℝ}
    (hS : IsEntropy Proc T S)
    (hS' : ∀ x y, ∀ a ∈ Proc x y, clausiusSum T a.1 ≤ S' y - S' x) :
    ∃ C : ℝ, ∀ x, S' x = S x + C := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => (h.false x).elim⟩
  refine ⟨S' x₀ - S x₀, fun x => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hP.connected x₀ x
  have h := hS' _ _ _ ha'
  rw [Prod.fst_neg, clausiusSum_neg] at h
  linarith [hS' _ _ _ ha, hS.eq_of_reversible _ _ _ ha ha']

/-- **Entropy does not decrease in an adiabatic process**, one without heat exchange. -/
theorem IsEntropy.le_of_adiabatic {S : X → ℝ} (hS : IsEntropy Proc T S) {x y : X} {a : Record Θ}
    (ha : a ∈ Proc x y) (h : a.1 = 0) : S x ≤ S y := by
  have := hS.le _ _ _ ha
  rw [h, clausiusSum_zero] at this
  linarith

/-- **Internal energy and entropy from the postulates**: there are a temperature of the reservoirs
and two functions of the state of the system with the properties above. -/
theorem IsProcessSystem.exists_temperature_energy_entropy (hP : IsProcessSystem P Proc)
    (hcomb : IsCombinable P) (h1 : SatisfiesFirstLaw P) (hdis : HasDissipation P)
    (hK : SatisfiesKelvin P) (hrev : HasReversibleEngines P) :
    ∃ T : Θ → ℝ, IsAbsoluteTemperature P T ∧
      (∃ U : X → ℝ, IsInternalEnergy Proc U) ∧ ∃ S : X → ℝ, IsEntropy Proc T S := by
  obtain ⟨T, hT⟩ := exists_isAbsoluteTemperature hcomb h1 hdis hK hrev
  exact ⟨T, hT, hP.exists_internalEnergy h1, hP.exists_entropy hT⟩

end PhysicsMath.Thermodynamics.HeatEngines
