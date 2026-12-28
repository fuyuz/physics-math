module

public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.Thermodynamics.Equilibrium.Variables

/-!
# The minimum energy principle

A system has an internal parameter `a`, such as the position of a piston or the way the energy and
matter are divided between its parts, with possible values `A`. Its entropy at the total energy `U`
is `σ U a`, for `U` in a set `I` of energies. The other extensive quantities are fixed and not
written.

## Main definitions
- `IsMaxEntropy σ A U a`: the parameter `a` has the largest entropy at the energy `U`
- `IsMinEnergy σ I A U a`: no parameter value reaches the entropy `σ U a` with less energy than `U`

## Main results
- `isMaxEntropy_iff_isMinEnergy`: the two are equivalent
- `HasPositiveTemperature.strictMonoOn_energy`: positive temperature makes the entropy strictly
  increasing in the energy

## Hypotheses
- For maximum entropy → minimum energy, `σ · b` is strictly increasing on `I`. Nothing else is
  needed.
- For the converse, `σ · b` is nondecreasing on `I`, `I` is an interval, `σ · b` is continuous on
  `I`, and every parameter value can
  reach an entropy as small as `σ U a`. Without the last condition, a parameter value whose entropy
  exceeds `σ U a` at every energy would never have the entropy `σ U a`, so it would not be seen by
  the minimization at fixed entropy.

## References
- H. B. Callen, *Thermodynamics*, 2nd ed., §5-1
-/

@[expose] public section

open Set

namespace PhysicsMath.Thermodynamics.Equilibrium

open Mathematics

variable {α : Type*} {σ : ℝ → α → ℝ} {I : Set ℝ} {A : Set α} {U : ℝ} {a : α}

/-- Entropy maximum: no parameter value has a larger entropy at the energy `U`. -/
def IsMaxEntropy (σ : ℝ → α → ℝ) (A : Set α) (U : ℝ) (a : α) : Prop :=
  ∀ b ∈ A, σ U b ≤ σ U a

/-- Energy minimum: every state with the entropy `σ U a` has at least the energy `U`. -/
def IsMinEnergy (σ : ℝ → α → ℝ) (I : Set ℝ) (A : Set α) (U : ℝ) (a : α) : Prop :=
  ∀ U' ∈ I, ∀ b ∈ A, σ U' b = σ U a → U ≤ U'

/-- Maximum entropy at fixed energy implies minimum energy at fixed entropy. -/
theorem IsMaxEntropy.isMinEnergy (h : IsMaxEntropy σ A U a)
    (hmono : ∀ b ∈ A, StrictMonoOn (fun u => σ u b) I) (hU : U ∈ I) : IsMinEnergy σ I A U a := by
  intro U' hU' b hb heq
  by_contra hlt
  exact ((hmono b hb hU' hU (not_le.mp hlt)).trans_le (h b hb)).ne heq

/-- Minimum energy at fixed entropy implies maximum entropy at fixed energy. -/
theorem IsMinEnergy.isMaxEntropy (h : IsMinEnergy σ I A U a) (hI : I.OrdConnected)
    (hmono : ∀ b ∈ A, MonotoneOn (fun u => σ u b) I)
    (hcont : ∀ b ∈ A, ContinuousOn (fun u => σ u b) I)
    (hreach : ∀ b ∈ A, ∃ U' ∈ I, σ U' b ≤ σ U a) (hU : U ∈ I) : IsMaxEntropy σ A U a := by
  intro b hb
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨U', hU', hle⟩ := hreach b hb
  have hU'U : U' < U := by
    by_contra hge
    exact ((hmono b hb hU hU' (not_lt.mp hge)).trans hle).not_gt hlt
  have hsub : Icc U' U ⊆ I := hI.out hU' hU
  obtain ⟨W, hW, hWeq⟩ :=
    intermediate_value_Icc hU'U.le ((hcont b hb).mono hsub) ⟨hle, hlt.le⟩
  have : W = U := le_antisymm hW.2 (h W (hsub hW) b hb hWeq)
  subst this
  exact hlt.ne' hWeq

/-- **Minimum energy principle**: a state maximizes the entropy at fixed energy if and only if it
minimizes the energy at fixed entropy. -/
theorem isMaxEntropy_iff_isMinEnergy (hI : I.OrdConnected)
    (hmono : ∀ b ∈ A, StrictMonoOn (fun u => σ u b) I)
    (hcont : ∀ b ∈ A, ContinuousOn (fun u => σ u b) I)
    (hreach : ∀ b ∈ A, ∃ U' ∈ I, σ U' b ≤ σ U a) (hU : U ∈ I) :
    IsMaxEntropy σ A U a ↔ IsMinEnergy σ I A U a :=
  ⟨fun h => h.isMinEnergy hmono hU,
    fun h => h.isMaxEntropy hI (fun b hb => (hmono b hb).monotoneOn) hcont hreach hU⟩

/-- With positive temperature, the entropy increases strictly with the energy at fixed `V` and
`N`. -/
theorem HasPositiveTemperature.strictMonoOn_energy {D : Set State} {S : State → ℝ}
    (hT : HasPositiveTemperature D S) (hD : Convex ℝ D) (X : State) :
    StrictMonoOn (fun u => S (Function.update X 0 u)) {u | Function.update X 0 u ∈ D} := by
  obtain ⟨Z, hline⟩ : ∃ Z : State, ∀ u, Function.update X 0 u = Z + u • Pi.single 0 1 :=
    ⟨Function.update X 0 0, fun u => by ext i; fin_cases i <;> simp⟩
  simp only [hline]
  have hconv : Convex ℝ {u : ℝ | Z + u • Pi.single 0 1 ∈ D} := by
    intro a ha b hb s t hs ht hst
    have h := hD ha hb hs ht hst
    have e : s • (Z + a • Pi.single 0 1) + t • (Z + b • Pi.single 0 1)
        = Z + (s • a + t • b) • (Pi.single 0 1 : State) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hst, one_smul, add_smul, smul_assoc,
        smul_assoc]
    rwa [e] at h
  have hder : ∀ u ∈ {u : ℝ | Z + u • Pi.single 0 1 ∈ D},
      HasDerivAt (fun u : ℝ => S (Z + u • Pi.single 0 1))
        (invTemperature S (Z + u • Pi.single 0 1)) u := fun u hu =>
    hasDerivAt_comp_line (hT.differentiableAt hu)
  exact strictMonoOn_of_hasDerivWithinAt_pos hconv
    (fun u hu => (hder u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hder u (interior_subset hu)).hasDerivWithinAt)
    (fun u hu => hT _ (interior_subset (s := {u : ℝ | Z + u • Pi.single 0 1 ∈ D}) hu))

end PhysicsMath.Thermodynamics.Equilibrium
