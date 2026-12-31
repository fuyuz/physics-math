module

public import PhysicsMath.Thermodynamics.Equilibrium.Exchange
public import PhysicsMath.Thermodynamics.PhaseRule.Variables

/-!
# Equilibrium of any number of phases

Finitely many phases `α`, each with its own entropy `S α`, that can exchange all extensive
quantities. No redistribution raises the total entropy exactly if every two of them are in
equilibrium, and exactly if all entropies have the same derivative: all phases have the same
temperature, pressure and chemical potentials.

## Physical assumptions
- **Equilibrium** (`IsExchangeEquilibrium`, from `Equilibrium/Postulates.lean`), here also for
  any number of systems: no redistribution of the extensive quantities raises the total entropy.
- The entropy of each phase is concave and differentiable at its state. Concavity follows from
  extensivity and the second law (`isSuperadditive_iff_concaveOn`).
- Interfaces between the phases cost nothing.

## Main results
- `isTotalEquilibrium_iff_pairwise`, `pairwise_iff_fderiv_eq`
- `pairwise_iff_intensive_eq`: the same `T`, `p` and `μ_i`

## Not covered
The existence of an equilibrium state and interfaces between the phases.

## References
- J. W. Gibbs, *On the Equilibrium of Heterogeneous Substances*, Trans. Conn. Acad. Arts Sci.
  **3**, 108 and 343 (1875–1878)
-/

@[expose] public section

open Finset

namespace PhysicsMath.Thermodynamics.PhaseRule

open Equilibrium Mathematics

section General

variable {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : κ → Set E} {S : κ → E → ℝ} {X : κ → E}

/-- Any number of systems with the states `X α` are in equilibrium under exchange of all
quantities if no redistribution `d`, with `∑ d α = 0`, raises the total entropy. -/
def IsTotalEquilibrium [Fintype κ] (D : κ → Set E) (S : κ → E → ℝ) (X : κ → E) : Prop :=
  ∀ d : κ → E, ∑ α, d α = 0 → (∀ α, X α + d α ∈ D α) → ∑ α, S α (X α + d α) ≤ ∑ α, S α (X α)

/-- Every two phases are in equilibrium under exchange of everything exactly if all entropies
have the same derivative. -/
theorem pairwise_iff_fderiv_eq (hD : ∀ α, IsOpen (D α)) (hS : ∀ α, ConcaveOn ℝ (D α) (S α))
    (hX : ∀ α, X α ∈ D α) (hd : ∀ α, DifferentiableAt ℝ (S α) (X α)) :
    (∀ α β, IsExchangeEquilibrium (D α) (D β) (S α) (S β) ⊤ (X α) (X β))
      ↔ ∀ α β, fderiv ℝ (S α) (X α) = fderiv ℝ (S β) (X β) := by
  refine forall₂_congr fun α β => ?_
  rw [isExchangeEquilibrium_iff (hD α) (hD β) (hS α) (hS β) (hX α) (hX β) (hd α) (hd β)]
  exact ⟨fun h => ContinuousLinearMap.ext fun v => h v Submodule.mem_top,
    fun h v _ => by rw [h]⟩

/-- **Equilibrium of any number of phases**: no redistribution among all of them raises the
entropy exactly if every two of them are in equilibrium. -/
theorem isTotalEquilibrium_iff_pairwise [Fintype κ] (hD : ∀ α, IsOpen (D α))
    (hS : ∀ α, ConcaveOn ℝ (D α) (S α)) (hX : ∀ α, X α ∈ D α)
    (hd : ∀ α, DifferentiableAt ℝ (S α) (X α)) :
    IsTotalEquilibrium D S X
      ↔ ∀ α β, IsExchangeEquilibrium (D α) (D β) (S α) (S β) ⊤ (X α) (X β) := by
  classical
  constructor
  · intro h α β
    rcases eq_or_ne α β with rfl | hαβ
    · exact (isExchangeEquilibrium_iff (hD α) (hD α) (hS α) (hS α) (hX α) (hX α) (hd α)
        (hd α)).2 fun _ _ => rfl
    refine ⟨hX α, hX β, fun e _ h1 h2 => ?_⟩
    set δ : κ → E := Pi.single α e - Pi.single β e with hδ
    have hα : δ α = e := by simp [hδ, hαβ]
    have hβ : δ β = -e := by simp [hδ, hαβ.symm]
    have hγ : ∀ γ, γ ≠ α ∧ γ ≠ β → δ γ = 0 := fun γ hγ => by simp [hδ, hγ.1, hγ.2]
    have hsum : ∑ γ, δ γ = 0 := by
      rw [Fintype.sum_eq_add α β hαβ hγ, hα, hβ, add_neg_cancel]
    have hmem : ∀ γ, X γ + δ γ ∈ D γ := by
      intro γ
      by_cases h₁ : γ = α
      · subst h₁; rwa [hα]
      by_cases h₂ : γ = β
      · subst h₂; rwa [hβ, ← sub_eq_add_neg]
      rw [hγ γ ⟨h₁, h₂⟩, add_zero]
      exact hX γ
    have htot := h δ hsum hmem
    rw [← sub_nonpos, ← sum_sub_distrib,
      Fintype.sum_eq_add α β hαβ fun γ hg => by rw [hγ γ hg, add_zero, sub_self],
      hα, hβ, ← sub_eq_add_neg] at htot
    linarith
  · intro h d hsum hmem
    have he := (pairwise_iff_fderiv_eq hD hS hX hd).1 h
    rcases isEmpty_or_nonempty κ with _ | ⟨⟨α₀⟩⟩
    · simp
    have htan : ∀ α, S α (X α + d α) ≤ S α (X α) + fderiv ℝ (S α₀) (X α₀) (d α) := by
      intro α
      have := (hS α).le_add_fderiv (hX α) (hmem α) (hd α)
      rwa [add_sub_cancel_left, he α α₀] at this
    refine (sum_le_sum fun α _ => htan α).trans_eq ?_
    rw [sum_add_distrib, ← map_sum, hsum, map_zero, add_zero]

end General

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι] {D : κ → Set (MixtureState ι)}
  {S : κ → MixtureState ι → ℝ} {X : κ → MixtureState ι}

/-- **The conditions of equilibrium of phases**: every two phases are in equilibrium exactly if
all have the same temperature, pressure and chemical potentials. -/
theorem pairwise_iff_intensive_eq (hD : ∀ α, IsOpen (D α))
    (hS : ∀ α, ConcaveOn ℝ (D α) (S α)) (hX : ∀ α, X α ∈ D α)
    (hT : ∀ α, invTemperature (S α) (X α) ≠ 0) :
    (∀ α β, IsExchangeEquilibrium (D α) (D β) (S α) (S β) ⊤ (X α) (X β))
      ↔ ∀ α β, temperature (S α) (X α) = temperature (S β) (X β)
        ∧ pressure (S α) (X α) = pressure (S β) (X β)
        ∧ chemicalPotential (S α) (X α) = chemicalPotential (S β) (X β) := by
  rw [pairwise_iff_fderiv_eq hD hS hX fun α => differentiableAt_of_invTemperature_ne_zero (hT α)]
  exact forall₂_congr fun α _ => fderiv_eq_iff_intensive (hT α)

end PhysicsMath.Thermodynamics.PhaseRule
