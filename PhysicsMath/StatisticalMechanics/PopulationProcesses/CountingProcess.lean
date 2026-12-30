module

public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.Network
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Expectations

/-!
# The jump process that counts the molecules

In a volume `V` the state of a reaction network is the vector `n` of the numbers of molecules. The
reaction `r` turns `n` into `n + y' - y`, where `y` and `y'` are the reactant and product
complexes, and it happens at the rate `V k_r ∏ₛ nₛ (nₛ - 1) ⋯ (nₛ - yₛ + 1) / V^{yₛ}`: every way
to choose the molecules that react is equally likely. This is the description of a well stirred
mixture.

## Physical assumptions
- The numbers of molecules form a Markov jump process
  (`StochasticThermodynamics/Postulates.lean`), with the rates `reactionRate`. The rates are the
  description of the system.

## Main definitions
- `reactionRate`, `jump`, `countingRates`
- `IsConservedMass`, `massStates`

## Main results
- `sum_countingRates`: the mean change per time is a sum over the reactions
- `jump_mem_massStates`: reactions that occur keep the mass
- `exists_countingProcess`: the master equation has a solution

## References
- T. G. Kurtz, *The Relationship between Stochastic and Deterministic Models for Chemical
  Reactions*, J. Chem. Phys. **57**, 2976 (1972)
-/

@[expose] public section

open Finset Set
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.PopulationProcesses

open SelfOrganization

variable {σ ρ : Type*} [Fintype σ] {N : Network σ ρ} {V M : ℝ} {m : σ → ℝ} {n : σ → ℕ} {r : ρ}

/-- The **rate of the reaction `r`** among `n` molecules in the volume `V`:
`V k_r ∏ₛ (nₛ)_{yₛ} / V^{∑ yₛ}` with the falling factorial `(n)_y = n (n - 1) ⋯ (n - y + 1)`. -/
noncomputable def reactionRate (N : Network σ ρ) (V : ℝ) (n : σ → ℕ) (r : ρ) : ℝ :=
  V * N.rate r * (∏ s, ((n s).descFactorial (N.reactant r s) : ℝ)) / V ^ ∑ s, N.reactant r s

/-- The numbers of molecules after one reaction `r`. -/
def jump (N : Network σ ρ) (r : ρ) (n : σ → ℕ) : σ → ℕ :=
  fun s => n s - N.reactant r s + N.product r s

theorem reactionRate_nonneg (hV : 0 ≤ V) (n : σ → ℕ) (r : ρ) : 0 ≤ reactionRate N V n r :=
  div_nonneg (mul_nonneg (mul_nonneg hV (N.rate_pos r).le)
    (prod_nonneg fun _ _ => Nat.cast_nonneg _)) (pow_nonneg hV _)

/-- A reaction occurs only if its reactants are present. -/
theorem reactant_le_of_reactionRate_ne_zero (h : reactionRate N V n r ≠ 0) (s : σ) :
    N.reactant r s ≤ n s := by
  by_contra hs
  refine h ?_
  rw [reactionRate, prod_eq_zero (mem_univ s), mul_zero, zero_div]
  rw [Nat.descFactorial_eq_zero_iff_lt.2 (not_le.1 hs), Nat.cast_zero]

omit [Fintype σ] in
/-- If the reactants are present, a reaction changes the numbers by the reaction vector. -/
theorem cast_jump (h : ∀ s, N.reactant r s ≤ n s) (s : σ) :
    (jump N r n s : ℝ) = n s + N.reactionVector r s := by
  rw [jump, Network.reactionVector, Nat.cast_add, Nat.cast_sub (h s)]
  ring

/-- The **rates of the jump process** on a finite set `S` of states. -/
noncomputable def countingRates [Fintype ρ] [DecidableEq σ] (N : Network σ ρ) (V : ℝ)
    (S : Finset (σ → ℕ)) (n n' : S) : ℝ :=
  ∑ r, if (n' : σ → ℕ) = jump N r n then reactionRate N V n r else 0

theorem isRateMatrix_countingRates [Fintype ρ] [DecidableEq σ] (hV : 0 ≤ V)
    (S : Finset (σ → ℕ)) : IsRateMatrix (countingRates N V S) := fun _ _ _ =>
  sum_nonneg fun _ _ => by
    split_ifs
    exacts [reactionRate_nonneg hV _ _, le_rfl]

/-- **The mean change per time** of a function of the numbers of molecules: a sum over the
reactions, if the reactions that occur do not leave the set of states. -/
theorem sum_countingRates [Fintype ρ] [DecidableEq σ] {G : Type*} [AddCommGroup G] [Module ℝ G]
    {S : Finset (σ → ℕ)} (hS : ∀ n ∈ S, ∀ r, reactionRate N V n r ≠ 0 → jump N r n ∈ S) (n : S)
    (g : (σ → ℕ) → G) :
    ∑ n' : S, countingRates N V S n n' • (g n' - g n)
      = ∑ r, reactionRate N V n r • (g (jump N r n) - g n) := by
  simp only [countingRates, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : reactionRate N V n r = 0
  · simp [h]
  have hmem := hS n n.2 r h
  rw [sum_eq_single (⟨_, hmem⟩ : S)]
  · rw [ite_eq_left rfl]
  · intro b _ hb
    rw [ite_eq_right fun e => hb (Subtype.ext e), zero_smul]
  · exact fun hn => absurd (Finset.mem_univ _) hn

/-! ### A conserved mass makes the set of states finite -/

/-- The weights `m` are a **conserved mass**: they are positive, and no reaction changes
`∑ₛ mₛ nₛ`. -/
def IsConservedMass (N : Network σ ρ) (m : σ → ℝ) : Prop :=
  (∀ s, 0 < m s) ∧ ∀ r, ∑ s, m s * N.reactionVector r s = 0

/-- The states of mass at most `M`. For positive weights they are all of them
(`mem_massStates`). -/
noncomputable def massStates [DecidableEq σ] (m : σ → ℝ) (M : ℝ) : Finset (σ → ℕ) :=
  (Fintype.piFinset fun s => range (⌊M / m s⌋₊ + 1)).filter fun n => ∑ s, m s * n s ≤ M

theorem mem_massStates [DecidableEq σ] (hm : ∀ s, 0 < m s) :
    n ∈ massStates m M ↔ ∑ s, m s * n s ≤ M := by
  rw [massStates, mem_filter, and_iff_right_of_imp]
  intro h
  rw [Fintype.mem_piFinset]
  intro s
  rw [Finset.mem_range, Nat.lt_succ_iff]
  refine Nat.le_floor ?_
  rw [le_div_iff₀' (hm s)]
  exact (single_le_sum (f := fun s => m s * (n s : ℝ))
    (fun u _ => mul_nonneg (hm u).le (Nat.cast_nonneg _)) (mem_univ s)).trans h

/-- **Reactions that occur do not change the mass**, so they stay in the set of states. -/
theorem jump_mem_massStates [DecidableEq σ] (h : IsConservedMass N m) (hn : n ∈ massStates m M)
    (hr : reactionRate N V n r ≠ 0) : jump N r n ∈ massStates m M := by
  rw [mem_massStates h.1] at hn ⊢
  have hle := reactant_le_of_reactionRate_ne_zero hr
  simp only [cast_jump hle, mul_add, sum_add_distrib, h.2 r, add_zero]
  exact hn

/-- **The master equation of the counting process has a solution** for all times, for every
initial distribution, and its values are distributions. -/
theorem exists_countingProcess [Fintype ρ] [DecidableEq σ] (hV : 0 ≤ V) (S : Finset (σ → ℕ))
    {p₀ : S → ℝ} (h₀ : IsDistribution p₀) :
    ∃ p : ℝ → S → ℝ, p 0 = p₀ ∧
      SolvesMasterEquation (fun _ => countingRates N V S) p (Ici 0) ∧
      ∀ t, 0 ≤ t → IsDistribution (p t) := by
  obtain ⟨p, h0, hp⟩ := exists_solution (r := fun _ => countingRates N V S)
    (fun _ _ => continuous_const) p₀
  have hp' : SolvesMasterEquation (fun _ => countingRates N V S) p (Ici 0) :=
    fun t _ i => (hp t (mem_univ _) i).mono (subset_univ _)
  exact ⟨p, h0, hp', fun t ht => isDistribution_of_solves_Ici (isRateMatrix_countingRates hV S)
    hp' (h0 ▸ h₀) ht⟩

end PhysicsMath.StatisticalMechanics.PopulationProcesses
