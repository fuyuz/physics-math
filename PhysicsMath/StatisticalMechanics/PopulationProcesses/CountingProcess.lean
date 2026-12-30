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
- `masterRHS_countingRates`: the master equation as gain and loss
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

/-! ### The master equation as gain and loss -/

/-- **Gain minus loss**: if the set of states is closed under the reactions that occur, forwards and
backwards, the right-hand side of the master equation in the state `i` is the sum over the reactions
of the flow into `i` from `i - y' + y`, minus the flow out of `i`. -/
theorem masterRHS_countingRates [Fintype ρ] [DecidableEq σ] {S : Finset (σ → ℕ)}
    (hS : ∀ n ∈ S, ∀ r, reactionRate N V n r ≠ 0 → jump N r n ∈ S)
    (hS' : ∀ n ∈ S, ∀ r, (∀ s, N.product r s ≤ n s) →
      reactionRate N V (fun s => n s - N.product r s + N.reactant r s) r ≠ 0 →
      (fun s => n s - N.product r s + N.reactant r s) ∈ S)
    (q : (σ → ℕ) → ℝ) (i : S) :
    masterRHS (countingRates N V S) (fun n : S => q n) i
      = ∑ r, (if ∀ s, N.product r s ≤ i.1 s then
          reactionRate N V (fun s => i.1 s - N.product r s + N.reactant r s) r
            * q (fun s => i.1 s - N.product r s + N.reactant r s) else 0)
        - ∑ r, reactionRate N V i r * q i := by
  have hflux : ∀ a b : S, flux (countingRates N V S) (fun n : S => q n) a b
      - flux (countingRates N V S) (fun n : S => q n) b a
      = q a * countingRates N V S a b - q b * countingRates N V S b a := fun a b => by
    unfold flux
    rcases eq_or_ne a b with rfl | hab
    · simp
    rw [ite_eq_right hab, ite_eq_right hab.symm]
  have hout : ∑ j, countingRates N V S i j = ∑ r, reactionRate N V i.1 r := by
    unfold countingRates
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    by_cases h : reactionRate N V i.1 r = 0
    · simp [h]
    rw [sum_eq_single (⟨_, hS i.1 i.2 r h⟩ : S)]
    · rw [ite_eq_left rfl]
    · exact fun b _ hb => ite_eq_right fun e => hb (Subtype.ext e)
    · exact fun hn => absurd (Finset.mem_univ _) hn
  have hin : ∑ j : S, q j * countingRates N V S j i
      = ∑ r, if ∀ s, N.product r s ≤ i.1 s then
          reactionRate N V (fun s => i.1 s - N.product r s + N.reactant r s) r
            * q (fun s => i.1 s - N.product r s + N.reactant r s) else 0 := by
    simp only [countingRates, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    have hsource : ∀ j : σ → ℕ, reactionRate N V j r ≠ 0 → i.1 = jump N r j →
        (∀ s, N.product r s ≤ i.1 s)
          ∧ j = fun s => i.1 s - N.product r s + N.reactant r s := by
      intro j hj e
      have hle := reactant_le_of_reactionRate_ne_zero hj
      have he : ∀ s, i.1 s = j s - N.reactant r s + N.product r s := fun s => congrFun e s
      refine ⟨fun s => by rw [he s]; exact Nat.le_add_left _ _, funext fun s => ?_⟩
      have := hle s
      have := he s
      omega
    -- the terms from states in which the reaction does not occur vanish
    have hzero : ∀ j : S, (reactionRate N V j.1 r ≠ 0 → i.1 ≠ jump N r j.1) →
        q j * (if (i : σ → ℕ) = jump N r j then reactionRate N V j r else 0) = 0 := by
      intro j hj
      split_ifs with e
      · rw [not_imp_not.1 hj e, mul_zero]
      · exact mul_zero _
    split_ifs with h
    · set k : σ → ℕ := fun s => i.1 s - N.product r s + N.reactant r s with hk
      have hjump : jump N r k = i.1 := funext fun s => by
        have := h s
        simp only [jump, hk]
        omega
      by_cases h0 : reactionRate N V k r = 0
      · rw [h0, zero_mul]
        exact sum_eq_zero fun j _ => hzero j fun hj e => hj ((hsource j.1 hj e).2 ▸ h0)
      rw [sum_eq_single (⟨k, hS' i.1 i.2 r h h0⟩ : S)]
      · rw [ite_eq_left hjump.symm, mul_comm]
      · exact fun b _ hb => hzero b fun hj e => hb (Subtype.ext (hsource b.1 hj e).2)
      · exact fun hn => absurd (Finset.mem_univ _) hn
    · exact sum_eq_zero fun j _ => hzero j fun hj e => h (hsource j.1 hj e).1
  simp only [masterRHS, hflux, sum_sub_distrib]
  rw [hin, ← mul_sum, hout, mul_sum]
  exact congrArg _ (sum_congr rfl fun r _ => mul_comm _ _)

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

/-- With a conserved mass, the states before the reactions that occur belong to the states of
bounded mass, too. -/
theorem source_mem_massStates [DecidableEq σ] (h : IsConservedMass N m) (hn : n ∈ massStates m M)
    (hp : ∀ s, N.product r s ≤ n s)
    (hr : reactionRate N V (fun s => n s - N.product r s + N.reactant r s) r ≠ 0) :
    (fun s => n s - N.product r s + N.reactant r s) ∈ massStates m M := by
  set k : σ → ℕ := fun s => n s - N.product r s + N.reactant r s with hk
  have hjump : jump N r k = n := funext fun s => by
    have := hp s
    simp only [jump, hk]
    omega
  have hle := reactant_le_of_reactionRate_ne_zero hr
  have hmass : ∑ s, m s * (jump N r k s : ℝ) = ∑ s, m s * (k s : ℝ) := by
    simp only [cast_jump hle, mul_add, sum_add_distrib, h.2 r, add_zero]
  rw [mem_massStates h.1] at hn ⊢
  rwa [← hmass, hjump]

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
