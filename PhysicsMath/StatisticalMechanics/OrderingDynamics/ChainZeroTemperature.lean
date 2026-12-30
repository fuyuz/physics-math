module

public import PhysicsMath.StatisticalMechanics.OrderingDynamics.Chain
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.VoterModel

/-!
# The Ising chain at zero temperature

At `γ = 1` Glauber's dynamics of the ring is the voter model in which every site takes the opinion
of each neighbour at the rate `½`. The mean magnetization is conserved, the two configurations with
all spins equal are absorbing and are reached with probability one, and all spins point up in the
end with the probability `(1 + m(0))/2`.

## Physical assumptions
Those of `Chain.lean`, at zero temperature.

## Main results
- `chainRates_one_eq_voterRates`
- `magnetization_conserved`
- `chainRate_one_of_consensus`: the states with all spins equal are absorbing
- `tendsto_chain_consensus`, `tendsto_chain_prob_all_up`

## References
- R. J. Glauber, *Time-Dependent Statistics of the Ising Model*, J. Math. Phys. **4**, 294 (1963)
- A. J. Bray, *Theory of phase-ordering kinetics*, Adv. Phys. **43**, 357 (1994)
-/

@[expose] public section

open Finset Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics Canonical StochasticThermodynamics ExclusionProcesses

variable {N : ℕ} [NeZero N] {p : ℝ → (ZMod N → ℤˣ) → ℝ}

/-- The matrix of the voter model on the ring: each neighbour has the rate `½`. -/
noncomputable def ringWalk (N : ℕ) (i j : ZMod N) : ℝ := cycleMatrix 0 (1 / 2) i j

omit [NeZero N] in
theorem ringWalk_nonneg (i j : ZMod N) : 0 ≤ ringWalk N i j := by
  unfold ringWalk cycleMatrix
  split_ifs <;> norm_num

theorem sum_ringWalk (i : ZMod N) : ∑ j, ringWalk N i j = 1 := by
  unfold ringWalk
  rw [sum_cycleMatrix]
  ring

theorem isIrreducible_ringWalk : IsIrreducible (ringWalk N) := by
  have step : ∀ a : ZMod N, Relation.ReflTransGen
      (fun x y => x ≠ y ∧ 0 < ringWalk N x y) a (a + 1) := fun a => by
    rcases eq_or_ne a (a + 1) with h | h
    · rw [← h]
    refine .single ⟨h, ?_⟩
    unfold ringWalk cycleMatrix
    rw [ite_eq_right h.symm, ite_eq_left (rfl : a + 1 = a + 1), zero_add]
    split_ifs <;> norm_num
  have walk : ∀ (a : ZMod N) (n : ℕ), Relation.ReflTransGen
      (fun x y => x ≠ y ∧ 0 < ringWalk N x y) a (a + n) := fun a n => by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (step _)
  intro a b
  have h := walk a (b - a).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h

/-- **At zero temperature the chain is the voter model** on the ring. -/
theorem chainRates_one_eq_voterRates : chainRates (N := N) 1 = voterRates (ringWalk N) := by
  unfold chainRates voterRates
  congr 1
  funext i σ
  have h : voterRate (ringWalk N) i σ
      = (1 - spin σ i * ∑ j, ringWalk N i j * spin σ j) / 2 := by
    have e : ∀ j, ringWalk N i j * ((1 - spin σ i * spin σ j) / 2)
        = ringWalk N i j / 2 - spin σ i / 2 * (ringWalk N i j * spin σ j) := fun j => by ring
    simp only [voterRate, e, sum_sub_distrib, ← sum_div, sum_ringWalk, ← mul_sum]
    ring
  rw [h, chainRate]
  unfold ringWalk
  rw [sum_cycleMatrix_mul]
  ring

omit [NeZero N] in
/-- The configurations with all spins equal are **absorbing** at zero temperature. -/
theorem chainRate_one_of_consensus {σ : ZMod N → ℤˣ} (h : ∀ i j, σ i = σ j) (i : ZMod N) :
    chainRate 1 i σ = 0 := by
  have e : ∀ j, spin σ j = spin σ i := fun j => by rw [spin, spin, h j i]
  rw [chainRate, e (i - 1), e (i + 1)]
  linear_combination (-1 / 2 : ℝ) * spin_mul_self σ i

/-- **The mean magnetization is conserved** at zero temperature. -/
theorem magnetization_conserved (hp : SolvesMasterEquation (fun _ => chainRates 1) p (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, (meanOf (p t) fun σ => spin σ i) = ∑ i, meanOf (p 0) fun σ => spin σ i := by
  rw [magnetization_eq_exp hp ht, sub_self, neg_zero, zero_mul, Real.exp_zero, mul_one]

/-- **All spins agree in the end**, with probability one. -/
theorem tendsto_chain_consensus (hp : SolvesMasterEquation (fun _ => chainRates 1) p (Ici 0))
    (h0 : ∀ σ, 0 ≤ p 0 σ) :
    Tendsto (fun t => ∑ σ with ¬∀ i j, σ i = σ j, p t σ) atTop (𝓝 0) := by
  rw [chainRates_one_eq_voterRates] at hp
  exact tendsto_consensus ringWalk_nonneg isIrreducible_ringWalk hp h0

/-- **All spins point up in the end with the probability `(1 + m(0))/2`**, where `m(0)` is the
initial mean magnetization per spin. -/
theorem tendsto_chain_prob_all_up
    (hp : SolvesMasterEquation (fun _ => chainRates 1) p (Ici 0)) (h0 : IsDistribution (p 0)) :
    Tendsto (fun t => p t fun _ => 1) atTop
      (𝓝 ((1 + (∑ i, meanOf (p 0) fun σ => spin σ i) / N) / 2)) := by
  rw [chainRates_one_eq_voterRates] at hp
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hd : IsDistribution fun _ : ZMod N => (N : ℝ)⁻¹ := by
    refine ⟨fun _ => inv_nonneg.2 (Nat.cast_nonneg _), ?_⟩
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ hN]
  have hst : IsStationaryDistribution (ringWalk N) fun _ => (N : ℝ)⁻¹ := fun i => by
    have hsym : ∀ a b : ZMod N, ringWalk N a b = ringWalk N b a := fun a b => by
      unfold ringWalk cycleMatrix
      have h1 : (b = a - 1) = (a = b + 1) := propext (by rw [eq_sub_iff_add_eq, eq_comm])
      have h2 : (b = a + 1) = (a = b - 1) := propext (by rw [eq_sub_iff_add_eq, eq_comm])
      simp only [h1, h2, neg_zero, ite_self, zero_add, add_comm]
    refine sum_eq_zero fun j _ => sub_eq_zero.2 ?_
    unfold flux
    rcases eq_or_ne j i with rfl | h
    · rfl
    rw [ite_eq_right h, ite_eq_right h.symm, hsym]
  have h := tendsto_prob_all_up ringWalk_nonneg sum_ringWalk isIrreducible_ringWalk hd hst hp h0
  rwa [← mul_sum, inv_mul_eq_div] at h

end PhysicsMath.StatisticalMechanics.OrderingDynamics
