module

public import PhysicsMath.Mathematics.PoissonWeightLimit
public import PhysicsMath.StatisticalMechanics.PopulationProcesses.CountingProcess
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.ComplexBalance
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary

/-!
# Product-form stationary distributions and the free energy

If a network has a complex balanced state `c*`, the product of Poisson weights
`∏ₛ (V c*ₛ)^{nₛ}/nₛ!` is stationary for the jump process that counts the molecules (Anderson,
Craciun, Kurtz). For large volumes the Poisson probability of the composition `c` vanishes like
`e^{-V G(c)}`, where `G(c) = ∑ (c (log (c/c*) - 1) + c*)` is the free energy of Horn and Jackson,
which does not increase along mass action (`ReactionNetworks/ComplexBalance.lean`). So the function
that decreases in the deterministic motion is the rate at which the stationary probability of a
composition vanishes.

## Physical assumptions
The numbers of molecules form a Markov jump process (`StochasticThermodynamics/Postulates.lean`)
with the rates `reactionRate`.

## Main definitions
- `productWeight`, `poissonProductDistribution`

## Main results
- `sum_inflow_eq_outflow_productWeight`: the product weight balances gain and loss in every state
- `isStationaryDistribution_poissonProductDistribution`: on the states of bounded mass it is a
  stationary distribution
- `tendsto_neg_log_poisson_prod_div`: `-(1/V) log ∏ Poisson(V c*ₛ){⌊V cₛ⌋} → G(c)`

Not covered: the converse, networks without complex balanced states, the asymptotics of the
normalized distribution on one conservation class.

## References
- D. F. Anderson, G. Craciun, T. G. Kurtz, *Product-Form Stationary Distributions for Deficiency
  Zero Chemical Reaction Networks*, Bull. Math. Biol. **72**, 1947 (2010)
- D. F. Anderson, G. Craciun, M. Gopalkrishnan, C. Wiuf, *Lyapunov Functions, Stationary
  Distributions, and Non-equilibrium Potential for Reaction Networks*, Bull. Math. Biol. **77**,
  1744 (2015)
-/

@[expose] public section

open Finset Filter Real
open scoped Topology Nat
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.PopulationProcesses

open SelfOrganization Mathematics

variable {σ ρ : Type*} [Fintype σ] {N : Network σ ρ} {V M : ℝ} {cs m : σ → ℝ}
  {n : σ → ℕ}

/-- The **product of Poisson weights** `∏ₛ (V c*ₛ)^{nₛ}/nₛ!`. -/
noncomputable def productWeight (V : ℝ) (cs : σ → ℝ) (n : σ → ℕ) : ℝ :=
  ∏ s, (V * cs s) ^ n s / (n s)!

/-- The flow out of a state by one reaction is the rate of mass action at `c*` times the product
weight of the molecules that are left over. -/
theorem reactionRate_mul_productWeight (hV : V ≠ 0) (n : σ → ℕ) (r : ρ) :
    reactionRate N V n r * productWeight V cs n
      = V * N.massActionRate cs r
        * if ∀ s, N.reactant r s ≤ n s then productWeight V cs (fun s => n s - N.reactant r s)
          else 0 := by
  split_ifs with h
  · have hs : ∀ s, ((n s).descFactorial (N.reactant r s) : ℝ) / V ^ N.reactant r s
        * ((V * cs s) ^ n s / (n s)!)
        = cs s ^ N.reactant r s
          * ((V * cs s) ^ (n s - N.reactant r s) / (n s - N.reactant r s)!) := fun s => by
      have h1 : ((n s - N.reactant r s)! : ℝ) * (n s).descFactorial (N.reactant r s) = (n s)! := by
        exact_mod_cast Nat.factorial_mul_descFactorial (h s)
      have h2 : (V * cs s) ^ n s
          = (V * cs s) ^ (n s - N.reactant r s) * (V * cs s) ^ N.reactant r s := by
        rw [← pow_add, Nat.sub_add_cancel (h s)]
      have h3 : ((n s).descFactorial (N.reactant r s) : ℝ) ≠ 0 := by
        rw [Nat.cast_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt, not_lt]
        exact h s
      have h4 : ((n s - N.reactant r s)! : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [← h1, h2, mul_pow V (cs s) (N.reactant r s)]
      field_simp
    have hprod := prod_congr (s₁ := univ) rfl fun s _ => hs s
    rw [prod_mul_distrib, prod_mul_distrib, prod_div_distrib, prod_pow_eq_pow_sum] at hprod
    rw [reactionRate, Network.massActionRate, productWeight, productWeight]
    linear_combination (V * N.rate r) * hprod
  · rw [not_forall] at h
    obtain ⟨s, hs⟩ := h
    have h0 : reactionRate N V n r = 0 := by
      by_contra h'
      exact hs (reactant_le_of_reactionRate_ne_zero h' s)
    rw [h0, zero_mul, mul_zero]

/-- **Stationarity in every state**: with a complex balanced state `c*`, the gain of the product
weight in the state `n` equals its loss. The reaction `r` leads to `n` from `n - y' + y`, if the
products `y'` are among the molecules of `n`. -/
theorem sum_inflow_eq_outflow_productWeight [Fintype ρ] (hbal : N.IsComplexBalanced cs)
    (hV : V ≠ 0) (n : σ → ℕ) :
    ∑ r, (if ∀ s, N.product r s ≤ n s then
        reactionRate N V (fun s => n s - N.product r s + N.reactant r s) r
          * productWeight V cs (fun s => n s - N.product r s + N.reactant r s) else 0)
      = ∑ r, reactionRate N V n r * productWeight V cs n := by
  set f : (σ → ℕ) → ℝ := fun z =>
    if ∀ s, z s ≤ n s then productWeight V cs (fun s => n s - z s) else 0 with hf
  have hout : ∑ r, reactionRate N V n r * productWeight V cs n
      = V * ∑ r, N.massActionRate cs r * f (N.reactant r) := by
    rw [mul_sum]
    exact sum_congr rfl fun r _ => by
      rw [reactionRate_mul_productWeight hV, mul_assoc]
  have hin : ∀ r, (if ∀ s, N.product r s ≤ n s then
        reactionRate N V (fun s => n s - N.product r s + N.reactant r s) r
          * productWeight V cs (fun s => n s - N.product r s + N.reactant r s) else 0)
      = V * (N.massActionRate cs r * f (N.product r)) := fun r => by
    by_cases h : ∀ s, N.product r s ≤ n s
    · have h1 : ∀ s, N.reactant r s ≤ n s - N.product r s + N.reactant r s := fun s =>
        Nat.le_add_left _ _
      simp only [hf, ite_eq_left h]
      rw [reactionRate_mul_productWeight hV, ite_eq_left h1, mul_assoc]
      simp only [add_tsub_cancel_right]
    · simp only [hf, ite_eq_right h, mul_zero]
  rw [hout, sum_congr rfl fun r _ => hin r, ← mul_sum, hbal.sum_eq f]

/-- The product weights, normalized on the finite set of states `S`. -/
noncomputable def poissonProductDistribution (V : ℝ) (cs : σ → ℝ) (S : Finset (σ → ℕ))
    (n : S) : ℝ :=
  productWeight V cs n.1 / ∑ k ∈ S, productWeight V cs k

/-- For `V > 0` and `c* > 0` every product weight is positive. -/
theorem productWeight_pos (hV : 0 < V) (hcs : ∀ s, 0 < cs s) (n : σ → ℕ) :
    0 < productWeight V cs n :=
  prod_pos fun s _ => div_pos (pow_pos (mul_pos hV (hcs s)) _)
    (Nat.cast_pos.2 (Nat.factorial_pos _))

/-- The normalized product weights are a probability distribution on every nonempty set. -/
theorem isDistribution_poissonProductDistribution (hV : 0 < V) (hcs : ∀ s, 0 < cs s)
    {S : Finset (σ → ℕ)} (hS : S.Nonempty) :
    IsDistribution (poissonProductDistribution V cs S) := by
  have h : 0 < ∑ k ∈ S, productWeight V cs k :=
    sum_pos (fun k _ => productWeight_pos hV hcs k) hS
  refine ⟨fun n => div_nonneg (productWeight_pos hV hcs _).le h.le, ?_⟩
  unfold poissonProductDistribution
  rw [← sum_div, univ_eq_attach, sum_attach S (productWeight V cs), div_self h.ne']

/-- **The product distribution is stationary** on the states of mass at most `M`, if a mass is
conserved and `c*` is complex balanced. It is a probability distribution for `M ≥ 0`, `V > 0` and
`c* > 0`. -/
theorem isStationaryDistribution_poissonProductDistribution [Fintype ρ] [DecidableEq σ]
    (hN : IsConservedMass N m) (hbal : N.IsComplexBalanced cs) (hV : V ≠ 0) :
    IsStationaryDistribution (countingRates N V (massStates m M))
      (poissonProductDistribution V cs (massStates m M)) := fun i => by
  unfold poissonProductDistribution
  rw [masterRHS_countingRates (fun _ hk _ => jump_mem_massStates hN hk)
    (fun _ hk _ => source_mem_massStates hN hk)
    (fun k => productWeight V cs k / ∑ l ∈ massStates m M, productWeight V cs l)]
  set Z := ∑ l ∈ massStates m M, productWeight V cs l
  have h : ∀ (P : Prop) [Decidable P] (a : ℝ),
      (if P then a / Z else 0) = (if P then a else 0) / Z := fun P _ a => by
    split_ifs
    exacts [rfl, (zero_div _).symm]
  simp only [← mul_div_assoc, h, ← sum_div]
  rw [sum_inflow_eq_outflow_productWeight hbal hV, sub_self]

/-- **The free energy of Horn and Jackson is the rate function of the stationary weights**: the
Poisson probability of the numbers `⌊V c⌋` for the means `V c*` behaves like `e^{-V G(c)}`, where
`G = relEntropy c*`. -/
theorem tendsto_neg_log_poisson_prod_div {c : σ → ℝ} (hcs : ∀ s, 0 < cs s) (hc : ∀ s, 0 ≤ c s) :
    Tendsto (fun V : ℝ => -log (∏ s, exp (-(V * cs s)) * (V * cs s) ^ ⌊V * c s⌋₊
      / ⌊V * c s⌋₊ !) / V) atTop (𝓝 (relEntropy cs c)) := by
  have h := tendsto_finsetSum univ fun s (_ : s ∈ univ) =>
    tendsto_neg_log_poissonWeight_div (hcs s) (hc s)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with V hV
  rw [log_prod fun s _ => ?_, ← sum_neg_distrib, sum_div]
  exact (div_pos (mul_pos (exp_pos _) (pow_pos (mul_pos hV (hcs s)) _))
    (Nat.cast_pos.2 (Nat.factorial_pos _))).ne'

end PhysicsMath.StatisticalMechanics.PopulationProcesses
