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
- `productWeight`, `productDistribution`

## Main results
- `sum_inflow_eq_outflow_productWeight`: the product weight balances gain and loss in every state
- `isStationaryDistribution_productDistribution`: on the states of bounded mass it is a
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
noncomputable def productDistribution (V : ℝ) (cs : σ → ℝ) (S : Finset (σ → ℕ)) (n : S) : ℝ :=
  productWeight V cs n.1 / ∑ k ∈ S, productWeight V cs k

theorem productWeight_pos (hV : 0 < V) (hcs : ∀ s, 0 < cs s) (n : σ → ℕ) :
    0 < productWeight V cs n :=
  prod_pos fun s _ => div_pos (pow_pos (mul_pos hV (hcs s)) _)
    (Nat.cast_pos.2 (Nat.factorial_pos _))

theorem isDistribution_productDistribution (hV : 0 < V) (hcs : ∀ s, 0 < cs s)
    {S : Finset (σ → ℕ)} (hS : S.Nonempty) : IsDistribution (productDistribution V cs S) := by
  have h : 0 < ∑ k ∈ S, productWeight V cs k :=
    sum_pos (fun k _ => productWeight_pos hV hcs k) hS
  refine ⟨fun n => div_nonneg (productWeight_pos hV hcs _).le h.le, ?_⟩
  unfold productDistribution
  rw [← sum_div, univ_eq_attach, sum_attach S (productWeight V cs), div_self h.ne']

/-- **The product distribution is stationary** on the states of mass at most `M`, if a mass is
conserved and `c*` is complex balanced. It is a probability distribution for `M ≥ 0`, `V > 0` and
`c* > 0`. -/
theorem isStationaryDistribution_productDistribution [Fintype ρ] [DecidableEq σ]
    (hN : IsConservedMass N m) (hbal : N.IsComplexBalanced cs) (hV : V ≠ 0) :
    IsStationaryDistribution (countingRates N V (massStates m M))
      (productDistribution V cs (massStates m M)) := by
  obtain ⟨S, hS⟩ : ∃ S, S = massStates m M := ⟨_, rfl⟩
  rw [← hS]
  intro i
  set Z := ∑ k ∈ S, productWeight V cs k with hZ
  have hclosed : ∀ k ∈ S, ∀ r, reactionRate N V k r ≠ 0 → jump N r k ∈ S := fun k hk r hr =>
    hS ▸ jump_mem_massStates hN (hS ▸ hk) hr
  -- the loss
  have hout : ∑ j, countingRates N V S i j = ∑ r, reactionRate N V i.1 r := by
    unfold countingRates
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    by_cases h : reactionRate N V i.1 r = 0
    · simp [h]
    rw [sum_eq_single (⟨_, hclosed i.1 i.2 r h⟩ : S)]
    · rw [ite_eq_left rfl]
    · exact fun b _ hb => ite_eq_right fun e => hb (Subtype.ext e)
    · exact fun hn => absurd (mem_univ _) hn
  -- the gain
  have hin : ∑ j : S, productWeight V cs j.1 * countingRates N V S j i
      = ∑ r, if ∀ s, N.product r s ≤ i.1 s then
          reactionRate N V (fun s => i.1 s - N.product r s + N.reactant r s) r
            * productWeight V cs (fun s => i.1 s - N.product r s + N.reactant r s) else 0 := by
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
    split_ifs with h
    · set k : σ → ℕ := fun s => i.1 s - N.product r s + N.reactant r s with hk
      have hjump : jump N r k = i.1 := funext fun s => by
        have := h s
        simp only [jump, hk]
        omega
      by_cases h0 : reactionRate N V k r = 0
      · rw [h0, zero_mul]
        refine sum_eq_zero fun j _ => ?_
        split_ifs with e
        · by_cases hj : reactionRate N V j.1 r = 0
          · rw [hj, mul_zero]
          · exact absurd ((hsource j.1 hj e).2 ▸ h0) hj
        · exact mul_zero _
      -- the state before the reaction belongs to the states
      have hkS : k ∈ S := by
        have hi : i.1 ∈ massStates m M := hS ▸ i.2
        rw [mem_massStates hN.1] at hi
        rw [hS, mem_massStates hN.1]
        have hle := reactant_le_of_reactionRate_ne_zero h0
        have hmass : ∑ s, m s * (jump N r k s : ℝ) = ∑ s, m s * (k s : ℝ) := by
          simp only [cast_jump hle, mul_add, sum_add_distrib, hN.2 r, add_zero]
        rw [← hmass, hjump]
        exact hi
      rw [sum_eq_single (⟨k, hkS⟩ : S)]
      · rw [ite_eq_left hjump.symm, mul_comm]
      · intro b _ hb
        split_ifs with e
        · by_cases hj : reactionRate N V b.1 r = 0
          · rw [hj, mul_zero]
          · exact absurd (Subtype.ext (hsource b.1 hj e).2) hb
        · exact mul_zero _
      · exact fun hn => absurd (mem_univ _) hn
    · refine sum_eq_zero fun j _ => ?_
      split_ifs with e
      · by_cases hj : reactionRate N V j.1 r = 0
        · rw [hj, mul_zero]
        · exact absurd (hsource j.1 hj e).1 h
      · exact mul_zero _
  have hflux : ∀ a b : S, flux (countingRates N V S) (productDistribution V cs S) a b
      - flux (countingRates N V S) (productDistribution V cs S) b a
      = (productWeight V cs a.1 * countingRates N V S a b
        - productWeight V cs b.1 * countingRates N V S b a) / Z := fun a b => by
    unfold flux productDistribution
    rcases eq_or_ne a b with rfl | hab
    · simp
    rw [ite_eq_right hab, ite_eq_right hab.symm, ← hZ]
    ring
  simp only [masterRHS, hflux, ← sum_div, sum_sub_distrib]
  rw [hin, ← mul_sum, hout, mul_sum, sum_inflow_eq_outflow_productWeight hbal hV]
  rw [sum_congr rfl fun r _ => mul_comm (productWeight V cs i.1) _, sub_self, zero_div]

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
