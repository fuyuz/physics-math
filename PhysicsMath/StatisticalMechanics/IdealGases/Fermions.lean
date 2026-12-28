module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Basic

/-!
# The ideal Fermi gas with finitely many one-particle states

Identical fermions without interaction, with finitely many one-particle states `k` of energies
`ε k`. A microstate of the gas is the set of occupied one-particle states: each state holds at most
one particle, and it does not matter which of the identical particles it is. This is how the
exclusion principle enters. It is part of the description of the system and is not derived here.

The gas exchanges energy and particles with a reservoir, so its equilibrium state is the grand
canonical distribution. All results hold for all real `β` and `μ`, except the limit `β → ∞` of zero
temperature.

## Physical assumptions
- The principle of maximum entropy (see `GrandCanonical/Basic.lean`).
- The exclusion principle and the indistinguishability of the particles, in the choice of the
  microstates; no interaction, so that the energy is the sum of the one-particle energies.

## Main results
- `grandPartitionFunction_fermion`: `Ξ = ∏ (1 + exp (-β (ε k - μ)))`
- `grandCanonical_fermion`: the distribution is a product over the one-particle states
- `probability_occupied_empty`: the occupations are independent
- `meanOccupation_fermion`: the mean occupation is `n k = 1/(exp (β (ε k - μ)) + 1)`
- `meanNumber_fermion`, `meanEnergy_fermion`, `numberVariance_fermion`
- `entropy_fermion`: `S = -∑ (n log n + (1 - n) log (1 - n))`
- `tendsto_fermiOccupation_of_lt`, `…_of_gt`, `…_of_eq`: at zero temperature the states below `μ`
  are occupied and those above are empty

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §53, §55
-/

@[expose] public section

open Real Filter Finset PhysicsMath.StatisticalMechanics.Canonical
  PhysicsMath.StatisticalMechanics.GrandCanonical
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.IdealGases

variable {κ : Type*} {ε : κ → ℝ} {β μ : ℝ}

/-- The energy of the microstate in which the one-particle states in `s` are occupied. -/
def fermionEnergy (ε : κ → ℝ) (s : Finset κ) : ℝ :=
  ∑ k ∈ s, ε k

/-- The number of particles in the microstate `s`. -/
def fermionNumber (s : Finset κ) : ℝ :=
  s.card

/-- The **Fermi–Dirac distribution** `1/(exp (β (ε k - μ)) + 1)`. -/
noncomputable def fermiOccupation (ε : κ → ℝ) (β μ : ℝ) (k : κ) : ℝ :=
  1 / (exp (β * (ε k - μ)) + 1)

/-- `n = x / (1 + x)` with `x = exp (-β (ε k - μ))`. -/
theorem fermiOccupation_eq_div (ε : κ → ℝ) (β μ : ℝ) (k : κ) :
    fermiOccupation ε β μ k = exp (-β * (ε k - μ)) / (1 + exp (-β * (ε k - μ))) := by
  have := exp_pos (β * (ε k - μ))
  rw [fermiOccupation, neg_mul, exp_neg]
  field_simp

/-- `1 - n = 1 / (1 + x)`. -/
theorem one_sub_fermiOccupation (ε : κ → ℝ) (β μ : ℝ) (k : κ) :
    1 - fermiOccupation ε β μ k = (1 + exp (-β * (ε k - μ)))⁻¹ := by
  have := exp_pos (-β * (ε k - μ))
  rw [fermiOccupation_eq_div]
  field_simp
  ring

/-- The Fermi–Dirac occupation is positive. -/
theorem fermiOccupation_pos (ε : κ → ℝ) (β μ : ℝ) (k : κ) : 0 < fermiOccupation ε β μ k :=
  div_pos one_pos (by positivity)

/-- A fermion state is never occupied with certainty at finite temperature. -/
theorem fermiOccupation_lt_one (ε : κ → ℝ) (β μ : ℝ) (k : κ) : fermiOccupation ε β μ k < 1 := by
  have h : 0 < 1 - fermiOccupation ε β μ k := by
    rw [one_sub_fermiOccupation]; positivity
  linarith

/-- The weight of a microstate factorizes over the occupied states. -/
private theorem exp_grandEnergy_fermion (ε : κ → ℝ) (β μ : ℝ) (s : Finset κ) :
    exp (-β * grandEnergy (fermionEnergy ε) fermionNumber μ s)
      = ∏ k ∈ s, exp (-β * (ε k - μ)) := by
  rw [← exp_sum]
  congr 1
  rw [grandEnergy, fermionEnergy, fermionNumber, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_comm μ]

variable [Fintype κ]

/-- **The grand partition function of fermions**: `Ξ = ∏ (1 + exp (-β (ε k - μ)))`. -/
theorem grandPartitionFunction_fermion (ε : κ → ℝ) (β μ : ℝ) :
    grandPartitionFunction (fermionEnergy ε) fermionNumber β μ
      = ∏ k, (1 + exp (-β * (ε k - μ))) := by
  simp only [grandPartitionFunction, partitionFunction, exp_grandEnergy_fermion,
    Finset.prod_one_add, Finset.powerset_univ]

/-- `log Ξ = ∑ log (1 + exp (-β (ε k - μ)))`. -/
theorem log_grandPartitionFunction_fermion (ε : κ → ℝ) (β μ : ℝ) :
    log (grandPartitionFunction (fermionEnergy ε) fermionNumber β μ)
      = ∑ k, log (1 + exp (-β * (ε k - μ))) := by
  rw [grandPartitionFunction_fermion, log_prod fun k _ => by positivity]

variable [DecidableEq κ]

/-- **The grand canonical distribution of fermions is a product** over the one-particle states:
state `k` is occupied with probability `n k` and empty with probability `1 - n k`. -/
theorem grandCanonical_fermion (ε : κ → ℝ) (β μ : ℝ) (s : Finset κ) :
    grandCanonical (fermionEnergy ε) fermionNumber β μ s
      = ∏ k, if k ∈ s then fermiOccupation ε β μ k else 1 - fermiOccupation ε β μ k := by
  have h : ∀ k, (if k ∈ s then fermiOccupation ε β μ k else 1 - fermiOccupation ε β μ k)
      = (if k ∈ s then exp (-β * (ε k - μ)) else 1) / (1 + exp (-β * (ε k - μ))) := fun k => by
    split_ifs
    · exact fermiOccupation_eq_div ε β μ k
    · rw [one_sub_fermiOccupation, one_div]
  simp only [h, Finset.prod_div_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  rw [grandCanonical, canonical, exp_grandEnergy_fermion, ← grandPartitionFunction_fermion ε β μ,
    grandPartitionFunction]

/-- **The occupations are independent**: the probability that all states in `A` are occupied and all
states in `B` are empty is the product of the single probabilities. -/
theorem probability_occupied_empty (ε : κ → ℝ) (β μ : ℝ) {A B : Finset κ} (hAB : Disjoint A B) :
    meanEnergy (fun s => if A ⊆ s ∧ Disjoint B s then 1 else 0)
        (grandCanonical (fermionEnergy ε) fermionNumber β μ)
      = (∏ k ∈ A, fermiOccupation ε β μ k) * ∏ k ∈ B, (1 - fermiOccupation ε β μ k) := by
  set n := fermiOccupation ε β μ with hn
  set a : κ → ℝ := fun k => if k ∈ B then 0 else n k with ha
  set b : κ → ℝ := fun k => if k ∈ A then 0 else 1 - n k with hb
  have hterm : ∀ s : Finset κ,
      grandCanonical (fermionEnergy ε) fermionNumber β μ s
          * (if A ⊆ s ∧ Disjoint B s then 1 else 0)
        = (∏ k ∈ s, a k) * ∏ k ∈ sᶜ, b k := by
    intro s
    rw [grandCanonical_fermion, ← hn]
    have hsplit : ∀ f g : κ → ℝ,
        (∏ k ∈ s, f k) * ∏ k ∈ sᶜ, g k = ∏ k, if k ∈ s then f k else g k := by
      intro f g
      rw [Finset.prod_ite]
      congr 2 <;> ext k <;> simp
    rw [hsplit]
    split_ifs with h
    · rw [mul_one]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k ∈ s
      · have hkB : k ∉ B := fun hkB => Finset.disjoint_left.mp h.2 hkB hk
        simp [ha, hk, hkB]
      · have hkA : k ∉ A := fun hkA => hk (h.1 hkA)
        simp [hb, hk, hkA]
    · rw [mul_zero, eq_comm, Finset.prod_eq_zero_iff]
      rcases not_and_or.mp h with h | h
      · obtain ⟨k, hkA, hk⟩ := Finset.not_subset.mp h
        exact ⟨k, Finset.mem_univ k, by simp [hb, hk, hkA]⟩
      · obtain ⟨k, hkB, hk⟩ := Finset.not_disjoint_iff.mp h
        exact ⟨k, Finset.mem_univ k, by simp [ha, hk, hkB]⟩
  have hfac : ∀ k, a k + b k
      = (if k ∈ A then n k else 1) * (if k ∈ B then 1 - n k else 1) := by
    intro k
    by_cases hA : k ∈ A
    · have hB : k ∉ B := Finset.disjoint_left.mp hAB hA
      simp [ha, hb, hA, hB]
    · by_cases hB : k ∈ B <;> simp [ha, hb, hA, hB]
  rw [meanEnergy, Finset.sum_congr rfl fun s _ => hterm s, ← Fintype.prod_add a b]
  simp only [hfac, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]

/-- **The mean occupation of a one-particle state** is given by the Fermi–Dirac distribution. -/
theorem meanOccupation_fermion (ε : κ → ℝ) (β μ : ℝ) (k : κ) :
    meanEnergy (fun s => if k ∈ s then 1 else 0)
        (grandCanonical (fermionEnergy ε) fermionNumber β μ)
      = fermiOccupation ε β μ k := by
  simpa using probability_occupied_empty ε β μ (A := {k}) (B := ∅) (by simp)

omit [DecidableEq κ] in
private theorem meanEnergy_sum_states [DecidableEq κ] (p : Finset κ → ℝ) (c : κ → ℝ) :
    meanEnergy (fun s => ∑ k ∈ s, c k) p
      = ∑ k, c k * meanEnergy (fun s => if k ∈ s then 1 else 0) p := by
  have h : ∀ s : Finset κ, ∑ k ∈ s, c k = ∑ k, c k * (if k ∈ s then 1 else 0) := fun s => by
    simp [Finset.sum_ite_mem]
  simp only [meanEnergy, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by ring

omit [DecidableEq κ] in
/-- The mean energy of the Fermi gas is `∑ ε k n k`. -/
theorem meanEnergy_fermion (ε : κ → ℝ) (β μ : ℝ) :
    meanEnergy (fermionEnergy ε) (grandCanonical (fermionEnergy ε) fermionNumber β μ)
      = ∑ k, ε k * fermiOccupation ε β μ k := by
  classical
  rw [show fermionEnergy ε = fun s => ∑ k ∈ s, ε k from rfl, meanEnergy_sum_states]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← meanOccupation_fermion ε β μ k]; rfl

omit [DecidableEq κ] in
/-- The mean particle number of the Fermi gas is `∑ n k`. -/
theorem meanNumber_fermion (ε : κ → ℝ) (β μ : ℝ) :
    meanEnergy fermionNumber (grandCanonical (fermionEnergy ε) fermionNumber β μ)
      = ∑ k, fermiOccupation ε β μ k := by
  classical
  have h : (fermionNumber : Finset κ → ℝ) = fun s => ∑ _k ∈ s, (1 : ℝ) := by
    funext s; simp [fermionNumber]
  conv_lhs => arg 1; rw [h]
  rw [meanEnergy_sum_states]
  exact Finset.sum_congr rfl fun k _ => by rw [one_mul, meanOccupation_fermion]

omit [DecidableEq κ] in
/-- **The variance of the particle number** of the Fermi gas is `∑ n k (1 - n k)`: it is smaller
than the mean particle number. -/
theorem numberVariance_fermion (ε : κ → ℝ) (β μ : ℝ) :
    numberVariance fermionNumber (grandCanonical (fermionEnergy ε) fermionNumber β μ)
      = ∑ k, fermiOccupation ε β μ k * (1 - fermiOccupation ε β μ k) := by
  classical
  set p := grandCanonical (fermionEnergy ε) fermionNumber β μ with hp
  set n := fermiOccupation ε β μ with hn
  have hd : IsDistribution p := isDistribution_grandCanonical _ _ _ _
  have hN : meanEnergy fermionNumber p = ∑ k, n k := meanNumber_fermion ε β μ
  -- the second moment
  have hpair : ∀ k l, meanEnergy (fun s => if k ∈ s ∧ l ∈ s then 1 else 0) p
      = n k * n l + if k = l then n k * (1 - n k) else 0 := by
    intro k l
    have h := probability_occupied_empty ε β μ (A := {k, l}) (B := ∅) (by simp)
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Finset.disjoint_empty_left, and_true, Finset.prod_empty, mul_one, ← hp, ← hn] at h
    rw [h]
    split_ifs with hkl
    · subst hkl
      rw [Finset.pair_eq_singleton, Finset.prod_singleton]; ring
    · rw [Finset.prod_pair hkl, add_zero]
  have hsq : ∑ s, p s * fermionNumber s ^ 2
      = ∑ k, ∑ l, meanEnergy (fun s => if k ∈ s ∧ l ∈ s then 1 else 0) p := by
    have h : ∀ s : Finset κ, fermionNumber s ^ 2
        = ∑ k, ∑ l, if k ∈ s ∧ l ∈ s then (1 : ℝ) else 0 := fun s => by
      have h1 : fermionNumber s = ∑ k, if k ∈ s then (1 : ℝ) else 0 := by
        simp [fermionNumber]
      rw [sq, h1, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
        rw [ite_and]; split_ifs <;> simp
    simp only [meanEnergy, h, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have hvar : numberVariance fermionNumber p
      = ∑ s, p s * fermionNumber s ^ 2 - (∑ k, n k) ^ 2 := by
    have h : ∀ s, p s * (fermionNumber s - ∑ k, n k) ^ 2
        = p s * fermionNumber s ^ 2 - 2 * (∑ k, n k) * (p s * fermionNumber s)
          + (∑ k, n k) ^ 2 * p s := fun s => by ring
    simp only [numberVariance, energyVariance, hN, h, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hd.sum_eq_one]
    rw [show ∑ s, p s * fermionNumber s = ∑ k, n k from hN]
    ring
  rw [hvar, hsq]
  simp only [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sq, Finset.sum_mul_sum]
  ring

omit [DecidableEq κ] in
/-- **The entropy of the ideal Fermi gas** is `S = -∑ (n log n + (1 - n) log (1 - n))`. -/
theorem entropy_fermion (ε : κ → ℝ) (β μ : ℝ) :
    entropy (grandCanonical (fermionEnergy ε) fermionNumber β μ)
      = -∑ k, (fermiOccupation ε β μ k * log (fermiOccupation ε β μ k)
          + (1 - fermiOccupation ε β μ k) * log (1 - fermiOccupation ε β μ k)) := by
  classical
  rw [entropy_grandCanonical, meanEnergy_fermion, meanNumber_fermion,
    log_grandPartitionFunction_fermion, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hx : 0 < 1 + exp (-β * (ε k - μ)) := by positivity
  have h1 : log (fermiOccupation ε β μ k)
      = -β * (ε k - μ) - log (1 + exp (-β * (ε k - μ))) := by
    rw [fermiOccupation_eq_div, log_div (exp_ne_zero _) hx.ne', log_exp]
  have h2 : log (1 - fermiOccupation ε β μ k) = -log (1 + exp (-β * (ε k - μ))) := by
    rw [one_sub_fermiOccupation, log_inv]
  rw [h1, h2]
  ring

/-! ### Zero temperature -/

section ZeroTemperature

omit [Fintype κ] [DecidableEq κ]

/-- As `β → ∞`, a state below the chemical potential is occupied. -/
theorem tendsto_fermiOccupation_of_lt {k : κ} (h : ε k < μ) :
    Tendsto (fun β => fermiOccupation ε β μ k) atTop (𝓝 1) := by
  have h1 : Tendsto (fun β => exp (β * (ε k - μ))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr h))
  have h2 := (h1.add_const 1).inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0)
  simpa only [fermiOccupation, one_div, zero_add, inv_one] using h2

/-- As `β → ∞`, a state above the chemical potential is empty. -/
theorem tendsto_fermiOccupation_of_gt {k : κ} (h : μ < ε k) :
    Tendsto (fun β => fermiOccupation ε β μ k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β => exp (β * (ε k - μ))) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr h))
  have h2 := (tendsto_atTop_add_const_right atTop 1 h1).inv_tendsto_atTop
  refine h2.congr fun β => ?_
  simp [fermiOccupation]

/-- A state at the chemical potential is occupied with probability `1/2` at every temperature, and
hence also in the limit `β → ∞`. -/
theorem tendsto_fermiOccupation_of_eq {k : κ} (h : ε k = μ) :
    Tendsto (fun β => fermiOccupation ε β μ k) atTop (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr fun β => ?_
  simp [fermiOccupation, h, one_add_one_eq_two]

end ZeroTemperature

end PhysicsMath.StatisticalMechanics.IdealGases
