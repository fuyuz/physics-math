module

public import Mathlib.Data.Nat.Choose.Multinomial
public import PhysicsMath.StatisticalMechanics.PopulationProcesses.StationaryDistribution
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.Kinetics

/-!
# Independent molecules stay independent

If every reaction turns one molecule into one molecule, and `M` independent molecules are of the
species `s` with the probability `c_s(t)`, where `c` obeys the law of mass action with
`∑ c_s = 1`, then the multinomial distribution of the numbers solves the master equation exactly.
So the number of molecules of one species stays binomial, and the variance of its concentration
`n_s / V` is `M c_s (1 - c_s) / V²`; for the isomerization `A ⇌ B` this is `p (1 - p) M / V²`.

## Physical assumptions
The numbers of molecules form a Markov jump process (`StochasticThermodynamics/Postulates.lean`)
with the rates `reactionRate`.

## Main definitions
- `multinomialWeight`

## Main results
- `solvesMasterEquation_multinomial`: the multinomial distribution follows the rate equation
- `isDistribution_multinomial`
- `mean_multinomial`, `variance_multinomial`

Not covered: reactions that create or destroy molecules, which have Poisson solutions, and
reactions between two molecules, which create correlations.
-/

@[expose] public section

open Finset Set
open scoped Nat
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.PopulationProcesses

open SelfOrganization

variable {σ ρ : Type*} [Fintype σ] [DecidableEq σ] {N : Network σ ρ} {M : ℕ} {V : ℝ}
  {c : ℝ → σ → ℝ} {x : σ → ℝ} {a b : ρ → σ}

/-- The **multinomial distribution** of `M` independent molecules, each of the species `s` with
the probability `x s`: `M! ∏ x_s^{n_s}/n_s!` for `∑ n_s = M`. -/
noncomputable def multinomialWeight (M : ℕ) (x : σ → ℝ) (n : σ → ℕ) : ℝ :=
  if ∑ s, n s = M then M ! * productWeight 1 x n else 0

omit [DecidableEq σ] in
private theorem productWeight_one (x : σ → ℝ) (n : σ → ℕ) :
    productWeight 1 x n = ∏ s, x s ^ n s / (n s)! := by
  simp only [productWeight, one_mul]

/-- `n_s P(n) = x_s P(n - e_s)` for the product weight `P`. -/
private theorem count_mul_productWeight (x : σ → ℝ) (n : σ → ℕ) (s : σ) (hs : 1 ≤ n s) :
    productWeight 1 x n * n s = x s * productWeight 1 x (n - Pi.single s 1) := by
  have hsplit : ∀ k : σ → ℕ, productWeight 1 x k
      = x s ^ k s / (k s)! * ∏ u ∈ univ.erase s, x u ^ k u / (k u)! := fun k => by
    rw [productWeight_one]
    exact (mul_prod_erase univ (fun u => x u ^ k u / ((k u)! : ℝ)) (Finset.mem_univ s)).symm
  rw [hsplit, hsplit]
  have hrest : ∏ u ∈ univ.erase s, x u ^ (n - Pi.single s 1 : σ → ℕ) u
      / ((n - Pi.single s 1 : σ → ℕ) u)! = ∏ u ∈ univ.erase s, x u ^ n u / (n u)! :=
    prod_congr rfl fun u hu => by
      rw [Pi.sub_apply, Pi.single_eq_of_ne (mem_erase.1 hu).1, Nat.sub_zero]
  obtain ⟨k, hk⟩ : ∃ k, n s = k + 1 := ⟨n s - 1, by omega⟩
  have hk' : (n - Pi.single s 1 : σ → ℕ) s = k := by simp [hk]
  rw [hrest, hk', hk, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
  have h1 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  field_simp

/-- With the number `n s` lowered by one, if it is not zero. -/
private noncomputable def lowered (x : σ → ℝ) (n : σ → ℕ) (s : σ) : ℝ :=
  if 1 ≤ n s then productWeight 1 x (fun u => n u - (Pi.single s 1 : σ → ℕ) u) else 0

/-- The derivative of the product weight along a curve of concentrations. -/
private theorem hasDerivWithinAt_productWeight {d : σ → ℝ} {S : Set ℝ} {t : ℝ}
    (hc : ∀ s, HasDerivWithinAt (fun u => c u s) (d s) S t) (n : σ → ℕ) :
    HasDerivWithinAt (fun u => productWeight 1 (c u) n) (∑ s, d s * lowered (c t) n s) S t := by
  simp only [productWeight_one]
  refine (HasDerivWithinAt.fun_finsetProd (u := univ)
    fun s _ => ((hc s).pow (n s)).div_const ((n s)! : ℝ)).congr_deriv (sum_congr rfl fun s _ => ?_)
  have h : (∏ u ∈ univ.erase s, c t u ^ n u / (n u)!)
      * (n s * c t s ^ (n s - 1) / (n s)!) = lowered (c t) n s := by
    unfold lowered
    split_ifs with h
    · obtain ⟨k, hk⟩ : ∃ k, n s = k + 1 := ⟨n s - 1, by omega⟩
      rw [productWeight_one, ← prod_erase_mul univ _ (Finset.mem_univ s), Pi.single_eq_same]
      congr 1
      · exact prod_congr rfl fun u hu => by
          rw [Pi.single_eq_of_ne (mem_erase.1 hu).1, Nat.sub_zero]
      · rw [hk, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 k.succ_ne_zero)
    · have h0 : n s = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul, zero_div, mul_zero]
  rw [← h, smul_eq_mul]
  simp only [Pi.pow_apply]
  ring

/-- For reactions of single molecules the rates do not depend on the volume. -/
private theorem reactionRate_unimolecular (ha : ∀ r, N.reactant r = Pi.single (a r) 1)
    (hV : V ≠ 0) (n : σ → ℕ) (r : ρ) : reactionRate N V n r = reactionRate N 1 n r := by
  have hA : ∑ s, N.reactant r s = 1 := by simp [ha r]
  rw [reactionRate, reactionRate, hA, pow_one, pow_one]
  field_simp

/-- The states before the reactions have the same number of molecules. -/
private theorem sum_source (ha : ∀ r, N.reactant r = Pi.single (a r) 1)
    (hb : ∀ r, N.product r = Pi.single (b r) 1) {i : σ → ℕ} (r : ρ)
    (h : ∀ s, N.product r s ≤ i s) :
    ∑ s, (i s - N.product r s + N.reactant r s) = ∑ s, i s := by
  have h1 : ∑ s, (i s - N.product r s + N.reactant r s) + ∑ s, N.product r s
      = ∑ s, i s + ∑ s, N.reactant r s := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by
      have := h s
      omega
  have h2 : ∑ s, N.product r s = 1 := by simp [hb r]
  have h3 : ∑ s, N.reactant r s = 1 := by simp [ha r]
  omega

/-- The gain of the state `i` by the reaction `r`, for the multinomial distribution. -/
private theorem gain_multinomial (ha : ∀ r, N.reactant r = Pi.single (a r) 1)
    (hb : ∀ r, N.product r = Pi.single (b r) 1) (hV : V ≠ 0) {t : ℝ} {i : σ → ℕ}
    (hM : ∑ s, i s = M) (r : ρ) :
    (if ∀ s, N.product r s ≤ i s then
      reactionRate N V (fun s => i s - N.product r s + N.reactant r s) r
        * (if ∑ s, (i s - N.product r s + N.reactant r s) = M then
            (M ! : ℝ) * productWeight 1 (c t) (fun s => i s - N.product r s + N.reactant r s)
          else 0) else 0)
      = M ! * (N.massActionRate (c t) r * lowered (c t) i (b r)) := by
  have htotal := fun r => sum_source ha hb (i := i) r
  have hrate := reactionRate_unimolecular (N := N) ha hV
  have hiff : (∀ s, N.product r s ≤ i s) ↔ 1 ≤ i (b r) := by
    refine ⟨fun h => by simpa [hb r] using h (b r), fun h s => ?_⟩
    rw [hb r, Pi.single_apply]
    split_ifs with hs
    exacts [hs ▸ h, Nat.zero_le _]
  unfold lowered
  by_cases h : ∀ s, N.product r s ≤ i s
  · have hk : ∀ s, N.reactant r s ≤ i s - N.product r s + N.reactant r s :=
      fun _ => Nat.le_add_left _ _
    rw [ite_eq_left h, ite_eq_left ((htotal r h).trans hM), ite_eq_left (hiff.1 h), hrate,
      mul_left_comm, reactionRate_mul_productWeight one_ne_zero, ite_eq_left hk, one_mul]
    simp only [add_tsub_cancel_right, hb r]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h), mul_zero, mul_zero]

/-- The loss of the state `i` by the reaction `r`, for the multinomial distribution. -/
private theorem loss_multinomial (ha : ∀ r, N.reactant r = Pi.single (a r) 1) (hV : V ≠ 0)
    {t : ℝ} (i : σ → ℕ) (r : ρ) :
    reactionRate N V i r * ((M ! : ℝ) * productWeight 1 (c t) i)
      = M ! * (N.massActionRate (c t) r * lowered (c t) i (a r)) := by
  have hrate := reactionRate_unimolecular (N := N) ha hV
  have hiff : (∀ s, N.reactant r s ≤ i s) ↔ 1 ≤ i (a r) := by
    refine ⟨fun h => by simpa [ha r] using h (a r), fun h s => ?_⟩
    rw [ha r, Pi.single_apply]
    split_ifs with hs
    exacts [hs ▸ h, Nat.zero_le _]
  rw [hrate, mul_left_comm, reactionRate_mul_productWeight one_ne_zero, one_mul]
  unfold lowered
  by_cases h : ∀ s, N.reactant r s ≤ i s
  · rw [ite_eq_left h, ite_eq_left (hiff.1 h), ha r]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h)]

/-- **Independent molecules stay independent**: if every reaction turns one molecule of the species
`a r` into one of the species `b r` and `c` obeys the law of mass action, then the multinomial
distribution with the parameters `c t` solves the master equation, in every volume. -/
theorem solvesMasterEquation_multinomial [Fintype ρ] (ha : ∀ r, N.reactant r = Pi.single (a r) 1)
    (hb : ∀ r, N.product r = Pi.single (b r) 1) (hc : N.ObeysMassAction c) (hV : V ≠ 0) (M : ℕ) :
    SolvesMasterEquation (fun _ => countingRates N V (massStates (fun _ => 1) M))
      (fun t n => multinomialWeight M (c t) n) (Ici 0) := by
  intro t ht i
  have hcons : IsConservedMass N fun _ => 1 := ⟨fun _ => one_pos, fun r => by
    simp [Network.reactionVector, ha r, hb r, Pi.single_apply, sum_sub_distrib]⟩
  have htotal := fun r => sum_source ha hb (i := i.1) r
  rw [masterRHS_countingRates (fun _ hk _ => jump_mem_massStates hcons hk)
    (fun _ hk _ => source_mem_massStates hcons hk) (multinomialWeight M (c t))]
  unfold multinomialWeight
  by_cases hM : ∑ s, i.1 s = M
  swap
  · simp only [ite_eq_right hM, mul_zero, sum_const_zero, sub_zero]
    have h0 : ∑ r, (if ∀ s, N.product r s ≤ i.1 s then
        reactionRate N V (fun s => i.1 s - N.product r s + N.reactant r s) r
          * (if ∑ s, (i.1 s - N.product r s + N.reactant r s) = M then
              (M ! : ℝ) * productWeight 1 (c t) (fun s => i.1 s - N.product r s + N.reactant r s)
            else 0) else 0) = 0 := by
      refine sum_eq_zero fun r _ => ?_
      split_ifs with h h'
      · exact absurd ((htotal r h).symm.trans h') hM
      · exact mul_zero _
      · rfl
    rw [h0]
    exact hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  simp only [ite_eq_left hM]
  have hd := ((hasDerivWithinAt_productWeight (d := N.massActionField (c t))
    (fun s => hasDerivWithinAt_pi.mp (hc t ht) s) i.1).const_mul (M ! : ℝ))
  refine hd.congr_deriv ?_
  -- gain and loss as sums over the reactions
  have hgain := fun r => gain_multinomial (c := c) (t := t) ha hb hV hM r
  have hloss := fun r => loss_multinomial (c := c) (t := t) (M := M) ha hV i.1 r
  rw [sum_congr rfl fun r _ => hgain r, sum_congr rfl fun r _ => hloss r, ← sum_sub_distrib,
    mul_sum]
  simp only [← mul_sub, Network.massActionField, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  have hν : ∑ s, N.reactionVector r s * lowered (c t) i.1 s
      = lowered (c t) i.1 (b r) - lowered (c t) i.1 (a r) := by
    simp [Network.reactionVector, ha r, hb r, Pi.single_apply, sub_mul, sum_sub_distrib]
  rw [← hν, mul_sum, mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-! ### The distribution and its moments -/

/-- The multinomial theorem for the weights. -/
private theorem sum_productWeight (M : ℕ) (x : σ → ℝ) :
    ∑ n ∈ piAntidiag univ M, (M ! : ℝ) * productWeight 1 x n = (∑ s, x s) ^ M := by
  rw [sum_pow_eq_sum_piAntidiag]
  refine sum_congr rfl fun n hn => ?_
  have hM : ∑ s, n s = M := (mem_piAntidiag.1 hn).1
  have h := Nat.multinomial_spec univ n
  rw [hM] at h
  have h' : (∏ s, ((n s)! : ℝ)) * Nat.multinomial univ n = M ! := by exact_mod_cast h
  have h0 : ∏ s, ((n s)! : ℝ) ≠ 0 :=
    prod_ne_zero_iff.2 fun s _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [productWeight_one, prod_div_distrib, ← h']
  field_simp

/-- A sum over the states of at most `M` molecules against the multinomial weight is a sum over
those of exactly `M` molecules. -/
private theorem sum_multinomialWeight_mul (M : ℕ) (x : σ → ℝ) (f : (σ → ℕ) → ℝ) :
    ∑ n : massStates (fun _ : σ => (1 : ℝ)) M, multinomialWeight M x n * f n
      = ∑ n ∈ piAntidiag univ M, (M ! : ℝ) * productWeight 1 x n * f n := by
  rw [sum_coe_sort (massStates (fun _ : σ => (1 : ℝ)) M)
    fun n => multinomialWeight M x n * f n]
  have hsub : piAntidiag univ M ⊆ massStates (fun _ : σ => (1 : ℝ)) M := fun n hn => by
    rw [mem_massStates fun _ => one_pos]
    simp only [one_mul]
    exact_mod_cast (mem_piAntidiag.1 hn).1.le
  rw [← sum_subset hsub fun n _ hn => ?_]
  · exact sum_congr rfl fun n hn => by rw [multinomialWeight, ite_eq_left (mem_piAntidiag.1 hn).1]
  · rw [multinomialWeight, ite_eq_right fun h => hn (mem_piAntidiag.2 ⟨h, fun _ _ => mem_univ _⟩),
      zero_mul]

/-- For `x_s ≥ 0` with `∑ x_s = 1` the multinomial weights are a probability distribution. -/
theorem isDistribution_multinomial (M : ℕ) (hx : ∀ s, 0 ≤ x s) (h1 : ∑ s, x s = 1) :
    IsDistribution fun n : massStates (fun _ : σ => (1 : ℝ)) M => multinomialWeight M x n := by
  refine ⟨fun n => ?_, ?_⟩
  · unfold multinomialWeight
    split_ifs
    · rw [productWeight_one]
      exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun s _ =>
        div_nonneg (pow_nonneg (hx s) _) (Nat.cast_nonneg _))
    · exact le_rfl
  · have h := sum_multinomialWeight_mul M x fun _ => 1
    simp only [mul_one] at h
    rw [h, sum_productWeight, h1, one_pow]

/-- One molecule of the species `s` can be taken out:
`E[n_s f(n)] = M x_s E'[f(n + e_s)]`, where `E'` is for `M - 1` molecules. -/
private theorem sum_productWeight_mul_count (M : ℕ) (x : σ → ℝ) (s : σ) (f : (σ → ℕ) → ℝ) :
    ∑ n ∈ piAntidiag univ (M + 1), ((M + 1)! : ℝ) * productWeight 1 x n * (n s * f n)
      = (M + 1) * x s * ∑ n ∈ piAntidiag univ M,
          (M ! : ℝ) * productWeight 1 x n * f (n + Pi.single s 1) := by
  have hsum : ∀ n : σ → ℕ, ∑ u, (n + Pi.single s 1 : σ → ℕ) u = ∑ u, n u + 1 := fun n => by
    simp [sum_add_distrib]
  rw [← sum_filter_of_ne (p := fun n : σ → ℕ => 1 ≤ n s) fun n _ h => Nat.one_le_iff_ne_zero.2
    fun h0 => h (by rw [h0, Nat.cast_zero, zero_mul, mul_zero]), mul_sum]
  have hsub : ∀ n : σ → ℕ, 1 ≤ n s → n - Pi.single s 1 + Pi.single s 1 = n := fun n hn => by
    funext u
    rcases eq_or_ne u s with rfl | hu
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp [Pi.single_eq_of_ne hu]
  refine sum_bij' (fun n _ => n - Pi.single s 1) (fun n _ => n + Pi.single s 1) (fun n hn => ?_)
    (fun n hn => ?_) (fun n hn => ?_) (fun n _ => ?_) fun n hn => ?_
  · rw [mem_filter, mem_piAntidiag] at hn
    refine mem_piAntidiag.2 ⟨?_, fun _ _ => mem_univ _⟩
    have h := hsum (n - Pi.single s 1)
    rw [hsub n hn.2, hn.1.1] at h
    exact (Nat.add_right_cancel h).symm
  · rw [mem_piAntidiag] at hn
    refine mem_filter.2 ⟨mem_piAntidiag.2 ⟨by rw [hsum, hn.1], fun _ _ => mem_univ _⟩, ?_⟩
    simp
  · exact hsub n (mem_filter.1 hn).2
  · funext u
    exact Nat.add_sub_cancel _ _
  · have hs := (mem_filter.1 hn).2
    rw [hsub n hs]
    have h := count_mul_productWeight x n s hs
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    linear_combination ((M : ℝ) + 1) * (M ! : ℝ) * f n * h

/-- **The mean number** of molecules of the species `s` is `M x_s`. -/
theorem mean_multinomial (M : ℕ) (h1 : ∑ s, x s = 1) (s : σ) :
    ∑ n : massStates (fun _ : σ => (1 : ℝ)) M, multinomialWeight M x n * (n.1 s : ℝ)
      = M * x s := by
  rw [sum_multinomialWeight_mul M x fun n => (n s : ℝ)]
  cases M with
  | zero => simp [piAntidiag_zero]
  | succ M =>
    have h := sum_productWeight_mul_count M x s fun _ => 1
    simp only [mul_one] at h
    rw [h, sum_productWeight, h1, one_pow, mul_one, Nat.cast_add_one]

/-- The second factorial moment `E n_s (n_s - 1) = M (M - 1) x_s²`. -/
private theorem sum_multinomial_factorial (M : ℕ) (h1 : ∑ s, x s = 1) (s : σ) :
    ∑ n ∈ piAntidiag univ M, (M ! : ℝ) * productWeight 1 x n * ((n s : ℝ) * ((n s : ℝ) - 1))
      = M * (M - 1) * x s ^ 2 := by
  cases M with
  | zero => simp [piAntidiag_zero]
  | succ M =>
    have h := sum_productWeight_mul_count M x s fun n => (n s : ℝ) - 1
    have hshift : ∀ n : σ → ℕ, (((n + Pi.single s 1 : σ → ℕ) s : ℕ) : ℝ) - 1 = n s := fun n => by
      simp
    simp only [hshift] at h
    have hmean := mean_multinomial M h1 s
    rw [sum_multinomialWeight_mul M x fun n => (n s : ℝ)] at hmean
    rw [h, hmean, Nat.cast_add_one]
    ring

/-- **The variance of the concentration** `n_s / V` is `M x_s (1 - x_s) / V²`: the number of
molecules of one species is binomial. -/
theorem variance_multinomial (M : ℕ) (h1 : ∑ s, x s = 1) (V : ℝ) (s : σ) :
    ∑ n : massStates (fun _ : σ => (1 : ℝ)) M,
        multinomialWeight M x n * ((n.1 s : ℝ) / V - M * x s / V) ^ 2
      = M * x s * (1 - x s) / V ^ 2 := by
  have hsplit : ∀ n : σ → ℕ, ((n s : ℝ) / V - M * x s / V) ^ 2
      = ((n s : ℝ) * ((n s : ℝ) - 1) + (1 - 2 * (M * x s)) * n s + (M * x s) ^ 2) / V ^ 2 :=
    fun n => by ring
  have hmean := mean_multinomial M h1 s
  have htot := sum_multinomialWeight_mul M x fun _ => 1
  simp only [mul_one] at htot
  rw [sum_productWeight, h1, one_pow] at htot
  rw [sum_multinomialWeight_mul M x fun n => (n s : ℝ)] at hmean
  rw [sum_multinomialWeight_mul M x fun n => ((n s : ℝ) / V - M * x s / V) ^ 2]
  simp only [hsplit, mul_div_assoc', mul_add, ← sum_div, sum_add_distrib]
  have h2 : ∑ n ∈ piAntidiag univ M, (M ! : ℝ) * productWeight 1 x n
      * ((1 - 2 * (M * x s)) * n s) = (1 - 2 * (M * x s)) * (M * x s) := by
    have h : ∑ n ∈ piAntidiag univ M, (M ! : ℝ) * productWeight 1 x n
        * ((1 - 2 * (M * x s)) * n s)
        = (1 - 2 * (M * x s))
          * ∑ n ∈ piAntidiag univ M, (M ! : ℝ) * productWeight 1 x n * n s := by
      rw [mul_sum]
      exact sum_congr rfl fun n _ => by ring
    rw [h, hmean]
  rw [sum_multinomial_factorial M h1 s, h2, ← sum_mul, sum_productWeight, h1, one_pow]
  ring

/-- **The distribution of independent molecules for all times**: if every reaction turns one
molecule into one and `c` obeys mass action with `c 0 ≥ 0` and `∑ c_s(0) = 1`, then the
multinomial distribution with the parameters `c t` is a probability distribution for all `t ≥ 0`
and `∑ c_s(t) = 1`. -/
theorem isDistribution_multinomial_of_obeysMassAction [Fintype ρ]
    (ha : ∀ r, N.reactant r = Pi.single (a r) 1) (hb : ∀ r, N.product r = Pi.single (b r) 1)
    (hc : N.ObeysMassAction c) (h0 : ∀ s, 0 ≤ c 0 s) (h1 : ∑ s, c 0 s = 1) (M : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    ∑ s, c t s = 1 ∧ IsDistribution
      fun n : massStates (fun _ : σ => (1 : ℝ)) M => multinomialWeight M (c t) n := by
  have h := hc.conservation_law (w := fun _ => 1) (fun r => by
    simp [Network.reactionVector, ha r, hb r, Pi.single_apply, sum_sub_distrib]) ht
  simp only [one_mul, h1] at h
  exact ⟨h, isDistribution_multinomial M (fun s => hc.nonneg h0 ht s) h⟩

end PhysicsMath.StatisticalMechanics.PopulationProcesses
