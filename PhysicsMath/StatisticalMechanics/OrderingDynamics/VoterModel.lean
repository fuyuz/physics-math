module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PhysicsMath.StatisticalMechanics.Canonical.Basic
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.Absorption
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.Glauber

/-!
# The voter model on a finite set of sites

Every site `i` holds an opinion `σ_i = ±1` and takes the opinion of the site `j` at the rate
`a_ij`, where `a` is a stochastic matrix. The mean opinion weighted with the stationary
distribution `π` of `a` is conserved. If `a` is irreducible, all sites agree in the end, and the
opinion `+` wins with the probability `∑ π_i (1 + m_i(0))/2`.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process. The rates `a_ij` are inputs
that describe the system.

## Main definitions
- `voterRate a i σ`, `voterRates a`, `graphWalk G`

## Main results
- `hasDerivWithinAt_mean_voter`: `d⟨σ_i⟩/dt = ∑_j a_ij (⟨σ_j⟩ - ⟨σ_i⟩)`
- `weightedMean_eq`: `∑ π_i ⟨σ_i⟩` is conserved
- `tendsto_consensus`: agreement is reached with probability one
- `tendsto_prob_all_up`: the opinion `+` wins with the probability `(1 + ∑ π_i m_i(0))/2`
- `isStationary_graphWalk`: for the simple walk on a graph, `π_i` is proportional to the number of
  neighbours of `i`

## Not covered
The time until agreement.

## References
- P. Clifford, A. Sudbury, *A model for spatial conflict*, Biometrika **60**, 581 (1973)
- R. A. Holley, T. M. Liggett, *Ergodic Theorems for Weakly Interacting Infinite Systems and the
  Voter Model*, Ann. Probab. **3**, 643 (1975)
-/

@[expose] public section

open Finset Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics Canonical StochasticThermodynamics ExclusionProcesses

variable {V : Type*} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {π : V → ℝ}

/-- The rate at which the site `i` changes its opinion in the configuration `σ`: the sum of the
rates `a_ij` over the sites `j` of the other opinion. -/
noncomputable def voterRate (a : V → V → ℝ) (i : V) (σ : V → ℤˣ) : ℝ :=
  ∑ j, a i j * ((1 - spin σ i * spin σ j) / 2)

/-- The rates between configurations of the voter model. -/
noncomputable def voterRates (a : V → V → ℝ) : (V → ℤˣ) → (V → ℤˣ) → ℝ :=
  moveRates flipSpin (voterRate a)

omit [Fintype V] [DecidableEq V] in
theorem one_sub_spin_mul_nonneg (σ : V → ℤˣ) (i j : V) : 0 ≤ (1 - spin σ i * spin σ j) / 2 := by
  rcases spin_eq_or σ i with h | h <;> rcases spin_eq_or σ j with h' | h' <;> rw [h, h'] <;>
    norm_num

omit [DecidableEq V] in
theorem voterRate_nonneg (ha : ∀ i j, 0 ≤ a i j) (i : V) (σ : V → ℤˣ) : 0 ≤ voterRate a i σ :=
  sum_nonneg fun j _ => mul_nonneg (ha i j) (one_sub_spin_mul_nonneg σ i j)

theorem isRateMatrix_voterRates (ha : ∀ i j, 0 ≤ a i j) : IsRateMatrix (voterRates a) :=
  isRateMatrix_moveRates fun i σ => voterRate_nonneg ha i σ

/-- The equation of the mean opinion: `d⟨σ_i⟩/dt = ∑_j a_ij (⟨σ_j⟩ - ⟨σ_i⟩)`. -/
theorem hasDerivWithinAt_mean_voter {p : ℝ → (V → ℤˣ) → ℝ} {s : Set ℝ} {t : ℝ}
    (hp : SolvesMasterEquation (fun _ => voterRates a) p s) (ht : t ∈ s) (i : V) :
    HasDerivWithinAt (fun u => meanOf (p u) fun σ => spin σ i)
      (∑ j, a i j * ((meanOf (p t) fun σ => spin σ j) - meanOf (p t) fun σ => spin σ i)) s t := by
  refine (hasDerivWithinAt_meanOf ht hp _).congr_deriv ?_
  simp only [meanOf, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [generatorOn_spin, voterRate, mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  linear_combination p t σ * a i j * spin σ j * spin_mul_self σ i

/-- A stationary distribution of a stochastic matrix is invariant. -/
theorem sum_mul_eq_of_isStationary (ha1 : ∀ i, ∑ j, a i j = 1)
    (hπ : IsStationaryDistribution a π) (j : V) : ∑ i, π i * a i j = π j := by
  have h := hπ j
  unfold masterRHS at h
  have e : ∀ i, flux a π i j - flux a π j i = π i * a i j - π j * a j i := fun i => by
    unfold flux
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [ite_eq_right hij, ite_eq_right hij.symm]
  simp only [e, sum_sub_distrib, ← mul_sum, ha1, mul_one] at h
  exact sub_eq_zero.1 h

/-- **The mean opinion, weighted with the stationary distribution, is conserved.** -/
theorem weightedMean_eq (ha1 : ∀ i, ∑ j, a i j = 1) (hπ : IsStationaryDistribution a π)
    {p : ℝ → (V → ℤˣ) → ℝ} (hp : SolvesMasterEquation (fun _ => voterRates a) p (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, π i * (meanOf (p t) fun σ => spin σ i)
      = ∑ i, π i * meanOf (p 0) fun σ => spin σ i := by
  have hd : ∀ u ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u => ∑ i, π i * meanOf (p u) fun σ => spin σ i) 0 (Ici 0) u := by
    intro u hu
    refine (HasDerivWithinAt.fun_sum fun i _ =>
      (hasDerivWithinAt_mean_voter hp hu i).const_mul (π i)).congr_deriv ?_
    set m : V → ℝ := fun i => meanOf (p u) fun σ => spin σ i with hm
    have e : ∀ i, π i * ∑ j, a i j * (m j - m i) = (∑ j, π i * a i j * m j) - π i * m i := by
      intro i
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, ha1, one_mul, mul_sum, mul_assoc]
    simp only [hm] at e
    simp only [e, sum_sub_distrib]
    rw [sum_comm]
    simp only [← sum_mul, sum_mul_eq_of_isStationary ha1 hπ, sub_self]
  exact constant_of_has_deriv_right_zero
    (f := fun u => ∑ i, π i * meanOf (p u) fun σ => spin σ i)
    (fun u hu => (hd u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (hd u hu.1).mono (Ici_subset_Ici.2 hu.1)) t ⟨ht, le_rfl⟩

omit [Fintype V] in
/-- A site of the other opinion reverses. -/
private theorem flipSpin_apply_eq {σ : V → ℤˣ} {x : V} {u : ℤˣ} (h : σ x ≠ u) :
    flipSpin x σ x = u := by
  rcases Int.units_eq_one_or (σ x) with h1 | h1 <;>
    rcases Int.units_eq_one_or u with h2 | h2 <;> simp_all [flipSpin]

/-- **From every configuration agreement can be reached** by possible jumps. -/
theorem exists_consensus_reachable (ha : ∀ i j, 0 ≤ a i j) (hirr : IsIrreducible a) (v : V)
    (σ : V → ℤˣ) : ∃ τ : V → ℤˣ, (∀ i j, τ i = τ j)
      ∧ Relation.ReflTransGen (fun x y => x ≠ y ∧ 0 < voterRates a x y) σ τ := by
  induction hn : #{i | σ i ≠ σ v} using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    by_cases hall : ∀ i, σ i = σ v
    · exact ⟨σ, fun i j => (hall i).trans (hall j).symm, .refl⟩
    obtain ⟨i, hi⟩ := not_forall.1 hall
    -- along a path from `i` to `v` there is an edge from a different to an agreeing site
    have hedge : ∃ x y, σ x ≠ σ v ∧ σ y = σ v ∧ 0 < a x y := by
      have h := hirr i v
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd rfl hi
      | @head x y hxy _ ih' =>
        by_cases hy : σ y = σ v
        · exact ⟨x, y, hi, hy, hxy.2⟩
        · exact ih' hy
    obtain ⟨x, y, hx, hy, hxy⟩ := hedge
    have hxv : v ≠ x := fun h => hx (by rw [h])
    have hv : flipSpin x σ v = σ v := Function.update_of_ne hxv _ _
    have hflip : flipSpin x σ x = σ v := flipSpin_apply_eq hx
    have hrate : 0 < voterRate a x σ := by
      refine sum_pos' (fun j _ => mul_nonneg (ha x j) (one_sub_spin_mul_nonneg σ x j))
        ⟨y, mem_univ _, mul_pos hxy ?_⟩
      have h1 : spin σ x * spin σ y = -1 := by
        have : σ x = -σ y := by
          rw [hy]
          rcases Int.units_eq_one_or (σ x) with h1 | h1 <;>
            rcases Int.units_eq_one_or (σ v) with h2 | h2 <;> simp_all
        rw [spin, this, signValue_neg, neg_mul]
        exact congrArg Neg.neg (spin_mul_self σ y)
      rw [h1]
      norm_num
    have hstep : σ ≠ flipSpin x σ ∧ 0 < voterRates a σ (flipSpin x σ) := by
      refine ⟨fun h => hx ?_, hrate.trans_le ?_⟩
      · rw [← hflip, ← h]
      refine le_of_eq_of_le (ite_eq_left rfl).symm (single_le_sum
        (f := fun m => if flipSpin m σ = flipSpin x σ then voterRate a m σ else 0)
        (fun k _ => ?_) (mem_univ x))
      split_ifs
      exacts [voterRate_nonneg ha k σ, le_rfl]
    have hlt : #{i | flipSpin x σ i ≠ flipSpin x σ v} < n := by
      rw [← hn]
      refine card_lt_card ⟨fun k hk => ?_, fun h => ?_⟩
      · rw [mem_filter, hv] at hk
        rw [mem_filter]
        rcases eq_or_ne k x with rfl | hk'
        · exact absurd hflip hk.2
        · rw [flipSpin, Function.update_of_ne hk'] at hk
          exact hk
      · have := (mem_filter.1 (h (mem_filter.2 ⟨mem_univ x, hx⟩))).2
        exact this (hflip.trans hv.symm)
    obtain ⟨τ, hτ, hreach⟩ := ih _ hlt (flipSpin x σ) rfl
    exact ⟨τ, hτ, .head hstep hreach⟩

omit [DecidableEq V] in
/-- Agreement is absorbing: no site can change its opinion. -/
theorem voterRate_eq_zero_of_consensus {σ : V → ℤˣ} (h : ∀ i j, σ i = σ j) (i : V) :
    voterRate a i σ = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have : spin σ j = spin σ i := by rw [spin, spin, h j i]
  rw [this, spin_mul_self, sub_self, zero_div, mul_zero]

variable {p : ℝ → (V → ℤˣ) → ℝ}

/-- **Agreement is reached with probability one.** -/
theorem tendsto_consensus [Nonempty V] (ha : ∀ i j, 0 ≤ a i j) (hirr : IsIrreducible a)
    (hp : SolvesMasterEquation (fun _ => voterRates a) p (Ici 0)) (h0 : ∀ σ, 0 ≤ p 0 σ) :
    Tendsto (fun t => ∑ σ with ¬∀ i j, σ i = σ j, p t σ) atTop (𝓝 0) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine tendsto_sum_of_absorbing (isRateMatrix_voterRates ha) (fun σ => ∀ i j, σ i = σ j)
    (fun σ τ hσ _ _ => ?_) (fun σ => exists_consensus_reachable ha hirr v σ) hp h0
  refine sum_eq_zero fun m _ => ?_
  rw [voterRate_eq_zero_of_consensus hσ, ite_self]

/-- **The probability that the opinion `+` wins** is `∑_i π_i (1 + m_i(0))/2 `, where `π` is the
stationary distribution of `a` and `m_i(0)` the initial mean opinion of the site `i`. -/
theorem tendsto_prob_all_up [Nonempty V] (ha : ∀ i j, 0 ≤ a i j) (ha1 : ∀ i, ∑ j, a i j = 1)
    (hirr : IsIrreducible a) (hd : IsDistribution π) (hπ : IsStationaryDistribution a π)
    (hp : SolvesMasterEquation (fun _ => voterRates a) p (Ici 0)) (h0 : IsDistribution (p 0)) :
    Tendsto (fun t => p t fun _ => 1) atTop
      (𝓝 ((1 + ∑ i, π i * meanOf (p 0) fun σ => spin σ i) / 2)) := by
  set M := ∑ i, π i * meanOf (p 0) fun σ => spin σ i with hM
  set up : V → ℤˣ := fun _ => 1 with hup
  set dn : V → ℤˣ := fun _ => -1 with hdn
  set S : (V → ℤˣ) → ℝ := fun σ => ∑ i, π i * spin σ i with hS
  set B := (univ : Finset (V → ℤˣ)).filter fun σ => ¬∀ i j, σ i = σ j with hB
  have hr := isRateMatrix_voterRates ha
  have hne : up ≠ dn := fun h => by
    obtain ⟨v⟩ := ‹Nonempty V›
    have := congrFun h v
    exact absurd this (by simp [hup, hdn])
  -- every configuration is a consensus or belongs to `B`
  have hsplit : ∀ f : (V → ℤˣ) → ℝ, ∑ σ, f σ = f up + f dn + ∑ σ ∈ B, f σ := by
    intro f
    have hc : (univ : Finset (V → ℤˣ)).filter (fun σ => ∀ i j, σ i = σ j) = {up, dn} := by
      ext σ
      simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        obtain ⟨v⟩ := ‹Nonempty V›
        rcases Int.units_eq_one_or (σ v) with hv | hv
        · exact Or.inl (funext fun i => (h i v).trans hv)
        · exact Or.inr (funext fun i => (h i v).trans hv)
      · rintro (rfl | rfl) <;> intros <;> rfl
    rw [← sum_filter_add_sum_filter_not univ (fun σ : V → ℤˣ => ∀ i j, σ i = σ j), hc,
      sum_pair hne]
  have hS1 : S up = 1 := by
    simp only [hS, hup, spin, signValue_one, mul_one, hd.sum_eq_one]
  have hS2 : S dn = -1 := by
    simp only [hS, hdn, spin, signValue_neg_one, mul_neg_one, sum_neg_distrib, hd.sum_eq_one]
  have hSle : ∀ σ, |S σ| ≤ 1 := fun σ => by
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    rw [← hd.sum_eq_one]
    exact sum_congr rfl fun i _ => by
      rw [abs_mul, abs_spin, mul_one, abs_of_nonneg (hd.nonneg i)]
  have hrest := tendsto_consensus ha hirr hp h0.nonneg
  have hrestS : Tendsto (fun t => ∑ σ ∈ B, p t σ * S σ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hrest
    filter_upwards [eventually_ge_atTop 0] with t ht
    refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
    have hnn := nonneg_of_solves_Ici hr hp h0.nonneg ht σ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_right hnn (hSle σ)
  have hlim : Tendsto (fun t => (M + 1 - (∑ σ ∈ B, p t σ * S σ) - ∑ σ ∈ B, p t σ) / 2) atTop
      (𝓝 ((M + 1 - 0 - 0) / 2)) := ((hrestS.const_sub (M + 1)).sub hrest).div_const 2
  rw [sub_zero, sub_zero, add_comm] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hmass := (isDistribution_of_solves_Ici hr hp h0 ht).sum_eq_one
  have hmean : ∑ σ, p t σ * S σ = M := by
    rw [hM, ← weightedMean_eq ha1 hπ hp ht]
    simp only [hS, meanOf, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun σ _ => by ring
  rw [hsplit, hS1, hS2] at hmean
  rw [hsplit] at hmass
  linear_combination (-1 / 2 : ℝ) * hmean - (1 / 2 : ℝ) * hmass

/-! ### The simple walk on a graph -/

/-- The simple walk on a graph: every neighbour of `i` is chosen with the rate `1/deg i`. -/
noncomputable def graphWalk (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℝ :=
  if G.Adj i j then (G.degree i : ℝ)⁻¹ else 0

omit [DecidableEq V] in
/-- On a connected graph with at least two vertices the simple walk is a stochastic irreducible
matrix, and **the weights of the sites are proportional to their numbers of neighbours**. -/
theorem isStationary_graphWalk [Nontrivial V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) :
    (∀ i j, 0 ≤ graphWalk G i j) ∧ (∀ i, ∑ j, graphWalk G i j = 1)
      ∧ IsIrreducible (graphWalk G)
      ∧ IsDistribution (fun i => (G.degree i : ℝ) / ∑ k, (G.degree k : ℝ))
      ∧ IsStationaryDistribution (graphWalk G)
        fun i => (G.degree i : ℝ) / ∑ k, (G.degree k : ℝ) := by
  have hdeg : ∀ i, (0 : ℝ) < G.degree i := fun i => by
    exact_mod_cast hG.preconnected.degree_pos_of_nontrivial i
  have htot : (0 : ℝ) < ∑ k, (G.degree k : ℝ) :=
    sum_pos (fun k _ => hdeg k) univ_nonempty
  have hrow : ∀ i, ∑ j, graphWalk G i j = 1 := fun i => by
    unfold graphWalk
    rw [← sum_filter, sum_const, ← SimpleGraph.neighborFinset_eq_filter,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_inv_cancel₀ (hdeg i).ne']
  have hnn : ∀ i j, 0 ≤ graphWalk G i j := fun i j => by
    unfold graphWalk
    split_ifs
    exacts [inv_nonneg.2 (Nat.cast_nonneg _), le_rfl]
  refine ⟨hnn, hrow, fun i j => ?_,
    ⟨fun i => div_nonneg (hdeg i).le htot.le, ?_⟩, fun j => ?_⟩
  · have h := (SimpleGraph.reachable_iff_reflTransGen i j).1 (hG.preconnected i j)
    refine Relation.ReflTransGen.mono (fun x y hxy => ⟨hxy.ne, ?_⟩) _ _ h
    rw [graphWalk, ite_eq_left hxy]
    exact inv_pos.2 (hdeg x)
  · rw [← sum_div, div_self htot.ne']
  · refine sum_eq_zero fun i _ => sub_eq_zero.2 ?_
    unfold flux
    rcases eq_or_ne i j with rfl | hij
    · rfl
    rw [ite_eq_right hij, ite_eq_right hij.symm, graphWalk, graphWalk]
    by_cases h : G.Adj j i
    · rw [ite_eq_left h, ite_eq_left h.symm]
      have := (hdeg i).ne'
      have := (hdeg j).ne'
      field_simp
    · rw [ite_eq_right h, ite_eq_right (mt SimpleGraph.Adj.symm h), mul_zero, mul_zero]

end PhysicsMath.StatisticalMechanics.OrderingDynamics
