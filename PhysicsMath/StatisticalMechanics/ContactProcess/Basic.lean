module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The contact process: an infection on a finite graph

The sites of a graph are healthy or infected. An infected site recovers at rate `1` and infects
each healthy neighbour at rate `lam`. The state is the set of infected sites, a Markov jump process
whose probabilities obey the master equation. The state without infection is absorbing and on a
finite graph it is reached with probability `1`, whatever `lam` is: the only stationary state is
the dead one, so there is no phase transition in a finite system. If `lam D < 1`, where `D` bounds
the number of neighbours, the infection dies out at a rate that does not depend on the size of the
graph.

## Physical assumptions
- The system is a Markov jump process (`StochasticThermodynamics/Postulates.lean`) with the rates
  `contactRate`; the graph and the infection rate `lam` are inputs that describe the system.

## Main definitions
- `toggle`, `siteRate`, `contactRate`

## Main results
- `exists_contact_solution`: solutions of the master equation exist
- `one_sub_emptyProbability_le`, `tendsto_emptyProbability`: extinction is certain
- `eq_single_of_isStationary`: the only stationary distribution is that of no infection
- `meanInfected_le`: `E|A_t| ≤ E|A_0| e^{-(1 - lam D) t}`

Not covered: infinite graphs and the critical infection rate, duality.

## References
- T. E. Harris, *Contact interactions on a lattice*, Ann. Probab. **2**, 969 (1974)
-/

@[expose] public section

open Finset Filter Topology Set
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.ContactProcess

/-! ### Expectation values under the master equation -/

section Expectation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ} {p : ℝ → ι → ℝ} {g : ι → ℝ}
  {s : Set ℝ} {t c : ℝ}

/-- **The rate of change of an expectation value**: the mean of the sum over all jumps of rate
times increment. -/
theorem hasDerivWithinAt_expectation (h : SolvesMasterEquation (fun _ => r) p s) (ht : t ∈ s)
    (g : ι → ℝ) :
    HasDerivWithinAt (fun u => ∑ i, p u i * g i) (∑ i, p t i * ∑ j, r i j * (g j - g i)) s t := by
  refine (HasDerivWithinAt.fun_sum fun i _ => (h t ht i).mul_const (g i)).congr_deriv ?_
  rw [sum_masterRHS_mul_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold flux
  split_ifs with hij
  · simp [hij]
  · rw [mul_assoc]

/-- A distribution that starts a solution stays one for all later times. -/
theorem isDistribution_of_solves_Ici (hr : IsRateMatrix r)
    (h : SolvesMasterEquation (fun _ => r) p (Ici 0)) (h0 : IsDistribution (p 0)) (ht : 0 ≤ t) :
    IsDistribution (p t) :=
  isDistribution_of_solves (r := fun _ => r) (τ := t) (fun _ _ => continuousOn_const)
    (fun _ _ => hr) (fun u hu i => (h u hu.1 i).mono Icc_subset_Ici_self) h0 t ⟨ht, le_rfl⟩

/-- **Decay of an expectation value**: if the mean increment of `g` per time is at most `-c g`,
then `E g` decays at least like `e^{-ct}`. -/
theorem expectation_le_exp (hr : IsRateMatrix r)
    (h : SolvesMasterEquation (fun _ => r) p (Ici 0)) (h0 : IsDistribution (p 0))
    (hg : ∀ i, ∑ j, r i j * (g j - g i) ≤ -c * g i) (ht : 0 ≤ t) :
    ∑ i, p t i * g i ≤ Real.exp (-c * t) * ∑ i, p 0 i * g i := by
  set f : ℝ → ℝ := fun u => Real.exp (c * u) * ∑ i, p u i * g i with hf
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt f
      (Real.exp (c * u) * c * ∑ i, p u i * g i
        + Real.exp (c * u) * ∑ i, p u i * ∑ j, r i j * (g j - g i)) (Ici 0) u := fun u hu => by
    have he : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c * u) * c) u := by
      simpa using ((hasDerivAt_id u).const_mul c).exp
    exact he.hasDerivWithinAt.mul (hasDerivWithinAt_expectation h hu g)
  have hanti : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset) fun u hu => ?_
    have hdist := isDistribution_of_solves_Ici hr h h0 (interior_subset hu : u ∈ Ici (0 : ℝ))
    rw [mul_assoc, ← mul_add, mul_sum, ← sum_add_distrib]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sum_nonpos fun i _ => ?_)
    have := mul_le_mul_of_nonneg_left (hg i) (hdist.nonneg i)
    linear_combination this
  have := hanti self_mem_Ici ht ht
  simp only [hf, mul_zero, Real.exp_zero, one_mul] at this
  rw [neg_mul, Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
  exact this

/-- **Lumping**: if the increments of functions of `φ i` are those of a jump process with the rates
`s`, then the distribution of `φ` solves the master equation with the rates `s`. -/
theorem solvesMasterEquation_map {κ : Type*} [Fintype κ] [DecidableEq κ] (φ : ι → κ)
    {q : κ → κ → ℝ}
    (hL : ∀ i (g : κ → ℝ), ∑ j, r i j * (g (φ j) - g (φ i)) = ∑ l, q (φ i) l * (g l - g (φ i)))
    (h : SolvesMasterEquation (fun _ => r) p s) :
    SolvesMasterEquation (fun _ => q) (fun t k => ∑ i with φ i = k, p t i) s := by
  intro t ht k
  set g : κ → ℝ := fun l => if l = k then 1 else 0 with hg
  have hsum : ∀ w : ι → ℝ, ∑ i with φ i = k, w i = ∑ i, w i * g (φ i) := fun w => by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by simp [hg]
  have hd := hasDerivWithinAt_expectation h ht fun i => g (φ i)
  simp only [hsum]
  refine hd.congr_deriv ?_
  have key : ∀ w : κ → ℝ, masterRHS q w k = ∑ a, w a * ∑ b, q a b * (g b - g a) := fun w => by
    have h1 : masterRHS q w k = ∑ a, masterRHS q w a * g a := by
      simp [hg]
    rw [h1, sum_masterRHS_mul_eq]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    unfold flux
    split_ifs with hab
    · simp [hab]
    · rw [mul_assoc]
  rw [key]
  simp only [hL]
  rw [← sum_fiberwise_of_maps_to (g := φ) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

end Expectation

/-! ### The rates of the contact process -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {lam t : ℝ} {p : ℝ → Finset V → ℝ} {A B : Finset V} {x : V}

/-- The state in which the site `x` has changed. -/
def toggle (A : Finset V) (x : V) : Finset V := if x ∈ A then A.erase x else insert x A

/-- The rate at which the site `x` changes if `A` is the set of infected sites: recovery at rate
`1`, infection at rate `lam` for each infected neighbour. -/
def siteRate (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (A : Finset V) (x : V) : ℝ :=
  if x ∈ A then 1 else lam * (G.neighborFinset x ∩ A).card

/-- The **rates of the contact process**: one site changes at a time. -/
def contactRate (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (A B : Finset V) : ℝ :=
  ∑ x, if B = toggle A x then siteRate G lam A x else 0

theorem siteRate_nonneg (hlam : 0 ≤ lam) (A : Finset V) (x : V) : 0 ≤ siteRate G lam A x := by
  unfold siteRate
  split_ifs
  exacts [zero_le_one, mul_nonneg hlam (Nat.cast_nonneg _)]

theorem isRateMatrix_contactRate (hlam : 0 ≤ lam) : IsRateMatrix (contactRate G lam) :=
  fun A B _ => sum_nonneg fun x _ => by
    split_ifs
    exacts [siteRate_nonneg hlam A x, le_rfl]

/-- The mean increment of `g` per time: a sum over the sites that may change. -/
theorem sum_contactRate_mul (A : Finset V) (g : Finset V → ℝ) :
    ∑ B, contactRate G lam A B * (g B - g A)
      = ∑ x, siteRate G lam A x * (g (toggle A x) - g A) := by
  simp only [contactRate, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- Recoveries and infections separately. -/
theorem sum_contactRate_mul_eq (A : Finset V) (g : Finset V → ℝ) :
    ∑ B, contactRate G lam A B * (g B - g A)
      = ∑ x ∈ A, (g (A.erase x) - g A)
        + ∑ x ∈ Aᶜ, lam * (G.neighborFinset x ∩ A).card * (g (insert x A) - g A) := by
  rw [sum_contactRate_mul, ← sum_add_sum_compl A]
  congr 1
  · exact sum_congr rfl fun x hx => by simp [siteRate, toggle, hx]
  · refine sum_congr rfl fun x hx => ?_
    rw [Finset.mem_compl] at hx
    simp [siteRate, toggle, hx]

/-- **The master equation of the contact process has a solution** for every initial vector. -/
theorem exists_contact_solution (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ)
    (p₀ : Finset V → ℝ) :
    ∃ p : ℝ → Finset V → ℝ, p 0 = p₀ ∧
      SolvesMasterEquation (fun _ => contactRate G lam) p (Ici 0) := by
  obtain ⟨p, h0, hp⟩ := exists_solution (r := fun _ => contactRate G lam)
    (fun _ _ => continuous_const) p₀
  exact ⟨p, h0, fun t _ A => (hp t (mem_univ _) A).mono (subset_univ _)⟩

/-! ### Extinction -/

/-- A concave function of the number of infected sites that decreases on average. -/
private noncomputable def potential (a : ℝ) (A : Finset V) : ℝ := ∑ k ∈ range A.card, a ^ k

private theorem sum_card_neighbors_inter_le {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (A : Finset V) :
    ∑ x ∈ Aᶜ, (G.neighborFinset x ∩ A).card ≤ D * A.card := by
  have h : ∑ x, (G.neighborFinset x ∩ A).card = ∑ y ∈ A, G.degree y := by
    have h1 : ∀ x, (G.neighborFinset x ∩ A).card = ∑ y ∈ A, if G.Adj y x then 1 else 0 :=
      fun x => by
        rw [sum_boole, Nat.cast_id]
        congr 1
        ext y
        simp [G.adj_comm, and_comm]
    simp only [h1]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_boole, Nat.cast_id, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  refine (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (h.le.trans ?_)
  rw [mul_comm]
  exact sum_le_card_nsmul _ _ _ fun y _ => hD y

/-- The probability that no site is infected. -/
abbrev emptyProbability (p : ℝ → Finset V → ℝ) (t : ℝ) : ℝ := p t ∅

private theorem potential_drift (hlam : 0 ≤ lam) (A : Finset V) :
    let a : ℝ := (2 * lam * Fintype.card V + 1)⁻¹
    ∑ B, contactRate G lam A B * (potential a B - potential a A)
      ≤ -(a ^ Fintype.card V / 2) * potential a A := by
  intro a
  set N := Fintype.card V with hN
  have hden : (0 : ℝ) < 2 * lam * N + 1 := by positivity
  have ha0 : 0 < a := inv_pos.2 hden
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
  have haN : a * (2 * lam * N + 1) = 1 := inv_mul_cancel₀ hden.ne'
  rw [sum_contactRate_mul_eq]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [potential]
  obtain ⟨n, hn⟩ : ∃ n, A.card = n + 1 := ⟨A.card - 1, by have := hA.card_pos; omega⟩
  have h1 : ∑ x ∈ A, (potential a (A.erase x) - potential a A) = -((n + 1) * a ^ n) := by
    rw [sum_congr rfl fun x hx => show potential a (A.erase x) - potential a A = -a ^ n by
      rw [potential, potential, card_erase_of_mem hx, hn, Nat.add_sub_cancel, sum_range_succ]
      ring, sum_const, hn, nsmul_eq_mul]
    push_cast
    ring
  have h2 : ∑ x ∈ Aᶜ, lam * (G.neighborFinset x ∩ A).card
        * (potential a (insert x A) - potential a A)
      ≤ lam * (N * (n + 1)) * a ^ (n + 1) := by
    rw [sum_congr rfl fun x hx => show lam * (G.neighborFinset x ∩ A).card
        * (potential a (insert x A) - potential a A)
        = lam * a ^ (n + 1) * (G.neighborFinset x ∩ A).card by
      rw [potential, potential, card_insert_of_notMem (Finset.mem_compl.1 hx), hn,
        sum_range_succ _ (n + 1)]
      ring, ← mul_sum]
    have h3 : (∑ x ∈ Aᶜ, ((G.neighborFinset x ∩ A).card : ℝ)) ≤ N * (n + 1) := by
      have := sum_card_neighbors_inter_le (G := G) (D := N)
        (fun v => (G.degree_lt_card_verts v).le) A
      rw [hn] at this
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
  have h4 : potential a A ≤ (n + 1 : ℕ) := by
    rw [potential, hn]
    exact (sum_le_card_nsmul _ _ 1 fun k _ => pow_le_one₀ ha0.le ha1).trans_eq (by simp)
  have h5 : a ^ N ≤ a ^ n :=
    pow_le_pow_of_le_one ha0.le ha1 (by have := A.card_le_univ; omega)
  rw [h1]
  have h6 : lam * N * a ≤ 1 / 2 := by nlinarith
  have h7 : lam * (N * (n + 1)) * a ^ (n + 1) ≤ (n + 1) * a ^ n / 2 := by
    have := mul_le_mul_of_nonneg_right h6
      (show (0 : ℝ) ≤ (n + 1) * a ^ n by have := pow_nonneg ha0.le n; positivity)
    exact (show lam * (N * (n + 1)) * a ^ (n + 1) = lam * N * a * ((n + 1) * a ^ n) by
      ring).trans_le (this.trans_eq (by ring))
  have h8 : a ^ N * potential a A ≤ (n + 1) * a ^ n := by
    push_cast at h4
    rw [mul_comm (n + 1 : ℝ)]
    exact mul_le_mul h5 h4 (sum_nonneg fun k _ => pow_nonneg ha0.le k) (pow_nonneg ha0.le n)
  linarith

/-- **Extinction is certain, at an exponential rate**: the probability that some site is still
infected decays exponentially, for every infection rate. The rate found here depends on the size
of the graph. -/
theorem one_sub_emptyProbability_le (hlam : 0 ≤ lam)
    (h : SolvesMasterEquation (fun _ => contactRate G lam) p (Ici 0))
    (h0 : IsDistribution (p 0)) :
    ∃ c > 0, ∃ C, ∀ t, 0 ≤ t → 1 - emptyProbability p t ≤ C * Real.exp (-c * t) := by
  set a : ℝ := (2 * lam * Fintype.card V + 1)⁻¹ with ha
  have ha0 : 0 < a := inv_pos.2 (by positivity)
  refine ⟨a ^ Fintype.card V / 2, by positivity, ∑ A, p 0 A * potential a A, fun t ht => ?_⟩
  have hr := isRateMatrix_contactRate (G := G) hlam
  have hd := isDistribution_of_solves_Ici hr h h0 ht
  have h1 : 1 - emptyProbability p t ≤ ∑ A, p t A * potential a A := by
    have h2 : ∑ A, p t A * ((if A = ∅ then 0 else 1) : ℝ) = 1 - p t ∅ := by
      have : ∀ A, p t A * ((if A = ∅ then 0 else 1) : ℝ)
          = p t A - if A = ∅ then p t A else 0 := fun A => by split_ifs <;> ring
      simp only [this, sum_sub_distrib, hd.sum_eq_one]
      simp
    refine h2.symm.le.trans (sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (hd.nonneg A))
    split_ifs with hA
    · exact sum_nonneg fun k _ => pow_nonneg ha0.le k
    have hpos : 0 < A.card := card_pos.2 (ne_empty_iff_nonempty.1 hA)
    refine le_trans (by rw [pow_zero]) (single_le_sum (f := fun k => a ^ k)
      (fun k _ => pow_nonneg ha0.le k) (mem_range.2 hpos))
  rw [mul_comm]
  exact h1.trans (expectation_le_exp hr h h0 (potential_drift hlam) ht)

/-- **The dead state is reached with probability `1`.** -/
theorem tendsto_emptyProbability (hlam : 0 ≤ lam)
    (h : SolvesMasterEquation (fun _ => contactRate G lam) p (Ici 0))
    (h0 : IsDistribution (p 0)) : Tendsto (emptyProbability p) atTop (𝓝 1) := by
  obtain ⟨c, hc, C, hle⟩ := one_sub_emptyProbability_le hlam h h0
  have hlim : Tendsto (fun t => 1 - C * Real.exp (-c * t)) atTop (𝓝 1) := by
    have : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
    simpa using (this.const_mul C).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    linarith [hle t ht]
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have hd := isDistribution_of_solves_Ici (isRateMatrix_contactRate (G := G) hlam) h h0 ht
    exact (single_le_sum (fun A _ => hd.nonneg A) (mem_univ ∅)).trans_eq hd.sum_eq_one

/-- **The state without infection is absorbing.** -/
theorem contactRate_empty (B : Finset V) : contactRate G lam ∅ B = 0 := by
  simp [contactRate, siteRate]

/-- The probability distribution of no infection is stationary. -/
theorem isStationaryDistribution_single_empty :
    IsStationaryDistribution (contactRate G lam) (Pi.single ∅ 1) := fun A => by
  refine sum_eq_zero fun B _ => ?_
  have h : ∀ C D : Finset V, flux (contactRate G lam) (Pi.single ∅ 1) C D = 0 := fun C D => by
    unfold flux
    split_ifs with hCD
    · rfl
    rcases eq_or_ne C ∅ with rfl | hC
    · rw [contactRate_empty, mul_zero]
    · rw [Pi.single_eq_of_ne hC, zero_mul]
  rw [h, h, sub_zero]

/-- **The only stationary state is the dead one**, for every infection rate. -/
theorem eq_single_of_isStationary (hlam : 0 ≤ lam) {π : Finset V → ℝ} (hd : IsDistribution π)
    (hπ : IsStationaryDistribution (contactRate G lam) π) : π = Pi.single ∅ 1 := by
  have hsol : SolvesMasterEquation (fun _ => contactRate G lam) (fun _ => π) (Ici 0) :=
    fun t _ A => by
      rw [hπ A]
      exact (hasDerivAt_const t (π A)).hasDerivWithinAt
  have h1 : π ∅ = 1 := tendsto_nhds_unique tendsto_const_nhds
    (tendsto_emptyProbability hlam hsol hd)
  funext A
  rcases eq_or_ne A ∅ with rfl | hA
  · rw [h1, Pi.single_eq_same]
  have h2 : π ∅ + π A ≤ ∑ B, π B := by
    rw [← sum_pair (f := π) hA.symm]
    exact sum_le_univ_sum_of_nonneg hd.nonneg
  rw [h1, hd.sum_eq_one] at h2
  rw [Pi.single_eq_of_ne hA]
  exact le_antisymm (by linarith) (hd.nonneg A)

/-- **The mean number of infected sites decays** like `e^{-(1 - lam D) t}` on every graph whose
sites have at most `D` neighbours, whatever its size. So for `lam D < 1` the infection dies out in
a time that does not grow with the size: the critical infection rate is at least `1/D`. -/
theorem meanInfected_le (hlam : 0 ≤ lam) {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (h : SolvesMasterEquation (fun _ => contactRate G lam) p (Ici 0))
    (h0 : IsDistribution (p 0)) (ht : 0 ≤ t) :
    ∑ A, p t A * A.card ≤ Real.exp (-(1 - lam * D) * t) * ∑ A, p 0 A * A.card := by
  refine expectation_le_exp (isRateMatrix_contactRate hlam) h h0 (fun A => ?_) ht
  rw [sum_contactRate_mul_eq]
  have h1 : ∑ x ∈ A, (((A.erase x).card : ℝ) - A.card) = -A.card := by
    rw [sum_congr rfl fun x hx => show (((A.erase x).card : ℝ) - A.card) = -1 by
      rw [← card_erase_add_one hx]; push_cast; ring, sum_const, nsmul_eq_mul, mul_neg_one]
  have h2 : ∑ x ∈ Aᶜ, lam * (G.neighborFinset x ∩ A).card
        * (((insert x A).card : ℝ) - A.card)
      = lam * ∑ x ∈ Aᶜ, ((G.neighborFinset x ∩ A).card : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [card_insert_of_notMem (Finset.mem_compl.1 hx)]
    push_cast
    ring
  have h3 : (∑ x ∈ Aᶜ, ((G.neighborFinset x ∩ A).card : ℝ)) ≤ D * A.card := by
    exact_mod_cast sum_card_neighbors_inter_le hD A
  rw [h1, h2]
  linear_combination mul_le_mul_of_nonneg_left h3 hlam

end PhysicsMath.StatisticalMechanics.ContactProcess
