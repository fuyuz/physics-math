module

public import PhysicsMath.Mathematics.BernoulliSets
public import PhysicsMath.StatisticalMechanics.DirectedPercolation.Compact

/-!
# Bond percolation in one direction

Bonds lead from `(x, n)` to `(x, n+1)` and to `(x+1, n+1)`, `x ∈ ℤ`, `n ∈ ℕ`, and each is open
with probability `p`, independently of the others. `reached ω n` is the set of sites at the time
`n` that are reached from the origin by open bonds; `θ(p)` is the probability that this set is never
empty. The reached set is the Markov chain of `Model.lean` with `p₁ = p` and `p₂ = 1 - (1-p)²`.
Comparing with compact directed percolation, `p₂ = 1`, shows that **bond percolation in one
direction dies out for `p ≤ 1/2`**, also at `p = 1/2`. The critical value, about `0.6447`, is
known only numerically. That there is a transition below `1` is shown in
`Transition.lean`.

## Physical assumptions
The bonds are open independently, each with the same probability `p`.

## Main definitions
- `bondLaw p`, `reached ω n`
- `thetaUpTo p n`, `theta p`

## Main results
- `antitone_thetaUpTo`, `tendsto_thetaUpTo`, `monotone_theta`
- `thetaUpTo_eq_survivalUpTo`, `theta_eq_survival`: the model of Domany and Kinzel
- `thetaUpTo_le_pow`: `θ_n(p) ≤ (2p)ⁿ`
- `theta_le_compact`, `theta_eq_zero_of_le_half`

## References
- R. Durrett, *Oriented Percolation in Two Dimensions*, Ann. Probab. **12**, 999 (1984)
- H. Hinrichsen, *Non-equilibrium critical phenomena and phase transitions into absorbing states*,
  Adv. Phys. **49**, 815 (2000)
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory unitInterval PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.DirectedPercolation

/-- A bond: it starts at the site `x` at the time `n` and leads to `x` (`false`) or to `x + 1`
(`true`) at the time `n + 1`. -/
abbrev Bond : Type := ℤ × ℕ × Bool

/-- The law of the set of open bonds. -/
noncomputable def bondLaw (p : I) : Measure (Set Bond) := setBer(Set.univ, p)

instance (p : I) : IsProbabilityMeasure (bondLaw p) := by
  unfold bondLaw; infer_instance

/-- The sites reached at the time `n + 1` from the sites `A` at the time `n`. -/
noncomputable def nextSites (ω : Set Bond) (n : ℕ) (A : Finset ℤ) : Finset ℤ := by
  classical
  exact (candidates A).filter fun y =>
    (y ∈ A ∧ (y, n, false) ∈ ω) ∨ (y - 1 ∈ A ∧ (y - 1, n, true) ∈ ω)

/-- The sites at the time `n` that are reached from the origin by open bonds. -/
noncomputable def reached (ω : Set Bond) : ℕ → Finset ℤ
  | 0 => {0}
  | n + 1 => nextSites ω n (reached ω n)

/-- The probability that the origin is connected to the time `n`. -/
noncomputable def thetaUpTo (p : I) (n : ℕ) : ℝ :=
  (bondLaw p).real {ω | (reached ω n).Nonempty}

/-- The **percolation probability**: the origin is connected to infinity. -/
noncomputable def theta (p : I) : ℝ := (bondLaw p).real {ω | ∀ n, (reached ω n).Nonempty}

theorem reached_subset_Icc (ω : Set Bond) (n : ℕ) : reached ω n ⊆ Icc 0 (n : ℤ) := by
  induction n with
  | zero => simp [reached]
  | succ n ih =>
    classical
    intro y hy
    rw [reached, nextSites] at hy
    have h := mem_candidates.1 (mem_filter.1 hy).1
    rw [mem_Icc]
    push_cast
    rcases h with h | h <;> have := mem_Icc.1 (ih h) <;> omega

/-- The incoming bonds of `y` from the active sites. -/
private def incoming (n : ℕ) (A : Finset ℤ) (y : ℤ) : Finset Bond :=
  (if y ∈ A then {(y, n, false)} else ∅) ∪ if y - 1 ∈ A then {(y - 1, n, true)} else ∅

private theorem mem_nextSites {ω : Set Bond} {n : ℕ} {A : Finset ℤ} {y : ℤ} :
    y ∈ nextSites ω n A ↔ y ∈ candidates A ∧ ∃ b ∈ incoming n A y, b ∈ ω := by
  classical
  rw [nextSites, mem_filter]
  refine and_congr_right fun _ => ?_
  unfold incoming
  by_cases h1 : y ∈ A <;> by_cases h2 : y - 1 ∈ A <;> simp [h1, h2]

private theorem eq_of_mem_incoming {n : ℕ} {A : Finset ℤ} {y : ℤ} {b : Bond}
    (h : b ∈ incoming n A y) : b.2.1 = n ∧ y = b.1 + if b.2.2 then 1 else 0 := by
  unfold incoming at h
  rcases mem_union.1 h with h | h <;> split_ifs at h <;>
    first
      | (rw [mem_singleton] at h; subst h; simp)
      | simp at h

/-- The event that the site `y` is reached, if `y ∈ B`, and that it is not, otherwise. -/
private def siteEvent (n : ℕ) (A B : Finset ℤ) (y : ℤ) : Set (Set Bond) :=
  {ω | (∃ b ∈ incoming n A y, b ∈ ω) ↔ y ∈ B}

private theorem measurableSet_exists_mem (s : Finset Bond) :
    MeasurableSet {ω : Set Bond | ∃ b ∈ s, b ∈ ω} := by
  have : {ω : Set Bond | ∃ b ∈ s, b ∈ ω} = ⋃ b ∈ (s : Set Bond), {ω | b ∈ ω} := by
    ext; simp
  rw [this]
  exact MeasurableSet.biUnion s.countable_toSet fun b _ => measurableSet_setOf_mem b

private theorem measurableSet_siteEvent (n : ℕ) (A B : Finset ℤ) (y : ℤ) :
    MeasurableSet (siteEvent n A B y) := by
  by_cases h : y ∈ B
  · simpa [siteEvent, h] using measurableSet_exists_mem (incoming n A y)
  · simp only [siteEvent, h, iff_false]
    exact (measurableSet_exists_mem (incoming n A y)).compl

private theorem setOf_nextSites_eq {n : ℕ} {A B : Finset ℤ} (h : B ⊆ candidates A) :
    {ω | nextSites ω n A = B} = ⋂ y ∈ candidates A, siteEvent n A B y := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, siteEvent]
  constructor
  · rintro rfl y hy
    rw [mem_nextSites, and_iff_right hy]
  · intro H
    ext y
    rw [mem_nextSites]
    exact ⟨fun ⟨hy, hb⟩ => (H y hy).1 hb, fun hy => ⟨h hy, (H y (h hy)).2 hy⟩⟩

private theorem setOf_nextSites_eq_empty {n : ℕ} {A B : Finset ℤ} (h : ¬ B ⊆ candidates A) :
    {ω | nextSites ω n A = B} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hω => h (hω ▸ fun _ hy => (mem_nextSites.1 hy).1)

private theorem measurableSet_nextSites (n : ℕ) (A B : Finset ℤ) :
    MeasurableSet {ω | nextSites ω n A = B} := by
  by_cases h : B ⊆ candidates A
  · rw [setOf_nextSites_eq h]
    exact MeasurableSet.biInter (candidates A).countable_toSet fun y _ =>
      measurableSet_siteEvent n A B y
  · rw [setOf_nextSites_eq_empty h]
    exact MeasurableSet.empty

private theorem setOf_reached_succ (n : ℕ) (B : Finset ℤ) :
    {ω | reached ω (n + 1) = B}
      = ⋃ A ∈ (Icc 0 (n : ℤ)).powerset, {ω | reached ω n = A} ∩ {ω | nextSites ω n A = B} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, mem_powerset, exists_prop]
  constructor
  · exact fun h => ⟨_, reached_subset_Icc ω n, rfl, h⟩
  · rintro ⟨A, -, hA, h⟩
    rw [reached, hA, h]

theorem measurableSet_reached (n : ℕ) (B : Finset ℤ) : MeasurableSet {ω | reached ω n = B} := by
  induction n generalizing B with
  | zero =>
    simp only [reached]
    exact MeasurableSet.const _
  | succ n ih =>
    rw [setOf_reached_succ]
    exact MeasurableSet.biUnion (Icc (0 : ℤ) n).powerset.countable_toSet fun A _ =>
      (ih A).inter (measurableSet_nextSites n A B)

/-- The reached set up to the time `n` depends only on the bonds that start before `n`. -/
private theorem reached_congr {n : ℕ} {ω ω' : Set Bond}
    (h : ω ∩ {b | b.2.1 < n} = ω' ∩ {b | b.2.1 < n}) {m : ℕ} (hm : m ≤ n) :
    reached ω m = reached ω' m := by
  classical
  induction m with
  | zero => rfl
  | succ m ih =>
    have key : ∀ x d, (x, m, d) ∈ ω ↔ (x, m, d) ∈ ω' := fun x d => by
      have := Set.ext_iff.1 h (x, m, d)
      simpa [Nat.lt_of_succ_le hm] using this
    simp only [reached, nextSites, ih (by omega), key]

private theorem determinedBy_reached (n : ℕ) (A : Finset ℤ) :
    DeterminedBy {b : Bond | b.2.1 < n} {ω | reached ω n = A} := fun ω ω' h => by
  simp only [Set.mem_ofPred_eq, reached_congr h le_rfl]

private theorem determinedBy_nextSites (n : ℕ) (A B : Finset ℤ) :
    DeterminedBy {b : Bond | b.2.1 = n} {ω | nextSites ω n A = B} := fun ω ω' h => by
  classical
  have key : ∀ x d, (x, n, d) ∈ ω ↔ (x, n, d) ∈ ω' := fun x d => by
    have := Set.ext_iff.1 h (x, n, d)
    simpa using this
  simp only [Set.mem_ofPred_eq, nextSites, key]

/-- A site is reached with the probability `activation p (1 - (1-p)²)`. -/
private theorem bondLaw_real_siteEvent (p : I) (n : ℕ) (A B : Finset ℤ) (y : ℤ) :
    (bondLaw p).real (siteEvent n A B y)
      = if y ∈ B then activation p (1 - (1 - p) ^ 2) A y
        else 1 - activation p (1 - (1 - p) ^ 2) A y := by
  have none : (bondLaw p).real {ω | ∃ b ∈ incoming n A y, b ∈ ω}ᶜ
      = (1 - p : ℝ) ^ (incoming n A y).card := by
    have : {ω : Set Bond | ∃ b ∈ incoming n A y, b ∈ ω}ᶜ
        = {ω | ∀ b ∈ incoming n A y, b ∉ ω} := by
      ext; simp
    rw [this, bondLaw, setBernoulli_real_forall_notMem (Set.subset_univ _)]
  have act : activation p (1 - (1 - p) ^ 2) A y = 1 - (1 - p : ℝ) ^ (incoming n A y).card := by
    unfold activation incoming
    have hne : ((y, n, false) : Bond) ≠ (y - 1, n, true) := by simp
    by_cases h1 : y ∈ A <;> by_cases h2 : y - 1 ∈ A <;> simp [h1, h2]
  have some : (bondLaw p).real {ω | ∃ b ∈ incoming n A y, b ∈ ω}
      = activation p (1 - (1 - p) ^ 2) A y := by
    rw [probReal_compl_eq_one_sub (measurableSet_exists_mem _)] at none
    rw [act]
    linarith
  split_ifs with h
  · simpa [siteEvent, h] using some
  · have : siteEvent n A B y = {ω | ∃ b ∈ incoming n A y, b ∈ ω}ᶜ := by
      ext; simp [siteEvent, h]
    rw [this, none, act, sub_sub_cancel]

/-- The probabilities of one step are those of the chain of Domany and Kinzel. -/
private theorem bondLaw_real_nextSites (p : I) (n : ℕ) {A B : Finset ℤ} (h : B ⊆ candidates A) :
    (bondLaw p).real {ω | nextSites ω n A = B}
      = ∏ y ∈ candidates A, if y ∈ B then activation p (1 - (1 - p) ^ 2) A y
          else 1 - activation p (1 - (1 - p) ^ 2) A y := by
  rw [setOf_nextSites_eq h, bondLaw, setBernoulli_real_biInter (candidates A)
    (E := fun y => {b : Bond | y = b.1 + if b.2.2 then 1 else 0})
    (fun y _ => measurableSet_siteEvent n A B y)]
  · exact prod_congr rfl fun y _ => bondLaw_real_siteEvent p n A B y
  · intro y _ ω ω' hω
    have key : ∀ b ∈ incoming n A y, (b ∈ ω ↔ b ∈ ω') := fun b hb => by
      have := Set.ext_iff.1 hω b
      simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq, ← (eq_of_mem_incoming hb).2,
        and_true] using this
    exact iff_congr (exists_congr fun b => and_congr_right (key b)) Iff.rfl
  · intro y _ z _ hyz
    exact Set.disjoint_left.2 fun b hy hz => hyz (hy.trans hz.symm)

/-- **The reached set is the chain of Domany and Kinzel** with `p₁ = p`, `p₂ = 1 - (1-p)²`. -/
theorem sum_bondLaw_reached (p : I) (n : ℕ) (f : Finset ℤ → ℝ) :
    ∑ B ∈ (Icc 0 (n : ℤ)).powerset, (bondLaw p).real {ω | reached ω n = B} * f B
      = (dkStep p (1 - (1 - p) ^ 2))^[n] f {0} := by
  induction n generalizing f with
  | zero =>
    have h : (Icc (0 : ℤ) (0 : ℕ)).powerset = {∅, {0}} := by decide
    have h0 : (∅ : Finset ℤ) ≠ {0} := (singleton_nonempty 0).ne_empty.symm
    rw [h, sum_pair h0]
    simp [reached, h0.symm]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih]
    have step : ∀ B : Finset ℤ, (bondLaw p).real {ω | reached ω (n + 1) = B}
        = ∑ A ∈ (Icc 0 (n : ℤ)).powerset, (bondLaw p).real {ω | reached ω n = A}
            * (bondLaw p).real {ω | nextSites ω n A = B} := fun B => by
      rw [setOf_reached_succ, measureReal_biUnion_finset]
      · refine sum_congr rfl fun A _ => ?_
        exact setBernoulli_real_inter_of_disjoint (measurableSet_reached n A)
          (measurableSet_nextSites n A B) (determinedBy_reached n A)
          (determinedBy_nextSites n A B)
          (Set.disjoint_left.2 fun b h1 h2 => h1.ne h2)
      · intro A _ A' _ hne
        exact Set.disjoint_left.2 fun ω h1 h2 => hne (h1.1.symm.trans h2.1)
      · exact fun A _ => (measurableSet_reached n A).inter (measurableSet_nextSites n A B)
    simp only [step, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun A hA => ?_
    simp only [mul_assoc, ← mul_sum]
    congr 1
    have hsub : (candidates A).powerset ⊆ (Icc 0 ((n + 1 : ℕ) : ℤ)).powerset := by
      refine powerset_mono.2 fun y hy => ?_
      have hA' := mem_powerset.1 hA
      rw [mem_Icc]
      push_cast
      rcases mem_candidates.1 hy with h | h <;> have := mem_Icc.1 (hA' h) <;> omega
    rw [dkStep, bernoulliMean, ← sum_subset hsub fun B _ hB => ?_]
    · exact sum_congr rfl fun B hB => by
        rw [bondLaw_real_nextSites p n (mem_powerset.1 hB)]
    · rw [setOf_nextSites_eq_empty (mt mem_powerset.2 hB), measureReal_empty, zero_mul]

/-- `θ_n` is the survival probability of the chain. -/
theorem thetaUpTo_eq_survivalUpTo (p : I) (n : ℕ) :
    thetaUpTo p n = survivalUpTo p (1 - (1 - p) ^ 2) n {0} := by
  have hU : {ω | (reached ω n).Nonempty}
      = ⋃ B ∈ (Icc 0 (n : ℤ)).powerset.filter Finset.Nonempty, {ω | reached ω n = B} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_powerset, exists_prop]
    constructor
    · exact fun h => ⟨_, ⟨reached_subset_Icc ω n, h⟩, rfl⟩
    · rintro ⟨B, ⟨-, hB⟩, h⟩
      rwa [h]
  have disj : ((Icc 0 (n : ℤ)).powerset.filter Finset.Nonempty : Set (Finset ℤ)).PairwiseDisjoint
      fun B => {ω | reached ω n = B} := fun A _ B _ h =>
    Set.disjoint_left.2 fun ω (h1 : reached ω n = A) (h2 : reached ω n = B) =>
      h (h1.symm.trans h2)
  rw [survivalUpTo, ← sum_bondLaw_reached, thetaUpTo, hU,
    measureReal_biUnion_finset disj (fun B _ => measurableSet_reached n B), sum_filter]
  refine sum_congr rfl fun B _ => ?_
  unfold alive
  split_ifs <;> ring

private theorem parameters (p : I) :
    (0 : ℝ) ≤ p ∧ (p : ℝ) ≤ 1 - (1 - p) ^ 2 ∧ 1 - (1 - (p : ℝ)) ^ 2 ≤ 1 := by
  have h0 := p.2.1
  have h1 := p.2.2
  refine ⟨h0, ?_, ?_⟩
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  · linarith [sq_nonneg (1 - (p : ℝ))]

/-- A connection to a later time is less probable. -/
theorem antitone_thetaUpTo (p : I) : Antitone (thetaUpTo p) := by
  obtain ⟨h0, h12, h2⟩ := parameters p
  intro m n h
  simp only [thetaUpTo_eq_survivalUpTo]
  exact antitone_survivalUpTo h0 p.2.2 (h0.trans h12) h2 {0} h

/-- **`θ_n(p)` decreases to `θ(p)`.** -/
theorem tendsto_thetaUpTo (p : I) : Tendsto (thetaUpTo p) atTop (𝓝 (theta p)) := by
  set E : ℕ → Set (Set Bond) := fun n => {ω | (reached ω n).Nonempty} with hE
  have hm : ∀ n, MeasurableSet (E n) := fun n => by
    have : E n = ⋃ B ∈ {B : Finset ℤ | B.Nonempty}, {ω | reached ω n = B} := by
      ext ω
      simp [hE]
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun B _ => measurableSet_reached n B
  have anti : Antitone E := antitone_nat_of_succ_le fun n ω h => by
    by_contra c
    have h0 : reached ω n = ∅ := not_nonempty_iff_eq_empty.1 c
    have : reached ω (n + 1) = ∅ := by
      rw [reached, h0]
      simp [nextSites, candidates]
    exact h.ne_empty this
  have h := tendsto_measure_iInter_atTop (μ := bondLaw p) (fun n => (hm n).nullMeasurableSet)
    anti ⟨0, measure_ne_top _ _⟩
  have e : ⋂ n, E n = {ω | ∀ n, (reached ω n).Nonempty} := by
    ext ω
    simp [hE]
  rw [e] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

theorem theta_eq_survival (p : I) : theta p = survival p (1 - (1 - p) ^ 2) {0} := by
  obtain ⟨h0, h12, h2⟩ := parameters p
  refine tendsto_nhds_unique (tendsto_thetaUpTo p) ?_
  exact (tendsto_survivalUpTo h0 p.2.2 (h0.trans h12) h2 {0}).congr fun n =>
    (thetaUpTo_eq_survivalUpTo p n).symm

/-- **More open bonds, more percolation.** -/
theorem monotone_theta : Monotone theta := by
  intro p q h
  obtain ⟨h0, h12, _⟩ := parameters p
  obtain ⟨_, k12, k2⟩ := parameters q
  have h' : (p : ℝ) ≤ q := h
  rw [theta_eq_survival, theta_eq_survival]
  refine survival_mono h0 h12 h' ?_ k12 k2 subset_rfl
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.2 q.2.2) (by linarith) 2) 1

/-- **The bound of the first moment**: `θ_n(p) ≤ (2p)ⁿ`. -/
theorem thetaUpTo_le_pow (p : I) (n : ℕ) : thetaUpTo p n ≤ (2 * p) ^ n := by
  obtain ⟨h0, h12, h2⟩ := parameters p
  rw [thetaUpTo_eq_survivalUpTo]
  refine (survivalUpTo_le_pow h0 p.2.2 (h0.trans h12) h2 n {0}).trans_eq ?_
  rw [card_singleton, Nat.cast_one, one_mul, max_eq_left]
  nlinarith [sq_nonneg (p : ℝ)]

/-- Bond percolation is at most as probable as compact directed percolation with the same `p`. -/
theorem theta_le_compact (p : I) : theta p ≤ survival p 1 {0} := by
  obtain ⟨h0, h12, h2⟩ := parameters p
  rw [theta_eq_survival]
  exact survival_mono h0 h12 le_rfl h2 p.2.2 le_rfl subset_rfl

/-- `θ(p) ≤ 1 - ((1-p)/p)²` for `p > 1/2`. -/
theorem theta_le_of_half_lt (p : I) (h : 1 / 2 < (p : ℝ)) :
    theta p ≤ 1 - ((1 - p) / p) ^ 2 :=
  (theta_le_compact p).trans_eq (survival_singleton_of_half_lt h p.2.2 0)

/-- **Bond percolation in one direction dies out for `p ≤ 1/2`**, also at `p = 1/2`. -/
theorem theta_eq_zero_of_le_half (p : I) (h : (p : ℝ) ≤ 1 / 2) : theta p = 0 :=
  le_antisymm ((theta_le_compact p).trans_eq (survival_singleton_of_le_half p.2.1 h 0))
    measureReal_nonneg

end PhysicsMath.StatisticalMechanics.DirectedPercolation
