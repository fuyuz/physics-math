module

public import PhysicsMath.StatisticalMechanics.ContactProcess.Basic

/-!
# The contact process is monotone

Two contact processes can be run together so that the smaller set of infected sites stays inside
the larger one: the two change a site together as often as their rates allow. Hence more sites
infected at the start, or a larger infection rate, give more infection at all later times.

## Physical assumptions
- The contact process (`ContactProcess/Basic.lean`).

## Main definitions
- `coupledRate`: the rates of the joint process

## Main results
- `expectation_mono`: for `lam ≤ lam'` and `A₀ ⊆ B₀`, `E f(A_t)` of the first process is at most
  `E f(B_t)` of the second for every increasing `f`

Not covered: the graphical construction, duality, correlations within one process.

## References
- T. E. Harris, *Contact interactions on a lattice*, Ann. Probab. **2**, 969 (1974)
-/

@[expose] public section

open Finset Set
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.ContactProcess

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {lam lam' t : ℝ}

/-- The rate at which the site `x` changes in both processes at once: the smaller of the two rates
if it is in the same state in both. -/
def jointRate (lam lam' : ℝ) (P : Finset V × Finset V) (x : V) : ℝ :=
  if x ∈ P.1 ↔ x ∈ P.2 then min (siteRate G lam P.1 x) (siteRate G lam' P.2 x) else 0

/-- The **rates of the coupled processes**: a site changes in both, in the first alone or in the
second alone. -/
def coupledRate (lam lam' : ℝ) (P Q : Finset V × Finset V) : ℝ :=
  ∑ x, ((if Q = (toggle P.1 x, toggle P.2 x) then jointRate G lam lam' P x else 0)
    + (if Q = (toggle P.1 x, P.2) then siteRate G lam P.1 x - jointRate G lam lam' P x else 0)
    + if Q = (P.1, toggle P.2 x) then siteRate G lam' P.2 x - jointRate G lam lam' P x else 0)

variable {G}

theorem isRateMatrix_coupledRate (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam') :
    IsRateMatrix (coupledRate G lam lam') := fun P Q _ => sum_nonneg fun x _ => by
  have h1 := siteRate_nonneg (G := G) hlam P.1 x
  have h2 := siteRate_nonneg (G := G) hlam' P.2 x
  have h3 : 0 ≤ jointRate G lam lam' P x ∧ jointRate G lam lam' P x ≤ siteRate G lam P.1 x
      ∧ jointRate G lam lam' P x ≤ siteRate G lam' P.2 x := by
    unfold jointRate
    split_ifs
    exacts [⟨le_min h1 h2, min_le_left _ _, min_le_right _ _⟩, ⟨le_rfl, h1, h2⟩]
  refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs
  exacts [h3.1, le_rfl, sub_nonneg.2 h3.2.1, le_rfl, sub_nonneg.2 h3.2.2, le_rfl]

private theorem sum_coupledRate_mul (P : Finset V × Finset V) (g : Finset V × Finset V → ℝ) :
    ∑ Q, coupledRate G lam lam' P Q * (g Q - g P)
      = ∑ x, (jointRate G lam lam' P x * (g (toggle P.1 x, toggle P.2 x) - g P)
        + (siteRate G lam P.1 x - jointRate G lam lam' P x) * (g (toggle P.1 x, P.2) - g P)
        + (siteRate G lam' P.2 x - jointRate G lam lam' P x)
          * (g (P.1, toggle P.2 x) - g P)) := by
  simp only [coupledRate, sum_mul, add_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true]

/-- The first process of the pair is the contact process with the rate `lam`. -/
private theorem sum_coupledRate_fst (P : Finset V × Finset V) (g : Finset V → ℝ) :
    ∑ Q, coupledRate G lam lam' P Q * (g Q.1 - g P.1)
      = ∑ B, contactRate G lam P.1 B * (g B - g P.1) := by
  rw [sum_coupledRate_mul P fun Q => g Q.1, sum_contactRate_mul]
  exact sum_congr rfl fun x _ => by ring

/-- The second process of the pair is the contact process with the rate `lam'`. -/
private theorem sum_coupledRate_snd (P : Finset V × Finset V) (g : Finset V → ℝ) :
    ∑ Q, coupledRate G lam lam' P Q * (g Q.2 - g P.2)
      = ∑ B, contactRate G lam' P.2 B * (g B - g P.2) := by
  rw [sum_coupledRate_mul P fun Q => g Q.2, sum_contactRate_mul]
  exact sum_congr rfl fun x _ => by ring

/-- The joint process does not leave the pairs in which the first set lies in the second. -/
private theorem drift_not_subset (hlam : 0 ≤ lam) (hle : lam ≤ lam') (P : Finset V × Finset V) :
    let g : Finset V × Finset V → ℝ := fun Q => if Q.1 ⊆ Q.2 then 0 else 1
    ∑ Q, coupledRate G lam lam' P Q * (g Q - g P) ≤ -0 * g P := by
  intro g
  rw [neg_zero, zero_mul]
  by_cases hP : P.1 ⊆ P.2
  swap
  · refine sum_nonpos fun Q _ => ?_
    by_cases hPQ : P = Q
    · rw [hPQ, sub_self, mul_zero]
    refine mul_nonpos_of_nonneg_of_nonpos
      (isRateMatrix_coupledRate hlam (hlam.trans hle) P Q hPQ) (sub_nonpos.2 ?_)
    simp only [g, ite_eq_right hP]
    split_ifs <;> norm_num
  refine le_of_eq ?_
  rw [sum_coupledRate_mul]
  refine sum_eq_zero fun x _ => ?_
  have hg : ∀ Q : Finset V × Finset V, Q.1 ⊆ Q.2 → g Q - g P = 0 := fun Q hQ => by
    simp only [g, ite_eq_left hQ, ite_eq_left hP, sub_self]
  have hzero : ∀ (c : ℝ) (Q : Finset V × Finset V), (c ≠ 0 → Q.1 ⊆ Q.2) → c * (g Q - g P) = 0 :=
    fun c Q h => by
      rcases eq_or_ne c 0 with hc | hc
      · rw [hc, zero_mul]
      · rw [hg Q (h hc), mul_zero]
  have hmono : x ∉ P.1 → x ∉ P.2 → siteRate G lam P.1 x ≤ siteRate G lam' P.2 x := by
    intro h1 h2
    rw [siteRate, siteRate, ite_eq_right h1, ite_eq_right h2]
    exact mul_le_mul hle (by exact_mod_cast Finset.card_le_card (inter_subset_inter_left hP))
      (Nat.cast_nonneg _) (hlam.trans hle)
  by_cases h1 : x ∈ P.1
  · have h2 : x ∈ P.2 := hP h1
    have hj : jointRate G lam lam' P x = 1 := by
      simp [jointRate, siteRate, h1, h2]
    have ha : siteRate G lam P.1 x = 1 := ite_eq_left h1
    have hb : siteRate G lam' P.2 x = 1 := ite_eq_left h2
    rw [hj, ha, hb, sub_self, zero_mul, zero_mul, add_zero, add_zero, one_mul]
    refine hg _ ?_
    simp only [toggle, ite_eq_left h1, ite_eq_left h2]
    exact erase_subset_erase x hP
  by_cases h2 : x ∈ P.2
  · have hj : jointRate G lam lam' P x = 0 := by simp [jointRate, h1, h2]
    rw [hj, zero_mul, zero_add, sub_zero, sub_zero, hzero, hzero, add_zero]
    · intro _
      simp only [toggle, ite_eq_left h2]
      exact fun y hy => mem_erase.2 ⟨fun h => h1 (h ▸ hy), hP hy⟩
    · intro _
      simp only [toggle, ite_eq_right h1]
      exact insert_subset h2 hP
  · have hj : jointRate G lam lam' P x = siteRate G lam P.1 x := by
      rw [jointRate, ite_eq_left (iff_of_false h1 h2), min_eq_left (hmono h1 h2)]
    rw [hj, sub_self, zero_mul, add_zero, hzero, hzero, add_zero]
    · intro _
      simp only [toggle, ite_eq_right h2]
      exact hP.trans (subset_insert _ _)
    · intro _
      simp only [toggle, ite_eq_right h1, ite_eq_right h2]
      exact insert_subset_insert x hP

/-- **The contact process is monotone**: for infection rates `lam ≤ lam'` and initial states
`A₀ ⊆ B₀`, the expectation of every increasing function of the infected set is at most as large in
the first process as in the second, at all times. -/
theorem expectation_mono (hlam : 0 ≤ lam) (hle : lam ≤ lam') {A₀ B₀ : Finset V}
    (h₀ : A₀ ⊆ B₀) {p q : ℝ → Finset V → ℝ}
    (hp : SolvesMasterEquation (fun _ => contactRate G lam) p (Ici 0))
    (hq : SolvesMasterEquation (fun _ => contactRate G lam') q (Ici 0))
    (hp0 : p 0 = Pi.single A₀ 1) (hq0 : q 0 = Pi.single B₀ 1) {f : Finset V → ℝ}
    (hf : Monotone f) (ht : 0 ≤ t) : ∑ A, p t A * f A ≤ ∑ B, q t B * f B := by
  have hlam' := hlam.trans hle
  obtain ⟨P, hP0, hP⟩ : ∃ P : ℝ → Finset V × Finset V → ℝ, P 0 = Pi.single (A₀, B₀) 1 ∧
      SolvesMasterEquation (fun _ => coupledRate G lam lam') P (Ici 0) := by
    obtain ⟨P, h0, h⟩ := exists_solution (r := fun _ => coupledRate G lam lam')
      (fun _ _ => continuous_const) (Pi.single (A₀, B₀) 1)
    exact ⟨P, h0, fun u _ Q => (h u (mem_univ _) Q).mono (subset_univ _)⟩
  have hr := isRateMatrix_coupledRate (G := G) hlam hlam'
  have hdist : IsDistribution (P 0) := by
    rw [hP0]
    exact ⟨fun Q => by
      rw [Pi.single_apply]
      split_ifs
      exacts [zero_le_one, le_rfl], by simp [Finset.sum_pi_single']⟩
  have hPt := isDistribution_of_solves_Ici hr hP hdist ht
  -- The marginals of the joint process are the two processes.
  have hmarg : ∀ (φ : Finset V × Finset V → Finset V) (l : ℝ) (p : ℝ → Finset V → ℝ)
      (C₀ : Finset V), φ (A₀, B₀) = C₀ →
      (∀ Q (g : Finset V → ℝ), ∑ Q', coupledRate G lam lam' Q Q' * (g (φ Q') - g (φ Q))
        = ∑ B, contactRate G l (φ Q) B * (g B - g (φ Q))) →
      SolvesMasterEquation (fun _ => contactRate G l) p (Ici 0) → p 0 = Pi.single C₀ 1 →
      ∀ g : Finset V → ℝ, ∑ A, p t A * g A = ∑ Q, P t Q * g (φ Q) := by
    intro φ l p C₀ hC hL hp hp0 g
    have hm := solvesMasterEquation_map φ hL hP
    have heq : p t = fun C => ∑ Q with φ Q = C, P t Q := by
      refine eq_of_solves (r := fun _ => contactRate G l) (τ := t)
        (p := p) (q := fun u C => ∑ Q with φ Q = C, P u Q) (fun _ _ => continuousOn_const)
        (fun u hu C => (hp u hu.1 C).mono Icc_subset_Ici_self)
        (fun u hu C => (hm u hu.1 C).mono Icc_subset_Ici_self) ?_ t ⟨ht, le_rfl⟩
      funext C
      rw [hp0, hP0, Finset.sum_pi_single' (A₀, B₀) (1 : ℝ), Pi.single_apply]
      simp [hC, eq_comm]
    rw [heq, ← sum_fiberwise_of_maps_to (g := φ) (t := univ) fun _ _ => Finset.mem_univ _]
    refine sum_congr rfl fun C _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun Q hQ => by rw [(mem_filter.1 hQ).2]
  rw [hmarg Prod.fst lam p A₀ rfl sum_coupledRate_fst hp hp0 f,
    hmarg Prod.snd lam' q B₀ rfl sum_coupledRate_snd hq hq0 f]
  -- The first set stays inside the second one.
  have hbad := expectation_le_exp hr hP hdist.nonneg (drift_not_subset hlam hle) ht
  have h0 : ∑ Q, P 0 Q * (if Q.1 ⊆ Q.2 then (0 : ℝ) else 1) = 0 := by
    refine sum_eq_zero fun Q _ => ?_
    rw [hP0, Pi.single_apply]
    split_ifs with h1 h2 <;> simp_all
  rw [h0, mul_zero] at hbad
  have hnn : ∀ Q ∈ (Finset.univ : Finset (Finset V × Finset V)),
      0 ≤ P t Q * (if Q.1 ⊆ Q.2 then (0 : ℝ) else 1) :=
      fun Q _ =>
    mul_nonneg (hPt.nonneg Q) (by split_ifs <;> norm_num)
  have hzero := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hbad (sum_nonneg hnn))
  refine sum_le_sum fun Q hQ => ?_
  by_cases h : Q.1 ⊆ Q.2
  · exact mul_le_mul_of_nonneg_left (hf h) (hPt.nonneg Q)
  · have := hzero Q hQ
    rw [ite_eq_right h, mul_one] at this
    rw [this, zero_mul, zero_mul]

end PhysicsMath.StatisticalMechanics.ContactProcess
