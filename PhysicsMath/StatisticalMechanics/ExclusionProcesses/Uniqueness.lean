module

public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.MatrixAnsatz

/-!
# The open asymmetric exclusion process has one stationary state

For `α, β > 0` every configuration can be reached from every other one, so the matrix solution of
`MatrixAnsatz.lean` is the only stationary distribution.

## Physical assumptions
Those of `MatrixAnsatz.lean`.

## Main results
- `isIrreducible_tasepRates`
- `MatrixAnsatz.eq_distribution`

## References
- B. Derrida, M. R. Evans, V. Hakim, V. Pasquier, *Exact solution of a 1D asymmetric exclusion
  model using a matrix formulation*, J. Phys. A **26**, 1493 (1993)
-/

@[expose] public section

open Finset
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.ExclusionProcesses

variable {n : ℕ} {α β : ℝ}

/-- One step of the process: a move with a positive rate. -/
private def Step (α β : ℝ) (a b : Fin (n + 1) → Bool) : Prop :=
  ∃ m : ChainMove n, chainMove m a = b ∧ 0 < tasepRate α β m a

/-- A particle jumps to a free site on its right. -/
private theorem step_jump (α β : ℝ) (a : Fin (n + 1) → Bool) (x : Fin n)
    (h1 : a x.castSucc = true) (h2 : a x.succ = false) :
    Step α β a (a ∘ Equiv.swap x.castSucc x.succ) := by
  refine ⟨.inl x, rfl, ?_⟩
  simp [tasepRate, occupation, h1, h2]

/-- A jump moves one unit of the weight `w` from a site to the next one. -/
private theorem sum_swap (w : Fin (n + 1) → ℕ) (a : Fin (n + 1) → Bool) (x : Fin n)
    (h1 : a x.castSucc = true) (h2 : a x.succ = false) :
    (∑ i, if (a ∘ Equiv.swap x.castSucc x.succ) i then w i else 0) + w x.castSucc
      = (∑ i, if a i then w i else 0) + w x.succ := by
  have hne : x.castSucc ≠ x.succ := Fin.castSucc_lt_succ.ne
  have hmem : x.succ ∈ univ.erase x.castSucc := mem_erase.2 ⟨hne.symm, mem_univ _⟩
  rw [← add_sum_erase univ _ (mem_univ x.castSucc), ← add_sum_erase _ _ hmem,
    ← add_sum_erase univ (fun i => if a i then w i else 0) (mem_univ x.castSucc),
    ← add_sum_erase _ (fun i => if a i then w i else 0) hmem]
  have hrest : ∑ i ∈ (univ.erase x.castSucc).erase x.succ,
      (if (a ∘ Equiv.swap x.castSucc x.succ) i then w i else 0)
        = ∑ i ∈ (univ.erase x.castSucc).erase x.succ, (if a i then w i else 0) :=
    sum_congr rfl fun i hi => by
      rw [mem_erase, mem_erase] at hi
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi.2.1 hi.1]
  rw [hrest]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h1, h2,
    Bool.false_eq_true, ite_true, ite_false]
  omega

/-- Removing a particle removes its weight. -/
private theorem sum_update (w : Fin (n + 1) → ℕ) (a : Fin (n + 1) → Bool) (j : Fin (n + 1))
    (h : a j = true) :
    (∑ i, if Function.update a j false i then w i else 0) + w j
      = ∑ i, if a i then w i else 0 := by
  rw [← add_sum_erase univ _ (mem_univ j),
    ← add_sum_erase univ (fun i => if a i then w i else 0) (mem_univ j)]
  have hrest : ∑ i ∈ univ.erase j, (if Function.update a j false i then w i else 0)
      = ∑ i ∈ univ.erase j, (if a i then w i else 0) :=
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [hrest]
  simp only [Function.update_self, h, Bool.false_eq_true, ite_true, ite_false]
  omega

/-- Every configuration can be emptied: the rightmost particle moves on or leaves. -/
private theorem reach_empty (hβ : 0 < β) (α : ℝ) (a : Fin (n + 1) → Bool) :
    Relation.ReflTransGen (Step α β) a (fun _ => false) := by
  induction hk : ∑ i, (if a i then n + 1 - (i : ℕ) else 0) using Nat.strong_induction_on
    generalizing a with
  | _ k ih =>
    by_cases h0 : a = fun _ => false
    · rw [h0]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    replace hi : a i = true := by simpa using hi
    -- the rightmost particle
    obtain ⟨j, hj, hmax⟩ := exists_max_image (univ.filter fun i => a i = true) id
      ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    rw [mem_filter] at hj
    rcases eq_or_ne j (Fin.last n) with hl | hl
    · have haj : a (Fin.last n) = true := hl ▸ hj.2
      have hstep : Step α β a (Function.update a (Fin.last n) false) := by
        refine ⟨.inr true, ?_, ?_⟩
        · simp only [chainMove, Sum.elim_inr, endSite, ite_true, haj, Bool.not_true]
        · simpa [tasepRate, occupation, haj] using hβ
      refine .head hstep (ih _ ?_ _ rfl)
      have h := sum_update (fun i => n + 1 - (i : ℕ)) a (Fin.last n) haj
      simp only [Fin.val_last] at h
      simp only [← hk]
      omega
    · obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.2 hl
      have hfree : a x.succ = false := by
        rw [← Bool.not_eq_true]
        intro h
        exact absurd (hmax x.succ (mem_filter.2 ⟨mem_univ _, h⟩))
          (not_le.2 Fin.castSucc_lt_succ)
      refine .head (step_jump α β a x hj.2 hfree) (ih _ ?_ _ rfl)
      have h := sum_swap (fun i => n + 1 - (i : ℕ)) a x hj.2 hfree
      simp only [Fin.val_castSucc, Fin.val_succ] at h
      have := x.isLt
      simp only [← hk]
      omega

/-- Every configuration can be filled from the empty one: before the leftmost particle got to its
site it was to its left, or outside. -/
private theorem reach_of_empty (hα : 0 < α) (β : ℝ) (a : Fin (n + 1) → Bool) :
    Relation.ReflTransGen (Step α β) (fun _ => false) a := by
  induction hk : ∑ i, (if a i then (i : ℕ) + 1 else 0) using Nat.strong_induction_on generalizing
    a with
  | _ k ih =>
    by_cases h0 : a = fun _ => false
    · rw [h0]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    replace hi : a i = true := by simpa using hi
    -- the leftmost particle
    obtain ⟨j, hj, hmin⟩ := exists_min_image (univ.filter fun i => a i = true) id
      ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    rw [mem_filter] at hj
    rcases Fin.eq_zero_or_eq_succ j with hz | ⟨x, rfl⟩
    · have haj : a 0 = true := hz ▸ hj.2
      have hstep : Step α β (Function.update a 0 false) a := by
        refine ⟨.inr false, ?_, ?_⟩
        · simp only [chainMove, Sum.elim_inr, endSite, Bool.false_eq_true, ite_false,
            Function.update_self, Bool.not_false, Function.update_idem]
          rw [← haj, Function.update_eq_self]
        · simpa [tasepRate, occupation] using hα
      refine .tail (ih _ ?_ _ rfl) hstep
      have h := sum_update (fun i => (i : ℕ) + 1) a 0 haj
      simp only [Fin.val_zero] at h
      simp only [← hk]
      omega
    · have hfree : a x.castSucc = false := by
        rw [← Bool.not_eq_true]
        intro h
        exact absurd (hmin x.castSucc (mem_filter.2 ⟨mem_univ _, h⟩))
          (not_le.2 Fin.castSucc_lt_succ)
      set b := a ∘ Equiv.swap x.castSucc x.succ with hb
      have hb1 : b x.castSucc = true := by
        rw [hb, Function.comp_apply, Equiv.swap_apply_left]
        exact hj.2
      have hb2 : b x.succ = false := by
        rw [hb, Function.comp_apply, Equiv.swap_apply_right]
        exact hfree
      have hback : b ∘ Equiv.swap x.castSucc x.succ = a := funext fun i => by
        simp only [hb, Function.comp_apply, Equiv.swap_apply_self]
      have hstep := step_jump α β b x hb1 hb2
      rw [hback] at hstep
      refine .tail (ih _ ?_ _ rfl) hstep
      have h := sum_swap (fun i => (i : ℕ) + 1) b x hb1 hb2
      rw [hback] at h
      simp only [Fin.val_castSucc, Fin.val_succ] at h
      simp only [← hk]
      omega

/-- **The process with open ends is irreducible** for `α, β > 0`. -/
theorem isIrreducible_tasepRates (hα : 0 < α) (hβ : 0 < β) :
    IsIrreducible (tasepRates (n := n) α β) :=
  isIrreducible_of_moves (tasepRate_nonneg hα.le hβ.le) fun η η' =>
    (reach_empty hβ α η).trans (reach_of_empty hα β η')

/-- **The matrix solution is the only stationary state.** -/
theorem MatrixAnsatz.eq_distribution {M : Type*} [AddCommGroup M] [Module ℝ M]
    (A : MatrixAnsatz α β M) (hα : 0 < α) (hβ : 0 < β) {p : (Fin (n + 1) → Bool) → ℝ}
    (hp : IsDistribution p) (hstat : IsStationaryDistribution (tasepRates α β) p) :
    p = A.distribution n := by
  have hr := isRateMatrix_tasepRates (n := n) hα.le hβ.le
  have hirr := isIrreducible_tasepRates (n := n) hα hβ
  rw [eq_stationaryDistribution hr hirr hp hstat, eq_stationaryDistribution hr hirr
    (A.isDistribution_distribution hα hβ n) (A.isStationary_distribution hα.ne' hβ.ne' n)]

end PhysicsMath.StatisticalMechanics.ExclusionProcesses
