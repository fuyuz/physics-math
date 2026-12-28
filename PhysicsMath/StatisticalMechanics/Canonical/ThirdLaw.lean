module

public import PhysicsMath.StatisticalMechanics.Canonical.Distribution

/-!
# The third law for finite systems

As `β → ∞`, that is `T → 0` from above, the canonical distribution becomes uniform on the states of
lowest energy, and its entropy tends to `log g`, where `g` is their number. So the entropy at zero
temperature is zero exactly for a nondegenerate ground state.

This concerns a fixed finite system. The limit of a large system, taken before `T → 0`, is not
covered.

## Main results
- `tendsto_canonical_atTop`
- `tendsto_entropy_canonical_atTop`: `S → log g`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §23
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Canonical

variable {ι : Type*} [Fintype ι]

/-- The microstates of lowest energy. -/
noncomputable def groundStates (E : ι → ℝ) : Finset ι := by
  classical exact Finset.univ.filter fun i => ∀ j, E i ≤ E j

/-- A microstate is a ground state if no microstate has a lower energy. -/
theorem mem_groundStates {E : ι → ℝ} {i : ι} : i ∈ groundStates E ↔ ∀ j, E i ≤ E j := by
  classical simp [groundStates]

variable [Nonempty ι]

/-- There is a ground state. -/
theorem groundStates_nonempty (E : ι → ℝ) : (groundStates E).Nonempty := by
  obtain ⟨i, hi⟩ := Finite.exists_min E
  exact ⟨i, mem_groundStates.mpr hi⟩

open scoped Classical in
/-- As `β → ∞` the canonical distribution becomes uniform on the ground states. -/
theorem tendsto_canonical_atTop (E : ι → ℝ) (i : ι) :
    Tendsto (fun β => canonical E β i) atTop
      (𝓝 (if i ∈ groundStates E then ((groundStates E).card : ℝ)⁻¹ else 0)) := by
  obtain ⟨k, hk⟩ := groundStates_nonempty E
  rw [mem_groundStates] at hk
  -- Boltzmann factors measured from the lowest energy.
  have hfac : ∀ j, Tendsto (fun β => exp (-β * (E j - E k))) atTop
      (𝓝 (if j ∈ groundStates E then 1 else 0)) := by
    intro j
    split_ifs with hj
    · have h : E j - E k = 0 := sub_eq_zero.mpr (le_antisymm (mem_groundStates.mp hj k) (hk j))
      simp [h]
    · have h : 0 < E j - E k := by
        refine sub_pos.mpr (lt_of_le_of_ne (hk j) fun he => hj ?_)
        exact mem_groundStates.mpr fun l => he ▸ hk l
      exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const h)
  have hsum : Tendsto (fun β => ∑ j, exp (-β * (E j - E k))) atTop
      (𝓝 ((groundStates E).card : ℝ)) := by
    have h := tendsto_finsetSum Finset.univ fun j _ => hfac j
    simpa only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      using h
  have hcard : ((groundStates E).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (groundStates_nonempty E))
  have heq : (fun β => canonical E β i)
      = fun β => exp (-β * (E i - E k)) / ∑ j, exp (-β * (E j - E k)) := by
    funext β
    have h : ∀ j, exp (-β * (E j - E k)) = exp (-β * E j) * exp (β * E k) := fun j => by
      rw [← exp_add]; ring_nf
    simp only [h, ← Finset.sum_mul]
    rw [mul_div_mul_right _ _ (exp_ne_zero _), canonical, partitionFunction]
  have hlim := (hfac i).div hsum hcard
  rw [heq]
  refine hlim.congr' (Eventually.of_forall fun _ => rfl) |>.trans (le_of_eq ?_)
  split_ifs <;> simp

/-- **Third law** for a finite system: as `β → ∞` the entropy tends to `log g`, where `g` is the
number of ground states. -/
theorem tendsto_entropy_canonical_atTop (E : ι → ℝ) :
    Tendsto (fun β => entropy (canonical E β)) atTop (𝓝 (log (groundStates E).card)) := by
  classical
  have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    (continuous_negMulLog.tendsto _).comp (tendsto_canonical_atTop E i)
  have hcard : ((groundStates E).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (groundStates_nonempty E))
  have e : ∑ i, negMulLog (if i ∈ groundStates E then ((groundStates E).card : ℝ)⁻¹ else 0)
      = log (groundStates E).card := by
    simp only [apply_ite negMulLog, negMulLog_zero, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    rw [negMulLog, log_inv, neg_mul_neg, mul_inv_cancel_left₀ hcard]
  rw [e] at h
  exact h

end PhysicsMath.StatisticalMechanics.Canonical
