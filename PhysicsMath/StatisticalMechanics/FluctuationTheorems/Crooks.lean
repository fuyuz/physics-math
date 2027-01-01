module

public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Jarzynski
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.RelativeEntropy

/-!
# Crooks' theorem

The *reverse process* runs the protocol backwards. It starts in the equilibrium of the final energy
`E N`. Its jumps use the matrices in the reverse order, `M ∘ Fin.rev`, and the order of the two
parts of a step is exchanged: first the jump, then the change of the energy function. Its
trajectory corresponding to `x` is `x ∘ Fin.rev`.

## Physical assumptions
- Markov property, `StartsInEquilibrium` for both processes, and `IsDetailedBalance` in every step.

## Main definitions
- `reverseWork`: the work in the reverse process

## Main results
- `reverseWork_comp_rev`: the reverse trajectory has the opposite work
- `crooks`: `P_F (x) = exp (β (W x - ΔF)) P_R (x ∘ rev)`, with no positivity assumption
- `prob_work_eq`: `P_F (W = w) = exp (β (w - ΔF)) P_R (W = -w)`
- `relEntropy_pathProb_reverse`: `D (P_F ‖ reversed P_R) = β (⟨W⟩ - ΔF)`

## References
- G. E. Crooks, *Entropy production fluctuation theorem and the nonequilibrium work relation for
  free energy differences*, Phys. Rev. E **60**, 2721 (1999)
- R. Kawai, J. M. R. Parrondo, C. Van den Broeck, *Dissipation: The phase-space perspective*, Phys.
  Rev. Lett. **98**, 080602 (2007)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.FluctuationTheorems

open Canonical

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- The work along the trajectory `y` of the reverse process. In its step `k + 1` the jump
`y k → y (k+1)` is followed by the change of the energy function at the microstate `y (k+1)`. -/
def reverseWork (E : Fin (N + 1) → ι → ℝ) (y : Fin (N + 1) → ι) : ℝ :=
  ∑ k : Fin N, (E k.rev.castSucc (y k.succ) - E k.rev.succ (y k.succ))

omit [Fintype ι] in
/-- The reverse trajectory has the opposite work. -/
theorem reverseWork_comp_rev (E : Fin (N + 1) → ι → ℝ) (x : Fin (N + 1) → ι) :
    reverseWork E (x ∘ Fin.rev) = -work E x := by
  rw [reverseWork, work, ← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, Function.comp_apply, Fin.rev_succ]
  ring

/-- Reversal of time on trajectories. -/
def reverseTrajectory (ι : Type*) (N : ℕ) : (Fin (N + 1) → ι) ≃ (Fin (N + 1) → ι) :=
  Fin.revPerm.arrowCongr (Equiv.refl ι)

omit [Fintype ι] in
@[simp]
theorem reverseTrajectory_apply (x : Fin (N + 1) → ι) : reverseTrajectory ι N x = x ∘ Fin.rev := by
  funext k
  simp [reverseTrajectory, Equiv.arrowCongr_apply]

variable [Nonempty ι] {E : Fin (N + 1) → ι → ℝ} {β : ℝ} {M : Fin N → ι → ι → ℝ} {p q : ι → ℝ}

/-- **Crooks' theorem** for a single trajectory: the probability of `x` is `exp (β (W - ΔF))` times
the probability of the reversed trajectory in the reverse process. -/
theorem crooks (h₀ : StartsInEquilibrium (E 0) β p)
    (h₁ : StartsInEquilibrium (E (Fin.last N)) β q)
    (hM : ∀ k, IsDetailedBalance (E k.succ) β (M k)) (x : Fin (N + 1) → ι) :
    pathProb p M x
      = exp (β * (work E x - freeEnergyDiff E β))
        * pathProb q (fun k => M k.rev) (x ∘ Fin.rev) := by
  have hjump : ∀ k : Fin N, M k (x k.succ) (x k.castSucc)
      = M k (x k.castSucc) (x k.succ)
        * exp (β * (E k.succ (x k.succ) - E k.succ (x k.castSucc))) := by
    intro k
    have h := hM k (x k.castSucc) (x k.succ)
    have hZ := (partitionFunction_pos (E k.succ) β).ne'
    simp only [canonical, div_mul_eq_mul_div, div_left_inj₀ hZ] at h
    refine mul_left_cancel₀ (exp_ne_zero (-β * E k.succ (x k.succ))) ?_
    rw [← h]
    have : exp (-β * E k.succ (x k.succ))
        * exp (β * (E k.succ (x k.succ) - E k.succ (x k.castSucc)))
        = exp (-β * E k.succ (x k.castSucc)) := by
      rw [← exp_add]; congr 1; ring
    rw [← this]; ring
  have hprod : ∏ k : Fin N, M k.rev ((x ∘ Fin.rev) k.castSucc) ((x ∘ Fin.rev) k.succ)
      = (∏ k, M k (x k.castSucc) (x k.succ)) * exp (β * heat E x) := by
    rw [heat, Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib, ← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, Function.comp_apply, Fin.rev_castSucc,
      Fin.rev_succ]
    exact hjump k
  have hF : exp (β * freeEnergyDiff E β)
      = partitionFunction (E 0) β / partitionFunction (E (Fin.last N)) β := by
    have h := exp_neg_mul_freeEnergyDiff E β
    rw [neg_mul, exp_neg, inv_eq_iff_eq_inv, inv_div] at h
    exact h
  have hexp : exp (β * (work E x - freeEnergyDiff E β))
        * exp (-β * E (Fin.last N) (x (Fin.last N))) * exp (β * heat E x)
      = exp (-β * E 0 (x 0)) * (exp (β * freeEnergyDiff E β))⁻¹ := by
    rw [← exp_neg, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    linear_combination β * work_add_heat E x
  have hZ₀ := (partitionFunction_pos (E 0) β).ne'
  have hZ₁ := (partitionFunction_pos (E (Fin.last N)) β).ne'
  have hfirst : (x ∘ Fin.rev) 0 = x (Fin.last N) := by simp
  rw [pathProb, pathProb, hprod, hfirst, h₀, h₁]
  simp only [canonical]
  rw [hF, inv_div] at hexp
  field_simp at hexp ⊢
  linear_combination -(∏ k, M k (x k.castSucc) (x k.succ)) * hexp

/-- **Crooks' theorem** for the distributions of the work:
`P_F (W = w) = exp (β (w - ΔF)) P_R (W = -w)`. -/
theorem prob_work_eq (h₀ : StartsInEquilibrium (E 0) β p)
    (h₁ : StartsInEquilibrium (E (Fin.last N)) β q)
    (hM : ∀ k, IsDetailedBalance (E k.succ) β (M k)) (w : ℝ) :
    prob (pathProb p M) (fun x => work E x = w)
      = exp (β * (w - freeEnergyDiff E β))
        * prob (pathProb q fun k => M k.rev) (fun y => reverseWork E y = -w) := by
  simp only [prob, Finset.sum_filter, Finset.mul_sum]
  rw [← (reverseTrajectory ι N).sum_comp
    fun y => exp (β * (w - freeEnergyDiff E β))
      * if reverseWork E y = -w then pathProb q (fun k => M k.rev) y else 0]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [reverseTrajectory_apply, reverseWork_comp_rev, neg_inj]
  split_ifs with hw
  · rw [crooks h₀ h₁ hM x, hw]
  · rw [mul_zero]

/-- The mean dissipated work is the relative entropy between the forward process and the reversed
reverse process: `D (P_F ‖ P_R ∘ rev) = β (⟨W⟩ - ΔF)`. The two distributions vanish on the same
trajectories by `crooks`, so no positivity assumption is needed. -/
theorem relEntropy_pathProb_reverse (h₀ : StartsInEquilibrium (E 0) β p)
    (h₁ : StartsInEquilibrium (E (Fin.last N)) β q)
    (hstoch : ∀ k, IsTransitionMatrix (M k)) (hM : ∀ k, IsDetailedBalance (E k.succ) β (M k)) :
    relEntropy (pathProb p M) (fun x => pathProb q (fun k => M k.rev) (x ∘ Fin.rev))
      = β * (expect (pathProb p M) (work E) - freeEnergyDiff E β) := by
  have hterm : ∀ x, pathProb p M x
        * log (pathProb p M x / pathProb q (fun k => M k.rev) (x ∘ Fin.rev))
      = β * (pathProb p M x * work E x) - β * freeEnergyDiff E β * pathProb p M x := by
    intro x
    rcases eq_or_ne (pathProb p M x) 0 with hx | hx
    · simp [hx]
    have h := crooks h₀ h₁ hM x
    have hr : pathProb q (fun k => M k.rev) (x ∘ Fin.rev) ≠ 0 := fun hr => by
      rw [hr, mul_zero] at h; exact hx h
    have hdiv : pathProb p M x / pathProb q (fun k => M k.rev) (x ∘ Fin.rev)
        = exp (β * (work E x - freeEnergyDiff E β)) := (div_eq_iff hr).mpr h
    rw [hdiv, log_exp]
    ring
  have hsum : ∑ x, pathProb p M x = 1 := by
    rw [sum_pathProb hstoch, h₀, sum_canonical]
  simp only [relEntropy, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, expect]
  ring

end PhysicsMath.StatisticalMechanics.FluctuationTheorems
