module

public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.Kinetics

/-!
# Mass action with a positive conservation law has solutions for all times

If a reaction network conserves a quantity `∑ w s c s` with all `w s > 0`, the concentrations that
start nonnegative stay bounded, so the equations of mass action have a solution for all `t ≥ 0`.

## Physical assumptions
The law of mass action (`SelfOrganization/ReactionNetworks/Postulates.lean`).

## Main results
- `exists_obeysMassAction_of_conservationLaw`
-/

@[expose] public section

open Set

namespace PhysicsMath.StatisticalMechanics.EnzymeKinetics

open SelfOrganization Mathematics

variable {σ ρ : Type*} [Fintype σ] [Fintype ρ]

/-- **Solutions for all times** from every nonnegative start, for a network with a positive
conservation law. -/
theorem exists_obeysMassAction_of_conservationLaw (N : Network σ ρ) {w : σ → ℝ}
    (hw : ∀ s, 0 < w s) (hcons : ∀ r, ∑ s, w s * N.reactionVector r s = 0) {c₀ : σ → ℝ}
    (h0 : ∀ s, 0 ≤ c₀ s) : ∃ c : ℝ → σ → ℝ, c 0 = c₀ ∧ N.ObeysMassAction c := by
  set W := ∑ s, w s * c₀ s with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun s _ => mul_nonneg (hw s).le (h0 s)
  -- a bound for all concentrations
  set M := ∑ s, W / w s with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun s _ => div_nonneg hW0 (hw s).le
  set F : (σ → ℝ) → σ → ℝ := fun x => N.massActionField (boxClip M x) with hF
  obtain ⟨L, hL⟩ := exists_lipschitzWith_comp_boxClip
    N.contDiff_massActionField.locallyLipschitz hM0
  obtain ⟨y, hy0, hy⟩ := exists_hasDerivAt_of_lipschitzWith hL c₀
  have hqp : IsQuasipositive F := N.isQuasipositive_massActionField.comp_boxClip hM0
  have hy' : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (F (y t)) (Ici 0) t :=
    fun t _ => (hy t).hasDerivWithinAt
  have hnn : ∀ t, 0 ≤ t → ∀ s, 0 ≤ y t s := fun t ht s =>
    nonneg_of_quasipositive hL.locallyLipschitz hqp hy' (by rwa [hy0]) ht s
  have horth : ∀ x, ∑ s, w s * F x s = 0 := fun x => by
    simp only [hF, Network.massActionField, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have e : ∀ s, w s * (N.massActionRate (boxClip M x) r * N.reactionVector r s)
        = N.massActionRate (boxClip M x) r * (w s * N.reactionVector r s) := fun s => by ring
    rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum, hcons r, mul_zero]
  have hconst : ∀ t, 0 ≤ t → ∑ s, w s * y t s = W := by
    intro t ht
    have hd : ∀ u, HasDerivAt (fun u => ∑ s, w s * y u s) 0 u := fun u => by
      rw [← horth (y u)]
      exact HasDerivAt.fun_sum fun s _ => (hasDerivAt_pi.1 (hy u) s).const_mul (w s)
    have h := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv) t 0
    rw [h, hy0]
  have hle : ∀ t, 0 ≤ t → ∀ s, y t s ≤ M := by
    intro t ht s
    have h1 : w s * y t s ≤ W := by
      rw [← hconst t ht]
      exact Finset.single_le_sum (f := fun s => w s * y t s)
        (fun i _ => mul_nonneg (hw i).le (hnn t ht i)) (Finset.mem_univ s)
    refine le_trans ?_ (Finset.single_le_sum (f := fun s => W / w s)
      (fun i _ => div_nonneg hW0 (hw i).le) (Finset.mem_univ s))
    rwa [le_div_iff₀' (hw s)]
  refine ⟨y, hy0, fun t ht => (hy' t ht).congr_deriv ?_⟩
  simp only [hF, boxClip_eq_self (hnn t ht) (hle t ht)]

end PhysicsMath.StatisticalMechanics.EnzymeKinetics
