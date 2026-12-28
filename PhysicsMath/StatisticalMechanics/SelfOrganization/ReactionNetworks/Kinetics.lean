module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import PhysicsMath.Mathematics.PositiveInvariance
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.Postulates

/-!
# What the law of mass action implies for every network

## Physical assumptions
The law of mass action (`Postulates.lean`).

## Main results
- `Network.ObeysMassAction.nonneg`, `.pos`: concentrations that start nonnegative stay
  nonnegative, and positive ones stay positive
- `Network.ObeysMassAction.sub_mem_stoichiometricSubspace`: the concentrations stay in the
  **stoichiometric class** of the initial ones
- `Network.ObeysMassAction.conservation_law`: every linear combination that no reaction changes is
  constant
-/

@[expose] public section

open Set

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {σ ρ : Type*} [Fintype σ] [Fintype ρ]

namespace Network

variable (N : Network σ ρ)

theorem contDiff_massActionField : ContDiff ℝ 1 N.massActionField := by
  refine contDiff_pi.mpr fun s => ContDiff.sum fun r _ => ?_
  refine ContDiff.mul (contDiff_const.mul (contDiff_prod fun u _ => ?_)) contDiff_const
  exact (contDiff_pi.mp contDiff_id u).pow _

omit [Fintype ρ] in
theorem massActionRate_nonneg {c : σ → ℝ} (hc : ∀ s, 0 ≤ c s) (r : ρ) :
    0 ≤ N.massActionRate c r :=
  mul_nonneg (N.rate_pos r).le (Finset.prod_nonneg fun s _ => pow_nonneg (hc s) _)

omit [Fintype ρ] in
theorem massActionRate_pos {c : σ → ℝ} {r : ρ} (hc : ∀ s, N.reactant r s ≠ 0 → 0 < c s) :
    0 < N.massActionRate c r := by
  refine mul_pos (N.rate_pos r) (Finset.prod_pos fun s _ => ?_)
  by_cases h : N.reactant r s = 0
  · rw [h, pow_zero]
    exact one_pos
  · exact pow_pos (hc s h) _

omit [Fintype ρ] in
theorem massActionRate_eq_zero {c : σ → ℝ} {r : ρ} {s : σ} (hs : c s = 0)
    (hr : N.reactant r s ≠ 0) : N.massActionRate c r = 0 := by
  rw [massActionRate, Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hs, zero_pow hr]), mul_zero]

/-- A species that is absent cannot be consumed. -/
theorem isQuasipositive_massActionField : IsQuasipositive N.massActionField := by
  intro c hc s hs
  refine Finset.sum_nonneg fun r _ => ?_
  by_cases h : N.reactant r s = 0
  · refine mul_nonneg (N.massActionRate_nonneg hc r) ?_
    rw [reactionVector, h, Nat.cast_zero, sub_zero]
    exact Nat.cast_nonneg _
  · rw [N.massActionRate_eq_zero hs h, zero_mul]

theorem massActionField_mem_stoichiometricSubspace (c : σ → ℝ) :
    N.massActionField c ∈ N.stoichiometricSubspace := by
  have h : N.massActionField c = ∑ r, N.massActionRate c r • N.reactionVector r := by
    funext s
    rw [Finset.sum_apply]
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self r))

namespace ObeysMassAction

variable {N} {c : ℝ → σ → ℝ}

theorem continuousOn (hc : N.ObeysMassAction c) : ContinuousOn c (Ici 0) := fun t ht =>
  (hc t ht).continuousWithinAt

/-- **Concentrations that start nonnegative stay nonnegative.** -/
theorem nonneg (hc : N.ObeysMassAction c) (h0 : ∀ s, 0 ≤ c 0 s) {t : ℝ} (ht : 0 ≤ t) (s : σ) :
    0 ≤ c t s :=
  nonneg_of_quasipositive N.contDiff_massActionField.locallyLipschitz
    N.isQuasipositive_massActionField hc h0 ht s

/-- **A species that is present stays present.** -/
theorem pos (hc : N.ObeysMassAction c) (h0 : ∀ s, 0 ≤ c 0 s) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀)
    (ht : t₀ ≤ t) {s : σ} (hs : 0 < c t₀ s) : 0 < c t s :=
  pos_of_quasipositive N.contDiff_massActionField.locallyLipschitz
    N.isQuasipositive_massActionField hc h0 ht₀ ht hs

private theorem eq_of_linear (hc : N.ObeysMassAction c) (f : (σ → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ x, f (N.massActionField x) = 0) {t : ℝ} (ht : 0 ≤ t) : f (c t) = f (c 0) := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u => f (c u)) 0 (Ici 0) s := fun s hs => by
    have h := f.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s (hc s hs)
    exact h.congr_deriv (hf (c s))
  exact constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩

/-- **The concentrations stay in the stoichiometric class** of the initial ones. -/
theorem sub_mem_stoichiometricSubspace (hc : N.ObeysMassAction c) {t : ℝ} (ht : 0 ≤ t) :
    c t - c 0 ∈ N.stoichiometricSubspace := by
  by_contra h
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine hf ?_
  have h0 : ∀ x ∈ N.stoichiometricSubspace, f x = 0 := fun x hx =>
    (Submodule.mem_bot ℝ).mp (hmap ▸ Submodule.mem_map_of_mem hx)
  rw [map_sub, sub_eq_zero]
  exact eq_of_linear hc f (fun x => h0 _ (N.massActionField_mem_stoichiometricSubspace x)) ht

/-- **Conservation laws**: a weighted sum of the concentrations that no reaction changes is
constant. -/
theorem conservation_law (hc : N.ObeysMassAction c) {w : σ → ℝ}
    (hw : ∀ r, ∑ s, w s * N.reactionVector r s = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∑ s, w s * c t s = ∑ s, w s * c 0 s := by
  set f : (σ → ℝ) →ₗ[ℝ] ℝ := ∑ s, w s • LinearMap.proj s with hf
  have hfx : ∀ x, f x = ∑ s, w s * x s := fun x => by simp [hf]
  rw [← hfx, ← hfx]
  refine eq_of_linear hc f (fun x => ?_) ht
  simp only [hfx, massActionField, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  simp only [mul_left_comm (w _), ← Finset.mul_sum, hw r, mul_zero]

end ObeysMassAction

end Network

end PhysicsMath.StatisticalMechanics.SelfOrganization
