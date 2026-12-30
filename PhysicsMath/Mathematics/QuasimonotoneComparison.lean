module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A comparison principle for quasimonotone systems

Finitely many differentiable functions that start nonnegative stay nonnegative if the smallest
one, whenever it is negative, has a derivative bounded below by a multiple of its value. This
covers nonlinear cooperative systems with a Lipschitz right-hand side, for which the matrix of
the linearized system need not be continuous. Pure analysis; no physical assumption is used.

## Main results
- `nonneg_of_derivWithin_ge_at_min`: on an interval `[0, τ]`
- `nonneg_of_deriv_ge_at_min`: for all `t ≥ 0`

## References
- H. L. Smith, *Monotone Dynamical Systems* (1995)
-/

@[expose] public section

open Set Real Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A function that is positive before `t` and vanishes at `t` has a derivative `≤ 0` there. -/
private theorem deriv_nonpos_of_pos_before {f : ℝ → ℝ} {f' t : ℝ} (ht : 0 < t)
    (hf : HasDerivWithinAt f f' (Icc 0 t) t) (h0 : f t = 0) (hpos : ∀ s ∈ Ico 0 t, 0 < f s) :
    f' ≤ 0 := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hf.mono Ico_subset_Icc_self)
  have h2 : Ico 0 t \ {t} = Ico 0 t := by
    refine sdiff_singleton_eq_self fun h => ?_
    exact lt_irrefl t h.2
  rw [h2] at h1
  have : (𝓝[Ico 0 t] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht.ne]
    exact right_mem_Icc.mpr ht.le
  refine le_of_tendsto h1 (eventually_nhdsWithin_of_forall fun s hs => ?_)
  rw [slope_def_field, h0, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hpos s hs).le (sub_nonpos.mpr hs.2.le)

/-- **Comparison principle** on `[0, τ]`: if every smallest component with the value `-δ < 0` has
a derivative of at least `-L δ`, components that start nonnegative stay nonnegative. -/
theorem nonneg_of_derivWithin_ge_at_min {ι : Type*} [Finite ι] {q q' : ℝ → ι → ℝ} {L τ : ℝ}
    (hq : ∀ t ∈ Icc 0 τ, ∀ i, HasDerivWithinAt (fun s => q s i) (q' t i) (Icc 0 τ) t)
    (h : ∀ t ∈ Icc 0 τ, ∀ i δ, 0 < δ → q t i = -δ → (∀ j, -δ ≤ q t j) → -(L * δ) ≤ q' t i)
    (h0 : ∀ i, 0 ≤ q 0 i) : ∀ t ∈ Icc 0 τ, ∀ i, 0 ≤ q t i := by
  have main : ∀ ε > 0, ∀ t ∈ Icc 0 τ, ∀ i, 0 < q t i + ε * exp ((|L| + 1) * t) := by
    intro ε hε t ht i
    set C := |L| + 1 with hC
    set z : ℝ → ι → ℝ := fun t i => q t i + ε * exp (C * t) with hz
    have hzc : ∀ i, ContinuousOn (fun t => z t i) (Icc 0 τ) := fun i =>
      ContinuousOn.add (fun t ht => (hq t ht i).continuousWithinAt)
        (Continuous.continuousOn (by fun_prop))
    set S : Set ℝ := ⋃ i, Icc 0 τ ∩ (fun t => z t i) ⁻¹' Iic 0 with hS
    have hSc : IsClosed S := isClosed_iUnion_of_finite fun i =>
      (hzc i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    by_contra hcon
    have hne : S.Nonempty := ⟨t, mem_iUnion.mpr ⟨i, ht, not_lt.mp hcon⟩⟩
    have hSsub : S ⊆ Icc 0 τ := iUnion_subset fun i => inter_subset_left
    have hbdd : BddBelow S := ⟨0, fun t ht => (hSsub ht).1⟩
    set t₀ := sInf S with ht₀
    have hmem : t₀ ∈ S := hSc.csInf_mem hne hbdd
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    have htI : t₀ ∈ Icc 0 τ := hj.1
    have hzj : z t₀ j ≤ 0 := hj.2
    have htpos : 0 < t₀ := by
      refine htI.1.lt_of_ne fun h => ?_
      rw [← h] at hzj
      have : 0 < z 0 j := add_pos_of_nonneg_of_pos (h0 j) (mul_pos hε (exp_pos _))
      linarith
    have hbefore : ∀ k, ∀ s ∈ Ico 0 t₀, 0 < z s k := fun k s hs => by
      by_contra h
      have : s ∈ S := mem_iUnion.mpr ⟨k, ⟨hs.1, hs.2.le.trans htI.2⟩, not_lt.mp h⟩
      exact absurd (csInf_le hbdd this) (not_le.mpr hs.2)
    have hnonneg : ∀ k, 0 ≤ z t₀ k := fun k => by
      have hcl : closure (Ico 0 t₀) = Icc 0 t₀ := closure_Ico htpos.ne
      exact ContinuousWithinAt.closure_le (s := Ico 0 t₀) (f := fun _ => (0 : ℝ))
        (g := fun t => z t k) (x := t₀) (by rw [hcl]; exact right_mem_Icc.mpr htpos.le)
        continuousWithinAt_const
        ((hzc k t₀ htI).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right htI.2)))
        (fun s hs => (hbefore k s hs).le)
    have hzero : z t₀ j = 0 := le_antisymm hzj (hnonneg j)
    have hδ : 0 < ε * exp (C * t₀) := mul_pos hε (exp_pos _)
    have hqj : q t₀ j = -(ε * exp (C * t₀)) := eq_neg_of_add_eq_zero_left hzero
    have hge := h t₀ htI j _ hδ hqj fun k => neg_le_iff_add_nonneg.mpr (hnonneg k)
    have hsub : Icc 0 t₀ ⊆ Icc 0 τ := Icc_subset_Icc_right htI.2
    have hderiv : HasDerivWithinAt (fun t => z t j) (q' t₀ j + ε * (exp (C * t₀) * C))
        (Icc 0 t₀) t₀ := by
      refine ((hq t₀ htI j).mono hsub).add (HasDerivWithinAt.const_mul ε ?_)
      exact (by simpa using ((hasDerivAt_id t₀).const_mul C).exp :
        HasDerivAt (fun t => exp (C * t)) (exp (C * t₀) * C) t₀).hasDerivWithinAt
    have hle := deriv_nonpos_of_pos_before htpos hderiv hzero (hbefore j)
    have hL : L * (ε * exp (C * t₀)) < C * (ε * exp (C * t₀)) :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_abs_self L) (lt_add_one _)) hδ
    have hcomm : ε * (exp (C * t₀) * C) = C * (ε * exp (C * t₀)) := by ring
    linarith
  intro t ht i
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h1 := main (δ / exp ((|L| + 1) * t)) (div_pos hδ (exp_pos _)) t ht i
  rw [div_mul_cancel₀ _ (exp_pos _).ne'] at h1
  exact h1.le

/-- **Comparison principle** for all times. -/
theorem nonneg_of_deriv_ge_at_min {ι : Type*} [Finite ι] {q q' : ℝ → ι → ℝ} {L : ℝ}
    (hq : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => q s i) (q' t i) t)
    (h : ∀ t, 0 ≤ t → ∀ i δ, 0 < δ → q t i = -δ → (∀ j, -δ ≤ q t j) → -(L * δ) ≤ q' t i)
    (h0 : ∀ i, 0 ≤ q 0 i) : ∀ t, 0 ≤ t → ∀ i, 0 ≤ q t i := fun t ht =>
  nonneg_of_derivWithin_ge_at_min (τ := t) (fun s hs i => (hq s hs.1 i).hasDerivWithinAt)
    (fun s hs => h s hs.1) h0 t (right_mem_Icc.2 ht)

end PhysicsMath.Mathematics
