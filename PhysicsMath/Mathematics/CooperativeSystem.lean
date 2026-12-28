module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Positivity of cooperative linear systems

A solution of `q' = K(t) q` on `[0, τ]` with a continuous matrix whose off-diagonal entries are
nonnegative stays nonnegative, and stays positive, if it starts so. Pure analysis; no physical
assumption is used.

## Main results
- `nonneg_of_cooperative`, `pos_of_cooperative`

## References
- H. L. Smith, *Monotone Dynamical Systems* (1995), Ch. 4
-/

@[expose] public section

open Set Real Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] {K : ℝ → ι → ι → ℝ} {q : ℝ → ι → ℝ} {τ : ℝ}

private theorem exists_row_bound (hK : ∀ i j, ContinuousOn (fun t => K t i j) (Icc 0 τ)) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 τ, ∀ i, ∑ j, |K t i j| < C := by
  have h : ContinuousOn (fun t => ∑ i, ∑ j, |K t i j|) (Icc 0 τ) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => (hK i j).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn h).bddAbove
  refine ⟨C + 1, fun t ht i => ?_⟩
  have h1 : ∑ i, ∑ j, |K t i j| ≤ C := hC (mem_image_of_mem _ ht)
  have h2 : ∑ j, |K t i j| ≤ ∑ i, ∑ j, |K t i j| :=
    Finset.single_le_sum (f := fun i => ∑ j, |K t i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  linarith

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

/-- **A cooperative linear system preserves nonnegativity.** -/
theorem nonneg_of_cooperative (hK : ∀ i j, ContinuousOn (fun t => K t i j) (Icc 0 τ))
    (hoff : ∀ t ∈ Icc 0 τ, ∀ i j, i ≠ j → 0 ≤ K t i j)
    (hq : ∀ t ∈ Icc 0 τ, ∀ i,
      HasDerivWithinAt (fun s => q s i) (∑ j, K t i j * q t j) (Icc 0 τ) t)
    (h0 : ∀ i, 0 ≤ q 0 i) : ∀ t ∈ Icc 0 τ, ∀ i, 0 ≤ q t i := by
  classical
  obtain ⟨C, hC⟩ := exists_row_bound hK
  have main : ∀ ε > 0, ∀ t ∈ Icc 0 τ, ∀ i, 0 < q t i + ε * exp (C * t) := by
    intro ε hε
    set z : ℝ → ι → ℝ := fun t i => q t i + ε * exp (C * t) with hz
    have hzc : ∀ i, ContinuousOn (fun t => z t i) (Icc 0 τ) := fun i =>
      ContinuousOn.add (fun t ht => (hq t ht i).continuousWithinAt)
        (Continuous.continuousOn (by fun_prop))
    set S : Set ℝ := ⋃ i, Icc 0 τ ∩ (fun t => z t i) ⁻¹' Iic 0 with hS
    have hSc : IsClosed S := isClosed_iUnion_of_finite fun i =>
      (hzc i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    suffices S = ∅ by
      intro t ht i
      by_contra h
      have hmem : t ∈ S := mem_iUnion.mpr ⟨i, ht, not_lt.mp h⟩
      rw [this] at hmem
      exact hmem
    by_contra hne
    have hne' : S.Nonempty := ne_empty_iff_nonempty.mp hne
    have hSsub : S ⊆ Icc 0 τ := iUnion_subset fun i => inter_subset_left
    have hbdd : BddBelow S := ⟨0, fun t ht => (hSsub ht).1⟩
    set t₀ := sInf S with ht₀
    have hmem : t₀ ∈ S := hSc.csInf_mem hne' hbdd
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    have htI : t₀ ∈ Icc 0 τ := hi.1
    have hzi : z t₀ i ≤ 0 := hi.2
    have htpos : 0 < t₀ := by
      refine htI.1.lt_of_ne fun h => ?_
      rw [← h] at hzi
      have : 0 < z 0 i := add_pos_of_nonneg_of_pos (h0 i) (mul_pos hε (exp_pos _))
      linarith
    have hbefore : ∀ j, ∀ s ∈ Ico 0 t₀, 0 < z s j := fun j s hs => by
      by_contra h
      have : s ∈ S := mem_iUnion.mpr ⟨j, ⟨hs.1, hs.2.le.trans htI.2⟩, not_lt.mp h⟩
      exact absurd (csInf_le hbdd this) (not_le.mpr hs.2)
    have hsub : Icc 0 t₀ ⊆ Icc 0 τ := Icc_subset_Icc_right htI.2
    have hnonneg : ∀ j, 0 ≤ z t₀ j := fun j => by
      have hcl : closure (Ico 0 t₀) = Icc 0 t₀ := closure_Ico htpos.ne
      have h := ContinuousWithinAt.closure_le (s := Ico 0 t₀) (f := fun _ => (0 : ℝ))
        (g := fun t => z t j) (x := t₀) (by rw [hcl]; exact right_mem_Icc.mpr htpos.le)
        continuousWithinAt_const
        ((hzc j t₀ htI).mono (Ico_subset_Icc_self.trans hsub))
        (fun s hs => (hbefore j s hs).le)
      exact h
    have hzero : z t₀ i = 0 := le_antisymm hzi (hnonneg i)
    have hderiv : HasDerivWithinAt (fun t => z t i)
        (∑ j, K t₀ i j * q t₀ j + ε * (exp (C * t₀) * C)) (Icc 0 t₀) t₀ := by
      refine ((hq t₀ htI i).mono hsub).add ?_
      have h : HasDerivAt (fun t => exp (C * t)) (exp (C * t₀) * C) t₀ := by
        simpa using ((hasDerivAt_id t₀).const_mul C).exp
      exact (h.const_mul ε).hasDerivWithinAt
    have hle := deriv_nonpos_of_pos_before htpos hderiv hzero (hbefore i)
    have hsplit : ∑ j, K t₀ i j * q t₀ j + ε * (exp (C * t₀) * C)
        = ∑ j, K t₀ i j * z t₀ j + ε * exp (C * t₀) * (C - ∑ j, K t₀ i j) := by
      simp only [hz, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    have h1 : 0 ≤ ∑ j, K t₀ i j * z t₀ j := Finset.sum_nonneg fun j _ => by
      by_cases hij : i = j
      · rw [← hij, hzero, mul_zero]
      · exact mul_nonneg (hoff t₀ htI i j hij) (hnonneg j)
    have h2 : ∑ j, K t₀ i j < C :=
      lt_of_le_of_lt (Finset.sum_le_sum fun j _ => le_abs_self _) (hC t₀ htI i)
    have h3 : 0 < ε * exp (C * t₀) * (C - ∑ j, K t₀ i j) :=
      mul_pos (mul_pos hε (exp_pos _)) (sub_pos.mpr h2)
    rw [hsplit] at hle
    linarith
  intro t ht i
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h := main (δ / exp (C * t)) (div_pos hδ (exp_pos _)) t ht i
  rw [div_mul_cancel₀ _ (exp_pos _).ne'] at h
  exact h.le

/-- **A cooperative linear system preserves positivity.** -/
theorem pos_of_cooperative (hK : ∀ i j, ContinuousOn (fun t => K t i j) (Icc 0 τ))
    (hoff : ∀ t ∈ Icc 0 τ, ∀ i j, i ≠ j → 0 ≤ K t i j)
    (hq : ∀ t ∈ Icc 0 τ, ∀ i,
      HasDerivWithinAt (fun s => q s i) (∑ j, K t i j * q t j) (Icc 0 τ) t)
    (h0 : ∀ i, 0 < q 0 i) : ∀ t ∈ Icc 0 τ, ∀ i, 0 < q t i := by
  classical
  intro t ht i
  have hnn := nonneg_of_cooperative hK hoff hq fun j => (h0 j).le
  obtain ⟨C, hC⟩ := exists_row_bound hK
  -- `exp (C t) q i` does not decrease
  have hd : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun s => exp (C * s) * q s i)
      (exp (C * s) * C * q s i + exp (C * s) * ∑ j, K s i j * q s j) (Icc 0 τ) s := fun s hs => by
    have h : HasDerivAt (fun t => exp (C * t)) (exp (C * s) * C) s := by
      simpa using ((hasDerivAt_id s).const_mul C).exp
    exact h.hasDerivWithinAt.mul (hq s hs i)
  have hmono : MonotoneOn (fun s => exp (C * s) * q s i) (Icc 0 τ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset) fun s hs => ?_
    have hs' := interior_subset hs
    have h1 : -C * q s i ≤ ∑ j, K s i j * q s j := by
      have h2 : K s i i * q s i ≤ ∑ j, K s i j * q s j := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        refine le_add_of_nonneg_left (Finset.sum_nonneg fun j hj => ?_)
        exact mul_nonneg (hoff s hs' i j (Finset.ne_of_mem_erase hj).symm) (hnn s hs' j)
      have h3 : |K s i i| ≤ C :=
        (Finset.single_le_sum (f := fun j => |K s i j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)).trans (hC s hs' i).le
      exact (mul_le_mul_of_nonneg_right (neg_le_of_abs_le h3) (hnn s hs' i)).trans h2
    have h4 : 0 ≤ exp (C * s) * (C * q s i + ∑ j, K s i j * q s j) :=
      mul_nonneg (exp_pos _).le (by linarith)
    linarith
  have h0mem : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr (ht.1.trans ht.2)
  have h := hmono h0mem ht ht.1
  simp only [mul_zero, exp_zero, one_mul] at h
  exact pos_of_mul_pos_right (lt_of_lt_of_le (h0 i) h) (exp_pos _).le

end PhysicsMath.Mathematics
