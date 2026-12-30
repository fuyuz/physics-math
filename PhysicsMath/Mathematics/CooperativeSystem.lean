module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.QuasimonotoneComparison

/-!
# Positivity of cooperative linear systems

A solution of `q' = K(t) q` on `[0, τ]` with a continuous matrix whose off-diagonal entries are
nonnegative stays nonnegative (`QuasimonotoneComparison.lean`), and stays positive, if it starts
so. Pure analysis; no physical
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

/-- **A cooperative linear system preserves nonnegativity.** -/
theorem nonneg_of_cooperative (hK : ∀ i j, ContinuousOn (fun t => K t i j) (Icc 0 τ))
    (hoff : ∀ t ∈ Icc 0 τ, ∀ i j, i ≠ j → 0 ≤ K t i j)
    (hq : ∀ t ∈ Icc 0 τ, ∀ i,
      HasDerivWithinAt (fun s => q s i) (∑ j, K t i j * q t j) (Icc 0 τ) t)
    (h0 : ∀ i, 0 ≤ q 0 i) : ∀ t ∈ Icc 0 τ, ∀ i, 0 ≤ q t i := by
  classical
  obtain ⟨C, hC⟩ := exists_row_bound hK
  refine nonneg_of_derivWithin_ge_at_min (L := C) hq (fun t ht i δ hδ hi hmin => ?_) h0
  have h1 : (∑ j, K t i j) * -δ ≤ ∑ j, K t i j * q t j := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · rw [← hij, hi]
    · exact mul_le_mul_of_nonneg_left (hmin j) (hoff t ht i j hij)
  have h2 : ∑ j, K t i j ≤ C :=
    (Finset.sum_le_sum fun j _ => le_abs_self _).trans (hC t ht i).le
  have h3 := mul_le_mul_of_nonneg_right h2 hδ.le
  linarith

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
