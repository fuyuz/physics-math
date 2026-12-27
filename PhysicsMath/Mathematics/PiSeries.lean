module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Series over functions on a finite type

## Main results
- `hasSum_pi_prod`: `∑_{n : κ → α} ∏ₖ fₖ (nₖ) = ∏ₖ ∑ₐ fₖ a` for nonnegative summable `fₖ` and
  finite `κ`
- `integral_count_eq_tsum`: the integral for the counting measure is the sum of the series
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.Mathematics

private theorem hasSum_fin_prod {α : Type*} {d : ℕ} {f : Fin d → α → ℝ}
    (hf : ∀ k, Summable (f k)) (h0 : ∀ k a, 0 ≤ f k a) :
    HasSum (fun n : Fin d → α => ∏ k, f k (n k)) (∏ k, ∑' a, f k a) := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique _
  | succ d ih =>
    have h := ih (f := fun k => f k.succ) (fun k => hf k.succ) (fun k => h0 k.succ)
    have hmul := (hf 0).hasSum.mul h ((hf 0).mul_of_nonneg h.summable (h0 0)
      fun n => Finset.prod_nonneg fun k _ => h0 _ _)
    rw [Fin.prod_univ_succ, ← (Fin.consEquiv fun _ : Fin (d + 1) => α).hasSum_iff]
    refine hmul.congr_fun fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- The series over all functions `n : κ → α` of a product of nonnegative terms, one for each
`k : κ`, factorizes. -/
theorem hasSum_pi_prod {κ α : Type*} [Fintype κ] {f : κ → α → ℝ} (hf : ∀ k, Summable (f k))
    (h0 : ∀ k a, 0 ≤ f k a) :
    HasSum (fun n : κ → α => ∏ k, f k (n k)) (∏ k, ∑' a, f k a) := by
  let e := Fintype.equivFin κ
  have h := hasSum_fin_prod (f := fun i => f (e.symm i)) (fun i => hf _) (fun i => h0 _)
  rw [e.symm.prod_comp fun k => ∑' a, f k a] at h
  rw [← (Equiv.arrowCongr e.symm (Equiv.refl α)).hasSum_iff]
  refine h.congr_fun fun n => ?_
  rw [Function.comp_apply, ← e.symm.prod_comp]
  simp

/-- The integral for the counting measure is the sum of the series. Both sides are zero if the
series does not converge. -/
theorem integral_count_eq_tsum {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι]
    (f : ι → ℝ) : ∫ i, f i ∂Measure.count = ∑' i, f i := by
  by_cases hf : Integrable f Measure.count
  · rw [integral_countable hf]
    simp [Measure.real]
  · rw [integral_undef hf, tsum_eq_zero_of_not_summable]
    rwa [integrable_count_iff, summable_norm_iff] at hf

end PhysicsMath.Mathematics
