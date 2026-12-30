module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral equation `y = 1 + ∫ y²`

A continuous solution of `y(t) = 1 + ∫₀ᵗ y²` on `[0, τ]` is `1/(1 − t)`; in particular such a
solution exists only for `τ < 1`. Pure analysis; no physical assumption is used.

## Main results
- `lt_one_and_eq_one_div_of_integral_sq`
-/

@[expose] public section

open Set MeasureTheory

namespace PhysicsMath.Mathematics

/-- A continuous solution of `y(t) = 1 + ∫₀ᵗ y²` on `[0, τ]` has `τ < 1` and
`y τ = 1/(1 − τ)`. -/
theorem lt_one_and_eq_one_div_of_integral_sq {y : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hc : ContinuousOn y (Icc 0 τ))
    (hy : ∀ t ∈ Icc 0 τ, y t = 1 + ∫ s in (0 : ℝ)..t, y s ^ 2) :
    τ < 1 ∧ y τ = 1 / (1 - τ) := by
  have hτI : τ ∈ Icc 0 τ := ⟨hτ, le_rfl⟩
  have h0I : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ⟩
  have hge : ∀ t ∈ Icc 0 τ, 1 ≤ y t := fun t ht => by
    rw [hy t ht]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _)
  have hd : ∀ t ∈ Ioo 0 τ, HasDerivAt (y) (y t ^ 2) t := by
    intro t ht
    have hc2 : ContinuousOn (fun s => y s ^ 2) (Ioo 0 τ) :=
      (hc.mono Ioo_subset_Icc_self).pow 2
    have hi : IntervalIntegrable (fun s => y s ^ 2) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1.le]
      exact (hc.mono (Icc_subset_Icc_right ht.2.le)).pow 2
    refine ((intervalIntegral.integral_hasDerivAt_right hi
      (hc2.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hc2.continuousAt (isOpen_Ioo.mem_nhds ht))).const_add 1).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hy s (Ioo_subset_Icc_self hs)
  have hinv : (y τ)⁻¹ = 1 - τ := by
    have hne : ∀ t ∈ Icc 0 τ, y t ≠ 0 := fun t ht => (one_pos.trans_le (hge t ht)).ne'
    have hF : ∀ t ∈ Icc 0 τ, (y t)⁻¹ + t = (y 0)⁻¹ + 0 := by
      refine constant_of_has_deriv_right_zero (f := fun t => (y t)⁻¹ + t)
        ((hc.inv₀ hne).add continuousOn_id) fun t ht => ?_
      rcases ht.1.eq_or_lt with rfl | ht0
      · -- the derivative at the start, from the right
        have hτ0 : (0 : ℝ) < τ := ht.2
        have h2 : HasDerivWithinAt (y) (y 0 ^ 2) (Ici 0) 0 := by
          refine hasDerivWithinAt_Ici_of_tendsto_deriv
            (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
            ((hc 0 h0I).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hτ0) ?_
          have hlim : Filter.Tendsto (fun s => y s ^ 2) (nhdsWithin 0 (Ioi 0))
              (nhds (y 0 ^ 2)) := by
            refine Filter.Tendsto.pow ?_ 2
            refine (hc 0 h0I).tendsto.mono_left ?_
            rw [← nhdsWithin_Ioo_eq_nhdsGT hτ0]
            exact nhdsWithin_mono 0 Ioo_subset_Icc_self
          refine hlim.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hτ0] with s hs using (hd s hs).deriv.symm
        refine ((h2.inv (hne 0 h0I)).add (hasDerivWithinAt_id 0 _)).congr_deriv ?_
        have := hne 0 h0I
        field_simp
        ring
      · have htI : t ∈ Ioo 0 τ := ⟨ht0, ht.2⟩
        have := hne t (Ioo_subset_Icc_self htI)
        refine (((hd t htI).inv this).add (hasDerivAt_id t)).hasDerivWithinAt.congr_deriv ?_
        field_simp
        ring
    have h0 : y 0 = 1 := by
      rw [hy 0 h0I, intervalIntegral.integral_same, add_zero]
    have := hF τ hτI
    rw [h0, inv_one, add_zero] at this
    linarith
  have hpos : 0 < y τ := one_pos.trans_le (hge τ hτI)
  refine ⟨by have := inv_pos.2 hpos; linarith, ?_⟩
  rw [← hinv, one_div, inv_inv]

end PhysicsMath.Mathematics
