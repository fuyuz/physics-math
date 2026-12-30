module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Averages over a segment

The average of `w (x - ·)` over the segment from `z` to `y`, and its derivative along the segment.
Pure analysis; no physical assumption is used.

## Main results
- `sum_mul_partialDeriv_segmentAverage`:
  `∑_j (y - z)_j ∂_j B = w (x - z) - w (x - y)` for `B x = ∫₀¹ w (x - z - s (y - z)) ds`
-/

@[expose] public section

open MeasureTheory intervalIntegral
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- The average `∫₀¹ w (x - z - s (y - z)) ds` of `w (x - ·)` over the segment from `z` to `y`. -/
noncomputable def segmentAverage (w : (Fin d → ℝ) → ℝ) (y z x : Fin d → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, w (x - z - s • (y - z))

/-- The segment average depends on parameters as smoothly as the end points do. -/
theorem contDiff_segmentAverage {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ∞}
    {w : (Fin d → ℝ) → ℝ} (hw : ContDiff ℝ n w) {y z x : H → Fin d → ℝ} (hy : ContDiff ℝ n y)
    (hz : ContDiff ℝ n z) (hx : ContDiff ℝ n x) :
    ContDiff ℝ n fun p => segmentAverage w (y p) (z p) (x p) := by
  refine ContDiff.parametric_intervalIntegral
    (f := fun q : H × ℝ => w (x q.1 - z q.1 - q.2 • (y q.1 - z q.1))) ?_
  exact hw.comp (((hx.comp contDiff_fst).sub (hz.comp contDiff_fst)).sub
    (contDiff_snd.smul ((hy.comp contDiff_fst).sub (hz.comp contDiff_fst))))

/-- The derivative of the segment average along the segment is the difference of the values at the
end points. -/
theorem hasLineDerivAt_segmentAverage {w : (Fin d → ℝ) → ℝ} (hw : Continuous w)
    (y z x : Fin d → ℝ) :
    HasLineDerivAt ℝ (segmentAverage w y z) (w (x - z) - w (x - y)) x (y - z) := by
  set g : ℝ → ℝ := fun s => w (x - z - s • (y - z)) with hg
  have hgc : Continuous g := by fun_prop
  have hshift : (fun τ : ℝ => segmentAverage w y z (x + τ • (y - z)))
      = fun τ => (∫ s in (0 : ℝ)..(1 - τ), g s) - ∫ s in (0 : ℝ)..(-τ), g s := by
    funext τ
    have h : segmentAverage w y z (x + τ • (y - z)) = ∫ s in (0 : ℝ)..1, g (s - τ) := by
      refine integral_congr fun s _ => ?_
      simp only [hg]
      congr 1
      module
    rw [h, integral_comp_sub_right, zero_sub,
      integral_interval_sub_left (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
  have hF : ∀ c : ℝ, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g c) c := fun c =>
    hgc.integral_hasStrictDerivAt 0 c |>.hasDerivAt
  have h1 : HasDerivAt (fun τ : ℝ => ∫ s in (0 : ℝ)..(1 - τ), g s) (g 1 * -1) 0 := by
    have h := (hF (1 - 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    rw [sub_zero] at h
    exact h
  have h2 : HasDerivAt (fun τ : ℝ => ∫ s in (0 : ℝ)..(-τ), g s) (g 0 * -1) 0 := by
    have h := (hF (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [neg_zero] at h
    exact h
  have h := h1.sub h2
  have hval : g 1 * -1 - g 0 * -1 = w (x - z) - w (x - y) := by
    have e1 : x - z - (1 : ℝ) • (y - z) = x - y := by module
    have e0 : x - z - (0 : ℝ) • (y - z) = x - z := by module
    simp only [hg, e1, e0]
    ring
  rw [hval] at h
  unfold HasLineDerivAt
  rw [hshift]
  exact h

/-- `∑_j (y - z)_j ∂_j B = w (x - z) - w (x - y)` for the segment average `B`. -/
theorem sum_mul_partialDeriv_segmentAverage {w : (Fin d → ℝ) → ℝ} (hw : ContDiff ℝ 1 w)
    (y z x : Fin d → ℝ) :
    ∑ j, (y - z) j * partialDeriv j (segmentAverage w y z) x = w (x - z) - w (x - y) := by
  have hd : DifferentiableAt ℝ (segmentAverage w y z) x :=
    (contDiff_segmentAverage (n := 1) (x := fun p => p) hw contDiff_const contDiff_const
      contDiff_id).differentiable one_ne_zero x
  simp only [← smul_eq_mul]
  rw [← fderiv_apply_eq_sum, ← hd.lineDeriv_eq_fderiv]
  exact (hasLineDerivAt_segmentAverage hw.continuous y z x).lineDeriv

/-! ### The average of the derivative -/

section Slope

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F}

/-- The average of the derivative of a `C¹` map over a segment depends continuously on the
end point. -/
theorem continuous_integral_fderiv_segment (hf : ContDiff ℝ 1 f) (q : E) :
    Continuous fun p : ℝ × E => ∫ t in (0 : ℝ)..1, fderiv ℝ f (q + (t * p.1) • p.2) p.2 := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  have h : Continuous fun z : (ℝ × E) × ℝ => q + (z.2 * z.1.1) • z.1.2 := by fun_prop
  exact ((hf.continuous_fderiv one_ne_zero).comp h).clm_apply
    (continuous_snd.comp continuous_fst)

/-- **The difference quotient of a `C¹` map** is the average of its derivative over the segment:
`R ∫₀¹ f'(q + t R n) n dt = f(q + R n) - f(q)`. -/
theorem smul_integral_fderiv_segment [CompleteSpace F] (hf : ContDiff ℝ 1 f) (q n : E) (R : ℝ) :
    R • ∫ t in (0 : ℝ)..1, fderiv ℝ f (q + (t * R) • n) n = f (q + R • n) - f q := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (q + (t * R) • n))
      (R • fderiv ℝ f (q + (t * R) • n) n) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => q + (t * R) • n) (R • n) t :=
      (((hasDerivAt_mul_const R).smul_const n).const_add q)
    have h3 := (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h2
    rwa [map_smul] at h3
  have hc : Continuous fun t : ℝ => R • fderiv ℝ f (q + (t * R) • n) n := by
    have h : Continuous fun t : ℝ => q + (t * R) • n := by fun_prop
    exact (((hf.continuous_fderiv one_ne_zero).comp h).clm_apply continuous_const).const_smul R
  rw [← intervalIntegral.integral_smul, integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (hc.intervalIntegrable _ _), one_mul, zero_mul, zero_smul, add_zero]

end Slope

end PhysicsMath.Mathematics
