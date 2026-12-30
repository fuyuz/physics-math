module

public import PhysicsMath.Mathematics.Tanhc

/-!
# Smooth forms of `(1 - t/sinh t)/t²` and `(t coth t - 1)/t²`

Both are analytic functions of `s = t² ≥ 0`. Pure analysis; no physical assumption is used.

## Main definitions
- `sinhcSqrt s`: `sinh √s / √s`
- `cschRemainder s`, `cothRemainder s`

## Main results
- `analyticAt_cschRemainder`, `analyticAt_cothRemainder`
- `sq_mul_cschRemainder_sq`, `sq_mul_cothRemainder_sq`
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

/-- `sinh √s / √s`, continued analytically. -/
noncomputable def sinhcSqrt (s : ℝ) : ℝ := 2 * deriv coshSqrt s

theorem analyticAt_sinhcSqrt (s : ℝ) : AnalyticAt ℝ sinhcSqrt s :=
  analyticAt_const.mul (analyticAt_coshSqrt s).deriv

theorem sinhcSqrt_zero : sinhcSqrt 0 = 1 := by
  have h := iteratedDeriv_coshSqrt_zero 1
  rw [iteratedDeriv_one] at h
  rw [sinhcSqrt, h]
  norm_num [Nat.factorial]

theorem sinhcSqrt_sq {t : ℝ} (ht : t ≠ 0) : sinhcSqrt (t ^ 2) = sinh t / t := by
  have h1 : HasDerivAt (fun r => coshSqrt (r ^ 2)) (deriv coshSqrt (t ^ 2) * (2 * t)) t := by
    have h := (analyticAt_coshSqrt (t ^ 2)).differentiableAt.hasDerivAt.comp t (hasDerivAt_pow 2 t)
    refine h.congr_deriv ?_
    push_cast
    ring
  have h2 : HasDerivAt (fun r => coshSqrt (r ^ 2)) (sinh t) t := by
    simp only [coshSqrt_sq]
    exact hasDerivAt_cosh t
  rw [sinhcSqrt, ← h1.unique h2]
  field_simp

theorem sinhcSqrt_pos {s : ℝ} (hs : 0 ≤ s) : 0 < sinhcSqrt s := by
  rcases hs.eq_or_lt with h | h
  · rw [← h, sinhcSqrt_zero]
    exact one_pos
  · have ht : 0 < √s := sqrt_pos.2 h
    rw [← sq_sqrt hs, sinhcSqrt_sq ht.ne']
    exact div_pos (sinh_pos_iff.2 ht) ht

/-- The slope `(f s - f 0)/s` of an analytic function is analytic. -/
private theorem analyticAt_dslope_zero {f : ℝ → ℝ} {s : ℝ} (h0 : AnalyticAt ℝ f 0)
    (hs : AnalyticAt ℝ f s) : AnalyticAt ℝ (dslope f 0) s := by
  rcases eq_or_ne s 0 with h | h
  · obtain ⟨p, hp⟩ := h0
    rw [h]
    exact ⟨_, hp.dslope_fslope⟩
  · have ha : AnalyticAt ℝ (fun r => (r - 0)⁻¹ * (f r - f 0)) s :=
      ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 h)).mul (hs.sub analyticAt_const)
    refine ha.congr ?_
    filter_upwards [isOpen_ne.eventually_mem h] with r hr
    rw [dslope_of_ne _ hr, slope_def_module, smul_eq_mul]

/-- `(1 - 1/S(s))/s` with `S(s) = sinh √s/√s`; for `s = t²` it is `(1 - t/sinh t)/t²`. -/
noncomputable def cschRemainder (s : ℝ) : ℝ := dslope sinhcSqrt 0 s / sinhcSqrt s

/-- `(cosh √s/S(s) - 1)/s`; for `s = t²` it is `(t coth t - 1)/t²`. -/
noncomputable def cothRemainder (s : ℝ) : ℝ :=
  dslope (fun r => coshSqrt r - sinhcSqrt r) 0 s / sinhcSqrt s

theorem analyticAt_cschRemainder {s : ℝ} (hs : 0 ≤ s) : AnalyticAt ℝ cschRemainder s :=
  (analyticAt_dslope_zero (analyticAt_sinhcSqrt 0) (analyticAt_sinhcSqrt s)).div
    (analyticAt_sinhcSqrt s) (sinhcSqrt_pos hs).ne'

theorem analyticAt_cothRemainder {s : ℝ} (hs : 0 ≤ s) : AnalyticAt ℝ cothRemainder s :=
  (analyticAt_dslope_zero ((analyticAt_coshSqrt 0).sub (analyticAt_sinhcSqrt 0))
    ((analyticAt_coshSqrt s).sub (analyticAt_sinhcSqrt s))).div (analyticAt_sinhcSqrt s)
    (sinhcSqrt_pos hs).ne'

theorem sq_mul_cschRemainder_sq {t : ℝ} (ht : t ≠ 0) :
    t ^ 2 * cschRemainder (t ^ 2) = 1 - t / sinh t := by
  have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hs : sinh t ≠ 0 := by rwa [Ne, sinh_eq_zero]
  rw [cschRemainder, dslope_of_ne _ h2, slope_def_field, sinhcSqrt_zero, sinhcSqrt_sq ht,
    sub_zero]
  field_simp

theorem sq_mul_cothRemainder_sq {t : ℝ} (ht : t ≠ 0) :
    t ^ 2 * cothRemainder (t ^ 2) = t * cosh t / sinh t - 1 := by
  have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hs : sinh t ≠ 0 := by rwa [Ne, sinh_eq_zero]
  have h0 : coshSqrt 0 = 1 := by
    have h := coshSqrt_sq 0
    rwa [zero_pow two_ne_zero, cosh_zero] at h
  rw [cothRemainder, dslope_of_ne _ h2, slope_def_field, h0, sinhcSqrt_zero, sinhcSqrt_sq ht,
    coshSqrt_sq]
  field_simp
  ring

end PhysicsMath.Mathematics
