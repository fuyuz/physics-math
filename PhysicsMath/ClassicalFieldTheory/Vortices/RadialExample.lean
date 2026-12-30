module

public import PhysicsMath.ClassicalFieldTheory.Vortices.RadialBound

/-!
# An example of a radial vortex of finite energy

The hypotheses of `RadialBound.lean` are satisfiable: the profiles `f = r/√(1 + r²)`,
`a = r²/(1 + r²)` have finite energy, for every winding number and every `β ≥ 0`. They do not solve
the field equations.

## Physical assumptions
As in `RadialBound.lean`.

## Main results
- `isRadialVortex_rational`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.ClassicalFieldTheory.Vortices

/-- `r/(1 + r²)²` is integrable on `(0, ∞)`. -/
private theorem integrableOn_div_one_add_sq_sq :
    IntegrableOn (fun r : ℝ => r / (1 + r ^ 2) ^ 2) (Ioi 0) := by
  have h1 : ∀ r : ℝ, 0 < 1 + r ^ 2 := fun r => by positivity
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r => -(1 + r ^ 2)⁻¹ / 2)
      (r / (1 + r ^ 2) ^ 2) r := by
    intro r _
    refine ((((hasDerivAt_pow 2 r).const_add 1).fun_inv (h1 r).ne').neg.div_const 2
      ).congr_deriv ?_
    push_cast
    ring
  have hlim : Tendsto (fun r : ℝ => -(1 + r ^ 2)⁻¹ / 2) atTop (𝓝 (-0 / 2)) :=
    ((tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop.neg
      ).div_const 2
  exact integrableOn_Ioi_deriv_of_nonneg' hd (fun r (hr : 0 < r) => by positivity) hlim

/-- The energy density of the example is at most a multiple of `1/(1 + r²)²`. -/
private theorem radialDensity_rational_le (N : ℕ) (β : ℝ) {r : ℝ} (hr : 0 < r) :
    radialDensity β N (fun r => r / √(1 + r ^ 2)) (fun r => r ^ 2 / (1 + r ^ 2)) r
      ≤ (1 + 5 * (N : ℝ) ^ 2 + β / 4) * ((1 + r ^ 2)⁻¹) ^ 2 := by
  have h1 : ∀ r : ℝ, 0 < 1 + r ^ 2 := fun r => by positivity
  have hs : √(1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.2 (h1 r)).ne'
  have hsq : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (h1 r).le
  have hdf : deriv (fun r => r / √(1 + r ^ 2)) r = (√(1 + r ^ 2) ^ 3)⁻¹ := by
    have h := (hasDerivAt_id r).fun_div (((hasDerivAt_pow 2 r).const_add 1).sqrt (h1 r).ne') hs
    refine (h.congr_deriv ?_).deriv
    simp only [id_eq, one_mul]
    push_cast
    field_simp
    linear_combination hsq
  have hda : deriv (fun r => r ^ 2 / (1 + r ^ 2)) r = 2 * r / (1 + r ^ 2) ^ 2 := by
    have h := (hasDerivAt_pow 2 r).fun_div ((hasDerivAt_pow 2 r).const_add 1) (h1 r).ne'
    refine (h.congr_deriv ?_).deriv
    push_cast
    ring
  rw [radialDensity, hdf, hda]
  set u := (1 + r ^ 2)⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg r])
  have e1 : (√(1 + r ^ 2) ^ 3)⁻¹ ^ 2 = u ^ 3 := by
    rw [inv_pow, ← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul, hsq, hu, inv_pow]
  have e2 : (r / √(1 + r ^ 2)) ^ 2 = 1 - u := by
    rw [div_pow, hsq, hu]
    have := (h1 r).ne'
    field_simp
    ring
  have e3 : 1 - r ^ 2 / (1 + r ^ 2) = u := by
    rw [hu]
    have := (h1 r).ne'
    field_simp
    ring
  have e4 : (N * u * (r / √(1 + r ^ 2)) / r) ^ 2 = (N : ℝ) ^ 2 * u ^ 3 := by
    have := hr.ne'
    rw [show N * u * (r / √(1 + r ^ 2)) / r = N * u / √(1 + r ^ 2) by field_simp,
      div_pow, hsq, hu]
    ring
  have e5 : (N * (2 * r / (1 + r ^ 2) ^ 2) / r) ^ 2 = 4 * (N : ℝ) ^ 2 * u ^ 4 := by
    have := hr.ne'
    have := (h1 r).ne'
    rw [hu]
    field_simp
    ring
  rw [e1, e3, e4, e5, e2]
  have h3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
  have h4 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (N : ℝ))
  have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (N : ℝ))
  rw [show (1 - (1 - u)) = u by ring]
  linear_combination h3 + h5 + 4 * h6

/-- The profiles `f = r/√(1 + r²)`, `a = r²/(1 + r²)` give a vortex of finite energy, for every
winding number and every `β ≥ 0`. -/
theorem isRadialVortex_rational (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IsRadialVortex β N (fun r => r / √(1 + r ^ 2)) fun r => r ^ 2 / (1 + r ^ 2) := by
  have h1 : ∀ r : ℝ, 0 < 1 + r ^ 2 := fun r => by positivity
  have hs : ∀ r : ℝ, √(1 + r ^ 2) ≠ 0 := fun r => (Real.sqrt_pos.2 (h1 r)).ne'
  have hf : ContDiff ℝ 1 fun r : ℝ => r / √(1 + r ^ 2) :=
    contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun r => (h1 r).ne') hs
  have ha : ContDiff ℝ 1 fun r : ℝ => r ^ 2 / (1 + r ^ 2) :=
    (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun r => (h1 r).ne'
  refine ⟨hf.continuous.continuousOn, ha.continuous.continuousOn, hf.contDiffOn, ha.contDiffOn,
    by simp, ?_⟩
  have hm : Measurable fun r => r * radialDensity β N (fun r => r / √(1 + r ^ 2))
      (fun r => r ^ 2 / (1 + r ^ 2)) r := by
    have := hf.continuous.measurable
    have := ha.continuous.measurable
    unfold radialDensity
    fun_prop
  refine (integrableOn_div_one_add_sq_sq.const_mul (1 + 5 * (N : ℝ) ^ 2 + β / 4)).mono'
    hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) => ?_)
  have h0 : 0 ≤ radialDensity β N (fun r => r / √(1 + r ^ 2))
      (fun r => r ^ 2 / (1 + r ^ 2)) r := by
    unfold radialDensity
    positivity
  have e : r / (1 + r ^ 2) ^ 2 = r * ((1 + r ^ 2)⁻¹) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  rw [Real.norm_of_nonneg (mul_nonneg hr.le h0), e, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (radialDensity_rational_le N β hr) hr.le

end PhysicsMath.ClassicalFieldTheory.Vortices
