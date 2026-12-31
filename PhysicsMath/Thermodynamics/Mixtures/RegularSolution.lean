module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import PhysicsMath.Mathematics.TanhFixedPoint
public import PhysicsMath.SoftMatter.Polymers.FloryHuggins

/-!
# The regular solution

Per particle and over `T`, a solution whose molecules are placed at random but interact has the
free energy `f(x) = x ln x + (1-x) ln (1-x) + χ x (1-x)`: the theory of Flory and Huggins with
chains of one segment. It separates for `χ > 2`, into the compositions `x` and `1 - x` with
`χ = ln ((1-x)/x) / (1 - 2x)`; `m = 1 - 2x` obeys the equation `m = tanh (χ m/2)` of a mean-field
magnet, and vanishes at the critical point with the exponent `1/2`.

## Physical assumptions
- The free energy of the **regular solution**: the entropy of ideal mixing and a contact energy
  `χ T x (1-x)` with the interaction parameter `χ`, an input that describes the system and a
  mean-field approximation.
- Coexisting phases minimize the total free energy; interfaces cost nothing.

## Main results
- `floryHuggins_one`, `criticalChi_one`: the critical value is `χ_c = 2`
- `slope_eq_zero_iff`, `slope_eq_zero_iff_eq_tanh`: the conditions for `x` and `1 - x`
- `existsUnique_binodal`: for `χ > 2` exactly one `x < 1/2`
- `floryHuggins_one_binodal_le`: `x` and `1 - x` have a common horizontal tangent below `f`
- `tendsto_sq_binodal_div`: `(1 - 2x)²/(χ - 2) → 3/2`

## Not covered
Spinodal decomposition, interfaces, and the exponents beyond mean-field theory.

## References
- J. H. Hildebrand, *Solubility. XII. Regular Solutions*, J. Am. Chem. Soc. **51**, 66 (1929)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics PhysicsMath.SoftMatter.Polymers
open scoped Topology

namespace PhysicsMath.Thermodynamics.Mixtures

variable {χ x : ℝ}

/-- The free energy of the regular solution is that of Flory and Huggins with `M = 1`. -/
theorem floryHuggins_one (χ x : ℝ) :
    floryHuggins 1 χ x = x * log x + (1 - x) * log (1 - x) + χ * (x * (1 - x)) := by
  rw [floryHuggins, div_one]

/-- The critical interaction is `χ_c = 2`. -/
theorem criticalChi_one : criticalChi 1 = 2 := by
  norm_num [criticalChi]

/-- `f(1 - x) = f(x)`. -/
theorem floryHuggins_one_symm (χ x : ℝ) : floryHuggins 1 χ (1 - x) = floryHuggins 1 χ x := by
  rw [floryHuggins_one, floryHuggins_one, sub_sub_cancel]
  ring

theorem floryHugginsSlope_one (χ x : ℝ) :
    floryHugginsSlope 1 χ x = log x - log (1 - x) + χ * (1 - 2 * x) := by
  rw [floryHugginsSlope]
  ring

/-- The slopes at `x` and `1 - x` are opposite, so they agree exactly if both vanish. -/
theorem floryHugginsSlope_one_symm (χ x : ℝ) :
    floryHugginsSlope 1 χ (1 - x) = -floryHugginsSlope 1 χ x := by
  rw [floryHugginsSlope_one, floryHugginsSlope_one, sub_sub_cancel]
  ring

/-- The common chemical potential of `x` and `1 - x` vanishes exactly if
`χ = ln ((1-x)/x) / (1 - 2x)`. -/
theorem slope_eq_zero_iff (hx : x ∈ Ioo (0 : ℝ) 1) (h : x ≠ 1 / 2) :
    floryHugginsSlope 1 χ x = 0 ↔ χ = log ((1 - x) / x) / (1 - 2 * x) := by
  have h1 : 1 - 2 * x ≠ 0 := fun h0 => h (by linarith)
  rw [floryHugginsSlope_one, eq_div_iff h1, log_div (sub_pos.2 hx.2).ne' hx.1.ne']
  constructor <;> intro h <;> linear_combination h

/-- The slope is positive, zero or negative with `tanh (χ m/2) - m`, where `m = 1 - 2x`. -/
private theorem slope_eq_artanh {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    floryHugginsSlope 1 χ ((1 - m) / 2) = 2 * (χ * m / 2 - artanh m) := by
  have h1 : (0 : ℝ) < 1 - m := sub_pos.2 hm.2
  have h2 : (0 : ℝ) < 1 + m := by linarith [hm.1]
  have e : 1 - (1 - m) / 2 = (1 + m) / 2 := by ring
  rw [floryHugginsSlope_one, e, artanh_eq_half_log (Ioo_subset_Icc_self hm),
    log_div h1.ne' two_ne_zero, log_div h2.ne' two_ne_zero, log_div h2.ne' h1.ne']
  ring

private theorem exists_order_parameter (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ m ∈ Ioo (-1 : ℝ) 1, x = (1 - m) / 2 ∧ m = 1 - 2 * x :=
  ⟨1 - 2 * x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by ring, rfl⟩

/-- **The mean-field equation** `m = tanh (χ m/2)` for `m = 1 - 2x`. -/
theorem slope_eq_zero_iff_eq_tanh (hx : x ∈ Ioo (0 : ℝ) 1) :
    floryHugginsSlope 1 χ x = 0 ↔ 1 - 2 * x = tanh (χ / 2 * (1 - 2 * x)) := by
  obtain ⟨m, hm, hxm, he⟩ := exists_order_parameter hx
  rw [← he, hxm, slope_eq_artanh hm, mul_eq_zero, or_iff_right two_ne_zero, sub_eq_zero]
  have e : χ / 2 * m = χ * m / 2 := by ring
  rw [e]
  constructor
  · intro h
    rw [h, tanh_artanh hm]
  · intro h
    have := congrArg artanh h
    rw [artanh_tanh] at this
    exact this.symm

/-- **For `χ > 2` there is exactly one composition `x < 1/2` that coexists with `1 - x`.** -/
theorem existsUnique_binodal (hχ : 2 < χ) :
    ∃! x, x ∈ Ioo (0 : ℝ) (1 / 2) ∧ floryHugginsSlope 1 χ x = 0 := by
  obtain ⟨m, ⟨hm0, hm⟩, huniq⟩ := existsUnique_pos_eq_tanh (b := χ / 2) (by linarith)
  have hm1 : m < 1 := hm.trans_lt (tanh_lt_one _)
  have hx : (1 - m) / 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hx1 : ∀ y ∈ Ioo (0 : ℝ) (1 / 2), y ∈ Ioo (0 : ℝ) 1 :=
    fun y hy => ⟨hy.1, hy.2.trans (by norm_num)⟩
  have e : 1 - 2 * ((1 - m) / 2) = m := by ring
  refine ⟨(1 - m) / 2, ⟨hx, ?_⟩, fun y hy => ?_⟩
  · rw [slope_eq_zero_iff_eq_tanh (hx1 _ hx), e]
    exact hm
  · have h := (slope_eq_zero_iff_eq_tanh (hx1 _ hy.1)).1 hy.2
    have := huniq (1 - 2 * y) ⟨by linarith [hy.1.2], h⟩
    linarith

/-- The slope is negative below the binodal composition and positive between it and `1/2`. -/
private theorem slope_sign (hχ : 2 < χ) {x₀ y : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (h₀ : floryHugginsSlope 1 χ x₀ = 0) (hy : y ∈ Ioo (0 : ℝ) (1 / 2)) :
    (y < x₀ → floryHugginsSlope 1 χ y < 0) ∧ (x₀ < y → 0 < floryHugginsSlope 1 χ y) := by
  have hb : 0 < χ / 2 := by linarith
  have h1 : ∀ z ∈ Ioo (0 : ℝ) (1 / 2), z ∈ Ioo (0 : ℝ) 1 :=
    fun z hz => ⟨hz.1, hz.2.trans (by norm_num)⟩
  obtain ⟨m, hm, hym, he⟩ := exists_order_parameter (h1 y hy)
  set m₀ := 1 - 2 * x₀ with hm₀
  have hm0 : 0 < m := by linarith [hy.2]
  have hm₀0 : 0 < m₀ := by linarith [hx₀.2]
  have heq₀ := (eq_tanh_mul_iff_tanhc hb.ne' hm₀0.ne').1
    ((slope_eq_zero_iff_eq_tanh (h1 _ hx₀)).1 h₀)
  -- compare `artanh m` with `χ m/2` through `tanh`
  have hsign : floryHugginsSlope 1 χ y = 2 * (χ / 2 * m - artanh m) := by
    rw [hym, slope_eq_artanh hm]
    ring
  have htanh : tanh (χ / 2 * m) = m * (χ / 2 * tanhc (χ / 2 * m)) := by
    rw [← mul_tanhc]
    ring
  have hinv : χ / 2 * (χ / 2)⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
  constructor
  · intro h
    have hlt : m₀ < m := by linarith
    have h2 := strictAntiOn_tanhc (mul_pos hb hm₀0).le (mul_pos hb hm0).le
      (mul_lt_mul_of_pos_left hlt hb)
    have h3 : tanh (χ / 2 * m) < m := by
      rw [htanh]
      refine mul_lt_of_lt_one_right hm0 ?_
      rw [← hinv, ← heq₀]
      exact mul_lt_mul_of_pos_left h2 hb
    have h4 : χ / 2 * m < artanh m := by
      refine strictMono_tanh.lt_iff_lt.1 ?_
      rwa [tanh_artanh hm]
    linarith
  · intro h
    have hlt : m < m₀ := by linarith
    have h2 := strictAntiOn_tanhc (mul_pos hb hm0).le (mul_pos hb hm₀0).le
      (mul_lt_mul_of_pos_left hlt hb)
    have h3 : m < tanh (χ / 2 * m) := by
      rw [htanh]
      refine lt_mul_of_one_lt_right hm0 ?_
      rw [← hinv, ← heq₀]
      exact mul_lt_mul_of_pos_left h2 hb
    have h4 : artanh m < χ / 2 * m := by
      refine strictMono_tanh.lt_iff_lt.1 ?_
      rwa [tanh_artanh hm]
    linarith

/-- **The common tangent is horizontal**: `f(x₀)` is the least value of `f` on `[0, 1]`, attained
also at `1 - x₀`. So no mixture of phases has less free energy than the two phases
`x₀`, `1 - x₀` in the appropriate amounts (`le_mixture_of_coexisting` with `μ = 0`). -/
theorem floryHuggins_one_binodal_le (hχ : 2 < χ) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (h₀ : floryHugginsSlope 1 χ x₀ = 0) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    floryHuggins 1 χ x₀ ≤ floryHuggins 1 χ y := by
  -- by symmetry `y ≤ 1/2`
  wlog hy2 : y ≤ 1 / 2 generalizing y
  · have := this (y := 1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (by linarith)
    rwa [floryHuggins_one_symm] at this
  have hd : ∀ z ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (floryHuggins 1 χ) (floryHugginsSlope 1 χ z) z := fun z hz =>
    hasDerivAt_floryHuggins hz.1.ne' (hz.2.trans (by norm_num)).ne
  have hcont : ∀ s : Set ℝ, ContinuousOn (floryHuggins 1 χ) s :=
    fun _ => (continuous_floryHuggins 1 χ).continuousOn
  rcases le_total y x₀ with h | h
  · have hanti : AntitoneOn (floryHuggins 1 χ) (Icc 0 x₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hcont _)
        (f' := floryHugginsSlope 1 χ) (fun z hz => ?_) (fun z hz => ?_)
      all_goals rw [interior_Icc] at hz
      · exact (hd z ⟨hz.1, hz.2.trans hx₀.2⟩).hasDerivWithinAt
      · exact ((slope_sign hχ hx₀ h₀ ⟨hz.1, hz.2.trans hx₀.2⟩).1 hz.2).le
    exact hanti ⟨hy.1, h⟩ ⟨hx₀.1.le, le_rfl⟩ h
  · have hmono : MonotoneOn (floryHuggins 1 χ) (Icc x₀ (1 / 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hcont _)
        (f' := floryHugginsSlope 1 χ) (fun z hz => ?_) (fun z hz => ?_)
      all_goals rw [interior_Icc] at hz
      · exact (hd z ⟨hx₀.1.trans hz.1, hz.2⟩).hasDerivWithinAt
      · exact ((slope_sign hχ hx₀ h₀ ⟨hx₀.1.trans hz.1, hz.2⟩).2 hz.1).le
    exact hmono ⟨le_rfl, hx₀.2.le⟩ ⟨h, hy2⟩ h

/-- **The exponent `1/2` of mean-field theory**: the difference `1 - 2x` of the coexisting
compositions satisfies `(1 - 2x)²/(χ - 2) → 3/2` as `χ → 2+`. -/
theorem tendsto_sq_binodal_div {x : ℝ → ℝ}
    (h : ∀ χ, 2 < χ → x χ ∈ Ioo (0 : ℝ) (1 / 2) ∧ floryHugginsSlope 1 χ (x χ) = 0) :
    Tendsto (fun χ => (1 - 2 * x χ) ^ 2 / (χ - 2)) (𝓝[>] 2) (𝓝 (3 / 2)) := by
  have hm : ∀ b : ℝ, 1 < b → 0 < 1 - 2 * x (2 * b)
      ∧ 1 - 2 * x (2 * b) = tanh (b * (1 - 2 * x (2 * b))) := by
    intro b hb
    obtain ⟨hx, h0⟩ := h (2 * b) (by linarith)
    refine ⟨by linarith [hx.2], ?_⟩
    have := (slope_eq_zero_iff_eq_tanh ⟨hx.1, hx.2.trans (by norm_num)⟩).1 h0
    rwa [mul_div_cancel_left₀ b two_ne_zero] at this
  have hb : Tendsto (fun χ : ℝ => χ / 2) (𝓝[>] 2) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun χ : ℝ => χ / 2) (𝓝 2) (𝓝 (2 / 2)) := tendsto_id.div_const 2
      rw [div_self two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with χ (hχ : 2 < χ)
      exact (show (1 : ℝ) < χ / 2 by linarith)
  have key := ((tendsto_sq_div_sub_one hm).comp hb).div_const 2
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with χ (hχ : 2 < χ)
  have h1 : χ - 2 ≠ 0 := (sub_pos.2 hχ).ne'
  have h2 : χ / 2 - 1 = (χ - 2) / 2 := by ring
  simp only [Function.comp_apply, mul_div_cancel₀ χ (two_ne_zero' ℝ), h2]
  field_simp

end PhysicsMath.Thermodynamics.Mixtures
