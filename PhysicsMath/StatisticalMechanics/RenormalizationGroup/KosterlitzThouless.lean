module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PhysicsMath.Mathematics.HalfLineODE

/-!
# The flow of Kosterlitz and Thouless

In the two-dimensional `xy` model the renormalization group for the stiffness `K` and the fugacity
`y` of the vortices reads, to lowest order near `K = 2/π` and with `x = 2 - πK` and `y` suitably
scaled, `dx/dl = y²`, `dy/dl = x y`, where `e^l` is the factor by which the scale of length has
grown. The quantity `x² - y²` is conserved. For `x(0) ≤ -|y(0)|`, at low temperature, the flow
exists for all `l` and ends on the line of fixed points `y = 0`, `x ≤ 0`: the vortices disappear.
Otherwise, if `y(0) ≠ 0`, there is no solution for all `l`: the couplings leave the region in which
the equations are meant to hold, which is read as the unbinding of the vortices. With `y² - x² = c²
> 0` the scale needed to go from `x = -1` to `x = 1` is `(2/c) arctan(1/c)`, so that the correlation
length behaves like `log ξ ~ π / c`; with `c² ∝ T - T_c` it grows faster than any power of `1/(T -
T_c)`. The stiffness of the large scales, `K_∞ = lim (2 - x)/π`, is at least `2/π` in the whole
low-temperature phase and equals `2/π` at the transition. Since it is taken to vanish above, this is
the universal jump of Nelson and Kosterlitz.

## Physical assumptions
The two flow equations are inputs that describe the system. They are the approximation of the
lowest order in the fugacity near `K = 2/π`; they are not derived here from the `xy` model or the
Coulomb gas. That the correlation length is the scale at which `x` has reached a fixed value, and
that `c²` is proportional to `T - T_c`, are the usual assumptions of this argument.

## Main definitions
- `IsKosterlitzThoulessFlow x y s`
- `ktCorrelationLength c = exp ((2/c) arctan(1/c))`

## Main results
- `IsKosterlitzThoulessFlow.sq_sub_sq_eq`: the invariant
- `IsKosterlitzThoulessFlow.tendsto_of_le`: the line of fixed points
- `exists_isKosterlitzThoulessFlow`: solutions for all `l` in the low-temperature region
- `IsKosterlitzThoulessFlow.not_global`: no solution for all `l` otherwise
- `IsKosterlitzThoulessFlow.transit_scale`, `isKosterlitzThoulessFlow_tan`
- `tendsto_mul_log_ktCorrelationLength`, `tendsto_ktCorrelationLength_mul_pow`
- `IsKosterlitzThoulessFlow.two_div_pi_le_stiffness`, `IsKosterlitzThoulessFlow.universal_jump`

## Not covered
The derivation of the equations, higher orders in `y`, that the stiffness vanishes above `T_c`.

## References
- J. M. Kosterlitz, *The critical properties of the two-dimensional xy model*, J. Phys. C: Solid
  State Phys. 7, 1046 (1974)
- D. R. Nelson, J. M. Kosterlitz, *Universal jump in the superfluid density of two-dimensional
  superfluids*, Phys. Rev. Lett. 39, 1201 (1977)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.RenormalizationGroup

variable {x y : ℝ → ℝ} {s : Set ℝ}

/-- `x` and `y` obey `dx/dl = y²`, `dy/dl = x y` on the set `s` of scales. -/
structure IsKosterlitzThoulessFlow (x y : ℝ → ℝ) (s : Set ℝ) : Prop where
  /-- `dx/dl = y²`. -/
  stiffness : ∀ l ∈ s, HasDerivWithinAt x (y l ^ 2) s l
  /-- `dy/dl = x y`. -/
  fugacity : ∀ l ∈ s, HasDerivWithinAt y (x l * y l) s l

namespace IsKosterlitzThoulessFlow

/-- **The invariant** `x² - y²`. -/
theorem sq_sub_sq_eq (h : IsKosterlitzThoulessFlow x y s) (hs : Convex ℝ s) {l m : ℝ}
    (hl : l ∈ s) (hm : m ∈ s) : x l ^ 2 - y l ^ 2 = x m ^ 2 - y m ^ 2 := by
  have hd : ∀ k ∈ s, HasDerivWithinAt (fun l => x l ^ 2 - y l ^ 2) 0 s k := fun k hk =>
    (((h.stiffness k hk).pow 2).sub ((h.fugacity k hk).pow 2)).congr_deriv (by push_cast; ring)
  have hb := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun _ _ => by rw [norm_zero]) hm hl
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hb

/-! ### All scales -/

private theorem continuousOn_x (h : IsKosterlitzThoulessFlow x y (Ici 0)) :
    ContinuousOn x (Ici 0) := fun l hl => (h.stiffness l hl).continuousWithinAt

private theorem y_eq (h : IsKosterlitzThoulessFlow x y (Ici 0)) {l : ℝ} (hl : 0 ≤ l) :
    y l = y 0 * exp (∫ t in (0 : ℝ)..l, x (max t 0)) :=
  eq_mul_exp_of_hasDerivWithinAt h.continuousOn_x h.fugacity hl

private theorem x_monotone (h : IsKosterlitzThoulessFlow x y (Ici 0)) : MonotoneOn x (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun l => y l ^ 2) (convex_Ici 0)
    h.continuousOn_x (fun l hl => ?_) fun _ _ => sq_nonneg _
  exact (h.stiffness l (interior_subset hl)).mono interior_subset

/-- In the low-temperature region `x` stays nonpositive, on the branch of the invariant on which
it started. -/
private theorem x_le (h : IsKosterlitzThoulessFlow x y (Ici 0)) (h0 : x 0 ≤ -|y 0|) {l : ℝ}
    (hl : 0 ≤ l) : x l ≤ -√(x 0 ^ 2 - y 0 ^ 2) := by
  have hx0 : x 0 ≤ 0 := h0.trans (neg_nonpos.2 (abs_nonneg _))
  have hinv := h.sq_sub_sq_eq (convex_Ici 0) hl self_mem_Ici
  have hxl : x l ≤ 0 := by
    by_cases hy : y 0 = 0
    · have hyl : ∀ t ∈ Ici (0 : ℝ), y t = 0 := fun t ht => by rw [h.y_eq ht, hy, zero_mul]
      have hc := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        h.stiffness (fun t ht => by rw [hyl t ht]; simp) self_mem_Ici hl
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hc
      rwa [hc]
    · by_contra hpos
      have hx0' : x 0 < 0 := h0.trans_lt (neg_neg_of_pos (abs_pos.2 hy))
      obtain ⟨t, ht, h1⟩ := intermediate_value_Icc hl
        (h.continuousOn_x.mono Icc_subset_Ici_self)
        (show (0 : ℝ) ∈ Icc (x 0) (x l) from ⟨hx0'.le, (not_le.1 hpos).le⟩)
      have h2 := h.sq_sub_sq_eq (convex_Ici 0) ht.1 self_mem_Ici
      have h3 : y 0 ^ 2 ≤ x 0 ^ 2 := by
        rw [← sq_abs (y 0), ← neg_sq (x 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have h4 : y t ≠ 0 := by
        rw [h.y_eq ht.1]
        exact mul_ne_zero hy (exp_pos _).ne'
      have h5 : 0 < y t ^ 2 := by positivity
      rw [h1] at h2
      linarith
  have h1 : √(x 0 ^ 2 - y 0 ^ 2) ≤ √(x l ^ 2) := sqrt_le_sqrt (by
    have := sq_nonneg (y l)
    linarith)
  rw [sqrt_sq_eq_abs, abs_of_nonpos hxl] at h1
  linarith

/-- **The line of fixed points**: for `x(0) ≤ -|y(0)|` the fugacity tends to `0` and `x` to
`-√(x(0)² - y(0)²)`. -/
theorem tendsto_of_le (h : IsKosterlitzThoulessFlow x y (Ici 0)) (h0 : x 0 ≤ -|y 0|) :
    Tendsto x atTop (𝓝 (-√(x 0 ^ 2 - y 0 ^ 2))) ∧ Tendsto y atTop (𝓝 0) := by
  set a := √(x 0 ^ 2 - y 0 ^ 2) with ha
  have hD : 0 ≤ x 0 ^ 2 - y 0 ^ 2 := by
    rw [sub_nonneg, ← sq_abs (y 0), ← neg_sq (x 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have ha2 : a ^ 2 = x 0 ^ 2 - y 0 ^ 2 := sq_sqrt hD
  set g : ℝ → ℝ := fun l => x (max l 0) with hg
  have hmono : Monotone g := fun l m hlm =>
    h.x_monotone (le_max_right l 0) (le_max_right m 0) (max_le_max_right 0 hlm)
  have hbdd : BddAbove (range g) :=
    ⟨-a, forall_mem_range.2 fun l => h.x_le h0 (le_max_right l 0)⟩
  obtain ⟨L, hgL⟩ : ∃ L, Tendsto g atTop (𝓝 L) := ⟨_, tendsto_atTop_ciSup hmono hbdd⟩
  have hxL : Tendsto x atTop (𝓝 L) := hgL.congr' <| by
    filter_upwards [eventually_ge_atTop 0] with l hl
    simp only [hg, max_eq_left hl]
  have hLa : L ≤ -a := le_of_tendsto' hgL fun l => h.x_le h0 (le_max_right l 0)
  -- the derivative of `x` has a limit, which has to vanish
  have hy2 : Tendsto (fun l => y l ^ 2) atTop (𝓝 (L ^ 2 - a ^ 2)) := by
    refine ((hxL.pow 2).sub_const (a ^ 2)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with l hl
    have := h.sq_sub_sq_eq (convex_Ici 0) hl self_mem_Ici
    linarith
  have h1 := tendsto_div_self_of_tendsto_deriv h.stiffness hy2
  have h2 : Tendsto (fun l => x l / l) atTop (𝓝 0) := hxL.div_atTop tendsto_id
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : L = -a := by
    have ha0 : 0 ≤ a := sqrt_nonneg _
    have h5 : (L - a) * (L + a) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 h5 with h6 | h6 <;> linarith
  refine ⟨h4 ▸ hxL, ?_⟩
  rw [h3] at hy2
  have h5 := hy2.sqrt
  rw [sqrt_zero] at h5
  simp only [sqrt_sq_eq_abs] at h5
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h5

/-- **Outside the low-temperature region the flow does not exist for all scales**: if
`x(0) > -|y(0)|` and `y(0) ≠ 0`, there is no solution on `[0, ∞)`. -/
theorem not_global (h0 : -|y 0| < x 0) (hy : y 0 ≠ 0) :
    ¬IsKosterlitzThoulessFlow x y (Ici 0) := by
  intro h
  have hinv : ∀ l, 0 ≤ l → x l ^ 2 - y l ^ 2 = x 0 ^ 2 - y 0 ^ 2 := fun l hl =>
    h.sq_sub_sq_eq (convex_Ici 0) hl self_mem_Ici
  rcases lt_or_ge (x 0 ^ 2) (y 0 ^ 2) with hc | hc
  · -- `x² - y² = -c²`: `arctan (x/c)` grows linearly
    set c := √(y 0 ^ 2 - x 0 ^ 2) with hcd
    have hc0 : 0 < c := sqrt_pos.2 (sub_pos.2 hc)
    have hc2 : c ^ 2 = y 0 ^ 2 - x 0 ^ 2 := sq_sqrt (sub_pos.2 hc).le
    have hd : ∀ l ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun l => arctan (x l / c) - c * l) 0 (Ici 0) l := fun l hl => by
      have h1 := (((h.stiffness l hl).div_const c).arctan).sub
        ((hasDerivWithinAt_id l _).const_mul c)
      refine h1.congr_deriv ?_
      have e : y l ^ 2 = x l ^ 2 + c ^ 2 := by
        have := hinv l hl
        linarith
      have : 0 < x l ^ 2 + c ^ 2 := by positivity
      rw [e]
      field_simp
      ring
    set L : ℝ := π / c with hL
    have hL0 : 0 ≤ L := (div_pos pi_pos hc0).le
    have hb := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun _ _ => by rw [norm_zero]) self_mem_Ici hL0
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, mul_zero, sub_zero, hL,
      mul_div_cancel₀ _ hc0.ne'] at hb
    linarith [arctan_lt_pi_div_two (x (π / c) / c), neg_pi_div_two_lt_arctan (x 0 / c)]
  · -- `x² ≥ y²`: then `x` is positive, and `1 / x` decreases linearly
    have hx0 : 0 < x 0 := by
      have h1 : |y 0| ≤ |x 0| := sq_le_sq.1 hc
      rcases lt_or_ge 0 (x 0) with h2 | h2
      · exact h2
      · rw [abs_of_nonpos h2] at h1
        linarith
    have hxl : ∀ l ∈ Ici (0 : ℝ), x 0 ≤ x l := fun l hl => h.x_monotone self_mem_Ici hl hl
    set κ : ℝ := y 0 ^ 2 / x 0 ^ 2 with hκ
    have hκ0 : 0 < κ := by positivity
    have hanti : AntitoneOn (fun l => (x l)⁻¹ + κ * l) (Ici 0) := by
      have hd : ∀ l ∈ Ici (0 : ℝ), HasDerivWithinAt (fun l => (x l)⁻¹ + κ * l)
          (-(y l ^ 2) / x l ^ 2 + κ * 1) (Ici 0) l := fun l hl =>
        ((h.stiffness l hl).inv (hx0.trans_le (hxl l hl)).ne').add
          ((hasDerivWithinAt_id l _).const_mul κ)
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun l hl => (hd l hl).continuousWithinAt)
        (fun l hl => (hd l (interior_subset hl)).mono interior_subset) fun l hl => ?_
      have hl' := interior_subset hl
      have hxp : 0 < x l := hx0.trans_le (hxl l hl')
      have h1 : κ * x l ^ 2 ≤ y l ^ 2 := by
        have h2 : x 0 ^ 2 ≤ x l ^ 2 := pow_le_pow_left₀ hx0.le (hxl l hl') 2
        have h3 := hinv l hl'
        have h4 : κ ≤ 1 := (div_le_one (by positivity)).2 hc
        have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h4)
        have h6 : κ * x 0 ^ 2 = y 0 ^ 2 := div_mul_cancel₀ _ (by positivity)
        linarith
      rw [mul_one, neg_div, neg_add_nonpos_iff, le_div_iff₀ (by positivity)]
      exact h1
    have hL : 0 ≤ (x 0)⁻¹ / κ := by positivity
    have h1 := hanti self_mem_Ici hL hL
    simp only [mul_zero, add_zero] at h1
    rw [mul_div_cancel₀ _ hκ0.ne'] at h1
    have h2 := inv_pos.2 (hx0.trans_le (hxl _ hL))
    linarith

end IsKosterlitzThoulessFlow

/-- **Solutions for all scales** exist for all initial values with `x₀ ≤ -|y₀|`. -/
theorem exists_isKosterlitzThoulessFlow {x₀ y₀ : ℝ} (h0 : x₀ ≤ -|y₀|) :
    ∃ x y, IsKosterlitzThoulessFlow x y (Ici 0) ∧ x 0 = x₀ ∧ y 0 = y₀ := by
  have hx0 : x₀ ≤ 0 := h0.trans (neg_nonpos.2 (abs_nonneg _))
  by_cases hy : y₀ = 0
  · refine ⟨fun _ => x₀, fun _ => 0, ⟨fun l _ => ?_, fun l _ => ?_⟩, rfl, hy.symm⟩
    · exact (hasDerivWithinAt_const l _ x₀).congr_deriv (by ring)
    · exact (hasDerivWithinAt_const l _ (0 : ℝ)).congr_deriv (by ring)
  have hx0' : x₀ < 0 := h0.trans_lt (neg_neg_of_pos (abs_pos.2 hy))
  have hsq : y₀ ^ 2 ≤ x₀ ^ 2 := by
    rw [← sq_abs y₀, ← neg_sq x₀]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  rcases hsq.eq_or_lt with heq | hlt
  · have hD : ∀ l : ℝ, 0 ≤ l → 1 - x₀ * l ≠ 0 := fun l hl => by
      have := mul_nonpos_of_nonpos_of_nonneg hx0 hl
      exact ne_of_gt (by linarith)
    have hd : ∀ (k l : ℝ), 0 ≤ l →
        HasDerivAt (fun l => k / (1 - x₀ * l)) (k * x₀ / (1 - x₀ * l) ^ 2) l := fun k l hl =>
      ((hasDerivAt_const l k).div (((hasDerivAt_id l).const_mul x₀).const_sub 1)
        (hD l hl)).congr_deriv (by simp only [id]; ring)
    refine ⟨fun l => x₀ / (1 - x₀ * l), fun l => y₀ / (1 - x₀ * l),
      ⟨fun l hl => ?_, fun l hl => ?_⟩, by simp, by simp⟩
    · refine (hd x₀ l hl).hasDerivWithinAt.congr_deriv ?_
      rw [div_pow, heq]
      ring
    · refine (hd y₀ l hl).hasDerivWithinAt.congr_deriv ?_
      rw [div_mul_div_comm, ← sq, mul_comm]
  · set a := √(x₀ ^ 2 - y₀ ^ 2) with had
    have ha0 : 0 < a := sqrt_pos.2 (sub_pos.2 hlt)
    have ha2 : a ^ 2 = x₀ ^ 2 - y₀ ^ 2 := sq_sqrt (sub_pos.2 hlt).le
    set φ := arsinh (a / |y₀|) with hφ
    have hφ0 : 0 < φ := arsinh_pos_iff.2 (div_pos ha0 (abs_pos.2 hy))
    have hsinh : sinh φ = a / |y₀| := sinh_arsinh _
    have hcosh : cosh φ = -x₀ / |y₀| := by
      have h1 : cosh φ ^ 2 = (-x₀ / |y₀|) ^ 2 := by
        rw [cosh_sq, hsinh, div_pow, div_pow, sq_abs, ha2, neg_sq]
        field_simp
        ring
      exact (sq_eq_sq₀ (cosh_pos _).le
        (div_nonneg (neg_nonneg.2 hx0) (abs_nonneg _))).1 h1
    have hS : ∀ l : ℝ, 0 ≤ l → sinh (a * l + φ) ≠ 0 := fun l hl =>
      (sinh_pos_iff.2 (add_pos_of_nonneg_of_pos (mul_nonneg ha0.le hl) hφ0)).ne'
    have hlin : ∀ l : ℝ, HasDerivAt (fun l => a * l + φ) a l := fun l => by
      simpa using ((hasDerivAt_id l).const_mul a).add_const φ
    have hay : (y₀ * sinh φ) ^ 2 = a ^ 2 := by
      rw [hsinh, mul_pow, div_pow, sq_abs]
      field_simp
    refine ⟨fun l => -a * cosh (a * l + φ) / sinh (a * l + φ),
      fun l => y₀ * sinh φ / sinh (a * l + φ), ⟨fun l hl => ?_, fun l hl => ?_⟩, ?_, ?_⟩
    · have h1 := (((hlin l).cosh).const_mul (-a)).div ((hlin l).sinh) (hS l hl)
      refine h1.hasDerivWithinAt.congr_deriv ?_
      rw [div_pow, hay]
      congr 1
      linear_combination (a ^ 2) * (cosh_sq_sub_sinh_sq (a * l + φ))
    · have h1 := (hasDerivAt_const l (y₀ * sinh φ)).div ((hlin l).sinh) (hS l hl)
      refine h1.hasDerivWithinAt.congr_deriv ?_
      have := hS l hl
      field_simp
      ring
    · simp only [mul_zero, zero_add]
      rw [hsinh, hcosh]
      have h1 : |y₀| ≠ 0 := abs_ne_zero.2 hy
      have := ha0.ne'
      field_simp
    · simp only [mul_zero, zero_add]
      exact mul_div_cancel_right₀ _ (by rw [hsinh]; exact (div_pos ha0 (abs_pos.2 hy)).ne')

/-! ### Above the transition -/

/-- The solution with `y² - x² = c²`: `x = c tan (c l + φ)`, `y = c / cos (c l + φ)`, as long as
the angle stays between `-π/2` and `π/2`. -/
theorem isKosterlitzThoulessFlow_tan (c φ : ℝ) :
    IsKosterlitzThoulessFlow (fun l => c * tan (c * l + φ)) (fun l => c / cos (c * l + φ))
      {l | c * l + φ ∈ Ioo (-(π / 2)) (π / 2)} := by
  have hlin : ∀ l : ℝ, HasDerivAt (fun l => c * l + φ) c l := fun l => by
    simpa using ((hasDerivAt_id l).const_mul c).add_const φ
  constructor
  · intro l hl
    have hcos := (cos_pos_of_mem_Ioo hl).ne'
    refine (((hasDerivAt_tan hcos).comp l (hlin l)).const_mul c).hasDerivWithinAt.congr_deriv ?_
    ring
  · intro l hl
    have hcos := (cos_pos_of_mem_Ioo hl).ne'
    refine ((hasDerivAt_const l c).div ((hlin l).cos) hcos).hasDerivWithinAt.congr_deriv ?_
    rw [tan_eq_sin_div_cos]
    ring

/-- **The scale needed to pass the region of weak coupling**: from `x = -1` to `x = 1` it is
`(2/c) arctan (1/c)`, where `c² = y² - x²`. -/
theorem IsKosterlitzThoulessFlow.transit_scale {l₁ l₂ c : ℝ}
    (h : IsKosterlitzThoulessFlow x y (Icc l₁ l₂)) (hl : l₁ ≤ l₂) (hc : 0 < c)
    (hinv : y l₁ ^ 2 - x l₁ ^ 2 = c ^ 2) (h1 : x l₁ = -1) (h2 : x l₂ = 1) :
    l₂ - l₁ = 2 / c * arctan (1 / c) := by
  have hm₁ : l₁ ∈ Icc l₁ l₂ := left_mem_Icc.2 hl
  have hm₂ : l₂ ∈ Icc l₁ l₂ := right_mem_Icc.2 hl
  have hd : ∀ l ∈ Icc l₁ l₂,
      HasDerivWithinAt (fun l => arctan (x l / c) - c * l) 0 (Icc l₁ l₂) l := fun l hlm => by
    have h3 := (((h.stiffness l hlm).div_const c).arctan).sub
      ((hasDerivWithinAt_id l _).const_mul c)
    refine h3.congr_deriv ?_
    have e : y l ^ 2 = x l ^ 2 + c ^ 2 := by
      have := h.sq_sub_sq_eq (convex_Icc _ _) hlm hm₁
      linarith
    have : 0 < x l ^ 2 + c ^ 2 := by positivity
    rw [e]
    field_simp
    ring
  have hb := (convex_Icc l₁ l₂).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun _ _ => by rw [norm_zero]) hm₁ hm₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, h1, h2, neg_div, arctan_neg] at hb
  field_simp at hb ⊢
  linarith

/-- The correlation length `ξ = e^{l}`, with `l` the scale needed to pass from `x = -1` to
`x = 1`. -/
noncomputable def ktCorrelationLength (c : ℝ) : ℝ := exp (2 / c * arctan (1 / c))

private theorem tendsto_arctan_one_div :
    Tendsto (fun c => arctan (1 / c)) (𝓝[>] 0) (𝓝 (π / 2)) := by
  have h := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  exact h.congr fun c => by rw [Function.comp_apply, one_div]

/-- **`log ξ ~ π / c`**. -/
theorem tendsto_mul_log_ktCorrelationLength :
    Tendsto (fun c => c * log (ktCorrelationLength c)) (𝓝[>] 0) (𝓝 π) := by
  have h := tendsto_arctan_one_div.const_mul 2
  rw [mul_div_cancel₀ π two_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  rw [ktCorrelationLength, log_exp]
  field_simp

/-- **Faster than any power**: with `c² = κ (T - T_c)` and `t = T - T_c`, the product `ξ t^p`
tends to infinity for every `p`. -/
theorem tendsto_ktCorrelationLength_mul_pow {κ : ℝ} (hκ : 0 < κ) (p : ℝ) :
    Tendsto (fun t => ktCorrelationLength (√(κ * t)) * t ^ p) (𝓝[>] 0) atTop := by
  have hc : Tendsto (fun t => √(κ * t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun t => √(κ * t) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact sqrt_pos.2 (mul_pos hκ ht)
  -- in the variable `u = 1/√(κ t)`
  have hu : Tendsto (fun t => (√(κ * t))⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.comp hc
  have hmain := (tendsto_exp_mul_div_rpow_atTop (2 * p) 1 one_pos).comp hu
  refine tendsto_atTop_mono' _ ?_ (hmain.atTop_mul_const (rpow_pos_of_pos hκ (-p)))
  have h1 := (tendsto_arctan_one_div.comp hc).eventually
    (lt_mem_nhds (show (1 : ℝ) / 2 < π / 2 by linarith [two_le_pi]))
  filter_upwards [h1, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  have hct : 0 < √(κ * t) := sqrt_pos.2 (mul_pos hκ ht0)
  have e : (√(κ * t))⁻¹ ^ (2 * p) = (κ * t) ^ (-p) := by
    rw [sqrt_eq_rpow, ← rpow_neg (mul_pos hκ ht0).le, ← rpow_mul (mul_pos hκ ht0).le]
    ring_nf
  have e2 : exp (1 * (√(κ * t))⁻¹) / (√(κ * t))⁻¹ ^ (2 * p) * κ ^ (-p)
      = exp (√(κ * t))⁻¹ * t ^ p := by
    rw [one_mul, e, mul_rpow hκ.le ht0.le, rpow_neg ht0.le]
    have := (rpow_pos_of_pos hκ (-p)).ne'
    field_simp
  rw [Function.comp_apply, e2, ktCorrelationLength]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (rpow_nonneg ht0.le p)
  have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ arctan (1 / √(κ * t)) from ht.le)
    (div_pos two_pos hct).le
  refine le_trans (le_of_eq ?_) h2
  field_simp

/-! ### The universal jump -/

namespace IsKosterlitzThoulessFlow

/-- The stiffness `K = (2 - x)/π` of the large scales is `(2 + √(x(0)² - y(0)²))/π`. -/
theorem tendsto_stiffness (h : IsKosterlitzThoulessFlow x y (Ici 0)) (h0 : x 0 ≤ -|y 0|) :
    Tendsto (fun l => (2 - x l) / π) atTop (𝓝 ((2 + √(x 0 ^ 2 - y 0 ^ 2)) / π)) := by
  have h1 := ((h.tendsto_of_le h0).1.const_sub 2).div_const π
  rwa [sub_neg_eq_add] at h1

/-- In the low-temperature phase the renormalized stiffness is at least `2/π`. -/
theorem two_div_pi_le_stiffness (h : IsKosterlitzThoulessFlow x y (Ici 0)) (h0 : x 0 ≤ -|y 0|)
    {K : ℝ} (hK : Tendsto (fun l => (2 - x l) / π) atTop (𝓝 K)) : 2 / π ≤ K := by
  rw [tendsto_nhds_unique hK (h.tendsto_stiffness h0)]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sqrt_nonneg _)) pi_pos.le

/-- **The universal jump** (Nelson and Kosterlitz): at the transition, `x(0) = -|y(0)|`, the
renormalized stiffness is `2/π`, whatever the initial values. -/
theorem universal_jump (h : IsKosterlitzThoulessFlow x y (Ici 0)) (h0 : x 0 = -|y 0|) :
    Tendsto (fun l => (2 - x l) / π) atTop (𝓝 (2 / π)) := by
  have h1 := h.tendsto_stiffness h0.le
  have e : x 0 ^ 2 - y 0 ^ 2 = 0 := by rw [h0, neg_sq, sq_abs, sub_self]
  rwa [e, sqrt_zero, add_zero] at h1

end IsKosterlitzThoulessFlow

end PhysicsMath.StatisticalMechanics.RenormalizationGroup
