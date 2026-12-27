module

public import PhysicsMath.Mathematics.BoseIntegrals
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The functions of the energy and heat capacity of an oscillator

`bosePhi x = x/(eˣ - 1)` and `oscillatorHeat x = x² eˣ/(eˣ - 1)²`, both with the value one at zero.

## Main results
- `continuous_bosePhi`, `continuous_oscillatorHeat`
- `oscillatorHeat_le_one`, `antitoneOn_oscillatorHeat`
- `integrableOn_and_integral_pow_mul_oscillatorHeat`: `∫₀^∞ x^(n-1) h(x) dx = (n+1)! ζ(n+1)`
  for `n ≥ 1`
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `x/(eˣ - 1)`, with the value one at `x = 0`: the mean energy of an oscillator of quantum `x T`
in units of `T`. -/
noncomputable def bosePhi (x : ℝ) : ℝ := if x = 0 then 1 else x / (exp x - 1)

/-- `x² eˣ/(eˣ - 1)²`, with the value one at `x = 0`: the heat capacity of an oscillator of quantum
`x T`. -/
noncomputable def oscillatorHeat (x : ℝ) : ℝ := bosePhi x ^ 2 * exp x

@[simp] theorem bosePhi_zero : bosePhi 0 = 1 := ite_eq_left rfl

@[simp] theorem oscillatorHeat_zero : oscillatorHeat 0 = 1 := by simp [oscillatorHeat]

theorem oscillatorHeat_of_ne {x : ℝ} (hx : x ≠ 0) :
    oscillatorHeat x = x ^ 2 * exp x / (exp x - 1) ^ 2 := by
  rw [oscillatorHeat, bosePhi, ite_eq_right hx, div_pow, div_mul_eq_mul_div]

private theorem exp_sub_one_ne {x : ℝ} (hx : x ≠ 0) : exp x - 1 ≠ 0 := by
  rw [Ne, sub_eq_zero, exp_eq_one_iff]
  exact hx

theorem continuous_bosePhi : Continuous bosePhi := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have h : Tendsto (slope exp 0) (𝓝[≠] 0) (𝓝 1) := by
      simpa using hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_exp 0)
    have h' := h.inv₀ one_ne_zero
    rw [inv_one] at h'
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, bosePhi_zero]
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, inv_div, exp_zero, sub_zero]
    exact (ite_eq_right (show y ≠ 0 from hy)).symm
  · have h : ContinuousAt (fun y => y / (exp y - 1)) x :=
      continuousAt_id.div (continuous_exp.continuousAt.sub continuousAt_const) (exp_sub_one_ne hx)
    refine h.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [bosePhi, ite_eq_right hy]

theorem continuous_oscillatorHeat : Continuous oscillatorHeat :=
  (continuous_bosePhi.pow 2).mul continuous_exp

theorem oscillatorHeat_nonneg (x : ℝ) : 0 ≤ oscillatorHeat x :=
  mul_nonneg (sq_nonneg _) (exp_pos x).le

theorem oscillatorHeat_pos (x : ℝ) : 0 < oscillatorHeat x := by
  refine mul_pos (sq_pos_of_ne_zero ?_) (exp_pos x)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [bosePhi, ite_eq_right hx]
    exact div_ne_zero hx (exp_sub_one_ne hx)

/-- `h(x) = (y/sinh y)²` with `y = x/2`. -/
theorem oscillatorHeat_eq_sinh {x : ℝ} (hx : x ≠ 0) :
    oscillatorHeat x = (x / 2 / sinh (x / 2)) ^ 2 := by
  have h1 : exp x = exp (x / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
  have h2 := exp_sub_one_ne hx
  rw [h1] at h2
  rw [oscillatorHeat_of_ne hx, sinh_eq, exp_neg, h1]
  have h3 := (exp_pos (x / 2)).ne'
  generalize exp (x / 2) = u at h2 h3 ⊢
  field_simp

theorem oscillatorHeat_le_one (x : ℝ) : oscillatorHeat x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [oscillatorHeat_eq_sinh hx, sq_le_one_iff_abs_le_one, abs_div, abs_sinh]
    have h : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
    exact div_le_one_of_le₀ (self_le_sinh_iff.2 (abs_nonneg _)) (sinh_nonneg_iff.2 (abs_nonneg _))

private theorem antitoneOn_div_sinh : AntitoneOn (fun y => y / sinh y) (Ioi 0) := by
  have hk : MonotoneOn (fun y => y * cosh y - sinh y) (Ici 0) := by
    have hd : ∀ y : ℝ, HasDerivAt (fun y => y * cosh y - sinh y) (y * sinh y) y := fun y =>
      (((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)).congr_deriv
        (by simp only [id_eq]; ring)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
      (fun y _ => (hd y).hasDerivWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    exact mul_nonneg (le_of_lt hy) (sinh_pos_iff.2 hy).le
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun y => y / sinh y)
      ((1 * sinh y - y * cosh y) / sinh y ^ 2) y := fun y hy =>
    (hasDerivAt_id y).div (hasDerivAt_sinh y) (sinh_pos_iff.2 hy).ne'
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) fun y hy => ?_
  rw [interior_Ioi] at hy
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have := hk self_mem_Ici (le_of_lt hy : (0 : ℝ) ≤ y) (le_of_lt hy)
  simp only [zero_mul, sinh_zero, sub_zero] at this
  linarith

/-- The heat capacity of an oscillator decreases with its quantum. -/
theorem antitoneOn_oscillatorHeat : AntitoneOn oscillatorHeat (Ici 0) := by
  intro a ha b hb hab
  rcases (mem_Ici.1 ha).eq_or_lt with rfl | ha'
  · rw [oscillatorHeat_zero]
    exact oscillatorHeat_le_one b
  have hb' : 0 < b := ha'.trans_le hab
  rw [oscillatorHeat_eq_sinh ha'.ne', oscillatorHeat_eq_sinh hb'.ne']
  refine pow_le_pow_left₀ (div_nonneg (by positivity) (sinh_nonneg_iff.2 (by positivity))) ?_ 2
  exact antitoneOn_div_sinh (half_pos ha') (half_pos hb') (by linarith)

/-- `h(x) → 0` faster than every power: `x^n h(x) → 0`. -/
theorem tendsto_pow_mul_oscillatorHeat (n : ℕ) :
    Tendsto (fun x => x ^ n * oscillatorHeat x) atTop (𝓝 0) := by
  have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 2)
  have h2 : Tendsto (fun x : ℝ => (1 - exp (-x)) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
    (tendsto_const_nhds.sub tendsto_exp_neg_atTop_nhds_zero).pow 2
  have h := h1.div h2 (by norm_num)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h3 := exp_sub_one_ne hx.ne'
  have h4 := (exp_pos x).ne'
  rw [Pi.div_apply, oscillatorHeat_of_ne hx.ne', exp_neg]
  generalize exp x = y at h3 h4 ⊢
  field_simp
  ring

/-- `∫₀^∞ x^(n-1) h(x) dx = (n+1)! ζ(n+1)` for `n ≥ 1`, and the integrand is integrable. -/
theorem integrableOn_and_integral_pow_mul_oscillatorHeat {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun x => x ^ (n - 1) * oscillatorHeat x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ (n - 1) * oscillatorHeat x
        = (n + 1).factorial * ∑' k : ℕ, 1 / (k : ℝ) ^ (n + 1) := by
  set f : ℝ → ℝ := fun x => x ^ (n - 1) * oscillatorHeat x with hf
  set g : ℝ → ℝ := fun x => x ^ n / (exp x - 1) with hg
  set F : ℝ → ℝ := fun x => -(x ^ n * bosePhi x) with hF
  set Z : ℝ := ∑' k : ℕ, 1 / (k : ℝ) ^ (n + 1)
  have hn1 : (1 : ℝ) < n + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- the Bose integral
  have hgint : ∫ x in Ioi (0 : ℝ), g x = n.factorial * Z := by
    have h := integral_rpow_div_exp_sub_one hn1
    rw [add_sub_cancel_right, Gamma_nat_eq_factorial] at h
    simp only [rpow_natCast] at h
    have e : ∀ k : ℕ, (k : ℝ) ^ ((n : ℝ) + 1) = (k : ℝ) ^ (n + 1) := fun k => by
      rw [← rpow_natCast, Nat.cast_add, Nat.cast_one]
    simpa only [e] using h
  have hZ : 0 < Z := by
    have hs : Summable fun k : ℕ => 1 / (k : ℝ) ^ (n + 1) :=
      summable_one_div_nat_pow.2 (by omega)
    exact hs.tsum_pos (fun k => by positivity) 1 (by simp)
  have hgi : IntegrableOn g (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at hgint
    have : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    exact (mul_pos this hZ).ne hgint
  -- `F' = f - (n+1) g`
  have hFeq : ∀ x, x ≠ 0 → F x = -(x ^ (n + 1) / (exp x - 1)) := fun x hx => by
    simp only [hF, bosePhi, ite_eq_right hx]
    ring
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (f x - (n + 1) * g x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have he := exp_sub_one_ne hx0
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ (n + 1) / (exp x - 1)))
        (-((((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1) * (exp x - 1) - x ^ (n + 1) * exp x)
          / (exp x - 1) ^ 2)) x :=
      ((hasDerivAt_pow (n + 1) x).div ((hasDerivAt_exp x).sub_const 1) he).neg
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
      exact hFeq y hy
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [hf, hg, oscillatorHeat_of_ne hx0, add_tsub_cancel_right]
      push_cast
      field_simp
      ring
  have hFc : Continuous F := ((continuous_pow n).mul continuous_bosePhi).neg
  have hF0 : F 0 = 0 := by simp [hF, zero_pow (by omega : n ≠ 0)]
  have hFtop : Tendsto F atTop (𝓝 0) := by
    have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)
    have h2 : Tendsto (fun x : ℝ => 1 - exp (-x)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_exp_neg_atTop_nhds_zero
    have h := (h1.div h2 (by norm_num)).neg
    rw [zero_div, neg_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h3 := exp_sub_one_ne hx.ne'
    have h4 := (exp_pos x).ne'
    rw [Pi.div_apply, hFeq x hx.ne', exp_neg]
    generalize exp x = y at h3 h4 ⊢
    field_simp
  -- integrate from `0` to `R`
  have hfc : Continuous f := (continuous_pow _).mul continuous_oscillatorHeat
  have hftc : ∀ R : ℝ, 0 ≤ R →
      ∫ x in (0 : ℝ)..R, f x = F R + (n + 1) * ∫ x in (0 : ℝ)..R, g x := by
    intro R hR
    have hgR : IntervalIntegrable g volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 (hgi.mono_set Ioc_subset_Ioi_self)
    have hfR : IntervalIntegrable f volume 0 R := hfc.intervalIntegrable 0 R
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hFc.continuousOn
      (fun x hx => hd x hx.1) (hfR.sub (hgR.const_mul _))
    rw [intervalIntegral.integral_sub hfR (hgR.const_mul _), intervalIntegral.integral_const_mul,
      hF0, sub_zero] at h
    linarith
  have hlim : Tendsto (fun R => ∫ x in (0 : ℝ)..R, f x) atTop
      (𝓝 (0 + (n + 1) * ∫ x in Ioi (0 : ℝ), g x)) := by
    refine Tendsto.congr' ?_
      (hFtop.add ((intervalIntegral_tendsto_integral_Ioi 0 hgi tendsto_id).const_mul _))
    filter_upwards [eventually_ge_atTop 0] with R hR
    exact (hftc R hR).symm
  have hfi : IntegrableOn f (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (l := atTop) (b := id)
      (0 + (n + 1) * ∫ x in Ioi (0 : ℝ), g x) 0 (fun R => ?_) tendsto_id (hlim.congr' ?_)
    · exact hfc.integrableOn_Ioc
    · filter_upwards [eventually_ge_atTop 0] with R hR
      refine intervalIntegral.integral_congr fun x hx => ?_
      change x ∈ uIcc 0 R at hx
      rw [uIcc_of_le hR] at hx
      exact (Real.norm_of_nonneg
        (mul_nonneg (pow_nonneg hx.1 _) (oscillatorHeat_nonneg _))).symm
  refine ⟨hfi, ?_⟩
  rw [tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hfi tendsto_id) hlim, zero_add,
    hgint, Nat.factorial_succ]
  push_cast
  ring

end PhysicsMath.Mathematics
