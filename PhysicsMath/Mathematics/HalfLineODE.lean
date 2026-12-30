module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differential equations on the half line `[0, ∞)`

Facts for equations that hold from the initial time `0` on, with one-sided derivatives there.
Pure analysis; no physical assumption is used.

## Main results
- `eq_mul_exp_of_hasDerivWithinAt`: the solution of `w' = c(l) w` is `w 0 exp (∫ c)`
- `eq_of_hasDerivWithinAt_eq_zero`: a function with vanishing derivative is constant
- `tendsto_div_self_of_tendsto_deriv`: if `f' → L`, then `f(l) / l → L`
- `le_of_deriv_nonpos_above`: a function that does not increase above a level stays below it
- `norm_sub_cexp_le_of_deriv`: a forced oscillation stays close to the free one
- `hasDerivWithinAt_rescale`: the derivative after a change of the unit of time
-/

@[expose] public section

open Real Set Filter Asymptotics
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The solution of the linear equation `w' = c w` on `[0, ∞)`. The coefficient is continued
constantly to negative times. -/
theorem eq_mul_exp_of_hasDerivWithinAt {c w : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    (hw : ∀ l ∈ Ici (0 : ℝ), HasDerivWithinAt w (c l * w l) (Ici 0) l) {l : ℝ} (hl : 0 ≤ l) :
    w l = w 0 * exp (∫ t in (0 : ℝ)..l, c (max t 0)) := by
  have hc' : Continuous fun t => c (max t 0) :=
    hc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  set F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, c (max t 0) with hF
  have hd : ∀ s, HasDerivAt F (c (max s 0)) s := fun s =>
    (hc'.integral_hasStrictDerivAt 0 s).hasDerivAt
  have h : ∀ s ∈ Icc 0 l, w s * exp (-F s) = w 0 * exp (-F 0) := by
    refine constant_of_has_deriv_right_zero (ContinuousOn.mul (fun s hs => ?_)
      (continuous_iff_continuousAt.2 fun s => (hd s).continuousAt).neg.rexp.continuousOn)
      fun s hs => ?_
    · exact ((hw s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
    have h := ((hw s hs.1).mono (Ici_subset_Ici.2 hs.1)).mul (hd s).neg.exp.hasDerivWithinAt
    refine h.congr_deriv ?_
    rw [max_eq_left hs.1, Pi.neg_apply]
    ring
  have h1 := h l (right_mem_Icc.2 hl)
  have h0 : F 0 = 0 := intervalIntegral.integral_same
  rw [h0, neg_zero, exp_zero, mul_one, exp_neg, ← div_eq_mul_inv,
    div_eq_iff (exp_pos _).ne'] at h1
  exact h1

/-- A function whose derivative within a convex set vanishes is constant on it. -/
theorem eq_of_hasDerivWithinAt_eq_zero {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ k ∈ s, HasDerivWithinAt f 0 s k) {l m : ℝ} (hl : l ∈ s) (hm : m ∈ s) : f l = f m := by
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf
    (fun _ _ => by rw [norm_zero]) hm hl
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h

/-- If the derivative tends to `L`, the function grows like `L l`. -/
theorem tendsto_div_self_of_tendsto_deriv {f f' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ l ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' l) (Ici 0) l)
    (h : Tendsto f' atTop (𝓝 L)) : Tendsto (fun l => f l / l) atTop (𝓝 L) := by
  have ho : (fun l => f l - L * l) =o[atTop] fun l => l := by
    refine isLittleO_iff.2 fun e he => ?_
    obtain ⟨A, hA⟩ := eventually_atTop.1
      ((h.eventually (Metric.closedBall_mem_nhds L (half_pos he))).and (eventually_ge_atTop 0))
    have hA0 : 0 ≤ A := (hA A le_rfl).2
    have hbound : ∀ l, A ≤ l → ‖(f l - L * l) - (f A - L * A)‖ ≤ e / 2 * ‖l - A‖ := by
      intro l hl
      refine (convex_Ici A).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun s => f' s - L) (f := fun s => f s - L * s) (fun s hs => ?_) (fun s hs => ?_)
        self_mem_Ici hl
      · have h1 := (hf s (hA0.trans hs)).mono (Ici_subset_Ici.2 hA0)
        have h2 := ((hasDerivAt_id s).const_mul L).hasDerivWithinAt (s := Ici A)
        exact (h1.sub h2).congr_deriv (by rw [mul_one])
      · have h1 := (hA s hs).1
        rwa [dist_eq_norm] at h1
    filter_upwards [eventually_ge_atTop A,
      eventually_ge_atTop (2 * ‖f A - L * A‖ / e)] with l hl hl2
    have h1 := hbound l hl
    have h2 := norm_le_norm_add_norm_sub' (f l - L * l) (f A - L * A)
    rw [norm_eq_abs (l - A), abs_of_nonneg (sub_nonneg.2 hl)] at h1
    rw [norm_eq_abs l, abs_of_nonneg (hA0.trans hl)]
    rw [div_le_iff₀ he] at hl2
    have h3 := mul_nonneg he.le hA0
    linarith
  have h0 := ho.tendsto_div_nhds_zero.add_const L
  rw [zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  field_simp
  ring

/-- A function that has a limit and whose derivative has a limit: the latter limit is zero. -/
theorem eq_zero_of_tendsto_of_tendsto_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ l, HasDerivAt f (f' l) l) (ha : Tendsto f atTop (𝓝 a))
    (hb : Tendsto f' atTop (𝓝 b)) : b = 0 :=
  tendsto_nhds_unique (tendsto_div_self_of_tendsto_deriv (fun l _ => (hf l).hasDerivWithinAt) hb)
    (ha.div_atTop tendsto_id)

/-- A function that does not increase above the level `M` stays below it. -/
theorem le_of_deriv_nonpos_above {f f' : ℝ → ℝ} {M t : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (h0 : f 0 ≤ M)
    (hneg : ∀ t, 0 ≤ t → M < f t → f' t ≤ 0) (ht : 0 ≤ t) : f t ≤ M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (1 + t) with hδ
  have hδ0 : 0 < δ := div_pos hε (by linarith)
  have hB : ∀ s : ℝ, HasDerivAt (fun s => M + δ * (1 + s)) δ s := fun s => by
    simpa using (((hasDerivAt_id s).const_add 1).const_mul δ).const_add M
  have := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t) (f := f) (f' := f')
    (B := fun s => M + δ * (1 + s)) (B' := fun _ => δ)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (by simpa using h0.trans (le_add_of_nonneg_right hδ0.le)) hB
    (fun s hs he => by
      refine (hneg s hs.1 ?_).trans_lt hδ0
      rw [he]
      exact lt_add_of_pos_right M (mul_pos hδ0 (by linarith [hs.1])))
    (right_mem_Icc.2 ht)
  rwa [hδ, div_mul_cancel₀ ε (by linarith : (1 : ℝ) + t ≠ 0)] at this

/-- A solution of `g' = iω g + e` with `g 0 = 1` and `‖e‖ ≤ C` stays within `C t` of the free
oscillation `e^{iωt}`. -/
theorem norm_sub_cexp_le_of_deriv {g e : ℝ → ℂ} {ω C t : ℝ}
    (hg : ∀ s, HasDerivAt g (ω * Complex.I * g s + e s) s) (h0 : g 0 = 1)
    (he : ∀ s, 0 ≤ s → ‖e s‖ ≤ C) (ht : 0 ≤ t) :
    ‖g t - Complex.exp (ω * t * Complex.I)‖ ≤ C * t := by
  set D : ℝ → ℂ := fun s => Complex.exp (-(ω * s * Complex.I)) * g s with hD
  have hDd : ∀ s : ℝ, HasDerivAt D (Complex.exp (-(ω * s * Complex.I)) * e s) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp (-(ω * s * Complex.I)))
        (Complex.exp (-(ω * s * Complex.I)) * -(ω * Complex.I)) s := by
      simpa using (((hasDerivAt_id (s : ℂ)).const_mul (ω : ℂ)).mul_const Complex.I).neg.cexp
        |>.comp_ofReal
    refine (h1.mul (hg s)).congr_deriv ?_
    ring
  have hbound := norm_image_sub_le_of_norm_deriv_le_segment' (f := D) (a := 0) (b := t)
    (f' := fun s => Complex.exp (-(ω * s * Complex.I)) * e s) (C := C)
    (fun s _ => (hDd s).hasDerivWithinAt) (fun s hs => by
      have h1 : ‖Complex.exp (-(ω * s * Complex.I))‖ = 1 := by
        rw [← Complex.ofReal_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, h1, one_mul]
      exact he s hs.1) t ⟨ht, le_rfl⟩
  have hD0 : D 0 = 1 := by
    simp only [hD, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, h0,
      mul_one]
  have h1 : Complex.exp (ω * t * Complex.I) * Complex.exp (-(ω * t * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : g t - Complex.exp (ω * t * Complex.I)
      = Complex.exp (ω * t * Complex.I) * (D t - 1) := by
    simp only [hD]
    linear_combination (-g t) * h1
  have h3 : ‖Complex.exp (ω * t * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [h2, norm_mul, h3, one_mul, ← hD0]
  rwa [sub_zero] at hbound

/-- The derivative on the half line after a change of the unit of time. -/
theorem hasDerivWithinAt_rescale {f : ℝ → ℝ} {c f' τ : ℝ} (hc : 0 ≤ c)
    (h : HasDerivWithinAt f f' (Ici 0) (τ * c)) :
    HasDerivWithinAt (fun τ => f (τ * c)) (f' * c) (Ici 0) τ :=
  h.comp τ (((hasDerivAt_id τ).mul_const c).congr_deriv (one_mul c)).hasDerivWithinAt
    fun _ ht => mul_nonneg ht hc

end PhysicsMath.Mathematics
