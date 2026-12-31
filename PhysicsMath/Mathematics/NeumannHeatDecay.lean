module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.LayerCalculus
public import PhysicsMath.Mathematics.LayerInequalities

/-!
# The heat equation with a source between two insulating walls

For `∂_t z = D ∂_y² z + s` on `[-h, h]` with `∂_y z = 0` at both ends, the integral of `z` changes
by that of the source, and the deviation from the mean decays, by Poincaré's inequality. Pure
analysis; no physical assumption is used.

## Main results
- `integral_sq_le_of_integral_eq_zero_symm`: `∫ f² ≤ 4h² ∫ f'²` on `[-h, h]` for mean zero
- `IsNeumannHeat.hasDerivAt_integral`
- `IsNeumannHeat.energy_le_exp`, `IsNeumannHeat.energy_le_exp_of_source`
-/

@[expose] public section

open MeasureTheory Set Real intervalIntegral

namespace PhysicsMath.Mathematics

variable {D h : ℝ} {z s : ℝ → ℝ → ℝ}

/-- **Poincaré's inequality** on `[-h, h]` for a function with mean zero. -/
theorem integral_sq_le_of_integral_eq_zero_symm {f : ℝ → ℝ} (hh : 0 < h) (hf : ContDiff ℝ 1 f)
    (h0 : ∫ y in (-h)..h, f y = 0) :
    ∫ y in (-h)..h, f y ^ 2 ≤ 4 * h ^ 2 * ∫ y in (-h)..h, deriv f y ^ 2 := by
  have h2 : 2 * h ≠ 0 := (mul_pos two_pos hh).ne'
  have scale : ∀ F : ℝ → ℝ, ∫ x in (0 : ℝ)..1, F (2 * h * x + -h)
      = (2 * h)⁻¹ * ∫ y in (-h)..h, F y := by
    intro F
    rw [integral_comp_mul_add F h2, smul_eq_mul, mul_zero, zero_add, mul_one,
      show 2 * h + -h = h by ring]
  set g : ℝ → ℝ := fun x => f (2 * h * x + -h) with hg
  have gc : ContDiff ℝ 1 g := hf.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have gd : deriv g = fun x => 2 * h * deriv f (2 * h * x + -h) := by
    funext x
    have inner : HasDerivAt (fun x => 2 * h * x + -h) (2 * h) x := by
      simpa using ((hasDerivAt_id' x).const_mul (2 * h)).add_const (-h)
    have := ((hf.differentiable one_ne_zero _).hasDerivAt).comp x inner
    exact this.deriv.trans (mul_comm _ _)
  have key := integral_sq_le_of_integral_eq_zero gc (by
    simp only [hg]
    rw [scale f, h0, mul_zero])
  rw [gd] at key
  simp only [hg] at key
  rw [scale fun y => f y ^ 2, scale fun y => (2 * h * deriv f y) ^ 2] at key
  simp only [mul_pow, intervalIntegral.integral_const_mul] at key
  have := le_of_mul_le_mul_left (b := ∫ y in (-h)..h, f y ^ 2)
    (c := (2 * h) ^ 2 * ∫ y in (-h)..h, deriv f y ^ 2) (a := (2 * h)⁻¹)
    (by rw [mul_pow]; exact key) (inv_pos.2 (mul_pos two_pos hh))
  linear_combination this

/-- A solution of `∂_t z = D ∂_y² z + s` on `[-h, h]` for `t ≥ 0` with insulating ends. -/
structure IsNeumannHeat (D h : ℝ) (z s : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 (Function.uncurry z)
  continuous_source : Continuous (Function.uncurry s)
  eq : ∀ t, 0 ≤ t → ∀ y ∈ Icc (-h) h,
    deriv (fun r => z r y) t = D * deriv (deriv (z t)) y + s t y
  left : ∀ t, 0 ≤ t → deriv (z t) (-h) = 0
  right : ∀ t, 0 ≤ t → deriv (z t) h = 0

/-- The derivative in time of a jointly differentiable function, and its continuity. -/
theorem hasDerivAt_fst_of_contDiff {z : ℝ → ℝ → ℝ} (hz : ContDiff ℝ 1 (Function.uncurry z)) :
    Continuous (Function.uncurry fun t y => deriv (fun r => z r y) t) ∧
      ∀ t y, HasDerivAt (fun r => z r y) (deriv (fun r => z r y) t) t := by
  have d : ∀ t y, HasDerivAt (fun r => z r y)
      (fderiv ℝ (Function.uncurry z) (t, y) (1, 0)) t := fun t y => by
    have h := (hz.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t
      (f := fun r => (r, y)) ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
  refine ⟨?_, fun t y => (d t y).differentiableAt.hasDerivAt⟩
  have e : (Function.uncurry fun t y => deriv (fun r => z r y) t)
      = fun p => fderiv ℝ (Function.uncurry z) p (1, 0) :=
    funext fun p => (d p.1 p.2).deriv
  rw [e]
  exact (hz.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem contDiff_slice {n : ℕ∞} {z : ℝ → ℝ → ℝ} (hz : ContDiff ℝ n (Function.uncurry z))
    (t : ℝ) : ContDiff ℝ n (z t) :=
  hz.comp (contDiff_const.prodMk contDiff_id)

namespace IsNeumannHeat

variable (H : IsNeumannHeat D h z s)

include H in
private theorem integral_second_deriv {t : ℝ} (ht : 0 ≤ t) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    ∫ y in (-h)..h, w y * deriv (deriv (z t)) y
      = -∫ y in (-h)..h, deriv w y * deriv (z t) y := by
  have hz : ContDiff ℝ 2 (z t) := contDiff_slice (n := 2) H.contDiff t
  have hz' : ContDiff ℝ 1 (deriv (z t)) := hz.deriv' (n := 1)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ => (hw.differentiable one_ne_zero y).hasDerivAt)
    (fun y _ => (hz'.differentiable one_ne_zero y).hasDerivAt)
    ((hw.continuous_deriv le_rfl).intervalIntegrable _ _)
    ((hz'.continuous_deriv le_rfl).intervalIntegrable _ _), H.left t ht, H.right t ht]
  ring

include H in
/-- `∫ w ∂_t z = -D ∫ w' ∂_y z + ∫ w s` for every `C¹` function `w`. -/
private theorem integral_mul_deriv_time (hh : 0 ≤ h) {t : ℝ} (ht : 0 ≤ t) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) :
    ∫ y in (-h)..h, w y * deriv (fun r => z r y) t
      = -(D * ∫ y in (-h)..h, deriv w y * deriv (z t) y) + ∫ y in (-h)..h, w y * s t y := by
  have hz : ContDiff ℝ 2 (z t) := contDiff_slice (n := 2) H.contDiff t
  have hz'' : Continuous (deriv (deriv (z t))) :=
    (hz.deriv' (n := 1)).continuous_deriv le_rfl
  have hs : Continuous (s t) := H.continuous_source.comp (Continuous.prodMk_right t)
  have e : ∫ y in (-h)..h, w y * deriv (fun r => z r y) t
      = ∫ y in (-h)..h, (D * (w y * deriv (deriv (z t)) y) + w y * s t y) := by
    refine integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith)] at hy
    simp only [H.eq t ht y hy]
    ring
  have i1 : IntervalIntegrable (fun y => D * (w y * deriv (deriv (z t)) y)) volume (-h) h :=
    (continuous_const.mul (hw.continuous.mul hz'')).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => w y * s t y) volume (-h) h :=
    (hw.continuous.mul hs).intervalIntegrable _ _
  rw [e, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    H.integral_second_deriv ht hw, mul_neg]

include H in
/-- The integral of `z` changes by the integral of the source. -/
theorem hasDerivAt_integral (hh : 0 ≤ h) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun r => ∫ y in (-h)..h, z r y) (∫ y in (-h)..h, s t y) t := by
  obtain ⟨c, d⟩ := hasDerivAt_fst_of_contDiff (H.contDiff.of_le one_le_two)
  refine (hasDerivAt_intervalIntegral_of_continuous_uncurry H.contDiff.continuous c d (-h) h
    t).congr_deriv ?_
  have := H.integral_mul_deriv_time hh ht (w := fun _ => 1) contDiff_const
  simpa using this

/-- The squared deviation from the mean, integrated. -/
noncomputable def _root_.PhysicsMath.Mathematics.deviationEnergy (h : ℝ) (z : ℝ → ℝ → ℝ)
    (t : ℝ) : ℝ :=
  ∫ y in (-h)..h, (z t y - (∫ x in (-h)..h, z t x) / (2 * h)) ^ 2

include H in
/-- `d/dt ∫ (z - ⟨z⟩)² ≤ -(2D/4h²) ∫ (z - ⟨z⟩)² + 2 ∫ (z - ⟨z⟩) s`, with the Poincaré
constant; the bound keeps half of the decay for the source. -/
private theorem hasDerivAt_deviationEnergy (hD : 0 < D) (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) :
    ∃ e' R : ℝ, HasDerivAt (deviationEnergy h z) e' t ∧
      e' ≤ -(2 * (D / (4 * h ^ 2)) * deviationEnergy h z t) + 2 * R ∧
      R = ∫ y in (-h)..h, (z t y - (∫ x in (-h)..h, z t x) / (2 * h)) * s t y := by
  obtain ⟨c, d⟩ := hasDerivAt_fst_of_contDiff (H.contDiff.of_le one_le_two)
  have h2 : 2 * h ≠ 0 := (mul_pos two_pos hh).ne'
  set μ : ℝ → ℝ := fun r => (∫ x in (-h)..h, z r x) / (2 * h) with hμ
  set σ := (∫ x in (-h)..h, s t x) / (2 * h) with hσ
  have dμ : ∀ r, HasDerivAt μ ((∫ x in (-h)..h, deriv (fun r => z r x) r) / (2 * h)) r :=
    fun r => (hasDerivAt_intervalIntegral_of_continuous_uncurry H.contDiff.continuous c d
      (-h) h r).div_const _
  have μc : Continuous μ := continuous_iff_continuousAt.2 fun r => (dμ r).continuousAt
  have dμc : Continuous fun r => (∫ x in (-h)..h, deriv (fun r => z r x) r) / (2 * h) :=
    (continuous_parametric_intervalIntegral_of_continuous' c _ _).div_const _
  set w : ℝ → ℝ := fun y => z t y - μ t with hw
  have wc : ContDiff ℝ 1 w :=
    ((contDiff_slice (n := 2) H.contDiff t).of_le one_le_two).sub contDiff_const
  have dt : ∀ r y, HasDerivAt (fun r => (z r y - μ r) ^ 2)
      (2 * (z r y - μ r) * (deriv (fun r => z r y) r
        - (∫ x in (-h)..h, deriv (fun r => z r x) r) / (2 * h))) r := by
    intro r y
    refine (((d r y).sub (dμ r)).fun_pow 2).congr_deriv ?_
    simp
  have zc : Continuous (Function.uncurry z) := H.contDiff.continuous
  have F : Continuous (Function.uncurry fun r y => (z r y - μ r) ^ 2) :=
    (zc.sub (μc.comp continuous_fst)).pow 2
  have F' : Continuous (Function.uncurry fun r y => 2 * (z r y - μ r)
      * (deriv (fun r => z r y) r - (∫ x in (-h)..h, deriv (fun r => z r x) r) / (2 * h))) :=
    (continuous_const.mul (zc.sub (μc.comp continuous_fst))).mul
      (c.sub (dμc.comp continuous_fst))
  have der := hasDerivAt_intervalIntegral_of_continuous_uncurry F F' dt (-h) h t
  have hzint : IntervalIntegrable (z t) volume (-h) h :=
    (contDiff_slice (n := 2) H.contDiff t).continuous.intervalIntegrable _ _
  have w0 : ∫ y in (-h)..h, w y = 0 := by
    rw [intervalIntegral.integral_sub hzint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [hμ]
    field_simp
    ring
  have mt := H.integral_mul_deriv_time hh.le ht wc
  have dw : deriv w = deriv (z t) := funext fun y => by simp [hw]
  refine ⟨_, ∫ y in (-h)..h, w y * s t y, der, ?_, rfl⟩
  have i1 : IntervalIntegrable (fun y => w y * deriv (fun r => z r y) t) volume (-h) h :=
    (wc.continuous.mul (c.comp (Continuous.prodMk_right t))).intervalIntegrable _ _
  have split : ∫ y in (-h)..h, 2 * (z t y - μ t) * (deriv (fun r => z r y) t
        - (∫ x in (-h)..h, deriv (fun r => z r x) t) / (2 * h))
      = 2 * ∫ y in (-h)..h, w y * deriv (fun r => z r y) t := by
    set k := (∫ x in (-h)..h, deriv (fun r => z r x) t) / (2 * h) with hk
    have e : (fun y => 2 * (z t y - μ t) * (deriv (fun r => z r y) t - k))
        = fun y => 2 * (w y * deriv (fun r => z r y) t) - (2 * k) * w y := by
      funext y
      simp only [hw]
      ring
    have i3 : IntervalIntegrable w volume (-h) h := wc.continuous.intervalIntegrable _ _
    rw [e, intervalIntegral.integral_sub (i1.const_mul 2) (i3.const_mul (2 * k)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, w0, mul_zero,
      sub_zero]
  have P := integral_sq_le_of_integral_eq_zero_symm hh wc w0
  rw [dw] at P
  have E : deviationEnergy h z t = ∫ y in (-h)..h, w y ^ 2 := rfl
  have sq' : ∫ y in (-h)..h, deriv w y * deriv (z t) y = ∫ y in (-h)..h, deriv (z t) y ^ 2 := by
    rw [dw]
    simp only [sq]
  rw [split, mt, sq', E]
  have key : D / (4 * h ^ 2) * (∫ y in (-h)..h, w y ^ 2)
      ≤ D * ∫ y in (-h)..h, deriv (z t) y ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linear_combination mul_le_mul_of_nonneg_left P hD.le
  linear_combination 2 * key

include H in
/-- **Without a source** the deviation from the mean decays. -/
theorem energy_le_exp (hD : 0 < D) (hh : 0 < h) (hs : ∀ t y, s t y = 0) {t : ℝ} (ht : 0 ≤ t) :
    deviationEnergy h z t
      ≤ deviationEnergy h z 0 * exp (-(2 * (D / (4 * h ^ 2))) * t) := by
  set l := D / (4 * h ^ 2) with hl
  have der : ∀ r, 0 ≤ r → ∃ g' ≤ (0 : ℝ),
      HasDerivAt (fun r => deviationEnergy h z r * exp (2 * l * r)) g' r := by
    intro r hr
    obtain ⟨e', R, hd, hle, hR⟩ := H.hasDerivAt_deviationEnergy hD hh hr
    have R0 : R = 0 := by simp [hR, hs]
    refine ⟨(e' + 2 * l * deviationEnergy h z r) * exp (2 * l * r), ?_, ?_⟩
    · refine mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
      rw [← hl] at hle
      linarith
    · refine (hd.mul ((hasDerivAt_id' r).const_mul (2 * l)).exp).congr_deriv ?_
      ring
  choose! g' hg' hd using der
  have anti : AntitoneOn (fun r => deviationEnergy h z r * exp (2 * l * r)) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
      fun r hr => hg' r (interior_subset hr)
  have key := anti self_mem_Ici ht ht
  simp only [mul_zero, exp_zero, mul_one] at key
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact key

include H in
/-- **With a source that decays** like `∫ s² ≤ K e^{-2λt}`, `λ = D/4h²`, the deviation from the
mean decays like `e^{-λt}`. -/
theorem energy_le_exp_of_source (hD : 0 < D) (hh : 0 < h) {K : ℝ}
    (hs : ∀ t, 0 ≤ t → ∫ y in (-h)..h, s t y ^ 2 ≤ K * exp (-(2 * (D / (4 * h ^ 2))) * t))
    {t : ℝ} (ht : 0 ≤ t) :
    deviationEnergy h z t ≤ (deviationEnergy h z 0 + K / (D / (4 * h ^ 2)) ^ 2)
      * exp (-(D / (4 * h ^ 2)) * t) := by
  set l := D / (4 * h ^ 2) with hl
  have l0 : 0 < l := div_pos hD (by positivity)
  have K0 : 0 ≤ K := by
    have := (integral_nonneg (by linarith : -h ≤ h) fun y _ => sq_nonneg (s 0 y)).trans
      (hs 0 le_rfl)
    simpa using this
  set G : ℝ → ℝ := fun r => deviationEnergy h z r * exp (l * r) + K / l ^ 2 * exp (-l * r)
    with hG
  have der : ∀ r, 0 ≤ r → ∃ g' ≤ (0 : ℝ), HasDerivAt G g' r := by
    intro r hr
    obtain ⟨e', R, hd, hle, hR⟩ := H.hasDerivAt_deviationEnergy hD hh hr
    rw [← hl] at hle
    -- Young's inequality for the source
    have young : 2 * R ≤ l * deviationEnergy h z r + l⁻¹ * (K * exp (-(2 * l) * r)) := by
      set w : ℝ → ℝ := fun y => z r y - (∫ x in (-h)..h, z r x) / (2 * h) with hw
      have wc : Continuous w :=
        (contDiff_slice (n := 2) H.contDiff r).continuous.sub continuous_const
      have sc : Continuous (s r) := H.continuous_source.comp (Continuous.prodMk_right r)
      have i1 : IntervalIntegrable (fun y => l * w y ^ 2) volume (-h) h :=
        (continuous_const.mul (wc.pow 2)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun y => l⁻¹ * s r y ^ 2) volume (-h) h :=
        (continuous_const.mul (sc.pow 2)).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun y => 2 * (w y * s r y)) volume (-h) h :=
        (continuous_const.mul (wc.mul sc)).intervalIntegrable _ _
      have mono := integral_mono_on (by linarith : -h ≤ h) i3 (i1.add i2) fun y _ => by
        have h0 : 0 ≤ l⁻¹ * (l * w y - s r y) ^ 2 :=
          mul_nonneg (inv_nonneg.2 l0.le) (sq_nonneg _)
        have e : l⁻¹ * (l * w y - s r y) ^ 2
            = l * w y ^ 2 + l⁻¹ * s r y ^ 2 - 2 * (w y * s r y) := by
          field_simp
          ring
        linarith
      rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hR] at mono
      exact mono.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hs r hr) (inv_nonneg.2 l0.le)))
    refine ⟨(e' + l * deviationEnergy h z r) * exp (l * r) - K / l * exp (-l * r), ?_, ?_⟩
    · have e2 : exp (-(2 * l) * r) * exp (l * r) = exp (-l * r) := by
        rw [← exp_add]
        congr 1
        ring
      have le : e' + l * deviationEnergy h z r ≤ l⁻¹ * (K * exp (-(2 * l) * r)) := by
        linarith
      have := mul_le_mul_of_nonneg_right le (exp_pos (l * r)).le
      rw [mul_assoc, mul_assoc, e2, ← mul_assoc, inv_mul_eq_div] at this
      exact sub_nonpos.2 this
    · refine ((hd.mul ((hasDerivAt_id' r).const_mul l).exp).add
        (((hasDerivAt_id' r).const_mul (-l)).exp.const_mul (K / l ^ 2))).congr_deriv ?_
      field_simp
      ring
  choose! g' hg' hd using der
  have anti : AntitoneOn G (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
      fun r hr => hg' r (interior_subset hr)
  have key := anti self_mem_Ici ht ht
  simp only [hG, mul_zero, exp_zero, mul_one] at key
  rw [neg_mul l, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  have : 0 ≤ K / l ^ 2 * exp (-l * t) := mul_nonneg (div_nonneg K0 (sq_nonneg _)) (exp_pos _).le
  linarith

end IsNeumannHeat

end PhysicsMath.Mathematics
