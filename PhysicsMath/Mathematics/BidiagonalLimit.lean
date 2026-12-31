module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.BidiagonalPolar

/-!
# The limit of the corner of the polar factor of a bidiagonal matrix

For `h, J > 0` the corner element `polarCorner h J N` of the orthogonal polar factor of the
bidiagonal matrix tends to `max (1 - (h/J)², 0)` as `N → ∞`. Pure mathematics; no physical
assumption is used.

## Main results
- `tendsto_polarCorner`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset MeasureTheory Set Filter Real
open scoped Topology

variable {h J : ℝ}

/-! ### The limit -/

/-- For `h ≥ J` the corner tends to zero. -/
private theorem tendsto_polarCorner_of_le (hJ : 0 < J) (hle : J ≤ h) :
    Tendsto (fun N => polarCorner h J (N + 1)) atTop (𝓝 0) := by
  have hh : 0 < h := hJ.trans_le hle
  set F : ℕ → ℝ → ℝ := fun N s => h ^ (N + 1) * J ^ N * (bidiagonalDet h J s (N + 1))⁻¹ with hF
  have hF0 : ∀ N s, 0 ≤ F N s := fun N s => mul_nonneg
    (mul_nonneg (pow_nonneg hh.le _) (pow_nonneg hJ.le _))
    (inv_nonneg.mpr (bidiagonalDet_pos hh.ne' J s _).le)
  have hFle : ∀ N s, F N s ≤ J⁻¹ * (h * J / (h ^ 2 + s ^ 2)) ^ (N + 1) := by
    intro N s
    have hpos : 0 < h ^ 2 + s ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hh 2) (sq_nonneg s)
    have h1 : J⁻¹ * (h * J / (h ^ 2 + s ^ 2)) ^ (N + 1)
        = h ^ (N + 1) * J ^ N * ((h ^ 2 + s ^ 2) ^ (N + 1))⁻¹ := by
      rw [div_pow, mul_pow, pow_succ J]
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hpos _) (pow_le_bidiagonalDet h J s _))
      (mul_nonneg (pow_nonneg hh.le _) (pow_nonneg hJ.le _))
  have hq : ∀ s : ℝ, 0 ≤ h * J / (h ^ 2 + s ^ 2) ∧ h * J / (h ^ 2 + s ^ 2) ≤ 1 := by
    intro s
    have hpos : 0 < h ^ 2 + s ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hh 2) (sq_nonneg s)
    refine ⟨div_nonneg (mul_nonneg hh.le hJ.le) hpos.le, (div_le_one hpos).mpr ?_⟩
    have := mul_le_mul_of_nonneg_left hle hh.le
    linear_combination this + sq_nonneg s
  have hlim : Tendsto (fun N => ∫ s in Ioi (0 : ℝ), F N s) atTop
      (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun s => h * (h ^ 2 + s ^ 2)⁻¹)
      (fun N => ?_) ((integrable_inv_add_sq hh).const_mul h) (fun N => ?_) ?_
    · exact (continuous_const.mul ((continuous_bidiagonalDet h J _).inv₀ fun s =>
        (bidiagonalDet_pos hh.ne' J s _).ne')).aestronglyMeasurable
    · refine Eventually.of_forall fun s => ?_
      rw [Real.norm_of_nonneg (hF0 N s)]
      refine (hFle N s).trans ?_
      have h1 := pow_le_of_le_one (hq s).1 (hq s).2 (Nat.succ_ne_zero N)
      refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hJ.le)).trans_eq ?_
      rw [div_eq_mul_inv]
      field_simp
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
      have hs0 : (0 : ℝ) < s := hs
      have hpos : 0 < h ^ 2 + s ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hh 2) (sq_nonneg s)
      have hlt : h * J / (h ^ 2 + s ^ 2) < 1 := by
        refine (div_lt_one hpos).mpr ?_
        have := mul_le_mul_of_nonneg_left hle hh.le
        have := pow_pos hs0 2
        linarith
      refine squeeze_zero (fun N => hF0 N s) (fun N => hFle N s) ?_
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (hq s).1 hlt).comp
        (tendsto_add_atTop_nat 1)).const_mul J⁻¹
      rwa [mul_zero] at this
  rw [integral_zero] at hlim
  have h2 := hlim.const_mul (2 / π)
  rw [mul_zero] at h2
  refine h2.congr fun N => ?_
  simp only [hF, integral_const_mul, polarCorner, Nat.add_sub_cancel]
  ring

/-! ### The roots of the characteristic polynomial of the recurrence -/

/-- The square root of the discriminant of the recurrence of the determinants. -/
private noncomputable def recDisc (h J s : ℝ) : ℝ :=
  √(((h - J) ^ 2 + s ^ 2) * ((h + J) ^ 2 + s ^ 2))

/-- The larger root `x₊`. -/
private noncomputable def rootP (h J s : ℝ) : ℝ := (h ^ 2 + J ^ 2 + s ^ 2 + recDisc h J s) / 2

/-- The smaller root `x₋`. -/
private noncomputable def rootM (h J s : ℝ) : ℝ := (h ^ 2 + J ^ 2 + s ^ 2 - recDisc h J s) / 2

private theorem recDisc_sq (h J s : ℝ) :
    recDisc h J s ^ 2 = (h ^ 2 + J ^ 2 + s ^ 2) ^ 2 - 4 * (h * J) ^ 2 := by
  rw [recDisc, sq_sqrt (by positivity)]
  ring

private theorem rootP_add_rootM (h J s : ℝ) :
    rootP h J s + rootM h J s = h ^ 2 + J ^ 2 + s ^ 2 := by
  simp only [rootP, rootM]
  ring

private theorem rootP_mul_rootM (h J s : ℝ) : rootP h J s * rootM h J s = (h * J) ^ 2 := by
  have := recDisc_sq h J s
  simp only [rootP, rootM]
  linear_combination -this / 4

private theorem rootP_sub_rootM (h J s : ℝ) : rootP h J s - rootM h J s = recDisc h J s := by
  simp only [rootP, rootM]
  ring

/-- `(x₊ - J²)(x₊ - h²) = s² x₊`. -/
private theorem rootP_gap (h J s : ℝ) :
    (rootP h J s - J ^ 2) * (rootP h J s - h ^ 2) = s ^ 2 * rootP h J s := by
  linear_combination rootP h J s * rootP_add_rootM h J s - rootP_mul_rootM h J s

/-- The solution of the recurrence through the two roots. -/
private theorem recDisc_mul_bidiagonalDet (h J s : ℝ) (n : ℕ) :
    recDisc h J s * bidiagonalDet h J s n
      = (rootP h J s - J ^ 2) * rootP h J s ^ n + (J ^ 2 - rootM h J s) * rootM h J s ^ n := by
  set r : ℝ → ℝ := recDisc h J with hr
  set xp : ℝ → ℝ := rootP h J with hxp
  set xm : ℝ → ℝ := rootM h J with hxm
  have hsum : ∀ s, xp s + xm s = h ^ 2 + J ^ 2 + s ^ 2 := rootP_add_rootM h J
  have hprod : ∀ s, xp s * xm s = (h * J) ^ 2 := rootP_mul_rootM h J
  have hdiff : ∀ s, xp s - xm s = r s := rootP_sub_rootM h J
  have hroot : ∀ x : ℝ, x = xp s ∨ x = xm s →
      x ^ 2 = (h ^ 2 + J ^ 2 + s ^ 2) * x - (h * J) ^ 2 := by
    rintro x (rfl | rfl)
    · linear_combination xp s * hsum s - hprod s
    · linear_combination xm s * hsum s - hprod s
  have key : ∀ n, r s * bidiagonalDet h J s n
        = (xp s - J ^ 2) * xp s ^ n + (J ^ 2 - xm s) * xm s ^ n
      ∧ r s * bidiagonalDet h J s (n + 1)
        = (xp s - J ^ 2) * xp s ^ (n + 1) + (J ^ 2 - xm s) * xm s ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [bidiagonalDet, zero_add, pow_zero, pow_one, mul_one]
      refine ⟨by linear_combination -(hdiff s), ?_⟩
      linear_combination -(h ^ 2 + s ^ 2) * hdiff s - (xp s - xm s) * hsum s
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [bidiagonalDet]
      have h1 := hroot _ (Or.inl rfl)
      have h2 := hroot _ (Or.inr rfl)
      linear_combination (h ^ 2 + J ^ 2 + s ^ 2) * ih.2 - (h * J) ^ 2 * ih.1
        - (xp s - J ^ 2) * xp s ^ n * h1 - (J ^ 2 - xm s) * xm s ^ n * h2
  exact (key n).1

private theorem recDisc_zero (hh : 0 < h) (hlt : h < J) : recDisc h J 0 = J ^ 2 - h ^ 2 := by
  have h1 : ((h - J) ^ 2 + (0 : ℝ) ^ 2) * ((h + J) ^ 2 + 0 ^ 2) = (J ^ 2 - h ^ 2) ^ 2 := by
    ring
  rw [recDisc, h1, sqrt_sq (sub_pos.mpr (pow_lt_pow_left₀ hlt hh.le two_ne_zero)).le]

private theorem recDisc_pos (hh : 0 < h) (hlt : h < J) (s : ℝ) : 0 < recDisc h J s := by
  have hJ : 0 < J := hh.trans hlt
  have : 0 < (h - J) ^ 2 := by
    have := sub_ne_zero.mpr hlt.ne
    positivity
  exact sqrt_pos.mpr (mul_pos (add_pos_of_pos_of_nonneg this (sq_nonneg s))
    (add_pos_of_pos_of_nonneg (pow_pos (add_pos hh hJ) 2) (sq_nonneg s)))

private theorem le_recDisc (hh : 0 < h) (hlt : h < J) (s : ℝ) :
    J ^ 2 - h ^ 2 + s ^ 2 ≤ recDisc h J s := by
  have hJh : 0 < J ^ 2 - h ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hlt hh.le two_ne_zero)
  refine (sq_le_sq₀ (add_nonneg hJh.le (sq_nonneg s)) (recDisc_pos hh hlt s).le).mp ?_
  rw [recDisc_sq]
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg h)) (sq_nonneg s)
  linear_combination this

private theorem sq_le_rootP (hh : 0 < h) (hlt : h < J) (s : ℝ) : J ^ 2 ≤ rootP h J s := by
  have := le_recDisc hh hlt s
  have := sq_nonneg s
  simp only [rootP]
  linarith

private theorem rootM_le_sq (hh : 0 < h) (hlt : h < J) (s : ℝ) : rootM h J s ≤ h ^ 2 := by
  have := le_recDisc hh hlt s
  simp only [rootM]
  linarith

private theorem rootP_pos (hh : 0 < h) (hlt : h < J) (s : ℝ) : 0 < rootP h J s :=
  (pow_pos (hh.trans hlt) 2).trans_le (sq_le_rootP hh hlt s)

private theorem rootM_pos (hh : 0 < h) (hlt : h < J) (s : ℝ) : 0 < rootM h J s := by
  have h1 : 0 < rootP h J s * rootM h J s := by
    rw [rootP_mul_rootM]
    exact pow_pos (mul_pos hh (hh.trans hlt)) 2
  exact pos_of_mul_pos_right h1 (rootP_pos hh hlt s).le

private theorem rootP_sub_sq_pos (hh : 0 < h) (hlt : h < J) (s : ℝ) : 0 < rootP h J s - h ^ 2 := by
  have := sq_le_rootP hh hlt s
  have := pow_lt_pow_left₀ hlt hh.le two_ne_zero
  linarith

/-! ### Below the critical field -/

/-- The determinants at `s = h^(N+1) t / J^N` are at least `t² h^(2(N+1))`. -/
private theorem sq_mul_le_bidiagonalDet (hh : 0 < h) (hlt : h < J) (N : ℕ) (t : ℝ) :
    t ^ 2 * h ^ (2 * (N + 1)) ≤ bidiagonalDet h J (h ^ (N + 1) / J ^ N * t) (N + 1) := by
  have hJ : 0 < J := hh.trans hlt
  set r : ℝ → ℝ := recDisc h J with hr
  set xp : ℝ → ℝ := rootP h J with hxp
  set xm : ℝ → ℝ := rootM h J with hxm
  set κ : ℕ → ℝ := fun N => h ^ (N + 1) / J ^ N with hκ
  change t ^ 2 * h ^ (2 * (N + 1)) ≤ bidiagonalDet h J (κ N * t) (N + 1)
  have hrpos : ∀ s, 0 < r s := recDisc_pos hh hlt
  have hbin : ∀ s n, r s * bidiagonalDet h J s n
      = (xp s - J ^ 2) * xp s ^ n + (J ^ 2 - xm s) * xm s ^ n := recDisc_mul_bidiagonalDet h J
  have hdiff : ∀ s, xp s - xm s = r s := rootP_sub_rootM h J
  have hxpJ' : ∀ s, J ^ 2 ≤ xp s := sq_le_rootP hh hlt
  have hxmh : ∀ s, xm s ≤ h ^ 2 := rootM_le_sq hh hlt
  have hxp_pos : ∀ s, 0 < xp s := rootP_pos hh hlt
  have hxm_pos : ∀ s, 0 < xm s := rootM_pos hh hlt
  have hxph : ∀ s, 0 < xp s - h ^ 2 := rootP_sub_sq_pos hh hlt
  have hgap : ∀ s, (xp s - J ^ 2) * (xp s - h ^ 2) = s ^ 2 * xp s := rootP_gap h J
  set s := κ N * t with hs
  have h1 : s ^ 2 * xp s ^ N ≤ bidiagonalDet h J s (N + 1) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos (hrpos s) (hxph s))
    have h2 : 0 ≤ (J ^ 2 - xm s) * xm s ^ (N + 1) * (xp s - h ^ 2) := by
      refine mul_nonneg (mul_nonneg (sub_nonneg.mpr ?_) (pow_nonneg (hxm_pos s).le _))
        (hxph s).le
      exact (hxmh s).trans (pow_le_pow_left₀ hh.le hlt.le 2)
    have h3 : r s * (xp s - h ^ 2) ≤ xp s * xp s := by
      refine mul_le_mul ?_ (sub_le_self _ (sq_nonneg h)) (hxph s).le (hxp_pos s).le
      rw [← hdiff]
      exact sub_le_self _ (hxm_pos s).le
    have h4 := mul_le_mul_of_nonneg_right h3
      (mul_nonneg (sq_nonneg s) (pow_nonneg (hxp_pos s).le N))
    have h5 : r s * (xp s - h ^ 2) * bidiagonalDet h J s (N + 1)
        = s ^ 2 * xp s * xp s ^ (N + 1)
          + (J ^ 2 - xm s) * xm s ^ (N + 1) * (xp s - h ^ 2) := by
      linear_combination (xp s - h ^ 2) * hbin s (N + 1) + xp s ^ (N + 1) * hgap s
    rw [h5, pow_succ (xp s) N]
    rw [pow_succ (xp s) N] at h5
    linear_combination h4 + h2
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg J) (hxpJ' s) N) (sq_nonneg s)).trans h1)
  rw [hs, hκ, ← pow_mul, two_mul, pow_add, two_mul, pow_add]
  have := (pow_pos hJ N).ne'
  field_simp
  ring

/-- The scale `s = h^(N+1) t / J^N` on which the determinants vary tends to zero. -/
private theorem tendsto_criticalScale (hh : 0 < h) (hlt : h < J) (t : ℝ) :
    Tendsto (fun N => h ^ (N + 1) / J ^ N * t) atTop (𝓝 0) := by
  have hJ : 0 < J := hh.trans hlt
  have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hh.le hJ.le)
    ((div_lt_one hJ).mpr hlt)).const_mul h).mul_const t
  rw [mul_zero, zero_mul] at h1
  refine h1.congr fun N => ?_
  rw [div_pow, pow_succ']
  ring

/-- `(x₊ / J²)^N → 1` on that scale, because `N s² → 0`. -/
private theorem tendsto_rootP_div_pow (hh : 0 < h) (hlt : h < J) (t : ℝ) :
    Tendsto (fun N => (rootP h J (h ^ (N + 1) / J ^ N * t) / J ^ 2) ^ (N + 1)) atTop (𝓝 1) := by
  have hJ : 0 < J := hh.trans hlt
  have hJh : 0 < J ^ 2 - h ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hlt hh.le two_ne_zero)
  set s : ℕ → ℝ := fun N => h ^ (N + 1) / J ^ N * t with hs
  change Tendsto (fun N => (rootP h J (s N) / J ^ 2) ^ (N + 1)) atTop (𝓝 1)
  have hxplim : Tendsto (fun N => rootP h J (s N)) atTop (𝓝 (J ^ 2)) := by
    have hxp0 : rootP h J 0 = J ^ 2 := by
      rw [rootP, recDisc_zero hh hlt]
      ring
    have hxpc : Continuous (rootP h J) := by
      unfold rootP recDisc
      fun_prop
    exact hxp0 ▸ (hxpc.tendsto 0).comp (tendsto_criticalScale hh hlt t)
  have hNs : Tendsto (fun N : ℕ => (N + 1 : ℕ) * s N ^ 2) atTop (𝓝 0) := by
    have h1 := ((tendsto_self_mul_const_pow_of_lt_one (r := (h / J) ^ 2) (sq_nonneg _)
      (pow_lt_one₀ (div_nonneg hh.le hJ.le) ((div_lt_one hJ).mpr hlt)
        two_ne_zero)).comp (tendsto_add_atTop_nat 1)).const_mul (J ^ 2 * t ^ 2)
    rw [mul_zero] at h1
    refine h1.congr fun N => ?_
    have e : s N ^ 2 = J ^ 2 * t ^ 2 * ((h / J) ^ 2) ^ (N + 1) := by
      have e' : s N = J * t * (h / J) ^ (N + 1) := by
        simp only [hs]
        rw [div_pow, pow_succ J]
        have := (pow_pos hJ N).ne'
        field_simp
      rw [e', ← pow_mul, mul_comm 2, pow_mul]
      ring
    rw [Function.comp_apply, e]
    ring
  have hy : Tendsto (fun N : ℕ => (N + 1 : ℕ) * ((rootP h J (s N) - J ^ 2) / J ^ 2))
      atTop (𝓝 0) := by
    have h1 := hNs.mul (hxplim.div ((hxplim.sub_const (h ^ 2)).mul_const (J ^ 2))
      (mul_ne_zero hJh.ne' (pow_ne_zero 2 hJ.ne')))
    rw [zero_mul] at h1
    refine h1.congr fun N => ?_
    have e : rootP h J (s N) - J ^ 2
        = s N ^ 2 * rootP h J (s N) / (rootP h J (s N) - h ^ 2) := by
      rw [eq_div_iff (rootP_sub_sq_pos hh hlt _).ne']
      exact rootP_gap h J _
    rw [Pi.div_apply, e, div_mul_eq_div_div]
    ring
  have hexp := (Real.continuous_exp.tendsto 0).comp hy
  rw [exp_zero] at hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun N => ?_) fun N => ?_
  · exact one_le_pow₀ ((one_le_div (pow_pos hJ 2)).mpr (sq_le_rootP hh hlt _))
  · rw [Function.comp_apply, exp_natCast_mul]
    refine pow_le_pow_left₀ (div_nonneg (rootP_pos hh hlt _).le (sq_nonneg J)) ?_ _
    have e : rootP h J (s N) / J ^ 2 = (rootP h J (s N) - J ^ 2) / J ^ 2 + 1 := by
      have := (pow_pos hJ 2).ne'
      field_simp
      ring
    rw [e]
    exact add_one_le_exp _

/-- The rescaled determinant on that scale, through the roots `x₊` and `x₋`. -/
private theorem bidiagonalDet_div_pow_eq (hh : 0 < h) (hlt : h < J) (t : ℝ) (N : ℕ) {s : ℝ}
    (hs : s = h ^ (N + 1) / J ^ N * t) :
    bidiagonalDet h J s (N + 1) / h ^ (2 * (N + 1))
      = (t ^ 2 * J ^ 2 * rootP h J s / ((rootP h J s - h ^ 2) * recDisc h J s))
          * (rootP h J s / J ^ 2) ^ (N + 1)
        + (J ^ 2 - rootM h J s) / recDisc h J s * ((rootP h J s / J ^ 2) ^ (N + 1))⁻¹ := by
  have hJ : 0 < J := hh.trans hlt
  have hr := recDisc_pos hh hlt s
  have hxp := rootP_pos hh hlt s
  have hxph := rootP_sub_sq_pos hh hlt s
  have hg : rootP h J s - J ^ 2 = s ^ 2 * rootP h J s / (rootP h J s - h ^ 2) := by
    rw [eq_div_iff hxph.ne']
    exact rootP_gap h J s
  have hxm : rootM h J s = (h * J) ^ 2 / rootP h J s := by
    rw [eq_div_iff hxp.ne', mul_comm]
    exact rootP_mul_rootM h J s
  have h2 : bidiagonalDet h J s (N + 1)
      = ((rootP h J s - J ^ 2) * rootP h J s ^ (N + 1)
        + (J ^ 2 - rootM h J s) * rootM h J s ^ (N + 1)) / recDisc h J s := by
    rw [← recDisc_mul_bidiagonalDet h J s (N + 1), mul_div_cancel_left₀ _ hr.ne']
  have h3 : rootM h J s ^ (N + 1)
      = h ^ (2 * (N + 1)) * ((rootP h J s / J ^ 2) ^ (N + 1))⁻¹ := by
    rw [pow_mul, ← inv_pow, ← mul_pow, inv_div, hxm]
    congr 1
    ring
  have h4 : s ^ 2 = h ^ (2 * (N + 1)) * (t ^ 2 * J ^ 2 / (J ^ 2) ^ (N + 1)) := by
    rw [hs]
    have := (pow_pos hJ N).ne'
    rw [show (h ^ (2 * (N + 1))) = (h ^ (N + 1)) ^ 2 by rw [← pow_mul, mul_comm],
      pow_succ (J ^ 2), ← pow_mul J 2 N, mul_comm 2 N, pow_mul J N 2]
    field_simp
  have h5 : h ^ (2 * (N + 1)) ≠ 0 := (pow_pos hh _).ne'
  rw [h2, hg, h3, h4, div_pow (rootP h J s)]
  have := hr.ne'
  have := hxph.ne'
  have := (pow_pos hxp (N + 1)).ne'
  have := (pow_pos (pow_pos hJ 2) (N + 1)).ne'
  field_simp

/-- The pointwise limit of the integrand. -/
private theorem tendsto_div_bidiagonalDet (hh : 0 < h) (hlt : h < J) (t : ℝ) :
    Tendsto (fun N => h ^ (2 * (N + 1))
        / bidiagonalDet h J (h ^ (N + 1) / J ^ N * t) (N + 1)) atTop
      (𝓝 ((1 - (h / J) ^ 2) ^ 2 * ((1 - (h / J) ^ 2) ^ 2 + t ^ 2)⁻¹)) := by
  have hJ : 0 < J := hh.trans hlt
  have hJh : 0 < J ^ 2 - h ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hlt hh.le two_ne_zero)
  set r : ℝ → ℝ := recDisc h J with hr
  set xp : ℝ → ℝ := rootP h J with hxp
  set xm : ℝ → ℝ := rootM h J with hxm
  set s : ℕ → ℝ := fun N => h ^ (N + 1) / J ^ N * t with hs
  change Tendsto (fun N => h ^ (2 * (N + 1)) / bidiagonalDet h J (s N) (N + 1)) atTop _
  have hr0 : r 0 = J ^ 2 - h ^ 2 := recDisc_zero hh hlt
  have hxp0 : xp 0 = J ^ 2 := by
    change (h ^ 2 + J ^ 2 + 0 ^ 2 + r 0) / 2 = J ^ 2
    rw [hr0]
    ring
  have hxm0 : xm 0 = h ^ 2 := by
    change (h ^ 2 + J ^ 2 + 0 ^ 2 - r 0) / 2 = h ^ 2
    rw [hr0]
    ring
  have hslim : Tendsto s atTop (𝓝 0) := tendsto_criticalScale hh hlt t
  have hrc : Continuous r := by
    change Continuous fun s => √(((h - J) ^ 2 + s ^ 2) * ((h + J) ^ 2 + s ^ 2))
    fun_prop
  have hxpc : Continuous xp := by
    change Continuous fun s => (h ^ 2 + J ^ 2 + s ^ 2 + r s) / 2
    fun_prop
  have hxmc : Continuous xm := by
    change Continuous fun s => (h ^ 2 + J ^ 2 + s ^ 2 - r s) / 2
    fun_prop
  have hxplim : Tendsto (fun N => xp (s N)) atTop (𝓝 (J ^ 2)) :=
    hxp0 ▸ (hxpc.tendsto 0).comp hslim
  have hxmlim : Tendsto (fun N => xm (s N)) atTop (𝓝 (h ^ 2)) :=
    hxm0 ▸ (hxmc.tendsto 0).comp hslim
  have hrlim : Tendsto (fun N => r (s N)) atTop (𝓝 (J ^ 2 - h ^ 2)) :=
    hr0 ▸ (hrc.tendsto 0).comp hslim
  have hpow : Tendsto (fun N => (xp (s N) / J ^ 2) ^ (N + 1)) atTop (𝓝 1) :=
    tendsto_rootP_div_pow hh hlt t
  have hD : ∀ N, bidiagonalDet h J (s N) (N + 1) / h ^ (2 * (N + 1))
      = (t ^ 2 * J ^ 2 * xp (s N) / ((xp (s N) - h ^ 2) * r (s N)))
          * (xp (s N) / J ^ 2) ^ (N + 1)
        + (J ^ 2 - xm (s N)) / r (s N) * ((xp (s N) / J ^ 2) ^ (N + 1))⁻¹ := fun N =>
    bidiagonalDet_div_pow_eq hh hlt t N rfl
  have h1 : Tendsto (fun N => bidiagonalDet h J (s N) (N + 1) / h ^ (2 * (N + 1))) atTop
      (𝓝 ((t ^ 2 * J ^ 2 * J ^ 2 / ((J ^ 2 - h ^ 2) * (J ^ 2 - h ^ 2))) * 1
        + (J ^ 2 - h ^ 2) / (J ^ 2 - h ^ 2) * (1 : ℝ)⁻¹)) := by
    simp only [hD]
    refine (((hxplim.const_mul (t ^ 2 * J ^ 2)).div
      ((hxplim.sub_const (h ^ 2)).mul hrlim) (mul_ne_zero hJh.ne' hJh.ne')).mul hpow).add
      ?_
    exact ((hxmlim.const_sub (J ^ 2)).div hrlim hJh.ne').mul (hpow.inv₀ one_ne_zero)
  have hρ : 0 < 1 - (h / J) ^ 2 := by
    rw [sub_pos]
    exact pow_lt_one₀ (div_nonneg hh.le hJ.le) ((div_lt_one hJ).mpr hlt) two_ne_zero
  have hval : (t ^ 2 * J ^ 2 * J ^ 2 / ((J ^ 2 - h ^ 2) * (J ^ 2 - h ^ 2))) * 1
        + (J ^ 2 - h ^ 2) / (J ^ 2 - h ^ 2) * (1 : ℝ)⁻¹
      = ((1 - (h / J) ^ 2) ^ 2 * ((1 - (h / J) ^ 2) ^ 2 + t ^ 2)⁻¹)⁻¹ := by
    rw [inv_one, mul_one, mul_one, div_self hJh.ne', mul_inv, inv_inv]
    have := hρ.ne'
    have e : J ^ 2 - h ^ 2 = J ^ 2 * (1 - (h / J) ^ 2) := by
      have := hJ.ne'
      field_simp
    rw [e]
    have := hJ.ne'
    field_simp
    ring
  rw [hval] at h1
  have h2 := h1.inv₀ (inv_ne_zero (mul_pos (pow_pos hρ 2)
    (inv_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos hρ 2) (sq_nonneg t)))).ne')
  rw [inv_inv] at h2
  refine h2.congr fun N => ?_
  rw [inv_div]

/-- For `h < J` the corner tends to `1 - (h/J)²`. -/
private theorem tendsto_polarCorner_of_lt (hh : 0 < h) (hlt : h < J) :
    Tendsto (fun N => polarCorner h J (N + 1)) atTop (𝓝 (1 - (h / J) ^ 2)) := by
  have hJ : 0 < J := hh.trans hlt
  set κ : ℕ → ℝ := fun N => h ^ (N + 1) / J ^ N with hκ
  have hκ0 : ∀ N, 0 < κ N := fun N => div_pos (pow_pos hh _) (pow_pos hJ _)
  set F : ℕ → ℝ → ℝ := fun N t => h ^ (2 * (N + 1)) / bidiagonalDet h J (κ N * t) (N + 1) with hF
  have hchange : ∀ N, polarCorner h J (N + 1) = 2 / π * ∫ t in Ioi (0 : ℝ), F N t := by
    intro N
    have h1 := integral_comp_mul_left_Ioi (fun s => (bidiagonalDet h J s (N + 1))⁻¹) 0 (hκ0 N)
    rw [mul_zero, smul_eq_mul] at h1
    simp only [hF, div_eq_mul_inv (h ^ (2 * (N + 1))), integral_const_mul, h1, polarCorner,
      Nat.add_sub_cancel]
    have e : h ^ (2 * (N + 1)) * (κ N)⁻¹ = h ^ (N + 1) * J ^ N := by
      rw [hκ, two_mul, pow_add]
      have := (pow_pos hh (N + 1)).ne'
      field_simp
    linear_combination -(2 / π * ∫ s in Ioi (0 : ℝ), (bidiagonalDet h J s (N + 1))⁻¹) * e
  have hDpos : ∀ N s, 0 < bidiagonalDet h J s N := fun N s => bidiagonalDet_pos hh.ne' J s N
  have hDge : ∀ N s, h ^ (2 * (N + 1)) ≤ bidiagonalDet h J s (N + 1) := fun N s => by
    refine le_trans ?_ (pow_le_bidiagonalDet h J s (N + 1))
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg h) (le_add_of_nonneg_right (sq_nonneg s)) _
  have hDge' : ∀ N t, t ^ 2 * h ^ (2 * (N + 1)) ≤ bidiagonalDet h J (κ N * t) (N + 1) :=
    sq_mul_le_bidiagonalDet hh hlt
  have hlim : Tendsto (fun N => ∫ t in Ioi (0 : ℝ), F N t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), (1 - (h / J) ^ 2) ^ 2
        * ((1 - (h / J) ^ 2) ^ 2 + t ^ 2)⁻¹)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => 2 * (1 ^ 2 + t ^ 2)⁻¹)
      (fun N => ?_) ((integrable_inv_add_sq one_pos).const_mul 2) (fun N => ?_) ?_
    · exact (continuous_const.div ((continuous_bidiagonalDet h J _).comp
        (continuous_const.mul continuous_id)) fun t => (hDpos _ _).ne').aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      have hD := hDpos (N + 1) (κ N * t)
      rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hh.le _) hD.le), one_pow,
        ← div_eq_mul_inv, div_le_div_iff₀ hD (by positivity)]
      have h1 := hDge N (κ N * t)
      have h2 := hDge' N t
      linear_combination h1 + h2
    · exact Eventually.of_forall fun t => tendsto_div_bidiagonalDet hh hlt t
  have hρ : 0 < 1 - (h / J) ^ 2 := by
    rw [sub_pos]
    exact pow_lt_one₀ (div_nonneg hh.le hJ.le) ((div_lt_one hJ).mpr hlt) two_ne_zero
  rw [integral_const_mul, integral_Ioi_inv_add_sq hρ] at hlim
  have h2 := hlim.const_mul (2 / π)
  have e : 2 / π * ((1 - (h / J) ^ 2) ^ 2 * (π / (2 * (1 - (h / J) ^ 2)))) = 1 - (h / J) ^ 2 := by
    have := hρ.ne'
    have := pi_ne_zero
    field_simp
  rw [e] at h2
  exact h2.congr fun N => (hchange N).symm

/-- **The corner of the polar factor** tends to `max (1 - (h/J)²) 0`. -/
theorem tendsto_polarCorner (hh : 0 < h) (hJ : 0 < J) :
    Tendsto (fun N => polarCorner h J (N + 1)) atTop (𝓝 (max (1 - (h / J) ^ 2) 0)) := by
  rcases lt_or_ge h J with hlt | hle
  · have h1 : (h / J) ^ 2 < 1 :=
      pow_lt_one₀ (div_nonneg hh.le hJ.le) ((div_lt_one hJ).mpr hlt) two_ne_zero
    rw [max_eq_left (sub_nonneg.mpr h1.le)]
    exact tendsto_polarCorner_of_lt hh hlt
  · have h1 : 1 ≤ (h / J) ^ 2 := one_le_pow₀ ((one_le_div hJ).mpr hle)
    rw [max_eq_right (sub_nonpos.mpr h1)]
    exact tendsto_polarCorner_of_le hJ hle

end PhysicsMath.Mathematics
