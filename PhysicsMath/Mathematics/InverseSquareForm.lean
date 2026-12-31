module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The quadratic form of the attraction `-c/x²` on the half line

`Q(g) = ∫₀^∞ (g'² - c g²/x²)` for smooth `g` with compact support in `(0, ∞)`. For `c ≤ 1/4` it
is never negative (Hardy's inequality). For `c > 1/4` there are, for every `N` and every `R₀ > 0`,
`N` such functions with disjoint supports in `(R₀, ∞)` on whose linear span `Q` is negative: the
form has negative directions of any dimension, arbitrarily far away. No physical assumption is
used.

## Main definitions
- `IsTestFunction`, `inverseSquareForm`

## Main results
- `inverseSquareForm_nonneg`: Hardy's inequality on the half line
- `exists_inverseSquareForm_neg`: negative directions of any dimension for `c > 1/4`

## References
- G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities* (1934), Theorem 327
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* IV, §XIII.3
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

/-- A smooth function with compact support inside `(R₀, ∞)`. -/
structure IsTestFunction (R₀ : ℝ) (g : ℝ → ℝ) : Prop where
  /-- `g` is smooth. -/
  smooth : ContDiff ℝ ∞ g
  /-- The support is compact. -/
  compact : HasCompactSupport g
  /-- The support lies beyond `R₀`. -/
  support : tsupport g ⊆ Ioi R₀

/-- The form `∫₀^∞ (g'² - c g²/x²)`. -/
noncomputable def inverseSquareForm (c : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi 0, (deriv g x ^ 2 - c * g x ^ 2 / x ^ 2)

variable {c R₀ : ℝ} {g : ℝ → ℝ}

private theorem IsTestFunction.eventually_zero (h : IsTestFunction R₀ g) {x : ℝ} (hx : x ≤ R₀) :
    g =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 fun hmem => (h.support hmem).not_ge hx

private theorem IsTestFunction.integrable_parts (h : IsTestFunction R₀ g) (h0 : 0 ≤ R₀) :
    Integrable (fun x => deriv g x ^ 2) ∧ Integrable (fun x => g x ^ 2 / x ^ 2) ∧
      Integrable (fun x => g x * deriv g x / x) := by
  have hd : Continuous (deriv g) := h.smooth.continuous_deriv (by norm_num)
  have hg : Continuous g := h.smooth.continuous
  -- a quotient by a power of `x` is continuous, since `g` vanishes near `0`
  have cont : ∀ (F : ℝ → ℝ) (n : ℕ), Continuous F → (∀ x ≤ R₀, F =ᶠ[𝓝 x] 0) →
      Continuous fun x => F x / x ^ n := by
    intro F n hF hz
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases le_or_gt x R₀ with hx | hx
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hz x hx] with y hy
      simp [hy]
    · exact hF.continuousAt.div (continuousAt_id.pow n) (pow_ne_zero n (h0.trans_lt hx).ne')
  have comp : ∀ F : ℝ → ℝ, (∀ x ∉ tsupport g, F x = 0) → HasCompactSupport F := fun F hF =>
    HasCompactSupport.intro h.compact hF
  have z : ∀ x ∉ tsupport g, g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have zd : ∀ x ∉ tsupport g, deriv g x = 0 := fun x hx => by
    rw [(notMem_tsupport_iff_eventuallyEq.1 hx).deriv_eq]
    exact deriv_const x 0
  refine ⟨(hd.pow 2).integrable_of_hasCompactSupport (comp _ fun x hx => by simp [zd x hx]),
    ?_, ?_⟩
  · refine (cont (fun x => g x ^ 2) 2 (hg.pow 2) fun x hx => ?_).integrable_of_hasCompactSupport
      (comp _ fun x hx => by simp [z x hx])
    filter_upwards [h.eventually_zero hx] with y hy
    simp [hy]
  · have := (cont (fun x => g x * deriv g x) 1 (hg.mul hd) fun x hx => ?_)
    · simp only [pow_one] at this
      exact this.integrable_of_hasCompactSupport (comp _ fun x hx => by simp [z x hx])
    · filter_upwards [h.eventually_zero hx] with y hy
      simp [hy]

/-- **Hardy's inequality** on the half line: for `c ≤ 1/4` the form is never negative. -/
theorem inverseSquareForm_nonneg (hc : c ≤ 1 / 4) (h : IsTestFunction 0 g) :
    0 ≤ inverseSquareForm c g := by
  obtain ⟨i1, i2, i3⟩ := h.integrable_parts le_rfl
  have hg : Differentiable ℝ g := h.smooth.differentiable (by norm_num)
  -- `∫ (g²/(2x))' = 0`
  have ibp : ∫ x in Ioi 0, (g x * deriv g x / x - 1 / 2 * (g x ^ 2 / x ^ 2)) = 0 := by
    have i4 : IntegrableOn (fun x => g x * deriv g x / x - 1 / 2 * (g x ^ 2 / x ^ 2)) (Ioi 0) :=
      (i3.sub (i2.const_mul _)).integrableOn
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x => g x ^ 2 / (2 * x))
        (g x * deriv g x / x - 1 / 2 * (g x ^ 2 / x ^ 2)) x := by
      intro x hx
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hx0
      · have z := h.eventually_zero (le_refl (0 : ℝ))
        have h0 : g 0 = 0 := z.eq_of_nhds
        have e : (fun x => g x ^ 2 / (2 * x)) =ᶠ[𝓝 0] fun _ => 0 := by
          filter_upwards [z] with y hy
          simp [hy]
        refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq e).congr_deriv ?_
        simp [h0]
      · have h1 := ((hg x).hasDerivAt.pow 2).div ((hasDerivAt_id x).const_mul 2)
          (mul_ne_zero two_ne_zero hx0.ne')
        refine h1.congr_deriv ?_
        have := hx0.ne'
        simp only [id_eq, Pi.pow_apply]
        push_cast
        field_simp
    have lim : Tendsto (fun x => g x ^ 2 / (2 * x)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      have := h.compact.isBounded.bddAbove
      obtain ⟨M, hM⟩ := this
      filter_upwards [eventually_gt_atTop M] with x hx
      rw [image_eq_zero_of_notMem_tsupport fun hm => (hM hm).not_gt hx]
      simp
    have := integral_Ioi_of_hasDerivAt_of_tendsto' hd i4 lim
    simpa using this
  have key : inverseSquareForm c g
      = (∫ x in Ioi 0, (deriv g x - g x / (2 * x)) ^ 2)
        + (1 / 4 - c) * ∫ x in Ioi 0, g x ^ 2 / x ^ 2 := by
    have e : ∀ x, (deriv g x - g x / (2 * x)) ^ 2
        = deriv g x ^ 2 - 1 / 4 * (g x ^ 2 / x ^ 2)
          - (g x * deriv g x / x - 1 / 2 * (g x ^ 2 / x ^ 2)) := fun x => by ring
    have j1 : IntegrableOn (fun x => deriv g x ^ 2 - 1 / 4 * (g x ^ 2 / x ^ 2)) (Ioi 0) :=
      (i1.sub (i2.const_mul _)).integrableOn
    have j2 : IntegrableOn (fun x => g x * deriv g x / x - 1 / 2 * (g x ^ 2 / x ^ 2)) (Ioi 0) :=
      (i3.sub (i2.const_mul _)).integrableOn
    have j3 : IntegrableOn (fun x => c * (g x ^ 2 / x ^ 2)) (Ioi 0) := (i2.const_mul c).integrableOn
    have j4 : IntegrableOn (fun x => 1 / 4 * (g x ^ 2 / x ^ 2)) (Ioi 0) :=
      (i2.const_mul _).integrableOn
    have e0 : inverseSquareForm c g
        = ∫ x in Ioi 0, (deriv g x ^ 2 - c * (g x ^ 2 / x ^ 2)) := by
      simp only [inverseSquareForm, mul_div_assoc]
    simp only [e]
    rw [e0, integral_sub j1 j2, ibp, integral_sub i1.integrableOn j4,
      integral_sub i1.integrableOn j3, integral_const_mul, integral_const_mul]
    ring
  rw [key]
  refine add_nonneg (integral_nonneg fun x => sq_nonneg _) (mul_nonneg (by linarith) ?_)
  exact integral_nonneg fun x => div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The form of `√x w(ln x)` after the change of variables `x = eᵗ`. -/
private theorem inverseSquareForm_sqrt_mul_comp_log (c : ℝ) {w v : ℝ → ℝ}
    (hw : ∀ t, HasDerivAt w (v t) t) :
    inverseSquareForm c (fun x => if 0 < x then √x * w (log x) else 0)
      = ∫ t, ((w t / 2 + v t) ^ 2 - c * w t ^ 2) := by
  set g : ℝ → ℝ := fun x => if 0 < x then √x * w (log x) else 0 with hg
  have hgd : ∀ t, deriv g (exp t) = (w t / 2 + v t) / √(exp t) := fun t => by
    have hx := exp_pos t
    have h1 := (hasDerivAt_sqrt hx.ne').mul ((hw (log (exp t))).comp (exp t)
      (hasDerivAt_log hx.ne'))
    have e : g =ᶠ[𝓝 (exp t)] fun x => √x * w (log x) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ite_eq_left hy
    rw [e.deriv_eq]
    refine h1.deriv.trans ?_
    simp only [Function.comp_apply, log_exp]
    have h2 : √(exp t) ^ 2 = exp t := sq_sqrt hx.le
    have h3 := (sqrt_pos.2 hx).ne'
    field_simp
    rw [h2]
    ring
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := exp) (f' := exp)
    MeasurableSet.univ (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn
    (fun x => deriv g x ^ 2 - c * g x ^ 2 / x ^ 2)
  rw [image_univ, range_exp, setIntegral_univ] at h
  rw [inverseSquareForm, h]
  congr 1
  funext t
  have hx := exp_pos t
  have h2 : √(exp t) ^ 2 = exp t := sq_sqrt hx.le
  have hgt : g (exp t) = √(exp t) * w t := by
    simp only [hg, ite_eq_left hx, log_exp]
  rw [abs_of_pos hx, smul_eq_mul, hgd, hgt, div_pow, mul_pow, h2]
  field_simp

/-- For compactly supported `w` the cross term `w w'` of `(w/2 + w')²` integrates to zero. -/
private theorem integral_sq_half_add_deriv (c : ℝ) {w v : ℝ → ℝ} (hw : ∀ t, HasDerivAt w (v t) t)
    (hv : Continuous v) (hws : HasCompactSupport w) (hvs : HasCompactSupport v) :
    ∫ t, ((w t / 2 + v t) ^ 2 - c * w t ^ 2)
      = (∫ t, v t ^ 2) - (c - 1 / 4) * ∫ t, w t ^ 2 := by
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  have i1 : Integrable fun t => v t ^ 2 :=
    (hv.pow 2).integrable_of_hasCompactSupport
      (hvs.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero))
  have i2 : Integrable fun t => w t ^ 2 :=
    (hwc.pow 2).integrable_of_hasCompactSupport
      (hws.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero))
  have i3 : Integrable fun t => w t * v t :=
    (hwc.mul hv).integrable_of_hasCompactSupport hvs.mul_left
  have hcross : ∫ t, w t * v t = 0 := by
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := w) (v := w) (u' := v) (v' := v)
      (fun t _ => hw t) (fun t _ => hw t) i3
      (i3.congr (Eventually.of_forall fun t => mul_comm _ _))
      ((hwc.mul hwc).integrable_of_hasCompactSupport hws.mul_left)
    have e : ∫ t, v t * w t = ∫ t, w t * v t :=
      integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
    rw [e] at h
    linarith
  have e : ∀ t, (w t / 2 + v t) ^ 2 - c * w t ^ 2 = v t ^ 2 + w t * v t - (c - 1 / 4) * w t ^ 2 :=
    fun t => by ring
  have j1 : Integrable fun t => v t ^ 2 + w t * v t := i1.add i3
  have j2 : Integrable fun t => (c - 1 / 4) * w t ^ 2 := i2.const_mul _
  simp only [e]
  rw [integral_sub j1 j2, integral_add i1 i3, integral_const_mul, hcross, add_zero]

/-- There is a test function on which the form is negative. -/
private theorem exists_test_neg (hc : 1 / 4 < c) :
    ∃ g : ℝ → ℝ, ∃ a b : ℝ, 0 < a ∧ a < b ∧ IsTestFunction 0 g ∧ tsupport g ⊆ Icc a b ∧
      inverseSquareForm c g < 0 := by
  -- a bump and its stretched copies
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set I := ∫ t, deriv φ t ^ 2 with hI
  set J := ∫ t, (φ t) ^ 2 with hJ
  have hφc : Continuous φ := φ.continuous
  have hJ0 : 0 < J :=
    (hφc.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (φ.hasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero))
      (fun t => sq_nonneg _) (x := 0)
      (by rw [φ.one_of_mem_closedBall (by simp [φ])]; norm_num)
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 < L ∧ I < (c - 1 / 4) * J * L ^ 2 := by
    refine ⟨I / ((c - 1 / 4) * J) + 1, ?_, ?_⟩
    · have : 0 < (c - 1 / 4) * J := mul_pos (by linarith) hJ0
      positivity
    · have h1 : 0 < (c - 1 / 4) * J := mul_pos (by linarith) hJ0
      have h2 : 0 ≤ I / ((c - 1 / 4) * J) := by positivity
      have h3 : (c - 1 / 4) * J * (I / ((c - 1 / 4) * J)) = I := mul_div_cancel₀ I h1.ne'
      nlinarith [mul_nonneg h1.le (sq_nonneg (I / ((c - 1 / 4) * J)))]
  set w : ℝ → ℝ := fun t => φ (t / L) with hw
  have hws : ContDiff ℝ ∞ w := φ.contDiff.comp (contDiff_id.div_const L)
  have hwz : ∀ t, 2 * L < |t| → w t = 0 := fun t ht => by
    refine φ.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
    exact ht.le
  have hwd : ∀ t, HasDerivAt w (deriv φ (t / L) / L) t := fun t => by
    have h := ((φ.contDiff (n := (⊤ : ℕ∞))).differentiable (by norm_num) (t / L)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const L)
    refine h.congr_deriv ?_
    ring
  -- the test function `√x w(ln x)`
  set a := exp (-(3 * L)) with ha
  set b := exp (3 * L) with hb
  set g : ℝ → ℝ := fun x => if 0 < x then √x * w (log x) else 0 with hg
  have ha0 : 0 < a := exp_pos _
  have hab : a < b := exp_lt_exp.2 (by linarith)
  have hgsupp : Function.support g ⊆ Icc (exp (-(2 * L))) (exp (2 * L)) := by
    intro x hx
    have hx0 : 0 < x := by
      by_contra h
      exact hx (ite_eq_right h)
    have habs : |log x| ≤ 2 * L := by
      by_contra h
      apply hx
      simp only [hg, ite_eq_left hx0, hwz _ (not_le.1 h), mul_zero]
    obtain ⟨h1, h2⟩ := abs_le.1 habs
    exact ⟨(le_log_iff_exp_le hx0).1 h1, (log_le_iff_le_exp hx0).1 h2⟩
  have htsupp : tsupport g ⊆ Icc a b := by
    refine (closure_minimal hgsupp isClosed_Icc).trans (Icc_subset_Icc ?_ ?_)
    · exact exp_le_exp.2 (by linarith)
    · exact exp_le_exp.2 (by linarith)
  have hsmooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge x a with hx | hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport fun hm => (htsupp hm).1.not_gt hy
    · have hx0 : 0 < x := ha0.trans_le hx
      have h1 : ContDiffAt ℝ ∞ (fun x => √x * w (log x)) x :=
        (contDiffAt_id.sqrt hx0.ne').mul (hws.contDiffAt.comp x (contDiffAt_log.2 hx0.ne'))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      exact ite_eq_left hy
  have htest : IsTestFunction 0 g :=
    ⟨hsmooth, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) htsupp,
      htsupp.trans fun x hx => ha0.trans_le hx.1⟩
  refine ⟨g, a, b, ha0, hab, htest, htsupp, ?_⟩
  have hsubst : inverseSquareForm c g
      = ∫ t, ((w t / 2 + deriv φ (t / L) / L) ^ 2 - c * w t ^ 2) :=
    inverseSquareForm_sqrt_mul_comp_log c hwd
  -- the cross term is a total derivative
  have hdφ : Continuous (deriv φ) := (φ.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by norm_num)
  have hwc : Continuous w := hws.continuous
  have hwsupp : HasCompactSupport w := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * L)) (b := 2 * L)) fun t ht => ?_
    exact hwz t (not_le.1 fun h => ht (abs_le.1 h))
  set v : ℝ → ℝ := fun t => deriv φ (t / L) / L with hv
  have hvc : Continuous v := (hdφ.comp (continuous_id.div_const L)).div_const L
  have hvsupp : HasCompactSupport v := by
    have e : v = deriv w := funext fun t => (hwd t).deriv.symm
    rw [e]
    exact hwsupp.deriv
  have hI' : ∫ t, v t ^ 2 = I / L := by
    have e : (fun t => v t ^ 2) = fun t => (deriv φ (t / L)) ^ 2 / L ^ 2 :=
      funext fun t => div_pow _ _ _
    rw [e, integral_div, Measure.integral_comp_div (fun t => deriv φ t ^ 2) L, abs_of_pos hL0,
      smul_eq_mul, ← hI]
    field_simp
  have hJ' : ∫ t, w t ^ 2 = L * J := by
    have h := Measure.integral_comp_div (fun t => (φ t) ^ 2) L
    rw [abs_of_pos hL0, smul_eq_mul, ← hJ] at h
    exact h
  have hval : inverseSquareForm c g = I / L - (c - 1 / 4) * (L * J) := by
    rw [hsubst]
    change ∫ t, ((w t / 2 + v t) ^ 2 - c * w t ^ 2) = _
    rw [integral_sq_half_add_deriv c hwd hvc hwsupp hvsupp, hI', hJ']
  rw [hval, sub_neg, div_lt_iff₀ hL0]
  linarith

private theorem inverseSquareForm_dilate (c : ℝ) (g : ℝ → ℝ) {l : ℝ} (hl : 0 < l) :
    inverseSquareForm c (fun x => g (x / l)) = inverseSquareForm c g / l := by
  have hd : ∀ x, deriv (fun x => g (x / l)) x = deriv g (x / l) / l := fun x => by
    have e : (fun x => g (x / l)) = fun x => g (l⁻¹ * x) := by
      funext y
      rw [div_eq_inv_mul]
    rw [e, deriv_comp_mul_left, smul_eq_mul, div_eq_inv_mul, div_eq_inv_mul x l]
  have e : ∀ x, deriv (fun x => g (x / l)) x ^ 2 - c * g (x / l) ^ 2 / x ^ 2
      = (deriv g (x / l) ^ 2 - c * g (x / l) ^ 2 / (x / l) ^ 2) / l ^ 2 := fun x => by
    rw [hd]
    have := hl.ne'
    field_simp
  unfold inverseSquareForm
  simp only [e]
  rw [integral_div]
  have h := integral_comp_mul_right_Ioi (fun x => deriv g x ^ 2 - c * g x ^ 2 / x ^ 2) 0
    (inv_pos.2 hl)
  simp only [zero_div, inv_inv, smul_eq_mul, ← div_eq_mul_inv] at h
  rw [h]
  field_simp

/-- **Negative directions of any dimension**: for `c > 1/4`, every `N` and every `R₀ > 0` there
are `N` test functions with disjoint supports beyond `R₀` such that the form is negative on every
combination of them other than zero. -/
theorem exists_inverseSquareForm_neg (hc : 1 / 4 < c) (N : ℕ) (hR : 0 < R₀) :
    ∃ g : Fin N → ℝ → ℝ, (∀ i, IsTestFunction R₀ (g i)) ∧
      Pairwise (fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) ∧
      ∀ α : Fin N → ℝ, α ≠ 0 → inverseSquareForm c (fun x => ∑ i, α i * g i x) < 0 := by
  obtain ⟨f, a, b, ha, hab, hf, hfs, hneg⟩ := exists_test_neg hc
  -- the dilations by `l i = (2b/a)^i · 2R₀/a`
  set r := 2 * b / a with hr
  have hr1 : 1 < r := by
    rw [hr, lt_div_iff₀ ha]
    linarith
  set l : Fin N → ℝ := fun i => r ^ (i : ℕ) * (2 * R₀ / a) with hl
  have hl0 : ∀ i, 0 < l i := fun i => by
    have : 0 < r := one_pos.trans hr1
    positivity
  set g : Fin N → ℝ → ℝ := fun i x => f (x / l i) with hg
  have hsupp : ∀ i, tsupport (g i) ⊆ Icc (a * l i) (b * l i) := by
    intro i
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    have h := hfs (subset_tsupport f hx)
    exact ⟨(le_div_iff₀ (hl0 i)).1 h.1, (div_le_iff₀ (hl0 i)).1 h.2⟩
  have htest : ∀ i, IsTestFunction R₀ (g i) := by
    intro i
    refine ⟨hf.smooth.comp (contDiff_id.div_const _),
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hsupp i), (hsupp i).trans
        fun x hx => ?_⟩
    have h1 : 2 * R₀ ≤ a * l i := by
      have h2 : (1 : ℝ) ≤ r ^ (i : ℕ) := one_le_pow₀ hr1.le
      have e : a * l i = 2 * R₀ * r ^ (i : ℕ) := by
        simp only [hl]
        field_simp
      rw [e]
      exact le_mul_of_one_le_right (by positivity) h2
    exact lt_of_lt_of_le (show R₀ < 2 * R₀ by linarith) (h1.trans hx.1)
  have hlt : ∀ i j : Fin N, i < j → b * l i < a * l j := by
    intro i j hij
    have h1 : r ^ ((i : ℕ) + 1) ≤ r ^ (j : ℕ) := pow_le_pow_right₀ hr1.le hij
    have h2 : b < a * r := by
      have e : a * r = 2 * b := by
        rw [hr]
        field_simp
      rw [e]
      linarith
    have h3 : 0 < r ^ (i : ℕ) * (2 * R₀ / a) := hl0 i
    calc b * l i < a * r * l i := mul_lt_mul_of_pos_right h2 (hl0 i)
      _ = a * (r ^ ((i : ℕ) + 1) * (2 * R₀ / a)) := by
        simp only [hl, pow_succ]
        ring
      _ ≤ a * l j := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 (by positivity)) ha.le
  have hdisj : Pairwise (fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hi hj => ?_
    have h1 := hsupp i hi
    have h2 := hsupp j hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact ((h1.2.trans_lt (hlt i j h)).trans_le h2.1).false
    · exact ((h2.2.trans_lt (hlt j i h)).trans_le h1.1).false
  refine ⟨g, htest, hdisj, fun α hα => ?_⟩
  -- the cross terms vanish
  have zero : ∀ i x, x ∉ tsupport (g i) → g i x = 0 ∧ deriv (g i) x = 0 := by
    intro i x hx
    refine ⟨image_eq_zero_of_notMem_tsupport hx, ?_⟩
    rw [(notMem_tsupport_iff_eventuallyEq.1 hx).deriv_eq]
    exact deriv_const x 0
  have hsplit : ∀ x, deriv (fun x => ∑ i, α i * g i x) x ^ 2
      - c * (∑ i, α i * g i x) ^ 2 / x ^ 2
      = ∑ i, α i ^ 2 * (deriv (g i) x ^ 2 - c * g i x ^ 2 / x ^ 2) := by
    intro x
    have hd : deriv (fun x => ∑ i, α i * g i x) x = ∑ i, α i * deriv (g i) x :=
      (HasDerivAt.fun_sum fun i _ =>
        (((htest i).smooth.differentiable (by norm_num)) x).hasDerivAt.const_mul (α i)).deriv
    rw [hd]
    by_cases h : ∃ k, x ∈ tsupport (g k)
    · obtain ⟨k, hk⟩ := h
      have other : ∀ i, i ≠ k → g i x = 0 ∧ deriv (g i) x = 0 := fun i hi =>
        zero i x fun hx => Set.disjoint_left.1 (hdisj hi) hx hk
      rw [Finset.sum_eq_single k (fun i _ hi => by rw [(other i hi).2, mul_zero]) (by simp),
        Finset.sum_eq_single k (fun i _ hi => by rw [(other i hi).1, mul_zero]) (by simp),
        Finset.sum_eq_single k (fun i _ hi => by
          rw [(other i hi).1, (other i hi).2]; ring) (by simp)]
      ring
    · have all : ∀ i, g i x = 0 ∧ deriv (g i) x = 0 := fun i =>
        zero i x fun hx => h ⟨i, hx⟩
      simp [fun i => (all i).1, fun i => (all i).2]
  have hint : ∀ i, IntegrableOn
      (fun x => α i ^ 2 * (deriv (g i) x ^ 2 - c * g i x ^ 2 / x ^ 2)) (Ioi 0) := fun i => by
    obtain ⟨i1, i2, -⟩ := (htest i).integrable_parts hR.le
    have h := (i1.sub (i2.const_mul c)).const_mul (α i ^ 2)
    refine (h.congr (Eventually.of_forall fun x => ?_)).integrableOn
    simp only [Pi.sub_apply, mul_div_assoc]
  have hval : inverseSquareForm c (fun x => ∑ i, α i * g i x)
      = ∑ i, α i ^ 2 * (inverseSquareForm c f / l i) := by
    unfold inverseSquareForm
    simp only [hsplit]
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    exact congrArg _ (inverseSquareForm_dilate c f (hl0 i))
  rw [hval]
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hα
  have hterm : ∀ i, inverseSquareForm c f / l i < 0 := fun i => div_neg_of_neg_of_pos hneg (hl0 i)
  refine Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hterm i).le)
    ⟨k, Finset.mem_univ _, mul_neg_of_pos_of_neg ?_ (hterm k)⟩
  exact pow_two_pos_of_ne_zero hk

end PhysicsMath.Mathematics
