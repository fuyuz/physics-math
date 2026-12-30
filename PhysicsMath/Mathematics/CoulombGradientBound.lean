module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The inverse distance is bounded by the gradient in three dimensions

For a `C¹` function `f` on `ℝ³` with `f` and its first derivatives square integrable, and every
point `y`: `∫ f(x)²/|x - y| dx ≤ ‖∇f‖ ‖f‖`. This is the inequality that follows from
`div (x/|x|) = 2/|x|`; the constant is sharp. Pure mathematics; no physical assumption is used.

## Main definitions
- `gradientSq f x`: `∑_i (∂_i f)²`

## Main results
- `integrable_sq_div_dist`, `integral_sq_div_dist_le`
-/

@[expose] public section

open MeasureTheory Filter Real
open scoped Topology ENNReal

namespace PhysicsMath.Mathematics

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The square `∑_i (∂_i f)²` of the gradient. -/
noncomputable def gradientSq (f : E₃ → ℝ) (x : E₃) : ℝ :=
  ∑ i, fderiv ℝ f x (EuclideanSpace.single i 1) ^ 2

/-- The Cauchy–Schwarz inequality after integration by parts: for a field `u` with `|u| ≤ 1` and
bounded derivatives `v_i = ∂_i u_i`, `(∫ (div u) f²)² ≤ 4 ∫ |∇f|² ∫ f²`. -/
private theorem sq_integral_div_mul_sq_le {f : E₃ → ℝ} (hf : ContDiff ℝ 1 f)
    (h2 : Integrable fun x => f x ^ 2)
    (hd : ∀ i : Fin 3, Integrable fun x => fderiv ℝ f x (EuclideanSpace.single i 1) ^ 2)
    {u v : Fin 3 → E₃ → ℝ} (huc : ∀ i, Continuous (u i)) (hvc : ∀ i, Continuous (v i))
    (husum : ∀ x, ∑ i, u i x ^ 2 ≤ 1) {C : ℝ} (hv1 : ∀ i x, ‖v i x‖ ≤ C)
    (hderiv : ∀ i x, HasLineDerivAt ℝ (u i) (v i x) x (EuclideanSpace.single i 1)) :
    (∑ i, ∫ x, v i x * f x ^ 2) ^ 2 ≤ 4 * (∫ x, gradientSq f x) * ∫ x, f x ^ 2 := by
  set e : Fin 3 → E₃ := fun i => EuclideanSpace.single i 1 with he
  set d : Fin 3 → E₃ → ℝ := fun i x => 2 * (f x * fderiv ℝ f x (e i)) with hdd
  have hu1 : ∀ i x, ‖u i x‖ ≤ 1 := fun i x => by
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact (Finset.single_le_sum (f := fun i => u i x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (husum x)
  have hdc : ∀ i, Continuous fun x => fderiv ℝ f x (e i) := fun i =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdi : ∀ i, Integrable (d i) := fun i => by
    refine (h2.add (hd i)).mono' (continuous_const.mul
      (hf.continuous.mul (hdc i))).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp only [hdd, Pi.add_apply]
    rw [norm_mul, norm_mul, Real.norm_two, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
    have h1 := two_mul_le_add_sq |f x| |fderiv ℝ f x (e i)|
    rwa [sq_abs, sq_abs] at h1
  have hud : ∀ i, Integrable fun x => u i x * d i x := fun i =>
    (hdi i).bdd_mul (huc i).aestronglyMeasurable (Eventually.of_forall (hu1 i))
  have hvf : ∀ i, Integrable fun x => v i x * f x ^ 2 := fun i =>
    h2.bdd_mul (hvc i).aestronglyMeasurable (Eventually.of_forall (hv1 i))
  have huf : ∀ i, Integrable fun x => u i x * f x ^ 2 := fun i =>
    h2.bdd_mul (huc i).aestronglyMeasurable (Eventually.of_forall (hu1 i))
  have huuf : ∀ i, Integrable fun x => u i x ^ 2 * f x ^ 2 := fun i =>
    h2.bdd_mul (c := 1) ((huc i).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hu1 i x))
  have hibp : ∀ i, ∫ x, u i x * d i x = -∫ x, v i x * f x ^ 2 := by
    intro i
    have hf' : ∀ x, HasLineDerivAt ℝ (fun z => f z ^ 2) (d i x) x (e i) := by
      intro x
      have h := ((hf.differentiable one_ne_zero x).hasFDerivAt.pow 2).hasLineDerivAt (e i)
      refine h.congr_deriv ?_
      simp only [hdd, Nat.add_one_sub_one, pow_one, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (v := e i)
      (f := u i) (f' := v i) (g := fun x => f x ^ 2) (g' := d i)
      (hvf i) (hud i) (huf i) (fun x _ => hderiv i x) (fun x _ => hf' x)
  -- the square of `∂f + l u f` is nonnegative
  set T := ∫ x, gradientSq f x with hT
  set N := ∫ x, f x ^ 2 with hN
  set D := ∑ i, ∫ x, v i x * f x ^ 2 with hD
  have hTi : T = ∑ i, ∫ x, fderiv ℝ f x (e i) ^ 2 :=
    integral_finsetSum _ fun i _ => hd i
  have huu : ∑ i, ∫ x, u i x ^ 2 * f x ^ 2 ≤ N := by
    rw [← integral_finsetSum _ fun i _ => huuf i]
    refine integral_mono (integrable_finsetSum _ fun i _ => huuf i) h2 fun x => ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (husum x) (sq_nonneg _)).trans_eq (one_mul _)
  have hquad : ∀ l : ℝ, 0 ≤ N * (l * l) + -D * l + T := by
    intro l
    have h1 : ∀ i, 0 ≤ (∫ x, fderiv ℝ f x (e i) ^ 2) + l ^ 2 * (∫ x, u i x ^ 2 * f x ^ 2)
        - l * ∫ x, v i x * f x ^ 2 := by
      intro i
      have h0 : 0 ≤ ∫ x, (fderiv ℝ f x (e i) + l * u i x * f x) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have hx : ∀ x, (fderiv ℝ f x (e i) + l * u i x * f x) ^ 2
          = fderiv ℝ f x (e i) ^ 2 + l ^ 2 * (u i x ^ 2 * f x ^ 2) + l * (u i x * d i x) := by
        intro x
        simp only [hdd]
        ring
      have h12 : Integrable fun x => fderiv ℝ f x (e i) ^ 2 + l ^ 2 * (u i x ^ 2 * f x ^ 2) :=
        (hd i).add ((huuf i).const_mul _)
      simp only [hx] at h0
      rw [integral_add h12 ((hud i).const_mul _), integral_add (hd i) ((huuf i).const_mul _),
        integral_const_mul, integral_const_mul, hibp] at h0
      linarith
    have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← hTi, ← hD] at h3
    have h4 := mul_le_mul_of_nonneg_left huu (sq_nonneg l)
    have e1 : N * (l * l) = l ^ 2 * N := by ring
    linarith
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  linarith

/-- `∂_i ((x_i - y_i)/s) = 1/s - (x_i - y_i)²/s³` for `s = √(|x - y|² + ε²)`. -/
private theorem hasLineDerivAt_coord_div_softened (y x : E₃) (i : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    HasLineDerivAt ℝ (fun z : E₃ => (z i - y i) / √(‖z - y‖ ^ 2 + ε ^ 2))
      (1 / √(‖x - y‖ ^ 2 + ε ^ 2) - (x i - y i) ^ 2 / √(‖x - y‖ ^ 2 + ε ^ 2) ^ 3) x
      (EuclideanSpace.single i 1) := by
  have hρ : 0 < ‖x - y‖ ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hε 2)
  have h0 : x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = x := by simp
  have hxi : HasDerivAt (fun t : ℝ => (x + t • EuclideanSpace.single i (1 : ℝ)) i - y i) 1 0 := by
    have c : (fun t : ℝ => (x + t • EuclideanSpace.single i (1 : ℝ)) i - y i)
        = fun t => x i + t - y i := by
      funext t
      simp
    rw [c]
    exact ((hasDerivAt_id (0 : ℝ)).const_add (x i)).sub_const (y i)
  have hn : HasLineDerivAt ℝ (fun z : E₃ => ‖z - y‖ ^ 2) (2 * (x i - y i)) x
      (EuclideanSpace.single i 1) := by
    have := ((hasFDerivAt_id x).sub_const y).norm_sq.hasLineDerivAt (EuclideanSpace.single i 1)
    refine this.congr_deriv ?_
    simp [EuclideanSpace.inner_single_right]
  rw [HasLineDerivAt] at hn ⊢
  have hr := (hn.add_const (ε ^ 2)).sqrt (by rw [h0]; exact hρ.ne')
  have h1 := hxi.div hr (by rw [h0]; exact (sqrt_pos.2 hρ).ne')
  rw [h0] at h1
  refine h1.congr_deriv ?_
  have h5 := (sqrt_pos.2 hρ).ne'
  field_simp

/-- The inequality with `√(|x - y|² + ε²)` in place of `|x - y|`. -/
private theorem soft_bound {f : E₃ → ℝ} (hf : ContDiff ℝ 1 f) (h2 : Integrable fun x => f x ^ 2)
    (hd : ∀ i : Fin 3, Integrable fun x => fderiv ℝ f x (EuclideanSpace.single i 1) ^ 2)
    (y : E₃) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => f x ^ 2 / √(‖x - y‖ ^ 2 + ε ^ 2)) ∧
      (∫ x, f x ^ 2 / √(‖x - y‖ ^ 2 + ε ^ 2)) ^ 2
        ≤ (∫ x, gradientSq f x) * ∫ x, f x ^ 2 := by
  set s : E₃ → ℝ := fun x => √(‖x - y‖ ^ 2 + ε ^ 2) with hs
  have hρ : ∀ x : E₃, 0 < ‖x - y‖ ^ 2 + ε ^ 2 := fun x =>
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hε 2)
  have hs0 : ∀ x, 0 < s x := fun x => sqrt_pos.2 (hρ x)
  have hs2 : ∀ x, s x ^ 2 = ‖x - y‖ ^ 2 + ε ^ 2 := fun x => sq_sqrt (hρ x).le
  have hsε : ∀ x, ε ≤ s x := fun x => by
    refine (sqrt_sq hε.le).symm.le.trans (sqrt_le_sqrt ?_)
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hsc : Continuous s :=
    (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).sqrt
  set u : Fin 3 → E₃ → ℝ := fun i x => (x i - y i) / s x with hu
  set v : Fin 3 → E₃ → ℝ := fun i x => 1 / s x - (x i - y i) ^ 2 / s x ^ 3 with hv
  have coord : ∀ i (x : E₃), |x i - y i| ≤ s x := fun i x => by
    have h1 := PiLp.norm_apply_le (x - y) i
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ((sqrt_sq (norm_nonneg _)).symm.le.trans (sqrt_le_sqrt ?_))
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hxc : ∀ i, Continuous fun x : E₃ => x i - y i := fun i =>
    (PiLp.continuous_apply 2 _ i).sub continuous_const
  have huc : ∀ i, Continuous (u i) := fun i => (hxc i).div hsc fun x => (hs0 x).ne'
  have hvc : ∀ i, Continuous (v i) := fun i =>
    (continuous_const.div hsc fun x => (hs0 x).ne').sub
      (((hxc i).pow 2).div (hsc.pow 3) fun x => pow_ne_zero 3 (hs0 x).ne')
  have hv1 : ∀ i x, ‖v i x‖ ≤ 2 / ε := fun i x => by
    have h1 : 1 / s x ≤ 1 / ε := one_div_le_one_div_of_le hε (hsε x)
    have h3 : (x i - y i) ^ 2 / s x ^ 3 ≤ 1 / s x := by
      have h4 := pow_le_pow_left₀ (abs_nonneg _) (coord i x) 2
      rw [sq_abs] at h4
      have h5 := hs0 x
      rw [div_le_div_iff₀ (pow_pos h5 3) h5]
      have h6 := mul_le_mul_of_nonneg_right h4 h5.le
      refine h6.trans_eq ?_
      ring
    have p1 : 0 ≤ 1 / s x := (one_div_pos.2 (hs0 x)).le
    have p2 : 0 ≤ (x i - y i) ^ 2 / s x ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg (hs0 x).le _)
    simp only [hv]
    rw [Real.norm_eq_abs, abs_le, show 2 / ε = 1 / ε + 1 / ε by ring]
    constructor <;> linarith
  have hsum : ∀ x : E₃, ∑ i, (x i - y i) ^ 2 = ‖x - y‖ ^ 2 := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have husum : ∀ x, ∑ i, u i x ^ 2 ≤ 1 := fun x => by
    simp only [hu, div_pow, ← Finset.sum_div, hsum, hs2]
    exact (div_le_one (hρ x)).2 (le_add_of_nonneg_right (sq_nonneg _))
  have hsint : Integrable fun x => f x ^ 2 / s x := by
    refine (h2.const_mul ε⁻¹).mono' ((hf.continuous.pow 2).div hsc
      fun x => (hs0 x).ne').aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hs0 x).le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (hsε x)) (sq_nonneg _)
  -- `div u` is at least `2/s`
  have hvf : ∀ i, Integrable fun x => v i x * f x ^ 2 := fun i =>
    h2.bdd_mul (hvc i).aestronglyMeasurable (Eventually.of_forall (hv1 i))
  have hDle : 2 * ∫ x, f x ^ 2 / s x ≤ ∑ i, ∫ x, v i x * f x ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => hvf i, ← integral_const_mul]
    refine integral_mono (hsint.const_mul _) (integrable_finsetSum _ fun i _ => hvf i) fun x => ?_
    have h4 : ∑ i, v i x = 3 / s x - ‖x - y‖ ^ 2 / s x ^ 3 := by
      simp only [hv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.sum_div, hsum, nsmul_eq_mul, Nat.cast_ofNat, mul_one_div]
    have h5 : 2 / s x ≤ ∑ i, v i x := by
      have h6 := hs0 x
      have e1 : ∑ i, v i x - 2 / s x = ε ^ 2 / s x ^ 3 := by
        have e2 : ‖x - y‖ ^ 2 = s x ^ 2 - ε ^ 2 := by rw [hs2]; ring
        rw [h4, e2]
        field_simp
        ring
      have p : 0 ≤ ε ^ 2 / s x ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg h6.le _)
      linarith
    rw [← Finset.sum_mul]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h5 (sq_nonneg _))
    ring
  have hI : 0 ≤ ∫ x, f x ^ 2 / s x :=
    integral_nonneg fun x => div_nonneg (sq_nonneg _) (hs0 x).le
  refine ⟨hsint, ?_⟩
  have h6 := sq_integral_div_mul_sq_le hf h2 hd huc hvc husum hv1
    fun i x => hasLineDerivAt_coord_div_softened y x i hε
  have h7 := pow_le_pow_left₀ (mul_nonneg zero_le_two hI) hDle 2
  nlinarith

private theorem lintegral_sq_div_dist_le {f : E₃ → ℝ} (hf : ContDiff ℝ 1 f)
    (h2 : Integrable fun x => f x ^ 2)
    (hd : ∀ i : Fin 3, Integrable fun x => fderiv ℝ f x (EuclideanSpace.single i 1) ^ 2)
    (y : E₃) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 2 / ‖x - y‖)
      ≤ ENNReal.ofReal √((∫ x, gradientSq f x) * ∫ x, f x ^ 2) := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  set F : ℕ → E₃ → ℝ≥0∞ := fun n x => ENNReal.ofReal (f x ^ 2 / √(‖x - y‖ ^ 2 + ε n ^ 2))
  have hlim : ∀ᵐ x : E₃, liminf (fun n => F n x) atTop = ENNReal.ofReal (f x ^ 2 / ‖x - y‖) := by
    filter_upwards [Measure.ae_ne volume y] with x hx
    refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal (tendsto_const_nhds.div ?_
      (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))))
    have h1 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h3 := ((h1.pow 2).const_add (‖x - y‖ ^ 2)).sqrt
    rwa [zero_pow two_ne_zero, add_zero, sqrt_sq (norm_nonneg _)] at h3
  have hFm : ∀ n, Measurable (F n) := fun n =>
    ((hf.continuous.measurable.pow_const 2).div (by fun_prop)).ennreal_ofReal
  rw [← lintegral_congr_ae hlim]
  refine (lintegral_liminf_le hFm).trans (liminf_le_of_frequently_le'
    (Frequently.of_forall fun n => ?_))
  obtain ⟨hi, hb⟩ := soft_bound hf h2 hd y (hε0 n)
  simp only [F]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (sqrt_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (sqrt_sq (integral_nonneg fun x => ?_)).symm.le.trans (sqrt_le_sqrt hb)
  exact div_nonneg (sq_nonneg _) (sqrt_nonneg _)

/-- `f²/|x - y|` is integrable. -/
theorem integrable_sq_div_dist {f : E₃ → ℝ} (hf : ContDiff ℝ 1 f)
    (h2 : Integrable fun x => f x ^ 2)
    (hd : ∀ i : Fin 3, Integrable fun x => fderiv ℝ f x (EuclideanSpace.single i 1) ^ 2)
    (y : E₃) : Integrable fun x => f x ^ 2 / ‖x - y‖ := by
  refine ⟨((hf.continuous.measurable.pow_const 2).div (by fun_prop)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (norm_nonneg _))]
  exact (lintegral_sq_div_dist_le hf h2 hd y).trans_lt ENNReal.ofReal_lt_top

/-- **`∫ f²/|x - y| ≤ ‖∇f‖ ‖f‖`** in three dimensions. -/
theorem integral_sq_div_dist_le {f : E₃ → ℝ} (hf : ContDiff ℝ 1 f)
    (h2 : Integrable fun x => f x ^ 2)
    (hd : ∀ i : Fin 3, Integrable fun x => fderiv ℝ f x (EuclideanSpace.single i 1) ^ 2)
    (y : E₃) :
    ∫ x, f x ^ 2 / ‖x - y‖ ≤ √((∫ x, gradientSq f x) * ∫ x, f x ^ 2) := by
  have h := lintegral_sq_div_dist_le hf h2 hd y
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_div_dist hf h2 hd y)
    (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (norm_nonneg _))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (sqrt_nonneg _)).1 h

end PhysicsMath.Mathematics
