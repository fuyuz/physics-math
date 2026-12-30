module

public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import PhysicsMath.Mathematics.JacobiAmplitude

/-!
# Gauss's formula for the elliptic integral

`∫₀^{π/2} dψ/√(a² cos² ψ + b² sin² ψ) = π/(2 M(a, b))`, where `M` is the arithmetic–geometric
mean. Pure analysis; no physical assumption is used.

The proof: with `t = b tan ψ` the integral is half of `J(a, b) = ∫ dt/√((a² + t²)(b² + t²))`, and
the substitution `u = (t - ab/t)/2` shows that `J` is unchanged when `(a, b)` is replaced by the
two means.

## Main results
- `integral_inv_sqrt_cos_sin_agm`: Gauss's formula
- `ellipticF_eq_agm`: `F(π/2, k) = π/(2 M(1, √(1 - k²)))`

## References
- G. Almkvist, B. Berndt, *Gauss, Landen, Ramanujan, the Arithmetic-Geometric Mean, Ellipses, π,
  and the Ladies Diary*, Am. Math. Mon. **95**, 585 (1988), doi 10.2307/2323302
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology NNReal

namespace PhysicsMath.Mathematics

/-- `1/√((a² + t²)(b² + t²))`. -/
private noncomputable def gaussIntegrand (a b t : ℝ) : ℝ := (√((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)))⁻¹

private theorem continuous_gaussIntegrand {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (gaussIntegrand a b) := by
  unfold gaussIntegrand
  refine (by fun_prop : Continuous fun t : ℝ => √((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2))).inv₀
    fun t => (sqrt_pos.2 (by positivity)).ne'

private theorem integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹ := by
  have h := (integrable_inv_one_add_sq.comp_mul_right' (inv_ne_zero hc.ne')).const_mul (c ^ 2)⁻¹
  refine h.congr (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← mul_inv]
  congr 1
  field_simp

private theorem integral_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹ = π / c := by
  have e : ∀ t : ℝ, (c ^ 2 + t ^ 2)⁻¹ = (c ^ 2)⁻¹ * (1 + (t * c⁻¹) ^ 2)⁻¹ := fun t => by
    rw [← mul_inv]
    congr 1
    field_simp
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_mul_right (fun u : ℝ => (1 + u ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hc, smul_eq_mul]
  field_simp

private theorem gaussIntegrand_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) (t : ℝ) :
    gaussIntegrand a b t ≤ (c ^ 2 + t ^ 2)⁻¹ := by
  refine inv_anti₀ (by positivity) (le_sqrt_of_sq_le ?_)
  rw [sq]
  gcongr

private theorem le_gaussIntegrand {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ c) (hb' : b ≤ c)
    (t : ℝ) : (c ^ 2 + t ^ 2)⁻¹ ≤ gaussIntegrand a b t := by
  have hc : 0 < c := ha.trans_le ha'
  refine inv_anti₀ (sqrt_pos.2 (by positivity)) ((sqrt_le_left (by positivity)).2 ?_)
  rw [sq (c ^ 2 + t ^ 2)]
  gcongr

private theorem integrable_gaussIntegrand {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (gaussIntegrand a b) := by
  refine (integrable_inv_sq_add_sq (lt_min ha hb)).mono'
    (continuous_gaussIntegrand ha hb).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_of_nonneg (show 0 ≤ gaussIntegrand a b t from inv_nonneg.2 (sqrt_nonneg _))]
  exact gaussIntegrand_le (lt_min ha hb) (min_le_left _ _) (min_le_right _ _) t

/-- **The invariance under the arithmetic and geometric means**, by `u = (t - ab/t)/2`. -/
private theorem integral_gaussIntegrand_means {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t, gaussIntegrand ((a + b) / 2) (√(a * b)) t = ∫ t, gaussIntegrand a b t := by
  set c := a * b with hc
  have hc0 : 0 < c := mul_pos ha hb
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t => (t - c / t) / 2)
      ((1 + c / t ^ 2) / 2) (Ioi 0) t := fun t ht => by
    refine ((((hasDerivAt_id' t).sub
      ((hasDerivAt_inv (ne_of_gt ht)).const_mul c)).div_const 2).congr_deriv ?_).hasDerivWithinAt
    ring
  have hmono : StrictMonoOn (fun t => (t - c / t) / 2) (Ioi 0) := fun s hs t _ hst => by
    have : c / t ≤ c / s := div_le_div_of_nonneg_left hc0.le hs hst.le
    dsimp only
    linarith
  have himg : (fun t => (t - c / t) / 2) '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun y => ?_
    have h2 := sq_sqrt (show 0 ≤ y ^ 2 + c by positivity)
    have hs : |y| < √(y ^ 2 + c) := by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hx : 0 < y + √(y ^ 2 + c) := by linarith [neg_abs_le y]
    refine ⟨_, hx, ?_⟩
    have h3 : c / (y + √(y ^ 2 + c)) = √(y ^ 2 + c) - y := by
      rw [div_eq_iff hx.ne']
      linear_combination -h2
    simp only [h3]
    ring
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hmono.injOn
    (gaussIntegrand ((a + b) / 2) (√c))
  rw [himg, Measure.restrict_univ] at h
  have key : ∀ t ∈ Ioi (0 : ℝ), |(1 + c / t ^ 2) / 2|
      • gaussIntegrand ((a + b) / 2) (√c) ((t - c / t) / 2) = 2 * gaussIntegrand a b |t| := by
    intro t (ht : 0 < t)
    have P : 0 < (a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2) := by positivity
    have e : (((a + b) / 2) ^ 2 + ((t - c / t) / 2) ^ 2) * (√c ^ 2 + ((t - c / t) / 2) ^ 2)
        = (a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2) * ((t ^ 2 + c) / (4 * t ^ 2)) ^ 2 := by
      rw [sq_sqrt hc0.le, hc]
      field_simp
      ring
    rw [abs_of_nonneg (by positivity), abs_of_pos ht, gaussIntegrand, gaussIntegrand, e,
      sqrt_mul P.le, sqrt_sq (by positivity), smul_eq_mul]
    have := (sqrt_pos.2 P).ne'
    have : t ^ 2 + c ≠ 0 := by positivity
    field_simp
    ring
  rw [h, setIntegral_congr_fun measurableSet_Ioi key, integral_const_mul, ← integral_comp_abs]
  congr 1
  funext t
  simp only [gaussIntegrand, sq_abs]

private theorem integral_gaussIntegrand_agmSequences (n : ℕ) {x y : ℝ≥0} (hx : 0 < x)
    (hy : 0 < y) :
    ∫ t, gaussIntegrand (agmSequences x y n).1 (agmSequences x y n).2 t
      = ∫ t, gaussIntegrand x y t := by
  have step : ∀ {x y : ℝ≥0}, 0 < x → 0 < y →
      ∫ t, gaussIntegrand (NNReal.sqrt (x * y)) ((x + y) / 2 : ℝ≥0) t
        = ∫ t, gaussIntegrand x y t := by
    intro x y hx hy
    have e : ∀ a b : ℝ, gaussIntegrand a b = gaussIntegrand b a := fun a b => by
      funext t
      rw [gaussIntegrand, gaussIntegrand, mul_comm]
    rw [e, Real.coe_sqrt, NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    exact integral_gaussIntegrand_means (NNReal.coe_pos.2 hx) (NNReal.coe_pos.2 hy)
  induction n generalizing x y with
  | zero => exact step hx hy
  | succ n ih =>
    rw [agmSequences_succ, ih (NNReal.sqrt_pos.2 (mul_pos hx hy)) (by positivity), step hx hy]

private theorem integral_gaussIntegrand_eq {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    ∫ t, gaussIntegrand a b t = π / agm a b := by
  have hM : (agm a b : ℝ) ≠ 0 := (NNReal.coe_pos.2 (agm_pos ha hb)).ne'
  have pos : ∀ n, 0 < (agmSequences a b n).1 ∧ 0 < (agmSequences a b n).2 := fun n => by
    have h1 : 0 < (agmSequences a b 0).1 := by
      rw [agmSequences_zero]
      exact NNReal.sqrt_pos.2 (mul_pos ha hb)
    have h2 : 0 < (agmSequences a b n).1 := h1.trans_le (agmSequences_fst_monotone n.zero_le)
    exact ⟨h2, h2.trans_le (agmSequences_fst_le_snd n n)⟩
  have lim : ∀ {u : ℕ → ℝ≥0}, Tendsto u atTop (𝓝 (agm a b)) →
      Tendsto (fun n => π / (u n : ℝ)) atTop (𝓝 (π / agm a b)) := fun h =>
    tendsto_const_nhds.div (NNReal.tendsto_coe.2 h) hM
  have bounds : ∀ n, π / (agmSequences a b n).2 ≤ ∫ t, gaussIntegrand a b t
      ∧ ∫ t, gaussIntegrand a b t ≤ π / (agmSequences a b n).1 := fun n => by
    have h1 := NNReal.coe_pos.2 (pos n).1
    have h2 := NNReal.coe_pos.2 (pos n).2
    have h12 := NNReal.coe_le_coe.2 (agmSequences_fst_le_snd (x := a) (y := b) n n)
    rw [← integral_gaussIntegrand_agmSequences n ha hb, ← integral_inv_sq_add_sq h1,
      ← integral_inv_sq_add_sq h2]
    exact ⟨integral_mono (integrable_inv_sq_add_sq h2) (integrable_gaussIntegrand h1 h2)
        (le_gaussIntegrand h1 h2 h12 le_rfl),
      integral_mono (integrable_gaussIntegrand h1 h2) (integrable_inv_sq_add_sq h1)
        (gaussIntegrand_le h1 le_rfl h12)⟩
  exact le_antisymm
    (ge_of_tendsto' (lim tendsto_agmSequences_fst_agm) fun n => (bounds n).2)
    (le_of_tendsto' (lim tendsto_agmSequences_snd_agm) fun n => (bounds n).1)

/-- **Gauss**: `∫₀^{π/2} dψ/√(a² cos² ψ + b² sin² ψ) = π/(2 M(a, b))`. -/
theorem integral_inv_sqrt_cos_sin_agm {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    ∫ ψ in (0 : ℝ)..π / 2, (√((a : ℝ) ^ 2 * cos ψ ^ 2 + (b : ℝ) ^ 2 * sin ψ ^ 2))⁻¹
      = π / (2 * agm a b) := by
  set f : ℝ → ℝ := fun ψ => (√((a : ℝ) ^ 2 * cos ψ ^ 2 + (b : ℝ) ^ 2 * sin ψ ^ 2))⁻¹ with hf
  have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 ha
  have hb' : (0 : ℝ) < b := NNReal.coe_pos.2 hb
  have hfc : Continuous f := by
    refine (by fun_prop : Continuous fun ψ : ℝ =>
      √((a : ℝ) ^ 2 * cos ψ ^ 2 + (b : ℝ) ^ 2 * sin ψ ^ 2)).inv₀ fun ψ => (Real.sqrt_pos.2 ?_).ne'
    rcases le_total (a : ℝ) b with h | h
    · have : (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ ha'.le h 2
      nlinarith [sin_sq_add_cos_sq ψ, sq_nonneg (sin ψ), pow_pos ha' 2]
    · have : (b : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := pow_le_pow_left₀ hb'.le h 2
      nlinarith [sin_sq_add_cos_sq ψ, sq_nonneg (cos ψ), pow_pos hb' 2]
  -- `t = b tan ψ`
  have hd : ∀ ψ ∈ Ioo (-(π / 2)) (π / 2), HasDerivWithinAt (fun ψ => b * tan ψ)
      (b * (1 / cos ψ ^ 2)) (Ioo (-(π / 2)) (π / 2)) ψ := fun ψ hψ =>
    ((hasDerivAt_tan (cos_pos_of_mem_Ioo hψ).ne').const_mul (b : ℝ)).hasDerivWithinAt
  have hinj : InjOn (fun ψ => b * tan ψ) (Ioo (-(π / 2)) (π / 2)) := fun x hx y hy h =>
    injOn_tan hx hy (mul_left_cancel₀ hb'.ne' h)
  have himg : (fun ψ => b * tan ψ) '' Ioo (-(π / 2)) (π / 2) = univ := by
    refine eq_univ_of_forall fun y => ⟨arctan (y / b), arctan_mem_Ioo _, ?_⟩
    simp only [tan_arctan, mul_div_cancel₀ _ hb'.ne']
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj
    (gaussIntegrand a b)
  rw [himg, Measure.restrict_univ] at h
  have key : ∀ ψ ∈ Ioo (-(π / 2)) (π / 2),
      |(b : ℝ) * (1 / cos ψ ^ 2)| • gaussIntegrand a b (b * tan ψ) = f ψ := by
    intro ψ hψ
    have hc := cos_pos_of_mem_Ioo hψ
    have S : 0 < (a : ℝ) ^ 2 * cos ψ ^ 2 + (b : ℝ) ^ 2 * sin ψ ^ 2 := by
      have := mul_pos (pow_pos ha' 2) (pow_pos hc 2)
      positivity
    have e : ((a : ℝ) ^ 2 + (b * tan ψ) ^ 2) * ((b : ℝ) ^ 2 + (b * tan ψ) ^ 2)
        = ((a : ℝ) ^ 2 * cos ψ ^ 2 + (b : ℝ) ^ 2 * sin ψ ^ 2) * (b / cos ψ ^ 2) ^ 2 := by
      rw [tan_eq_sin_div_cos]
      field_simp
      linear_combination sin_sq_add_cos_sq ψ
    have := (sqrt_pos.2 S).ne'
    rw [abs_of_nonneg (by positivity), gaussIntegrand, e, sqrt_mul S.le,
      sqrt_sq (by positivity), smul_eq_mul, hf]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo key, integral_gaussIntegrand_eq ha hb] at h
  have hπ := pi_div_two_pos
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable _ 0)
      (hfc.intervalIntegrable _ _)] at h
  have even : ∫ ψ in -(π / 2)..0, f ψ = ∫ ψ in (0 : ℝ)..π / 2, f ψ := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π / 2) f
    rw [neg_zero] at this
    rw [← this]
    simp only [hf, cos_neg, sin_neg, neg_sq]
  rw [even] at h
  rw [show π / (2 * agm a b) = π / agm a b / 2 by ring, h]
  ring

/-- **The complete elliptic integral** `F(π/2, k) = π/(2 M(1, √(1 - k²)))`. -/
theorem ellipticF_eq_agm {k : ℝ} (hk : k ^ 2 < 1) :
    ellipticF k (π / 2) = π / (2 * agm 1 (√(1 - k ^ 2)).toNNReal) := by
  have h1 : 0 < 1 - k ^ 2 := sub_pos.2 hk
  have h := integral_inv_sqrt_cos_sin_agm (a := 1) (b := (√(1 - k ^ 2)).toNNReal) one_pos
    (Real.toNNReal_pos.2 (Real.sqrt_pos.2 h1))
  rw [← h, ellipticF]
  refine intervalIntegral.integral_congr fun ψ _ => ?_
  simp only [NNReal.coe_one, one_pow, one_mul, Real.coe_toNNReal _ (sqrt_nonneg _),
    sq_sqrt h1.le]
  congr 2
  linear_combination -sin_sq_add_cos_sq ψ

end PhysicsMath.Mathematics
