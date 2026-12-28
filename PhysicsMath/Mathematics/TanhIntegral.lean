module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import PhysicsMath.Mathematics.Tanhc

/-!
# The integral of `tanh x / x`

`∫₀^X tanh x / x dx` grows like `log X`, and

`∫₀^X tanh x / x dx - log X → log (4 e^γ / π)` as `X → ∞`,

with Euler's constant `γ`. The proof uses the partial fractions
`tanh x = ∑ 2x / (x² + π² (n + 1/2)²)`, which give
`∫₀^X tanh x / x dx = ∑ (2/aₙ) arctan (X/aₙ)` with `aₙ = π (n + 1/2)`. For `X = πN` the two parts
of the sum, `n < N` and `n ≥ N`, are Riemann sums of the same integral with opposite signs, up to
the sum `∑_{n<N} 1/(n + 1/2) = 2 H_{2N} - H_N`.

Pure analysis; no physical assumption is used.

## Main results
- `hasSum_tanh`: the partial fractions of `tanh`
- `tendsto_tanhIntegral_sub_log`
-/

@[expose] public section

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

/-! ### Partial fractions -/

/-- `π coth (π y) = 1/y + ∑ 2y / (y² + (n+1)²)`, from the partial fractions of the cotangent. -/
theorem hasSum_coth {y : ℝ} (hy : y ≠ 0) :
    HasSum (fun n : ℕ => 2 * y / (y ^ 2 + (n + 1) ^ 2))
      (π * cosh (π * y) / sinh (π * y) - 1 / y) := by
  set z : ℂ := y * Complex.I with hz
  have hzm : z ∈ Complex.integerComplement := by
    rintro ⟨m, hm⟩
    have := congrArg Complex.im hm
    rw [Complex.intCast_im, hz, Complex.im_ofReal_mul, Complex.I_im, mul_one] at this
    exact hy this.symm
  -- the series of the cotangent at `z = iy`
  have hterm : ∀ n : ℕ, cotTerm z n
      = -Complex.I * ((2 * y / (y ^ 2 + (n + 1) ^ 2) : ℝ) : ℂ) := by
    intro n
    have h1 : z - (n + 1) ≠ 0 := by
      intro h
      exact hzm ⟨(n + 1 : ℕ), by push_cast; linear_combination -h⟩
    have h2 : z + (n + 1) ≠ 0 := by
      intro h
      exact hzm ⟨-(n + 1 : ℕ), by push_cast; linear_combination -h⟩
    have h3 : (y : ℂ) ^ 2 + (n + 1) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < y ^ 2 + (n + 1) ^ 2 := by positivity
      exact_mod_cast this.ne'
    rw [cotTerm]
    push_cast
    rw [div_add_div _ _ h1 h2, mul_div_assoc', div_eq_div_iff (mul_ne_zero h1 h2) h3, hz]
    linear_combination (2 * (y : ℂ) ^ 3 * Complex.I) * Complex.I_sq
  have hs := (summable_cotTerm hzm).hasSum
  have hval : ∑' n, cotTerm z n = π * Complex.cot (π * z) - 1 / z := (cot_series_rep' hzm).symm
  have hcot : (π : ℂ) * Complex.cot (π * z) - 1 / z
      = -Complex.I * ((π * cosh (π * y) / sinh (π * y) - 1 / y : ℝ) : ℂ) := by
    have h1 : (π : ℂ) * z = (π * y : ℝ) * Complex.I := by
      rw [hz]
      push_cast
      ring
    have hsinh : (sinh (π * y) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (sinh_ne_zero.2 (mul_ne_zero pi_ne_zero hy))
    have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy
    rw [h1, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, hz]
    push_cast at hsinh ⊢
    field_simp
    rw [Complex.I_sq]
    ring
  rw [hval, hcot] at hs
  simp only [hterm] at hs
  exact Complex.hasSum_ofReal.1 ((hasSum_mul_left_iff (neg_ne_zero.2 Complex.I_ne_zero)).1 hs)

/-- **The partial fractions of the hyperbolic tangent**:
`tanh x = ∑ 2x / (x² + π² (n + 1/2)²)`. -/
theorem hasSum_tanh (x : ℝ) :
    HasSum (fun n : ℕ => 2 * x / (x ^ 2 + (π * (n + 1 / 2)) ^ 2)) (tanh x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set y := x / π with hy
  have hy0 : y ≠ 0 := div_ne_zero hx pi_ne_zero
  have hxy : π * y = x := mul_div_cancel₀ _ pi_ne_zero
  set f : ℕ → ℝ := fun n => 2 * y / (y ^ 2 + ((n + 1) / 2) ^ 2) with hf
  set g : ℕ → ℝ := fun n => 2 * y / (y ^ 2 + (n + 1) ^ 2) with hg
  -- the series at `2y`, split into its even and odd terms
  have h2 : HasSum f (2 * (π * cosh (π * (2 * y)) / sinh (π * (2 * y)) - 1 / (2 * y))) := by
    have hfe : f = fun n : ℕ => 2 * (2 * (2 * y) / ((2 * y) ^ 2 + ((n : ℝ) + 1) ^ 2)) := by
      funext n
      have : (0 : ℝ) < (2 * y) ^ 2 + ((n : ℝ) + 1) ^ 2 := by positivity
      have : (0 : ℝ) < y ^ 2 + (((n : ℝ) + 1) / 2) ^ 2 := by positivity
      simp only [hf]
      field_simp
    rw [hfe]
    exact (hasSum_coth (mul_ne_zero two_ne_zero hy0)).mul_left 2
  have hodd : (fun n => f (2 * n + 1)) = g := by
    funext n
    simp only [hf, hg]
    push_cast
    ring
  have hg' := hasSum_coth hy0
  have heven : Summable fun n => f (2 * n) :=
    h2.summable.comp_injective (mul_right_injective₀ two_ne_zero)
  have hsum := tsum_even_add_odd (f := f) heven (by rw [hodd]; exact hg'.summable)
  rw [hodd, h2.tsum_eq, hg'.tsum_eq] at hsum
  have hE := heven.hasSum
  have hval : ∑' n, f (2 * n) = π * tanh x := by
    have hs : sinh x ≠ 0 := sinh_ne_zero.2 hx
    have hc : cosh x ≠ 0 := (cosh_pos x).ne'
    have h2x : π * (2 * y) = 2 * x := by
      rw [← hxy]
      ring
    rw [eq_sub_of_add_eq hsum, h2x, hxy, sinh_two_mul, cosh_two_mul, tanh_eq_sinh_div_cosh]
    field_simp
    ring
  rw [hval] at hE
  have hfin := hE.mul_left π⁻¹
  rw [inv_mul_cancel_left₀ pi_ne_zero] at hfin
  refine hfin.congr_fun fun n => ?_
  have : (0 : ℝ) < x ^ 2 + (π * (n + 1 / 2)) ^ 2 := by
    have := pi_pos
    positivity
  have h3 : (0 : ℝ) < y ^ 2 + ((((2 * n : ℕ) : ℝ) + 1) / 2) ^ 2 := by positivity
  simp only [hf]
  rw [hy] at h3 ⊢
  push_cast at h3 ⊢
  field_simp

/-! ### The integral -/

/-- `∫₀^X tanh x / x dx`. -/
noncomputable def tanhIntegral (X : ℝ) : ℝ := ∫ x in (0 : ℝ)..X, tanhc x

@[simp] theorem tanhIntegral_zero : tanhIntegral 0 = 0 := integral_same

theorem hasDerivAt_tanhIntegral (X : ℝ) : HasDerivAt tanhIntegral (tanhc X) X :=
  (continuous_tanhc.integral_hasStrictDerivAt 0 X).hasDerivAt

theorem continuous_tanhIntegral : Continuous tanhIntegral :=
  continuous_iff_continuousAt.2 fun X => (hasDerivAt_tanhIntegral X).continuousAt

theorem strictMono_tanhIntegral : StrictMono tanhIntegral :=
  strictMono_of_deriv_pos fun X => by
    rw [(hasDerivAt_tanhIntegral X).deriv]
    exact tanhc_pos X

/-- `aₙ = π (n + 1/2)`. -/
private noncomputable def pole (n : ℕ) : ℝ := π * (n + 1 / 2)

private theorem pole_pos (n : ℕ) : 0 < pole n := mul_pos pi_pos (by positivity)

private theorem summable_inv_pole_sq : Summable fun n => 2 / pole n ^ 2 := by
  have h : Summable fun n : ℕ => 1 / ((n : ℝ) + 1 / 2) ^ 2 := by
    refine (summable_nat_add_iff 1).1 ?_
    have h1 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      simpa using this
    refine h1.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
      (by linarith) 2)
  refine (h.mul_left (2 / π ^ 2)).congr fun n => ?_
  rw [pole, mul_pow, div_mul_div_comm, mul_one]

private theorem integral_pole_term (n : ℕ) (X : ℝ) :
    ∫ x in (0 : ℝ)..X, 2 / (x ^ 2 + pole n ^ 2) = 2 / pole n * arctan (X / pole n) := by
  have ha := pole_pos n
  have h : ∀ x : ℝ, HasDerivAt (fun x => 2 / pole n * arctan (x / pole n))
      (2 / (x ^ 2 + pole n ^ 2)) x := by
    intro x
    have h1 : (0 : ℝ) < x ^ 2 + pole n ^ 2 := by positivity
    have h2 : (0 : ℝ) < 1 + (x / pole n) ^ 2 := by positivity
    refine ((((hasDerivAt_id x).div_const (pole n)).arctan).const_mul (2 / pole n)).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hc : Continuous fun x : ℝ => 2 / (x ^ 2 + pole n ^ 2) :=
    continuous_const.div (by fun_prop) fun x => by positivity
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hc.intervalIntegrable _ _), zero_div,
    arctan_zero, mul_zero, sub_zero]

/-- `∫₀^X tanh x / x dx = ∑ (2/aₙ) arctan (X/aₙ)`. -/
private theorem hasSum_tanhIntegral (X : ℝ) :
    HasSum (fun n => 2 / pole n * arctan (X / pole n)) (tanhIntegral X) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := X) (F := fun n x => 2 / (x ^ 2 + pole n ^ 2)) (f := tanhc)
    (fun n _ => 2 / pole n ^ 2) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
  · simpa only [integral_pole_term, tanhIntegral] using h
  · exact (continuous_const.div (by fun_prop) fun x => by
      have := pole_pos n
      positivity).aestronglyMeasurable
  · refine Eventually.of_forall fun x _ => ?_
    have := pole_pos n
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity)
      (le_add_of_nonneg_left (sq_nonneg x))
  · exact Eventually.of_forall fun _ _ => summable_inv_pole_sq
  · exact _root_.intervalIntegrable_const
  · have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [h0] with x hx _
    have h := (hasSum_tanh x).mul_left x⁻¹
    rw [tanhc_of_ne_zero hx, div_eq_inv_mul]
    refine h.congr_fun fun n => ?_
    rw [pole, mul_div_assoc', mul_left_comm, inv_mul_cancel₀ hx, mul_one]

/-! ### The two Riemann sums -/

/-- `arctan x / x`, continued by `1` at `x = 0`. -/
private noncomputable def arctanc : ℝ → ℝ := dslope arctan 0

private theorem arctanc_of_ne_zero {x : ℝ} (hx : x ≠ 0) : arctanc x = arctan x / x := by
  rw [arctanc, dslope_of_ne _ hx, slope_def_field, arctan_zero, sub_zero, sub_zero]

private theorem continuous_arctanc : Continuous arctanc := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · exact continuousAt_dslope_same.2 differentiable_arctan.differentiableAt
  · exact (continuousAt_dslope_of_ne hx).2 continuous_arctan.continuousAt

private theorem antitoneOn_arctanc : AntitoneOn arctanc (Ioi 0) := by
  have hconc : ConcaveOn ℝ (Ici 0) arctan := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) continuous_arctan.continuousOn
      differentiable_arctan.differentiableOn ?_
    rw [interior_Ici]
    intro a (ha : 0 < a) b _ hab
    rw [Real.deriv_arctan]
    exact one_div_le_one_div_of_le (by positivity)
      (by linarith [pow_le_pow_left₀ ha.le hab 2])
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have h := hconc.antitoneOn_slope_gt (x := 0) self_mem_Ici ⟨ha.le, ha⟩ ⟨hb.le, hb⟩ hab
  rw [slope_def_field, slope_def_field, arctan_zero, sub_zero, sub_zero, sub_zero, sub_zero] at h
  rwa [arctanc_of_ne_zero ha.ne', arctanc_of_ne_zero hb.ne']

private theorem arctanc_neg (x : ℝ) : arctanc (-x) = arctanc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero]
  · rw [arctanc_of_ne_zero hx, arctanc_of_ne_zero (neg_ne_zero.2 hx), arctan_neg,
      neg_div_neg_eq]

/-- `arctanc` at a point of absolute value at most `u` is at least `arctanc u`. -/
private theorem arctanc_le_of_abs_le {t u : ℝ} (hu : 0 < u) (h : |t| ≤ u) :
    arctanc u ≤ arctanc t := by
  have habs : arctanc |t| = arctanc t := by
    rcases abs_choice t with e | e <;> rw [e]
    exact arctanc_neg t
  rw [← habs]
  rcases (abs_nonneg t).eq_or_lt with h0 | h0
  · rw [← h0]
    have h1 : arctanc 0 = 1 := by
      rw [arctanc, dslope_same, Real.deriv_arctan]
      norm_num
    rw [h1, arctanc_of_ne_zero hu.ne', div_le_one hu]
    have hmono : Monotone fun x => x - arctan x := by
      refine monotone_of_deriv_nonneg (differentiable_id.sub differentiable_arctan) fun x => ?_
      have hd := (hasDerivAt_id x).sub (hasDerivAt_arctan x)
      have h2 : deriv (fun x => x - arctan x) x = 1 - 1 / (1 + x ^ 2) := hd.deriv
      rw [h2, sub_nonneg, div_le_one (by positivity)]
      linarith [sq_nonneg x]
    have := hmono hu.le
    simp only [arctan_zero, sub_zero] at this
    linarith
  · exact antitoneOn_arctanc h0 hu h

/-- `∫₀^t arctan s / s ds`. -/
private noncomputable def arctanIntegral (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, arctanc s

private theorem continuous_arctanIntegral : Continuous arctanIntegral :=
  continuous_iff_continuousAt.2 fun t =>
    (continuous_arctanc.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

private theorem integral_arctanc (a b : ℝ) :
    ∫ s in a..b, arctanc s = arctanIntegral b - arctanIntegral a :=
  (integral_interval_sub_left (continuous_arctanc.intervalIntegrable _ _)
    (continuous_arctanc.intervalIntegrable _ _)).symm

/-- The substitution `t = 1/u`. -/
private theorem integral_arctan_inv_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in a..b, arctan u⁻¹ / u = arctanIntegral a⁻¹ - arctanIntegral b⁻¹ := by
  have hpos : ∀ u ∈ uIcc a b, 0 < u := fun u hu => (lt_min ha hb).trans_le hu.1
  have h := integral_comp_mul_deriv' (a := a) (b := b) (f := fun u => u⁻¹)
    (f' := fun u => -(u ^ 2)⁻¹) (g := arctanc)
    (fun u hu => hasDerivAt_inv (hpos u hu).ne')
    ((continuousOn_id.pow 2).inv₀ fun u hu => pow_ne_zero _ (hpos u hu).ne').neg
    continuous_arctanc.continuousOn
  rw [integral_arctanc] at h
  rw [← neg_sub, ← h, ← intervalIntegral.integral_neg]
  refine integral_congr fun u hu => ?_
  have hu' := (hpos u hu).ne'
  rw [Function.comp_apply, arctanc_of_ne_zero (inv_ne_zero hu')]
  field_simp

private theorem antitoneOn_arctan_inv_div : AntitoneOn (fun u => arctan u⁻¹ / u) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have h1 : arctan b⁻¹ ≤ arctan a⁻¹ := arctan_strictMono.monotone (inv_anti₀ ha hab)
  have h2 : 0 ≤ arctan b⁻¹ := by
    rw [← arctan_zero]
    exact arctan_strictMono.monotone (inv_nonneg.2 hb.le)
  exact div_le_div₀ (h2.trans h1) h1 ha hab

/-- The points `uₙ = (n + 1/2) / N`. -/
private noncomputable def point (N n : ℕ) : ℝ := (n + 1 / 2) / N

private theorem point_succ (N n : ℕ) : point N (n + 1) = point N n + 1 / N := by
  rw [point, point]
  push_cast
  ring

private theorem point_pos {N : ℕ} (hN : 0 < N) (n : ℕ) : 0 < point N n :=
  div_pos (by positivity) (Nat.cast_pos.2 hN)

private theorem point_zero (N : ℕ) : point N 0 = 1 / N / 2 := by
  rw [point]
  push_cast
  ring

private theorem point_self {N : ℕ} (hN : 0 < N) : point N N = 1 + 1 / N / 2 := by
  have : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  rw [point]
  field_simp

/-- The first sum lies between two integrals. -/
private theorem sum_head_bounds {N : ℕ} (hN : 0 < N) :
    arctanIntegral (1 + 1 / N / 2) - arctanIntegral (1 / N / 2)
        ≤ ∑ n ∈ Finset.range N, 1 / N * arctanc (point N n)
      ∧ ∑ n ∈ Finset.range N, 1 / N * arctanc (point N n)
        ≤ arctanIntegral (1 - 1 / N / 2) - arctanIntegral (-(1 / N / 2)) := by
  set h : ℝ := 1 / N with hh
  have h0 : 0 < h := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 hN
    positivity
  have hint : ∀ a b : ℝ, IntervalIntegrable arctanc volume a b :=
    fun a b => continuous_arctanc.intervalIntegrable a b
  have hu : ∀ n, h / 2 ≤ point N n := by
    intro n
    have : point N n = n * h + h / 2 := by
      rw [point, hh]
      ring
    have : (0 : ℝ) ≤ n * h := by positivity
    linarith
  have hlow : ∀ n, ∫ s in point N n..point N (n + 1), arctanc s ≤ h * arctanc (point N n) := by
    intro n
    have hp := point_pos hN n
    have hle : point N n ≤ point N (n + 1) := by
      rw [point_succ]
      linarith
    refine (integral_mono_on (g := fun _ => arctanc (point N n)) hle (hint _ _)
      _root_.intervalIntegrable_const fun s hs => ?_).trans_eq ?_
    · exact antitoneOn_arctanc hp (hp.trans_le hs.1) hs.1
    · rw [intervalIntegral.integral_const, smul_eq_mul, point_succ, add_sub_cancel_left]
  have hupp : ∀ n, h * arctanc (point N n)
      ≤ ∫ s in point N n - h..point N (n + 1) - h, arctanc s := by
    intro n
    have he : point N (n + 1) - h = point N n := by rw [point_succ, add_sub_cancel_right]
    rw [he]
    have hle : point N n - h ≤ point N n := by linarith
    refine Eq.trans_le ?_ (integral_mono_on (f := fun _ => arctanc (point N n)) hle
      _root_.intervalIntegrable_const (hint _ _) fun s hs => ?_)
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel]
    · refine arctanc_le_of_abs_le (point_pos hN n) (abs_le.2 ⟨?_, hs.2⟩)
      linarith [hs.1, hu n]
  constructor
  · have hs := sum_integral_adjacent_intervals (f := arctanc) (μ := volume) (a := point N)
      (n := N) fun k _ => hint _ _
    rw [integral_arctanc, point_self hN, point_zero] at hs
    rw [← hs]
    exact Finset.sum_le_sum fun n _ => hlow n
  · have hs := sum_integral_adjacent_intervals (f := arctanc) (μ := volume)
      (a := fun n => point N n - h) (n := N) fun k _ => hint _ _
    rw [integral_arctanc, point_self hN, point_zero] at hs
    have e1 : 1 + h / 2 - h = 1 - h / 2 := by ring
    have e2 : h / 2 - h = -(h / 2) := by ring
    rw [e1, e2] at hs
    rw [← hs]
    exact Finset.sum_le_sum fun n _ => hupp n

/-- The second sum lies between two integrals. -/
private theorem tail_bounds {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs : HasSum (fun m => 1 / N * (arctan (point N (N + m))⁻¹ / point N (N + m))) s) :
    arctanIntegral (1 + 1 / N / 2)⁻¹ ≤ s ∧ s ≤ arctanIntegral (1 - 1 / N / 2)⁻¹ := by
  set h : ℝ := 1 / N with hh
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h0 : 0 < h := by positivity
  have h1 : h ≤ 1 := by
    rw [hh, div_le_one hN']
    exact_mod_cast hN
  set g : ℝ → ℝ := fun u => arctan u⁻¹ / u with hg
  set a : ℕ → ℝ := fun m => point N (N + m) with ha
  have hstep : ∀ m, a (m + 1) = a m + h := fun m => by
    simp only [ha, ← add_assoc, point_succ, hh]
  have ha0 : a 0 = 1 + h / 2 := by simp only [ha, add_zero, point_self hN, hh]
  have hge : ∀ m, 1 + h / 2 ≤ a m := by
    intro m
    induction m with
    | zero => exact ha0.ge
    | succ m ih =>
      rw [hstep]
      linarith
  have hpos : ∀ m, 0 < a m - h := fun m => by linarith [hge m]
  have hint : ∀ x y : ℝ, 0 < x → 0 < y → IntervalIntegrable g volume x y := by
    intro x y hx hy
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    have hu' : u ≠ 0 := ((lt_min hx hy).trans_le hu.1).ne'
    exact ((continuous_arctan.continuousAt.comp (continuousAt_inv₀ hu')).div continuousAt_id
      hu').continuousWithinAt
  have hap : ∀ m, 0 < a m := fun m => (hpos m).trans (sub_lt_self _ h0)
  have hlow : ∀ m, ∫ u in a m..a (m + 1), g u ≤ h * g (a m) := by
    intro m
    have hle : a m ≤ a (m + 1) := by
      rw [hstep]
      linarith
    refine (integral_mono_on (g := fun _ => g (a m)) hle (hint _ _ (hap _) (hap _))
      _root_.intervalIntegrable_const fun u hu => ?_).trans_eq ?_
    · exact antitoneOn_arctan_inv_div (hap m) ((hap m).trans_le hu.1) hu.1
    · rw [intervalIntegral.integral_const, smul_eq_mul, hstep, add_sub_cancel_left]
  have hupp : ∀ m, h * g (a m) ≤ ∫ u in a m - h..a (m + 1) - h, g u := by
    intro m
    have he : a (m + 1) - h = a m := by rw [hstep, add_sub_cancel_right]
    rw [he]
    have hle : a m - h ≤ a m := by linarith
    refine Eq.trans_le ?_ (integral_mono_on (f := fun _ => g (a m)) hle
      _root_.intervalIntegrable_const (hint _ _ (hpos m) (hap m)) fun u hu => ?_)
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel]
    · exact antitoneOn_arctan_inv_div ((hpos m).trans_le hu.1) (hap m) hu.2
  -- the limits of the integrals
  have hatop : Tendsto a atTop atTop := by
    have : a = fun m : ℕ => (m : ℝ) * h + (1 + h / 2) := by
      funext m
      induction m with
      | zero => rw [ha0, Nat.cast_zero, zero_mul, zero_add]
      | succ m ih =>
        rw [hstep, ih]
        push_cast
        ring
    rw [this]
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const h0)
  have hzero : ∀ c : ℝ, Tendsto (fun m => arctanIntegral (a m - c)⁻¹) atTop (𝓝 0) := by
    intro c
    have h2 : Tendsto (fun m => (a m - c)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ (-c) hatop).inv_tendsto_atTop
    have h3 := (continuous_arctanIntegral.tendsto 0).comp h2
    have h4 : arctanIntegral 0 = 0 := integral_same
    rwa [h4] at h3
  constructor
  · have hsum : ∀ M, arctanIntegral (a 0)⁻¹ - arctanIntegral (a M)⁻¹
        ≤ ∑ m ∈ Finset.range M, h * g (a m) := by
      intro M
      have hi := sum_integral_adjacent_intervals (f := g) (μ := volume) (a := a) (n := M)
        fun k _ => hint _ _ (hap _) (hap _)
      rw [integral_arctan_inv_div (hap _) (hap _)] at hi
      rw [← hi]
      exact Finset.sum_le_sum fun m _ => hlow m
    have hlim := (hzero 0).const_sub (arctanIntegral (a 0)⁻¹)
    simp only [sub_zero] at hlim
    rw [← ha0]
    exact le_of_tendsto_of_tendsto' hlim hs.tendsto_sum_nat hsum
  · have hsum : ∀ M, ∑ m ∈ Finset.range M, h * g (a m)
        ≤ arctanIntegral (a 0 - h)⁻¹ - arctanIntegral (a M - h)⁻¹ := by
      intro M
      have hi := sum_integral_adjacent_intervals (f := g) (μ := volume)
        (a := fun m => a m - h) (n := M) fun k _ => hint _ _ (hpos _) (hpos _)
      rw [integral_arctan_inv_div (hpos _) (hpos _)] at hi
      rw [← hi]
      exact Finset.sum_le_sum fun m _ => hupp m
    have hlim := (hzero h).const_sub (arctanIntegral (a 0 - h)⁻¹)
    rw [sub_zero] at hlim
    have e : 1 - h / 2 = a 0 - h := by
      rw [ha0]
      ring
    rw [e]
    exact le_of_tendsto_of_tendsto' hs.tendsto_sum_nat hlim hsum

/-! ### The limit -/

private theorem sum_inv_add_half (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1 / 2) = 2 * harmonic (2 * N) - harmonic N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [Finset.sum_range_succ, ih, h, harmonic_succ, harmonic_succ, harmonic_succ]
    push_cast
    field_simp
    ring

private theorem tendsto_sum_inv_add_half :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1 / 2) - log N) atTop
      (𝓝 (eulerMascheroniConstant + 2 * log 2)) := by
  have h1 := tendsto_harmonic_sub_log
  have h2 := h1.comp (tendsto_id.const_mul_atTop' two_pos)
  have h := ((h2.const_mul 2).sub h1).add_const (2 * log 2)
  have e : 2 * eulerMascheroniConstant - eulerMascheroniConstant + 2 * log 2
      = eulerMascheroniConstant + 2 * log 2 := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  simp only [Function.comp_apply, id]
  rw [sum_inv_add_half, Nat.cast_mul, Nat.cast_ofNat, log_mul two_ne_zero hN']
  ring

/-- At `X = πN` the integral differs from `∑_{n<N} 1/(n + 1/2)` by a quantity that tends to
zero. -/
private theorem tendsto_tanhIntegral_sub_sum :
    Tendsto (fun N : ℕ => tanhIntegral (π * N)
      - ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1 / 2)) atTop (𝓝 0) := by
  -- the two sums
  set H : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, 1 / N * arctanc (point N n) with hH
  set R : ℕ → ℝ := fun N =>
    ∑' m, 1 / N * (arctan (point N (N + m))⁻¹ / point N (N + m)) with hR
  have hsplit : ∀ N : ℕ, 0 < N →
      Summable (fun m => 1 / N * (arctan (point N (N + m))⁻¹ / point N (N + m)))
      ∧ tanhIntegral (π * N) - ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1 / 2)
        = 2 / π * R N - 2 / π * H N := by
    intro N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hterm : ∀ n, 2 / pole n * arctan (π * N / pole n)
        = 2 / π * (1 / N * (arctan (point N n)⁻¹ / point N n)) := by
      intro n
      have hn : (0 : ℝ) < n + 1 / 2 := by positivity
      have h1 : π * N / pole n = (point N n)⁻¹ := by
        rw [pole, point, inv_div, mul_div_mul_left _ _ pi_ne_zero]
      rw [h1, pole, point]
      field_simp
    have hs := hasSum_tanhIntegral (π * N)
    simp only [hterm] at hs
    have hsum : Summable fun n => 1 / N * (arctan (point N n)⁻¹ / point N n) :=
      (summable_mul_left_iff (div_ne_zero two_ne_zero pi_ne_zero)).1 hs.summable
    have htail : Summable fun m => 1 / N * (arctan (point N (N + m))⁻¹ / point N (N + m)) :=
      hsum.comp_injective (add_right_injective N)
    refine ⟨htail, ?_⟩
    have hhead : ∀ n, 2 / π * (1 / N * (arctan (point N n)⁻¹ / point N n))
        = 1 / ((n : ℝ) + 1 / 2) - 2 / π * (1 / N * arctanc (point N n)) := by
      intro n
      have hp := point_pos hN n
      have hn : (0 : ℝ) < n + 1 / 2 := by positivity
      rw [arctanc_of_ne_zero hp.ne', arctan_inv_of_pos hp, point]
      field_simp
    have h := hsum.sum_add_tsum_nat_add N
    simp only [add_comm _ N] at h
    rw [← hs.tsum_eq, tsum_mul_left, ← h, mul_add, Finset.mul_sum]
    simp only [hhead, Finset.sum_sub_distrib, hR, hH, Finset.mul_sum]
    ring
  -- both sums tend to the same integral
  have hlim0 : Tendsto (fun N : ℕ => 1 / (N : ℝ) / 2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  have hcont : ∀ (u : ℕ → ℝ) (c : ℝ), Tendsto u atTop (𝓝 c) →
      Tendsto (fun N => arctanIntegral (u N)) atTop (𝓝 (arctanIntegral c)) :=
    fun u c h => (continuous_arctanIntegral.tendsto c).comp h
  have hplus : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ) / 2) atTop (𝓝 1) := by
    simpa using hlim0.const_add 1
  have hminus : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ) / 2) atTop (𝓝 1) := by
    simpa using hlim0.const_sub 1
  have h0 : arctanIntegral 0 = 0 := integral_same
  have hHlim : Tendsto H atTop (𝓝 (arctanIntegral 1)) := by
    have hl := (hcont _ _ hplus).sub (hcont _ _ hlim0)
    have hu := (hcont _ _ hminus).sub (hcont _ _ hlim0.neg)
    rw [neg_zero] at hu
    rw [h0, sub_zero] at hl hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      exact (sum_head_bounds hN).1
    · filter_upwards [eventually_gt_atTop 0] with N hN
      exact (sum_head_bounds hN).2
  have hRlim : Tendsto R atTop (𝓝 (arctanIntegral 1)) := by
    have hl := hcont _ _ (hplus.inv₀ one_ne_zero)
    have hu := hcont _ _ (hminus.inv₀ one_ne_zero)
    rw [inv_one] at hl hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      exact (tail_bounds hN (hsplit N hN).1.hasSum).1
    · filter_upwards [eventually_gt_atTop 0] with N hN
      exact (tail_bounds hN (hsplit N hN).1.hasSum).2
  have h := (hRlim.const_mul (2 / π)).sub (hHlim.const_mul (2 / π))
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (hsplit N hN).2.symm

/-- `∫₀^X tanh x / x dx - log X` decreases. -/
theorem antitoneOn_tanhIntegral_sub_log :
    AntitoneOn (fun X => tanhIntegral X - log X) (Ioi 0) := by
  have h : ∀ X : ℝ, 0 < X →
      HasDerivAt (fun X => tanhIntegral X - log X) (tanhc X - X⁻¹) X :=
    fun X hX => (hasDerivAt_tanhIntegral X).sub (hasDerivAt_log hX.ne')
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun X hX => (h X hX).continuousAt.continuousWithinAt)
    (fun X hX => (h X (interior_subset hX)).differentiableAt.differentiableWithinAt)
    fun X hX => ?_
  rw [interior_Ioi] at hX
  have hX' : (0 : ℝ) < X := hX
  rw [(h X hX').deriv, sub_nonpos, inv_eq_one_div, le_div_iff₀ hX', mul_comm, mul_tanhc]
  exact (tanh_lt_one X).le

/-- **`∫₀^X tanh x / x dx - log X → log (4 e^γ / π)`** as `X → ∞`. -/
theorem tendsto_tanhIntegral_sub_log :
    Tendsto (fun X => tanhIntegral X - log X) atTop
      (𝓝 (log (4 * exp eulerMascheroniConstant / π))) := by
  have hval : log (4 * exp eulerMascheroniConstant / π)
      = eulerMascheroniConstant + 2 * log 2 - log π := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [log_div (by positivity) pi_ne_zero, log_mul four_ne_zero (exp_pos _).ne', log_exp, h4,
      log_pow]
    push_cast
    ring
  -- along `X = πN`
  have hseq : Tendsto (fun N : ℕ => tanhIntegral (π * N) - log (π * N)) atTop
      (𝓝 (log (4 * exp eulerMascheroniConstant / π))) := by
    have h := (tendsto_tanhIntegral_sub_sum.add tendsto_sum_inv_add_half).sub_const (log π)
    rw [zero_add, ← hval] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [log_mul pi_ne_zero (Nat.cast_pos.2 hN).ne']
    ring
  -- between these points the function is monotone
  have hfloor : Tendsto (fun X : ℝ => ⌊X / π⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const pi_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hseq.comp ((tendsto_add_atTop_nat 1).comp hfloor)) (hseq.comp hfloor) ?_ ?_
  · filter_upwards [eventually_gt_atTop π] with X hX
    have hX0 : 0 < X := pi_pos.trans hX
    have h : X ≤ π * (⌊X / π⌋₊ + 1 : ℕ) := by
      have := (Nat.lt_floor_add_one (X / π)).le
      rw [div_le_iff₀' pi_pos] at this
      exact_mod_cast this
    exact antitoneOn_tanhIntegral_sub_log hX0 (hX0.trans_le h) h
  · filter_upwards [eventually_gt_atTop π] with X hX
    have hX0 : 0 < X := pi_pos.trans hX
    have h1 : 0 < ⌊X / π⌋₊ := by
      rw [Nat.floor_pos, one_le_div₀ pi_pos]
      exact hX.le
    have h : π * ⌊X / π⌋₊ ≤ X := by
      have := Nat.floor_le (div_nonneg hX0.le pi_pos.le)
      rwa [le_div_iff₀' pi_pos] at this
    exact antitoneOn_tanhIntegral_sub_log (mul_pos pi_pos (Nat.cast_pos.2 h1)) hX0 h

end PhysicsMath.Mathematics
