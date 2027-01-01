module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Estimates for polynomials with real zeros

Tools for the extremal problem of `BandPolynomial.lean`. They hold for single polynomials and have
constants that depend only on the degree, so that they survive limits.

Pure mathematics; no physical assumption is used.

## Main results
- `splits_of_im_eq_zero`: a real polynomial without other complex zeros has only real zeros
- `mul_derivative_derivative_lt_sq`: **Laguerre's inequality** `f f'' < f'²`
- `pow_mul_abs_eval_zero_le`: a polynomial with positive zeros is not small away from the
  positive axis
- `exists_root_near`: **a polynomial `f` of degree `n` has a zero within `n |f w| / |f' w|`**
- `exists_root_near_of_lt`: the same with `f 0 = 0` and `f' 0` instead of `f' w`
- `exists_taylor_three`: Taylor's formula with a polynomial as the remainder
-/

@[expose] public section

open Polynomial

namespace PhysicsMath.Mathematics

/-- A real polynomial whose complex zeros are all real splits over the real numbers. -/
theorem splits_of_im_eq_zero {f : ℝ[X]} (h : ∀ w : ℂ, aeval w f = 0 → w.im = 0) : f.Splits := by
  refine (IsAlgClosed.splits (f.map (algebraMap ℝ ℂ))).of_splits_map (algebraMap ℝ ℂ) fun w hw => ?_
  have h1 := isRoot_of_mem_roots hw
  rw [IsRoot, eval_map_algebraMap] at h1
  exact ⟨w.re, Complex.ext rfl (h w h1).symm⟩

/-- **Laguerre's inequality**: `f f'' ≤ f'²` for a polynomial with real zeros, and there is no
equality where `f` does not vanish, unless `f` is constant. -/
theorem mul_derivative_derivative_lt_sq {f : ℝ[X]} (hf : f.Splits) (hd : f.natDegree ≠ 0) {x : ℝ}
    (hx : f.eval x ≠ 0) :
    f.eval x * f.derivative.derivative.eval x < f.derivative.eval x ^ 2 := by
  have key : ∀ (a : ℝ) (m : Multiset ℝ), (∀ r ∈ m, x - r ≠ 0) → a ≠ 0 →
      ∀ g : ℝ[X], g = C a * (m.map (X - C ·)).prod → g.eval x ≠ 0 ∧
        g.eval x * g.derivative.derivative.eval x ≤ g.derivative.eval x ^ 2 ∧
        (m ≠ 0 → g.eval x * g.derivative.derivative.eval x < g.derivative.eval x ^ 2) := by
    intro a m
    induction m using Multiset.induction_on with
    | empty => rintro - ha g rfl; simp [ha]
    | cons r m ih =>
      rintro hm ha g rfl
      obtain ⟨h1, h2, -⟩ := ih (fun r hr => hm r (Multiset.mem_cons_of_mem hr)) ha _ rfl
      have hr := hm r (Multiset.mem_cons_self r m)
      set g := C a * (m.map (X - C ·)).prod with hg
      have e : C a * ((r ::ₘ m).map (X - C ·)).prod = (X - C r) * g := by
        rw [Multiset.map_cons, Multiset.prod_cons, hg]
        ring
      have h3 : ((X - C r) * g).eval x * ((X - C r) * g).derivative.derivative.eval x
          < ((X - C r) * g).derivative.eval x ^ 2 := by
        simp only [derivative_mul, derivative_X_sub_C, derivative_add, one_mul, eval_add, eval_mul,
          eval_sub, eval_X, eval_C]
        have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (x - r))
        have h5 := sq_pos_of_ne_zero h1
        linear_combination h4 + h5
      rw [e]
      refine ⟨?_, h3.le, fun _ => h3⟩
      rw [eval_mul, eval_sub, eval_X, eval_C]
      exact mul_ne_zero hr h1
  have h0 : f ≠ 0 := by rintro rfl; simp at hx
  refine (key f.leadingCoeff f.roots (fun r hr h => hx ?_) (leadingCoeff_ne_zero.2 h0) f
    hf.eq_prod_roots).2.2 (hf.roots_ne_zero hd)
  rw [sub_eq_zero.1 h]
  exact isRoot_of_mem_roots hr

/-- The distance of a complex number `w` from `r ≥ 0` is at least `r |Im w| / |w|`. -/
theorem abs_im_div_norm_mul_le (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    |w.im| / ‖w‖ * r ≤ ‖w - r‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw' := norm_pos_iff.2 hw
  rw [div_mul_eq_mul_div, div_le_iff₀ hw']
  have h1 : ((starRingEnd ℂ) w * (w - r)).im = w.im * r := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  calc |w.im| * r = |((starRingEnd ℂ) w * (w - r)).im| := by rw [h1, abs_mul, abs_of_nonneg hr]
    _ ≤ ‖(starRingEnd ℂ) w * (w - r)‖ := Complex.abs_im_le_norm _
    _ = ‖w - r‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj, mul_comm]

/-- **A polynomial with positive zeros is not small away from the positive axis**: if
`δ r ≤ |w - r|` for all `r > 0`, then `δⁿ |f 0| ≤ |f w|`. -/
theorem pow_mul_abs_eval_zero_le {f : ℝ[X]} (hf : f.Splits) (hpos : ∀ x, f.eval x = 0 → 0 < x)
    {n : ℕ} (hn : f.natDegree ≤ n) {w : ℂ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hδ : ∀ r : ℝ, 0 < r → δ * r ≤ ‖w - r‖) : δ ^ n * |f.eval 0| ≤ ‖aeval w f‖ := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  have key : ∀ (a : ℝ) (m : Multiset ℝ), (∀ r ∈ m, 0 < r) → ∀ g : ℝ[X],
      g = C a * (m.map (X - C ·)).prod → δ ^ Multiset.card m * |g.eval 0| ≤ ‖aeval w g‖ := by
    intro a m
    induction m using Multiset.induction_on with
    | empty => rintro - g rfl; simp
    | cons r m ih =>
      rintro hm g rfl
      have h2 := ih (fun r hr => hm r (Multiset.mem_cons_of_mem hr)) _ rfl
      have hr := hm r (Multiset.mem_cons_self r m)
      set g := C a * (m.map (X - C ·)).prod with hg
      have e : C a * ((r ::ₘ m).map (X - C ·)).prod = (X - C r) * g := by
        rw [Multiset.map_cons, Multiset.prod_cons, hg]
        ring
      have e1 : aeval w ((X - C r) * g) = (w - r) * aeval w g := by simp
      have e2 : |((X - C r) * g).eval 0| = r * |g.eval 0| := by
        rw [eval_mul, eval_sub, eval_X, eval_C, zero_sub, abs_mul, abs_neg, abs_of_pos hr]
      rw [e, e1, e2, norm_mul, Multiset.card_cons, pow_succ]
      calc δ ^ Multiset.card m * δ * (r * |g.eval 0|)
          = δ * r * (δ ^ Multiset.card m * |g.eval 0|) := by ring
        _ ≤ _ := mul_le_mul (hδ r hr) h2 (by positivity) (norm_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (key f.leadingCoeff f.roots
    (fun r hr => hpos r (isRoot_of_mem_roots hr)) f hf.eq_prod_roots)
  exact pow_le_pow_of_le_one h0 h1 (f.card_roots'.trans hn)

/-- **A zero near a point**: a complex polynomial of degree at most `n` has a zero within
`n |f w| / |f' w|` of `w`, because `f' / f = ∑ 1/(w - r)`. -/
theorem exists_root_near {f : ℂ[X]} {n : ℕ} (hn : f.natDegree ≤ n) {w : ℂ}
    (hw : f.derivative.eval w ≠ 0) :
    ∃ r, f.eval r = 0 ∧ ‖r - w‖ * ‖f.derivative.eval w‖ ≤ n * ‖f.eval w‖ := by
  by_cases h0 : f.eval w = 0
  · exact ⟨w, h0, by simp [h0]⟩
  have hs := IsAlgClosed.splits f
  have hne : f.roots ≠ 0 := hs.roots_ne_zero fun h => hw (by
    rw [eq_C_of_natDegree_eq_zero h]
    simp)
  obtain ⟨r, hr, hmin⟩ := f.roots.toFinset.exists_min_image (fun r => ‖r - w‖)
    ⟨_, Multiset.mem_toFinset.2 (Multiset.exists_mem_of_ne_zero hne).choose_spec⟩
  have hr0 : f.eval r = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.1 hr)
  have hrw : 0 < ‖r - w‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => h0 (h ▸ hr0))
  refine ⟨r, hr0, ?_⟩
  rw [hs.eval_derivative_eq_eval_mul_sum h0, norm_mul]
  have h2 : ‖(f.roots.map fun z => 1 / (w - z)).sum‖ ≤ n * ‖r - w‖⁻¹ := by
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ ‖r - w‖⁻¹ fun y hy => ?_).trans ?_
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
      rw [Function.comp_apply, one_div, norm_inv, norm_sub_rev w z]
      exact inv_anti₀ hrw (hmin z (Multiset.mem_toFinset.2 hz))
    · rw [Multiset.card_map, nsmul_eq_mul]
      gcongr
      exact f.card_roots'.trans hn
  calc ‖r - w‖ * (‖f.eval w‖ * ‖(f.roots.map fun z => 1 / (w - z)).sum‖)
      ≤ ‖r - w‖ * (‖f.eval w‖ * (n * ‖r - w‖⁻¹)) := by gcongr
    _ = n * ‖f.eval w‖ := by field_simp

/-- **Taylor's formula** to the second order; the remainder is `t³` times a polynomial. -/
theorem exists_taylor_three {K : Type*} [Field K] [CharZero K] (f : K[X]) (x : K) :
    ∃ R : K[X], ∀ t, f.eval (x + t) = f.eval x + f.derivative.eval x * t
      + f.derivative.derivative.eval x / 2 * t ^ 2 + t ^ 3 * R.eval t := by
  have h2 : (taylor x f).coeff 2 = f.derivative.derivative.eval x / 2 := by
    rw [taylor_coeff, eq_div_iff two_ne_zero]
    have h := congrArg (eval x) (factorial_smul_hasseDeriv (R := K) (k := 2) ▸ rfl :
      (Nat.factorial 2 • hasseDeriv 2 : K[X] →ₗ[K] K[X]) f = derivative^[2] f)
    simpa [Nat.factorial, mul_comm] using h
  refine ⟨(taylor x f).divX.divX.divX, fun t => ?_⟩
  have e : ∀ g : K[X], g.eval t = t * g.divX.eval t + g.coeff 0 := fun g => by
    have h := congrArg (eval t) (divX_mul_X_add g)
    rw [eval_add, eval_mul, eval_X, eval_C] at h
    rw [← h, mul_comm]
  rw [add_comm x t, ← taylor_eval, e, e (taylor x f).divX, e (taylor x f).divX.divX]
  simp only [coeff_divX, zero_add, taylor_coeff_zero, taylor_coeff_one, Nat.reduceAdd, h2]
  ring

/-- **A zero near a point**, for a polynomial with `f 0 = 0`: if `|f w|` is small compared with
`|f' 0|`, then `f` has a zero near `w`. -/
theorem exists_root_near_of_lt {f : ℂ[X]} {n : ℕ} (hn : f.natDegree ≤ n) (h0 : f.eval 0 = 0)
    {w : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ‖f.eval w‖ < ‖w‖ * ((δ / (‖w‖ + δ)) ^ n * ‖f.derivative.eval 0‖)) :
    ∃ r, f.eval r = 0 ∧ ‖r - w‖ < δ := by
  by_contra! hfar
  obtain ⟨q, rfl⟩ : X ∣ f := X_dvd_iff.2 (by rwa [coeff_zero_eq_eval_zero])
  set ρ := δ / (‖w‖ + δ) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := div_le_one_of_le₀ (by linarith [norm_nonneg w]) (by positivity)
  have hroot : ∀ r ∈ q.roots, ρ * ‖r‖ ≤ ‖w - r‖ := fun r hr => by
    have h1 := hfar r (by rw [eval_mul, isRoot_of_mem_roots hr, mul_zero])
    have h2 : ‖r‖ ≤ ‖r - w‖ + ‖w‖ := by simpa using norm_add_le (r - w) w
    rw [norm_sub_rev w r, hρ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg w, mul_le_mul_of_nonneg_left h1 (norm_nonneg w),
      mul_le_mul_of_nonneg_left h2 hδ.le]
  have key : ∀ m : Multiset ℂ, (∀ r ∈ m, ρ * ‖r‖ ≤ ‖w - r‖) →
      ρ ^ Multiset.card m * ‖((m.map (X - C ·)).prod).eval 0‖
        ≤ ‖((m.map (X - C ·)).prod).eval w‖ := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      intro hm
      have h1 := ih fun r hr => hm r (Multiset.mem_cons_of_mem hr)
      have h2 := hm r (Multiset.mem_cons_self r m)
      rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_mul, norm_mul, norm_mul,
        Multiset.card_cons, pow_succ]
      simp only [eval_sub, eval_X, eval_C, zero_sub, norm_neg]
      calc _ = ρ * ‖r‖ * (ρ ^ Multiset.card m * ‖((m.map (X - C ·)).prod).eval 0‖) := by ring
        _ ≤ _ := mul_le_mul h2 h1 (by positivity) (norm_nonneg _)
  have hq := (IsAlgClosed.splits q).eq_prod_roots
  have hcard : Multiset.card q.roots ≤ n := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · rw [natDegree_X_mul hq0] at hn
      exact (card_roots' q).trans ((Nat.le_succ _).trans hn)
  have h3 : ρ ^ n * ‖q.eval 0‖ ≤ ‖q.eval w‖ := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0 hρ1 hcard)
      (norm_nonneg _)).trans ?_
    rw [hq, eval_C_mul, eval_C_mul, norm_mul, norm_mul, ← hq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (key _ hroot) (norm_nonneg _)
  refine h.not_ge ?_
  rw [eval_mul, eval_X, norm_mul, derivative_mul, derivative_X, one_mul, eval_add, eval_mul,
    eval_X, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left h3 (norm_nonneg w)

end PhysicsMath.Mathematics
