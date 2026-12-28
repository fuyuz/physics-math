module

public import PhysicsMath.Mathematics.BallotRatios

/-!
# A quotient of the sums `Z_L` with a site inside

`Δ_(a,b) = ∑_{m<b} C_m Z_(a+b-m)/Z_(a+b+1) + (Z_a/Z_(a+b+1)) G_b(y)`, with `Z_L = Z_L(x, y)`, is
the form that a mean value at one site of a chain takes, with `a` sites on one side and `b` on the
other one. This file finds its limit for large `a` and `b`.

## Main definitions
- `ballotBulk x y a b`

## Main results
- `tendsto_ballotBulk_of_lt`: `1/x` for `x > max(y, 2)`
- `tendsto_ballotBulk_of_gt`: `1 - 1/y` for `y > max(x, 2)`
- `tendsto_ballotBulk_self`: `1/x + s (1 - 2/x)` for `x = y > 2` and `a/(a+b) → s`
- `tendsto_ballotBulk_of_lt_two`: `1/2` for `x, y < 2`
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace PhysicsMath

variable {x y s : ℝ} {ι : Type*} {l : Filter ι} {a b : ι → ℕ}

/-- `∑_{m<b} C_m Z_(a+b-m)/Z_(a+b+1) + (Z_a/Z_(a+b+1)) G_b(y)`. -/
noncomputable def ballotBulk (x y : ℝ) (a b : ℕ) : ℝ :=
  ∑ m ∈ range b, catalan m * (ballotSum (a + b - m) x y / ballotSum (a + b + 1) x y)
    + ballotSum a x y / ballotSum (a + b + 1) x y * ballotPolynomial b y

/-! ### `max(x, y) > 2` -/

/-- The first part of `ballotBulk` for `max(x, y) > 2`: only small `m` count. -/
private theorem tendsto_sum_catalan_of_two_lt (hx : 0 < x) (hy : 0 < y) (h : 2 < max x y)
    (hb : Tendsto b l atTop) :
    Tendsto (fun i => ∑ m ∈ range (b i), (catalan m : ℝ)
      * (ballotSum (a i + b i - m) x y / ballotSum (a i + b i + 1) x y)) l
      (𝓝 (max x y)⁻¹) := by
  set r := ballotRate (max x y) with hr'
  have hr : 0 < r := ballotRate_pos (by linarith)
  have hsum : HasSum (fun m => (catalan m : ℝ) / r ^ (m + 1)) (max x y)⁻¹ :=
    hasSum_catalan_div_pow h.le
  obtain ⟨K, hK⟩ := exists_ballotSum_div_le hx hy h
  set f : ι → ℕ → ℝ := fun i m => if m < b i then (catalan m : ℝ)
    * (ballotSum (a i + b i - m) x y / ballotSum (a i + b i + 1) x y) else 0 with hf
  have hfsum : ∀ i, ∑ m ∈ range (b i), (catalan m : ℝ)
      * (ballotSum (a i + b i - m) x y / ballotSum (a i + b i + 1) x y) = ∑' m, f i m := by
    intro i
    rw [tsum_eq_sum (s := range (b i)) fun m hm => ite_eq_right (mt mem_range.2 hm)]
    exact sum_congr rfl fun m hm => (ite_eq_left (mem_range.1 hm)).symm
  rw [← hsum.tsum_eq]
  simp only [hfsum]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun m => K * ((catalan m : ℝ) / r ^ (m + 1))) (hsum.summable.mul_left K)
    (fun m => ?_) (Eventually.of_forall fun i m => ?_)
  · have hab : Tendsto (fun i => a i + b i - m) l atTop :=
      tendsto_atTop_mono (fun i => by simp only [Function.comp_apply]; omega)
        ((tendsto_sub_atTop_nat m).comp hb)
    have h1 := ((tendsto_ballotSum_div_add hx hy h (m + 1)).comp hab).const_mul (catalan m : ℝ)
    rw [← hr', ← div_eq_mul_inv] at h1
    refine h1.congr' ?_
    filter_upwards [hb.eventually_gt_atTop m] with i hi
    rw [hf]
    simp only [Function.comp_apply, ite_eq_left hi]
    rw [show a i + b i - m + (m + 1) = a i + b i + 1 by omega]
  · have h0 : 0 ≤ K * ((catalan m : ℝ) / r ^ (m + 1)) := by
      have h1 := (div_pos (ballotSum_pos hx hy 0) (ballotSum_pos hx hy 0)).le.trans (hK 0 0 le_rfl)
      rw [Nat.sub_self, pow_zero, div_one] at h1
      exact mul_nonneg h1 (by positivity)
    simp only [hf]
    split_ifs with hm
    · rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (div_pos (ballotSum_pos hx hy _) (ballotSum_pos hx hy _)).le)]
      have h1 := hK (a i + b i - m) (a i + b i + 1) (by omega)
      rw [← hr', show a i + b i + 1 - (a i + b i - m) = m + 1 by omega] at h1
      refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq ?_
      ring
    · rwa [norm_zero]

/-- **The boundary at `x` wins**: the limit is `1/x`. Only `b` has to become large. -/
theorem tendsto_ballotBulk_of_lt (hy : 0 < y) (hyx : y < x) (hx : 2 < x)
    (hb : Tendsto b l atTop) :
    Tendsto (fun i => ballotBulk x y (a i) (b i)) l (𝓝 x⁻¹) := by
  have hx0 : 0 < x := hy.trans hyx
  have hmax : max x y = x := max_eq_left hyx.le
  have h2 : 2 < max x y := hmax.symm ▸ hx
  have hr := ballotRate_pos (x := x) (by linarith)
  have hfirst := tendsto_sum_catalan_of_two_lt hx0 hy h2 (a := a) hb
  rw [hmax] at hfirst
  have hsecond : Tendsto (fun i => ballotSum (a i) x y / ballotSum (a i + b i + 1) x y
      * ballotPolynomial (b i) y) l (𝓝 0) := by
    obtain ⟨K, hK⟩ := exists_ballotSum_div_le hx0 hy h2
    rw [hmax] at hK
    -- `G_b(y) / r^b → 0`
    have hG : Tendsto (fun n => ballotPolynomial n y / ballotRate x ^ n) atTop (𝓝 0) := by
      have h := (tendsto_ballotSum_div_pow hy.le hyx hx).const_mul (x - y)
      have h' := (tendsto_ballotPolynomial_div hx.le).sub h
      have hxy : x - y ≠ 0 := sub_ne_zero.2 hyx.ne'
      rw [mul_div_cancel₀ _ hxy, sub_self] at h'
      refine h'.congr fun n => ?_
      rw [← mul_div_assoc, sub_mul_ballotSum, sub_div, sub_sub_cancel]
    have hlim := (hG.comp hb).const_mul (K / ballotRate x)
    rw [mul_zero] at hlim
    refine squeeze_zero (fun i => mul_nonneg (div_pos (ballotSum_pos hx0 hy _)
      (ballotSum_pos hx0 hy _)).le (ballotPolynomial_nonneg hy.le _)) (fun i => ?_) hlim
    have h1 := hK (a i) (a i + b i + 1) (by omega)
    rw [show a i + b i + 1 - a i = b i + 1 by omega] at h1
    refine (mul_le_mul_of_nonneg_right h1 (ballotPolynomial_nonneg hy.le _)).trans_eq ?_
    rw [Function.comp_apply, pow_succ]
    ring
  simpa only [ballotBulk, add_zero] using hfirst.add hsecond

/-- The second part of `ballotBulk` if `Z_a/Z_(a+b+1) r^(b+1)` has a limit. -/
private theorem tendsto_boundary_term (hy : 2 ≤ y) (hb : Tendsto b l atTop) {c : ℝ}
    (hc : Tendsto (fun i => ballotSum (a i) x y / ballotSum (a i + b i + 1) x y
      * ballotRate y ^ (b i + 1)) l (𝓝 c)) :
    Tendsto (fun i => ballotSum (a i) x y / ballotSum (a i + b i + 1) x y
      * ballotPolynomial (b i) y) l (𝓝 (c * (1 - 2 * y⁻¹))) := by
  have hr := ballotRate_pos (x := y) (by linarith)
  have h := hc.mul (((tendsto_ballotPolynomial_div hy).comp hb).div_const (ballotRate y))
  have hlim : y * (y - 2) / (y - 1) / ballotRate y = 1 - 2 * y⁻¹ := by
    have h0 : y ≠ 0 := by linarith
    have h1 : y - 1 ≠ 0 := by linarith
    rw [ballotRate]
    field_simp
  rw [hlim] at h
  refine h.congr fun i => ?_
  have h1 := (pow_pos hr (b i)).ne'
  rw [Function.comp_apply, pow_succ]
  field_simp

/-- **The boundary at `y` wins**: the limit is `1 - 1/y`. -/
theorem tendsto_ballotBulk_of_gt (hx : 0 < x) (hxy : x < y) (hy : 2 < y)
    (ha : Tendsto a l atTop) (hb : Tendsto b l atTop) :
    Tendsto (fun i => ballotBulk x y (a i) (b i)) l (𝓝 (1 - y⁻¹)) := by
  have hy0 : 0 < y := hx.trans hxy
  have hmax : max x y = y := max_eq_right hxy.le
  have h2 : 2 < max x y := hmax.symm ▸ hy
  have hr := ballotRate_pos (x := y) (by linarith)
  have hfirst := tendsto_sum_catalan_of_two_lt hx hy0 h2 (a := a) hb
  rw [hmax] at hfirst
  have hratio : Tendsto (fun i => ballotSum (a i) x y / ballotSum (a i + b i + 1) x y
      * ballotRate y ^ (b i + 1)) l (𝓝 1) := by
    set u : ℕ → ℝ := fun n => ballotSum n x y / ballotRate y ^ n with hu
    have hA : y * (y - 2) / (y - 1) / (y - x) ≠ 0 :=
      (div_pos (div_pos (mul_pos hy0 (by linarith)) (by linarith)) (by linarith)).ne'
    have hlim : Tendsto u atTop (𝓝 (y * (y - 2) / (y - 1) / (y - x))) := by
      simpa only [hu, ballotSum_comm _ x y] using tendsto_ballotSum_div_pow hx.le hxy hy
    have hab : Tendsto (fun i => a i + b i + 1) l atTop :=
      tendsto_atTop_mono (fun i => by omega) ha
    have h := (hlim.comp ha).div (hlim.comp hab) hA
    rw [div_self hA] at h
    refine h.congr fun i => ?_
    have h1 := (pow_pos hr (a i)).ne'
    have h3 := (ballotSum_pos hx hy0 (a i + b i + 1)).ne'
    simp only [Pi.div_apply, Function.comp_apply, hu]
    rw [show a i + b i + 1 = a i + (b i + 1) by ring] at h3 ⊢
    rw [pow_add]
    field_simp
  have h := hfirst.add (tendsto_boundary_term hy.le hb hratio)
  rw [show y⁻¹ + 1 * (1 - 2 * y⁻¹) = 1 - y⁻¹ by ring] at h
  exact h

/-- **The coexistence line**: for `x = y > 2` and `a/(a+b) → s` the limit is `1/x + s (1 - 2/x)`. -/
theorem tendsto_ballotBulk_self (hx : 2 < x) (ha : Tendsto a l atTop) (hb : Tendsto b l atTop)
    (hs : Tendsto (fun i => (a i : ℝ) / (a i + b i)) l (𝓝 s)) :
    Tendsto (fun i => ballotBulk x x (a i) (b i)) l (𝓝 (x⁻¹ + s * (1 - 2 * x⁻¹))) := by
  have hx0 : 0 < x := by linarith
  have h2 : 2 < max x x := (max_self x).symm ▸ hx
  have hr := ballotRate_pos (x := x) (by linarith)
  have hfirst := tendsto_sum_catalan_of_two_lt hx0 hx0 h2 (a := a) hb
  rw [max_self] at hfirst
  have hab : Tendsto (fun i => a i + b i + 1) l atTop := tendsto_atTop_mono (fun i => by omega) ha
  -- the fraction of the sites, shifted by the ends
  have hfrac : Tendsto (fun i => ((a i : ℝ) + 1) / (a i + b i + 2)) l (𝓝 s) := by
    have h0 : Tendsto (fun i => ((a i : ℝ) + 1) / (a i + b i + 2) - a i / (a i + b i)) l
        (𝓝 0) := by
      have h1 : Tendsto (fun i => (1 : ℝ) / ((a i + b i + 1 : ℕ) : ℝ)) l (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hab)
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [ha.eventually_gt_atTop 0] with i hi
      have ha0 : (0 : ℝ) < a i := Nat.cast_pos.2 hi
      have hb0 : (0 : ℝ) ≤ b i := Nat.cast_nonneg _
      have h2 : (a i : ℝ) + b i ≠ 0 := by positivity
      have h3 : (a i : ℝ) + b i + 2 ≠ 0 := by positivity
      have h4 : ((a i : ℝ) + 1) / (a i + b i + 2) - a i / (a i + b i)
          = (b i - a i) / ((a i + b i + 2) * (a i + b i)) := by
        field_simp
        ring
      have h5 : |(b i : ℝ) - a i| ≤ a i + b i := abs_le.2 ⟨by linarith, by linarith⟩
      rw [h4, Real.norm_eq_abs, abs_div, abs_of_pos (a := ((a i : ℝ) + b i + 2) * (a i + b i))
        (by positivity), Nat.cast_add, Nat.cast_add, Nat.cast_one,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact (mul_le_mul h5 (show (a i : ℝ) + b i + 1 ≤ a i + b i + 2 by linarith)
        (by positivity) (by positivity)).trans_eq (mul_comm _ _)
    have h := h0.add hs
    rw [zero_add] at h
    exact h.congr fun i => sub_add_cancel _ _
  have hratio : Tendsto (fun i => ballotSum (a i) x x / ballotSum (a i + b i + 1) x x
      * ballotRate x ^ (b i + 1)) l (𝓝 s) := by
    set u : ℕ → ℝ := fun n => ballotSum n x x / ((n + 1) * ballotRate x ^ n) with hu
    have hA : ((x - 2) / (x - 1)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (div_ne_zero (by linarith) (by linarith))
    have hlim := tendsto_ballotSum_div_pow_self hx
    have h := ((hlim.comp ha).div (hlim.comp hab) hA).mul hfrac
    rw [div_self hA, one_mul] at h
    refine h.congr fun i => ?_
    have h1 := (pow_pos hr (a i)).ne'
    have h3 := (ballotSum_pos hx0 hx0 (a i + b i + 1)).ne'
    have h4 : (a i : ℝ) + 1 ≠ 0 := by positivity
    have h5 : (a i : ℝ) + b i + 2 ≠ 0 := by positivity
    have h6 : ((a i + b i + 1 : ℕ) : ℝ) + 1 = a i + b i + 2 := by
      push_cast
      ring
    simp only [Pi.div_apply, Function.comp_apply, h6]
    rw [show a i + b i + 1 = a i + (b i + 1) by ring] at h3 ⊢
    rw [pow_add]
    field_simp
  exact hfirst.add (tendsto_boundary_term hx.le hb hratio)

/-! ### `x, y < 2` -/

private theorem sum_catalan_mul_catalan (N : ℕ) :
    ∑ m ∈ range (N + 1), (catalan m : ℝ) * catalan (N - m) = catalan (N + 1) := by
  rw [catalan_succ, Fin.sum_univ_eq_sum_range fun m => catalan m * catalan (N - m),
    Nat.succ_eq_add_one]
  push_cast
  rfl

/-- `∑_{m<b} C_m C_(a+b-1-m) / C_(a+b) → 1/2`: the two ends of the convolution of the Catalan
numbers carry one half each. -/
private theorem tendsto_catalan_convolution (ha : Tendsto a l atTop) (hb : Tendsto b l atTop) :
    Tendsto (fun i => ∑ m ∈ range (b i),
      (catalan m : ℝ) * catalan (a i + b i - 1 - m) / catalan (a i + b i)) l (𝓝 (1 / 2)) := by
  have hsum : HasSum (fun m => (catalan m : ℝ) / 4 ^ (m + 1)) (1 / 2) := by
    have h := hasSum_catalan_div_pow (x := 2) le_rfl
    rwa [ballotRate_two, inv_eq_one_div] at h
  have hN : Tendsto (fun i => a i + b i - 1) l atTop :=
    tendsto_atTop_mono' l (by
      filter_upwards [ha.eventually_ge_atTop 1] with i hi
      omega) hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := (hsum.tendsto_sum_nat.eventually_const_lt
    (show 1 / 2 - ε / 2 < (1 : ℝ) / 2 by linarith)).exists
  -- the first `M` terms tend to the partial sum
  have hpart : Tendsto (fun i => ∑ m ∈ range M,
      (catalan m : ℝ) * catalan (a i + b i - 1 - m) / catalan (a i + b i)) l
      (𝓝 (∑ m ∈ range M, (catalan m : ℝ) / 4 ^ (m + 1))) := by
    refine tendsto_finsetSum _ fun m _ => ?_
    have h := ((tendsto_catalan_div (m + 1)).comp
      ((tendsto_sub_atTop_nat m).comp hN)).const_mul (catalan m : ℝ)
    rw [one_div_pow, mul_one_div] at h
    refine h.congr' ?_
    filter_upwards [hN.eventually_ge_atTop m, ha.eventually_ge_atTop 1] with i hi hi'
    simp only [Function.comp_apply]
    rw [show a i + b i - 1 - m + (m + 1) = a i + b i by omega, mul_div_assoc]
  filter_upwards [hpart.eventually_const_lt
      (show 1 / 2 - ε < ∑ m ∈ range M, (catalan m : ℝ) / 4 ^ (m + 1) by linarith),
    ha.eventually_ge_atTop (M + 1), hb.eventually_ge_atTop M] with i hP haM hbM
  obtain ⟨N, hN'⟩ : ∃ N, a i + b i = N + 1 := ⟨a i + b i - 1, by omega⟩
  simp only [hN', Nat.add_sub_cancel] at hP ⊢
  set w : ℕ → ℝ := fun m => (catalan m : ℝ) * catalan (N - m) / catalan (N + 1) with hw
  have hw0 : ∀ m, 0 ≤ w m := fun m => by positivity
  have hfull : ∑ m ∈ range (N + 1), w m = 1 := by
    rw [hw, ← sum_div, sum_catalan_mul_catalan, div_self (catalan_cast_pos _).ne']
  have htail : ∑ m ∈ Ico (N + 1 - M) (N + 1), w m = ∑ m ∈ range M, w m := by
    rw [sum_Ico_eq_sum_range, show N + 1 - (N + 1 - M) = M by omega,
      ← sum_range_reflect]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    simp only [hw]
    rw [show N + 1 - M + (M - 1 - m) = N - m by omega, Nat.sub_sub_self (by omega), mul_comm]
  have hsplit := sum_range_add_sum_Ico w (show N + 1 - M ≤ N + 1 by omega)
  rw [hfull, htail] at hsplit
  have hlow : ∑ m ∈ range M, w m ≤ ∑ m ∈ range (b i), w m :=
    sum_le_sum_of_subset_of_nonneg (range_mono hbM) fun m _ _ => hw0 m
  have hupp : ∑ m ∈ range (b i), w m ≤ ∑ m ∈ range (N + 1 - M), w m :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun m _ _ => hw0 m
  simp only [hw] at hlow hupp hsplit
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Neither boundary wins**: for `x, y < 2` the limit is `1/2`. -/
theorem tendsto_ballotBulk_of_lt_two (hx : 0 < x) (hy : 0 < y) (hx2 : x < 2) (hy2 : y < 2)
    (ha : Tendsto a l atTop) (hb : Tendsto b l atTop) :
    Tendsto (fun i => ballotBulk x y (a i) (b i)) l (𝓝 (1 / 2)) := by
  obtain ⟨K, hK, hlim⟩ := tendsto_ballotSum_div_catalan hx hy hx2 hy2
  set v : ℕ → ℝ := fun n => ballotSum (n + 1) x y / catalan n with hv
  have hvpos : ∀ n, 0 < v n := fun n => div_pos (ballotSum_pos hx hy _) (catalan_cast_pos _)
  have hZ : ∀ n, ballotSum (n + 1) x y = v n * catalan n := fun n =>
    (div_mul_cancel₀ _ (catalan_cast_pos n).ne').symm
  set T : ι → ℝ := fun i => ∑ m ∈ range (b i),
    (catalan m : ℝ) * catalan (a i + b i - 1 - m) / catalan (a i + b i) with hT
  have hTlim : Tendsto T l (𝓝 (1 / 2)) := tendsto_catalan_convolution ha hb
  have hab : Tendsto (fun i => a i + b i) l atTop := tendsto_atTop_mono (fun i => by omega) ha
  -- the first part differs little from the convolution of the Catalan numbers
  have hfirst : Tendsto (fun i => ∑ m ∈ range (b i), (catalan m : ℝ)
      * (ballotSum (a i + b i - m) x y / ballotSum (a i + b i + 1) x y)) l (𝓝 (1 / 2)) := by
    have hdiff : Tendsto (fun i => ∑ m ∈ range (b i), (catalan m : ℝ)
        * (ballotSum (a i + b i - m) x y / ballotSum (a i + b i + 1) x y) - T i) l (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hclose : ∀ᶠ n in atTop, |v n - K| < ε * K / 4 ∧ K / 2 < v n := by
        refine Eventually.and ?_ (hlim.eventually_const_lt (by linarith))
        have h := Metric.tendsto_nhds.1 hlim (ε * K / 4) (by positivity)
        simpa only [Real.dist_eq] using h
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hclose
      filter_upwards [ha.eventually_ge_atTop (n₀ + 1), hTlim.eventually_lt_const
        (show (1 : ℝ) / 2 < 1 by norm_num)] with i hi hT1
      have hterm : ∀ m ∈ range (b i), |(catalan m : ℝ)
            * (ballotSum (a i + b i - m) x y / ballotSum (a i + b i + 1) x y)
            - catalan m * catalan (a i + b i - 1 - m) / catalan (a i + b i)|
          ≤ ε * (catalan m * catalan (a i + b i - 1 - m) / catalan (a i + b i)) := by
        intro m hm
        rw [mem_range] at hm
        set j := a i + b i - 1 - m with hj
        set k := a i + b i with hk
        have h1 := hn₀ j (by omega)
        have h2 := hn₀ k (by omega)
        have hρ : |v j / v k - 1| ≤ ε := by
          have h3 := hvpos k
          rw [div_sub_one h3.ne', abs_div, abs_of_pos h3, div_le_iff₀ h3]
          have h4 : |v j - v k| ≤ |v j - K| + |v k - K| := by
            rw [abs_sub_comm (v k)]
            exact abs_sub_le _ _ _
          nlinarith [h1.1, h2.1, h2.2]
        have h5 : (catalan m : ℝ) * (ballotSum (a i + b i - m) x y / ballotSum (k + 1) x y)
            - catalan m * catalan j / catalan k
            = catalan m * catalan j / catalan k * (v j / v k - 1) := by
          rw [show a i + b i - m = j + 1 by omega, hZ, hZ]
          have h6 := (catalan_cast_pos k).ne'
          have h7 := (hvpos k).ne'
          field_simp
        have h8 : (0 : ℝ) ≤ catalan m * catalan j / catalan k := by positivity
        rw [h5, abs_mul, abs_of_nonneg h8, mul_comm ε]
        exact mul_le_mul_of_nonneg_left hρ h8
      rw [dist_zero_right, Real.norm_eq_abs, hT]
      simp only
      rw [← sum_sub_distrib]
      refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (lt_of_le_of_lt (sum_le_sum hterm) ?_)
      rw [← mul_sum]
      exact mul_lt_of_lt_one_right hε hT1
    have h := hdiff.add hTlim
    rw [zero_add] at h
    exact h.congr fun i => sub_add_cancel _ _
  -- the last term of the convolution is small
  have hlast : Tendsto (fun i => (catalan (b i - 1) : ℝ) * catalan (a i)
      / catalan (a i + b i)) l (𝓝 0) := by
    have ha' : Tendsto (fun i => a i + 1) l atTop := tendsto_atTop_mono (fun i => by omega) ha
    have hb' : Tendsto (fun i => b i - 1) l atTop := (tendsto_sub_atTop_nat 1).comp hb
    have h := hTlim.sub (tendsto_catalan_convolution ha' hb')
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [hb.eventually_ge_atTop 1] with i hi
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hi
    simp only [hT, hn, Nat.add_sub_cancel]
    rw [show a i + 1 + n = a i + (n + 1) by ring, sum_range_succ,
      show a i + (n + 1) - 1 - n = a i by omega, add_sub_cancel_left]
  have hsecond : Tendsto (fun i => ballotSum (a i) x y / ballotSum (a i + b i + 1) x y
      * ballotPolynomial (b i) y) l (𝓝 0) := by
    obtain ⟨C, hC⟩ := exists_ballotPolynomial_succ_le hy.le hy2
    have hC0 : 0 ≤ C := by
      have h := (ballotPolynomial_nonneg hy.le 1).trans (hC 0)
      rwa [catalan_zero, Nat.cast_one, mul_one] at h
    have ha1 : Tendsto (fun i => a i - 1) l atTop := (tendsto_sub_atTop_nat 1).comp ha
    have h := (((hlim.comp ha1).div (hlim.comp hab) hK.ne').const_mul C).mul hlast
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun i => mul_nonneg (div_pos
      (ballotSum_pos hx hy _) (ballotSum_pos hx hy _)).le (ballotPolynomial_nonneg hy.le _)) ?_ h
    filter_upwards [ha.eventually_ge_atTop 1, hb.eventually_ge_atTop 1] with i hai hbi
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le' hai
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hbi
    simp only [Pi.div_apply, Function.comp_apply, hp, hq, Nat.add_sub_cancel]
    rw [hZ p, hZ (p + 1 + (q + 1))]
    have h1 := (hvpos (p + 1 + (q + 1))).ne'
    have h2 := (catalan_cast_pos (p + 1 + (q + 1))).ne'
    have h3 := hvpos (p + 1 + (q + 1))
    have h4 := hvpos p
    calc v p * catalan p / (v (p + 1 + (q + 1)) * catalan (p + 1 + (q + 1)))
          * ballotPolynomial (q + 1) y
        ≤ v p * catalan (p + 1) / (v (p + 1 + (q + 1)) * catalan (p + 1 + (q + 1)))
          * (C * catalan q) := by
          refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (catalan_le_succ p) h4.le) (by positivity)) (hC q)
            (ballotPolynomial_nonneg hy.le _) (by positivity)
      _ = C * (v p / v (p + 1 + (q + 1)))
          * (catalan q * catalan (p + 1) / catalan (p + 1 + (q + 1))) := by
          field_simp
  have h := hfirst.add hsecond
  rwa [add_zero] at h

end PhysicsMath
