module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Order.SuccPred.IntervalSucc

/-!
# The series `∑ (1 - exp (-(nh)²)) / n²` for small `h`

The function `g(x) = (1 - e^{-x²})/x²` decreases for `x > 0` and has the integral `√π`. Hence
the Riemann sums `h ∑_{n ≥ 1} g(nh)` tend to `√π` as `h → 0`. Pure analysis; no physical
assumption is used.

## Main results
- `tendsto_mul_tsum_of_antitoneOn`: Riemann sums of an antitone integrable function on `(0, ∞)`
- `integral_one_sub_exp_neg_sq_div_sq`: `∫₀^∞ (1 - e^{-x²})/x² dx = √π`
- `tendsto_mul_tsum_one_sub_exp_neg_sq_div_sq`
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Riemann sums on the half-line**: if `g ≥ 0` is antitone, continuous and integrable on
`(0, ∞)`, then `h ∑_{n ≥ 1} g(nh) → ∫₀^∞ g` as `h → 0`. -/
theorem tendsto_mul_tsum_of_antitoneOn {g : ℝ → ℝ} (hanti : AntitoneOn g (Ioi 0))
    (hcont : ContinuousOn g (Ioi 0)) (h0 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x)
    (hint : IntegrableOn g (Ioi 0)) :
    Tendsto (fun h => h * ∑' n : ℕ, g ((n + 1) * h)) (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, g x)) := by
  -- The sum is the integral of the step function `x ↦ g(h ⌈x/h⌉)`.
  set F : ℝ → ℝ → ℝ := fun h x => g (⌈x / h⌉₊ * h) with hF
  have hmeas : ∀ h, Measurable (F h) := fun h =>
    (measurable_from_nat (f := fun n : ℕ => g (n * h))).comp
      (Nat.measurable_ceil.comp (measurable_id.div_const h))
  have hceil : ∀ h x : ℝ, 0 < h → 0 < x → x ≤ ⌈x / h⌉₊ * h ∧ (⌈x / h⌉₊ : ℝ) * h ≤ x + h := by
    intro h x hh hx
    have h1 := Nat.le_ceil (x / h)
    have h2 := Nat.ceil_lt_add_one (div_nonneg hx.le hh.le)
    rw [div_le_iff₀ hh] at h1
    have h3 := mul_le_mul_of_nonneg_right h2.le hh.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hh.ne'] at h3
    exact ⟨h1, h3⟩
  have hbound : ∀ h, 0 < h → ∀ x ∈ Ioi (0 : ℝ), ‖F h x‖ ≤ g x := by
    intro h hh x hx
    have h1 := (hceil h x hh hx).1
    have hmem : (⌈x / h⌉₊ : ℝ) * h ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hx h1
    rw [Real.norm_of_nonneg (h0 _ hmem)]
    exact hanti hx hmem h1
  have hsum : ∀ h, 0 < h → h * ∑' n : ℕ, g ((n + 1) * h) = ∫ x in Ioi 0, F h x := by
    intro h hh
    set I : ℕ → Set ℝ := fun n => Ioc (n * h) ((n + 1) * h) with hI
    have hU : ⋃ n, I n = Ioi 0 := by
      ext x
      simp only [mem_iUnion, hI, mem_Ioc, mem_Ioi]
      constructor
      · rintro ⟨n, hn, -⟩
        exact lt_of_le_of_lt (by positivity) hn
      · intro hx
        have hc : 0 < ⌈x / h⌉₊ := Nat.ceil_pos.2 (div_pos hx hh)
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hc
        rw [zero_add] at hn
        have h1 := (Nat.ceil_eq_iff (Nat.add_one_ne_zero n)).1 hn
        rw [Nat.add_sub_cancel] at h1
        push_cast at h1
        exact ⟨n, (lt_div_iff₀ hh).1 h1.1, (div_le_iff₀ hh).1 h1.2⟩
    have hdisj : Pairwise (Function.onFun Disjoint I) := by
      have hmono : Monotone fun n : ℕ => (n : ℝ) * h := fun a b hab =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) hh.le
      intro a b hab
      have := hmono.pairwise_disjoint_on_Ioc_succ hab
      simpa only [Function.onFun, hI, Nat.succ_eq_succ, Nat.succ_eq_add_one, Nat.cast_add,
        Nat.cast_one, Order.succ_eq_add_one] using this
    have hFint : IntegrableOn (F h) (⋃ n, I n) := by
      rw [hU]
      exact Integrable.mono' hint (hmeas h).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (hbound h hh)))
    rw [← hU, integral_iUnion (fun n => measurableSet_Ioc) hdisj hFint, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have heq : EqOn (F h) (fun _ => g ((n + 1) * h)) (I n) := by
      intro x hx
      have : ⌈x / h⌉₊ = n + 1 := by
        rw [Nat.ceil_eq_iff (Nat.add_one_ne_zero n), Nat.add_sub_cancel, lt_div_iff₀ hh,
          div_le_iff₀ hh]
        push_cast
        exact hx
      simp only [hF, this, Nat.cast_add, Nat.cast_one]
    rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const,
      Real.volume_real_Ioc_of_le (by nlinarith), smul_eq_mul]
    ring
  have hlim : Tendsto (fun h => ∫ x in Ioi 0, F h x) (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun h => (hmeas h).aestronglyMeasurable) ?_ hint ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (hbound h hh))
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
      have harg : Tendsto (fun h => (⌈x / h⌉₊ : ℝ) * h) (𝓝[>] 0) (𝓝 x) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => x) (h := fun h => x + h)
          tendsto_const_nhds ?_ ?_ ?_
        · simpa using ((continuous_const_add x).tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh
          exact (hceil h x hh hx).1
        · filter_upwards [self_mem_nhdsWithin] with h hh
          exact (hceil h x hh hx).2
      exact (hcont.continuousAt (Ioi_mem_nhds hx)).tendsto.comp harg
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (hsum h hh).symm

/-- `(1 - e^{-u})/u` decreases for `u > 0`. -/
private theorem antitoneOn_one_sub_exp_neg_div :
    AntitoneOn (fun u => (1 - exp (-u)) / u) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have h := convexOn_exp.secant_mono (a := 0) (x := -b) (y := -a) (mem_univ _) (mem_univ _)
    (mem_univ _) (neg_ne_zero.2 hb.ne') (neg_ne_zero.2 ha.ne') (neg_le_neg hab)
  simp only [exp_zero, sub_zero] at h
  have key : ∀ c : ℝ, (exp (-c) - 1) / -c = (1 - exp (-c)) / c := fun c => by
    rw [div_neg, ← neg_div, neg_sub]
  rwa [key, key] at h

private theorem antitoneOn_damped :
    AntitoneOn (fun x => (1 - exp (-x ^ 2)) / x ^ 2) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  exact antitoneOn_one_sub_exp_neg_div (pow_pos ha 2) (pow_pos hb 2)
    (pow_le_pow_left₀ ha.le hab 2)

private theorem continuousOn_damped :
    ContinuousOn (fun x => (1 - exp (-x ^ 2)) / x ^ 2) (Ioi 0) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun x (hx : 0 < x) => (pow_pos hx 2).ne'

private theorem damped_nonneg (x : ℝ) : 0 ≤ (1 - exp (-x ^ 2)) / x ^ 2 :=
  div_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg x)))) (sq_nonneg x)

private theorem damped_le_one (x : ℝ) : (1 - exp (-x ^ 2)) / x ^ 2 ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (sq_nonneg x)
  have := add_one_le_exp (-x ^ 2)
  linarith

private theorem integrableOn_damped :
    IntegrableOn (fun x => (1 - exp (-x ^ 2)) / x ^ 2) (Ioi 0) := by
  have hmeas : Measurable fun x : ℝ => (1 - exp (-x ^ 2)) / x ^ 2 := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (by simp))
      hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (damped_nonneg x)]
    exact damped_le_one x
  · refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos)
      hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 1 < x) => ?_))
    have hx0 : 0 < x := one_pos.trans hx
    rw [Real.norm_of_nonneg (damped_nonneg x), rpow_neg hx0.le, rpow_two, ← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (exp_pos _).le) (sq_nonneg x)

/-- `∫₀^∞ (1 - e^{-x²})/x² dx = √π`. -/
theorem integral_one_sub_exp_neg_sq_div_sq :
    ∫ x in Ioi (0 : ℝ), (1 - exp (-x ^ 2)) / x ^ 2 = √π := by
  -- Integration by parts with the antiderivative `-(1 - e^{-x²})/x` of `g - 2 e^{-x²}`.
  set F : ℝ → ℝ := fun x => -((1 - exp (-x ^ 2)) / x)
  have hFbound : ∀ x, 0 ≤ x → |F x| ≤ x := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · simp [F]
    have h1 := add_one_le_exp (-x ^ 2)
    have h2 : exp (-x ^ 2) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg x))
    simp only [F]
    rw [abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.2 h2) hx.le), div_le_iff₀ hx, ← sq]
    linarith
  have hF0 : F 0 = 0 := by simp [F]
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    rw [ContinuousWithinAt, hF0]
    refine squeeze_zero_norm' ?_ ((continuous_id.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ici (0 : ℝ))))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hFbound x hx
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt F ((1 - exp (-x ^ 2)) / x ^ 2 - 2 * exp (-1 * x ^ 2)) x := by
    intro x (hx : 0 < x)
    have hx' := hx.ne'
    have h := ((((hasDerivAt_pow 2 x).fun_neg.exp).const_sub 1).fun_div
      (hasDerivAt_id x) hx').fun_neg
    refine h.congr_deriv ?_
    simp only [id, neg_one_mul]
    field_simp
    ring
  have hgauss : IntegrableOn (fun x : ℝ => 2 * exp (-1 * x ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq one_pos).const_mul 2).integrableOn
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h2 : exp (-x ^ 2) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg x))
    simp only [F]
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.2 h2) hx.le),
      ← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (exp_pos _).le) hx.le
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_damped.sub hgauss) hlim
  rw [integral_sub integrableOn_damped hgauss, integral_const_mul, integral_gaussian_Ioi, hF0,
    sub_zero, div_one] at h
  linarith

/-- **`h ∑_{n ≥ 1} (1 - e^{-(nh)²})/(nh)² → √π`** as `h → 0`. -/
theorem tendsto_mul_tsum_one_sub_exp_neg_sq_div_sq :
    Tendsto (fun h : ℝ => h * ∑' n : ℕ, (1 - exp (-((n + 1) * h) ^ 2)) / ((n + 1) * h) ^ 2)
      (𝓝[>] 0) (𝓝 (√π)) := by
  rw [← integral_one_sub_exp_neg_sq_div_sq]
  exact tendsto_mul_tsum_of_antitoneOn antitoneOn_damped continuousOn_damped
    (fun x _ => damped_nonneg x) integrableOn_damped

end PhysicsMath.Mathematics
