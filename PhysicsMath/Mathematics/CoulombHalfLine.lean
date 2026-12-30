module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.ExponentialMomentsVanishing

/-!
# The equation `u'' = (λ² - 2c/r + σ (σ - 1)/r²) u` on the half line

If `λ (σ + k) ≠ c` for all natural `k`, the equation has no solution `u ≠ 0` that is bounded at `0`
and square integrable at infinity, when also `u' - μ u/r` is so, with `μ = σ` or `σ > 1`. Proof
without power series: by Green's identity with `r^{σ+k} e^{-λr}` the moments
`m_k = ∫ u r^{σ-1+k} e^{-λr} dr` obey `(2λ (σ + k) - 2c) m_k = k (k + 2σ - 1) m_{k-1}`, so they
all vanish, and the functions `r^k` are complete for an exponential weight. Pure mathematics; no
physical assumption is used.

## Main results
- `eq_zero_of_coulomb_equation`
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `r^s e^{-β r} g(r)` is integrable on the half line for `s > -1` and `β > 0`, if `g` is
continuous, bounded near `0` and square integrable at infinity. -/
private theorem integrableOn_rpow_mul_exp_mul {s β : ℝ} (hs : -1 < s) (hβ : 0 < β)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) {C δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ r ∈ Ioo 0 δ, |g r| ≤ C) (hinf : IntegrableOn (fun r => g r ^ 2) (Ioi 1)) :
    IntegrableOn (fun r => r ^ s * exp (-β * r) * g r) (Ioi 0) := by
  set ρ := min (δ / 2) 1 with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hδ) one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hcont : ContinuousOn (fun r => r ^ s * exp (-β * r) * g r) (Ioi 0) := fun r hr =>
    ((continuousAt_rpow_const r s (Or.inl (ne_of_gt hr))).continuousWithinAt.mul
      (by fun_prop : Continuous fun r : ℝ => exp (-β * r)).continuousWithinAt).mul (hg r hr)
  rw [← Ioc_union_Ioi_eq_Ioi hρ0.le]
  refine IntegrableOn.union ?_ ?_
  · have hr : IntegrableOn (fun r : ℝ => r ^ s) (Ioc 0 ρ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hρ0.le).1
        (intervalIntegral.intervalIntegrable_rpow' hs)
    refine (hr.mul_const C).mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_)
    have hrs : 0 ≤ r ^ s := rpow_nonneg hr.1.le _
    have he : exp (-β * r) ≤ 1 := exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hβ.le) hr.1.le)
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hrs (exp_pos _).le), Real.norm_eq_abs]
    exact mul_le_mul (mul_le_of_le_one_right hrs he) (h0 r ⟨hr.1, hr.2.trans_lt hρδ⟩)
      (abs_nonneg _) hrs
  · have hsq : IntegrableOn (fun r => g r ^ 2) (Ioi ρ) := by
      rw [← Ioc_union_Ioi_eq_Ioi hρ1]
      refine IntegrableOn.union ?_ hinf
      exact (((hg.mono (show Icc ρ 1 ⊆ Ioi 0 from fun r hr => hρ0.trans_le hr.1)).pow 2
        ).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    obtain ⟨D, hD⟩ : ∃ D, ∀ r ∈ Ici ρ, |r ^ s * exp (-(β / 2) * r)| ≤ D := by
      have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (β / 2) (half_pos hβ)
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (Metric.closedBall_mem_nhds 0
        one_pos))
      have hc : ContinuousOn (fun r : ℝ => r ^ s * exp (-(β / 2) * r)) (Icc ρ T) := fun r hr =>
        ((continuousAt_rpow_const r s (Or.inl (hρ0.trans_le hr.1).ne')).mul
          (by fun_prop : Continuous fun r : ℝ => exp (-(β / 2) * r)).continuousAt
          ).continuousWithinAt
      obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      refine ⟨max D 1, fun r hr => ?_⟩
      rcases le_total r T with h | h
      · exact (hD r ⟨hr, h⟩).trans (le_max_left _ _)
      · have h1 := hT r h
        rw [dist_zero_right, Real.norm_eq_abs] at h1
        exact h1.trans (le_max_right _ _)
    have he : IntegrableOn (fun r => exp (-β * r)) (Ioi ρ) :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hβ) ρ
    refine ((hsq.add he).const_mul D).mono' ((hcont.mono fun r hr => hρ0.trans hr)
      |>.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
    have h1 := hD r (le_of_lt hr)
    have hD0 : 0 ≤ D := (abs_nonneg _).trans h1
    have h2 : exp (-β * r) = exp (-(β / 2) * r) * exp (-(β / 2) * r) := by
      rw [← exp_add]
      congr 1
      ring
    have h3 : exp (-(β / 2) * r) * |g r| ≤ g r ^ 2 + exp (-β * r) := by
      have h4 := two_mul_le_add_sq (exp (-(β / 2) * r)) |g r|
      have h5 : 0 ≤ exp (-(β / 2) * r) * |g r| := mul_nonneg (exp_pos _).le (abs_nonneg _)
      rw [sq_abs, pow_two (exp _), ← h2] at h4
      linarith
    have h6 : ∀ a b t : ℝ, 0 < a → ‖t * (a * a) * b‖ = |t * a| * (a * |b|) := by
      intro a b t ha
      rw [mul_assoc, mul_assoc, ← mul_assoc t, Real.norm_eq_abs, abs_mul, abs_mul a,
        abs_of_pos ha]
    calc ‖r ^ s * exp (-β * r) * g r‖
        = |r ^ s * exp (-(β / 2) * r)| * (exp (-(β / 2) * r) * |g r|) := by
          rw [h2, h6 _ _ _ (exp_pos _)]
      _ ≤ D * (g r ^ 2 + exp (-β * r)) :=
          mul_le_mul h1 h3 (mul_nonneg (exp_pos _).le (abs_nonneg _)) hD0

/-- **Green's identity with `r^{σ+k} e^{-λr}`**: it gives a two term recursion for the moments
`∫ r^{σ-1+k} e^{-λr} u`. -/
private theorem coulomb_moment_recursion {lam c μ σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    (hμ : μ = σ ∨ 1 < σ) {u v : ℝ → ℝ}
    (hu : ∀ r, 0 < r → HasDerivAt u (μ / r * u r + v r) r)
    (hu' : ∀ r, 0 < r → HasDerivAt (fun r => μ / r * u r + v r)
      ((lam ^ 2 - 2 * c / r + σ * (σ - 1) / r ^ 2) * u r) r)
    {C δ : ℝ} (hδ : 0 < δ) (h0 : ∀ r ∈ Ioo 0 δ, |u r| ≤ C ∧ |v r| ≤ C)
    (hui : ∀ s β : ℝ, -1 < s → 0 < β →
      IntegrableOn (fun r => r ^ s * exp (-β * r) * u r) (Ioi 0))
    (hvi : ∀ s β : ℝ, -1 < s → 0 < β →
      IntegrableOn (fun r => r ^ s * exp (-β * r) * v r) (Ioi 0))
    {m : ℕ → ℝ} (hm : ∀ k : ℕ, m k = ∫ r in Ioi (0 : ℝ), r ^ (σ - 1 + k) * exp (-lam * r) * u r)
    (k : ℕ) :
    (2 * c - 2 * lam * (σ + k)) * m k + k * (k + 2 * σ - 1) * m (k - 1) = 0 := by
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  have hmi : ∀ k : ℕ, IntegrableOn (fun r => r ^ (σ - 1 + k) * exp (-lam * r) * u r) (Ioi 0) :=
    fun k => hui _ _ (by linarith [hk0 k]) hlam
  set W : ℝ → ℝ := fun r => (σ + k - μ) * (r ^ (σ - 1 + k) * exp (-lam * r) * u r)
    - (lam * (r ^ (σ + k) * exp (-lam * r) * u r) + r ^ (σ + k) * exp (-lam * r) * v r)
    with hW
  set W' : ℝ → ℝ := fun r => (2 * c - 2 * lam * (σ + k))
      * (r ^ (σ - 1 + k) * exp (-lam * r) * u r)
    + k * (k + 2 * σ - 1) * (r ^ (σ - 1 + (k - 1 : ℕ)) * exp (-lam * r) * u r) with hW'
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt W (W' r) r := by
    intro r (hr : 0 < r)
    have hr' := hr.ne'
    have hP : ∀ a : ℝ, HasDerivAt (fun r => r ^ a * exp (-lam * r))
        (r ^ a * exp (-lam * r) * (a / r - lam)) r := by
      intro a
      have h1 := (hasDerivAt_rpow_const (p := a) (Or.inl hr')).mul
        ((hasDerivAt_id r).const_mul (-lam)).exp
      refine h1.congr_deriv ?_
      rw [rpow_sub_one hr']
      simp only [id]
      ring
    -- `W` is `v_k' u - v_k u'` with `v_k = r^{σ+k} e^{-λr}`.
    have hdiv : HasDerivAt (fun r => (σ + k) / r - lam) (-(σ + k) / r ^ 2) r := by
      refine (((hasDerivAt_const r (σ + k)).div (hasDerivAt_id r) hr').sub_const
        lam).congr_deriv ?_
      simp
    have h1 := (((hP (σ + k)).mul hdiv).mul (hu r hr)).sub ((hP (σ + k)).mul (hu' r hr))
    have heq : W =ᶠ[𝓝 r] fun r => r ^ (σ + k) * exp (-lam * r) * ((σ + k) / r - lam) * u r
        - r ^ (σ + k) * exp (-lam * r) * (μ / r * u r + v r) := by
      filter_upwards [Ioi_mem_nhds hr] with x (hx : 0 < x)
      have h2 : x ^ (σ - 1 + k) = x ^ (σ + k) / x := by
        rw [← rpow_sub_one hx.ne', sub_add_eq_add_sub]
      simp only [hW, h2]
      field_simp
      ring
    refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
    have h2 : r ^ (σ - 1 + k) = r ^ (σ + k) / r := by
      rw [← rpow_sub_one hr', sub_add_eq_add_sub]
    have h3 : (k : ℝ) * (r ^ (σ - 1 + (k - 1 : ℕ))) = k * (r ^ (σ + k) / r ^ 2) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      rw [Nat.cast_pred hk, ← rpow_natCast r 2, ← rpow_sub hr]
      congr 2
      push_cast
      ring
    have h4 : k * (k + 2 * σ - 1) * (r ^ (σ - 1 + (k - 1 : ℕ)) * exp (-lam * r) * u r)
        = k * (k + 2 * σ - 1) * (r ^ (σ + k) / r ^ 2 * exp (-lam * r) * u r) := by
      linear_combination (k + 2 * σ - 1) * exp (-lam * r) * u r * h3
    simp only [hW', Pi.mul_apply]
    rw [h4, h2]
    field_simp
    ring
  have hWi : IntegrableOn W (Ioi 0) :=
    ((hmi k).const_mul _).sub (((hui (σ + k) lam (by linarith [hk0 k]) hlam).const_mul
      lam).add (hvi (σ + k) lam (by linarith [hk0 k]) hlam))
  have hsecond : IntegrableOn (fun r => (k : ℝ) * (k + 2 * σ - 1)
      * (r ^ (σ - 1 + (k - 1 : ℕ)) * exp (-lam * r) * u r)) (Ioi 0) :=
    (hmi (k - 1)).const_mul _
  have hW'i : IntegrableOn W' (Ioi 0) := ((hmi k).const_mul _).add hsecond
  have htop : Tendsto W atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) hderiv hW'i hWi
  have hbot : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    have hmem : Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
    have hpow : ∀ a : ℝ, 0 < a → Tendsto (fun r : ℝ => r ^ a * exp (-lam * r)) (𝓝[>] 0)
        (𝓝 0) := by
      intro a ha
      have h1 : ContinuousAt (fun r : ℝ => r ^ a * exp (-lam * r)) 0 :=
        (continuousAt_rpow_const 0 a (Or.inr ha.le)).mul (by fun_prop)
      have h2 := h1.tendsto
      rw [zero_rpow ha.ne', zero_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hbdd : ∀ g : ℝ → ℝ, (∀ r ∈ Ioo 0 δ, |g r| ≤ C) → ∀ a : ℝ, 0 < a →
        Tendsto (fun r => r ^ a * exp (-lam * r) * g r) (𝓝[>] 0) (𝓝 0) := by
      intro g hg a ha
      refine (hpow a ha).zero_mul_isBoundedUnder_le ⟨C, ?_⟩
      rw [eventually_map]
      filter_upwards [hmem] with x hx using hg x hx
    have h1 : Tendsto (fun r => (σ + k - μ) * (r ^ (σ - 1 + k) * exp (-lam * r) * u r))
        (𝓝[>] 0) (𝓝 0) := by
      by_cases h : σ + k - μ = 0
      · simp only [h, zero_mul]
        exact tendsto_const_nhds
      have ha : 0 < σ - 1 + k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rcases hμ with rfl | hμ
          · exact absurd (by simp) h
          · simpa using hμ
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have h2 := (hbdd u (fun r hr => (h0 r hr).1) _ ha).const_mul (σ + k - μ)
      rwa [mul_zero] at h2
    have hk' : 0 < σ + k := by linarith [hk0 k]
    have h2 := h1.sub (((hbdd u (fun r hr => (h0 r hr).1) _ hk').const_mul lam).add
      (hbdd v (fun r hr => (h0 r hr).2) _ hk'))
    rwa [mul_zero, add_zero, sub_zero] at h2
  have hcont : ContinuousWithinAt (Function.update W 0 0) (Ici 0) 0 := by
    rw [continuousWithinAt_update_same, Ici_sdiff_left]
    exact hbot
  have hupd : ∀ r ∈ Ioi (0 : ℝ), Function.update W 0 0 =ᶠ[𝓝 r] W := fun r hr => by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < r from hr)] with x (hx : 0 < x)
    exact Function.update_of_ne hx.ne' _ _
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (f := Function.update W 0 0)
    (f' := W') (m := 0) hcont (fun r hr => (hderiv r hr).congr_of_eventuallyEq (hupd r hr)) hW'i
    (htop.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact (Function.update_of_ne hx.ne' _ _).symm))
  rw [Function.update_self, sub_zero] at hint
  rw [← hint, hW', integral_add ((hmi k).const_mul _) hsecond, integral_const_mul,
    integral_const_mul, hm, hm]

/-- **No bound states off the quantization condition**: let `u' = μ u/r + v` and
`u'' = (λ² - 2c/r + σ (σ - 1)/r²) u` for `r > 0`, where `λ, σ > 0` and `μ = σ` or `σ > 1`, and let
`u`, `v` be bounded near `0` and square integrable at infinity. If `λ (σ + k) ≠ c` for all `k`,
then `u = 0`. -/
theorem eq_zero_of_coulomb_equation {lam c μ σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    (hμ : μ = σ ∨ 1 < σ) {u v : ℝ → ℝ}
    (hu : ∀ r, 0 < r → HasDerivAt u (μ / r * u r + v r) r)
    (hu' : ∀ r, 0 < r → HasDerivAt (fun r => μ / r * u r + v r)
      ((lam ^ 2 - 2 * c / r + σ * (σ - 1) / r ^ 2) * u r) r)
    {C δ : ℝ} (hδ : 0 < δ) (h0 : ∀ r ∈ Ioo 0 δ, |u r| ≤ C ∧ |v r| ≤ C)
    (hinf : IntegrableOn (fun r => u r ^ 2 + v r ^ 2) (Ioi 1))
    (hc : ∀ k : ℕ, lam * (σ + k) ≠ c) {r : ℝ} (hr : 0 < r) : u r = 0 := by
  have huc : ContinuousOn u (Ioi 0) := fun r hr => (hu r hr).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Ioi 0) := by
    intro r hr
    have h1 := (hu' r hr).continuousAt.sub
      ((continuousAt_const.div continuousAt_id (ne_of_gt hr)).mul (hu r hr).continuousAt
        : ContinuousAt (fun r => μ / r * u r) r)
    exact (h1.congr (Eventually.of_forall fun x => add_sub_cancel_left _ _)).continuousWithinAt
  have hsq : ∀ g : ℝ → ℝ, ContinuousOn g (Ioi 0) → (∀ r, g r ^ 2 ≤ u r ^ 2 + v r ^ 2) →
      IntegrableOn (fun r => g r ^ 2) (Ioi 1) := by
    intro g hg h
    refine hinf.mono' (((hg.mono (Ioi_subset_Ioi zero_le_one)).pow 2).aestronglyMeasurable
      measurableSet_Ioi) (Eventually.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h r
  have hui : ∀ s β : ℝ, -1 < s → 0 < β →
      IntegrableOn (fun r => r ^ s * exp (-β * r) * u r) (Ioi 0) := fun s β hs hβ =>
    integrableOn_rpow_mul_exp_mul hs hβ huc hδ (fun r hr => (h0 r hr).1)
      (hsq u huc fun r => le_add_of_nonneg_right (sq_nonneg _))
  have hvi : ∀ s β : ℝ, -1 < s → 0 < β →
      IntegrableOn (fun r => r ^ s * exp (-β * r) * v r) (Ioi 0) := fun s β hs hβ =>
    integrableOn_rpow_mul_exp_mul hs hβ hvc hδ (fun r hr => (h0 r hr).2)
      (hsq v hvc fun r => le_add_of_nonneg_left (sq_nonneg _))
  set m : ℕ → ℝ := fun k => ∫ r in Ioi (0 : ℝ), r ^ (σ - 1 + k) * exp (-lam * r) * u r with hm
  have green := coulomb_moment_recursion (c := c) hlam hσ hμ hu hu' hδ h0 hui hvi
    (m := m) fun _ => rfl
  have hzero : ∀ k, m k = 0 := by
    have hne : ∀ k : ℕ, 2 * c - 2 * lam * (σ + k) ≠ 0 := fun k h =>
      hc k (by linear_combination -h / 2)
    intro k
    induction k with
    | zero =>
      have h := green 0
      rw [Nat.cast_zero, zero_mul, zero_mul, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (by simpa using hne 0)
    | succ k ih =>
      have h := green (k + 1)
      rw [Nat.add_sub_cancel, ih, mul_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (hne (k + 1))
  -- The functions `r^k` are complete for the weight `e^{-λr}`.
  set h : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun r => r ^ (σ - 1) * exp (-lam * r) * u r with hh
  have hint : Integrable fun x => exp (lam / 2 * |x|) * h x := by
    have h1 : (fun x => exp (lam / 2 * |x|) * h x)
        = (Ioi (0 : ℝ)).indicator fun r => r ^ (σ - 1) * exp (-(lam / 2) * r) * u r := by
      funext x
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · have h2 : exp (lam / 2 * x) * exp (-lam * x) = exp (-(lam / 2) * x) := by
          rw [← exp_add]
          congr 1
          ring
        rw [hh, indicator_of_mem hx, indicator_of_mem hx, abs_of_pos hx, ← h2]
        ring
      · rw [hh, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    rw [h1, integrable_indicator_iff measurableSet_Ioi]
    exact hui _ _ (by linarith) (half_pos hlam)
  have hmom : ∀ n : ℕ, ∫ x, x ^ n * h x = 0 := by
    intro n
    have h1 : (fun x => x ^ n * h x)
        = (Ioi (0 : ℝ)).indicator fun r => r ^ (σ - 1 + n) * exp (-lam * r) * u r := by
      funext x
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · rw [hh, indicator_of_mem hx, indicator_of_mem hx, rpow_add_natCast (ne_of_gt hx)]
        ring
      · rw [hh, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    rw [h1, integral_indicator measurableSet_Ioi]
    exact hzero n
  have hae := ae_eq_zero_of_integral_pow_mul_eq_zero (half_pos hlam) hint hmom
  have hae' : u =ᵐ[volume.restrict (Ioi 0)] 0 := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    filter_upwards [hae] with x hx hx0
    rw [hh, indicator_of_mem hx0, Pi.zero_apply, mul_eq_zero] at hx
    exact hx.resolve_left (mul_ne_zero (rpow_pos_of_pos hx0 _).ne' (exp_pos _).ne')
  exact Measure.eqOn_open_of_ae_eq hae' isOpen_Ioi huc continuousOn_const hr

end PhysicsMath.Mathematics
