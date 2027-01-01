module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.GlobalFlow

/-!
# Averaging a fast periodic force

`x'' = f(x, vt)` with `f` periodic of period `d` in the second argument, bounded by `B` and
`K`-Lipschitz in `x`. For large `v` the solutions are close to those of `y'' = f̄(y)`, where `f̄`
is the average over a period: as long as `|x'| ≤ w`, for `0 ≤ t ≤ τ`,

`|x - y| + |x' - y'| ≤ (2Bd/v + 2Kwτd/v) e^{(1+K)τ}`.

## Main results
- `exists_second_order_solution`
- `norm_sub_averaged_le`
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The average of `f x z` over a period `d` in `z`. -/
noncomputable def periodAverage (f : E → ℝ → E) (d : ℝ) (x : E) : E :=
  d⁻¹ • ∫ z in (0 : ℝ)..d, f x z

variable {f : E → ℝ → E} {d v B w τ : ℝ} {K : ℝ≥0}

theorem lipschitzWith_periodAverage (hd : 0 < d) (hf : Continuous fun p : E × ℝ => f p.1 p.2)
    (hK : ∀ z, LipschitzWith K fun x => f x z) : LipschitzWith K (periodAverage f d) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hc : ∀ x, Continuous (f x) := fun x => hf.comp (Continuous.prodMk_right x)
  rw [dist_eq_norm, periodAverage, periodAverage, ← smul_sub,
    ← integral_sub ((hc x).intervalIntegrable _ _) ((hc y).intervalIntegrable _ _), norm_smul,
    norm_inv, Real.norm_of_nonneg hd.le, inv_mul_le_iff₀ hd]
  refine (norm_integral_le_of_norm_le_const (C := K * dist x y) fun z _ => ?_).trans_eq ?_
  · rw [← dist_eq_norm]
    exact (hK z).dist_le_mul x y
  · rw [sub_zero, abs_of_pos hd, mul_comm]

/-- The equation `x'' = g(t, x)` with `g` Lipschitz in `x` has a solution for all times and all
initial data. -/
theorem exists_second_order_solution [CompleteSpace E] {g : ℝ → E → E}
    (hg : Continuous fun p : ℝ × E => g p.1 p.2) (hK : ∀ t, LipschitzWith K (g t)) (x₀ u₀ : E) :
    ∃ x u : ℝ → E, x 0 = x₀ ∧ u 0 = u₀ ∧ (∀ t, HasDerivAt x (u t) t)
      ∧ ∀ t, HasDerivAt u (g t (x t)) t := by
  obtain ⟨Z, -, hZ0, hZ⟩ := exists_isTame_flow (P := E × E)
    (b := fun t p => (p.2, g t p.1)) (K := max 1 K)
    (by
      have h : Continuous fun p : ℝ × E × E => g p.1 p.2.1 :=
        hg.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      exact (continuous_snd.comp continuous_snd).prodMk h)
    (fun t => by
      have h1 := LipschitzWith.prod_snd (α := E) (β := E)
      have h2 := (hK t).comp (LipschitzWith.prod_fst (α := E) (β := E))
      rw [mul_one] at h2
      exact h1.prodMk h2)
  refine ⟨fun t => (Z t (x₀, u₀)).1, fun t => (Z t (x₀, u₀)).2, by simp only [hZ0],
    by simp only [hZ0], fun t => ?_, fun t => ?_⟩
  · exact (hZ (x₀, u₀) t).fst
  · exact (hZ (x₀, u₀) t).snd

variable [CompleteSpace E] {x u y q : ℝ → E}

/-- The integral of the oscillating part of the force along a slow path is small. -/
private theorem norm_integral_oscillation_le (hd : 0 < d) (hv : 0 < v)
    (hf : Continuous fun p : E × ℝ => f p.1 p.2) (hper : ∀ x, Function.Periodic (f x) d)
    (hB : ∀ x z, ‖f x z‖ ≤ B) (hK : ∀ z, LipschitzWith K fun x => f x z)
    (hxc : ContinuousOn x (Icc 0 τ)) (hx : ∀ s ∈ Icc 0 τ, HasDerivAt x (u s) s)
    (hw : ∀ s ∈ Icc 0 τ, ‖u s‖ ≤ w) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖∫ s in (0 : ℝ)..t, (f (x s) (v * s) - periodAverage f d (x s))‖
      ≤ 2 * B * d / v + 2 * K * w * τ * d / v := by
  set T := d / v with hT
  have hT0 : 0 < T := div_pos hd hv
  have hvT : v * T = d := mul_div_cancel₀ _ hv.ne'
  set fb := periodAverage f d with hfb
  have hfbK : LipschitzWith K fb := lipschitzWith_periodAverage hd hf hK
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hw t ht)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have hfbB : ∀ y, ‖fb y‖ ≤ B := by
    intro y
    rw [hfb, periodAverage, norm_smul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_le_iff₀ hd]
    refine (norm_integral_le_of_norm_le_const (C := B) fun z _ => hB y z).trans_eq ?_
    rw [sub_zero, abs_of_pos hd, mul_comm]
  set g : ℝ → E := fun s => f (x s) (v * s) - fb (x s) with hg
  have hgc : ContinuousOn g (Icc 0 τ) := by
    refine (hf.comp_continuousOn (hxc.prodMk (by fun_prop))).sub ?_
    exact hfbK.continuous.comp_continuousOn hxc
  have hgi : ∀ a b, 0 ≤ a → a ≤ b → b ≤ τ → IntervalIntegrable g volume a b := by
    intro a b ha hab hb
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact hgc.mono (Icc_subset_Icc ha hb)
  set N := ⌊t / T⌋₊ with hN
  have hNT : (N : ℝ) * T ≤ t := (le_div_iff₀ hT0).1 (Nat.floor_le (div_nonneg ht.1 hT0.le))
  have htN : t - N * T ≤ T := by
    have h := Nat.lt_floor_add_one (t / T)
    rw [← hN, div_lt_iff₀ hT0] at h
    linarith
  have hkτ : ∀ k ≤ N, (k : ℝ) * T ≤ τ := fun k hk =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hT0.le).trans (hNT.trans ht.2)
  have hk0 : ∀ k : ℕ, 0 ≤ (k : ℝ) * T := fun k => mul_nonneg k.cast_nonneg hT0.le
  have hstep : ∀ k : ℕ, (k : ℝ) * T ≤ (k + 1 : ℕ) * T := fun k =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ k)) hT0.le
  -- one full period
  have hperiod : ∀ k < N, ‖∫ s in (k : ℝ) * T..(k + 1 : ℕ) * T, g s‖
      ≤ 2 * K * w * T * T := by
    intro k hk
    set a := (k : ℝ) * T with ha
    set b := ((k + 1 : ℕ) : ℝ) * T with hb
    have hab : b - a = T := by
      rw [ha, hb]
      push_cast
      ring
    have hbτ : b ≤ τ := hkτ _ hk
    have haτ : a ≤ τ := (hstep k).trans hbτ
    -- with the position frozen, the oscillating part averages to zero
    have hzero : ∫ s in a..b, (f (x a) (v * s) - fb (x a)) = 0 := by
      have hc : Continuous fun s => f (x a) (v * s) :=
        hf.comp (continuous_const.prodMk (by fun_prop))
      have h1 : v * a = (k : ℝ) * d := by
        rw [ha, ← hvT]
        ring
      have h2 : v * b = (k : ℝ) * d + d := by
        rw [hb, ← hvT]
        push_cast
        ring
      rw [integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, integral_comp_mul_left (f (x a)) hv.ne', h1, h2, hab,
        (hper (x a)).intervalIntegral_add_eq ((k : ℝ) * d) 0, zero_add, hfb, periodAverage,
        smul_smul, sub_eq_zero]
      congr 1
      rw [hT]
      have := hd.ne'
      have := hv.ne'
      field_simp
    have hfz : IntervalIntegrable (fun s => f (x a) (v * s) - fb (x a)) volume a b :=
      (Continuous.intervalIntegrable ((hf.comp (continuous_const.prodMk
        (by fun_prop : Continuous fun s => v * s))).sub continuous_const) _ _)
    rw [← sub_zero (∫ s in a..b, g s), ← hzero,
      ← integral_sub (hgi a b (hk0 k) (hstep k) hbτ) hfz]
    refine (norm_integral_le_of_norm_le_const (C := 2 * K * w * T) fun s hs => ?_).trans_eq ?_
    · rw [uIoc_of_le (hstep k)] at hs
      have hsτ : s ≤ τ := hs.2.trans hbτ
      have hxs : ‖x s - x a‖ ≤ w * T := by
        have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := x) (f' := u) (a := a)
          (b := s) (C := w)
          (fun r hr => (hx r ⟨(hk0 k).trans hr.1, hr.2.trans hsτ⟩).hasDerivWithinAt)
          (fun r hr => hw r ⟨(hk0 k).trans hr.1, hr.2.le.trans hsτ⟩) s
          (right_mem_Icc.2 hs.1.le)
        refine h.trans (mul_le_mul_of_nonneg_left ?_ hw0)
        linarith [hs.2]
      have e : g s - (f (x a) (v * s) - fb (x a))
          = (f (x s) (v * s) - f (x a) (v * s)) - (fb (x s) - fb (x a)) := by
        exact sub_sub_sub_comm _ _ _ _
      have h1 : ‖f (x s) (v * s) - f (x a) (v * s)‖ ≤ K * (w * T) := by
        rw [← dist_eq_norm]
        refine ((hK (v * s)).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.2)
        rwa [dist_eq_norm]
      have h2 : ‖fb (x s) - fb (x a)‖ ≤ K * (w * T) := by
        rw [← dist_eq_norm]
        refine (hfbK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.2)
        rwa [dist_eq_norm]
      rw [e]
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    · rw [hab, abs_of_pos hT0]
  -- the full periods and the rest
  have hsum : ‖∫ s in (0 : ℝ)..(N : ℝ) * T, g s‖ ≤ N * (2 * K * w * T * T) := by
    have h := sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * T) (n := N)
      (f := g) (μ := volume) fun k hk => hgi _ _ (hk0 k) (hstep k) (hkτ _ hk)
    rw [Nat.cast_zero, zero_mul] at h
    rw [← h]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk =>
      hperiod k (Finset.mem_range.1 hk)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrest : ‖∫ s in (N : ℝ) * T..t, g s‖ ≤ 2 * B * T := by
    refine (norm_integral_le_of_norm_le_const (C := 2 * B) fun s _ => ?_).trans ?_
    · refine (norm_sub_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add (hB _ _) (hfbB _)
    · rw [abs_of_nonneg (sub_nonneg.2 hNT)]
      exact mul_le_mul_of_nonneg_left htN (mul_nonneg zero_le_two hB0)
  have hsplit := integral_add_adjacent_intervals (hgi 0 _ le_rfl (hk0 N) (hkτ N le_rfl))
    (hgi _ t (hk0 N) hNT ht.2)
  have hfinal : N * (2 * K * w * T * T) ≤ 2 * K * w * τ * T := by
    have h := mul_le_mul_of_nonneg_left (hNT.trans ht.2)
      (show 0 ≤ 2 * K * w * T from mul_nonneg (mul_nonneg
        (mul_nonneg zero_le_two K.2) hw0) hT0.le)
    linarith
  rw [← hsplit]
  refine (norm_add_le _ _).trans ((add_le_add (hsum.trans hfinal) hrest).trans_eq ?_)
  rw [hT]
  ring

/-- **Averaging**: the solutions of `x'' = f(x, vt)` and of `y'' = f̄(y)` with the same initial
data stay close, if `v` is large compared with the period. -/
theorem norm_sub_averaged_le (hd : 0 < d) (hv : 0 < v)
    (hf : Continuous fun p : E × ℝ => f p.1 p.2) (hper : ∀ x, Function.Periodic (f x) d)
    (hB : ∀ x z, ‖f x z‖ ≤ B) (hK : ∀ z, LipschitzWith K fun x => f x z)
    (hx : ∀ s ∈ Icc 0 τ, HasDerivAt x (u s) s)
    (hu : ∀ s ∈ Icc 0 τ, HasDerivAt u (f (x s) (v * s)) s)
    (hy : ∀ s ∈ Icc 0 τ, HasDerivAt y (q s) s)
    (hq : ∀ s ∈ Icc 0 τ, HasDerivAt q (periodAverage f d (y s)) s)
    (h0 : x 0 = y 0) (h0' : u 0 = q 0) (hw : ∀ s ∈ Icc 0 τ, ‖u s‖ ≤ w)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖x t - y t‖ + ‖u t - q t‖
      ≤ (2 * B * d / v + 2 * K * w * τ * d / v) * Real.exp ((1 + K) * τ) := by
  set fb := periodAverage f d with hfb
  set ε := 2 * B * d / v + 2 * K * w * τ * d / v with hε
  have hτ : 0 ≤ τ := ht.1.trans ht.2
  have hfbK : LipschitzWith K fb := lipschitzWith_periodAverage hd hf hK
  have hcont : ∀ {a b : ℝ → E}, (∀ s ∈ Icc 0 τ, HasDerivAt a (b s) s) → ContinuousOn a (Icc 0 τ) :=
    fun h s hs => (h s hs).continuousAt.continuousWithinAt
  have hxc := hcont hx
  have huc := hcont hu
  have hyc := hcont hy
  have hqc := hcont hq
  have hFc : ContinuousOn (fun s => f (x s) (v * s)) (Icc 0 τ) :=
    hf.comp_continuousOn (hxc.prodMk (by fun_prop))
  have hxfc : ContinuousOn (fun s => fb (x s)) (Icc 0 τ) := hfbK.continuous.comp_continuousOn hxc
  have hyfc : ContinuousOn (fun s => fb (y s)) (Icc 0 τ) := hfbK.continuous.comp_continuousOn hyc
  have hii : ∀ {g : ℝ → E}, ContinuousOn g (Icc 0 τ) → ∀ s ∈ Icc 0 τ,
      IntervalIntegrable g volume 0 s := fun hg s hs => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs.1]
    exact hg.mono (Icc_subset_Icc le_rfl hs.2)
  have hftc : ∀ {a b : ℝ → E}, (∀ s ∈ Icc 0 τ, HasDerivAt a (b s) s) → ContinuousOn b (Icc 0 τ) →
      ∀ s ∈ Icc 0 τ, ∫ r in (0 : ℝ)..s, b r = a s - a 0 := by
    intro a b hab hbc s hs
    refine integral_eq_sub_of_hasDerivAt (fun r hr => hab r ?_) (hii hbc s hs)
    rw [uIcc_of_le hs.1] at hr
    exact ⟨hr.1, hr.2.trans hs.2⟩
  -- the distance, continued constantly outside `[0, τ]`
  set U : ℝ → ℝ := fun s => ‖x (projIcc 0 τ hτ s) - y (projIcc 0 τ hτ s)‖
    + ‖u (projIcc 0 τ hτ s) - q (projIcc 0 τ hτ s)‖ with hU
  have hUc : Continuous U := by
    have h : ∀ {g : ℝ → E}, ContinuousOn g (Icc 0 τ) → Continuous fun s => g (projIcc 0 τ hτ s) :=
      fun hg => hg.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
        fun s => (projIcc 0 τ hτ s).2
    exact ((h hxc).sub (h hyc)).norm.add ((h huc).sub (h hqc)).norm
  have hU0 : ∀ s, 0 ≤ U s := fun s => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hUeq : ∀ s ∈ Icc 0 τ, U s = ‖x s - y s‖ + ‖u s - q s‖ := fun s hs => by
    simp only [hU, projIcc_of_mem hτ hs]
  have hmain : ∀ s ∈ Icc 0 τ, U s ≤ ε + ∫ r in (0 : ℝ)..s, (1 + K) * U r := by
    intro s hs
    have hsub : ∀ r ∈ Icc 0 s, r ∈ Icc 0 τ := fun r hr => ⟨hr.1, hr.2.trans hs.2⟩
    have hxy : ‖x s - y s‖ ≤ ∫ r in (0 : ℝ)..s, ‖u r - q r‖ := by
      have e : x s - y s = ∫ r in (0 : ℝ)..s, (u r - q r) := by
        rw [integral_sub (hii huc s hs) (hii hqc s hs), hftc hx huc s hs, hftc hy hqc s hs, h0]
        abel
      rw [e]
      exact norm_integral_le_integral_norm hs.1
    have huq : ‖u s - q s‖ ≤ ε + ∫ r in (0 : ℝ)..s, K * ‖x r - y r‖ := by
      have e : u s - q s = (∫ r in (0 : ℝ)..s, (f (x r) (v * r) - fb (x r)))
          + ∫ r in (0 : ℝ)..s, (fb (x r) - fb (y r)) := by
        rw [integral_sub (hii hFc s hs) (hii hxfc s hs),
          integral_sub (hii hxfc s hs) (hii hyfc s hs), hftc hu hFc s hs, hftc hq hyfc s hs, h0']
        abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add
        (norm_integral_oscillation_le hd hv hf hper hB hK hxc hx hw hs) ?_)
      refine norm_integral_le_of_norm_le hs.1 (Eventually.of_forall fun r _ => ?_) ?_
      · rw [← dist_eq_norm, ← dist_eq_norm]
        exact hfbK.dist_le_mul _ _
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hs.1]
        exact ((hxc.sub hyc).norm.const_smul (K : ℝ)).mono (Icc_subset_Icc le_rfl hs.2)
    have hi1 : IntervalIntegrable (fun r => ‖u r - q r‖) volume 0 s := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs.1]
      exact (huc.sub hqc).norm.mono (Icc_subset_Icc le_rfl hs.2)
    have hi2 : IntervalIntegrable (fun r => K * ‖x r - y r‖) volume 0 s := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs.1]
      exact (continuousOn_const.mul (hxc.sub hyc).norm).mono (Icc_subset_Icc le_rfl hs.2)
    have hsum : (∫ r in (0 : ℝ)..s, ‖u r - q r‖) + ∫ r in (0 : ℝ)..s, K * ‖x r - y r‖
        ≤ ∫ r in (0 : ℝ)..s, (1 + K) * U r := by
      rw [← integral_add hi1 hi2]
      refine integral_mono_on hs.1 (hi1.add hi2) ((hUc.const_mul _).intervalIntegrable _ _)
        fun r hr => ?_
      rw [hUeq r (hsub r hr)]
      have e : (1 + (K : ℝ)) * (‖x r - y r‖ + ‖u r - q r‖)
          = (‖u r - q r‖ + K * ‖x r - y r‖) + (‖x r - y r‖ + K * ‖u r - q r‖) := by
        ring
      rw [e]
      exact le_add_of_nonneg_right
        (add_nonneg (norm_nonneg _) (mul_nonneg K.2 (norm_nonneg _)))
    rw [hUeq s hs]
    linarith
  have hall : ∀ s, 0 ≤ s → U s ≤ ε + ∫ r in (0 : ℝ)..s, (1 + K) * U r := by
    intro s hs
    rcases le_or_gt s τ with h | h
    · exact hmain s ⟨hs, h⟩
    have e : U s = U τ := by
      simp only [hU, projIcc_of_right_le hτ h.le, projIcc_of_right_le hτ le_rfl]
    rw [e]
    refine (hmain τ ⟨hτ, le_rfl⟩).trans (add_le_add le_rfl ?_)
    exact integral_mono_interval le_rfl hτ h.le
      (Eventually.of_forall fun r => mul_nonneg (add_nonneg zero_le_one K.2) (hU0 r))
      ((hUc.const_mul _).intervalIntegrable _ _)
  have h := le_mul_exp_of_le_add_integral hUc (add_nonneg zero_le_one K.2) hall ht.1
  rw [hUeq t ht] at h
  have hε0 : 0 ≤ ε := by
    have h1 := norm_integral_oscillation_le hd hv hf hper hB hK hxc hx hw
      (t := 0) ⟨le_rfl, hτ⟩
    exact (norm_nonneg _).trans h1
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left ht.2 (add_nonneg zero_le_one K.2))) hε0)

end PhysicsMath.Mathematics
