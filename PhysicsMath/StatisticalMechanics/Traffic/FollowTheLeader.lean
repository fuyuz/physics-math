module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.Order.Rearrangement
public import PhysicsMath.StatisticalMechanics.Traffic.OptimalVelocity

/-!
# Drivers without inertia

On a ring of length `N h` every driver takes at once the speed `V` that belongs to the distance to
the car in front, `x_n' = V(x_{n+1} - x_n)`, where `V` increases with the distance. Then the sum
`∑ φ(gap)` does not increase for any convex `φ`. So the smallest gap never decreases and the
largest never increases: there are no collisions. If `V` is strictly increasing, all gaps tend to
`h`: uniform flow is globally stable, in contrast to drivers with inertia
(`OptimalVelocity.lean`).

## Physical assumptions
The equations of motion above; `V` is a property of the drivers.

## Main definitions
- `IsFollowing V h x`: a solution of the equations of motion

## Main results
- `IsFollowing.antitoneOn_sum`: **`∑ φ(gap)` does not increase** for convex `φ`
- `IsFollowing.le_gap`, `IsFollowing.gap_le`: **no collisions**
- `IsFollowing.tendsto_gap`: **all gaps tend to `h`**

## Not covered
The existence of solutions for general initial positions (uniform flow is one); reaction times;
several lanes.
-/

@[expose] public section

open Finset Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Traffic

variable {N : ℕ} [NeZero N] {h m M : ℝ} {V φ φ' : ℝ → ℝ} {x : ℝ → ZMod N → ℝ}

/-- **The equations of drivers without inertia** on a ring of length `N h`, for the times `t ≥ 0`:
`x_n' = V(gap_n)`. -/
def IsFollowing (V : ℝ → ℝ) (h : ℝ) (x : ℝ → ZMod N → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ n, HasDerivWithinAt (fun s => x s n) (V (ringGap h (x t) n)) (Ici 0) t

/-- Uniform flow is a solution. -/
theorem isFollowing_uniformFlow (V : ℝ → ℝ) (h : ℝ) :
    IsFollowing (N := N) V h fun t => (uniformFlow V h t).1 := fun t _ n => by
  simp only [ringGap_uniformFlow]
  exact (by simpa [uniformFlow] using
    ((hasDerivAt_id' t).const_mul (V h)).const_add ((n.val : ℝ) * h) :
      HasDerivAt (fun s => (uniformFlow (N := N) V h s).1 n) (V h) t).hasDerivWithinAt

/-- The gaps add up to the length of the ring. -/
theorem sum_ringGap (h : ℝ) (y : ZMod N → ℝ) : ∑ n, ringGap h y n = N * h := by
  have e : ∑ n, y (n + 1) = ∑ n, y n := Equiv.sum_comp (Equiv.addRight 1) y
  have e' : (∑ n : ZMod N, if n + 1 = 0 then (N : ℝ) * h else 0) = N * h := by
    simp [add_eq_zero_iff_eq_neg]
  simp only [ringGap, sum_add_distrib, sum_sub_distrib, e, e', sub_self, zero_add]

omit [NeZero N] in
/-- A gap changes with the difference of the speeds of the two cars. -/
theorem IsFollowing.hasDerivWithinAt_gap (hx : IsFollowing V h x) {t : ℝ} (ht : 0 ≤ t)
    (n : ZMod N) :
    HasDerivWithinAt (fun s => ringGap h (x s) n)
      (V (ringGap h (x t) (n + 1)) - V (ringGap h (x t) n)) (Ici 0) t :=
  ((hx t ht (n + 1)).sub (hx t ht n)).add_const _

theorem IsFollowing.hasDerivWithinAt_sum (hx : IsFollowing V h x) (hφ : ∀ y, HasDerivAt φ (φ' y) y)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∑ n, φ (ringGap h (x s) n))
      (∑ n, φ' (ringGap h (x t) n)
        * (V (ringGap h (x t) (n + 1)) - V (ringGap h (x t) n))) (Ici 0) t :=
  HasDerivWithinAt.fun_sum fun n _ =>
    (hφ _).comp_hasDerivWithinAt t (hx.hasDerivWithinAt_gap ht n)

/-- The rearrangement inequality: the speeds are ordered like the gaps, so matching each value of
`φ'` with the speed of the car in front gives at most the sum for the own speed. -/
private theorem sum_mul_shift_le {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (y : ZMod N → ℝ) : ∑ n, f (y n) * (g (y (n + 1)) - g (y n)) ≤ 0 := by
  have hv : Monovary (fun n => f (y n)) (fun n => g (y n)) := fun i j hij =>
    hf (hg.reflect_lt hij).le
  have := hv.sum_smul_comp_perm_le_sum_smul (σ := Equiv.addRight (1 : ZMod N))
  simp only [smul_eq_mul, Equiv.coe_addRight] at this
  simp only [mul_sub, sum_sub_distrib]
  linarith

/-- **For every convex `φ` the sum `∑ φ(gap)` does not increase.** -/
theorem IsFollowing.antitoneOn_sum (hx : IsFollowing V h x) (hV : Monotone V)
    (hφ : ∀ y, HasDerivAt φ (φ' y) y) (hφ' : Monotone φ') :
    AntitoneOn (fun t => ∑ n, φ (ringGap h (x t) n)) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (hx.hasDerivWithinAt_sum hφ ht).continuousWithinAt)
    (fun t ht => ?_) fun t _ => sum_mul_shift_le hφ' hV (ringGap h (x t))
  rw [interior_Ici] at ht ⊢
  exact (hx.hasDerivWithinAt_sum hφ (le_of_lt ht)).mono Ioi_subset_Ici_self

private theorem hasDerivAt_sq_max (y : ℝ) :
    HasDerivAt (fun y => max y 0 ^ 2) (2 * max y 0) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [max_eq_right hy.le, mul_zero]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy] with z hz
    rw [max_eq_right (le_of_lt hz), zero_pow two_ne_zero]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_zero, sub_zero, zero_pow two_ne_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun z : ℝ => z ^ 2) ?_
      (Asymptotics.isLittleO_pow_id one_lt_two)
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
    rw [one_mul, norm_pow, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self z) (abs_nonneg z)
  · rw [max_eq_left hy.le]
    refine (((hasDerivAt_id' y).fun_pow 2).congr_deriv
      (by push_cast; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz
    rw [max_eq_left (le_of_lt hz)]

/-- A convex function that penalizes the values below `m` cannot become positive. -/
private theorem IsFollowing.forall_nonpos (hx : IsFollowing V h x) (hV : Monotone V) (c : ℝ)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (h0 : ∀ n, σ * (ringGap h (x 0) n - c) ≤ 0) {t : ℝ} (ht : 0 ≤ t)
    (n : ZMod N) : σ * (ringGap h (x t) n - c) ≤ 0 := by
  have hφ : ∀ y, HasDerivAt (fun y => max (σ * (y - c)) 0 ^ 2)
      (2 * max (σ * (y - c)) 0 * σ) y := fun y => by
    have hl : HasDerivAt (fun y => σ * (y - c)) σ y := by
      simpa using ((hasDerivAt_id' y).sub_const c).const_mul σ
    exact (hasDerivAt_sq_max (σ * (y - c))).comp y hl
  have hmono : Monotone fun y => 2 * max (σ * (y - c)) 0 * σ := fun a b hab => by
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · simp only [one_mul, mul_one]
      gcongr
    · simp only [mul_neg, mul_one, neg_mul, one_mul, neg_sub]
      exact neg_le_neg (by gcongr)
  have hanti := hx.antitoneOn_sum hV hφ hmono self_mem_Ici ht ht
  have hzero : ∑ n, max (σ * (ringGap h (x 0) n - c)) 0 ^ 2 = 0 :=
    sum_eq_zero fun n _ => by rw [max_eq_right (h0 n), zero_pow two_ne_zero]
  simp only [hzero] at hanti
  have hterm := (sum_eq_zero_iff_of_nonneg fun n _ => sq_nonneg _).1
    (le_antisymm hanti (sum_nonneg fun n _ => sq_nonneg _)) n (mem_univ n)
  exact (le_max_left _ 0).trans (pow_eq_zero_iff two_ne_zero |>.1 hterm).le

/-- **The smallest gap never decreases**: there are no collisions. -/
theorem IsFollowing.le_gap (hx : IsFollowing V h x) (hV : Monotone V)
    (h0 : ∀ n, m ≤ ringGap h (x 0) n) {t : ℝ} (ht : 0 ≤ t) (n : ZMod N) :
    m ≤ ringGap h (x t) n := by
  have := hx.forall_nonpos hV m (-1) (by norm_num) (fun n => by linarith [h0 n]) ht n
  linarith

/-- **The largest gap never increases.** -/
theorem IsFollowing.gap_le (hx : IsFollowing V h x) (hV : Monotone V)
    (h0 : ∀ n, ringGap h (x 0) n ≤ M) {t : ℝ} (ht : 0 ≤ t) (n : ZMod N) :
    ringGap h (x t) n ≤ M := by
  have := hx.forall_nonpos hV M 1 (one_pow 2) (fun n => by linarith [h0 n]) ht n
  linarith

/-! ### Relaxation to uniform flow -/

/-- The rate at which `∑ (gap - h)² / 2` decreases. -/
private def dissipation (V : ℝ → ℝ) (y : ZMod N → ℝ) : ℝ := ∑ n, y n * (V (y n) - V (y (n + 1)))

/-- For a strictly increasing speed the dissipation vanishes only if all gaps are equal. -/
private theorem dissipation_pos (hV : StrictMono V) (hVc : Continuous V) {y : ZMod N → ℝ}
    (hy : ∃ n, y n ≠ y (n + 1)) : 0 < dissipation V y := by
  -- `W` is a primitive of `V`, strictly convex
  set W : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, V s with hW
  have hd : ∀ u, HasDerivAt W (V u) u := fun u => (hVc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hderiv : deriv W = V := funext fun u => (hd u).deriv
  have hconv : StrictConvexOn ℝ univ W :=
    StrictMono.strictConvexOn_univ_of_deriv
      (continuous_iff_continuousAt.2 fun u => (hd u).continuousAt) (hderiv ▸ hV)
  have tangent : ∀ a b, a ≠ b → V a * (b - a) < W b - W a := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have := hconv.convexOn.le_slope_of_hasDerivAt (mem_univ a) (mem_univ b) hlt (hd a)
      have h' := (hconv.lt_slope_of_hasDerivAt (mem_univ a) (mem_univ b) hlt (hd a))
      rwa [slope_def_field, lt_div_iff₀ (sub_pos.2 hlt)] at h'
    · have h' := hconv.slope_lt_of_hasDerivAt (mem_univ b) (mem_univ a) hlt (hd a)
      rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hlt)] at h'
      linarith
  have le : ∀ a b, V a * (b - a) ≤ W b - W a := fun a b => by
    rcases eq_or_ne a b with rfl | hab
    · simp
    · exact (tangent a b hab).le
  obtain ⟨k, hk⟩ := hy
  have hsum : ∑ n, V (y (n + 1)) * (y n - y (n + 1)) < ∑ n, (W (y n) - W (y (n + 1))) :=
    sum_lt_sum (fun n _ => le _ _) ⟨k, mem_univ k, tangent _ _ hk.symm⟩
  have e : ∀ f : ZMod N → ℝ, ∑ n, f (n + 1) = ∑ n, f n := fun f =>
    Equiv.sum_comp (Equiv.addRight 1) f
  rw [sum_sub_distrib, e fun n => W (y n), sub_self] at hsum
  simp only [mul_sub, sum_sub_distrib] at hsum
  rw [e fun n => V (y n) * y n] at hsum
  have hD : dissipation V y = ∑ n, V (y n) * y n - ∑ n, V (y (n + 1)) * y n := by
    rw [dissipation, ← sum_sub_distrib]
    exact sum_congr rfl fun n _ => by ring
  linarith

/-- On a ring equal neighbouring values are all equal. -/
private theorem eq_of_forall_eq_succ {y : ZMod N → ℝ} (hy : ∀ n, y n = y (n + 1)) (n : ZMod N) :
    y n = y 0 := by
  have h : ∀ k : ℕ, y (k : ZMod N) = y 0 := fun k => by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_add, Nat.cast_one, ← hy, ih]
  simpa using h n.val

/-- The gaps in a box with the right sum and a given distance from uniform flow have a smallest
dissipation, which is positive. -/
private theorem exists_le_dissipation (hV : StrictMono V) (hVc : Continuous V) {ε : ℝ}
    (hε : 0 < ε) (m M h : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ y : ZMod N → ℝ, (∀ n, y n ∈ Icc m M) → ∑ n, y n = N * h →
      ε ≤ ∑ n, (y n - h) ^ 2 → δ ≤ dissipation V y := by
  set K : Set (ZMod N → ℝ) := Set.pi univ (fun _ => Icc m M) ∩ {y | ∑ n, y n = N * h}
    ∩ {y | ε ≤ ∑ n, (y n - h) ^ 2} with hK
  have hKc : IsCompact K := ((isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) continuous_const)).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hDc : Continuous (dissipation (N := N) V) := by
    unfold dissipation
    fun_prop
  have hpos : ∀ y ∈ K, 0 < dissipation V y := by
    rintro y ⟨⟨-, hs⟩, hv⟩
    refine dissipation_pos hV hVc (by_contra fun hc => ?_)
    have hc' : ∀ n, y n = y (n + 1) := fun n => not_not.1 fun hn => hc ⟨n, hn⟩
    have hall := eq_of_forall_eq_succ hc'
    rw [mem_ofPred_eq, sum_congr rfl fun n _ => hall n, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul] at hs
    have h0 : y 0 = h := mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne N)) hs
    rw [mem_ofPred_eq, sum_eq_zero fun n _ => by rw [hall n, h0, sub_self, zero_pow two_ne_zero]]
      at hv
    exact hv.not_gt hε
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun y h1 h2 h3 => ?_⟩
    have : y ∈ K := ⟨⟨fun n _ => h1 n, h2⟩, h3⟩
    simp [he] at this
  · obtain ⟨z, hz, hmin⟩ := hKc.exists_isMinOn hne hDc.continuousOn
    exact ⟨_, hpos z hz, fun y h1 h2 h3 => hmin ⟨⟨fun n _ => h1 n, h2⟩, h3⟩⟩

/-- **All gaps tend to `h`**: uniform flow is globally stable. -/
theorem IsFollowing.tendsto_gap (hx : IsFollowing V h x) (hV : StrictMono V) (hVc : Continuous V)
    (n : ZMod N) : Tendsto (fun t => ringGap h (x t) n) atTop (𝓝 h) := by
  set E : ℝ → ℝ := fun t => ∑ n, (ringGap h (x t) n - h) ^ 2 with hE
  have hsq : ∀ y, HasDerivAt (fun y => (y - h) ^ 2) (2 * (y - h)) y := fun y => by
    simpa using ((hasDerivAt_id' y).sub_const h).fun_pow 2
  have hmono : Monotone fun y => 2 * (y - h) := fun a b hab => by
    simp only
    linarith
  have hanti : AntitoneOn E (Ici 0) := hx.antitoneOn_sum hV.monotone hsq hmono
  have hEd : ∀ t, 0 ≤ t → HasDerivWithinAt E (-2 * dissipation V (ringGap h (x t))) (Ici 0) t := by
    intro t ht
    refine (hx.hasDerivWithinAt_sum hsq ht).congr_deriv ?_
    have e : ∑ n, V (ringGap h (x t) (n + 1)) = ∑ n, V (ringGap h (x t) n) :=
      Equiv.sum_comp (Equiv.addRight 1) fun n => V (ringGap h (x t) n)
    have split : ∀ n, 2 * (ringGap h (x t) n - h)
          * (V (ringGap h (x t) (n + 1)) - V (ringGap h (x t) n))
        = -2 * (ringGap h (x t) n * (V (ringGap h (x t) n) - V (ringGap h (x t) (n + 1))))
          - 2 * h * V (ringGap h (x t) (n + 1)) + 2 * h * V (ringGap h (x t) n) := fun n => by
      ring
    rw [dissipation, sum_congr rfl fun n _ => split n, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, e]
    ring
  -- `E` becomes arbitrarily small
  have small : ∀ ε, 0 < ε → ∃ t, 0 ≤ t ∧ E t < ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := (Set.finite_range (ringGap h (x 0))).bddBelow
    obtain ⟨M, hM⟩ := (Set.finite_range (ringGap h (x 0))).bddAbove
    obtain ⟨δ, hδ, hmin⟩ := exists_le_dissipation (N := N) hV hVc hε m M h
    by_contra hc
    push Not at hc
    have hbound : AntitoneOn (fun t => E t + 2 * δ * t) (Ici 0) := by
      have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => E t + 2 * δ * t)
          (-2 * dissipation V (ringGap h (x t)) + 2 * δ) (Ici 0) t := fun t ht => by
        simpa using (hEd t ht).fun_add ((hasDerivWithinAt_id t _).const_mul (2 * δ))
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (f' := fun t => -2 * dissipation V (ringGap h (x t)) + 2 * δ)
        (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Ici] at ht ⊢
        exact (hd t (le_of_lt ht)).mono Ioi_subset_Ici_self
      · rw [interior_Ici] at ht
        have h0 : 0 ≤ t := le_of_lt ht
        have := hmin (ringGap h (x t)) (fun n =>
          ⟨hx.le_gap hV.monotone (fun k => hm ⟨k, rfl⟩) h0 n,
            hx.gap_le hV.monotone (fun k => hM ⟨k, rfl⟩) h0 n⟩) (sum_ringGap _ _) (hc t h0)
        linarith
    set T := E 0 / (2 * δ) + 1 with hT
    have hE0 : 0 ≤ E 0 := sum_nonneg fun n _ => sq_nonneg _
    have hT0 : 0 ≤ T := by positivity
    have h1 : E T + 2 * δ * T ≤ E 0 + 2 * δ * 0 := hbound self_mem_Ici hT0 hT0
    have h2 : 2 * δ * T = E 0 + 2 * δ := by
      rw [hT]
      field_simp
    have h3 : 0 ≤ E T := sum_nonneg fun n _ => sq_nonneg _
    linarith
  have hlim : Tendsto E atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨s, hs, hEs⟩ := small ε hε
    refine ⟨s, fun t ht => ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg (sum_nonneg fun n _ => sq_nonneg _)]
    exact (hanti hs (hs.trans ht) ht).trans_lt hEs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun t => norm_nonneg _) (g := fun t => √(E t)) (fun t => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (single_le_sum (f := fun n => (ringGap h (x t) n - h) ^ 2)
      (fun n _ => sq_nonneg _) (mem_univ n))
  · simpa using hlim.sqrt

end PhysicsMath.StatisticalMechanics.Traffic
