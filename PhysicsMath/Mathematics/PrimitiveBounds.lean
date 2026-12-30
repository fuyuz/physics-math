module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A function with bounds on an interval and its primitive

A function `g` with `lo ≤ g ≤ hi` on an interval: bounds for `∫ g` and `∫ (t - c) g`, a path of
preimages of its primitive, and the limit of the mean of `g` between two points that tend to a
point of continuity.

## Main results
- `abs_integral_bounds`, `sq_integral_sub_mul_bounds`
- `exists_tendsto_preimage`
- `tendsto_integral_div_sub`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter
open scoped Topology

variable {g : ℝ → ℝ} {a b c x lo hi : ℝ}

theorem integral_bounds (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ t ∈ Icc a b, g t ∈ Icc lo hi) :
    lo * (b - a) ≤ ∫ t in a..b, g t ∧ ∫ t in a..b, g t ≤ hi * (b - a) := by
  have h1 := intervalIntegral.integral_mono_on hab intervalIntegrable_const hg
    fun t ht => (h t ht).1
  have h2 := intervalIntegral.integral_mono_on hab hg intervalIntegrable_const
    fun t ht => (h t ht).2
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1 h2
  exact ⟨h1, h2⟩

/-- Both orientations of the interval. -/
theorem abs_integral_bounds (hlo : 0 ≤ lo) (hg : IntervalIntegrable g volume a b)
    (h : ∀ t ∈ uIcc a b, g t ∈ Icc lo hi) :
    lo * |b - a| ≤ |∫ t in a..b, g t| ∧ |∫ t in a..b, g t| ≤ hi * |b - a| := by
  have key : ∀ a b : ℝ, a ≤ b → IntervalIntegrable g volume a b →
      (∀ t ∈ Icc a b, g t ∈ Icc lo hi) →
      lo * |b - a| ≤ |∫ t in a..b, g t| ∧ |∫ t in a..b, g t| ≤ hi * |b - a| := by
    intro a b hab hg h
    have h' := integral_bounds hab hg h
    rwa [abs_of_nonneg ((mul_nonneg hlo (sub_nonneg.2 hab)).trans h'.1),
      abs_of_nonneg (sub_nonneg.2 hab)]
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at h
    exact key a b hab hg h
  · rw [uIcc_of_ge hab] at h
    rw [intervalIntegral.integral_symm, abs_neg, abs_sub_comm]
    exact key b a hab hg.symm h

/-- `∫_c^x (t - c) g` lies between the values for the constants `lo` and `hi`. -/
theorem sq_integral_sub_mul_bounds (hg : IntervalIntegrable g volume c x)
    (h : ∀ t ∈ uIcc c x, g t ∈ Icc lo hi) :
    lo * (x - c) ^ 2 / 2 ≤ ∫ t in c..x, (t - c) * g t
      ∧ ∫ t in c..x, (t - c) * g t ≤ hi * (x - c) ^ 2 / 2 := by
  have line : ∀ (k a b : ℝ), ∫ t in a..b, k * (t - c) = k * ((b - c) ^ 2 - (a - c) ^ 2) / 2 := by
    intro k a b
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun t => t), integral_id]
    ring
  have hl : ∀ k a b : ℝ, IntervalIntegrable (fun t => k * (t - c)) volume a b := fun k a b =>
    (by fun_prop : Continuous fun t => k * (t - c)).intervalIntegrable a b
  have hi' : IntervalIntegrable (fun t => (t - c) * g t) volume c x :=
    hg.continuousOn_mul (by fun_prop)
  rcases le_total c x with hcx | hcx
  · rw [uIcc_of_le hcx] at h
    have h1 := intervalIntegral.integral_mono_on hcx (hl lo c x) hi' fun t ht => by
      rw [mul_comm lo]
      exact mul_le_mul_of_nonneg_left (h t ht).1 (sub_nonneg.2 ht.1)
    have h2 := intervalIntegral.integral_mono_on hcx hi' (hl hi c x) fun t ht => by
      rw [mul_comm hi]
      exact mul_le_mul_of_nonneg_left (h t ht).2 (sub_nonneg.2 ht.1)
    rw [line, sub_self, zero_pow two_ne_zero, sub_zero] at h1 h2
    exact ⟨h1, h2⟩
  · rw [uIcc_of_ge hcx] at h
    have h1 := intervalIntegral.integral_mono_on hcx hi'.symm (hl lo x c) fun t ht => by
      rw [mul_comm lo]
      exact mul_le_mul_of_nonpos_left (h t ht).1 (sub_nonpos.2 ht.2)
    have h2 := intervalIntegral.integral_mono_on hcx (hl hi x c) hi'.symm fun t ht => by
      rw [mul_comm hi]
      exact mul_le_mul_of_nonpos_left (h t ht).2 (sub_nonpos.2 ht.2)
    rw [line, sub_self, zero_pow two_ne_zero, zero_sub, mul_neg, neg_div] at h1 h2
    rw [intervalIntegral.integral_symm]
    exact ⟨le_neg_of_le_neg h1, neg_le_of_neg_le h2⟩

/-- A continuous function whose increments on `[l, u]` are at least `lo > 0` times the step has
a path of preimages through every interior point `x`, with `S (y d) = S x + s d`. -/
theorem exists_tendsto_preimage {S : ℝ → ℝ} {l u s : ℝ} (hS : Continuous S) (hlo : 0 < lo)
    (hinc : ∀ a ∈ Icc l u, ∀ b ∈ Icc l u, a ≤ b → lo * (b - a) ≤ S b - S a)
    (hx : x ∈ Ioo l u) (hs : |s| = 1) :
    ∃ y : ℝ → ℝ, Tendsto y (𝓝 0) (𝓝 x) ∧
      ∀ᶠ d in 𝓝 0, y d ∈ Icc l u ∧ S (y d) - S x = s * d := by
  have hx' := Ioo_subset_Icc_self hx
  have hlu : l ≤ u := hx'.1.trans hx'.2
  have hmono : StrictMonoOn S (Icc l u) := fun a ha b hb hab =>
    sub_pos.1 ((mul_pos hlo (sub_pos.2 hab)).trans_le (hinc a ha b hb hab.le))
  have hrange : ∀ᶠ d in 𝓝 (0 : ℝ), S x + s * d ∈ Icc (S l) (S u) := by
    have h : Continuous fun d : ℝ => S x + s * d := by fun_prop
    exact h.continuousAt.eventually (Icc_mem_nhds
      (by simpa using hmono (left_mem_Icc.2 hlu) hx' hx.1)
      (by simpa using hmono hx' (right_mem_Icc.2 hlu) hx.2))
  have hex : ∀ d : ℝ, ∃ y : ℝ, S x + s * d ∈ Icc (S l) (S u) →
      y ∈ Icc l u ∧ S y = S x + s * d := by
    intro d
    by_cases h : S x + s * d ∈ Icc (S l) (S u)
    · obtain ⟨y, hy, e⟩ := intermediate_value_Icc hlu hS.continuousOn h
      exact ⟨y, fun _ => ⟨hy, e⟩⟩
    · exact ⟨x, fun h' => absurd h' h⟩
  choose y hy using hex
  have hev : ∀ᶠ d in 𝓝 0, y d ∈ Icc l u ∧ S (y d) - S x = s * d :=
    hrange.mono fun d hd => ⟨(hy d hd).1, by rw [(hy d hd).2, add_sub_cancel_left]⟩
  refine ⟨y, tendsto_iff_dist_tendsto_zero.2 ?_, hev⟩
  have hb0 : Tendsto (fun d : ℝ => |d| / lo) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun d : ℝ => |d| / lo := by fun_prop
    simpa using h.tendsto 0
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (hev.mono fun d hd => ?_) hb0
  have key : lo * |y d - x| ≤ |S (y d) - S x| := by
    rcases le_total x (y d) with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact (hinc x hx' _ hd.1 h).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm (S (y d))]
      exact (hinc _ hd.1 x hx' h).trans (le_abs_self _)
  rw [Real.dist_eq, le_div_iff₀ hlo, mul_comm]
  rwa [hd.2, abs_mul, hs, one_mul] at key

/-- The mean of `g` between two points that tend to a point of continuity. -/
theorem tendsto_integral_div_sub {α : Type*} {l : Filter α} {u v : α → ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) (hc : ContinuousAt g c)
    (hu : Tendsto u l (𝓝 c)) (hv : Tendsto v l (𝓝 c)) :
    Tendsto (fun a => if u a = v a then g c else (∫ t in (v a)..(u a), g t) / (u a - v a)) l
      (𝓝 (g c)) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨r, hr, near⟩ := Metric.continuousAt_iff.1 hc (η / 2) (half_pos hη)
  filter_upwards [Metric.tendsto_nhds.1 hu r hr, Metric.tendsto_nhds.1 hv r hr] with a ha hb
  split_ifs with h
  · rwa [dist_self]
  have bound : ‖∫ t in (v a)..(u a), (g t - g c)‖ ≤ η / 2 * |u a - v a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have hmem : t ∈ Metric.ball c r :=
      (convex_ball c r).ordConnected.uIcc_subset hb ha (uIoc_subset_uIcc ht)
    rw [← dist_eq_norm]
    exact (near hmem).le
  rw [intervalIntegral.integral_sub (hg _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at bound
  have h0 : u a - v a ≠ 0 := sub_ne_zero.2 h
  have hd0 : 0 < |u a - v a| := abs_pos.2 h0
  have e : (∫ t in (v a)..(u a), g t) / (u a - v a) - g c
      = ((∫ t in (v a)..(u a), g t) - (u a - v a) * g c) / (u a - v a) := by
    rw [eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0, mul_comm]
  rw [Real.dist_eq, e, abs_div, div_lt_iff₀ hd0]
  exact bound.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hη) hd0)

end PhysicsMath.Mathematics
