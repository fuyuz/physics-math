module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The functions of the cycloid

On `(0, 2π)` both `φ - sin φ` and the ratio `(φ - sin φ)/(1 - cos φ)` increase strictly. Their
inverses `cycloidAngle` and `cycloidParam`, with derivatives. Pure analysis; no physical assumption
is used.

## Main results
- `sin_sub_mul_cos_pos`: `sin z - z cos z > 0` on `(0, π)`
- `cycloidParam_spec`, `differentiableAt_cycloidParam`
- `cycloidAngle_spec`, `hasDerivAt_cycloidAngle`, `continuousOn_cycloidAngle`
- `sq_le_cycloid`: `φ² ≤ 10 (φ - sin φ + 1 - cos φ)`
-/

@[expose] public section

open Real Set Filter Topology Function

namespace PhysicsMath.Mathematics

theorem sin_sub_mul_cos_pos {z : ℝ} (hz : z ∈ Ioo 0 π) : 0 < sin z - z * cos z := by
  have hd : ∀ x, HasDerivAt (fun z => sin z - z * cos z) (x * sin x) x := fun x =>
    ((hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x))).congr_deriv (by ring)
  have := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) π)
    (f := fun z => sin z - z * cos z) (by fun_prop) (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      exact mul_pos hx.1 (sin_pos_of_mem_Ioo hx))
  simpa using this (left_mem_Icc.2 pi_pos.le) (Ioo_subset_Icc_self hz) hz.1

theorem one_sub_cos_pos {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * π)) : 0 < 1 - cos φ := by
  refine sub_pos.2 ((cos_le_one φ).lt_of_ne fun h => ?_)
  rw [cos_eq_one_iff_of_lt_of_lt (by linarith [hφ.1, pi_pos]) hφ.2] at h
  exact hφ.1.ne' h

theorem strictMonoOn_sub_sin : StrictMonoOn (fun φ => φ - sin φ) (Icc 0 (2 * π)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [((hasDerivAt_id' x).fun_sub (hasDerivAt_sin x)).deriv]
  exact one_sub_cos_pos hx

theorem sub_sin_pos {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * π)) : 0 < φ - sin φ := by
  have := strictMonoOn_sub_sin (left_mem_Icc.2 two_pi_pos.le) (Ioo_subset_Icc_self hφ) hφ.1
  simpa using this

/-- The ratio `x/y = (φ - sin φ)/(1 - cos φ)` of the coordinates of a cycloid. -/
noncomputable def cycloidRatio (φ : ℝ) : ℝ := (φ - sin φ) / (1 - cos φ)

private theorem hasDerivAt_cycloidRatio {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * π)) :
    HasDerivAt cycloidRatio
      (((1 - cos φ) * (1 - cos φ) - (φ - sin φ) * sin φ) / (1 - cos φ) ^ 2) φ := by
  have h := ((hasDerivAt_id' φ).fun_sub (hasDerivAt_sin φ)).fun_div
    ((hasDerivAt_cos φ).const_sub 1) (one_sub_cos_pos hφ).ne'
  rwa [neg_neg] at h

private theorem cycloidRatio_deriv_pos {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * π)) :
    0 < ((1 - cos φ) * (1 - cos φ) - (φ - sin φ) * sin φ) / (1 - cos φ) ^ 2 := by
  refine div_pos ?_ (pow_pos (one_sub_cos_pos hφ) 2)
  have hz : φ / 2 ∈ Ioo 0 π := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have c : cos φ = 1 - 2 * sin (φ / 2) ^ 2 := by
    rw [show cos φ = cos (2 * (φ / 2)) by ring_nf, cos_two_mul, cos_sq']
    ring
  have s : sin φ = 2 * sin (φ / 2) * cos (φ / 2) := by
    rw [← sin_two_mul]
    ring_nf
  have e : (1 - cos φ) * (1 - cos φ) - (φ - sin φ) * sin φ
      = 4 * sin (φ / 2) * (sin (φ / 2) - φ / 2 * cos (φ / 2)) := by
    rw [c, s]
    linear_combination 4 * sin (φ / 2) ^ 2 * sin_sq_add_cos_sq (φ / 2)
  rw [e]
  exact mul_pos (mul_pos four_pos (sin_pos_of_mem_Ioo hz)) (sin_sub_mul_cos_pos hz)

private theorem strictMonoOn_cycloidRatio : StrictMonoOn cycloidRatio (Ioo 0 (2 * π)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (hasDerivAt_cycloidRatio hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_cycloidRatio hx).deriv]
  exact cycloidRatio_deriv_pos hx

private theorem surjOn_cycloidRatio : SurjOn cycloidRatio (Ioo 0 (2 * π)) (Ioi 0) := by
  intro m (hm : 0 < m)
  set a := min 1 m with ha
  have ha0 : 0 < a := lt_min one_pos hm
  have ha1 : a ≤ 1 := min_le_left _ _
  have ham : a ≤ m := min_le_right _ _
  have hπ := pi_gt_three
  set g : ℝ → ℝ := fun φ => φ - sin φ - m * (1 - cos φ) with hg
  have h1 : g a < 0 := by
    have s := sin_gt_sub_cube ha0
    have c := cos_le_one_sub_mul_cos_sq (x := a) (by rw [abs_of_pos ha0]; linarith)
    have hp : (1 : ℝ) / 6 < 2 / π ^ 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [pi_lt_d2, pi_pos]
    have h3 : a ^ 3 / 6 ≤ m * (1 / 6) * a ^ 2 := by
      have := mul_le_mul_of_nonneg_right ham (sq_nonneg a)
      linear_combination this / 6
    have h4 : m * (1 / 6) * a ^ 2 < m * (2 / π ^ 2) * a ^ 2 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hp hm) (pow_pos ha0 2)
    have h5 : m * (2 / π ^ 2 * a ^ 2) ≤ m * (1 - cos a) :=
      mul_le_mul_of_nonneg_left (by linarith) hm.le
    rw [← mul_assoc] at h5
    simp only [hg]
    linarith
  have h2 : 0 < g (2 * π) := by simp [hg, pi_pos]
  have hle : a ≤ 2 * π := by linarith
  obtain ⟨φ, hφ, h0⟩ := intermediate_value_Ioo hle
    (by fun_prop : Continuous g).continuousOn ⟨h1, h2⟩
  have hφ' : φ ∈ Ioo 0 (2 * π) := ⟨ha0.trans hφ.1, hφ.2⟩
  refine ⟨φ, hφ', ?_⟩
  rw [cycloidRatio, div_eq_iff (one_sub_cos_pos hφ').ne']
  exact sub_eq_zero.1 h0

/-- The parameter of the cycloid through a point with `x/y = m`. -/
noncomputable def cycloidParam (m : ℝ) : ℝ := invFunOn cycloidRatio (Ioo 0 (2 * π)) m

theorem cycloidParam_spec {m : ℝ} (hm : 0 < m) :
    cycloidParam m ∈ Ioo 0 (2 * π) ∧ cycloidRatio (cycloidParam m) = m :=
  ⟨invFunOn_mem (surjOn_cycloidRatio hm), invFunOn_eq (surjOn_cycloidRatio hm)⟩

theorem cycloidParam_cycloidRatio {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * π)) :
    cycloidParam (cycloidRatio φ) = φ :=
  strictMonoOn_cycloidRatio.injOn.leftInvOn_invFunOn hφ

theorem differentiableAt_cycloidParam {m : ℝ} (hm : 0 < m) :
    DifferentiableAt ℝ cycloidParam m := by
  have hmono : StrictMonoOn cycloidParam (Ioi 0) := fun a ha b hb hab => by
    rw [← strictMonoOn_cycloidRatio.lt_iff_lt (cycloidParam_spec ha).1 (cycloidParam_spec hb).1,
      (cycloidParam_spec ha).2, (cycloidParam_spec hb).2]
    exact hab
  have himg : Ioo 0 (2 * π) ⊆ cycloidParam '' Ioi 0 := fun φ hφ =>
    ⟨cycloidRatio φ, div_pos (sub_sin_pos hφ) (one_sub_cos_pos hφ), cycloidParam_cycloidRatio hφ⟩
  have hc : ContinuousAt cycloidParam m :=
    hmono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hm)
      (mem_of_superset (isOpen_Ioo.mem_nhds (cycloidParam_spec hm).1) himg)
  have h := HasDerivAt.of_local_left_inverse hc
    (hasDerivAt_cycloidRatio (cycloidParam_spec hm).1)
    (cycloidRatio_deriv_pos (cycloidParam_spec hm).1).ne'
    (mem_of_superset (Ioi_mem_nhds hm) fun y hy => (cycloidParam_spec hy).2)
  exact h.differentiableAt

private theorem surjOn_sub_sin : SurjOn (fun φ => φ - sin φ) (Icc 0 (2 * π)) (Icc 0 (2 * π)) := by
  have := intermediate_value_Icc (f := fun φ => φ - sin φ) two_pi_pos.le (by fun_prop)
  simpa [SurjOn] using this

/-- The angle `φ ∈ [0, 2π]` with `φ - sin φ = s`. -/
noncomputable def cycloidAngle (s : ℝ) : ℝ := invFunOn (fun φ => φ - sin φ) (Icc 0 (2 * π)) s

theorem cycloidAngle_spec {s : ℝ} (hs : s ∈ Icc 0 (2 * π)) :
    cycloidAngle s ∈ Icc 0 (2 * π) ∧ cycloidAngle s - sin (cycloidAngle s) = s :=
  ⟨invFunOn_mem (surjOn_sub_sin hs), invFunOn_eq (f := fun φ => φ - sin φ) (surjOn_sub_sin hs)⟩

theorem cycloidAngle_sub_sin {φ : ℝ} (hφ : φ ∈ Icc 0 (2 * π)) : cycloidAngle (φ - sin φ) = φ :=
  strictMonoOn_sub_sin.injOn.leftInvOn_invFunOn hφ

private theorem strictMonoOn_cycloidAngle : StrictMonoOn cycloidAngle (Icc 0 (2 * π)) :=
  fun a ha b hb hab => by
    rw [← strictMonoOn_sub_sin.lt_iff_lt (cycloidAngle_spec ha).1 (cycloidAngle_spec hb).1,
      (cycloidAngle_spec ha).2, (cycloidAngle_spec hb).2]
    exact hab

theorem continuousOn_cycloidAngle : ContinuousOn cycloidAngle (Icc 0 (2 * π)) := by
  have h : Continuous fun s : Icc (0 : ℝ) (2 * π) =>
      (⟨cycloidAngle s, (cycloidAngle_spec s.2).1⟩ : Icc (0 : ℝ) (2 * π)) := by
    refine Monotone.continuous_of_surjective (fun a b hab => ?_) fun φ => ?_
    · exact strictMonoOn_cycloidAngle.monotoneOn a.2 b.2 hab
    · have hm : (φ : ℝ) - sin φ ∈ Icc 0 (2 * π) := by
        have m := strictMonoOn_sub_sin.monotoneOn
        have h1 := m (left_mem_Icc.2 two_pi_pos.le) φ.2 φ.2.1
        have h2 := m φ.2 (right_mem_Icc.2 two_pi_pos.le) φ.2.2
        simp only [sin_zero, sub_zero, sin_two_pi] at h1 h2
        exact ⟨h1, h2⟩
      exact ⟨⟨_, hm⟩, Subtype.ext (cycloidAngle_sub_sin φ.2)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp h

theorem cycloidAngle_mem_Ioo {s : ℝ} (hs : s ∈ Ioo 0 (2 * π)) :
    cycloidAngle s ∈ Ioo 0 (2 * π) := by
  obtain ⟨h1, h2⟩ := cycloidAngle_spec (Ioo_subset_Icc_self hs)
  refine ⟨h1.1.lt_of_ne fun h => ?_, h1.2.lt_of_ne fun h => ?_⟩
  · rw [← h, sin_zero, sub_zero] at h2
    exact hs.1.ne h2
  · rw [h, sin_two_pi, sub_zero] at h2
    exact hs.2.ne' h2

theorem hasDerivAt_cycloidAngle {s : ℝ} (hs : s ∈ Ioo 0 (2 * π)) :
    HasDerivAt cycloidAngle (1 - cos (cycloidAngle s))⁻¹ s := by
  have hn : Icc 0 (2 * π) ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  refine HasDerivAt.of_local_left_inverse (continuousOn_cycloidAngle.continuousAt hn)
    ((hasDerivAt_id' _).fun_sub (hasDerivAt_sin _))
    (one_sub_cos_pos (cycloidAngle_mem_Ioo hs)).ne' ?_
  exact mem_of_superset hn fun y hy => (cycloidAngle_spec hy).2

theorem sq_le_cycloid {φ : ℝ} (hφ : φ ∈ Icc 0 (2 * π)) :
    φ ^ 2 ≤ 10 * (φ - sin φ + (1 - cos φ)) := by
  have hπ := pi_lt_d2
  have h3 := pi_gt_three
  rcases le_total φ π with h | h
  · have c := cos_le_one_sub_mul_cos_sq (x := φ) (by rwa [abs_of_nonneg hφ.1])
    have s := sin_le hφ.1
    have hp : (1 : ℝ) / 10 ≤ 2 / π ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [pi_pos]
    have := mul_le_mul_of_nonneg_right hp (sq_nonneg φ)
    linarith
  · have s : sin φ ≤ 0 := by
      have := sin_nonneg_of_nonneg_of_le_pi (x := φ - π) (by linarith) (by linarith [hφ.2])
      rw [sin_sub_pi] at this
      linarith
    have c := cos_le_one φ
    have : φ ^ 2 ≤ 10 * φ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith [hφ.2]) hφ.1
    linarith

end PhysicsMath.Mathematics
