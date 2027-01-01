module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.ODE.Gronwall
public import PhysicsMath.CondensedMatter.ChargeDensityWaves.PinnedPhases
public import PhysicsMath.Mathematics.FeketeReal
public import PhysicsMath.Mathematics.WeightedGraphPoincare

/-!
# The sliding velocity of a pinned structure

For pinned phases with connected springs every motion has a mean velocity: `x i t / t → v F`,
the same for every site and every initial configuration. The velocity does not decrease with the
drive and is continuous in it.

The proof compares a motion with its shifts by whole periods (Middleton's no passing), which
makes the largest phase subadditive and the smallest one superadditive in time, while the springs
keep the two within a bounded distance.

## Physical assumptions
Those of `PinnedPhases`: overdamped motion of phases at fixed amplitude, an input.

## Main definitions
- `PinnedPhases.velocity`

## Main results
- `PinnedPhases.IsMotion.tendsto_velocity`: the velocity is unique
- `PinnedPhases.monotone_velocity`, `PinnedPhases.continuous_velocity`
- `PinnedPhases.velocity_mem_Icc`: `F - B ≤ v F ≤ F + B` if `B` bounds the pinning forces

## References
- A. A. Middleton, *Asymptotic uniqueness of the sliding state for charge-density waves*,
  Phys. Rev. Lett. **68**, 670 (1992), doi 10.1103/PhysRevLett.68.670
-/

@[expose] public section

open Real Set Finset Filter
open scoped NNReal Topology

namespace PhysicsMath.CondensedMatter.ChargeDensityWaves

open Mathematics

namespace PinnedPhases

variable {ι : Type*} [Fintype ι] (S : PinnedPhases ι) {F G : ℝ}

/-- The motion that starts with all phases at zero. -/
noncomputable def motionFromZero (F : ℝ) : ℝ → ι → ℝ :=
  (S.exists_isMotion F 0).choose

theorem motionFromZero_zero (F : ℝ) : S.motionFromZero F 0 = 0 :=
  (S.exists_isMotion F 0).choose_spec.1

theorem isMotion_motionFromZero (F : ℝ) : S.IsMotion F (S.motionFromZero F) :=
  (S.exists_isMotion F 0).choose_spec.2

/-- The motion from zero depends continuously on the drive. -/
theorem continuous_motionFromZero (t : ℝ) (ht : 0 ≤ t) (i : ι) :
    Continuous fun F => S.motionFromZero F t i := by
  obtain ⟨Λ, hΛ⟩ := S.exists_lipschitzWith_force
  refine continuous_iff_continuousAt.mpr fun F => ?_
  have hb : ∀ G, dist (S.motionFromZero F t) (S.motionFromZero G t)
      ≤ gronwallBound 0 Λ (0 + |F - G|) (t - 0) := fun G => by
    have hm := S.isMotion_motionFromZero
    refine dist_le_of_approx_trajectories_ODE (v := fun _ => S.force F)
      (f' := fun s => S.force F (S.motionFromZero F s))
      (g' := fun s => S.force G (S.motionFromZero G s)) (a := 0) (b := t)
      (fun _ => hΛ F) (hm F).continuous.continuousOn
      (fun s _ => (hm F s).hasDerivWithinAt) (fun s _ => (dist_self _).le)
      (hm G).continuous.continuousOn (fun s _ => (hm G s).hasDerivWithinAt) (fun s _ => ?_)
      (by rw [S.motionFromZero_zero, S.motionFromZero_zero, dist_self]) t ⟨ht, le_rfl⟩
    refine (dist_pi_le_iff (abs_nonneg _)).mpr fun j => (le_of_eq ?_)
    rw [Real.dist_eq, abs_sub_comm F, force, force]
    congr 1
    ring
  have h0 : Tendsto (fun G => gronwallBound 0 Λ (0 + |F - G|) (t - 0)) (𝓝 F) (𝓝 0) := by
    have h1 : Continuous fun ε : ℝ => gronwallBound 0 Λ ε (t - 0) := by
      by_cases hK : (Λ : ℝ) = 0
      · simp only [gronwallBound, ite_eq_left hK]
        fun_prop
      · simp only [gronwallBound, ite_eq_right hK]
        fun_prop
    have h2 : Continuous fun G => gronwallBound 0 Λ (0 + |F - G|) (t - 0) :=
      h1.comp (continuous_const.add (continuous_const.sub continuous_id).abs)
    have h3 := h2.tendsto F
    rwa [sub_self, abs_zero, add_zero, gronwallBound_ε0_δ0] at h3
  have h4 : Tendsto (fun G => S.motionFromZero G t) (𝓝 F) (𝓝 (S.motionFromZero F t)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun G => ?_) h0)
    rw [dist_comm]
    exact hb G
  exact (tendsto_pi_nhds.mp h4) i

variable [Nonempty ι]

/-- The largest phase of the motion from zero. -/
noncomputable def top (F t : ℝ) : ℝ := univ.sup' univ_nonempty (S.motionFromZero F t)

/-- The smallest phase of the motion from zero. -/
noncomputable def bot (F t : ℝ) : ℝ := univ.inf' univ_nonempty (S.motionFromZero F t)

theorem le_top (F t : ℝ) (i : ι) : S.motionFromZero F t i ≤ S.top F t :=
  le_sup' (S.motionFromZero F t) (Finset.mem_univ i)

theorem bot_le (F t : ℝ) (i : ι) : S.bot F t ≤ S.motionFromZero F t i :=
  inf'_le (S.motionFromZero F t) (Finset.mem_univ i)

theorem continuous_top (F : ℝ) : Continuous (S.top F) :=
  Continuous.finset_sup'_apply _ fun i _ =>
    (continuous_apply i).comp (S.isMotion_motionFromZero F).continuous

theorem continuous_bot (F : ℝ) : Continuous (S.bot F) :=
  Continuous.finset_inf'_apply _ fun i _ =>
    (continuous_apply i).comp (S.isMotion_motionFromZero F).continuous

omit [Nonempty ι] in
/-- Any motion stays within a whole number of periods of the motion from zero. -/
theorem exists_abs_sub_motionFromZero_le {x : ℝ → ι → ℝ} (hx : S.IsMotion F x) :
    ∃ C, ∀ t, 0 ≤ t → ∀ i, |x t i - S.motionFromZero F t i| ≤ C := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => |x 0 i|).bddAbove
  obtain ⟨k, hk⟩ := exists_int_ge (M / (2 * π))
  rw [div_le_iff₀ two_pi_pos] at hk
  have h0 : ∀ i, |x 0 i| ≤ k * (2 * π) := fun i => (hM (mem_range_self i)).trans hk
  refine ⟨k * (2 * π), fun t ht i => abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := ((S.isMotion_motionFromZero F).add_period (-k)).le_of_le hx le_rfl (fun j => ?_) ht i
    · push_cast at h
      linarith
    · rw [S.motionFromZero_zero]
      push_cast
      have := (abs_le.mp (h0 j)).1
      simp only [Pi.zero_apply, zero_add, neg_mul]
      exact this
  · have h := hx.le_of_le ((S.isMotion_motionFromZero F).add_period k) le_rfl (fun j => ?_) ht i
    · linarith
    · rw [S.motionFromZero_zero, Pi.zero_apply, zero_add]
      exact (abs_le.mp (h0 j)).2

/-- The largest phase is subadditive up to one period. -/
theorem top_add_le (F : ℝ) {s t : ℝ} (ht : 0 ≤ t) :
    S.top F (s + t) ≤ S.top F s + S.top F t + 2 * π := by
  set k := ⌈S.top F s / (2 * π)⌉ with hk
  have h1 : S.top F s ≤ k * (2 * π) := (div_le_iff₀ two_pi_pos).mp (Int.le_ceil _)
  have h2 : (k : ℝ) * (2 * π) < S.top F s + 2 * π := by
    have h := Int.ceil_lt_add_one (S.top F s / (2 * π))
    rw [← hk, ← sub_lt_iff_lt_add, lt_div_iff₀ two_pi_pos] at h
    linarith
  refine sup'_le _ _ fun i _ => ?_
  have h := ((S.isMotion_motionFromZero F).comp_add s).le_of_le
    ((S.isMotion_motionFromZero F).add_period k) le_rfl (fun j => ?_) ht i
  · linarith [S.le_top F t i]
  · rw [add_zero, S.motionFromZero_zero, Pi.zero_apply, zero_add]
    exact (S.le_top F s j).trans h1

/-- The smallest phase is superadditive up to one period. -/
theorem le_bot_add (F : ℝ) {s t : ℝ} (ht : 0 ≤ t) :
    S.bot F s + S.bot F t - 2 * π ≤ S.bot F (s + t) := by
  set k := ⌊S.bot F s / (2 * π)⌋ with hk
  have h1 : (k : ℝ) * (2 * π) ≤ S.bot F s := (le_div_iff₀ two_pi_pos).mp (Int.floor_le _)
  have h2 : S.bot F s - 2 * π < k * (2 * π) := by
    have h := Int.sub_one_lt_floor (S.bot F s / (2 * π))
    rw [← hk, sub_lt_iff_lt_add, div_lt_iff₀ two_pi_pos] at h
    linarith
  refine le_inf' _ _ fun i _ => ?_
  have h := ((S.isMotion_motionFromZero F).add_period k).le_of_le
    ((S.isMotion_motionFromZero F).comp_add s) le_rfl (fun j => ?_) ht i
  · linarith [S.bot_le F t i]
  · rw [add_zero, S.motionFromZero_zero, Pi.zero_apply, zero_add]
    exact h1.trans (S.bot_le F s j)

omit [Nonempty ι] in
/-- **The springs beat the impurities at large spread**: let the springs satisfy the Poincaré
inequality with the constant `lam` and let `B` bound the pinning forces. If the squared deviations
of the phases from their mean `m` add up to at least `N (2B/lam)²`, the forces do not increase
this sum. -/
private theorem sum_sub_mul_force_nonpos {lam B m : ℝ} {x : ι → ℝ} (hlam : 0 < lam)
    (hP : ∀ y : ι → ℝ, ∑ i, y i = 0 →
      lam * ∑ i, y i ^ 2 ≤ ∑ i, ∑ j, S.coupling i j * (y i - y j) ^ 2)
    (hB : ∀ i z, |S.pin i z| ≤ B) (hm : ∑ i, (x i - m) = 0)
    (hc : (Fintype.card ι : ℝ) * (2 * B / lam) ^ 2 ≤ ∑ i, (x i - m) ^ 2) :
    ∑ i, (x i - m) * S.force F x i ≤ 0 := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  set y : ι → ℝ := fun i => x i - m with hy
  change ∑ i, y i * S.force F x i ≤ 0
  have hsplit : ∑ i, y i * S.force F x i
      = ∑ i, y i * S.pull y i + ∑ i, y i * S.pin i (x i) := by
    have hpull : ∀ i, S.pull x i = S.pull y i := fun i => by
      simp only [pull, hy, sub_sub_sub_cancel_right]
    have hy0 : ∑ i, y i = 0 := hm
    simp only [force, hpull, mul_add, sum_add_distrib, ← sum_mul, hy0, zero_mul, add_zero]
  have hsym : ∑ i, ∑ j, S.coupling i j * (y i - y j) ^ 2 = -(2 * ∑ i, y i * S.pull y i) := by
    simp only [sq, S.sum_coupling_mul_sub, mul_comm (S.pull y _)]
  have hpin : ∑ i, y i * S.pin i (x i) ≤ B * ∑ i, |y i| := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _ _) (abs_nonneg _)
  set V : ℝ := ∑ i, y i ^ 2 with hV
  have hcs : (∑ i, |y i|) ^ 2 ≤ N * V := by
    have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |y i|)
    simpa only [sq_abs, card_univ, ← hN] using h
  have hV0 : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have hB' : B * ∑ i, |y i| ≤ lam / 2 * V := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) hV0)
    have h1 : (2 * B) ^ 2 * N ≤ lam ^ 2 * V := by
      have h2 := mul_le_mul_of_nonneg_left hc (sq_nonneg lam)
      have e : lam ^ 2 * (N * (2 * B / lam) ^ 2) = (2 * B) ^ 2 * N := by field_simp
      rwa [e] at h2
    calc (B * ∑ i, |y i|) ^ 2 = B ^ 2 * (∑ i, |y i|) ^ 2 := mul_pow _ _ _
      _ ≤ B ^ 2 * (N * V) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (2 * B) ^ 2 * N * V / 4 := by ring
      _ ≤ lam ^ 2 * V * V / 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hV0) (by norm_num)
      _ = (lam / 2 * V) ^ 2 := by ring
  have hPy : lam * V ≤ ∑ i, ∑ j, S.coupling i j * (y i - y j) ^ 2 := hP _ hm
  rw [hsplit]
  linarith

/-- With connected springs the phases stay within a bounded distance of each other. -/
theorem exists_top_sub_bot_le (hS : S.IsConnected) :
    ∃ R, ∀ F t, 0 ≤ t → S.top F t - S.bot F t ≤ R := by
  obtain ⟨B, -, hB⟩ := S.exists_pin_bound
  obtain ⟨lam, hlam, hP⟩ := exists_pos_mul_sum_sq_le_dirichlet S.coupling_nonneg hS
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set c : ℝ := N * (2 * B / lam) ^ 2 with hc
  have hc0 : 0 ≤ c := mul_nonneg hN0.le (sq_nonneg _)
  refine ⟨2 * √c, fun F t ht => ?_⟩
  set x := S.motionFromZero F with hx
  set m : ℝ → ℝ := fun t => (∑ i, x t i) / N with hm
  set y : ℝ → ι → ℝ := fun t i => x t i - m t with hy
  have hy0 : ∀ t, ∑ i, y t i = 0 := fun t => by
    simp only [hy, hm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hN]
    rw [mul_div_cancel₀ _ hN0.ne', sub_self]
  set V : ℝ → ℝ := fun t => ∑ i, y t i ^ 2 with hV
  have hVd : ∀ t, HasDerivAt V (2 * ∑ i, y t i * S.force F (x t) i) t := fun t => by
    have hxd := (S.isMotion_motionFromZero F).hasDerivAt_apply t
    have hmd : HasDerivAt m ((∑ i, S.force F (x t) i) / N) t :=
      (HasDerivAt.fun_sum fun i _ => hxd i).div_const N
    have h : HasDerivAt V
        (∑ i, 2 * y t i * (S.force F (x t) i - (∑ i, S.force F (x t) i) / N)) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      simpa using ((hxd i).fun_sub hmd).fun_pow 2
    refine h.congr_deriv ?_
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, hy0, mul_zero, zero_mul, sub_zero,
      mul_assoc]
  -- the springs reduce the spread, the impurities act with a bounded force
  have hdecay : ∀ t, c ≤ V t → ∑ i, y t i * S.force F (x t) i ≤ 0 := fun t hct =>
    S.sum_sub_mul_force_nonpos hlam hP hB (hy0 t) hct
  -- hence the spread never exceeds `c`
  have hV0 : V 0 = 0 := by
    simp [hV, hy, hm, hx, S.motionFromZero_zero]
  have hVc : V t ≤ c := by
    have key := nonneg_of_deriv_ge_at_min (ι := Unit) (q := fun t _ => c - V t)
      (q' := fun t _ => -(2 * ∑ i, y t i * S.force F (x t) i)) (L := 0)
      (fun s _ _ => (hVd s).const_sub c)
      (fun s _ _ δ hδ h _ => by
        have := hdecay s (by linarith)
        linarith)
      (fun _ => by simpa [hV0] using hc0) t ht ()
    exact sub_nonneg.mp key
  have habs : ∀ i, |y t i| ≤ √c := fun i => by
    refine Real.abs_le_sqrt (le_trans ?_ hVc)
    exact single_le_sum (f := fun i => y t i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have htop : S.top F t ≤ m t + √c := sup'_le _ _ fun i _ => by
    have h := (abs_le.mp (habs i)).2
    simp only [hy] at h
    rw [← hx]
    linarith
  have hbot : m t - √c ≤ S.bot F t := le_inf' _ _ fun i _ => by
    have h := (abs_le.mp (habs i)).1
    simp only [hy] at h
    rw [← hx]
    linarith
  linarith

/-- The **sliding velocity** at the drive `F`. It is the mean velocity of every motion if the
springs are connected (`IsMotion.tendsto_velocity`). -/
noncomputable def velocity (F : ℝ) : ℝ := sInf ((fun t => (S.top F t + 2 * π) / t) '' Ioi 0)

private theorem bddBelow_top_quotient (F : ℝ) :
    BddBelow ((fun t => (S.top F t + 2 * π) / t) '' Ioi 0) := by
  obtain ⟨B, _, hB⟩ := S.exists_pin_bound
  refine ⟨F - B, ?_⟩
  rintro _ ⟨t, (ht : 0 < t), rfl⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := (S.isMotion_motionFromZero F).add_mul_le hB (a := 0)
    (fun j => by rw [S.motionFromZero_zero, Pi.zero_apply]) ht.le i
  rw [zero_add] at h
  rw [le_div_iff₀ ht]
  linarith [S.le_top F t i, pi_pos]

private theorem tendsto_top_quotient (F : ℝ) :
    Tendsto (fun t => (S.top F t + 2 * π) / t) atTop (𝓝 (S.velocity F)) :=
  tendsto_div_of_subadditive_of_continuousOn
    ((S.continuous_top F).add continuous_const).continuousOn
    (fun s t _ ht => by linarith [S.top_add_le F (s := s) ht]) (S.bddBelow_top_quotient F)

private theorem tendsto_const_div (c : ℝ) : Tendsto (fun t : ℝ => c / t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

/-- The velocity is the mean velocity of the largest phase, whether the springs are connected or
not. -/
theorem tendsto_top_div (F : ℝ) :
    Tendsto (fun t => S.top F t / t) atTop (𝓝 (S.velocity F)) := by
  have h := (S.tendsto_top_quotient F).sub (tendsto_const_div (2 * π))
  rw [sub_zero] at h
  exact h.congr fun t => by ring

private theorem tendsto_bot_div (hS : S.IsConnected) (F : ℝ) :
    Tendsto (fun t => S.bot F t / t) atTop (𝓝 (S.velocity F)) := by
  obtain ⟨R, hR⟩ := S.exists_top_sub_bot_le hS
  have h := (S.tendsto_top_div F).sub (tendsto_const_div R)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h (S.tendsto_top_div F) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [div_sub_div_same]
    exact div_le_div_of_nonneg_right (by linarith [hR F t ht.le]) ht.le
  · filter_upwards [eventually_gt_atTop 0] with t ht
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact div_le_div_of_nonneg_right ((S.bot_le F t i).trans (S.le_top F t i)) ht.le

/-- The velocity is also the supremum of the quotients of the smallest phase. -/
theorem le_velocity_of_bot (hS : S.IsConnected) (F : ℝ) {t : ℝ} (ht : 0 < t) :
    (S.bot F t - 2 * π) / t ≤ S.velocity F := by
  -- apply Fekete's lemma to `2π - bot`
  set g : ℝ → ℝ := fun t => 2 * π - S.bot F t with hg
  have hlim : Tendsto (fun t => g t / t) atTop (𝓝 (-S.velocity F)) := by
    have h := (tendsto_const_div (2 * π)).sub (S.tendsto_bot_div hS F)
    rw [zero_sub] at h
    exact h.congr fun t => by rw [hg, sub_div]
  have hbdd : BddBelow ((fun t => g t / t) '' Ioi 0) := by
    obtain ⟨B, _, hB⟩ := S.exists_pin_bound
    refine ⟨-(F + B), ?_⟩
    rintro _ ⟨s, (hs : 0 < s), rfl⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h := (S.isMotion_motionFromZero F).le_add_mul hB (a := 0)
      (fun j => by rw [S.motionFromZero_zero, Pi.zero_apply]) hs.le i
    rw [zero_add] at h
    rw [le_div_iff₀ hs, hg]
    linarith [S.bot_le F s i, pi_pos]
  have h := tendsto_div_of_subadditive_of_continuousOn (g := g)
    (continuous_const.sub (S.continuous_bot F)).continuousOn
    (fun s t _ ht => by simp only [hg]; linarith [S.le_bot_add F (s := s) ht]) hbdd
  have hle : -S.velocity F ≤ g t / t := by
    rw [tendsto_nhds_unique hlim h]
    exact csInf_le hbdd ⟨t, ht, rfl⟩
  have e : g t / t = -((S.bot F t - 2 * π) / t) := by
    rw [hg, ← neg_div, neg_sub]
  linarith

theorem velocity_le_of_top (F : ℝ) {t : ℝ} (ht : 0 < t) :
    S.velocity F ≤ (S.top F t + 2 * π) / t :=
  csInf_le (S.bddBelow_top_quotient F) ⟨t, ht, rfl⟩

variable {S}

/-- **The sliding velocity is unique**: every motion, from every initial configuration, has the
mean velocity `v F` at every site. -/
theorem IsMotion.tendsto_velocity (hS : S.IsConnected) {x : ℝ → ι → ℝ} (hx : S.IsMotion F x)
    (i : ι) : Tendsto (fun t => x t i / t) atTop (𝓝 (S.velocity F)) := by
  have h0 : Tendsto (fun t => S.motionFromZero F t i / t) atTop (𝓝 (S.velocity F)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (S.tendsto_bot_div hS F)
      (S.tendsto_top_div F) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact div_le_div_of_nonneg_right (S.bot_le F t i) ht.le
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact div_le_div_of_nonneg_right (S.le_top F t i) ht.le
  obtain ⟨C, hC⟩ := S.exists_abs_sub_motionFromZero_le hx
  have h1 : Tendsto (fun t => (x t i - S.motionFromZero F t i) / t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div C)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right (hC t ht.le i) ht.le
  have h := h0.add h1
  rw [add_zero] at h
  exact h.congr fun t => by ring

variable (S)

/-- **The velocity does not decrease with the drive.** -/
theorem monotone_velocity : Monotone S.velocity := by
  intro F G hFG
  refine le_of_tendsto_of_tendsto (S.tendsto_top_div F) (S.tendsto_top_div G) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine div_le_div_of_nonneg_right (sup'_le _ _ fun i _ => ?_) ht.le
  exact ((S.isMotion_motionFromZero F).le_of_le (S.isMotion_motionFromZero G) hFG
    (fun j => by rw [S.motionFromZero_zero, S.motionFromZero_zero]) ht.le i).trans (S.le_top G t i)

/-- **The velocity depends continuously on the drive.** -/
theorem continuous_velocity (hS : S.IsConnected) : Continuous S.velocity := by
  refine continuous_iff_continuousAt.mpr fun F => tendsto_order.mpr ⟨fun a ha => ?_,
    fun a ha => ?_⟩
  · -- a lower bound by the smallest phase at a finite time
    have h : Tendsto (fun t => (S.bot F t - 2 * π) / t) atTop (𝓝 (S.velocity F)) := by
      have h := (S.tendsto_bot_div hS F).sub (tendsto_const_div (2 * π))
      rw [sub_zero] at h
      exact h.congr fun t => by ring
    obtain ⟨t, h1, ht⟩ := ((h.eventually_const_lt ha).and (eventually_gt_atTop 0)).exists
    have hc : Continuous fun G => (S.bot G t - 2 * π) / t :=
      ((Continuous.finset_inf'_apply _ fun i _ =>
        S.continuous_motionFromZero t ht.le i).sub continuous_const).div_const t
    filter_upwards [(hc.tendsto F).eventually_const_lt h1] with G hG
    exact hG.trans_le (S.le_velocity_of_bot hS G ht)
  · obtain ⟨t, h1, ht⟩ := (((S.tendsto_top_quotient F).eventually_lt_const ha).and
      (eventually_gt_atTop 0)).exists
    have hc : Continuous fun G => (S.top G t + 2 * π) / t :=
      ((Continuous.finset_sup'_apply _ fun i _ =>
        S.continuous_motionFromZero t ht.le i).add continuous_const).div_const t
    filter_upwards [(hc.tendsto F).eventually_lt_const h1] with G hG
    exact (S.velocity_le_of_top G ht).trans_lt hG

/-- The velocity differs from the drive by at most the largest pinning force. -/
theorem velocity_mem_Icc {B : ℝ} (hB : ∀ i z, |S.pin i z| ≤ B) (F : ℝ) :
    S.velocity F ∈ Icc (F - B) (F + B) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := S.tendsto_top_div F
  have h0 : ∀ j, S.motionFromZero F 0 j = 0 := fun j => by
    rw [S.motionFromZero_zero, Pi.zero_apply]
  constructor
  · refine ge_of_tendsto h ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h1 := (S.isMotion_motionFromZero F).add_mul_le hB (fun j => (h0 j).ge) ht.le i
    rw [zero_add] at h1
    rw [le_div_iff₀ ht]
    exact h1.trans (S.le_top F t i)
  · refine le_of_tendsto h ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [div_le_iff₀ ht]
    refine sup'_le _ _ fun j _ => ?_
    have h1 := (S.isMotion_motionFromZero F).le_add_mul hB (fun j => (h0 j).le) ht.le j
    rwa [zero_add] at h1

end PinnedPhases

end PhysicsMath.CondensedMatter.ChargeDensityWaves
