module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import PhysicsMath.Mathematics.SquareOfMin

/-!
# Differential equations that keep the positive orthant

A locally Lipschitz vector field `F` on `ℝⁿ` is **quasipositive** if `F x s ≥ 0` whenever
`x ≥ 0` and `x s = 0`. Solutions of `c' = F c` on `t ≥ 0` that start in the nonnegative orthant
stay there, and positive components stay positive. Cutting the field off outside a box keeps it
quasipositive and makes it globally Lipschitz, which is used to construct solutions. Pure analysis;
no physical assumption is used.

## Main results
- `nonneg_of_quasipositive`
- `pos_of_quasipositive`
- `exists_lipschitzWith_comp_boxClip`, `IsQuasipositive.comp_boxClip`
-/

@[expose] public section

open Set Filter Metric
open scoped Topology

namespace PhysicsMath.Mathematics

variable {σ : Type*} [Fintype σ]

/-- `F` does not push a point of the nonnegative orthant out through a face. -/
def IsQuasipositive (F : (σ → ℝ) → σ → ℝ) : Prop :=
  ∀ x : σ → ℝ, (∀ s, 0 ≤ x s) → ∀ s, x s = 0 → 0 ≤ F x s

private theorem exists_lipschitz_of_bounded {F : (σ → ℝ) → σ → ℝ} (hF : LocallyLipschitz F)
    {c : ℝ → σ → ℝ} {T : ℝ} (hc : ContinuousOn c (Icc 0 T)) :
    ∃ (M : ℝ) (L : NNReal), (∀ t ∈ Icc 0 T, ‖c t‖ ≤ M) ∧ LipschitzOnWith L F (closedBall 0 M) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨L, hL⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : σ → ℝ) M)
  exact ⟨M, L, hM, hL⟩

variable {F : (σ → ℝ) → σ → ℝ} {c : ℝ → σ → ℝ}

/-- **A solution of a quasipositive system that starts nonnegative stays nonnegative.** -/
theorem nonneg_of_quasipositive (hF : LocallyLipschitz F) (hq : IsQuasipositive F)
    (hc : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt c (F (c t)) (Ici 0) t)
    (h0 : ∀ s, 0 ≤ c 0 s) {T : ℝ} (hT : 0 ≤ T) (s : σ) : 0 ≤ c T s := by
  have hcc : ContinuousOn c (Icc 0 T) := fun t ht =>
    (hc t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨M, L, hM, hL⟩ := exists_lipschitz_of_bounded hF hcc
  set φ : ℝ → ℝ := fun t => ∑ s, min (c t s) 0 ^ 2 with hφ
  set C : ℝ := 2 * L * Fintype.card σ with hC
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt φ (∑ s, 2 * min (c t s) 0 * F (c t) s) (Ici 0) t := fun t ht =>
    HasDerivWithinAt.fun_sum fun s _ =>
      (hasDerivAt_min_zero_sq (c t s)).comp_hasDerivWithinAt (h := fun u => c u s) t
        (hasDerivWithinAt_pi.mp (hc t ht) s)
  have hle : ∀ t ∈ Icc 0 T, ∑ s, 2 * min (c t s) 0 * F (c t) s ≤ C * φ t := by
    intro t ht
    set n : σ → ℝ := fun s => min (c t s) 0 with hn
    set p : σ → ℝ := fun s => max (c t s) 0 with hp
    have hcp : c t - p = n := by
      funext s
      have := min_add_max (c t s) 0
      simp only [Pi.sub_apply, hp, hn]
      linarith
    have hpM : p ∈ closedBall (0 : σ → ℝ) M := by
      rw [mem_closedBall_zero_iff]
      refine le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s => ?_) (hM t ht)
      refine le_trans ?_ (norm_le_pi_norm (c t) s)
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hlip : ‖F (c t) - F p‖ ≤ L * ‖n‖ := by
      rw [← hcp]
      exact hL.norm_sub_le (mem_closedBall_zero_iff.mpr (hM t ht)) hpM
    have hnorm : ‖n‖ ^ 2 ≤ φ t := by
      have h1 : ‖n‖ ≤ √(φ t) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun s => by
        rw [Real.norm_eq_abs]
        exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun s => n s ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ s))
      have h2 := Real.sq_sqrt (Finset.sum_nonneg fun s _ => sq_nonneg (n s) : 0 ≤ φ t)
      nlinarith [norm_nonneg n]
    have hterm : ∀ s, 2 * n s * F (c t) s ≤ 2 * L * ‖n‖ ^ 2 := fun s => by
      rcases le_or_gt 0 (c t s) with h | h
      · have : n s = 0 := min_eq_right h
        rw [this, mul_zero, zero_mul]
        positivity
      have hps : p s = 0 := max_eq_right h.le
      have h1 : 0 ≤ F p s := hq p (fun _ => le_max_right _ _) s hps
      have h2 : |F (c t) s - F p s| ≤ L * ‖n‖ := (norm_le_pi_norm (F (c t) - F p) s).trans hlip
      have h3 : |n s| ≤ ‖n‖ := norm_le_pi_norm n s
      have h4 : n s ≤ 0 := min_le_right _ _
      rw [abs_of_nonpos h4] at h3
      have h5 := (abs_le.mp h2).1
      have h6 : 0 ≤ (L : ℝ) * ‖n‖ := by positivity
      nlinarith [mul_le_mul h3 (le_refl ((L : ℝ) * ‖n‖)) h6 (norm_nonneg n)]
    calc ∑ s, 2 * n s * F (c t) s ≤ ∑ _s : σ, 2 * L * ‖n‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => hterm s
      _ = C * ‖n‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hC]
        ring
      _ ≤ C * φ t := mul_le_mul_of_nonneg_left hnorm (by positivity)
  have hanti : AntitoneOn (fun t => φ t * Real.exp (-(C * t))) (Icc 0 T) := by
    have hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => φ t * Real.exp (-(C * t)))
        ((∑ s, 2 * min (c t s) 0 * F (c t) s - C * φ t) * Real.exp (-(C * t))) (Icc 0 T) t := by
      intro t ht
      have he : HasDerivAt (fun t => Real.exp (-(C * t))) (Real.exp (-(C * t)) * -C) t := by
        simpa using ((hasDerivAt_id t).const_mul C).neg.exp
      exact (((hd t ht.1).mono Icc_subset_Ici_self).mul he.hasDerivWithinAt).congr_deriv (by ring)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht => (hg t ht).continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hle t (interior_subset ht))) (Real.exp_pos _).le
  have h := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hφ0 : φ 0 = 0 := Finset.sum_eq_zero fun s _ => by
    rw [min_eq_right (h0 s), zero_pow two_ne_zero]
  simp only [hφ0, zero_mul] at h
  have hφT : φ T ≤ 0 := nonpos_of_mul_nonpos_left h (Real.exp_pos _)
  have h1 : min (c T s) 0 ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun s => min (c T s) 0 ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ s)).trans hφT
  have h2 : min (c T s) 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))
  exact h2 ▸ min_le_left _ _

/-- **A positive component of a nonnegative solution of a quasipositive system stays positive.** -/
theorem pos_of_quasipositive (hF : LocallyLipschitz F) (hq : IsQuasipositive F)
    (hc : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt c (F (c t)) (Ici 0) t)
    (h0 : ∀ s, 0 ≤ c 0 s) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T) {s : σ} (hs : 0 < c t₀ s) :
    0 < c T s := by
  classical
  have hnn : ∀ t, 0 ≤ t → ∀ s, 0 ≤ c t s := fun t ht s => nonneg_of_quasipositive hF hq hc h0 ht s
  have hcc : ContinuousOn c (Icc 0 T) := fun t ht =>
    (hc t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨M, L, hM, hL⟩ := exists_lipschitz_of_bounded hF hcc
  have hle : ∀ t ∈ Icc 0 T, -(L * c t s) ≤ F (c t) s := by
    intro t ht
    set p : σ → ℝ := Function.update (c t) s 0 with hp
    have hsub : c t - p = Pi.single s (c t s) := by
      funext u
      rcases eq_or_ne u s with rfl | h
      · simp [hp]
      · simp [hp, h]
    have hpM : p ∈ closedBall (0 : σ → ℝ) M := by
      rw [mem_closedBall_zero_iff]
      refine le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun u => ?_) (hM t ht)
      rcases eq_or_ne u s with rfl | h
      · simp [hp]
      · rw [hp, Function.update_of_ne h]
        exact norm_le_pi_norm (c t) u
    have hlip : ‖F (c t) - F p‖ ≤ L * c t s := by
      have h := hL.norm_sub_le (mem_closedBall_zero_iff.mpr (hM t ht)) hpM
      rwa [hsub, Pi.norm_single, Real.norm_of_nonneg (hnn t ht.1 s)] at h
    have h1 : 0 ≤ F p s := by
      refine hq p (fun u => ?_) s (by simp [hp])
      rcases eq_or_ne u s with rfl | h
      · simp [hp]
      · rw [hp, Function.update_of_ne h]
        exact hnn t ht.1 u
    have h2 : |F (c t) s - F p s| ≤ L * c t s := (norm_le_pi_norm (F (c t) - F p) s).trans hlip
    linarith [(abs_le.mp h2).1]
  have hmono : MonotoneOn (fun t => c t s * Real.exp (L * t)) (Icc 0 T) := by
    have hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => c t s * Real.exp (L * t))
        ((F (c t) s + L * c t s) * Real.exp (L * t)) (Icc 0 T) t := by
      intro t ht
      have he : HasDerivAt (fun t => Real.exp (L * t)) (Real.exp (L * t) * L) t := by
        simpa using ((hasDerivAt_id t).const_mul (L : ℝ)).exp
      exact (((hasDerivWithinAt_pi.mp (hc t ht.1) s).mono Icc_subset_Ici_self).mul
        he.hasDerivWithinAt).congr_deriv (by ring)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun t ht => (hg t ht).continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    exact mul_nonneg (by linarith [hle t (interior_subset ht)]) (Real.exp_pos _).le
  have h := hmono ⟨ht₀, hT⟩ ⟨ht₀.trans hT, le_rfl⟩ hT
  exact pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hs (Real.exp_pos _)) h) (Real.exp_pos _).le

/-! ### Cutting off outside a box -/

/-- The point of the box `[0, M]ⁿ` that keeps every component of `x` between `0` and `M`. -/
def boxClip (M : ℝ) (x : σ → ℝ) : σ → ℝ := fun s => max (min (x s) M) 0

omit [Fintype σ] in
theorem boxClip_nonneg (M : ℝ) (x : σ → ℝ) (s : σ) : 0 ≤ boxClip M x s := le_max_right _ _

omit [Fintype σ] in
theorem boxClip_eq_self {M : ℝ} {x : σ → ℝ} (h0 : ∀ s, 0 ≤ x s) (h1 : ∀ s, x s ≤ M) :
    boxClip M x = x := by
  funext s
  rw [boxClip, min_eq_left (h1 s), max_eq_left (h0 s)]

/-- A locally Lipschitz function composed with the cut-off is globally Lipschitz. -/
theorem exists_lipschitzWith_comp_boxClip {E : Type*} [PseudoMetricSpace E] {F : (σ → ℝ) → E}
    (hF : LocallyLipschitz F) {M : ℝ} (hM : 0 ≤ M) :
    ∃ L : NNReal, LipschitzWith L fun x => F (boxClip M x) := by
  have hclip : LipschitzWith 1 (boxClip (σ := σ) M) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro s
    refine le_trans ?_ (dist_le_pi_dist x y s)
    rw [Real.dist_eq, Real.dist_eq]
    exact (abs_max_sub_max_le_abs _ _ _).trans
      ((abs_min_sub_min_le_max _ _ _ _).trans_eq (by rw [sub_self, abs_zero,
        max_eq_left (abs_nonneg _)]))
  have hmaps : MapsTo (boxClip (σ := σ) M) univ (closedBall 0 M) := fun x _ => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM]
    intro s
    rw [boxClip, Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (min_le_right _ _) hM
  obtain ⟨L, hL⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : σ → ℝ) M)
  exact ⟨L * 1, lipschitzOnWith_univ.1 (hL.comp hclip.lipschitzOnWith hmaps)⟩

omit [Fintype σ] in
/-- The cut-off keeps a quasipositive field quasipositive. -/
theorem IsQuasipositive.comp_boxClip {F : (σ → ℝ) → σ → ℝ} (hF : IsQuasipositive F) {M : ℝ}
    (hM : 0 ≤ M) : IsQuasipositive fun x => F (boxClip M x) := fun x _ s hs =>
  hF (boxClip M x) (boxClip_nonneg M x) s (by rw [boxClip, hs, min_eq_left hM, max_self])

end PhysicsMath.Mathematics
