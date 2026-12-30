module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.Mathematics.ImplicitDerivative
public import PhysicsMath.Mathematics.UniqueZero

/-!
# The foot of a straight characteristic

For a `C¹` speed `w₀` with `|w₀'| ≤ L` the lines `x = y + t w₀(y)` cover the plane exactly once as
long as `|t| < 1/L`: the equation `y + t w₀(y) = x` has exactly one solution `y = Y(t, x)`, and `Y`
is `C¹`. Pure analysis; no physical assumption is used.

## Main results
- `exists_characteristicFoot`
-/

@[expose] public section

open Set Filter Asymptotics
open scoped Topology

namespace PhysicsMath.Mathematics

variable {w₀ w₀' : ℝ → ℝ} {L t : ℝ}

/-- The slope of `y ↦ y + t w₀(y)` is at least `1 - |t| L`. -/
private theorem le_slope_foot (hd : ∀ y, HasDerivAt w₀ (w₀' y) y) (hbound : ∀ y, |w₀' y| ≤ L)
    (t a b : ℝ) (hab : a ≤ b) : (1 - |t| * L) * (b - a) ≤ (b + t * w₀ b) - (a + t * w₀ a) := by
  have hlip : |w₀ b - w₀ a| ≤ L * (b - a) := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (f := w₀)
      (f' := w₀') (C := L) (fun y _ => (hd y).hasDerivWithinAt)
      (fun y _ => hbound y) convex_univ (mem_univ a) (mem_univ b)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at h
  have h1 : |t * (w₀ b - w₀ a)| ≤ |t| * (L * (b - a)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
  linarith [neg_abs_le (t * (w₀ b - w₀ a))]

private theorem pos_of_mem_strip (hL : 0 < L) (ht : t ∈ Ioo (-L⁻¹) L⁻¹) : 0 < 1 - |t| * L := by
  have h := mul_lt_mul_of_pos_right (abs_lt.2 ht) hL
  rw [inv_mul_cancel₀ hL.ne'] at h
  linarith

/-- A solution of `y + t w₀(y) = x` grows at most linearly with the distance of `(t, x)`. -/
private theorem isBigO_foot {Y : ℝ × ℝ → ℝ} (hL : 0 < L)
    (hslope : ∀ t a b, a ≤ b → (1 - |t| * L) * (b - a) ≤ (b + t * w₀ b) - (a + t * w₀ a))
    (hYs : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-L⁻¹) L⁻¹ → Y p + p.1 * w₀ (Y p) - p.2 = 0)
    (p : ℝ × ℝ) (hp : p.1 ∈ Ioo (-L⁻¹) L⁻¹) :
    (fun q => Y q - Y p) =O[𝓝 p] fun q => q - p := by
  set m : ℝ → ℝ := fun t => 1 - |t| * L with hm
  have hm0 : ∀ t ∈ Ioo (-L⁻¹) L⁻¹, 0 < m t := fun t ht => pos_of_mem_strip hL ht
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∈ Ioo (-L⁻¹) L⁻¹ :=
    continuous_fst.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hp)
  have hp1 := hp
  have hmc : Continuous m := by fun_prop
  have hmev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, m p.1 / 2 < m q.1 :=
    (hmc.comp continuous_fst).continuousAt.eventually_const_lt
      (half_lt_self (hm0 _ hp1))
  refine IsBigO.of_bound ((|w₀ (Y p)| + 1) / (m p.1 / 2)) ?_
  filter_upwards [hev, hmev] with q hq hmq
  have h1 : m q.1 * |Y q - Y p| ≤ |(Y p + q.1 * w₀ (Y p)) - q.2| := by
    have hq0 := hYs q hq
    have hm' := (hm0 _ hq).le
    rcases le_total (Y p) (Y q) with h | h
    · have h2 := hslope q.1 _ _ h
      rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact h2.trans ((by linarith : _ = -(Y p + q.1 * w₀ (Y p) - q.2)).le.trans
        (neg_le_abs _))
    · have h2 := hslope q.1 _ _ h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact h2.trans ((by linarith : _ = Y p + q.1 * w₀ (Y p) - q.2).le.trans (le_abs_self _))
  have h3 : |(Y p + q.1 * w₀ (Y p)) - q.2| ≤ (|w₀ (Y p)| + 1) * ‖q - p‖ := by
    have e : (Y p + q.1 * w₀ (Y p)) - q.2 = (q.1 - p.1) * w₀ (Y p) - (q.2 - p.2) := by
      linear_combination hYs p hp1
    have ha : |q.1 - p.1| ≤ ‖q - p‖ := norm_fst_le (q - p)
    have hb : |q.2 - p.2| ≤ ‖q - p‖ := norm_snd_le (q - p)
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, add_mul, one_mul, mul_comm |w₀ (Y p)|]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) hb
  rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ (half_pos (hm0 _ hp1)), mul_comm]
  exact (mul_le_mul_of_nonneg_right hmq.le (abs_nonneg _)).trans (h1.trans h3)

/-- **The foot of the characteristic** through `(t, x)`: for `|t| < 1/L` there is exactly one `y`
with `y + t w₀(y) = x`, and it is a `C¹` function of `(t, x)`. -/
theorem exists_characteristicFoot (hd : ∀ y, HasDerivAt w₀ (w₀' y) y) (hdc : Continuous w₀')
    (hL : 0 < L) (hbound : ∀ y, |w₀' y| ≤ L) :
    ∃ Y : ℝ × ℝ → ℝ,
      (∀ p ∈ Ioo (-L⁻¹) L⁻¹ ×ˢ (univ : Set ℝ), Y p + p.1 * w₀ (Y p) = p.2) ∧
      (∀ p ∈ Ioo (-L⁻¹) L⁻¹ ×ˢ (univ : Set ℝ), ∀ y, y + p.1 * w₀ y = p.2 → Y p = y) ∧
      (∀ t ∈ Ioo (-L⁻¹) L⁻¹, ∀ y, 0 < 1 + t * w₀' y) ∧
      (∀ p ∈ Ioo (-L⁻¹) L⁻¹ ×ˢ (univ : Set ℝ), HasFDerivAt Y
        ((1 + p.1 * w₀' (Y p))⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ
          - w₀ (Y p) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p) ∧
      ContDiffOn ℝ 1 Y (Ioo (-L⁻¹) L⁻¹ ×ˢ univ) := by
  set τ := L⁻¹ with hτdef
  have hwc : Continuous w₀ := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have hslope0 := le_slope_foot hd hbound
  have hm0 : ∀ t ∈ Ioo (-τ) τ, 0 < 1 - |t| * L := fun t ht => pos_of_mem_strip hL ht
  have hden : ∀ t ∈ Ioo (-τ) τ, ∀ y, 0 < 1 + t * w₀' y := fun t ht y => by
    have h1 : |t * w₀' y| ≤ |t| * L := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbound y) (abs_nonneg _)
    linarith [neg_abs_le (t * w₀' y), hm0 t ht]
  have hex : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-τ) τ → ∃! y, y + p.1 * w₀ y - p.2 = 0 := fun p hp =>
    existsUnique_eq_zero_of_le_slope (hm0 _ hp)
      ((continuous_id.add (continuous_const.mul hwc)).sub continuous_const)
      fun a b hab => (hslope0 p.1 a b hab).trans_eq (by ring)
  -- the foot of the characteristic
  set Y : ℝ × ℝ → ℝ := fun p => Classical.epsilon fun y => y + p.1 * w₀ y - p.2 = 0 with hY
  have hYs : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-τ) τ → Y p + p.1 * w₀ (Y p) - p.2 = 0 := fun p hp =>
    Classical.epsilon_spec (hex p hp).exists
  have hYu : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-τ) τ → ∀ y, y + p.1 * w₀ y = p.2 → Y p = y :=
    fun p hp y hy => (hex p hp).unique (hYs p hp) (sub_eq_zero.2 hy)
  set S : Set (ℝ × ℝ) := Ioo (-τ) τ ×ˢ univ with hS
  have hSo : IsOpen S := isOpen_Ioo.prod isOpen_univ
  set DY : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p =>
    (1 + p.1 * w₀' (Y p))⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ
      - w₀ (Y p) • ContinuousLinearMap.fst ℝ ℝ ℝ) with hDY
  have hYd : ∀ p ∈ S, HasFDerivAt Y (DY p) p := by
    intro p hp
    have hp1 : p.1 ∈ Ioo (-τ) τ := hp.1
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∈ Ioo (-τ) τ :=
      continuous_fst.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hp1)
    have hO := isBigO_foot (L := L) hL hslope0 hYs p hp.1
    have hG : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.2 + q.1.1 * w₀ q.2 - q.1.2)
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
          + (p.1 • (w₀' (Y p) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
            + w₀ (Y p) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
          - (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
        (p, Y p) := by
      have h1 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.1.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
          (p, Y p) := (hasFDerivAt_fst (𝕜 := ℝ)).comp (p, Y p) hasFDerivAt_fst
      have h2 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.1.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
          (p, Y p) := (hasFDerivAt_snd (𝕜 := ℝ)).comp (p, Y p) hasFDerivAt_fst
      have h3 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => w₀ q.2)
          (w₀' (Y p) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) (p, Y p) :=
        HasDerivAt.comp_hasFDerivAt (f := Prod.snd) (h₂ := w₀) (p, Y p) (hd (Y p))
          hasFDerivAt_snd
      exact (hasFDerivAt_snd.add (h1.mul h3)).sub h2
    have hL : ∀ (v : ℝ × ℝ) (y : ℝ), (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
          + (p.1 • (w₀' (Y p) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
            + w₀ (Y p) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
          - (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
        (v, y) = (1 + p.1 * w₀' (Y p)) * y + w₀ (Y p) * v.1 - v.2 := fun v y => by
      simp
      ring
    have hL1 := hL 0 1
    simp only [mul_one, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero] at hL1
    have h := hasFDerivAt_of_implicit (Y := Y) hG hO (hev.mono fun q hq => hYs q hq)
      (hL1.trans_ne (hden _ hp1 _).ne')
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hL1, hL]
    simp only [hDY, mul_zero, zero_add, smul_apply, sub_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  have hYc : ContinuousOn Y S := fun p hp => (hYd p hp).continuousAt.continuousWithinAt
  have hY1 : ContDiffOn ℝ 1 Y S := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hSo]
    refine ⟨fun p hp => (hYd p hp).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 ?_⟩
    refine ContinuousOn.congr (f := DY) ?_ fun p hp => (hYd p hp).fderiv
    have h1 : ContinuousOn (fun p => w₀' (Y p)) S := hdc.comp_continuousOn hYc
    have h2 : ContinuousOn (fun p => w₀ (Y p)) S := hwc.comp_continuousOn hYc
    exact ((continuousOn_const.add (continuousOn_fst.mul h1)).inv₀
      fun p hp => (hden _ hp.1 _).ne').smul (continuousOn_const.sub (h2.smul continuousOn_const))
  exact ⟨Y, fun p hp => sub_eq_zero.1 (hYs p hp.1), fun p hp => hYu p hp.1, hden, hYd, hY1⟩

end PhysicsMath.Mathematics
