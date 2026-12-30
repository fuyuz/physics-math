module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Maxima of `h x - ψ x` for a function with one concave part

`ψ` is continuous on `[0, c)` and has on `(0, c)` a continuous derivative `d` that tends to `-∞`
at `0` and to `+∞` at `c`. For every `h` the function `h x - ψ x` has a maximum on `(0, c)`, and
the maximizers increase with `h`. If `d` is strictly increasing the maximizer is unique. If `d`
increases, decreases and increases again, then for exactly one `h` there are two maximizers, and
the value of the maximum has at this `h` the two maximizers as its one-sided derivatives.

## Main results
- `exists_isTiltMaximizer`, `deriv_eq_of_isTiltMaximizer`, `le_of_isTiltMaximizer`
- `existsUnique_two_maximizers`
- `hasDerivWithinAt_tiltMax_Ici`, `hasDerivWithinAt_tiltMax_Iic`
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The hypotheses on `ψ` and its derivative `d`. -/
structure IsSteepAtEnds (c : ℝ) (ψ d : ℝ → ℝ) : Prop where
  pos : 0 < c
  continuousOn : ContinuousOn ψ (Ico 0 c)
  hasDerivAt : ∀ x ∈ Ioo 0 c, HasDerivAt ψ (d x) x
  continuousOn_deriv : ContinuousOn d (Ioo 0 c)
  tendsto_zero : Tendsto d (𝓝[>] 0) atBot
  tendsto_top : Tendsto d (𝓝[<] c) atTop

variable {c h h' x y : ℝ} {ψ d : ℝ → ℝ}

/-- `x` is a maximizer of `h x - ψ x` on `(0, c)`. -/
def IsTiltMaximizer (c : ℝ) (ψ : ℝ → ℝ) (h x : ℝ) : Prop :=
  x ∈ Ioo 0 c ∧ IsMaxOn (fun y => h * y - ψ y) (Ioo 0 c) x

private theorem hasDerivAt_tilt (hs : IsSteepAtEnds c ψ d) (hx : x ∈ Ioo 0 c) :
    HasDerivAt (fun y => h * y - ψ y) (h - d x) x := by
  refine (((hasDerivAt_id x).const_mul h).sub (hs.hasDerivAt x hx)).congr_deriv ?_
  rw [mul_one]

private theorem continuousOn_tilt (hs : IsSteepAtEnds c ψ d) :
    ContinuousOn (fun y => h * y - ψ y) (Ico 0 c) :=
  (continuousOn_const.mul continuousOn_id).sub hs.continuousOn

/-- Where `d < h` the function increases. -/
private theorem tilt_lt_of_deriv_lt (hs : IsSteepAtEnds c ψ d) (hx : 0 ≤ x) (hy : y < c)
    (hxy : x < y) (hd : ∀ t ∈ Ioo x y, d t < h) : h * x - ψ x < h * y - ψ y := by
  have hsub : Icc x y ⊆ Ico 0 c := fun t ht => ⟨hx.trans ht.1, ht.2.trans_lt hy⟩
  have hint : ∀ t ∈ Ioo x y, t ∈ Ioo 0 c := fun t ht => ⟨hx.trans_lt ht.1, ht.2.trans hy⟩
  have := strictMonoOn_of_hasDerivWithinAt_pos (f := fun y => h * y - ψ y) (f' := fun t => h - d t)
    (convex_Icc x y) ((continuousOn_tilt hs).mono hsub)
    (fun t ht => by
      rw [interior_Icc] at ht ⊢
      exact (hasDerivAt_tilt hs (hint t ht)).hasDerivWithinAt)
    fun t ht => by
      rw [interior_Icc] at ht
      exact sub_pos.2 (hd t ht)
  exact this (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy

/-- Where `h < d` the function decreases. -/
private theorem tilt_lt_of_lt_deriv (hs : IsSteepAtEnds c ψ d) (hx : 0 ≤ x) (hy : y < c)
    (hxy : x < y) (hd : ∀ t ∈ Ioo x y, h < d t) : h * y - ψ y < h * x - ψ x := by
  have hsub : Icc x y ⊆ Ico 0 c := fun t ht => ⟨hx.trans ht.1, ht.2.trans_lt hy⟩
  have hint : ∀ t ∈ Ioo x y, t ∈ Ioo 0 c := fun t ht => ⟨hx.trans_lt ht.1, ht.2.trans hy⟩
  have := strictAntiOn_of_hasDerivWithinAt_neg (f := fun y => h * y - ψ y) (f' := fun t => h - d t)
    (convex_Icc x y) ((continuousOn_tilt hs).mono hsub)
    (fun t ht => by
      rw [interior_Icc] at ht ⊢
      exact (hasDerivAt_tilt hs (hint t ht)).hasDerivWithinAt)
    fun t ht => by
      rw [interior_Icc] at ht
      exact sub_neg.2 (hd t ht)
  exact this (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy

/-- A maximizer is a critical point: `d x = h`. -/
theorem deriv_eq_of_isTiltMaximizer (hs : IsSteepAtEnds c ψ d) (hm : IsTiltMaximizer c ψ h x) :
    d x = h := by
  have := (hm.2.isLocalMax (Ioo_mem_nhds hm.1.1 hm.1.2)).hasDerivAt_eq_zero
    (hasDerivAt_tilt hs hm.1)
  linarith

/-- Below `l` the values `d` are smaller than `h`, near the lower end. -/
private theorem exists_lower (hs : IsSteepAtEnds c ψ d) (h : ℝ) {l : ℝ} (hl : 0 < l) :
    ∃ u ∈ Ioo 0 l, ∀ t ∈ Ioo 0 u, d t < h := by
  have := hs.tendsto_zero.eventually_lt_atBot h
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 this
  refine ⟨min u l / 2, ⟨half_pos (lt_min hu hl), ?_⟩, fun t ht => hsub ⟨ht.1, ?_⟩⟩
  · exact (half_lt_self (lt_min hu hl)).trans_le (min_le_right _ _)
  · exact ht.2.trans ((half_lt_self (lt_min hu hl)).trans_le (min_le_left _ _))

private theorem exists_upper (hs : IsSteepAtEnds c ψ d) (h : ℝ) {l : ℝ} (hl : l < c) :
    ∃ u ∈ Ioo l c, ∀ t ∈ Ioo u c, h < d t := by
  have := hs.tendsto_top.eventually_gt_atTop h
  obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 this
  have hm : max u l < c := max_lt hu hl
  refine ⟨(max u l + c) / 2, ⟨?_, by linarith⟩, fun t ht => hsub ⟨?_, ht.2⟩⟩
  · linarith [le_max_right u l]
  · linarith [le_max_left u l, ht.1]

/-- **The maximum is attained** for every `h`. -/
theorem exists_isTiltMaximizer (hs : IsSteepAtEnds c ψ d) (h : ℝ) :
    ∃ x, IsTiltMaximizer c ψ h x := by
  obtain ⟨u, hu, hul⟩ := exists_lower hs h (half_pos hs.pos)
  obtain ⟨v, hv, hvr⟩ := exists_upper hs h (half_lt_self hs.pos)
  have huv : u ≤ v := (hu.2.trans hv.1).le
  have hsub : Icc u v ⊆ Ico 0 c := fun t ht => ⟨hu.1.le.trans ht.1, ht.2.trans_lt hv.2⟩
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 huv)
    ((continuousOn_tilt (h := h) hs).mono hsub)
  refine ⟨x, ⟨hu.1.trans_le hx.1, hx.2.trans_lt hv.2⟩, fun t ht => ?_⟩
  change h * t - ψ t ≤ h * x - ψ x
  rcases lt_or_ge t u with h1 | h1
  · refine (tilt_lt_of_deriv_lt hs ht.1.le (hsub (left_mem_Icc.2 huv)).2 h1
      fun s hs' => hul s ⟨ht.1.trans hs'.1, hs'.2⟩).le.trans (hmax (left_mem_Icc.2 huv))
  rcases le_or_gt t v with h2 | h2
  · exact hmax ⟨h1, h2⟩
  refine (tilt_lt_of_lt_deriv hs (hsub (right_mem_Icc.2 huv)).1 ht.2 h2
    fun s hs' => hvr s ⟨hs'.1, hs'.2.trans ht.2⟩).le.trans (hmax (right_mem_Icc.2 huv))

/-- **The maximizers increase with `h`.** -/
theorem le_of_isTiltMaximizer (hm : IsTiltMaximizer c ψ h x) (hm' : IsTiltMaximizer c ψ h' y)
    (hh : h < h') : x ≤ y := by
  have h1 : h * y - ψ y ≤ h * x - ψ x := hm.2 hm'.1
  have h2 : h' * x - ψ x ≤ h' * y - ψ y := hm'.2 hm.1
  by_contra hc
  nlinarith [mul_pos (sub_pos.2 hh) (sub_pos.2 (not_le.1 hc))]

/-- If `d` is strictly increasing, there is exactly one maximizer. -/
theorem existsUnique_isTiltMaximizer (hs : IsSteepAtEnds c ψ d) (hd : StrictMonoOn d (Ioo 0 c))
    (h : ℝ) : ∃! x, IsTiltMaximizer c ψ h x := by
  obtain ⟨x, hx⟩ := exists_isTiltMaximizer hs h
  refine ⟨x, hx, fun y hy => hd.injOn hy.1 hx.1 ?_⟩
  rw [deriv_eq_of_isTiltMaximizer hs hx, deriv_eq_of_isTiltMaximizer hs hy]

/-- `d` increases on `(0, r₁]`, decreases on `[r₁, r₂]` and increases on `[r₂, c)`. -/
structure HasOneConcavePart (c r₁ r₂ : ℝ) (d : ℝ → ℝ) : Prop where
  zero_lt : 0 < r₁
  lt : r₁ < r₂
  lt_top : r₂ < c
  mono_left : StrictMonoOn d (Ioc 0 r₁)
  anti : StrictAntiOn d (Icc r₁ r₂)
  mono_right : StrictMonoOn d (Ico r₂ c)

variable {r₁ r₂ : ℝ}

/-- No maximizer lies in the concave part. -/
theorem isTiltMaximizer_lt_or_lt (hs : IsSteepAtEnds c ψ d) (hd : HasOneConcavePart c r₁ r₂ d)
    (hm : IsTiltMaximizer c ψ h x) : x < r₁ ∨ r₂ < x := by
  have hdx := deriv_eq_of_isTiltMaximizer hs hm
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  rcases hc.2.lt_or_eq with h2 | h2
  · -- right of `x` the values of `d` are smaller than `h`
    have h3 := tilt_lt_of_deriv_lt (h := h) hs hm.1.1.le hd.lt_top h2 fun t ht => by
      rw [← hdx]
      exact hd.anti hc ⟨hc.1.trans ht.1.le, ht.2.le⟩ ht.1
    exact h3.not_ge (hm.2 ⟨hd.zero_lt.trans hd.lt, hd.lt_top⟩)
  · -- left of `x = r₂` the values of `d` are larger than `h`
    have h3 := tilt_lt_of_lt_deriv (h := h) hs hd.zero_lt.le hm.1.2 (h2 ▸ hd.lt) fun t ht => by
      rw [← hdx, h2]
      exact hd.anti ⟨ht.1.le, ht.2.le.trans h2.le⟩ (right_mem_Icc.2 hd.lt.le) (h2 ▸ ht.2)
    exact h3.not_ge (hm.2 ⟨hd.zero_lt, hd.lt.trans hd.lt_top⟩)

/-- Two different maximizers lie on the two sides of the concave part. -/
private theorem two_sides (hs : IsSteepAtEnds c ψ d) (hd : HasOneConcavePart c r₁ r₂ d)
    (hx : IsTiltMaximizer c ψ h x) (hy : IsTiltMaximizer c ψ h y) (hxy : x < y) :
    x < r₁ ∧ r₂ < y := by
  have hdx := deriv_eq_of_isTiltMaximizer hs hx
  have hdy := deriv_eq_of_isTiltMaximizer hs hy
  rcases isTiltMaximizer_lt_or_lt hs hd hx with h1 | h1 <;>
    rcases isTiltMaximizer_lt_or_lt hs hd hy with h2 | h2
  · exact absurd (hd.mono_left ⟨hx.1.1, h1.le⟩ ⟨hy.1.1, h2.le⟩ hxy) (by rw [hdx, hdy]; simp)
  · exact ⟨h1, h2⟩
  · exact absurd (hd.lt.trans h1 |>.trans hxy) h2.not_gt
  · exact absurd (hd.mono_right ⟨h1.le, hx.1.2⟩ ⟨h2.le, hy.1.2⟩ hxy) (by rw [hdx, hdy]; simp)

private theorem continuous_sSup_tilt (hs : IsSteepAtEnds c ψ d) {u v : ℝ} (hu : 0 ≤ u)
    (hv : v < c) :
    Continuous fun h => sSup ((fun y => h * y - ψ y) '' Icc u v) := by
  have hsub : Icc u v ⊆ Ico 0 c := fun t ht => ⟨hu.trans ht.1, ht.2.trans_lt hv⟩
  have hψ : Continuous fun y : Icc u v => ψ y := (hs.continuousOn.mono hsub).domRestrict
  have h2 : Continuous ↿(fun (h : ℝ) (y : Icc u v) => h * (y : ℝ) - ψ y) :=
    (continuous_fst.mul (continuous_subtypeVal.comp continuous_snd)).sub (hψ.comp continuous_snd)
  have h3 := (isCompact_univ (X := Icc u v)).continuous_sSup h2
  refine h3.congr fun h => ?_
  rw [image_univ]
  congr 1
  ext t
  simp [mem_image, and_comm]

/-- At `h = d r₂` the maximum over `[0, r₁]` exceeds the one over `[r₂, w]`. -/
private theorem sSup_tilt_right_lt_left (hs : IsSteepAtEnds c ψ d)
    (hd : HasOneConcavePart c r₁ r₂ d) {w : ℝ} (hr2w : r₂ < w) (hwc : w < c) :
    sSup ((fun y => d r₂ * y - ψ y) '' Icc r₂ w)
      < sSup ((fun y => d r₂ * y - ψ y) '' Icc 0 r₁) := by
  have h12 := hd.lt
  have hr1c : r₁ < c := hd.lt.trans hd.lt_top
  have hr20 : 0 < r₂ := hd.zero_lt.trans hd.lt
  obtain ⟨x, -, hxv, hxle⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.2 hd.zero_lt.le) ((continuousOn_tilt (h := d r₂) hs).mono
      fun t (ht : t ∈ Icc 0 r₁) => ⟨ht.1, ht.2.trans_lt hr1c⟩)
  obtain ⟨y, hy, hyv, -⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.2 hr2w.le) ((continuousOn_tilt (h := d r₂) hs).mono
      fun t (ht : t ∈ Icc r₂ w) => ⟨hr20.le.trans ht.1, ht.2.trans_lt hwc⟩)
  have h1 : d r₂ * r₂ - ψ r₂ < d r₂ * r₁ - ψ r₁ :=
    tilt_lt_of_lt_deriv hs hd.zero_lt.le hd.lt_top h12 fun t ht =>
      hd.anti ⟨ht.1.le, ht.2.le⟩ (right_mem_Icc.2 h12.le) ht.2
  have h2 : d r₂ * y - ψ y ≤ d r₂ * r₂ - ψ r₂ := by
    rcases hy.1.eq_or_lt with h3 | h3
    · rw [← h3]
    exact (tilt_lt_of_lt_deriv hs hr20.le (hy.2.trans_lt hwc) h3 fun t ht =>
      hd.mono_right (left_mem_Ico.2 hd.lt_top) ⟨ht.1.le, ht.2.trans (hy.2.trans_lt hwc)⟩
        ht.1).le
  have h4 := hxle r₁ (right_mem_Icc.2 hd.zero_lt.le)
  rw [hyv, hxv]
  linarith

/-- At `h = d r₁` the maximum over `[r₂, w]` exceeds the one over `[0, r₁]`. -/
private theorem sSup_tilt_left_lt_right (hs : IsSteepAtEnds c ψ d)
    (hd : HasOneConcavePart c r₁ r₂ d) {w : ℝ} (hr2w : r₂ < w) (hwc : w < c) :
    sSup ((fun y => d r₁ * y - ψ y) '' Icc 0 r₁)
      < sSup ((fun y => d r₁ * y - ψ y) '' Icc r₂ w) := by
  have h12 := hd.lt
  have hr1c : r₁ < c := hd.lt.trans hd.lt_top
  have hr20 : 0 < r₂ := hd.zero_lt.trans hd.lt
  obtain ⟨x, hx, hxv, -⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.2 hd.zero_lt.le) ((continuousOn_tilt (h := d r₁) hs).mono
      fun t (ht : t ∈ Icc 0 r₁) => ⟨ht.1, ht.2.trans_lt hr1c⟩)
  obtain ⟨y, -, hyv, hyle⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.2 hr2w.le) ((continuousOn_tilt (h := d r₁) hs).mono
      fun t (ht : t ∈ Icc r₂ w) => ⟨hr20.le.trans ht.1, ht.2.trans_lt hwc⟩)
  have h1 : d r₁ * r₁ - ψ r₁ < d r₁ * r₂ - ψ r₂ :=
    tilt_lt_of_deriv_lt hs hd.zero_lt.le hd.lt_top h12 fun t ht =>
      hd.anti (left_mem_Icc.2 h12.le) ⟨ht.1.le, ht.2.le⟩ ht.1
  have h2 : d r₁ * x - ψ x ≤ d r₁ * r₁ - ψ r₁ := by
    rcases hx.2.eq_or_lt with h3 | h3
    · rw [h3]
    exact (tilt_lt_of_deriv_lt hs hx.1 hr1c h3 fun t ht =>
      hd.mono_left ⟨hx.1.trans_lt ht.1, ht.2.le⟩ (right_mem_Ioc.2 hd.zero_lt) ht.2).le
  have h4 := hyle r₂ (left_mem_Icc.2 hr2w.le)
  rw [hyv, hxv]
  linarith

/-- For `h < d r₁` a maximizer on `[0, r₁]` lies inside. -/
private theorem mem_Ioo_of_isMaxOn_tilt_left (hs : IsSteepAtEnds c ψ d)
    (hd : HasOneConcavePart c r₁ r₂ d) (hdr : h < d r₁) (hx : x ∈ Icc 0 r₁)
    (hxle : ∀ y ∈ Icc 0 r₁, h * y - ψ y ≤ h * x - ψ x) : x ∈ Ioo 0 r₁ := by
  have hr1c : r₁ < c := hd.lt.trans hd.lt_top
  constructor
  · obtain ⟨u, hu, hul⟩ := exists_lower hs h hd.zero_lt
    refine hx.1.lt_of_ne fun h0 => ?_
    have h1 := tilt_lt_of_deriv_lt (h := h) hs le_rfl (hu.2.trans hr1c) hu.1 hul
    have h2 := hxle u ⟨hu.1.le, hu.2.le⟩
    rw [← h0] at h2
    exact h1.not_ge h2
  · refine hx.2.lt_of_ne fun h0 => ?_
    have hcd : ContinuousAt d r₁ := hs.continuousOn_deriv.continuousAt
      (Ioo_mem_nhds hd.zero_lt hr1c)
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (nhdsWithin_le_nhds (s := Iio r₁) (hcd.eventually (eventually_gt_nhds hdr)))
    set u := (max l 0 + r₁) / 2 with hu
    have hm : max l 0 < r₁ := max_lt hl hd.zero_lt
    have h1 := tilt_lt_of_lt_deriv (h := h) hs
      (x := u) (by linarith [le_max_right l 0]) hr1c (by linarith) fun t ht =>
        hsub ⟨by linarith [le_max_left l 0, ht.1], ht.2⟩
    have h2 := hxle u ⟨by linarith [le_max_right l 0], by linarith⟩
    rw [h0] at h2
    exact h1.not_ge h2

/-- For `h > d r₂` a maximizer on `[r₂, w]` lies inside, if `h < d` beyond some `v < w`. -/
private theorem mem_Ioo_of_isMaxOn_tilt_right (hs : IsSteepAtEnds c ψ d)
    (hd : HasOneConcavePart c r₁ r₂ d) (hdr : d r₂ < h) {v w : ℝ} (hv : r₂ < v) (hvw : v < w)
    (hwc : w < c) (hvr : ∀ t ∈ Ioo v c, h < d t) (hy : y ∈ Icc r₂ w)
    (hyle : ∀ z ∈ Icc r₂ w, h * z - ψ z ≤ h * y - ψ y) : y ∈ Ioo r₂ w := by
  have hr20 : 0 < r₂ := hd.zero_lt.trans hd.lt
  have hr2w : r₂ < w := hv.trans hvw
  constructor
  · refine hy.1.lt_of_ne fun h0 => ?_
    have hcd : ContinuousAt d r₂ := hs.continuousOn_deriv.continuousAt
      (Ioo_mem_nhds hr20 hd.lt_top)
    obtain ⟨l, hl, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (nhdsWithin_le_nhds (s := Ioi r₂) (hcd.eventually (eventually_lt_nhds hdr)))
    set u := (min l w + r₂) / 2 with hu
    have hm : r₂ < min l w := lt_min hl hr2w
    have h1 := tilt_lt_of_deriv_lt (h := h) hs
      (y := u) hr20.le (by linarith [min_le_right l w]) (by linarith) fun t ht =>
        hsub ⟨ht.1, by linarith [min_le_left l w, ht.2]⟩
    have h2 := hyle u ⟨by linarith, by linarith [min_le_right l w]⟩
    rw [← h0] at h2
    exact h1.not_ge h2
  · refine hy.2.lt_of_ne fun h0 => ?_
    have h1 := tilt_lt_of_lt_deriv (h := h) hs (hr20.le.trans hv.le) hwc hvw fun t ht =>
      hvr t ⟨ht.1, ht.2.trans hwc⟩
    have h2 := hyle v ⟨hv.le, hvw.le⟩
    rw [h0] at h2
    exact h1.not_ge h2

/-- **Two maximizers at exactly one `h`**: there is exactly one `h` for which `h x - ψ x` has two
different maximizers. -/
theorem existsUnique_two_maximizers (hs : IsSteepAtEnds c ψ d) (hd : HasOneConcavePart c r₁ r₂ d) :
    ∃! h, ∃ x y, x < y ∧ IsTiltMaximizer c ψ h x ∧ IsTiltMaximizer c ψ h y := by
  have h12 := hd.lt
  have hr1c : r₁ < c := hd.lt.trans hd.lt_top
  have hr20 : 0 < r₂ := hd.zero_lt.trans hd.lt
  have hd12 : d r₂ < d r₁ :=
    hd.anti (left_mem_Icc.2 h12.le) (right_mem_Icc.2 h12.le) h12
  -- beyond `v` the values of `d` exceed `d r₁`
  obtain ⟨v, hv, hvr⟩ := exists_upper hs (d r₁) hd.lt_top
  obtain ⟨w, hw⟩ : (Ioo v c).Nonempty := nonempty_Ioo.2 hv.2
  have hr2w : r₂ < w := hv.1.trans hw.1
  have hwc : w < c := hw.2
  set ML : ℝ → ℝ := fun h => sSup ((fun y => h * y - ψ y) '' Icc 0 r₁) with hML
  set MR : ℝ → ℝ := fun h => sSup ((fun y => h * y - ψ y) '' Icc r₂ w) with hMR
  have hsubL : Icc 0 r₁ ⊆ Ico 0 c := fun t ht => ⟨ht.1, ht.2.trans_lt hr1c⟩
  have hsubR : Icc r₂ w ⊆ Ico 0 c := fun t ht => ⟨hr20.le.trans ht.1, ht.2.trans_lt hwc⟩
  -- the difference of the two maxima changes its sign between `d r₂` and `d r₁`
  have hlow : MR (d r₂) - ML (d r₂) < 0 := sub_neg.2 (sSup_tilt_right_lt_left hs hd hr2w hwc)
  have hhigh : 0 < MR (d r₁) - ML (d r₁) := sub_pos.2 (sSup_tilt_left_lt_right hs hd hr2w hwc)
  have hcont : Continuous fun h => MR h - ML h :=
    (continuous_sSup_tilt hs hr20.le hwc).sub (continuous_sSup_tilt hs le_rfl hr1c)
  obtain ⟨h, hh, hzero⟩ := intermediate_value_Ioo hd12.le hcont.continuousOn
    (show (0 : ℝ) ∈ Ioo (MR (d r₂) - ML (d r₂)) (MR (d r₁) - ML (d r₁)) from ⟨hlow, hhigh⟩)
  have heq : MR h = ML h := sub_eq_zero.1 hzero
  obtain ⟨x, hx, hxv, hxle⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.2 hd.zero_lt.le) ((continuousOn_tilt (h := h) hs).mono hsubL)
  obtain ⟨y, hy, hyv, hyle⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.2 hr2w.le) ((continuousOn_tilt (h := h) hs).mono hsubR)
  -- the two maxima are inside the two parts
  obtain ⟨hx0, hx1⟩ := mem_Ioo_of_isMaxOn_tilt_left hs hd hh.2 hx hxle
  obtain ⟨hy1, hy2⟩ := mem_Ioo_of_isMaxOn_tilt_right hs hd hh.1 hv.1 hw.1 hwc
    (fun t ht => hh.2.trans (hvr t ht)) hy hyle
  have hxI : x ∈ Ioo 0 c := ⟨hx0, hx1.trans hr1c⟩
  have hyI : y ∈ Ioo 0 c := ⟨hr20.trans hy1, hy2.trans hwc⟩
  have hval : h * x - ψ x = h * y - ψ y := hxv.symm.trans (heq.symm.trans hyv)
  -- `x` is a global maximizer: the global maximizer lies in one of the two parts
  obtain ⟨m, hm⟩ := exists_isTiltMaximizer hs h
  have hmle : h * m - ψ m ≤ h * x - ψ x := by
    rcases isTiltMaximizer_lt_or_lt hs hd hm with h1 | h1
    · exact hxle m ⟨hm.1.1.le, h1.le⟩
    rw [hval]
    rcases le_or_gt m w with h2 | h2
    · exact hyle m ⟨h1.le, h2⟩
    refine (tilt_lt_of_lt_deriv hs (hr20.trans hr2w).le hm.1.2 h2 fun t ht =>
      hh.2.trans (hvr t ⟨hw.1.trans ht.1, ht.2.trans hm.1.2⟩)).le.trans
      (hyle w (right_mem_Icc.2 hr2w.le))
  have hmx : IsTiltMaximizer c ψ h x := ⟨hxI, fun t ht => (hm.2 ht).trans hmle⟩
  have hmy : IsTiltMaximizer c ψ h y :=
    ⟨hyI, fun t ht => (hm.2 ht).trans (hmle.trans_eq hval)⟩
  refine ⟨h, ⟨x, y, hx1.trans (h12.trans hy1), hmx, hmy⟩, ?_⟩
  rintro h' ⟨x', y', hxy', hmx', hmy'⟩
  obtain ⟨h1', h2'⟩ := two_sides hs hd hmx' hmy' hxy'
  rcases lt_trichotomy h' h with h3 | h3 | h3
  · have := le_of_isTiltMaximizer hmy' hmx h3
    linarith
  · exact h3
  · have := le_of_isTiltMaximizer hmy hmx' h3
    linarith

/-- At the `h` with two maximizers there are no others. -/
theorem eq_or_eq_of_isTiltMaximizer (hs : IsSteepAtEnds c ψ d) (hd : HasOneConcavePart c r₁ r₂ d)
    {z : ℝ} (hx : IsTiltMaximizer c ψ h x) (hy : IsTiltMaximizer c ψ h y) (hxy : x < y)
    (hz : IsTiltMaximizer c ψ h z) : z = x ∨ z = y := by
  obtain ⟨h1, h2⟩ := two_sides hs hd hx hy hxy
  rcases lt_trichotomy z x with h3 | h3 | h3
  · have := (two_sides hs hd hz hx h3).2
    linarith [hd.lt]
  · exact Or.inl h3
  · have h4 := (two_sides hs hd hx hz h3).2
    rcases lt_trichotomy z y with h5 | h5 | h5
    · have := (two_sides hs hd hz hy h5).1
      linarith [hd.lt]
    · exact Or.inr h5
    · have := (two_sides hs hd hy hz h5).1
      linarith [hd.lt]

/-! ### The value of the maximum -/

/-- The maximum of `h x - ψ x` over `(0, c)`. -/
noncomputable def tiltMax (c : ℝ) (ψ : ℝ → ℝ) (h : ℝ) : ℝ :=
  sSup ((fun y => h * y - ψ y) '' Ioo 0 c)

theorem tiltMax_eq (hm : IsTiltMaximizer c ψ h x) : tiltMax c ψ h = h * x - ψ x :=
  IsGreatest.csSup_eq ⟨mem_image_of_mem (fun y => h * y - ψ y) hm.1,
    forall_mem_image.2 fun _ hy => hm.2 hy⟩

private theorem tiltMax_add_le (hs : IsSteepAtEnds c ψ d) (hm : IsTiltMaximizer c ψ h x)
    (h' : ℝ) : tiltMax c ψ h + (h' - h) * x ≤ tiltMax c ψ h' := by
  obtain ⟨y, hy⟩ := exists_isTiltMaximizer hs h'
  rw [tiltMax_eq hm, tiltMax_eq hy]
  have : h' * x - ψ x ≤ h' * y - ψ y := hy.2 hm.1
  linarith

/-- **The right derivative of the maximum** is the largest maximizer, if `d` increases strictly
from it on. -/
theorem hasDerivWithinAt_tiltMax_Ici (hs : IsSteepAtEnds c ψ d) {r : ℝ}
    (hr : StrictMonoOn d (Ico r c)) (hm : IsTiltMaximizer c ψ h x) (hrx : r < x) :
    HasDerivWithinAt (tiltMax c ψ) x (Ici h) h := by
  have hsel : ∀ t, ∃ y, IsTiltMaximizer c ψ t y := fun t => exists_isTiltMaximizer hs t
  choose sel hsel using hsel
  have hlim : Tendsto sel (𝓝[>] h) (𝓝 x) := by
    refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
    · exact eventually_nhdsWithin_of_forall fun t ht =>
        hu.trans_le (le_of_isTiltMaximizer hm (hsel t) ht)
    set u' := (x + min u c) / 2 with hu'
    have h1 : x < min u c := lt_min hu hm.1.2
    have h2 : x < u' := by linarith
    have h3 : u' < c := by linarith [min_le_right u c]
    have h4 : h < d u' := by
      rw [← deriv_eq_of_isTiltMaximizer hs hm]
      exact hr ⟨hrx.le, hm.1.2⟩ ⟨(hrx.trans h2).le, h3⟩ h2
    filter_upwards [Ioo_mem_nhdsGT h4] with t ht
    have h5 : x ≤ sel t := le_of_isTiltMaximizer hm (hsel t) ht.1
    have h6 : sel t < u' := by
      by_contra hc
      rw [not_lt] at hc
      have h7 := hr.monotoneOn ⟨(hrx.trans h2).le, h3⟩
        ⟨(hrx.le.trans h5), (hsel t).1.2⟩ hc
      rw [deriv_eq_of_isTiltMaximizer hs (hsel t)] at h7
      exact (ht.2.trans_le h7).false
    linarith [min_le_left u c]
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun t ht => ?_
    have h1 := tiltMax_add_le hs hm t
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 ht)]
    linarith
  · refine eventually_nhdsWithin_of_forall fun t ht => ?_
    have h1 := tiltMax_add_le hs (hsel t) h
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 ht)]
    linarith

/-- **The left derivative of the maximum** is the smallest maximizer, if `d` increases strictly
up to it. -/
theorem hasDerivWithinAt_tiltMax_Iic (hs : IsSteepAtEnds c ψ d) {r : ℝ}
    (hr : StrictMonoOn d (Ioc 0 r)) (hm : IsTiltMaximizer c ψ h x) (hxr : x < r) :
    HasDerivWithinAt (tiltMax c ψ) x (Iic h) h := by
  have hsel : ∀ t, ∃ y, IsTiltMaximizer c ψ t y := fun t => exists_isTiltMaximizer hs t
  choose sel hsel using hsel
  have hlim : Tendsto sel (𝓝[<] h) (𝓝 x) := by
    refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
    swap
    · exact eventually_nhdsWithin_of_forall fun t ht =>
        (le_of_isTiltMaximizer (hsel t) hm ht).trans_lt hu
    set u' := (max u 0 + x) / 2 with hu'
    have h1 : max u 0 < x := max_lt hu hm.1.1
    have h2 : u' < x := by linarith
    have h3 : 0 < u' := by linarith [le_max_right u 0, hm.1.1]
    have h4 : d u' < h := by
      rw [← deriv_eq_of_isTiltMaximizer hs hm]
      exact hr ⟨h3, (h2.trans hxr).le⟩ ⟨hm.1.1, hxr.le⟩ h2
    filter_upwards [Ioo_mem_nhdsLT h4] with t ht
    have h5 : sel t ≤ x := le_of_isTiltMaximizer (hsel t) hm ht.2
    have h6 : u' < sel t := by
      by_contra hc
      rw [not_lt] at hc
      have h7 := hr.monotoneOn ⟨(hsel t).1.1, h5.trans hxr.le⟩ ⟨h3, (h2.trans hxr).le⟩ hc
      rw [deriv_eq_of_isTiltMaximizer hs (hsel t)] at h7
      exact (ht.1.trans_le h7).false
    linarith [le_max_left u 0]
  rw [← hasDerivWithinAt_Iio_iff_Iic, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun t ht => ?_
    have h1 := tiltMax_add_le hs (hsel t) h
    rw [slope_def_field, le_div_iff_of_neg (sub_neg.2 ht)]
    linarith
  · refine eventually_nhdsWithin_of_forall fun t ht => ?_
    have h1 := tiltMax_add_le hs hm t
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.2 ht)]
    linarith

end PhysicsMath.Mathematics
