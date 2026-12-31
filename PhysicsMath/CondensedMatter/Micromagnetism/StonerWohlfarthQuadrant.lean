module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The energy of Stoner and Wohlfarth in one quadrant

The critical points and local minima of `e(φ) = ½ sin² φ - a cos φ - b sin φ` for `0 < φ < π/2`,
for the four patterns of signs of `a` and `b`. With `G = b / sin φ - a / cos φ` the derivative is
`sin φ cos φ (1 - G)`. `StonerWohlfarth.lean` puts the four quadrants of a period together.

## Physical assumptions
The energy `e` is an input that describes the model: uniform magnetization, uniaxial anisotropy.

## Main results
- `quadrant_pos_pos`: one critical point, a minimum
- `quadrant_neg_neg`: one critical point, not a minimum
- `quadrantCritical_pos_neg`: none
- `quadrant_neg_pos_pair`, `quadrantCritical_neg_pos_empty`: two or none, inside and outside the
  astroid

## References
- E. C. Stoner, E. P. Wohlfarth, *A mechanism of magnetic hysteresis in heterogeneous alloys*,
  Philos. Trans. R. Soc. Lond. A **240**, 599 (1948)
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The **energy of Stoner and Wohlfarth**, `½ sin² θ - h_∥ cos θ - h_⊥ sin θ`. -/
noncomputable def stonerWohlfarth (hpar hperp θ : ℝ) : ℝ :=
  sin θ ^ 2 / 2 - hpar * cos θ - hperp * sin θ

theorem hasDerivAt_stonerWohlfarth (p q θ : ℝ) :
    HasDerivAt (stonerWohlfarth p q) (sin θ * cos θ + p * sin θ - q * cos θ) θ := by
  have h := ((((hasDerivAt_sin θ).pow 2).div_const 2).sub ((hasDerivAt_cos θ).const_mul p)).sub
    ((hasDerivAt_sin θ).const_mul q)
  refine h.congr_deriv ?_
  push_cast
  ring

theorem deriv_stonerWohlfarth (p q θ : ℝ) :
    deriv (stonerWohlfarth p q) θ = sin θ * cos θ + p * sin θ - q * cos θ :=
  (hasDerivAt_stonerWohlfarth p q θ).deriv

/-! ### One quadrant -/

/-- The critical points of the energy in the first quadrant. -/
def quadrantCritical (a b : ℝ) : Set ℝ :=
  {φ | φ ∈ Ioo 0 (π / 2) ∧ deriv (stonerWohlfarth a b) φ = 0}

/-- The local minima of the energy in the first quadrant. -/
def quadrantMinima (a b : ℝ) : Set ℝ :=
  {φ | φ ∈ Ioo 0 (π / 2) ∧ IsLocalMin (stonerWohlfarth a b) φ}

/-- `G(φ) = b / sin φ - a / cos φ`, with `e' = sin φ cos φ (1 - G)`. -/
noncomputable def quadrantG (a b φ : ℝ) : ℝ := b / sin φ - a / cos φ

private theorem sin_cos_pos {φ : ℝ} (h : φ ∈ Ioo 0 (π / 2)) : 0 < sin φ ∧ 0 < cos φ :=
  ⟨sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, pi_pos]),
    cos_pos_of_mem_Ioo ⟨by linarith [h.1, pi_pos], h.2⟩⟩

private theorem deriv_eq_mul (a b : ℝ) {φ : ℝ} (h : φ ∈ Ioo 0 (π / 2)) :
    deriv (stonerWohlfarth a b) φ = sin φ * cos φ * (1 - quadrantG a b φ) := by
  obtain ⟨hs, hc⟩ := sin_cos_pos h
  rw [deriv_stonerWohlfarth, quadrantG]
  field_simp
  ring

private theorem deriv_eq_zero_iff_G (a b : ℝ) {φ : ℝ} (h : φ ∈ Ioo 0 (π / 2)) :
    deriv (stonerWohlfarth a b) φ = 0 ↔ quadrantG a b φ = 1 := by
  obtain ⟨hs, hc⟩ := sin_cos_pos h
  rw [deriv_eq_mul a b h, mul_eq_zero, or_iff_right (mul_pos hs hc).ne', sub_eq_zero, eq_comm]

private theorem hasDerivAt_G (a b : ℝ) {φ : ℝ} (h : φ ∈ Ioo 0 (π / 2)) :
    HasDerivAt (quadrantG a b) (-(b * cos φ / sin φ ^ 2) - a * sin φ / cos φ ^ 2) φ := by
  obtain ⟨hs, hc⟩ := sin_cos_pos h
  have h1 := ((hasDerivAt_const φ b).div (hasDerivAt_sin φ) hs.ne').sub
    ((hasDerivAt_const φ a).div (hasDerivAt_cos φ) hc.ne')
  refine h1.congr_deriv ?_
  field_simp
  ring

private theorem continuousOn_G (a b : ℝ) {s : Set ℝ} (hs : s ⊆ Ioo 0 (π / 2)) :
    ContinuousOn (quadrantG a b) s := fun _ h =>
  (hasDerivAt_G a b (hs h)).continuousAt.continuousWithinAt

/-- A sign change of `e'` from negative to positive gives a local minimum. -/
private theorem isLocalMin_of_sign (a b : ℝ) {l c r : ℝ} (hlc : l < c) (hcr : c < r)
    (hneg : ∀ x ∈ Ioo l c, deriv (stonerWohlfarth a b) x < 0)
    (hpos : ∀ x ∈ Ioo c r, 0 < deriv (stonerWohlfarth a b) x) :
    IsLocalMin (stonerWohlfarth a b) c := by
  have hc : ∀ s, ContinuousOn (stonerWohlfarth a b) s := fun s x _ =>
    (hasDerivAt_stonerWohlfarth a b x).continuousAt.continuousWithinAt
  have h1 : StrictAntiOn (stonerWohlfarth a b) (Ioc l c) :=
    strictAntiOn_of_deriv_neg (convex_Ioc l c) (hc _) fun x hx => by
      rw [interior_Ioc] at hx
      exact hneg x hx
  have h2 : StrictMonoOn (stonerWohlfarth a b) (Ico c r) :=
    strictMonoOn_of_deriv_pos (convex_Ico c r) (hc _) fun x hx => by
      rw [interior_Ico] at hx
      exact hpos x hx
  filter_upwards [Ioo_mem_nhds hlc hcr] with x hx
  rcases lt_trichotomy x c with h | h | h
  · exact (h1 ⟨hx.1, h.le⟩ ⟨hlc, le_rfl⟩ h).le
  · rw [h]
  · exact (h2 ⟨le_rfl, hcr⟩ ⟨h.le, hx.2⟩ h).le

/-- A sign change of `e'` from positive to negative excludes a local minimum. -/
private theorem not_isLocalMin_of_sign (a b : ℝ) {c r : ℝ} (hcr : c < r)
    (hneg : ∀ x ∈ Ioo c r, deriv (stonerWohlfarth a b) x < 0) :
    ¬IsLocalMin (stonerWohlfarth a b) c := by
  intro hmin
  have hc : ContinuousOn (stonerWohlfarth a b) (Ico c r) := fun x _ =>
    (hasDerivAt_stonerWohlfarth a b x).continuousAt.continuousWithinAt
  have h1 : StrictAntiOn (stonerWohlfarth a b) (Ico c r) :=
    strictAntiOn_of_deriv_neg (convex_Ico c r) hc fun x hx => by
      rw [interior_Ico] at hx
      exact hneg x hx
  have h2 : ∀ᶠ x in 𝓝[>] c, stonerWohlfarth a b c ≤ stonerWohlfarth a b x :=
    hmin.filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ x in 𝓝[>] c, x ∈ Ioo c r := Ioo_mem_nhdsGT hcr
  obtain ⟨x, hx1, hx2⟩ := (h2.and h3).exists
  exact absurd (h1 ⟨le_rfl, hcr⟩ ⟨hx2.1.le, hx2.2⟩ hx2.1) (not_lt.2 hx1)

theorem quadrantMinima_subset (a b : ℝ) : quadrantMinima a b ⊆ quadrantCritical a b :=
  fun _ h => ⟨h.1, h.2.deriv_eq_zero⟩

private theorem pi_div_two_pos' : (0 : ℝ) < π / 2 := by positivity

/-! ### The limits of `G` at the ends of the quadrant -/

private theorem tendsto_sin_zero : Tendsto sin (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using continuous_sin.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  · filter_upwards [Ioo_mem_nhdsGT pi_div_two_pos'] with x hx using (sin_cos_pos hx).1

private theorem tendsto_cos_pi_div_two : Tendsto cos (𝓝[<] (π / 2)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using continuous_cos.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (π / 2)) (a := π / 2))
  · filter_upwards [Ioo_mem_nhdsLT pi_div_two_pos'] with x hx using (sin_cos_pos hx).2

/-- Near `0` the term `b / sin φ` dominates: `quadrantG → ±∞` with the sign of `b`. -/
private theorem eventually_G_zero (a b C : ℝ) (hb : 0 < b) :
    (∀ᶠ φ in 𝓝[>] 0, C < quadrantG a b φ) ∧ ∀ᶠ φ in 𝓝[>] 0, quadrantG a (-b) φ < C := by
  have h1 : Tendsto (fun φ => b / sin φ) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp tendsto_sin_zero).const_mul_atTop hb
  have h2 : Tendsto (fun φ => -(a / cos φ)) (𝓝[>] 0) (𝓝 (-(a / cos 0))) :=
    ((continuousAt_const.div continuous_cos.continuousAt (by simp)).neg).tendsto.mono_left
      nhdsWithin_le_nhds
  have h3 := h1.atTop_add h2
  have h4 : Tendsto (fun φ => -(b / sin φ) - a / cos φ) (𝓝[>] 0) atBot := by
    simp only [sub_eq_add_neg]
    exact (tendsto_neg_atTop_atBot.comp h1).atBot_add h2
  refine ⟨?_, ?_⟩
  · filter_upwards [h3.eventually_gt_atTop C] with φ h
    rwa [quadrantG, sub_eq_add_neg]
  · filter_upwards [h4.eventually_lt_atBot C] with φ h
    rwa [quadrantG, neg_div]

/-- Near `π/2` the term `-a / cos φ` dominates. -/
private theorem eventually_G_pi_div_two (a b C : ℝ) (ha : 0 < a) :
    (∀ᶠ φ in 𝓝[<] (π / 2), quadrantG a b φ < C) ∧ ∀ᶠ φ in 𝓝[<] (π / 2), C < quadrantG (-a) b φ := by
  have h1 : Tendsto (fun φ => a / cos φ) (𝓝[<] (π / 2)) atTop := by
    simp only [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp tendsto_cos_pi_div_two).const_mul_atTop ha
  have h2 : Tendsto (fun φ => b / sin φ) (𝓝[<] (π / 2)) (𝓝 (b / sin (π / 2))) :=
    (continuousAt_const.div continuous_sin.continuousAt (by simp)).tendsto.mono_left
      nhdsWithin_le_nhds
  have h3 := h2.add_atBot (tendsto_neg_atTop_atBot.comp h1)
  have h4 := h2.add_atTop h1
  refine ⟨?_, ?_⟩
  · filter_upwards [h3.eventually_lt_atBot C] with φ h
    rwa [quadrantG, sub_eq_add_neg]
  · filter_upwards [h4.eventually_gt_atTop C] with φ h
    rwa [quadrantG, neg_div, sub_neg_eq_add]

private theorem exists_near_zero {P : ℝ → Prop} (h : ∀ᶠ φ in 𝓝[>] 0, P φ) {u : ℝ} (hu : 0 < u) :
    ∃ x ∈ Ioo 0 u, P x := by
  have h' : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 u := Ioo_mem_nhdsGT hu
  obtain ⟨x, hx, hP⟩ := (h'.and h).exists
  exact ⟨x, hx, hP⟩

private theorem exists_near_pi_div_two {P : ℝ → Prop} (h : ∀ᶠ φ in 𝓝[<] (π / 2), P φ) {l : ℝ}
    (hl : l < π / 2) : ∃ x ∈ Ioo l (π / 2), P x := by
  have h' : ∀ᶠ x in 𝓝[<] (π / 2), x ∈ Ioo l (π / 2) := Ioo_mem_nhdsLT hl
  obtain ⟨x, hx, hP⟩ := (h'.and h).exists
  exact ⟨x, hx, hP⟩

/-! ### The four patterns of signs -/

/-- The field along the axis points into the quadrant and the field across it out of it: no
critical point. -/
theorem quadrantCritical_pos_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    quadrantCritical a (-b) = ∅ := by
  refine eq_empty_of_forall_notMem fun φ ⟨hφ, h⟩ => ?_
  obtain ⟨hs, hc⟩ := sin_cos_pos hφ
  rw [deriv_eq_zero_iff_G _ _ hφ, quadrantG, neg_div] at h
  linarith [div_pos ha hc, div_pos hb hs]

theorem quadrant_pos_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c, quadrantCritical a b = {c} ∧ quadrantMinima a b = {c} := by
  have hanti : StrictAntiOn (quadrantG a b) (Ioo 0 (π / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (continuousOn_G a b subset_rfl)
      fun x hx => ?_
    rw [interior_Ioo] at hx
    obtain ⟨hs, hc⟩ := sin_cos_pos hx
    rw [(hasDerivAt_G a b hx).deriv]
    have h1 : 0 < b * cos x / sin x ^ 2 := by positivity
    have h2 : 0 < a * sin x / cos x ^ 2 := by positivity
    linarith
  obtain ⟨x, hx, hxG⟩ := exists_near_zero (eventually_G_zero a b 1 hb).1 pi_div_two_pos'
  obtain ⟨y, hy, hyG⟩ := exists_near_pi_div_two (eventually_G_pi_div_two a b 1 ha).1 hx.2
  have hsub : Icc x y ⊆ Ioo 0 (π / 2) := fun z hz => ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  obtain ⟨c, hc, hcG⟩ := intermediate_value_Icc' hy.1.le (continuousOn_G a b hsub)
    ⟨hyG.le, hxG.le⟩
  have hcI := hsub hc
  have hS : quadrantCritical a b = {c} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨hcI, (deriv_eq_zero_iff_G _ _ hcI).2 hcG⟩, ?_⟩
    rintro d ⟨hd, hd0⟩
    exact hanti.injOn hd hcI (((deriv_eq_zero_iff_G _ _ hd).1 hd0).trans hcG.symm)
  have hmin : IsLocalMin (stonerWohlfarth a b) c := by
    refine isLocalMin_of_sign a b hcI.1 hcI.2 (fun z hz => ?_) fun z hz => ?_
    · have hzI : z ∈ Ioo 0 (π / 2) := ⟨hz.1, hz.2.trans hcI.2⟩
      obtain ⟨hs, hc'⟩ := sin_cos_pos hzI
      rw [deriv_eq_mul _ _ hzI]
      refine mul_neg_of_pos_of_neg (mul_pos hs hc') ?_
      rw [sub_neg, ← hcG]
      exact hanti hzI hcI hz.2
    · have hzI : z ∈ Ioo 0 (π / 2) := ⟨hcI.1.trans hz.1, hz.2⟩
      obtain ⟨hs, hc'⟩ := sin_cos_pos hzI
      rw [deriv_eq_mul _ _ hzI]
      refine mul_pos (mul_pos hs hc') ?_
      rw [sub_pos, ← hcG]
      exact hanti hcI hzI hz.1
  refine ⟨c, hS, Subset.antisymm ((quadrantMinima_subset a b).trans hS.subset) ?_⟩
  rw [singleton_subset_iff]
  exact ⟨hcI, hmin⟩

theorem quadrant_neg_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c, quadrantCritical (-a) (-b) = {c} ∧ quadrantMinima (-a) (-b) = ∅ := by
  have hmono : StrictMonoOn (quadrantG (-a) (-b)) (Ioo 0 (π / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_G _ _ subset_rfl)
      fun x hx => ?_
    rw [interior_Ioo] at hx
    obtain ⟨hs, hc⟩ := sin_cos_pos hx
    rw [(hasDerivAt_G _ _ hx).deriv]
    have h1 : 0 < b * cos x / sin x ^ 2 := by positivity
    have h2 : 0 < a * sin x / cos x ^ 2 := by positivity
    have e : -(-b * cos x / sin x ^ 2) - -a * sin x / cos x ^ 2
        = b * cos x / sin x ^ 2 + a * sin x / cos x ^ 2 := by ring
    rw [e]
    exact add_pos h1 h2
  obtain ⟨x, hx, hxG⟩ := exists_near_zero (eventually_G_zero (-a) b 1 hb).2 pi_div_two_pos'
  obtain ⟨y, hy, hyG⟩ := exists_near_pi_div_two (eventually_G_pi_div_two a (-b) 1 ha).2 hx.2
  have hsub : Icc x y ⊆ Ioo 0 (π / 2) := fun z hz => ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  obtain ⟨c, hc, hcG⟩ := intermediate_value_Icc hy.1.le (continuousOn_G _ _ hsub)
    ⟨hxG.le, hyG.le⟩
  have hcI := hsub hc
  have hS : quadrantCritical (-a) (-b) = {c} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨hcI, (deriv_eq_zero_iff_G _ _ hcI).2 hcG⟩, ?_⟩
    rintro d ⟨hd, hd0⟩
    exact hmono.injOn hd hcI (((deriv_eq_zero_iff_G _ _ hd).1 hd0).trans hcG.symm)
  refine ⟨c, hS, eq_empty_of_forall_notMem fun d hd => ?_⟩
  have hdc : d = c := by
    have := quadrantMinima_subset _ _ hd
    rwa [hS] at this
  refine not_isLocalMin_of_sign (-a) (-b) hcI.2 (fun z hz => ?_) (hdc ▸ hd.2)
  have hzI : z ∈ Ioo 0 (π / 2) := ⟨hcI.1.trans hz.1, hz.2⟩
  obtain ⟨hs, hc'⟩ := sin_cos_pos hzI
  rw [deriv_eq_mul _ _ hzI]
  refine mul_neg_of_pos_of_neg (mul_pos hs hc') ?_
  rw [sub_neg, ← hcG]
  exact hmono hcI hzI hz.1

/-! ### The quadrant with two critical points -/

/-- For `p, q > 0` and a point of the unit circle in the first quadrant,
`(p² + q²)^(3/2) ≤ p³ / s + q³ / c`. -/
private theorem le_div_add_div {p q s c : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hc : 0 < c)
    (h : s ^ 2 + c ^ 2 = 1) :
    √(p ^ 2 + q ^ 2) ^ 3 ≤ p ^ 3 / s + q ^ 3 / c := by
  set r := √(p ^ 2 + q ^ 2) with hr
  have hr0 : 0 < r := sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = p ^ 2 + q ^ 2 := sq_sqrt (by positivity)
  have hcs : p * s + q * c ≤ r := by
    nlinarith [sq_nonneg (p * c - q * s), mul_pos hp hs, mul_pos hq hc]
  have h1 : r ^ 4 ≤ (p ^ 3 / s + q ^ 3 / c) * (p * s + q * c) := by
    have e : (p ^ 3 / s + q ^ 3 / c) * (p * s + q * c) - (p ^ 2 + q ^ 2) ^ 2
        = p * q * (p * c - q * s) ^ 2 / (s * c) := by
      field_simp
      ring
    have : 0 ≤ p * q * (p * c - q * s) ^ 2 / (s * c) := by positivity
    have e2 : r ^ 4 = (p ^ 2 + q ^ 2) ^ 2 := by
      rw [← hr2]
      ring
    linarith
  have h2 : r ^ 3 * r ≤ (p ^ 3 / s + q ^ 3 / c) * r := by
    have h3 : 0 ≤ p ^ 3 / s + q ^ 3 / c := by positivity
    calc r ^ 3 * r = r ^ 4 := by ring
      _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs h3
  exact le_of_mul_le_mul_right h2 hr0

/-- The sign of `G'` for the pattern with two critical points. -/
private theorem hasDerivAt_G_neg_pos (p q : ℝ) {φ : ℝ} (h : φ ∈ Ioo 0 (π / 2)) :
    HasDerivAt (quadrantG (-q ^ 3) (p ^ 3))
      (((q * sin φ) ^ 3 - (p * cos φ) ^ 3) / (sin φ ^ 2 * cos φ ^ 2)) φ := by
  obtain ⟨hs, hc⟩ := sin_cos_pos h
  refine (hasDerivAt_G _ _ h).congr_deriv ?_
  field_simp
  ring

private theorem exists_min_of_G {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∃ φs ∈ Ioo 0 (π / 2), quadrantG (-q ^ 3) (p ^ 3) φs = √(p ^ 2 + q ^ 2) ^ 3 ∧
      StrictAntiOn (quadrantG (-q ^ 3) (p ^ 3)) (Ioc 0 φs) ∧
      StrictMonoOn (quadrantG (-q ^ 3) (p ^ 3)) (Ico φs (π / 2)) := by
  set φs := arctan (p / q) with hφs
  have hI : φs ∈ Ioo 0 (π / 2) :=
    ⟨by
      rw [hφs, ← arctan_zero]
      exact arctan_strictMono (div_pos hp hq), arctan_lt_pi_div_two _⟩
  obtain ⟨hs, hc⟩ := sin_cos_pos hI
  set r := √(p ^ 2 + q ^ 2) with hr
  have hr0 : 0 < r := sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = p ^ 2 + q ^ 2 := sq_sqrt (by positivity)
  have h1 : √(1 + (p / q) ^ 2) = r / q := by
    rw [hr, eq_div_iff hq.ne']
    conv_lhs => rw [← sqrt_sq hq.le]
    rw [← sqrt_mul (by positivity), sqrt_sq hq.le]
    congr 1
    field_simp
    ring
  have hsin : sin φs = p / r := by
    rw [hφs, sin_arctan, h1]
    field_simp
  have hcos : cos φs = q / r := by
    rw [hφs, cos_arctan, h1, one_div_div]
  have hval : quadrantG (-q ^ 3) (p ^ 3) φs = r ^ 3 := by
    rw [quadrantG, hsin, hcos]
    field_simp
    linear_combination -hr2
  -- the sign of `q sin φ - p cos φ`
  have hsign : ∀ x ∈ Ioo 0 (π / 2), q * sin x - p * cos x = r * sin (x - φs) := by
    intro x _
    rw [sin_sub, hsin, hcos]
    field_simp
  have hcube : ∀ y z : ℝ, y < z → y ^ 3 < z ^ 3 := fun y z h =>
    (show Odd 3 by decide).strictMono_pow h
  refine ⟨φs, hI, hval, ?_, ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (continuousOn_G _ _ fun x hx => ⟨hx.1, hx.2.trans_lt hI.2⟩) fun x hx => ?_
    rw [interior_Ioc] at hx
    have hxI : x ∈ Ioo 0 (π / 2) := ⟨hx.1, hx.2.trans hI.2⟩
    obtain ⟨hs', hc'⟩ := sin_cos_pos hxI
    rw [(hasDerivAt_G_neg_pos p q hxI).deriv]
    refine div_neg_of_neg_of_pos (sub_neg.2 (hcube _ _ (sub_neg.1 ?_))) (by positivity)
    rw [hsign x hxI]
    refine mul_neg_of_pos_of_neg hr0 (sin_neg_of_neg_of_neg_pi_lt (sub_neg.2 hx.2) ?_)
    linarith [hx.1, hI.2, pi_pos]
  · refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (continuousOn_G _ _ fun x hx => ⟨hI.1.trans_le hx.1, hx.2⟩) fun x hx => ?_
    rw [interior_Ico] at hx
    have hxI : x ∈ Ioo 0 (π / 2) := ⟨hI.1.trans hx.1, hx.2⟩
    obtain ⟨hs', hc'⟩ := sin_cos_pos hxI
    rw [(hasDerivAt_G_neg_pos p q hxI).deriv]
    refine div_pos (sub_pos.2 (hcube _ _ (sub_pos.1 ?_))) (by positivity)
    rw [hsign x hxI]
    refine mul_pos hr0 (sin_pos_of_pos_of_lt_pi (sub_pos.2 hx.1) ?_)
    linarith [hx.2, hI.1, pi_pos]

/-- Outside the astroid the quadrant of this pattern has no critical point. -/
theorem quadrantCritical_neg_pos_empty {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : 1 < p ^ 2 + q ^ 2) :
    quadrantCritical (-q ^ 3) (p ^ 3) = ∅ := by
  refine eq_empty_of_forall_notMem fun φ ⟨hφ, h0⟩ => ?_
  obtain ⟨hs, hc⟩ := sin_cos_pos hφ
  rw [deriv_eq_zero_iff_G _ _ hφ, quadrantG, neg_div, sub_neg_eq_add] at h0
  have h1 := le_div_add_div hp hq hs hc (sin_sq_add_cos_sq φ)
  have h2 : 1 < √(p ^ 2 + q ^ 2) := by
    rw [← sqrt_one]
    exact sqrt_lt_sqrt zero_le_one h
  linarith [one_lt_pow₀ h2 (n := 3) (by norm_num)]

/-- Inside the astroid it has a minimum followed by a maximum. -/
theorem quadrant_neg_pos_pair {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p ^ 2 + q ^ 2 < 1) :
    ∃ c d, c < d ∧ quadrantCritical (-q ^ 3) (p ^ 3) = {c, d} ∧
        quadrantMinima (-q ^ 3) (p ^ 3) = {c} := by
  obtain ⟨φs, hI, hval, hanti, hmono⟩ := exists_min_of_G hp hq
  have hlt : quadrantG (-q ^ 3) (p ^ 3) φs < 1 := by
    have h1 : √(p ^ 2 + q ^ 2) < 1 := by
      rw [← sqrt_one]
      exact sqrt_lt_sqrt (by positivity) h
    rw [hval]
    exact pow_lt_one₀ (sqrt_nonneg _) h1 (by norm_num)
  have hp3 : (0 : ℝ) < p ^ 3 := by positivity
  have hq3 : (0 : ℝ) < q ^ 3 := by positivity
  obtain ⟨x, hx, hxG⟩ := exists_near_zero (eventually_G_zero (-q ^ 3) _ 1 hp3).1 hI.1
  obtain ⟨y, hy, hyG⟩ := exists_near_pi_div_two (eventually_G_pi_div_two _ (p ^ 3) 1 hq3).2 hI.2
  have hsub₁ : Icc x φs ⊆ Ioo 0 (π / 2) := fun z hz => ⟨hx.1.trans_le hz.1, hz.2.trans_lt hI.2⟩
  have hsub₂ : Icc φs y ⊆ Ioo 0 (π / 2) := fun z hz => ⟨hI.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  obtain ⟨c, hc, hcG⟩ := intermediate_value_Icc' hx.2.le (continuousOn_G _ _ hsub₁)
    ⟨hlt.le, hxG.le⟩
  obtain ⟨d, hd, hdG⟩ := intermediate_value_Icc hy.1.le (continuousOn_G _ _ hsub₂)
    ⟨hlt.le, hyG.le⟩
  have hcφ : c < φs := lt_of_le_of_ne hc.2 fun e => hlt.ne (e ▸ hcG)
  have hφd : φs < d := lt_of_le_of_ne hd.1 fun e => hlt.ne (e ▸ hdG)
  have hcI := hsub₁ hc
  have hdI := hsub₂ hd
  have hc' : c ∈ Ioc 0 φs := ⟨hcI.1, hcφ.le⟩
  have hd' : d ∈ Ico φs (π / 2) := ⟨hφd.le, hdI.2⟩
  have hS : quadrantCritical (-q ^ 3) (p ^ 3) = {c, d} := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz, hz0⟩
      have hzG := (deriv_eq_zero_iff_G _ _ hz).1 hz0
      rcases le_total z φs with h2 | h2
      · exact Or.inl (hanti.injOn ⟨hz.1, h2⟩ hc' (hzG.trans hcG.symm))
      · exact Or.inr (hmono.injOn ⟨h2, hz.2⟩ hd' (hzG.trans hdG.symm))
    · rintro z (rfl | rfl)
      · exact ⟨hcI, (deriv_eq_zero_iff_G _ _ hcI).2 hcG⟩
      · exact ⟨hdI, (deriv_eq_zero_iff_G _ _ hdI).2 hdG⟩
  have hbetween : ∀ z ∈ Ioo c d, quadrantG (-q ^ 3) (p ^ 3) z < 1 := fun z hz => by
    rcases le_total z φs with h2 | h2
    · rw [← hcG]
      exact hanti hc' ⟨hcI.1.trans hz.1, h2⟩ hz.1
    · rw [← hdG]
      exact hmono ⟨h2, hz.2.trans hdI.2⟩ hd' hz.2
  have hmin : IsLocalMin (stonerWohlfarth (-q ^ 3) (p ^ 3)) c := by
    refine isLocalMin_of_sign _ _ hcI.1 (hcφ.trans hφd) (fun z hz => ?_) fun z hz => ?_
    · have hzI : z ∈ Ioo 0 (π / 2) := ⟨hz.1, hz.2.trans hcI.2⟩
      obtain ⟨hs, hc''⟩ := sin_cos_pos hzI
      rw [deriv_eq_mul _ _ hzI]
      refine mul_neg_of_pos_of_neg (mul_pos hs hc'') ?_
      rw [sub_neg, ← hcG]
      exact hanti ⟨hz.1, hz.2.le.trans hcφ.le⟩ hc' hz.2
    · have hzI : z ∈ Ioo 0 (π / 2) := ⟨hcI.1.trans hz.1, hz.2.trans hdI.2⟩
      obtain ⟨hs, hc''⟩ := sin_cos_pos hzI
      rw [deriv_eq_mul _ _ hzI]
      exact mul_pos (mul_pos hs hc'') (sub_pos.2 (hbetween z hz))
  have hnot : ¬IsLocalMin (stonerWohlfarth (-q ^ 3) (p ^ 3)) d := by
    refine not_isLocalMin_of_sign _ _ hdI.2 fun z hz => ?_
    have hzI : z ∈ Ioo 0 (π / 2) := ⟨hdI.1.trans hz.1, hz.2⟩
    obtain ⟨hs, hc''⟩ := sin_cos_pos hzI
    rw [deriv_eq_mul _ _ hzI]
    refine mul_neg_of_pos_of_neg (mul_pos hs hc'') ?_
    rw [sub_neg, ← hdG]
    exact hmono hd' ⟨hφd.le.trans hz.1.le, hz.2⟩ hz.1
  refine ⟨c, d, hcφ.trans hφd, hS, Subset.antisymm (fun z hz => ?_) ?_⟩
  · have h2 := quadrantMinima_subset _ _ hz
    rw [hS] at h2
    rcases h2 with h2 | h2
    · exact h2
    · exact absurd (h2 ▸ hz.2) hnot
  · rw [singleton_subset_iff]
    exact ⟨hcI, hmin⟩

end PhysicsMath.CondensedMatter.Micromagnetism
