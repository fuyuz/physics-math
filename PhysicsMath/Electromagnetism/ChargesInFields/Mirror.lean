module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.MonotoneConvergence
public import PhysicsMath.Mathematics.AutonomousUniqueness
public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.SphereArchimedes

/-!
# Magnetic mirrors

A particle that moves along the axis of a magnetic field `B(z)` with the speed `v` and, at `z = 0`,
the angle `α` to the axis. If the magnetic moment `μ = m v_⊥²/(2B)` is constant, the motion along
the axis obeys `m z'' = -μ B'(z)`, and the energy gives `z'² = v² (1 - B(z) sin² α/B₀)`. In a field
that grows to the value `B_max` at a throat the particle is reflected exactly if
`sin² α > B₀/B_max`. With two equal throats the part `1 - √(1 - B₀/B_max)` of an isotropic
distribution escapes.

## Physical assumptions
- **The magnetic moment is constant along the orbit** (an approximation and an input). For a field
  that changes in time the corresponding statement is proved in `AdiabaticInvariant.lean`; for a
  field that changes in space it is not proved here.
- The gyration is small: only the motion along the axis is followed, and the speed `v` is constant
  because a magnetic field does no work.
- The field on the axis is given.
- For the fraction that escapes: the directions are distributed uniformly on the sphere, and the
  two mirrors are equal.

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `IsMirrorMotion B B₀ v α z w`, `IsMirrorField B L B₀ Bmax`

## Main results
- `exists_isMirrorMotion`, `IsMirrorMotion.sq_velocity`
- `IsMirrorMotion.reflected_iff`
- `escape_fraction`

## References
- E. Fermi, *On the origin of the cosmic radiation*, Phys. Rev. **75**, 1169 (1949),
  doi 10.1103/PhysRev.75.1169
- T. G. Northrop, E. Teller, *Stability of the adiabatic motion of charged particles in the
  earth's field*, Phys. Rev. **117**, 215 (1960), doi 10.1103/PhysRev.117.215
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

open MeasureTheory Filter Set Metric PhysicsMath.Mathematics
open scoped Topology Real NNReal ENNReal

namespace PhysicsMath.Electromagnetism.ChargesInFields

variable {B z w : ℝ → ℝ} {B₀ Bmax L v α : ℝ}

/-- The motion along the axis with constant magnetic moment: `z' = w`,
`w' = -(v² sin² α/(2 B₀)) B'(z)`, which is `m w' = -μ B'(z)` with `μ = m v² sin² α/(2 B₀)`. -/
structure IsMirrorMotion (B : ℝ → ℝ) (B₀ v α : ℝ) (z w : ℝ → ℝ) : Prop where
  /-- `w` is the velocity along the axis. -/
  position : ∀ t, HasDerivAt z (w t) t
  /-- The mirror force for a constant magnetic moment. -/
  force : ∀ t, HasDerivAt w (-(v ^ 2 * Real.sin α ^ 2 / (2 * B₀) * deriv B (z t))) t

/-- A field on the axis with the value `B₀` at the origin that grows up to a throat at `L`, where
it takes its largest value `Bmax`. -/
structure IsMirrorField (B : ℝ → ℝ) (L B₀ Bmax : ℝ) : Prop where
  /-- The field on the axis is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 B
  /-- The throat lies at a positive distance from the centre. -/
  throat_pos : 0 < L
  /-- The field at the centre is positive. -/
  center_pos : 0 < B₀
  /-- `B₀` is the field at the centre. -/
  center : B 0 = B₀
  /-- `Bmax` is the field at the throat. -/
  throat : B L = Bmax
  /-- The field nowhere exceeds its value at the throat. -/
  le_max : ∀ y, B y ≤ Bmax
  /-- The field grows from the centre to the throat. -/
  increasing : ∀ y ∈ Ioo 0 L, 0 < deriv B y

/-- The field `2 - cos z` is a mirror field with `B₀ = 1`, `Bmax = 3`. -/
theorem isMirrorField_two_sub_cos : IsMirrorField (fun y => 2 - Real.cos y) π 1 3 := by
  refine ⟨contDiff_const.sub Real.contDiff_cos, Real.pi_pos, one_pos, ?_, ?_, fun y => ?_,
    fun y hy => ?_⟩
  · rw [Real.cos_zero]
    norm_num
  · rw [Real.cos_pi]
    norm_num
  · linarith [Real.neg_one_le_cos y]
  · rw [((Real.hasDerivAt_cos y).const_sub 2).deriv, neg_neg]
    exact Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2

/-- The motion exists for every start if `B'` is Lipschitz continuous. -/
theorem exists_isMirrorMotion {K : ℝ≥0} (hB : LipschitzWith K (deriv B)) (B₀ v α : ℝ) :
    ∃ z w : ℝ → ℝ, IsMirrorMotion B B₀ v α z w ∧ z 0 = 0 ∧ w 0 = v * Real.cos α := by
  set k := v ^ 2 * Real.sin α ^ 2 / (2 * B₀) with hk
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, -(k * deriv B p.1)) with hF
  have h1 : LipschitzWith (‖k‖₊ * (K * 1)) fun p : ℝ × ℝ => -(k * deriv B p.1) :=
    ((lipschitzWith_smul k).comp (hB.comp LipschitzWith.prod_fst)).neg
  obtain ⟨y, h0, hy⟩ := exists_hasDerivAt_of_lipschitzWith
    (LipschitzWith.prod_snd.prodMk h1 : LipschitzWith _ F) (0, v * Real.cos α)
  refine ⟨fun t => (y t).1, fun t => (y t).2, ⟨fun t => ?_, fun t => ?_⟩, by simp [h0],
    by simp [h0]⟩
  · exact (hasFDerivAt_fst.comp_hasDerivAt t (hy t))
  · exact (hasFDerivAt_snd.comp_hasDerivAt t (hy t))

/-- **Energy**: `z'² = v² (1 - B(z) sin² α/B₀)`. -/
theorem IsMirrorMotion.sq_velocity (h : IsMirrorMotion B B₀ v α z w) (hB : Differentiable ℝ B)
    (hB0 : B₀ ≠ 0) (h0 : B 0 = B₀) (hz : z 0 = 0) (hw : w 0 = v * Real.cos α) (t : ℝ) :
    w t ^ 2 = v ^ 2 * (1 - B (z t) * Real.sin α ^ 2 / B₀) := by
  have hd : ∀ s, HasDerivAt (fun s => w s ^ 2 + v ^ 2 * Real.sin α ^ 2 / B₀ * B (z s)) 0 s := by
    intro s
    refine (((h.force s).pow 2).add
      (((hB (z s)).hasDerivAt.comp s (h.position s)).const_mul _)).congr_deriv ?_
    push_cast
    ring
  have h1 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [hz, hw, h0, div_mul_cancel₀ _ hB0] at h1
  linear_combination h1 + v ^ 2 * Real.sin_sq_add_cos_sq α

/-- **The mirror**: a particle that starts at the centre towards the throat turns back exactly if
`sin² α > B₀/Bmax`. -/
theorem IsMirrorMotion.reflected_iff (hF : IsMirrorField B L B₀ Bmax)
    (h : IsMirrorMotion B B₀ v α z w) (hv : 0 < v) (hα : α ∈ Ioo 0 (π / 2)) (hz : z 0 = 0)
    (hw : w 0 = v * Real.cos α) :
    (∃ t, 0 ≤ t ∧ w t < 0) ↔ B₀ / Bmax < Real.sin α ^ 2 := by
  have hBd : Differentiable ℝ B := hF.contDiff.differentiable two_ne_zero
  have hB' : ContDiff ℝ 1 (deriv B) := ((contDiff_succ_iff_deriv (n := 1)).1 hF.contDiff).2.2
  have hB0 := hF.center_pos
  have hsin : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans (by linarith [Real.pi_pos]))
  have hcos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα.1], hα.2⟩
  set s := Real.sin α ^ 2 with hs
  have hs0 : 0 < s := pow_pos hsin 2
  have hs1 : s < 1 := by
    rw [hs, Real.sin_sq]
    linarith [pow_pos hcos 2]
  have hBmax : 0 < Bmax := hB0.trans_le (hF.center ▸ hF.le_max 0)
  have henergy := h.sq_velocity hBd hB0.ne' hF.center hz hw
  rw [← hs] at henergy
  have hw0 : 0 < w 0 := hw ▸ mul_pos hv hcos
  have hwc : Continuous w :=
    continuous_iff_continuousAt.2 fun t => (h.force t).continuousAt
  have hzc : Continuous z :=
    continuous_iff_continuousAt.2 fun t => (h.position t).continuousAt
  set k := v ^ 2 * s / (2 * B₀) with hk
  have hk0 : 0 < k := div_pos (mul_pos (pow_pos hv 2) hs0) (mul_pos two_pos hB0)
  constructor
  · rintro ⟨t₁, ht₁, hneg⟩
    by_contra hle
    rw [not_lt, le_div_iff₀ hBmax] at hle
    -- the velocity vanishes somewhere
    obtain ⟨t₂, -, ht₂⟩ := intermediate_value_Icc' ht₁ hwc.continuousOn
      (show (0 : ℝ) ∈ Icc (w t₁) (w 0) from ⟨hneg.le, hw0.le⟩)
    have h1 := henergy t₂
    rw [ht₂, zero_pow two_ne_zero, zero_eq_mul,
      or_iff_right (pow_ne_zero 2 hv.ne'), sub_eq_zero, eq_div_iff hB0.ne', one_mul] at h1
    -- there the field is largest, so the particle rests there for all times
    have hmax : B (z t₂) = Bmax := by
      refine le_antisymm (hF.le_max _) (le_of_mul_le_mul_right ?_ hs0)
      rwa [← h1, mul_comm]
    have hd0 : deriv B (z t₂) = 0 :=
      IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => hmax ▸ hF.le_max y)
    set V : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, -(k * deriv B p.1)) with hV
    have hVc : ContDiff ℝ 1 V :=
      contDiff_snd.prodMk (contDiff_const.mul (hB'.comp contDiff_fst)).neg
    have hsol : ∀ t, HasDerivAt (fun t => (z t, w t)) (V (z t, w t)) t := fun t =>
      (h.position t).prodMk (h.force t)
    have hrest : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (z t₂, (0 : ℝ))) (V (z t₂, 0)) t := fun t => by
      have : V (z t₂, 0) = 0 := by
        simp [hV, hd0]
      rw [this]
      exact hasDerivAt_const t _
    have heq := eq_of_hasDerivAt_contDiff hVc hsol hrest (t₀ := t₂) (by rw [ht₂])
    have h2 := congrArg Prod.snd (congrFun heq 0)
    exact hw0.ne' h2
  · intro hlt
    rw [div_lt_iff₀ hBmax] at hlt
    by_contra hcon
    push Not at hcon
    have hmono : MonotoneOn z (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hzc.continuousOn
        (fun t _ => (h.position t).hasDerivWithinAt) fun t ht => ?_
      exact hcon t (interior_subset ht)
    -- the field at the particle stays below `B₀/s`
    have hbound : ∀ t, B (z t) * s ≤ B₀ := fun t => by
      have h1 := henergy t
      have h2 : 0 ≤ v ^ 2 * (1 - B (z t) * s / B₀) := h1 ▸ sq_nonneg _
      have h3 := nonneg_of_mul_nonneg_right h2 (pow_pos hv 2)
      rwa [sub_nonneg, div_le_one hB0] at h3
    have hzL : ∀ t, 0 ≤ t → z t < L := by
      intro t ht
      by_contra hge
      obtain ⟨t₁, -, ht₁⟩ := intermediate_value_Icc ht hzc.continuousOn
        (show L ∈ Icc (z 0) (z t) from ⟨by rw [hz]; exact hF.throat_pos.le, not_lt.1 hge⟩)
      have := hbound t₁
      rw [ht₁, hF.throat, mul_comm] at this
      linarith
    -- so it has a limit
    set y : ℝ → ℝ := fun t => z (max t 0) with hy
    have hymono : Monotone y := fun a b hab =>
      hmono (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max_right 0 hab)
    have hybdd : BddAbove (range y) :=
      ⟨L, by rintro _ ⟨t, rfl⟩; exact (hzL _ (le_max_right _ _)).le⟩
    set zl := ⨆ t, y t with hzl
    have hlim : Tendsto z atTop (𝓝 zl) := by
      refine (tendsto_atTop_ciSup hymono hybdd).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [hy, max_eq_left ht]
    have hzl0 : 0 ≤ zl := by
      refine le_trans ?_ (le_ciSup hybdd 0)
      simp [hy, hz]
    have hzlL : zl ≤ L := ciSup_le fun t => (hzL _ (le_max_right _ _)).le
    -- and the velocity tends to zero
    set c := v ^ 2 * (1 - B zl * s / B₀) with hc
    have hw2 : Tendsto (fun t => w t ^ 2) atTop (𝓝 c) := by
      simp only [henergy]
      exact ((((hF.contDiff.continuous.tendsto zl).comp hlim).mul_const s).div_const
        B₀ |>.const_sub 1).const_mul _
    have hc0 : 0 ≤ c := ge_of_tendsto' hw2 fun t => sq_nonneg _
    have hwlim : Tendsto w atTop (𝓝 √c) := by
      refine hw2.sqrt.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact Real.sqrt_sq (hcon t ht)
    have hcz : c = 0 := by
      refine hc0.antisymm' (not_lt.1 fun hpos => ?_)
      have hsq : 0 < √c := Real.sqrt_pos.2 hpos
      obtain ⟨T, hT⟩ := eventually_atTop.1
        ((hwlim.eventually_const_lt (half_lt_self hsq)).and (eventually_ge_atTop 0))
      set t := T + (L + 1) / (√c / 2) with ht
      have hL := hF.throat_pos
      have htT : T ≤ t := le_add_of_nonneg_right (by positivity)
      have h1 := (convex_Ici T).mul_sub_le_image_sub_of_le_deriv hzc.continuousOn
        (fun u _ => (h.position u).differentiableAt.differentiableWithinAt)
        (C := √c / 2) (fun u hu => by
          rw [(h.position u).deriv]
          exact (hT u (interior_subset hu)).1.le) T self_mem_Ici t htT htT
      have h2 : √c / 2 * (t - T) = L + 1 := by
        rw [ht, add_sub_cancel_left, mul_div_cancel₀ _ (half_pos hsq).ne']
      have h3 := hzL t ((hT T le_rfl).2.trans htT)
      have h4 : 0 ≤ z T := by
        have := hmono self_mem_Ici (mem_Ici.2 (hT T le_rfl).2) (hT T le_rfl).2
        rwa [hz] at this
      linarith
    -- so the limit is the turning point, where the force is backwards
    have hzs : B zl * s = B₀ := by
      rw [hc, mul_eq_zero, or_iff_right (pow_ne_zero 2 hv.ne'), sub_eq_zero, eq_div_iff hB0.ne',
        one_mul] at hcz
      exact hcz.symm
    have hmem : zl ∈ Ioo 0 L := by
      refine ⟨hzl0.lt_of_ne fun h0 => ?_, hzlL.lt_of_ne fun hL => ?_⟩
      · rw [← h0, hF.center] at hzs
        nlinarith [mul_pos hB0 (sub_pos.2 hs1)]
      · rw [hL, hF.throat, mul_comm] at hzs
        linarith
    have hd := hF.increasing zl hmem
    set δ := k * deriv B zl / 2 with hδ
    have hδ0 : 0 < δ := half_pos (mul_pos hk0 hd)
    have hev : ∀ᶠ t in atTop, k * deriv B (z t) > δ := by
      have h1 : Tendsto (fun t => k * deriv B (z t)) atTop (𝓝 (k * deriv B zl)) :=
        ((hB'.continuous.tendsto zl).comp hlim).const_mul k
      exact h1.eventually_const_lt (half_lt_self (mul_pos hk0 hd))
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 0))
    set t := T + (w T + 1) / δ with ht
    have hwT := hcon T (hT T le_rfl).2
    have htT : T ≤ t := le_add_of_nonneg_right (by positivity)
    have h1 := (convex_Ici T).image_sub_le_mul_sub_of_deriv_le hwc.continuousOn
      (fun u _ => (h.force u).differentiableAt.differentiableWithinAt)
      (C := -δ) (fun u hu => by
        rw [(h.force u).deriv]
        exact neg_le_neg (hT u (interior_subset hu)).1.le) T self_mem_Ici t htT htT
    have h2 : -δ * (t - T) = -(w T + 1) := by
      rw [ht, add_sub_cancel_left, neg_mul, mul_div_cancel₀ _ hδ0.ne']
    have h3 := hcon t ((hT T le_rfl).2.trans htT)
    linarith

/-! ### The part that escapes -/

/-- **The loss cones**: of the directions `n` of an isotropic distribution, with
`sin² α = 1 - n_z²`, the part `1 - √(1 - r)` has `sin² α < r`, where `r = B₀/Bmax`. -/
theorem escape_fraction {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    sphereMeasure 3 {n | 1 - n 2 ^ 2 < r}
      = ENNReal.ofReal (1 - √(1 - r)) * sphereMeasure 3 univ := by
  have hS : MeasurableSet {n : Fin 3 → ℝ | 1 - n 2 ^ 2 < r} :=
    measurableSet_lt (measurable_const.sub ((measurable_pi_apply 2).pow_const 2)) measurable_const
  have hc0 : 0 ≤ √(1 - r) := Real.sqrt_nonneg _
  have hc1 : √(1 - r) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hinner : ∫⁻ z in Ioo (-1 : ℝ) 1, (Iio r).indicator (1 : ℝ → ℝ≥0∞) (1 - z ^ 2)
      = ENNReal.ofReal (2 * (1 - √(1 - r))) := by
    have hm : MeasurableSet {z : ℝ | 1 - z ^ 2 < r} :=
      measurableSet_lt (measurable_const.sub (measurable_id.pow_const 2)) measurable_const
    have e : (fun z : ℝ => (Iio r).indicator (1 : ℝ → ℝ≥0∞) (1 - z ^ 2))
        = {z : ℝ | 1 - z ^ 2 < r}.indicator 1 := rfl
    have hset : {z : ℝ | 1 - z ^ 2 < r} ∩ Ioo (-1) 1
        = Ioo (-1) (-√(1 - r)) ∪ Ioo (√(1 - r)) 1 := by
      ext z
      have key : 1 - z ^ 2 < r ↔ √(1 - r) < |z| := by
        rw [Real.sqrt_lt (by linarith) (abs_nonneg _), sq_abs]
        constructor <;> intro h <;> linarith
      simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_Ioo, key, lt_abs]
      constructor
      · rintro ⟨h | h, h1, h2⟩
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl ⟨h1, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inr (by linarith), h1, by linarith⟩
        · exact ⟨Or.inl h1, by linarith, h2⟩
    rw [e, lintegral_indicator_one hm, Measure.restrict_apply hm, hset,
      measure_union (Set.disjoint_left.2 fun z (h1 : z ∈ Ioo (-1) (-√(1 - r)))
        (h2 : z ∈ Ioo (√(1 - r)) 1) => by linarith [h1.2, h2.1]) measurableSet_Ioo,
      Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  have hz : ∀ z φ : ℝ, spherePoint z φ 2 = z := fun z φ => by simp [spherePoint]
  have htot : sphereMeasure 3 univ = ENNReal.ofReal (2 * π * 2) := by
    rw [← lintegral_one, lintegral_sphereMeasure_three measurable_const]
    simp only [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo]
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [htot, ← lintegral_indicator_one hS,
    lintegral_sphereMeasure_three (measurable_one.indicator hS)]
  have e : ∀ z φ : ℝ, {n : Fin 3 → ℝ | 1 - n 2 ^ 2 < r}.indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞)
      (spherePoint z φ) = (Iio r).indicator (1 : ℝ → ℝ≥0∞) (1 - z ^ 2) := fun z φ => by
    simp only [indicator, mem_ofPred_eq, mem_Iio, hz, Pi.one_apply]
  simp only [e, hinner]
  rw [setLIntegral_const, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

end PhysicsMath.Electromagnetism.ChargesInFields
