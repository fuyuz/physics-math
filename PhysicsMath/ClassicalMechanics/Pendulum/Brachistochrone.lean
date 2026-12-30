module

public import PhysicsMath.ClassicalMechanics.Pendulum.DescentField

/-!
# The curve of fastest descent

A bead starts at rest at the origin and slides without friction to the point that lies `a` to the
side and `h` below. Along the graph `y = u(x)` (`y` downwards) its speed is `√(2gu)`, so the time is
`∫₀ᵃ √((1 + u'²)/(2gu)) dx`. The cycloid `x = R(φ - sin φ)`, `y = R(1 - cos φ)` through the end
point needs less time than every other graph of the class described below.

The proof is the field of extremals of `DescentField.lean`.

## Physical assumptions
Conservation of energy for a bead on a frictionless wire in a uniform field of gravity: the speed
at the depth `y` is `√(2gy)` (an input that describes the system).

## The class of curves
`u` is continuous on `[0, a]`, `u 0 = 0`, `u a = h`, `u > 0` on `(0, a]`, has at every point of
`(0, a)` a derivative from the right that is continuous from the right, and the time is finite.
This contains every piecewise `C¹` graph with these end points and a finite time that stays below
the starting point.

## Main results
- `isDescentCurve_cycloid`, `descentTime_cycloid`: the cycloid is such a curve, with the time
  `√(R/g) Φ`
- `cycloid_le_descentTime`: no curve needs less time
- `eqOn_cycloid_of_descentTime_eq`: only the cycloid needs this time

## Not covered
Curves that are not graphs over `x`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.Pendulum

variable {g a h : ℝ} {u u' : ℝ → ℝ}

/-! ### The cycloid through the end point -/

/-- The parameter `Φ` of the end point on the cycloid through it. -/
noncomputable def cycloidEndAngle (a h : ℝ) : ℝ := cycloidParam (a / h)

/-- The radius `R = h/(1 - cos Φ)` of the rolling circle. -/
noncomputable def cycloidRadius (a h : ℝ) : ℝ := h / (1 - cos (cycloidEndAngle a h))

/-- The cycloid as a graph: `u = R(1 - cos ψ)` with `x = R(ψ - sin ψ)`. -/
noncomputable def cycloidWire (a h x : ℝ) : ℝ :=
  cycloidRadius a h * (1 - cos (cycloidAngle (x / cycloidRadius a h)))

/-- The slope `cot(ψ/2)` of the cycloid. -/
noncomputable def cycloidSlope (a h x : ℝ) : ℝ :=
  cos (cycloidAngle (x / cycloidRadius a h) / 2)
    / sin (cycloidAngle (x / cycloidRadius a h) / 2)

private theorem cycloid_data (ha : 0 < a) (hh : 0 < h) :
    cycloidEndAngle a h ∈ Ioo 0 (2 * π) ∧ 0 < cycloidRadius a h ∧
      a = cycloidRadius a h * (cycloidEndAngle a h - sin (cycloidEndAngle a h)) ∧
      h = cycloidRadius a h * (1 - cos (cycloidEndAngle a h)) := by
  have s := field_spec ha hh
  have hc := one_sub_cos_pos s.1
  exact ⟨s.1, div_pos hh hc, s.2, (div_mul_cancel₀ _ hc.ne').symm⟩

private theorem div_radius_mem (ha : 0 < a) (hh : 0 < h) {x : ℝ} (hx : x ∈ Ioc 0 a) :
    x / cycloidRadius a h ∈ Ioo 0 (2 * π) := by
  obtain ⟨hΦ, hR, hxa, -⟩ := cycloid_data ha hh
  refine ⟨div_pos hx.1 hR, ?_⟩
  rw [div_lt_iff₀ hR]
  refine hx.2.trans_lt (hxa.trans_lt ?_)
  rw [mul_comm (2 * π)]
  refine mul_lt_mul_of_pos_left ?_ hR
  have := strictMonoOn_sub_sin (Ioo_subset_Icc_self hΦ) (right_mem_Icc.2 two_pi_pos.le) hΦ.2
  simpa using this

/-- The field along the cycloid is the cycloid itself. -/
private theorem fieldAngle_cycloid (ha : 0 < a) (hh : 0 < h) {x : ℝ} (hx : x ∈ Ioc 0 a) :
    fieldAngle x (cycloidWire a h x) = cycloidAngle (x / cycloidRadius a h) ∧
      0 < cycloidWire a h x := by
  have hm := div_radius_mem ha hh hx
  have hψ := cycloidAngle_mem_Ioo hm
  have hR := (cycloid_data ha hh).2.1
  have hc := one_sub_cos_pos hψ
  have hu : 0 < cycloidWire a h x := mul_pos hR hc
  refine ⟨?_, hu⟩
  have s := (cycloidAngle_spec (Ioo_subset_Icc_self hm)).2
  have e : x / cycloidWire a h x
      = cycloidRatio (cycloidAngle (x / cycloidRadius a h)) := by
    rw [cycloidRatio, s, cycloidWire]
    field_simp
  rw [fieldAngle, e, cycloidParam_cycloidRatio hψ]

private theorem hasDerivAt_cycloidWire (ha : 0 < a) (hh : 0 < h) {x : ℝ} (hx : x ∈ Ioc 0 a) :
    HasDerivAt (cycloidWire a h) (cycloidSlope a h x) x := by
  have hm := div_radius_mem ha hh hx
  have hψ := cycloidAngle_mem_Ioo hm
  have hR := (cycloid_data ha hh).2.1
  have d := (hasDerivAt_cycloidAngle hm).comp x ((hasDerivAt_id' x).div_const (cycloidRadius a h))
  refine ((d.cos.const_sub 1).const_mul (cycloidRadius a h)).congr_deriv ?_
  set ψ := cycloidAngle (x / cycloidRadius a h) with hψd
  have hz : ψ / 2 ∈ Ioo 0 π := ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
  have hs := (sin_pos_of_mem_Ioo hz).ne'
  have c : cos ψ = 1 - 2 * sin (ψ / 2) ^ 2 := by
    rw [show cos ψ = cos (2 * (ψ / 2)) by ring_nf, cos_two_mul, cos_sq']
    ring
  have s : sin ψ = 2 * sin (ψ / 2) * cos (ψ / 2) := by
    rw [← sin_two_mul]
    ring_nf
  have := hR.ne'
  simp only [Function.comp_apply, ← hψd, cycloidSlope]
  rw [c, s, sub_sub_cancel]
  field_simp

private theorem continuousOn_cycloidWire (ha : 0 < a) (hh : 0 < h) :
    ContinuousOn (cycloidWire a h) (Icc 0 a) := by
  have hR := (cycloid_data ha hh).2.1
  have hmaps : MapsTo (fun x => x / cycloidRadius a h) (Icc 0 a) (Icc 0 (2 * π)) := by
    intro x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · simp [← h0, pi_pos.le]
    · exact Ioo_subset_Icc_self (div_radius_mem ha hh ⟨h0, hx.2⟩)
  exact continuousOn_const.mul (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn
    (continuousOn_cycloidAngle.comp (continuousOn_id.div_const _) hmaps)))

private theorem cycloidWire_zero (a h : ℝ) : cycloidWire a h 0 = 0 := by
  have : cycloidAngle 0 = 0 := by
    have := cycloidAngle_sub_sin (φ := 0) (left_mem_Icc.2 two_pi_pos.le)
    simpa using this
  simp [cycloidWire, this]

private theorem cycloidWire_end (ha : 0 < a) (hh : 0 < h) : cycloidWire a h a = h := by
  obtain ⟨hΦ, hR, hxa, hyh⟩ := cycloid_data ha hh
  have e : a / cycloidRadius a h = cycloidEndAngle a h - sin (cycloidEndAngle a h) := by
    rw [div_eq_iff hR.ne', mul_comm]
    exact hxa
  rw [cycloidWire, e, cycloidAngle_sub_sin (Ioo_subset_Icc_self hΦ)]
  exact hyh.symm

private theorem hasDerivAt_wireTime_cycloid (hg : 0 < g) (ha : 0 < a) (hh : 0 < h) {x : ℝ}
    (hx : x ∈ Ioo 0 a) :
    HasDerivWithinAt (wireTime g (cycloidWire a h))
      (descentIntegrand g (cycloidWire a h) (cycloidSlope a h) x) (Ioi x) x := by
  have hx' : x ∈ Ioc 0 a := Ioo_subset_Ioc_self hx
  have hR := (cycloid_data ha hh).2.1
  set R := cycloidRadius a h with hRd
  -- along the cycloid the radius of the field is constant
  have ew : ∀ y ∈ Ioc 0 a, wireTime g (cycloidWire a h) y
      = √(R / g) * cycloidAngle (y / R) := fun y hy => by
    have hc := one_sub_cos_pos (cycloidAngle_mem_Ioo (div_radius_mem ha hh hy))
    rw [wireTime, fieldTime, (fieldAngle_cycloid ha hh hy).1, cycloidWire, ← hRd, mul_comm g,
      mul_comm (cycloidRadius a h), mul_div_mul_left _ _ hc.ne']
  have hm := div_radius_mem ha hh hx'
  have hψ := cycloidAngle_mem_Ioo hm
  have hc := one_sub_cos_pos hψ
  have d := ((hasDerivAt_cycloidAngle hm).comp x ((hasDerivAt_id' x).div_const R)).const_mul
    √(R / g)
  have ev : wireTime g (cycloidWire a h) =ᶠ[𝓝[>] x] fun y => √(R / g) * cycloidAngle (y / R) := by
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    exact ew y ⟨hx.1.trans hy.1, hy.2.le⟩
  refine (d.hasDerivWithinAt.congr_of_eventuallyEq ev (ew x hx')).congr_deriv ?_
  set ψ := cycloidAngle (x / R) with hψd
  have hz : ψ / 2 ∈ Ioo 0 π := ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
  have hs := sin_pos_of_mem_Ioo hz
  have c : cos ψ = 1 - 2 * sin (ψ / 2) ^ 2 := by
    rw [show cos ψ = cos (2 * (ψ / 2)) by ring_nf, cos_two_mul, cos_sq']
    ring
  have hgR := mul_pos hg hR
  have e : descentIntegrand g (cycloidWire a h) (cycloidSlope a h) x
      = (2 * sin (ψ / 2) ^ 2 * √(g * R))⁻¹ := by
    have hsq : (1 + (cos (ψ / 2) / sin (ψ / 2)) ^ 2)
        / (2 * g * (R * (1 - cos ψ))) = ((2 * sin (ψ / 2) ^ 2 * √(g * R))⁻¹) ^ 2 := by
      rw [inv_pow, mul_pow, sq_sqrt hgR.le, c]
      have := hs.ne'
      have := hR.ne'
      have := hg.ne'
      field_simp
      linear_combination (2 * sin (ψ / 2) ^ 2) * sin_sq_add_cos_sq (ψ / 2)
    rw [descentIntegrand, cycloidSlope, cycloidWire, ← hRd, ← hψd, hsq,
      sqrt_sq (by positivity)]
  rw [e, c, sub_sub_cancel, sqrt_div hR.le, sqrt_mul hg.le]
  have h1 := (sqrt_pos.2 hg).ne'
  have h2 := (sqrt_pos.2 hR).ne'
  have h4 : √R ^ 2 = R := sq_sqrt hR.le
  have := hR.ne'
  have := hs.ne'
  field_simp
  rw [h4]

private theorem integrable_cycloid (hg : 0 < g) (ha : 0 < a) (hh : 0 < h)
    (hcont : ContinuousOn (wireTime g (cycloidWire a h)) (Icc 0 a)) :
    IntervalIntegrable (descentIntegrand g (cycloidWire a h) (cycloidSlope a h)) volume 0 a :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2
    (intervalIntegral.integrableOn_deriv_right_of_nonneg hcont
      (fun _ hx => hasDerivAt_wireTime_cycloid hg ha hh hx) fun _ _ => sqrt_nonneg _)

private theorem continuousOn_wireTime_cycloid (ha : 0 < a) (hh : 0 < h) :
    ContinuousOn (wireTime g (cycloidWire a h)) (Icc 0 a) := by
  have e : EqOn (wireTime g (cycloidWire a h))
      (fun y => √(cycloidRadius a h / g) * cycloidAngle (y / cycloidRadius a h)) (Icc 0 a) := by
    intro y hy
    rcases hy.1.eq_or_lt with h0 | h0
    · have : cycloidAngle 0 = 0 := by
        simpa using cycloidAngle_sub_sin (φ := 0) (left_mem_Icc.2 two_pi_pos.le)
      rw [← h0, wireTime_zero (cycloidWire_zero a h)]
      simp [this]
    · have hy' : y ∈ Ioc 0 a := ⟨h0, hy.2⟩
      have hc := one_sub_cos_pos (cycloidAngle_mem_Ioo (div_radius_mem ha hh hy'))
      rw [wireTime, fieldTime, (fieldAngle_cycloid ha hh hy').1, cycloidWire, mul_comm g,
        mul_comm (cycloidRadius a h), mul_div_mul_left _ _ hc.ne']
  refine (continuousOn_const.mul (continuousOn_cycloidAngle.comp
    (continuousOn_id.div_const _) fun x hx => ?_)).congr e
  rcases hx.1.eq_or_lt with h0 | h0
  · simp [← h0, pi_pos.le]
  · exact Ioo_subset_Icc_self (div_radius_mem ha hh ⟨h0, hx.2⟩)

/-- **The cycloid is a wire** of the class, from the origin to the end point. -/
theorem isDescentCurve_cycloid (hg : 0 < g) (ha : 0 < a) (hh : 0 < h) :
    IsDescentCurve g a h (cycloidWire a h) (cycloidSlope a h) where
  continuousOn := continuousOn_cycloidWire ha hh
  start := cycloidWire_zero a h
  finish := cycloidWire_end ha hh
  pos _ hx := (fieldAngle_cycloid ha hh hx).2
  hasDerivAt _ hx := (hasDerivAt_cycloidWire ha hh (Ioo_subset_Ioc_self hx)).hasDerivWithinAt
  continuousWithin x hx := by
    have hx' : x ∈ Ioc 0 a := Ioo_subset_Ioc_self hx
    have hm := div_radius_mem ha hh hx'
    have hψ := cycloidAngle_mem_Ioo hm
    have d := ((hasDerivAt_cycloidAngle hm).comp x
      ((hasDerivAt_id' x).div_const (cycloidRadius a h))).continuousAt
    have hz : cycloidAngle (x / cycloidRadius a h) / 2 ∈ Ioo 0 π :=
      ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
    exact ((Real.continuous_cos.continuousAt.comp (d.div_const 2)).div
      (Real.continuous_sin.continuousAt.comp (d.div_const 2))
      (sin_pos_of_mem_Ioo hz).ne').continuousWithinAt
  integrable := integrable_cycloid hg ha hh (continuousOn_wireTime_cycloid ha hh)

private theorem wireTime_end (hu : u a = h) :
    wireTime g u a = √(cycloidRadius a h / g) * cycloidEndAngle a h := by
  rw [wireTime, fieldTime, hu, mul_comm g, ← div_div]
  rfl

/-- **The time on the cycloid** is `√(R/g) Φ`. -/
theorem descentTime_cycloid (hg : 0 < g) (ha : 0 < a) (hh : 0 < h) :
    descentTime g a (cycloidWire a h) (cycloidSlope a h)
      = √(cycloidRadius a h / g) * cycloidEndAngle a h := by
  have hc := continuousOn_wireTime_cycloid (g := g) ha hh
  rw [descentTime, intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (by rwa [uIcc_of_le ha.le]) (fun x hx => ?_) (integrable_cycloid hg ha hh hc),
    wireTime_zero (cycloidWire_zero a h), sub_zero, wireTime_end (cycloidWire_end ha hh)]
  rw [min_eq_left ha.le, max_eq_right ha.le] at hx
  exact hasDerivAt_wireTime_cycloid hg ha hh hx

/-- **The cycloid is the curve of fastest descent**: no wire of the class needs less time. -/
theorem cycloid_le_descentTime (hg : 0 < g) (ha : 0 < a) (hh : 0 < h)
    (hc : IsDescentCurve g a h u u') :
    descentTime g a (cycloidWire a h) (cycloidSlope a h) ≤ descentTime g a u u' := by
  have := wireTime_sub_le hg hc le_rfl ha.le le_rfl
  rwa [wireTime_zero hc.start, sub_zero, wireTime_end hc.finish,
    ← descentTime_cycloid hg ha hh] at this

/-- **Only the cycloid needs this time.** -/
theorem eqOn_cycloid_of_descentTime_eq (hg : 0 < g) (ha : 0 < a) (hh : 0 < h)
    (hc : IsDescentCurve g a h u u')
    (ht : descentTime g a u u' = descentTime g a (cycloidWire a h) (cycloidSlope a h)) :
    EqOn u (cycloidWire a h) (Icc 0 a) := by
  set f := descentIntegrand g u u' with hf
  have hi : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 a, IntervalIntegrable f volume x y := fun x hx y hy =>
    hc.integrable.mono_set (by
      rw [uIcc_of_le ha.le]
      exact ordConnected_Icc.uIcc_subset hx hy)
  have m0 : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.2 ha.le
  have ma : a ∈ Icc 0 a := right_mem_Icc.2 ha.le
  -- the two times agree on every initial part
  have eq : ∀ x ∈ Icc 0 a, wireTime g u x = ∫ t in (0 : ℝ)..x, f t := by
    intro x hx
    have h1 := wireTime_sub_le hg hc le_rfl hx.1 hx.2
    have h2 := wireTime_sub_le hg hc hx.1 hx.2 le_rfl
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hi 0 m0 x hx) (hi x hx a ma)
    have h4 : ∫ t in (0 : ℝ)..a, f t = wireTime g u a := by
      rw [wireTime_end hc.finish, ← descentTime_cycloid hg ha hh, ← ht]
      rfl
    rw [wireTime_zero hc.start, sub_zero] at h1
    rw [← hf] at h1 h2
    linarith
  -- hence the slope is that of the field, and the radius of the field is constant
  set R : ℝ → ℝ := fun x => u x / (1 - cos (fieldAngle x (u x))) with hR
  have dR : ∀ x ∈ Ioo 0 a, HasDerivWithinAt R 0 (Ioi x) x := by
    intro x hx
    have hxI : x ∈ Icc 0 a := Ioo_subset_Icc_self hx
    have hux := hc.pos x ⟨hx.1, hx.2.le⟩
    obtain ⟨R', φ', hRd, hW, e1, e2⟩ := hasDerivWithinAt_field hg hc hx
    have s := (field_spec hx.1 hux).1
    have hc1 := one_sub_cos_pos s
    have hfc : ContinuousWithinAt f (Ioi x) x := by
      have hu := (hc.hasDerivAt x hx).continuousWithinAt
      exact (((continuousWithinAt_const.add ((hc.continuousWithin x hx).pow 2)).div
        (continuousWithinAt_const.mul hu) (mul_pos (mul_pos two_pos hg) hux).ne').sqrt)
    have hm : StronglyMeasurableAtFilter f (𝓝[>] x) :=
      ⟨Ioc 0 a, mem_of_superset (Ioo_mem_nhdsGT hx.2) fun y hy =>
        ⟨hx.1.trans hy.1, hy.2.le⟩, hc.integrable.1.aestronglyMeasurable⟩
    have hI := intervalIntegral.integral_hasDerivWithinAt_right (hi 0 m0 x hxI)
      (s := Ici x) (t := Ioi x) hm hfc
    have hev : wireTime g u =ᶠ[𝓝[>] x] fun y => ∫ t in (0 : ℝ)..y, f t := by
      filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
      exact eq y ⟨(hx.1.trans hy.1).le, hy.2.le⟩
    have hW' := (hI.mono Ioi_subset_Ici_self).congr_of_eventuallyEq hev (eq x hxI)
    have slope := (field_le (p := u' x) hg (div_pos hux hc1) s
      (div_mul_cancel₀ _ hc1.ne').symm).2 ((uniqueDiffWithinAt_Ioi x).eq_deriv _ hW hW')
    set φ := fieldAngle x (u x) with hφ
    have hz : φ / 2 ∈ Ioo 0 π := ⟨by linarith [s.1], by linarith [s.2]⟩
    have hs := sin_pos_of_mem_Ioo hz
    have c : cos φ = 1 - 2 * sin (φ / 2) ^ 2 := by
      rw [show cos φ = cos (2 * (φ / 2)) by ring_nf, cos_two_mul, cos_sq']
      ring
    have sn : sin φ = 2 * sin (φ / 2) * cos (φ / 2) := by
      rw [← sin_two_mul]
      ring_nf
    have key : R' * (2 * (sin (φ / 2) - φ / 2 * cos (φ / 2))) = 0 := by
      rw [e2, c, sn] at slope
      rw [c, sn] at e1
      linear_combination slope + cos (φ / 2) * e1
        - (2 * R' * sin (φ / 2)) * sin_sq_add_cos_sq (φ / 2)
    have : R' = 0 := (mul_eq_zero.1 key).resolve_right
      (mul_pos two_pos (sin_sub_mul_cos_pos hz)).ne'
    exact this ▸ hRd
  have Rc : ∀ x ∈ Ioc 0 a, R x = cycloidRadius a h := by
    intro x hx
    have hcont : ContinuousOn R (Icc x a) := by
      intro y hy
      have hy0 : 0 < y := hx.1.trans_le hy.1
      have huy := hc.pos y ⟨hy0, hy.2⟩
      have huc : ContinuousWithinAt u (Icc x a) y :=
        (hc.continuousOn y ⟨hy0.le, hy.2⟩).mono (Icc_subset_Icc_left hx.1.le)
      have hφ : ContinuousWithinAt (fun x => fieldAngle x (u x)) (Icc x a) y :=
        ContinuousAt.comp_continuousWithinAt (f := fun x => x / u x)
          (differentiableAt_cycloidParam (div_pos hy0 huy)).continuousAt
          (continuousWithinAt_id.div huc huy.ne')
      exact huc.div (continuousWithinAt_const.sub
          (Real.continuous_cos.continuousAt.comp_continuousWithinAt hφ))
        (one_sub_cos_pos (field_spec hy0 huy).1).ne'
    have hconst := constant_of_has_deriv_right_zero hcont
      (fun y hy => (dR y ⟨hx.1.trans_le hy.1, hy.2⟩).Ici_of_Ioi) a (right_mem_Icc.2 hx.2)
    rw [← hconst]
    simp only [hR, hc.finish]
    rfl
  intro x hx
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, hc.start, cycloidWire_zero]
  have hx' : x ∈ Ioc 0 a := ⟨h0, hx.2⟩
  have hux := hc.pos x hx'
  have s := field_spec h0 hux
  have hc1 := one_sub_cos_pos s.1
  have hRx := Rc x hx'
  have e : x / cycloidRadius a h
      = fieldAngle x (u x) - sin (fieldAngle x (u x)) := by
    rw [← hRx, div_eq_iff (div_pos hux hc1).ne', mul_comm]
    exact s.2
  rw [cycloidWire, e, cycloidAngle_sub_sin (Ioo_subset_Icc_self s.1), ← hRx]
  exact (div_mul_cancel₀ _ hc1.ne').symm

end PhysicsMath.ClassicalMechanics.Pendulum
