module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.CycloidFunctions

/-!
# Time of descent and the field of cycloids

A bead starts at rest at the origin and slides without friction along the graph `y = u(x)`
(`y` downwards). Its speed is `√(2gu)`, so the time to reach `x = a` is
`∫₀ᵃ √((1 + u'²)/(2gu)) dx`. This file builds the field of extremals that `Brachistochrone.lean`
uses: `S(x, y)`, the time along the cycloid from the origin through `(x, y)`, has the gradient
`(1, cot(φ/2))/(2√(gR))`, so by Cauchy and Schwarz `dS/dx ≤ √((1 + u'²)/(2gu))` along every wire,
with equality only if `u' = cot(φ/2)`.

## Physical assumptions
Conservation of energy for a bead on a frictionless wire in a uniform field of gravity: the speed
at the depth `y` is `√(2gy)` (an input that describes the system).

## Main definitions
- `descentTime`, `IsDescentCurve`
- `fieldAngle`, `fieldTime`, `wireTime`

## Main results
- `hasDerivWithinAt_field`: the derivative of the time of the field along a wire
- `field_le`: it is at most the integrand of the time, with equality only along the field
- `wireTime_sub_le`: on every part of a wire the time is at least the difference of the field
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.Pendulum

/-- The integrand `√((1 + u'²)/(2gu))` of the time of descent. -/
noncomputable def descentIntegrand (g : ℝ) (u u' : ℝ → ℝ) (x : ℝ) : ℝ :=
  √((1 + u' x ^ 2) / (2 * g * u x))

/-- The time of descent `∫₀ᵃ √((1 + u'²)/(2gu)) dx`. -/
noncomputable def descentTime (g a : ℝ) (u u' : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..a, descentIntegrand g u u' x

/-- A wire from the origin to the point `a` aside and `h` below, as the graph of `u` with the slope
`u'`, along which the time of descent is finite. -/
structure IsDescentCurve (g a h : ℝ) (u u' : ℝ → ℝ) : Prop where
  /-- The wire is continuous. -/
  continuousOn : ContinuousOn u (Icc 0 a)
  /-- It starts at the origin. -/
  start : u 0 = 0
  /-- It ends at the depth `h`. -/
  finish : u a = h
  /-- After the start the wire is below the starting point. -/
  pos : ∀ x ∈ Ioc 0 a, 0 < u x
  /-- `u'` is the derivative from the right. -/
  hasDerivAt : ∀ x ∈ Ioo 0 a, HasDerivWithinAt u (u' x) (Ioi x) x
  /-- The derivative is continuous from the right. -/
  continuousWithin : ∀ x ∈ Ioo 0 a, ContinuousWithinAt u' (Ioi x) x
  /-- The time of descent is finite. -/
  integrable : IntervalIntegrable (descentIntegrand g u u') volume 0 a

/-! ### The field of cycloids -/

/-- The parameter `φ` of the cycloid from the origin through `(x, y)`. -/
noncomputable def fieldAngle (x y : ℝ) : ℝ := cycloidParam (x / y)

/-- The time along the cycloid from the origin to `(x, y)`. -/
noncomputable def fieldTime (g x y : ℝ) : ℝ :=
  √(y / (g * (1 - cos (fieldAngle x y)))) * fieldAngle x y

/-- The cycloid from the origin through `(x, y)`: its parameter and `x = R(φ - sin φ)`. -/
theorem field_spec {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    fieldAngle x y ∈ Ioo 0 (2 * π) ∧
      x = y / (1 - cos (fieldAngle x y)) * (fieldAngle x y - sin (fieldAngle x y)) := by
  obtain ⟨h1, h2⟩ := cycloidParam_spec (div_pos hx hy)
  refine ⟨h1, ?_⟩
  have hc := (one_sub_cos_pos h1).ne'
  rw [cycloidRatio, div_eq_div_iff hc hy.ne'] at h2
  rw [fieldAngle, div_mul_eq_mul_div, eq_div_iff hc]
  linear_combination -h2

/-- The time of the field is at most `√(10 (x + y)/g)`, so it tends to zero at the origin. -/
theorem fieldTime_le {g x y : ℝ} (hg : 0 < g) (hx : 0 < x) (hy : 0 < y) :
    fieldTime g x y ≤ √(10 * (x + y) / g) := by
  obtain ⟨h1, h2⟩ := field_spec hx hy
  set φ := fieldAngle x y with hφ
  have hc := one_sub_cos_pos h1
  set R := y / (1 - cos φ) with hR
  have hR0 : 0 < R := div_pos hy hc
  have hy' : y = R * (1 - cos φ) := by rw [hR, div_mul_cancel₀ _ hc.ne']
  have e : fieldTime g x y = √(R * φ ^ 2 / g) := by
    rw [fieldTime, ← hφ, mul_comm g, ← div_div, ← hR, mul_div_right_comm,
      sqrt_mul (div_nonneg hR0.le hg.le), sqrt_sq h1.1.le]
  rw [e]
  refine sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hg.le)
  have := mul_le_mul_of_nonneg_left (sq_le_cycloid (Ioo_subset_Icc_self h1)) hR0.le
  linear_combination this - 10 * h2 - 10 * hy'

variable {g a h : ℝ} {u u' : ℝ → ℝ}

/-- The time along the field up to the point `(x, u x)` of a wire. -/
noncomputable def wireTime (g : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := fieldTime g x (u x)

/-- The time of the field starts at zero. -/
theorem wireTime_zero (hu : u 0 = 0) : wireTime g u 0 = 0 := by
  simp [wireTime, fieldTime, hu]

/-- The time of the field is continuous along a wire. -/
theorem continuousOn_wireTime (hg : 0 < g) (hc : IsDescentCurve g a h u u') :
    ContinuousOn (wireTime g u) (Icc 0 a) := by
  intro x hx
  rcases hx.1.eq_or_lt with h0 | h0
  · subst h0
    rw [ContinuousWithinAt, wireTime_zero hc.start]
    have hb : Tendsto (fun x => √(10 * (x + u x) / g)) (𝓝[Icc 0 a] 0) (𝓝 0) := by
      have : ContinuousWithinAt (fun x => √(10 * (x + u x) / g)) (Icc 0 a) 0 :=
        ((continuousWithinAt_const.mul (continuousWithinAt_id.add
          (hc.continuousOn 0 hx))).div_const g).sqrt
      simpa [ContinuousWithinAt, hc.start] using this
    refine squeeze_zero' ?_ ?_ hb
    all_goals
      filter_upwards [self_mem_nhdsWithin] with y hy
      rcases hy.1.eq_or_lt with h0 | h0
      · subst h0
        simp [wireTime_zero hc.start]
    · have := (field_spec h0 (hc.pos y ⟨h0, hy.2⟩)).1.1
      exact mul_nonneg (sqrt_nonneg _) this.le
    · exact fieldTime_le hg h0 (hc.pos y ⟨h0, hy.2⟩)
  · have hux := hc.pos x ⟨h0, hx.2⟩
    have hφ : ContinuousWithinAt (fun x => fieldAngle x (u x)) (Icc 0 a) x :=
      ContinuousAt.comp_continuousWithinAt (f := fun x => x / u x)
        (differentiableAt_cycloidParam (div_pos h0 hux)).continuousAt
        (continuousWithinAt_id.div (hc.continuousOn x hx) hux.ne')
    refine (((hc.continuousOn x hx).div (continuousWithinAt_const.mul
      (continuousWithinAt_const.sub
        (Real.continuous_cos.continuousAt.comp_continuousWithinAt hφ))) ?_).sqrt).mul hφ
    exact mul_ne_zero hg.ne' (one_sub_cos_pos (field_spec h0 hux).1).ne'

/-- The derivative of the time of the field along a wire, `(1 + cot(φ/2) u')/(2√(gR))`, together
with the derivatives of `R` and `φ`. -/
theorem hasDerivWithinAt_field (hg : 0 < g) (hc : IsDescentCurve g a h u u') {x : ℝ}
    (hx : x ∈ Ioo 0 a) :
    ∃ R' φ' : ℝ,
      HasDerivWithinAt (fun x => u x / (1 - cos (fieldAngle x (u x)))) R' (Ioi x) x ∧
      HasDerivWithinAt (wireTime g u)
        ((1 + cos (fieldAngle x (u x) / 2) / sin (fieldAngle x (u x) / 2) * u' x)
          / (2 * √(g * (u x / (1 - cos (fieldAngle x (u x))))))) (Ioi x) x ∧
      1 = R' * (fieldAngle x (u x) - sin (fieldAngle x (u x)))
        + u x / (1 - cos (fieldAngle x (u x))) * (1 - cos (fieldAngle x (u x))) * φ' ∧
      u' x = R' * (1 - cos (fieldAngle x (u x)))
        + u x / (1 - cos (fieldAngle x (u x))) * sin (fieldAngle x (u x)) * φ' := by
  have hux := hc.pos x ⟨hx.1, hx.2.le⟩
  set φ : ℝ → ℝ := fun x => fieldAngle x (u x) with hφ
  set R : ℝ → ℝ := fun x => u x / (1 - cos (φ x)) with hR
  have hφx : φ x ∈ Ioo 0 (2 * π) := (field_spec hx.1 hux).1
  have hcx := one_sub_cos_pos hφx
  have hu := hc.hasDerivAt x hx
  have hdφ : DifferentiableWithinAt ℝ φ (Ioi x) x :=
    (differentiableAt_cycloidParam (div_pos hx.1 hux)).comp_differentiableWithinAt x
      (differentiableWithinAt_id.div hu.differentiableWithinAt hux.ne')
  have hφd := hdφ.hasDerivWithinAt
  set φ' := derivWithin φ (Ioi x) x
  have hRd : HasDerivWithinAt R
      ((u' x * (1 - cos (φ x)) - u x * (sin (φ x) * φ')) / (1 - cos (φ x)) ^ 2) (Ioi x) x := by
    have := hu.fun_div (hφd.cos.const_sub 1) hcx.ne'
    rwa [neg_mul, neg_neg] at this
  set R' := (u' x * (1 - cos (φ x)) - u x * (sin (φ x) * φ')) / (1 - cos (φ x)) ^ 2
  have near : ∀ᶠ y in 𝓝[Ioi x] x, y = R y * (φ y - sin (φ y)) ∧ u y = R y * (1 - cos (φ y)) := by
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    have hy0 : 0 < y := hx.1.trans hy.1
    have huy := hc.pos y ⟨hy0, hy.2.le⟩
    have s := field_spec hy0 huy
    exact ⟨s.2, (div_mul_cancel₀ _ (one_sub_cos_pos s.1).ne').symm⟩
  have at_x : x = R x * (φ x - sin (φ x)) ∧ u x = R x * (1 - cos (φ x)) :=
    ⟨(field_spec hx.1 hux).2, (div_mul_cancel₀ _ hcx.ne').symm⟩
  have e1 : 1 = R' * (φ x - sin (φ x)) + R x * (1 - cos (φ x)) * φ' := by
    have d := hRd.fun_mul (hφd.fun_sub hφd.sin)
    have d' := d.congr_of_eventuallyEq (f₁ := id) (near.mono fun y hy => hy.1) at_x.1
    have := (uniqueDiffWithinAt_Ioi x).eq_deriv _ (hasDerivWithinAt_id x _) d'
    linear_combination this
  have e2 : u' x = R' * (1 - cos (φ x)) + R x * sin (φ x) * φ' := by
    have d := hRd.fun_mul (hφd.cos.const_sub 1)
    have d' := d.congr_of_eventuallyEq (f₁ := u) (near.mono fun y hy => hy.2) at_x.2
    have := (uniqueDiffWithinAt_Ioi x).eq_deriv _ hu d'
    linear_combination this
  refine ⟨R', φ', hRd, ?_, e1, e2⟩
  have hRx : 0 < R x := div_pos hux hcx
  have hgR : 0 < g * R x := mul_pos hg hRx
  have hz : φ x / 2 ∈ Ioo 0 π := ⟨by linarith [hφx.1], by linarith [hφx.2]⟩
  have hs := sin_pos_of_mem_Ioo hz
  have hT : HasDerivWithinAt (fun y => √(R y / g) * φ y)
      (R' / g / (2 * √(R x / g)) * φ x + √(R x / g) * φ') (Ioi x) x :=
    (HasDerivWithinAt.sqrt (hRd.div_const g) (div_pos hRx hg).ne').fun_mul hφd
  have ew : ∀ y, wireTime g u y = √(R y / g) * φ y := fun y => by
    rw [wireTime, fieldTime, hR, div_div, mul_comm g]
  refine (hT.congr (fun y _ => ew y) (ew x)).congr_deriv ?_
  -- the gradient of the time is `(1, cot(φ/2))/(2√(gR))`
  have id1 : R' * φ x + 2 * R x * φ'
      = 1 + cos (φ x / 2) / sin (φ x / 2) * u' x := by
    have c : cos (φ x) = 1 - 2 * sin (φ x / 2) ^ 2 := by
      rw [show cos (φ x) = cos (2 * (φ x / 2)) by ring_nf, cos_two_mul, cos_sq']
      ring
    have s : sin (φ x) = 2 * sin (φ x / 2) * cos (φ x / 2) := by
      rw [← sin_two_mul]
      ring_nf
    have := hs.ne'
    clear_value R φ' R' φ
    rw [e2]
    conv_rhs => lhs; rw [e1]
    rw [c, s]
    field_simp
    linear_combination (-(2 * R x * φ' * sin (φ x / 2))) * sin_sq_add_cos_sq (φ x / 2)
  change _ = (1 + cos (φ x / 2) / sin (φ x / 2) * u' x) / (2 * √(g * R x))
  rw [← id1, sqrt_div hRx.le, sqrt_mul hg.le]
  have h1 := (sqrt_pos.2 hg).ne'
  have h2 := (sqrt_pos.2 hRx).ne'
  have h3 : √g ^ 2 = g := sq_sqrt hg.le
  have h4 : √(R x) ^ 2 = R x := sq_sqrt hRx.le
  field_simp
  rw [h3, h4]
  ring

/-- **Cauchy and Schwarz**: the time of the field grows at most as fast as the time on the wire,
and equally fast only if the wire has the slope `cot(φ/2)` of the field. -/
theorem field_le {g y R φ p : ℝ} (hg : 0 < g) (hR : 0 < R) (hφ : φ ∈ Ioo 0 (2 * π))
    (hy : y = R * (1 - cos φ)) :
    (1 + cos (φ / 2) / sin (φ / 2) * p) / (2 * √(g * R)) ≤ √((1 + p ^ 2) / (2 * g * y)) ∧
      ((1 + cos (φ / 2) / sin (φ / 2) * p) / (2 * √(g * R)) = √((1 + p ^ 2) / (2 * g * y)) →
        sin (φ / 2) * p = cos (φ / 2)) := by
  have hz : φ / 2 ∈ Ioo 0 π := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hs := sin_pos_of_mem_Ioo hz
  set s := sin (φ / 2) with hsd
  set c := cos (φ / 2) with hcd
  have hsc : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  have hgR := sqrt_pos.2 (mul_pos hg hR)
  have hD : 0 < 2 * s * √(g * R) := by positivity
  have e1 : (1 + c / s * p) / (2 * √(g * R)) = (s + c * p) / (2 * s * √(g * R)) := by
    field_simp
  have e2 : √((1 + p ^ 2) / (2 * g * y)) = √(1 + p ^ 2) / (2 * s * √(g * R)) := by
    have : 2 * g * y = (2 * s * √(g * R)) ^ 2 := by
      have c2 : cos φ = 1 - 2 * s ^ 2 := by
        rw [show cos φ = cos (2 * (φ / 2)) by ring_nf, cos_two_mul, cos_sq', ← hsd]
        ring
      rw [mul_pow, sq_sqrt (mul_pos hg hR).le, hy, c2]
      ring
    rw [this, sqrt_div (by positivity), sqrt_sq hD.le]
  have lagrange : (s + c * p) ^ 2 + (s * p - c) ^ 2 = 1 + p ^ 2 := by
    linear_combination (1 + p ^ 2) * hsc
  rw [e1, e2]
  refine ⟨div_le_div_of_nonneg_right (le_sqrt_of_sq_le ?_) hD.le, fun h => ?_⟩
  · linarith [sq_nonneg (s * p - c)]
  · rw [div_left_inj₀ hD.ne'] at h
    have h2 : (s + c * p) ^ 2 = 1 + p ^ 2 := by rw [h, sq_sqrt (by positivity)]
    have : (s * p - c) ^ 2 = 0 := by linarith
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- On every part of a wire the time is at least the difference of the times of the field. -/
theorem wireTime_sub_le (hg : 0 < g) (hc : IsDescentCurve g a h u u') {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ a) :
    wireTime g u y - wireTime g u x ≤ ∫ t in x..y, descentIntegrand g u u' t := by
  have hmem : ∀ t ∈ Ioo x y, t ∈ Ioo 0 a := fun t ht =>
    ⟨hx.trans_lt ht.1, ht.2.trans_le hy⟩
  have key : ∀ t ∈ Ioo x y, ∃ d, HasDerivWithinAt (wireTime g u) d (Ioi t) t
      ∧ d ≤ descentIntegrand g u u' t := fun t ht => by
    obtain ⟨_, _, _, hW, -, -⟩ := hasDerivWithinAt_field hg hc (hmem t ht)
    have hut := hc.pos t ⟨(hmem t ht).1, (hmem t ht).2.le⟩
    have s := (field_spec (hmem t ht).1 hut).1
    have hc1 := one_sub_cos_pos s
    exact ⟨_, hW, (field_le hg (div_pos hut hc1) s (div_mul_cancel₀ _ hc1.ne').symm).1⟩
  choose! d hd using key
  refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hxy
    ((continuousOn_wireTime hg hc).mono (Icc_subset_Icc hx hy))
    (fun t ht => (hd t ht).1) ?_ (fun t ht => (hd t ht).2)
  have := (intervalIntegrable_iff_integrableOn_Icc_of_le (hx.trans (hxy.trans hy))).1 hc.integrable
  exact this.mono_set (Icc_subset_Icc hx hy)

end PhysicsMath.ClassicalMechanics.Pendulum
