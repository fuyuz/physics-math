module

public import PhysicsMath.Mathematics.BoundedHalfLineSolution

/-!
# The edge of a nerve pulse in McKean's caricature

A fibre carries a voltage `v(x, t)` with diffusion, a leak, and a source that is switched on where
`v` exceeds the threshold `α`: `v_t = v_xx - v + H(v - α)`. A front that joins the excited state
`v = 1` to the rest `v = 0` moves with the speed `c = (1 - 2α) / √(α (1 - α))`: the excitation
spreads exactly if `α < 1/2`.

## Physical assumptions
The equation is an input that describes the system (McKean): the cubic source of Nagumo's equation
is replaced by a step, and there is no recovery, so that the front is not followed by the end of the
pulse. For the smooth cubic source see `StatisticalMechanics/Nucleation/Fronts.lean`.

## Main definitions
- `IsMcKeanFront α c φ φ'`: a bounded profile `φ` of a front `v(x, t) = φ(x - c t)` that crosses
  the threshold at `0`

## Main results
- `isMcKeanFront_frontProfile`: the front exists with the speed `frontSpeed α`
- `IsMcKeanFront.speed_eq`: every front has this speed and the same profile
- `frontSpeed_pos_iff`: it moves into the rest exactly if `α < 1/2`
- `IsMcKeanFront.hasDerivAt_time`: the travelling profile solves the equation off the front

## Not covered
Pulses with recovery, stability of the front.

## References
- H. P. McKean, *Nagumo's equation*, Adv. Math. **4**, 209 (1970),
  doi 10.1016/0001-8708(70)90023-X
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ExcitableMedia

open Mathematics

/-- **A front** of `v_t = v_xx - v + H(v - α)` with the speed `c`: the profile `φ` of
`v(x, t) = φ(x - c t)` solves `φ'' + c φ' - φ + H(φ - α) = 0` away from `0`, crosses the threshold
there, and is bounded. -/
structure IsMcKeanFront (α c : ℝ) (φ φ' : ℝ → ℝ) : Prop where
  /-- `φ'` is the slope of the profile, everywhere. -/
  hasDerivAt : ∀ z, HasDerivAt φ (φ' z) z
  /-- The slope has no jump. -/
  continuous_deriv : Continuous φ'
  /-- The equation of the travelling profile. -/
  equation : ∀ z, z ≠ 0 →
    HasDerivAt φ' (φ z - (if α < φ z then 1 else 0) - c * φ' z) z
  /-- The profile is at the threshold at `0`, -/
  threshold : φ 0 = α
  /-- above it behind the front, -/
  above : ∀ z, z < 0 → α < φ z
  /-- and below it ahead of the front. -/
  below : ∀ z, 0 < z → φ z < α
  /-- The voltage is bounded. -/
  bounded : ∃ M, ∀ z, |φ z| ≤ M

/-- The speed `(1 - 2α) / √(α (1 - α))`. -/
noncomputable def frontSpeed (α : ℝ) : ℝ := (1 - 2 * α) / √(α * (1 - α))

/-- The profile: `1 - (1 - α) e^{λ z}` behind the front and `α e^{-z/λ}` ahead of it, with
`λ = √(α / (1 - α))`. -/
noncomputable def frontProfile (α z : ℝ) : ℝ :=
  if z ≤ 0 then 1 - (1 - α) * exp (√(α / (1 - α)) * z)
  else α * exp (-(√(α / (1 - α)))⁻¹ * z)

/-- The slope of `frontProfile`. -/
noncomputable def frontSlope (α z : ℝ) : ℝ :=
  if z ≤ 0 then -((1 - α) * √(α / (1 - α))) * exp (√(α / (1 - α)) * z)
  else -(α * (√(α / (1 - α)))⁻¹) * exp (-(√(α / (1 - α)))⁻¹ * z)

variable {α c : ℝ} {φ φ' : ℝ → ℝ}

theorem frontSpeed_pos_iff (h0 : 0 < α) (h1 : α < 1) : 0 < frontSpeed α ↔ α < 1 / 2 := by
  have h : 0 < √(α * (1 - α)) := sqrt_pos.2 (mul_pos h0 (sub_pos.2 h1))
  rw [frontSpeed, div_pos_iff_of_pos_right h]
  constructor <;> intro <;> linarith

private theorem frontSpeed_eq (h0 : 0 < α) (h1 : α < 1) :
    frontSpeed α = (√(α / (1 - α)))⁻¹ - √(α / (1 - α)) := by
  have h1' : 0 < 1 - α := sub_pos.2 h1
  have ha : 0 < √α := sqrt_pos.2 h0
  have hb : 0 < √(1 - α) := sqrt_pos.2 h1'
  rw [frontSpeed, sqrt_mul h0.le, sqrt_div h0.le, inv_div]
  field_simp
  rw [sq_sqrt h0.le, sq_sqrt h1'.le]
  ring

private theorem hasDerivAt_of_Iic_Ici {f g h : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) (e : f' = g') (e0 : f 0 = g 0)
    (hl : ∀ z, z ≤ 0 → h z = f z) (hr : ∀ z, 0 < z → h z = g z) : HasDerivAt h f' 0 := by
  have h1 : HasDerivWithinAt h f' (Iic 0) 0 :=
    hf.hasDerivWithinAt.congr_of_mem (fun z hz => hl z hz) self_mem_Iic
  have h2 : HasDerivWithinAt h f' (Ici 0) 0 := by
    have hg' : HasDerivWithinAt g f' (Ici 0) 0 := e ▸ hg.hasDerivWithinAt
    refine hg'.congr_of_mem (fun z (hz : 0 ≤ z) => ?_) self_mem_Ici
    rcases hz.eq_or_lt with rfl | hz
    · rw [hl 0 le_rfl, e0]
    · exact hr z hz
  have := h1.union h2
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- **The front exists**, with the speed `frontSpeed α`. -/
theorem isMcKeanFront_frontProfile (h0 : 0 < α) (h1 : α < 1) :
    IsMcKeanFront α (frontSpeed α) (frontProfile α) (frontSlope α) := by
  have h1' : 0 < 1 - α := sub_pos.2 h1
  set l := √(α / (1 - α)) with hl
  have hl0 : 0 < l := sqrt_pos.2 (div_pos h0 h1')
  have hl2 : l ^ 2 * (1 - α) = α := by
    rw [hl, sq_sqrt (div_pos h0 h1').le, div_mul_cancel₀ _ h1'.ne']
  have hexp : ∀ a z : ℝ, HasDerivAt (fun z => exp (a * z)) (exp (a * z) * a) z := fun a z => by
    simpa using ((hasDerivAt_id z).const_mul a).exp
  have hL : ∀ z, HasDerivAt (fun z => 1 - (1 - α) * exp (l * z))
      (-((1 - α) * l) * exp (l * z)) z := fun z =>
    (((hexp l z).const_mul (1 - α)).const_sub 1).congr_deriv (by ring)
  have hR : ∀ z, HasDerivAt (fun z => α * exp (-l⁻¹ * z))
      (-(α * l⁻¹) * exp (-l⁻¹ * z)) z := fun z =>
    ((hexp (-l⁻¹) z).const_mul α).congr_deriv (by ring)
  have hL' : ∀ z, HasDerivAt (fun z => -((1 - α) * l) * exp (l * z))
      (-((1 - α) * l ^ 2) * exp (l * z)) z := fun z =>
    ((hexp l z).const_mul _).congr_deriv (by ring)
  have hR' : ∀ z, HasDerivAt (fun z => -(α * l⁻¹) * exp (-l⁻¹ * z))
      (α * l⁻¹ ^ 2 * exp (-l⁻¹ * z)) z := fun z =>
    ((hexp (-l⁻¹) z).const_mul _).congr_deriv (by ring)
  have eφl : ∀ z, z ≤ 0 → frontProfile α z = 1 - (1 - α) * exp (l * z) := fun z hz =>
    ite_eq_left hz
  have eφr : ∀ z, 0 < z → frontProfile α z = α * exp (-l⁻¹ * z) := fun z hz =>
    ite_eq_right hz.not_ge
  have esl : ∀ z, z ≤ 0 → frontSlope α z = -((1 - α) * l) * exp (l * z) := fun z hz =>
    ite_eq_left hz
  have esr : ∀ z, 0 < z → frontSlope α z = -(α * l⁻¹) * exp (-l⁻¹ * z) := fun z hz =>
    ite_eq_right hz.not_ge
  have hmatch : -((1 - α) * l) = -(α * l⁻¹) := by
    rw [neg_inj, ← div_eq_mul_inv, eq_div_iff hl0.ne']
    linear_combination hl2
  have habove : ∀ z, z < 0 → α < frontProfile α z := fun z hz => by
    have : exp (l * z) < 1 := exp_lt_one_iff.2 (mul_neg_of_pos_of_neg hl0 hz)
    rw [eφl z hz.le]
    nlinarith [mul_lt_mul_of_pos_left this h1']
  have hbelow : ∀ z, 0 < z → frontProfile α z < α := fun z hz => by
    have : exp (-l⁻¹ * z) < 1 :=
      exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.2 hl0)) hz)
    rw [eφr z hz]
    exact mul_lt_of_lt_one_right h0 this
  have hev : ∀ z, z < 0 → frontProfile α =ᶠ[𝓝 z] (fun z => 1 - (1 - α) * exp (l * z)) ∧
      frontSlope α =ᶠ[𝓝 z] (fun z => -((1 - α) * l) * exp (l * z)) := fun z hz =>
    ⟨(eventually_lt_nhds hz).mono fun y hy => eφl y hy.le,
      (eventually_lt_nhds hz).mono fun y hy => esl y hy.le⟩
  have hev' : ∀ z, 0 < z → frontProfile α =ᶠ[𝓝 z] (fun z => α * exp (-l⁻¹ * z)) ∧
      frontSlope α =ᶠ[𝓝 z] (fun z => -(α * l⁻¹) * exp (-l⁻¹ * z)) := fun z hz =>
    ⟨(eventually_gt_nhds hz).mono fun y hy => eφr y hy,
      (eventually_gt_nhds hz).mono fun y hy => esr y hy⟩
  have hzero : frontProfile α 0 = α := by
    rw [eφl 0 le_rfl, mul_zero, exp_zero, mul_one, sub_sub_cancel]
  have hd : ∀ z, HasDerivAt (frontProfile α) (frontSlope α z) z := by
    intro z
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · rw [esl z hz.le]
      exact (hL z).congr_of_eventuallyEq (hev z hz).1
    · rw [esl 0 le_rfl]
      refine hasDerivAt_of_Iic_Ici (hL 0) (hR 0) ?_ ?_ eφl eφr
      · rw [mul_zero, mul_zero, exp_zero, mul_one, mul_one, hmatch]
      · rw [mul_zero, mul_zero, exp_zero, mul_one, mul_one, sub_sub_cancel]
    · rw [esr z hz]
      exact (hR z).congr_of_eventuallyEq (hev' z hz).1
  refine ⟨hd, ?_, fun z hz => ?_, hzero, habove, hbelow, 1 + |α| + |1 - α|, fun z => ?_⟩
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun z hz => ?_
    rw [hz, mul_zero, mul_zero, exp_zero, mul_one, mul_one, ← hl, hmatch]
  · rw [frontSpeed_eq h0 h1, ← hl]
    rcases hz.lt_or_gt with hz | hz
    · rw [ite_eq_left (habove z hz), eφl z hz.le, esl z hz.le]
      refine ((hL' z).congr_of_eventuallyEq (hev z hz).2).congr_deriv ?_
      have := hl0.ne'
      field_simp
      ring
    · rw [ite_eq_right (hbelow z hz).not_gt, eφr z hz, esr z hz]
      refine ((hR' z).congr_of_eventuallyEq (hev' z hz).2).congr_deriv ?_
      have := hl0.ne'
      field_simp
      ring
  · have ha := abs_nonneg α
    have hb := abs_nonneg (1 - α)
    rcases le_or_gt z 0 with hz | hz
    · have he : exp (l * z) ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hl0.le hz)
      rw [eφl z hz]
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_pos (exp_pos _)]
      linarith [mul_le_of_le_one_right hb he]
    · have he : exp (-l⁻¹ * z) ≤ 1 := exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (inv_pos.2 hl0).le) hz.le)
      rw [eφr z hz, abs_mul, abs_of_pos (exp_pos _)]
      linarith [mul_le_of_le_one_right ha he]

/-- **The speed and the shape of the front are determined**: every front has the speed
`(1 - 2α) / √(α (1 - α))` and the profile `frontProfile α`. -/
theorem IsMcKeanFront.speed_eq (h : IsMcKeanFront α c φ φ') (h0 : 0 < α) (h1 : α < 1) :
    c = frontSpeed α ∧ φ = frontProfile α := by
  obtain ⟨M, hM⟩ := h.bounded
  have h1' : 0 < 1 - α := sub_pos.2 h1
  have hc : Continuous φ :=
    continuous_iff_continuousAt.2 fun z => (h.hasDerivAt z).continuousAt
  have hc' := h.continuous_deriv
  -- ahead of the front
  obtain ⟨hr, hr'⟩ := eq_mul_exp_of_bounded (c := c) (M := M) hc.continuousOn hc'.continuousOn
    (fun t _ => h.hasDerivAt t) (fun t ht => by
      refine (h.equation t ht.ne').congr_deriv ?_
      rw [ite_eq_right (h.below t ht).not_gt, sub_zero]) (fun t _ => hM t)
  -- behind the front, reflected
  obtain ⟨hl, hl'⟩ := eq_mul_exp_of_bounded (c := -c) (M := M + 1) (u := fun t => φ (-t) - 1)
    (u' := fun t => -φ' (-t)) (by fun_prop) (by fun_prop)
    (fun t _ => by
      have := ((h.hasDerivAt (-t)).comp t (hasDerivAt_neg t)).sub_const 1
      exact this.congr_deriv (by ring))
    (fun t ht => by
      have := ((h.equation (-t) (neg_neg_of_pos ht).ne).comp t (hasDerivAt_neg t)).neg
      refine this.congr_deriv ?_
      rw [ite_eq_left (h.above _ (neg_neg_of_pos ht))]
      ring)
    (fun t _ => (abs_sub _ _).trans (by rw [abs_one]; linarith [hM (-t)]))
  simp only [neg_zero, h.threshold] at hl' hr' hr hl
  set p := decayRoot c with hp
  set q := decayRoot (-c) with hq
  have hp0 : p < 0 := decayRoot_neg c
  have hq0 : q < 0 := decayRoot_neg (-c)
  have hpq : p * q = 1 := by
    have e : √((-c) ^ 2 + 4) = √(c ^ 2 + 4) := by rw [neg_sq]
    have hs := sq_sqrt (show (0 : ℝ) ≤ c ^ 2 + 4 by positivity)
    rw [hp, hq, decayRoot, decayRoot, e]
    linear_combination hs / 4
  have hsum : p - q = -c := by
    have e : √((-c) ^ 2 + 4) = √(c ^ 2 + 4) := by rw [neg_sq]
    rw [hp, hq, decayRoot, decayRoot, e]
    ring
  have hmatch : p * α = q * (1 - α) := by linear_combination -hr' - hl'
  set l := √(α / (1 - α)) with hldef
  have hl0 : 0 < l := sqrt_pos.2 (div_pos h0 h1')
  have hql : q = -l := by
    have e : q ^ 2 = α / (1 - α) := by
      rw [eq_div_iff h1'.ne']
      linear_combination -q * hmatch + α * hpq
    rw [hldef, ← e, sqrt_sq_eq_abs, abs_of_neg hq0, neg_neg]
  have hpl : p = -l⁻¹ := by
    have : p * l = -1 := by
      rw [hql] at hpq
      linear_combination -hpq
    rw [inv_eq_one_div, ← neg_div, eq_div_iff hl0.ne']
    exact this
  refine ⟨?_, funext fun z => ?_⟩
  · rw [frontSpeed_eq h0 h1, ← hldef]
    linear_combination hsum - hpl + hql
  unfold frontProfile
  rw [← hldef]
  split_ifs with hz
  · have := hl (-z) (neg_nonneg.2 hz)
    rw [neg_neg, hql, neg_mul_neg] at this
    linear_combination this
  · rw [hr z (not_le.1 hz).le, hpl]

/-- **The travelling profile solves the equation** `v_t = v_xx - v + H(v - α)` off the front: the
derivative in the time of `v(x, t) = φ(x - c t)` is `v_xx - v + H(v - α)`, with `v_xx` the
derivative of the slope. -/
theorem IsMcKeanFront.hasDerivAt_time (h : IsMcKeanFront α c φ φ') {x t : ℝ}
    (hx : x - c * t ≠ 0) :
    ∃ vxx, HasDerivAt (fun y => φ' (y - c * t)) vxx x ∧
      HasDerivAt (fun s => φ (x - c * s))
        (vxx - φ (x - c * t) + if α < φ (x - c * t) then 1 else 0) t := by
  refine ⟨_, (h.equation _ hx).comp_sub_const x (c * t), ?_⟩
  have h1 : HasDerivAt (fun s => x - c * s) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub x
  refine ((h.hasDerivAt _).comp t h1).congr_deriv ?_
  ring

end PhysicsMath.StatisticalMechanics.ExcitableMedia
