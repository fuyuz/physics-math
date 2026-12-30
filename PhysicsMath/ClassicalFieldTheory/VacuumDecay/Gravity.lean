module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.ClassicalFieldTheory.VacuumDecay.ThinWall
public import PhysicsMath.Mathematics.SqrtCube

/-!
# Decay of the vacuum with gravity (Coleman and De Luccia)

For the metric `dξ² + ρ(ξ)² dΩ₃²` and a field `φ(ξ)` (`ħ = c = 1`, `κ = 8πG`) the constraint of
Einstein's equations is `ρ'² = 1 + (κρ²/3)(φ'²/2 - U)`, and the action of a solution is
`4π² ∫ (ρ³ U - 3ρ/κ) dξ`. Where the field is constant and the region grows,
`ρ' = √(1 - κUρ²/3)`, and the action of the region up to the radius `ρ` is
`(12π²/(κ²U)) ((1 - κUρ²/3)^(3/2) - 1)`, and `-6π²ρ²/κ` for `U = 0`. So a bubble with a thin
wall of the radius `ρ` has the action `B(ρ) = 2π² ρ³ σ + S_inside(ρ) - S_outside(ρ)`.

With `L² = 3/(κε)`, `R₀ = 3σ/ε` and `B₀ = 27π²σ⁴/(2ε³)`:
* from `U = 0` to `U = -ε`: if `R₀ < 2L`, `B` has exactly one critical point,
  `ρ = R₀/(1 - (R₀/2L)²)`, with `B = B₀/(1 - (R₀/2L)²)²`; if `R₀ ≥ 2L` there is none: within the
  thin-wall approximation, gravity makes the vacuum stable;
* from `U = ε` to `U = 0`: `ρ = R₀/(1 + (R₀/2L)²)`, `B = B₀/(1 + (R₀/2L)²)²`: gravity helps the
  decay. This holds for `R₀ ≤ 2L`, where the region outside of the bubble is at most half of a
  sphere.

## Physical assumptions
The constraint and the action on solutions are inputs; they follow from the Euclidean action of
gravity and the field, which is not formalized here. The thin wall is an approximation. That the
decay rate is `∼ e^{-B}` is not derived.

## Main definitions
- `SatisfiesConstraint κ U ρ φ s`, `gravAction κ U ρ φ X`
- `regionAction κ U ρ`, `gravWallAction κ σ U_in U_out ρ`, `gravLength κ ε`

## Main results
- `gravAction_const`: the action of a region with constant field is `regionAction`
- `gravWallAction_flat_to_negative_critical`, `gravWallAction_flat_to_negative_stable`
- `gravWallAction_positive_to_flat_critical`
- `gravAction_sphere`: the action `-24π²/(κ²U)` of the whole sphere, and `hawkingMoss`

## Not covered
The bounce with gravity as a solution of the coupled equations, and the negative modes of the
action.

## References
- S. Coleman, F. De Luccia, *Gravitational effects on and of vacuum decay*, Phys. Rev. D **21**,
  3305 (1980), doi 10.1103/PhysRevD.21.3305
- S. W. Hawking, I. G. Moss, *Supercooled phase transitions in the very early universe*,
  Phys. Lett. B **110**, 35 (1982), doi 10.1016/0370-2693(82)90946-7
-/

@[expose] public section

open Set Real MeasureTheory PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Nucleation
open scoped Topology

namespace PhysicsMath.ClassicalFieldTheory.VacuumDecay

variable {κ σ ε X ρ₀ : ℝ} {U ρ φ : ℝ → ℝ}

/-- The **constraint** `ρ'² = 1 + (κρ²/3)(φ'²/2 - U(φ))` at the points of `s`. -/
def SatisfiesConstraint (κ : ℝ) (U ρ φ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ ξ ∈ s, deriv ρ ξ ^ 2 = 1 + κ * ρ ξ ^ 2 / 3 * (deriv φ ξ ^ 2 / 2 - U (φ ξ))

/-- The **action** `4π² ∫_0^X (ρ³ U(φ) - 3ρ/κ) dξ` of a solution. -/
noncomputable def gravAction (κ : ℝ) (U ρ φ : ℝ → ℝ) (X : ℝ) : ℝ :=
  4 * π ^ 2 * ∫ ξ in (0)..X, (ρ ξ ^ 3 * U (φ ξ) - 3 * ρ ξ / κ)

/-- The action of the region up to the radius `r` in which the potential has the constant value
`V`. -/
noncomputable def regionAction (κ V r : ℝ) : ℝ :=
  if V = 0 then -(6 * π ^ 2 * r ^ 2 / κ)
  else 12 * π ^ 2 / (κ ^ 2 * V) * (√(1 - κ * V * r ^ 2 / 3) ^ 3 - 1)

private theorem hasDerivAt_regionAction (hκ : κ ≠ 0) (V r : ℝ) :
    HasDerivAt (regionAction κ V)
      (-(12 * π ^ 2 * r / κ) * √(1 - κ * V * r ^ 2 / 3)) r := by
  by_cases hV : V = 0
  · have e : regionAction κ V = fun r => -(6 * π ^ 2 * r ^ 2 / κ) := by
      funext s
      rw [regionAction, ite_eq_left hV]
    rw [e]
    refine (((hasDerivAt_pow 2 r).const_mul (6 * π ^ 2)).div_const κ).neg.congr_deriv ?_
    rw [hV]
    simp
    ring
  · have e : regionAction κ V
        = fun r => 12 * π ^ 2 / (κ ^ 2 * V) * (√(1 - κ * V * r ^ 2 / 3) ^ 3 - 1) := by
      funext s
      rw [regionAction, ite_eq_right hV]
    rw [e]
    have hi : HasDerivAt (fun r => 1 - κ * V * r ^ 2 / 3) (-(κ * V * (2 * r) / 3)) r := by
      refine ((((hasDerivAt_pow 2 r).const_mul (κ * V)).div_const 3).const_sub 1).congr_deriv ?_
      push_cast
      ring
    refine ((((hasDerivAt_sqrt_pow_three _).comp r hi).sub_const 1).const_mul
      (12 * π ^ 2 / (κ ^ 2 * V))).congr_deriv ?_
    field_simp

/-- **The action of a region with a constant field**: a solution of the constraint that starts at
`ρ = 0` and grows has the action `regionAction` of the radius that it reaches. -/
theorem gravAction_const (hκ : κ ≠ 0) (hX : 0 ≤ X) {u : ℝ} (hρ : Differentiable ℝ ρ)
    (h0 : ρ 0 = 0) (hmono : ∀ ξ ∈ Icc 0 X, 0 ≤ deriv ρ ξ)
    (hc : SatisfiesConstraint κ U ρ (fun _ => u) (Icc 0 X)) :
    gravAction κ U ρ (fun _ => u) X = regionAction κ (U u) (ρ X) := by
  have hsq : ∀ ξ ∈ Icc 0 X, deriv ρ ξ ^ 2 = 1 - κ * U u * ρ ξ ^ 2 / 3 := by
    intro ξ hξ
    rw [hc ξ hξ, deriv_const]
    ring
  have hd : ∀ ξ ∈ uIcc 0 X, HasDerivAt (fun ξ => regionAction κ (U u) (ρ ξ))
      (4 * π ^ 2 * (ρ ξ ^ 3 * U u - 3 * ρ ξ / κ)) ξ := by
    intro ξ hξ
    rw [uIcc_of_le hX] at hξ
    have h1 : 0 ≤ 1 - κ * U u * ρ ξ ^ 2 / 3 := (hsq ξ hξ) ▸ sq_nonneg _
    have h2 : deriv ρ ξ = √(1 - κ * U u * ρ ξ ^ 2 / 3) := by
      rw [← hsq ξ hξ, sqrt_sq (hmono ξ hξ)]
    refine ((hasDerivAt_regionAction hκ _ _).comp ξ (hρ ξ).hasDerivAt).congr_deriv ?_
    rw [h2, mul_assoc, mul_self_sqrt h1]
    field_simp
    ring
  have hcont : Continuous fun ξ => 4 * π ^ 2 * (ρ ξ ^ 3 * U u - 3 * ρ ξ / κ) := by
    have := hρ.continuous
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  have hz : regionAction κ (U u) 0 = 0 := by
    rw [regionAction]
    split <;> simp
  rw [gravAction, h, h0, hz, sub_zero]

/-! ### The thin wall -/

/-- The action `2π² ρ³ σ + S_inside(ρ) - S_outside(ρ)` of a bubble of the radius `r` with a thin
wall of the tension `σ`. -/
noncomputable def gravWallAction (κ σ Uin Uout r : ℝ) : ℝ :=
  2 * π ^ 2 * r ^ 3 * σ + regionAction κ Uin r - regionAction κ Uout r

/-- The length `L = √(3/(κε))`, the radius of curvature that belongs to the energy density `ε`. -/
noncomputable def gravLength (κ ε : ℝ) : ℝ := √(3 / (κ * ε))

theorem gravLength_pos (hκ : 0 < κ) (hε : 0 < ε) : 0 < gravLength κ ε :=
  sqrt_pos.2 (div_pos three_pos (mul_pos hκ hε))

private theorem coupling_eq (hκ : 0 < κ) (hε : 0 < ε) : κ = 3 / (ε * gravLength κ ε ^ 2) := by
  rw [gravLength, sq_sqrt (by positivity)]
  have := hκ.ne'
  have := hε.ne'
  field_simp

private theorem hasDerivAt_wall (hκ : κ ≠ 0) (σ Uin Uout r : ℝ) :
    HasDerivAt (gravWallAction κ σ Uin Uout)
      (6 * π ^ 2 * r ^ 2 * σ - 12 * π ^ 2 * r / κ
        * (√(1 - κ * Uin * r ^ 2 / 3) - √(1 - κ * Uout * r ^ 2 / 3))) r := by
  refine (((((hasDerivAt_pow 3 r).const_mul (2 * π ^ 2)).mul_const σ).add
    (hasDerivAt_regionAction hκ _ _)).sub (hasDerivAt_regionAction hκ _ _)).congr_deriv ?_
  push_cast
  ring

/-- The derivative of the action of a bubble of negative energy in flat space. -/
private theorem hasDerivAt_flat_to_negative (hκ : 0 < κ) (hε : 0 < ε) (σ r : ℝ) :
    HasDerivAt (gravWallAction κ σ (-ε) 0)
      (2 * π ^ 2 * r * (3 * r * σ
        - 2 * ε * gravLength κ ε ^ 2 * (√(1 + r ^ 2 / gravLength κ ε ^ 2) - 1))) r := by
  set L := gravLength κ ε with hL
  have hL0 : 0 < L := gravLength_pos hκ hε
  have hk : κ = 3 / (ε * L ^ 2) := coupling_eq hκ hε
  have e : 1 - κ * -ε * r ^ 2 / 3 = 1 + r ^ 2 / L ^ 2 := by
    rw [hk]
    have := hε.ne'
    have := hL0.ne'
    field_simp
    ring
  refine (hasDerivAt_wall hκ.ne' σ (-ε) 0 r).congr_deriv ?_
  rw [e, mul_zero, zero_mul, zero_div, sub_zero, sqrt_one, hk]
  have := hε.ne'
  have := hL0.ne'
  field_simp
  ring

/-- **From `U = 0` to `U = -ε`**: the action of the bubble is stationary at the radius `r > 0`
exactly if `R₀ < 2L` and `r = R₀/(1 - (R₀/2L)²)`, with `R₀ = 3σ/ε`. -/
theorem gravWallAction_flat_to_negative_critical (hκ : 0 < κ) (hε : 0 < ε) (hσ : 0 < σ)
    {r : ℝ} (hr : 0 < r) :
    deriv (gravWallAction κ σ (-ε) 0) r = 0 ↔ 3 * σ / ε < 2 * gravLength κ ε ∧
      r = 3 * σ / ε / (1 - (3 * σ / ε / (2 * gravLength κ ε)) ^ 2) := by
  rw [(hasDerivAt_flat_to_negative hκ hε σ r).deriv]
  set L := gravLength κ ε with hL
  have hL0 : 0 < L := gravLength_pos hκ hε
  set R := 3 * σ / ε with hR
  have hR0 : 0 < R := by positivity
  set w := √(1 + r ^ 2 / L ^ 2) with hw
  have hw0 : 0 ≤ w := sqrt_nonneg _
  have hw2 : w ^ 2 = 1 + r ^ 2 / L ^ 2 := sq_sqrt (by positivity)
  have h1 : 2 * π ^ 2 * r * (3 * r * σ - 2 * ε * L ^ 2 * (w - 1)) = 0
      ↔ w = 1 + R * r / (2 * L ^ 2) := by
    have e : 3 * r * σ - 2 * ε * L ^ 2 * (w - 1)
        = 2 * ε * L ^ 2 * (1 + R * r / (2 * L ^ 2) - w) := by
      rw [hR]
      have := hε.ne'
      have := hL0.ne'
      field_simp
      ring
    rw [e, mul_eq_zero, or_iff_right (by positivity), mul_eq_zero, or_iff_right (by positivity),
      sub_eq_zero, eq_comm]
  have h2 : w = 1 + R * r / (2 * L ^ 2) ↔ r * (1 - (R / (2 * L)) ^ 2) = R := by
    have h3 : (1 + R * r / (2 * L ^ 2)) ^ 2 - (1 + r ^ 2 / L ^ 2)
        = r / L ^ 2 * (R - r * (1 - (R / (2 * L)) ^ 2)) := by
      have := hL0.ne'
      field_simp
      ring
    rw [← sq_eq_sq₀ hw0 (by positivity), hw2, eq_comm, ← sub_eq_zero, h3, mul_eq_zero,
      or_iff_right (by positivity), sub_eq_zero, eq_comm]
  rw [h1, h2]
  have hk : R < 2 * L ↔ 0 < 1 - (R / (2 * L)) ^ 2 := by
    rw [sub_pos, sq_lt_one_iff₀ (by positivity), div_lt_one (by positivity)]
  constructor
  · intro h
    have h0 : 0 < 1 - (R / (2 * L)) ^ 2 := pos_of_mul_pos_right (by rw [h]; exact hR0) hr.le
    exact ⟨hk.2 h0, by rw [eq_div_iff h0.ne', h]⟩
  · rintro ⟨h3, h4⟩
    rw [h4, div_mul_cancel₀ _ (hk.1 h3).ne']

/-- **Gravity makes the vacuum stable**, within the thin-wall approximation: if `R₀ ≥ 2L`, the
action of the bubble increases with its radius without any critical point. -/
theorem gravWallAction_flat_to_negative_stable (hκ : 0 < κ) (hε : 0 < ε) (hσ : 0 < σ)
    (h : 2 * gravLength κ ε ≤ 3 * σ / ε) {r : ℝ} (hr : 0 < r) :
    0 < deriv (gravWallAction κ σ (-ε) 0) r := by
  have hne : ∀ s, 0 < s → deriv (gravWallAction κ σ (-ε) 0) s ≠ 0 := fun s hs h0 =>
    absurd ((gravWallAction_flat_to_negative_critical hκ hε hσ hs).1 h0).1 (not_lt.2 h)
  refine lt_of_le_of_ne ?_ (hne r hr).symm
  rw [(hasDerivAt_flat_to_negative hκ hε σ r).deriv]
  set L := gravLength κ ε with hL
  have hL0 : 0 < L := gravLength_pos hκ hε
  have h1 : √(1 + r ^ 2 / L ^ 2) ≤ 1 + r / L := by
    have h2 : 0 ≤ r / L := by positivity
    rw [sqrt_le_iff, ← div_pow]
    exact ⟨by positivity, by nlinarith⟩
  have h3 : 2 * ε * L ^ 2 * (√(1 + r ^ 2 / L ^ 2) - 1) ≤ 2 * ε * L * r := by
    refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 h1) (by positivity)).trans_eq ?_
    have := hL0.ne'
    field_simp
  have h4 : 2 * ε * L * r ≤ 3 * r * σ := by
    rw [le_div_iff₀ hε] at h
    have := mul_le_mul_of_nonneg_right h hr.le
    linarith
  exact mul_nonneg (by positivity) (by linarith)

/-- The value `B₀/(1 - (R₀/2L)²)²` of the action at the critical bubble. -/
theorem gravWallAction_flat_to_negative_value (hκ : 0 < κ) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (h : 3 * σ / ε < 2 * gravLength κ ε) :
    gravWallAction κ σ (-ε) 0 (3 * σ / ε / (1 - (3 * σ / ε / (2 * gravLength κ ε)) ^ 2))
      = thinWallAction 4 σ ε (3 * σ / ε)
        / (1 - (3 * σ / ε / (2 * gravLength κ ε)) ^ 2) ^ 2 := by
  set L := gravLength κ ε with hL
  have hL0 : 0 < L := gravLength_pos hκ hε
  have hk : κ = 3 / (ε * L ^ 2) := coupling_eq hκ hε
  set k := 3 * σ / ε / (2 * L) with hkdef
  have hk0 : 0 ≤ k := by positivity
  have hk1 : k < 1 := by rwa [hkdef, div_lt_one (by positivity)]
  have h1 : 0 < 1 - k ^ 2 := by nlinarith
  have hR : 3 * σ / ε = 2 * L * k := by
    rw [hkdef]
    field_simp
  have hs : σ = 2 * L * k * ε / 3 := by
    rw [← hR]
    field_simp
  rw [thinWallAction_radius_four hε.ne', hR]
  set r := 2 * L * k / (1 - k ^ 2) with hr
  have hw : √(1 - κ * -ε * r ^ 2 / 3) = (1 + k ^ 2) / (1 - k ^ 2) := by
    have e : 1 - κ * -ε * r ^ 2 / 3 = ((1 + k ^ 2) / (1 - k ^ 2)) ^ 2 := by
      rw [hk, hr]
      have := h1.ne'
      have := hε.ne'
      have := hL0.ne'
      field_simp
      ring
    rw [e, sqrt_sq (div_nonneg (by positivity) h1.le)]
  have hne : -ε ≠ 0 := neg_ne_zero.2 hε.ne'
  rw [gravWallAction, regionAction, regionAction, ite_eq_right hne, ite_eq_left rfl, hw, hr, hk, hs]
  have := h1.ne'
  have := hε.ne'
  have := hL0.ne'
  field_simp
  ring

/-- The derivative of the action of a flat bubble in a space of positive energy. -/
private theorem hasDerivAt_positive_to_flat (hκ : 0 < κ) (hε : 0 < ε) (σ r : ℝ) :
    HasDerivAt (gravWallAction κ σ 0 ε)
      (2 * π ^ 2 * r * (3 * r * σ
        - 2 * ε * gravLength κ ε ^ 2 * (1 - √(1 - r ^ 2 / gravLength κ ε ^ 2)))) r := by
  set L := gravLength κ ε with hL
  have hL0 : 0 < L := gravLength_pos hκ hε
  have hk : κ = 3 / (ε * L ^ 2) := coupling_eq hκ hε
  have e : 1 - κ * ε * r ^ 2 / 3 = 1 - r ^ 2 / L ^ 2 := by
    rw [hk]
    have := hε.ne'
    have := hL0.ne'
    field_simp
  refine (hasDerivAt_wall hκ.ne' σ 0 ε r).congr_deriv ?_
  rw [e, mul_zero, zero_mul, zero_div, sub_zero, sqrt_one, hk]
  have := hε.ne'
  have := hL0.ne'
  field_simp
  ring

/-- **From `U = ε` to `U = 0`**: the action of a bubble inside of the sphere, `0 < r ≤ L`, is
stationary exactly if `R₀ ≤ 2L` and `r = R₀/(1 + (R₀/2L)²)`. -/
theorem gravWallAction_positive_to_flat_critical (hκ : 0 < κ) (hε : 0 < ε) (hσ : 0 < σ)
    {r : ℝ} (hr : 0 < r) (hrL : r ≤ gravLength κ ε) :
    deriv (gravWallAction κ σ 0 ε) r = 0 ↔ 3 * σ / ε ≤ 2 * gravLength κ ε ∧
      r = 3 * σ / ε / (1 + (3 * σ / ε / (2 * gravLength κ ε)) ^ 2) := by
  rw [(hasDerivAt_positive_to_flat hκ hε σ r).deriv]
  set L := gravLength κ ε with hL
  have hL0 : 0 < L := gravLength_pos hκ hε
  set R := 3 * σ / ε with hR
  have hR0 : 0 < R := by positivity
  set w := √(1 - r ^ 2 / L ^ 2) with hw
  have hw0 : 0 ≤ w := sqrt_nonneg _
  have hw2 : w ^ 2 = 1 - r ^ 2 / L ^ 2 :=
    sq_sqrt (sub_nonneg.2 ((div_le_one (by positivity)).2 (pow_le_pow_left₀ hr.le hrL 2)))
  have h1 : 2 * π ^ 2 * r * (3 * r * σ - 2 * ε * L ^ 2 * (1 - w)) = 0
      ↔ w = 1 - R * r / (2 * L ^ 2) := by
    have e : 3 * r * σ - 2 * ε * L ^ 2 * (1 - w)
        = 2 * ε * L ^ 2 * (w - (1 - R * r / (2 * L ^ 2))) := by
      rw [hR]
      have := hε.ne'
      have := hL0.ne'
      field_simp
      ring
    rw [e, mul_eq_zero, or_iff_right (by positivity), mul_eq_zero, or_iff_right (by positivity),
      sub_eq_zero]
  have hd : 0 < 1 + (R / (2 * L)) ^ 2 := by positivity
  have h3 : (1 - R * r / (2 * L ^ 2)) ^ 2 - (1 - r ^ 2 / L ^ 2)
      = r / L ^ 2 * (r * (1 + (R / (2 * L)) ^ 2) - R) := by
    have := hL0.ne'
    field_simp
    ring
  have h4 : (1 - R * r / (2 * L ^ 2)) ^ 2 = 1 - r ^ 2 / L ^ 2
      ↔ r = R / (1 + (R / (2 * L)) ^ 2) := by
    rw [← sub_eq_zero, h3, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero,
      eq_div_iff hd.ne']
  -- the sign condition of the square root
  have h5 : r = R / (1 + (R / (2 * L)) ^ 2) →
      (0 ≤ 1 - R * r / (2 * L ^ 2) ↔ R ≤ 2 * L) := by
    intro h
    have e : 1 - R * r / (2 * L ^ 2) = (1 - (R / (2 * L)) ^ 2) / (1 + (R / (2 * L)) ^ 2) := by
      rw [h]
      have := hd.ne'
      have := hL0.ne'
      field_simp
      ring
    rw [e, le_div_iff₀ hd, zero_mul, sub_nonneg, sq_le_one_iff₀ (by positivity),
      div_le_one (by positivity)]
  rw [h1]
  constructor
  · intro h
    have h6 := h4.1 (by rw [← h, hw2])
    exact ⟨(h5 h6).1 (h ▸ hw0), h6⟩
  · rintro ⟨h6, h7⟩
    exact (sq_eq_sq₀ hw0 ((h5 h7).2 h6)).1 (by rw [hw2, h4.2 h7])

/-- The value `B₀/(1 + (R₀/2L)²)²` of the action at the critical bubble. -/
theorem gravWallAction_positive_to_flat_value (hκ : 0 < κ) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (h : 3 * σ / ε ≤ 2 * gravLength κ ε) :
    gravWallAction κ σ 0 ε (3 * σ / ε / (1 + (3 * σ / ε / (2 * gravLength κ ε)) ^ 2))
      = thinWallAction 4 σ ε (3 * σ / ε)
        / (1 + (3 * σ / ε / (2 * gravLength κ ε)) ^ 2) ^ 2 := by
  set L := gravLength κ ε with hL
  have hL0 : 0 < L := gravLength_pos hκ hε
  have hk : κ = 3 / (ε * L ^ 2) := coupling_eq hκ hε
  set k := 3 * σ / ε / (2 * L) with hkdef
  have hk0 : 0 ≤ k := by positivity
  have hk1 : k ≤ 1 := by rwa [hkdef, div_le_one (by positivity)]
  have h1 : 0 < 1 + k ^ 2 := by positivity
  have h2 : 0 ≤ 1 - k ^ 2 := by nlinarith
  have hR : 3 * σ / ε = 2 * L * k := by
    rw [hkdef]
    field_simp
  have hs : σ = 2 * L * k * ε / 3 := by
    rw [← hR]
    field_simp
  rw [thinWallAction_radius_four hε.ne', hR]
  set r := 2 * L * k / (1 + k ^ 2) with hr
  have hw : √(1 - κ * ε * r ^ 2 / 3) = (1 - k ^ 2) / (1 + k ^ 2) := by
    have e : 1 - κ * ε * r ^ 2 / 3 = ((1 - k ^ 2) / (1 + k ^ 2)) ^ 2 := by
      rw [hk, hr]
      have := h1.ne'
      have := hε.ne'
      have := hL0.ne'
      field_simp
      ring
    rw [e, sqrt_sq (div_nonneg h2 h1.le)]
  rw [gravWallAction, regionAction, regionAction, ite_eq_left rfl, ite_eq_right hε.ne', hw, hr, hk,
    hs]
  have := h1.ne'
  have := hε.ne'
  have := hL0.ne'
  field_simp
  ring

/-! ### The whole sphere: Hawking and Moss -/

/-- **The sphere** `ρ = sin(Hξ)/H` with `H² = κU/3` and a constant field solves the constraint, and
its action, from one pole to the other, is `-24π²/(κ²U)`. -/
theorem gravAction_sphere (hκ : 0 < κ) {u : ℝ} (hU : 0 < U u) :
    let H := √(κ * U u / 3)
    SatisfiesConstraint κ U (fun ξ => sin (H * ξ) / H) (fun _ => u) univ ∧
      gravAction κ U (fun ξ => sin (H * ξ) / H) (fun _ => u) (π / H)
        = -(24 * π ^ 2 / (κ ^ 2 * U u)) := by
  intro H
  have hH : 0 < H := sqrt_pos.2 (by positivity)
  have hH2 : H ^ 2 = κ * U u / 3 := sq_sqrt (by positivity)
  have hd : ∀ ξ, HasDerivAt (fun ξ => sin (H * ξ) / H) (cos (H * ξ)) ξ := by
    intro ξ
    refine ((((hasDerivAt_id ξ).const_mul H).sin).div_const H).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
  refine ⟨fun ξ _ => ?_, ?_⟩
  · rw [(hd ξ).deriv, deriv_const, cos_sq']
    have hU' : U u = 3 * H ^ 2 / κ := by
      rw [hH2]
      field_simp
    rw [hU']
    have := hκ.ne'
    have := hH.ne'
    field_simp
    ring
  · -- an antiderivative of the integrand
    set F : ℝ → ℝ := fun ξ => U u / H ^ 4 * (cos (H * ξ) ^ 3 / 3 - cos (H * ξ))
      + 3 * cos (H * ξ) / (κ * H ^ 2) with hF
    have hF' : ∀ ξ, HasDerivAt F ((sin (H * ξ) / H) ^ 3 * U u - 3 * (sin (H * ξ) / H) / κ) ξ := by
      intro ξ
      have hc : HasDerivAt (fun ξ => cos (H * ξ)) (-sin (H * ξ) * H) ξ := by
        simpa using ((hasDerivAt_id ξ).const_mul H).cos
      have h := ((((hc.fun_pow 3).div_const 3).sub hc).const_mul (U u / H ^ 4)).add
        ((hc.const_mul 3).div_const (κ * H ^ 2))
      refine h.congr_deriv ?_
      have := hκ.ne'
      have := hH.ne'
      have hs : cos (H * ξ) ^ 2 = 1 - sin (H * ξ) ^ 2 := cos_sq' _
      push_cast
      rw [hs]
      field_simp
      ring
    have hc : Continuous fun ξ => (sin (H * ξ) / H) ^ 3 * U u - 3 * (sin (H * ξ) / H) / κ := by
      fun_prop
    have hpi : H * (π / H) = π := mul_div_cancel₀ _ hH.ne'
    rw [gravAction, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hF' ξ)
      (hc.intervalIntegrable _ _)]
    simp only [hF, hpi, cos_pi, mul_zero, cos_zero]
    have hU' : U u = 3 * H ^ 2 / κ := by
      rw [hH2]
      field_simp
    rw [hU']
    have := hκ.ne'
    have := hH.ne'
    field_simp
    ring

/-- **The action of Hawking and Moss**: the difference of the actions of the spheres with the
constant field at the top of the barrier, `U_t`, and in the false vacuum, `U₊`, is
`(24π²/κ²)(1/U₊ - 1/U_t)`. -/
theorem hawkingMoss (hκ : 0 < κ) {up ut : ℝ} (hp : 0 < U up) (ht : 0 < U ut) :
    gravAction κ U (fun ξ => sin (√(κ * U ut / 3) * ξ) / √(κ * U ut / 3)) (fun _ => ut)
        (π / √(κ * U ut / 3))
      - gravAction κ U (fun ξ => sin (√(κ * U up / 3) * ξ) / √(κ * U up / 3)) (fun _ => up)
        (π / √(κ * U up / 3))
      = 24 * π ^ 2 / κ ^ 2 * (1 / U up - 1 / U ut) := by
  rw [(gravAction_sphere hκ ht).2, (gravAction_sphere hκ hp).2]
  have := hκ.ne'
  have := hp.ne'
  have := ht.ne'
  field_simp
  ring

end PhysicsMath.ClassicalFieldTheory.VacuumDecay
