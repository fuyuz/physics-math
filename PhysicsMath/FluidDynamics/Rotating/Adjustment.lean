module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import PhysicsMath.FluidDynamics.Rotating.ShallowWaves
public import PhysicsMath.Mathematics.BoundedExponential

/-!
# Rossby's adjustment: a step of the surface does not run away

In the linear rotating shallow layer the linearized potential vorticity `ζ − f η/H`,
`ζ = ∂ₓv − ∂_yu`, does not change in time at any point. So a layer at rest with the step
`η₀ = η̄ sgn x` of its surface cannot relax to a flat surface. The only bounded geostrophic state
with the same potential vorticity is `η = η̄ sgn x (1 − e^{−|x|/a})` with the **radius of Rossby**
`a = √(gH)/|f|`, and its kinetic energy is one third of the potential energy that the step has
given up.

The initial state is not continuous; the final state is required to have the surface `η`
differentiable and the velocity `v` continuous, and the potential vorticity of the initial state
away from `x = 0`.

## Physical assumptions
The linear equations of the rotating shallow layer (`ShallowWaves.lean`). That the final state is
steady, depends on `x` alone and keeps the potential vorticity is an input (`IsAdjustedState`);
the way towards it, by waves of Poincaré that carry the rest of the energy away, is **not proved**.

## Main definitions
- `linearPotentialVorticity`, `IsAdjustedState`, `adjustedElevation`, `adjustedVelocity`

## Main results
- `partialDeriv_linearPotentialVorticity`, `linearPotentialVorticity_eq`
- `isAdjustedState_iff`: the only bounded state
- `adjustedState_equations`: it satisfies the linear equations away from `x = 0`
- `integral_releasedEnergy`, `integral_kineticEnergy`: `(3/2) g η̄² a` and `(1/2) g η̄² a` per
  unit length of the step, per density of the fluid

## Not covered
The waves of Poincaré that carry the rest of the energy away, and the approach to the final state.

## References
- C.-G. Rossby, *Relation between variations in the intensity of the zonal circulation of the
  atmosphere and the displacements of the semi-permanent centers of action*, J. Mar. Res. **2**,
  38 (1939)
-/

@[expose] public section

open Real Set MeasureTheory PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Rotating

/-- The linearized potential vorticity `∂ₓv − ∂_yu − f η/H` (times `H`, it is the change of
`(ζ + f)/h` to first order). -/
noncomputable def linearPotentialVorticity (f H : ℝ) (u v η : ScalarField) : ScalarField :=
  fun x => partialDeriv 1 v x - partialDeriv 2 u x - f / H * η x

/-- **The linearized potential vorticity does not change in time.** -/
theorem partialDeriv_linearPotentialVorticity {f g H : ℝ} (hH : H ≠ 0) {u v η : ScalarField}
    (h : IsLinearShallowLayer f g H u v η) (cu : ContDiff ℝ 2 u) (cv : ContDiff ℝ 2 v)
    (cη : ContDiff ℝ 2 η) (x : Event) :
    partialDeriv 0 (linearPotentialVorticity f H u v η) x = 0 := by
  have du : DifferentiableAt ℝ u x := cu.differentiable two_ne_zero x
  have dv : DifferentiableAt ℝ v x := cv.differentiable two_ne_zero x
  have dη : DifferentiableAt ℝ η x := cη.differentiable two_ne_zero x
  have d : ∀ (a : ScalarField), ContDiff ℝ 2 a → ∀ κ : Fin 4,
      DifferentiableAt ℝ (partialDeriv κ a) x := fun a ha κ =>
    (contDiff_partialDeriv (n := 1) ha).differentiable one_ne_zero x
  have e1 : (fun y => partialDeriv 0 u y - f * v y) = fun y => -g * partialDeriv 1 η y := by
    funext y
    rw [neg_mul]
    exact h.momentum_one y
  have e2 : (fun y => partialDeriv 0 v y + f * u y) = fun y => -g * partialDeriv 2 η y := by
    funext y
    rw [neg_mul]
    exact h.momentum_two y
  have f1 := congrArg (fun a => partialDeriv 2 a x) e1
  have f2 := congrArg (fun a => partialDeriv 1 a x) e2
  rw [partialDeriv_sub (d u cu 0) (dv.const_mul f), partialDeriv_const_mul _ dv,
    partialDeriv_const_mul _ (d η cη 1)] at f1
  rw [partialDeriv_add (d v cv 0) (du.const_mul f), partialDeriv_const_mul _ du,
    partialDeriv_const_mul _ (d η cη 2), partialDeriv_comm cη 1 2] at f2
  have m : partialDeriv 0 η x + H * (partialDeriv 1 u x + partialDeriv 2 v x) = 0 := h.mass x
  have p : DifferentiableAt ℝ (fun y => partialDeriv 1 v y - partialDeriv 2 u y) x :=
    (d v cv 1).sub (d u cu 2)
  unfold linearPotentialVorticity
  rw [partialDeriv_sub p (dη.const_mul (f / H)), partialDeriv_sub (d v cv 1) (d u cu 2),
    partialDeriv_const_mul _ dη, partialDeriv_comm cv 0 1, partialDeriv_comm cu 0 2]
  rw [partialDeriv_comm cu 2 0] at f1
  rw [partialDeriv_comm cv 1 0] at f2
  rw [partialDeriv_comm cu 0 2, partialDeriv_comm cv 0 1] at *
  field_simp
  linear_combination H * f2 - H * f1 - f * m

/-- The linearized potential vorticity at a point is the same at all times. -/
theorem linearPotentialVorticity_eq {f g H : ℝ} (hH : H ≠ 0) {u v η : ScalarField}
    (h : IsLinearShallowLayer f g H u v η) (cu : ContDiff ℝ 2 u) (cv : ContDiff ℝ 2 v)
    (cη : ContDiff ℝ 2 η) (y : Fin 3 → ℝ) (t t' : ℝ) :
    linearPotentialVorticity f H u v η (event t y)
      = linearPotentialVorticity f H u v η (event t' y) := by
  have dq : Differentiable ℝ (linearPotentialVorticity f H u v η) :=
    (((contDiff_partialDeriv (n := 1) cv).sub (contDiff_partialDeriv (n := 1) cu)).differentiable
      one_ne_zero).sub ((cη.differentiable two_ne_zero).const_mul _)
  have d : ∀ s, HasDerivAt (fun r => linearPotentialVorticity f H u v η (event r y)) 0 s := by
    intro s
    refine ((dq _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_event_time y s)).congr_deriv ?_
    exact partialDeriv_linearPotentialVorticity hH h cu cv cη _
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t t'

/-- A bounded **geostrophic state** with the elevation `η` and the velocity `v` in the direction
`x₂`, both functions of `x = x₁`, with the potential vorticity of a layer at rest with the
elevation `η₀`. -/
structure IsAdjustedState (f g H : ℝ) (η₀ v η : ℝ → ℝ) : Prop where
  /-- Geostrophic balance `f v = g ∂ₓη`. -/
  geostrophic : ∀ x, HasDerivAt η (f * v x / g) x
  continuous_velocity : Continuous v
  /-- `∂ₓv − f η/H = −f η₀/H`, away from the step. -/
  potentialVorticity : ∀ x ≠ 0, HasDerivAt v (f / H * (η x - η₀ x)) x
  bounded : ∃ C, ∀ x, |η x| ≤ C

/-- The **radius of Rossby** `a = √(gH)/|f|`. -/
noncomputable def rossbyRadius (f g H : ℝ) : ℝ := √(g * H) / |f|

/-- The adjusted surface `η̄ sgn x (1 − e^{−|x|/a})`. -/
noncomputable def adjustedElevation (ηbar a : ℝ) (x : ℝ) : ℝ :=
  ηbar * sign x * (1 - exp (-|x| / a))

/-- The adjusted current `(g η̄/(f a)) e^{−|x|/a}` along the step. -/
noncomputable def adjustedVelocity (f g ηbar a : ℝ) (x : ℝ) : ℝ :=
  g * ηbar / (f * a) * exp (-|x| / a)

section Profiles

variable {ηbar a : ℝ}

private theorem elevation_nonneg {x : ℝ} (hx : 0 ≤ x) :
    adjustedElevation ηbar a x = ηbar * (1 - exp (-x / a)) := by
  rcases hx.lt_or_eq with h | h
  · rw [adjustedElevation, sign_of_pos h, abs_of_pos h, mul_one]
  · simp [adjustedElevation, ← h]

private theorem elevation_nonpos {x : ℝ} (hx : x ≤ 0) :
    adjustedElevation ηbar a x = -(ηbar * (1 - exp (x / a))) := by
  rcases hx.lt_or_eq with h | h
  · rw [adjustedElevation, sign_of_neg h, abs_of_neg h, neg_neg]
    ring
  · simp [adjustedElevation, h]

theorem hasDerivAt_adjustedElevation (x : ℝ) :
    HasDerivAt (adjustedElevation ηbar a) (ηbar / a * exp (-|x| / a)) x := by
  have r : ∀ y : ℝ, HasDerivAt (fun x => ηbar * (1 - exp (-x / a))) (ηbar / a * exp (-y / a))
      y := fun y => by
    refine (((((hasDerivAt_id' y).fun_neg).div_const a).exp).const_sub 1 |>.const_mul
      ηbar).congr_deriv
     
        ?_
    ring
  have l : ∀ y : ℝ, HasDerivAt (fun x => -(ηbar * (1 - exp (x / a)))) (ηbar / a * exp (y / a))
      y := fun y => by
    refine ((((hasDerivAt_id' y).div_const a).exp).const_sub 1 |>.const_mul ηbar).neg.congr_deriv
      ?_
    ring
  rcases lt_trichotomy x 0 with h | h | h
  · rw [abs_of_neg h, neg_neg]
    refine (l x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact elevation_nonpos (le_of_lt hy)
  · subst h
    have h1 : HasDerivWithinAt (adjustedElevation ηbar a) (ηbar / a) (Ici 0) 0 := by
      have := ((r 0).hasDerivWithinAt (s := Ici 0)).congr (fun y hy => elevation_nonneg hy)
        (elevation_nonneg le_rfl)
      simpa using this
    have h2 : HasDerivWithinAt (adjustedElevation ηbar a) (ηbar / a) (Iic 0) 0 := by
      have := ((l 0).hasDerivWithinAt (s := Iic 0)).congr (fun y hy => elevation_nonpos hy)
        (elevation_nonpos le_rfl)
      simpa using this
    have := h2.union h1
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa using this
  · rw [abs_of_pos h]
    refine (r x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact elevation_nonneg (le_of_lt hy)

end Profiles

private theorem geostrophic_adjustedVelocity {f g ηbar a : ℝ} (hf : f ≠ 0) (hg : g ≠ 0)
    (x : ℝ) : f * adjustedVelocity f g ηbar a x / g = ηbar / a * exp (-|x| / a) := by
  rw [adjustedVelocity]
  field_simp

/-- On each side `σ = ±1` of the step a bounded adjusted state relaxes exponentially. -/
private theorem IsAdjustedState.halfLine {f g H ηbar a : ℝ} {v η : ℝ → ℝ}
    (h : IsAdjustedState f g H (fun x => ηbar * sign x) v η) (hg : g ≠ 0) (hH : H ≠ 0)
    (a0 : 0 < a) (a2 : a ^ 2 * f ^ 2 = g * H) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (∀ s ∈ Ici (0 : ℝ), η (σ * s) - σ * ηbar = (η 0 - σ * ηbar) * exp (-(s / a)))
      ∧ σ * (f * v 0 / g) = -((η 0 - σ * ηbar) / a) := by
  obtain ⟨C, hC⟩ := h.bounded
  have cη : Continuous η :=
    continuous_iff_continuousAt.2 fun x => (h.geostrophic x).continuousAt
  have l0 : (0 : ℝ) < ((1 / a : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have σ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ
  have σabs : |σ| = 1 := by
    rcases sq_eq_one_iff.1 hσ with h | h <;> simp [h]
  have dσ : ∀ s : ℝ, HasDerivAt (fun s => σ * s) σ s := fun s => by
    simpa using (hasDerivAt_id' s).const_mul σ
  have r := eq_exp_of_bounded (y := fun s => ((η (σ * s) - σ * ηbar : ℝ) : ℂ))
    (y' := fun s => ((σ * (f * v (σ * s) / g) : ℝ) : ℂ)) (l := ((1 / a : ℝ) : ℂ)) l0
    (Complex.continuous_ofReal.comp ((cη.comp (continuous_const.mul continuous_id)).sub
      continuous_const)).continuousOn
    (Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_const.mul
      (h.continuous_velocity.comp (continuous_const.mul continuous_id))).div_const
        g))).continuousOn
    (fun s _ => by
      refine (((h.geostrophic (σ * s)).comp s (dσ s)).sub_const _).ofReal_comp.congr_deriv ?_
      rw [mul_comm])
    (fun s hs => by
      have hs' : σ * s ≠ 0 := mul_ne_zero σ0 (ne_of_gt hs)
      have d := ((((h.potentialVorticity _ hs').comp s (dσ s)).const_mul f).div_const
        g).const_mul σ
      refine d.ofReal_comp.congr_deriv ?_
      have sg : sign (σ * s) = σ := by
        rcases sq_eq_one_iff.1 hσ with h1 | h1 <;> rw [h1]
        · rw [one_mul, sign_of_pos hs]
        · rw [neg_one_mul, sign_of_neg (neg_neg_of_pos hs)]
      have e : σ * (f * (f / H * (η (σ * s) - ηbar * sign (σ * s)) * σ) / g)
          = (1 / a) ^ 2 * (η (σ * s) - σ * ηbar) := by
        rw [sg]
        field_simp
        linear_combination (η (σ * s) - σ * ηbar) * (a ^ 2 * f ^ 2) * hσ
          + (η (σ * s) - σ * ηbar) * a2
      exact_mod_cast e)
    ⟨C + |ηbar|, fun s _ => by
      rw [Complex.norm_real, norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add (hC _) ?_)
      rw [abs_mul, σabs, one_mul]⟩
  constructor
  · intro s hs
    have e := r.1 s hs
    have c : Complex.exp (-(((1 / a : ℝ) : ℂ) * s)) = (exp (-(s / a)) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      ring_nf
    rw [c, mul_zero] at e
    exact_mod_cast e
  · have e := r.2
    rw [mul_zero] at e
    have e' : σ * (f * v 0 / g) = -(1 / a * (η 0 - σ * ηbar)) := by exact_mod_cast e
    rw [e']
    ring

/-- The exponential profiles are an adjusted state. -/
private theorem isAdjustedState_adjusted {f g H ηbar a : ℝ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hH : H ≠ 0) (a0 : 0 < a) (a2 : a ^ 2 * f ^ 2 = g * H) :
    IsAdjustedState f g H (fun x => ηbar * sign x) (adjustedVelocity f g ηbar a)
      (adjustedElevation ηbar a) := by
  have geo := geostrophic_adjustedVelocity (ηbar := ηbar) (a := a) hf hg
  refine ⟨fun x => (geo x).symm ▸ hasDerivAt_adjustedElevation x,
    continuous_const.mul (continuous_abs.neg.div_const a).rexp, fun x hx => ?_,
    ⟨|ηbar|, fun x => ?_⟩⟩
  · have d := ((((hasDerivAt_abs hx).neg).div_const a).exp).const_mul (g * ηbar / (f * a))
    refine d.congr_deriv ?_
    have s : (SignType.sign x : ℝ) = sign x := by
      rcases lt_or_gt_of_ne hx with h | h
      · rw [sign_of_neg h, _root_.sign_neg h, SignType.coe_neg_one]
      · rw [sign_of_pos h, _root_.sign_pos h, SignType.coe_one]
    have s2 : sign x * sign x = 1 := by
      rcases lt_or_gt_of_ne hx with h | h
      · rw [sign_of_neg h]
        ring
      · rw [sign_of_pos h, one_mul]
    have e : g * ηbar / (f * a) = f / H * ηbar * a := by
      field_simp
      linear_combination (-ηbar) * a2
    rw [s, adjustedElevation, Pi.neg_apply, e]
    field_simp
    ring
  · have h1 : exp (-|x| / a) ≤ 1 := by
      rw [exp_le_one_iff, neg_div, neg_nonpos]
      positivity
    have h2 : |sign x| ≤ 1 := by
      rcases sign_apply_eq x with h | h | h <;> simp [h]
    have h3 : |1 - exp (-|x| / a)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 h1)]
      linarith [exp_pos (-|x| / a)]
    rw [adjustedElevation, abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) h2) h3 (abs_nonneg _)
      (abs_nonneg _)).trans (mul_one _).le

/-- **The only bounded adjusted state**: for `f ≠ 0`, `g, H > 0` and the step `η₀ = η̄ sgn x`, the
state is `η = η̄ sgn x (1 − e^{−|x|/a})`, `v = (g η̄/(f a)) e^{−|x|/a}` with `a = √(gH)/|f|`. -/
theorem isAdjustedState_iff {f g H ηbar : ℝ} (hf : f ≠ 0) (hg : 0 < g) (hH : 0 < H)
    {v η : ℝ → ℝ} :
    IsAdjustedState f g H (fun x => ηbar * sign x) v η ↔
      η = adjustedElevation ηbar (rossbyRadius f g H)
        ∧ v = adjustedVelocity f g ηbar (rossbyRadius f g H) := by
  set a := rossbyRadius f g H with ha
  have a0 : 0 < a := div_pos (sqrt_pos.2 (mul_pos hg hH)) (abs_pos.2 hf)
  have a2 : a ^ 2 * f ^ 2 = g * H := by
    rw [ha, rossbyRadius, div_pow, sq_sqrt (mul_pos hg hH).le, sq_abs,
      div_mul_cancel₀ _ (pow_ne_zero 2 hf)]
  refine ⟨fun h => ?_, ?_⟩
  · have key := h.halfLine hg.ne' hH.ne' a0 a2
    have p := key 1 (one_pow 2)
    have m := key (-1) (by norm_num)
    have η0 : η 0 = 0 := by
      have e1 := p.2
      have e2 := m.2
      have : η 0 / a = 0 := by
        have : (η 0 - 1 * ηbar) / a + (η 0 - -1 * ηbar) / a = 2 * (η 0 / a) := by ring
        linarith
      exact (div_eq_zero_iff.1 this).resolve_right a0.ne'
    have eη : η = adjustedElevation ηbar a := by
      funext x
      rcases le_total 0 x with hx | hx
      · have e := p.1 x hx
        rw [one_mul, one_mul, η0] at e
        rw [elevation_nonneg hx, neg_div]
        linear_combination e
      · have e := m.1 (-x) (neg_nonneg.2 hx)
        rw [neg_one_mul, neg_neg, η0, neg_div, neg_neg] at e
        rw [elevation_nonpos hx]
        linear_combination e
    refine ⟨eη, funext fun x => ?_⟩
    have d := (h.geostrophic x).unique (eη ▸ hasDerivAt_adjustedElevation x)
    rw [← geostrophic_adjustedVelocity hf hg.ne' x, div_left_inj₀ hg.ne'] at d
    exact mul_left_cancel₀ hf d
  · rintro ⟨rfl, rfl⟩
    exact isAdjustedState_adjusted hf hg.ne' hH.ne' a0 a2

/-- The adjusted state is a steady solution of the linear equations of the shallow layer: they
hold at every point away from the line `x = 0` of the step. -/
theorem adjustedState_equations {f g H : ℝ} (hg : g ≠ 0) {η₀ v η : ℝ → ℝ}
    (h : IsAdjustedState f g H η₀ v η) (x : Event) (hx : x 1 ≠ 0) :
    let U : ScalarField := 0
    let V : ScalarField := fun y => v (y 1)
    let E : ScalarField := fun y => η (y 1)
    partialDeriv 0 U x - f * V x = -(g * partialDeriv 1 E x)
      ∧ partialDeriv 0 V x + f * U x = -(g * partialDeriv 2 E x)
      ∧ partialDeriv 0 E x + H * (partialDeriv 1 U x + partialDeriv 2 V x) = 0 := by
  intro U V E
  have comp : ∀ (a : ℝ → ℝ) (a' : ℝ), HasDerivAt a a' (x 1) → ∀ κ : Fin 4,
      partialDeriv κ (fun y : Event => a (y 1)) x = a' * (Pi.single κ 1 : Event) 1 := by
    intro a a' ha κ
    have d : HasFDerivAt (fun y : Event => a (y 1))
        (a' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x :=
      ha.comp_hasFDerivAt x (hasFDerivAt_apply 1 x)
    rw [partialDeriv, d.fderiv]
    rfl
  have z : ∀ κ : Fin 4, partialDeriv κ U x = 0 := fun κ => partialDeriv_const κ 0 x
  have dv := comp v _ (h.potentialVorticity _ hx)
  have dη := comp η _ (h.geostrophic (x 1))
  refine ⟨?_, ?_, ?_⟩ <;> simp only [V, E, z, dv, dη] <;> simp [U]
  field_simp

section Energy

variable {ηbar a : ℝ}

private theorem integral_exp_abs {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, exp (-|x| / c) = 2 * c := by
  have h : ∫ x in Ioi (0 : ℝ), exp (-x / c) = c := by
    have e : ∀ x : ℝ, -x / c = (-c⁻¹) * x := fun x => by ring
    simp only [e]
    rw [integral_exp_mul_Ioi (neg_neg_of_pos (inv_pos.2 hc)), mul_zero, exp_zero]
    field_simp
  rw [integral_comp_abs (f := fun x => exp (-x / c)), h]

private theorem integrable_exp_abs {c : ℝ} (hc : 0 < c) :
    Integrable fun x : ℝ => exp (-|x| / c) :=
  .of_integral_ne_zero (by rw [integral_exp_abs hc]; positivity)

/-- **The potential energy released by the step** per unit of its length and per density,
`∫ ½ g (η₀² − η²) = (3/2) g η̄² a`. -/
theorem integral_releasedEnergy (g : ℝ) (ha : 0 < a) :
    Integrable (fun x => 1 / 2 * g * ((ηbar * sign x) ^ 2 - adjustedElevation ηbar a x ^ 2))
      ∧ ∫ x : ℝ, 1 / 2 * g * ((ηbar * sign x) ^ 2 - adjustedElevation ηbar a x ^ 2)
        = 3 / 2 * g * ηbar ^ 2 * a := by
  set F : ℝ → ℝ := fun x =>
    1 / 2 * g * ηbar ^ 2 * (2 * exp (-|x| / a) - exp (-|x| / (a / 2))) with hF
  have i1 := (integrable_exp_abs ha).const_mul 2
  have i2 := integrable_exp_abs (half_pos ha)
  have ae : (fun x => 1 / 2 * g * ((ηbar * sign x) ^ 2 - adjustedElevation ηbar a x ^ 2))
      =ᵐ[volume] F := by
    have : ∀ᵐ x : ℝ, x ≠ 0 := Measure.ae_ne volume 0
    filter_upwards [this] with x hx
    have s2 : sign x ^ 2 = 1 := by
      rcases lt_or_gt_of_ne hx with h | h
      · rw [sign_of_neg h]
        ring
      · rw [sign_of_pos h, one_pow]
    have e : exp (-|x| / (a / 2)) = exp (-|x| / a) ^ 2 := by
      rw [sq, ← exp_add]
      ring_nf
    simp only [hF, adjustedElevation, e, mul_pow, s2]
    ring
  refine ⟨((i1.sub i2).const_mul _).congr ae.symm, ?_⟩
  rw [integral_congr_ae ae]
  simp only [hF]
  rw [integral_const_mul, integral_sub i1 i2, integral_const_mul, integral_exp_abs ha,
    integral_exp_abs (half_pos ha)]
  ring

/-- **The kinetic energy of the adjusted state**, `∫ ½ H v² = (1/2) g η̄² a` with `a² f² = gH`:
one third of the released potential energy. -/
theorem integral_kineticEnergy {f g H : ℝ} (hf : f ≠ 0) (ha : 0 < a)
    (h : a ^ 2 * f ^ 2 = g * H) :
    Integrable (fun x => 1 / 2 * H * adjustedVelocity f g ηbar a x ^ 2)
      ∧ ∫ x : ℝ, 1 / 2 * H * adjustedVelocity f g ηbar a x ^ 2
        = 1 / 2 * g * ηbar ^ 2 * a := by
  have e : (fun x => 1 / 2 * H * adjustedVelocity f g ηbar a x ^ 2)
      = fun x => 1 / 2 * H * (g * ηbar / (f * a)) ^ 2 * exp (-|x| / (a / 2)) := by
    funext x
    have e : exp (-|x| / (a / 2)) = exp (-|x| / a) ^ 2 := by
      rw [sq, ← exp_add]
      ring_nf
    rw [adjustedVelocity, e]
    ring
  rw [e]
  refine ⟨(integrable_exp_abs (half_pos ha)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_abs (half_pos ha)]
  field_simp
  linear_combination (-(g * ηbar ^ 2)) * h

end Energy

end PhysicsMath.FluidDynamics.Rotating
