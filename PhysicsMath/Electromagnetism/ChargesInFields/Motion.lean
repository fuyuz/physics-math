module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Electromagnetism.Electrostatics.Static

/-!
# The motion of a charge in given fields

A particle of mass `m` and charge `q` in given fields obeys `x' = v`, `(m v)' = q (E + v × B)`. In
a uniform magnetic field and a uniform electric field across it the motion is a gyration with the
frequency `q B/m` about a centre that moves with the velocity `E × B/B²`, whatever the charge and
the mass. This gives the filter of velocities and the mass spectrometer. A magnetic field does no
work, and a uniform one confines the particle only in the two directions across it.

## Physical assumptions
- **Newton's equation with the Lorentz force**; it is not relativistic, so the results hold for
  `v ≪ 1`.
- **The fields are given**: the field of the particle and its radiation are neglected (an
  approximation).
- The `z`-axis is chosen along `B`.

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `IsChargeMotion q m E B x v`
- `uniformPosition ω u x₀ v₀ t`, `uniformVelocity ω u v₀ t`

## Main results
- `isChargeMotion_uniform_iff`: the exact solution, existence and uniqueness
- `uniform_gyration`, `uniformPosition_add_period`: the circle of radius `m v_⊥/(|q| B)` and the
  mean velocity `E × B/B²`
- `velocityFilter_iff`, `massSpectrometer`
- `IsChargeMotion.hasDerivAt_kineticEnergy`, `IsChargeMotion.speed_const`
- `tendsto_abs_parallel`: no confinement along a uniform field

Not covered: relativistic motion, radiation reaction, fields that vary (see `GradientDrift.lean`,
`AdiabaticInvariant.lean`, `Mirror.lean`).

## References
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

open Filter Matrix PhysicsMath.Electromagnetism.Electrostatics
open scoped Real Topology

namespace PhysicsMath.Electromagnetism.ChargesInFields

/-- A motion of a particle of mass `m` and charge `q` in the given fields `E t x`, `B t x`:
`x' = v` and `(m v)' = q (E + v × B)`. -/
structure IsChargeMotion (q m : ℝ) (E B : ℝ → Space → Space) (x v : ℝ → Space) : Prop where
  /-- `v` is the velocity. -/
  position : ∀ t, HasDerivAt x (v t) t
  /-- Newton's equation with the Lorentz force. -/
  newton : ∀ t, HasDerivAt (fun s => m • v s) (q • (E t (x t) + v t ⨯₃ B t (x t))) t

variable {q m b : ℝ} {E B : ℝ → Space → Space} {x v : ℝ → Space}

namespace IsChargeMotion

theorem hasDerivAt_velocity (h : IsChargeMotion q m E B x v) (hm : m ≠ 0) (t : ℝ) :
    HasDerivAt v ((q / m) • (E t (x t) + v t ⨯₃ B t (x t))) t := by
  refine (((h.newton t).const_smul m⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · rw [Pi.smul_apply, inv_smul_smul₀ hm]
  · rw [smul_smul, inv_mul_eq_div]

/-- **The work** on the particle is done by the electric field alone:
`d/dt (m v²/2) = q E · v`. -/
theorem hasDerivAt_kineticEnergy (h : IsChargeMotion q m E B x v) (hm : m ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => m / 2 * (v s ⬝ᵥ v s)) (q * (E t (x t) ⬝ᵥ v t)) t := by
  have hv := hasDerivAt_pi.1 (h.hasDerivAt_velocity hm t)
  have hsq := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hv i).mul (hv i)
  refine (hsq.const_mul (m / 2)).congr_deriv ?_
  simp only [Fin.sum_univ_three, dotProduct, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-- Without an electric field the speed is constant, however the magnetic field varies. -/
theorem speed_const (h : IsChargeMotion q m 0 B x v) (hm : m ≠ 0) (t : ℝ) :
    v t ⬝ᵥ v t = v 0 ⬝ᵥ v 0 := by
  have hd : ∀ s, HasDerivAt (fun s => m / 2 * (v s ⬝ᵥ v s)) 0 s := fun s => by
    have := h.hasDerivAt_kineticEnergy hm s
    simpa using this
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  exact mul_left_cancel₀ (div_ne_zero hm two_ne_zero) this

end IsChargeMotion

/-! ### Uniform fields -/

/-- The velocity of the gyration with the frequency `ω` about a centre that moves with the velocity
`(u 0, u 1, 0)`, starting with `v₀`. -/
noncomputable def uniformVelocity (ω : ℝ) (u v₀ : Space) (t : ℝ) : Space :=
  ![u 0 + ((v₀ 0 - u 0) * Real.cos (ω * t) + (v₀ 1 - u 1) * Real.sin (ω * t)),
    u 1 + ((v₀ 1 - u 1) * Real.cos (ω * t) - (v₀ 0 - u 0) * Real.sin (ω * t)),
    v₀ 2]

/-- The position that belongs to `uniformVelocity`, starting at `x₀`. -/
noncomputable def uniformPosition (ω : ℝ) (u x₀ v₀ : Space) (t : ℝ) : Space :=
  ![x₀ 0 + (u 0 * t
      + ((v₀ 0 - u 0) * Real.sin (ω * t) + (v₀ 1 - u 1) * (1 - Real.cos (ω * t))) / ω),
    x₀ 1 + (u 1 * t
      + ((v₀ 1 - u 1) * Real.sin (ω * t) - (v₀ 0 - u 0) * (1 - Real.cos (ω * t))) / ω),
    x₀ 2 + v₀ 2 * t]

/-- The drift velocity `E × B/B²` for `E = (E₁, E₂, 0)`, `B = (0, 0, b)`. -/
noncomputable def driftVelocity (b E₁ E₂ : ℝ) : Space :=
  (b ^ 2)⁻¹ • (![E₁, E₂, 0] ⨯₃ ![0, 0, b])

theorem driftVelocity_eq (hb : b ≠ 0) (E₁ E₂ : ℝ) :
    driftVelocity b E₁ E₂ = ![E₂ / b, -(E₁ / b), 0] := by
  rw [driftVelocity, cross_apply]
  funext i
  fin_cases i <;> simp <;> field_simp

private theorem hasDerivAt_cos_mul (ω t : ℝ) :
    HasDerivAt (fun s => Real.cos (ω * s)) (-(Real.sin (ω * t) * ω)) t := by
  refine (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω) |>.congr_deriv ?_
  ring

private theorem hasDerivAt_sin_mul (ω t : ℝ) :
    HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
  refine (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω) |>.congr_deriv ?_
  ring

/-- The explicit orbit solves the equations of motion. -/
theorem isChargeMotion_uniform (hm : m ≠ 0) (hq : q ≠ 0) (hb : b ≠ 0) (E₁ E₂ : ℝ) (x₀ v₀ : Space) :
    IsChargeMotion q m (fun _ _ => ![E₁, E₂, 0]) (fun _ _ => ![0, 0, b])
      (uniformPosition (q * b / m) (driftVelocity b E₁ E₂) x₀ v₀)
      (uniformVelocity (q * b / m) (driftVelocity b E₁ E₂) v₀) := by
  set ω := q * b / m with hω
  have hω0 : ω ≠ 0 := div_ne_zero (mul_ne_zero hq hb) hm
  set u := driftVelocity b E₁ E₂ with hu
  have hu0 : u 0 = E₂ / b := by rw [hu, driftVelocity_eq hb, Matrix.cons_val_zero]
  have hu1 : u 1 = -(E₁ / b) := by
    rw [hu, driftVelocity_eq hb, Matrix.cons_val_one, Matrix.cons_val_zero]
  refine ⟨fun t => hasDerivAt_pi.2 fun i => ?_, fun t => hasDerivAt_pi.2 fun i => ?_⟩
  · have hc := hasDerivAt_cos_mul ω t
    have hs := hasDerivAt_sin_mul ω t
    fin_cases i
    · refine ((((hasDerivAt_id' t).const_mul (u 0)).add (((hs.const_mul (v₀ 0 - u 0)).add
        ((hc.const_sub 1).const_mul (v₀ 1 - u 1))).div_const ω)).const_add (x₀ 0)).congr_deriv ?_
      simp only [uniformVelocity, Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
    · refine ((((hasDerivAt_id' t).const_mul (u 1)).add (((hs.const_mul (v₀ 1 - u 1)).sub
        ((hc.const_sub 1).const_mul (v₀ 0 - u 0))).div_const ω)).const_add (x₀ 1)).congr_deriv ?_
      simp only [uniformVelocity, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
    · refine (((hasDerivAt_id' t).const_mul (v₀ 2)).const_add (x₀ 2)).congr_deriv ?_
      simp [uniformVelocity]
  · have hc := hasDerivAt_cos_mul ω t
    have hs := hasDerivAt_sin_mul ω t
    have hmω : m * ω = q * b := by
      rw [hω]
      field_simp
    fin_cases i
    · refine ((((hc.const_mul (v₀ 0 - u 0)).add (hs.const_mul (v₀ 1 - u 1))).const_add
        (u 0)).const_mul m).congr_deriv ?_
      simp only [uniformVelocity, cross_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
        sub_zero, hu1]
      have : b * (E₁ / b) = E₁ := by field_simp
      linear_combination ((v₀ 1 - -(E₁ / b)) * Real.cos (ω * t)
        - (v₀ 0 - u 0) * Real.sin (ω * t)) * hmω + q * this
    · refine ((((hc.const_mul (v₀ 1 - u 1)).sub (hs.const_mul (v₀ 0 - u 0))).const_add
        (u 1)).const_mul m).congr_deriv ?_
      simp only [uniformVelocity, cross_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
        zero_sub, hu0]
      have : b * (E₂ / b) = E₂ := by field_simp
      linear_combination (-((v₀ 1 - u 1) * Real.sin (ω * t))
        - (v₀ 0 - E₂ / b) * Real.cos (ω * t)) * hmω + q * this
    · refine (hasDerivAt_const t (m * v₀ 2)).congr_deriv ?_
      simp [uniformVelocity, cross_apply]

/-- **The motion in uniform fields**: the only motion that starts at `x₀` with the velocity `v₀`
is the gyration about a centre that drifts with `E × B/B²`. -/
theorem isChargeMotion_uniform_iff (hm : m ≠ 0) (hq : q ≠ 0) (hb : b ≠ 0) (E₁ E₂ : ℝ)
    (x₀ v₀ : Space) :
    (IsChargeMotion q m (fun _ _ => ![E₁, E₂, 0]) (fun _ _ => ![0, 0, b]) x v
        ∧ x 0 = x₀ ∧ v 0 = v₀)
      ↔ x = uniformPosition (q * b / m) (driftVelocity b E₁ E₂) x₀ v₀
        ∧ v = uniformVelocity (q * b / m) (driftVelocity b E₁ E₂) v₀ := by
  have hsol := isChargeMotion_uniform hm hq hb E₁ E₂ x₀ v₀
  have hx0 : uniformPosition (q * b / m) (driftVelocity b E₁ E₂) x₀ v₀ 0 = x₀ := by
    funext i
    fin_cases i <;> simp [uniformPosition]
  have hv0 : uniformVelocity (q * b / m) (driftVelocity b E₁ E₂) v₀ 0 = v₀ := by
    funext i
    fin_cases i <;> simp [uniformVelocity]
  constructor
  · rintro ⟨h, hxi, hvi⟩
    set y := uniformPosition (q * b / m) (driftVelocity b E₁ E₂) x₀ v₀
    set w := uniformVelocity (q * b / m) (driftVelocity b E₁ E₂) v₀
    -- the differences of the velocities keeps its length
    have hdv : ∀ t, HasDerivAt (fun s => v s - w s) ((q / m) • ((v t - w t) ⨯₃ ![0, 0, b])) t := by
      intro t
      refine ((h.hasDerivAt_velocity hm t).sub (hsol.hasDerivAt_velocity hm t)).congr_deriv ?_
      rw [← smul_sub, LinearMap.map_sub₂, add_sub_add_left_eq_sub]
    have hn : ∀ t, HasDerivAt (fun s => (v s - w s) ⬝ᵥ (v s - w s)) 0 t := by
      intro t
      have hi := hasDerivAt_pi.1 (hdv t)
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hi i).mul (hi i)).congr_deriv ?_
      simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, cross_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hvw : v = w := by
      funext t
      have h1 := is_const_of_deriv_eq_zero (fun s => (hn s).differentiableAt)
        (fun s => (hn s).deriv) t 0
      rw [hvi, hv0, sub_self, zero_dotProduct] at h1
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h1)
    refine ⟨?_, hvw⟩
    have hdx : ∀ t, HasDerivAt (fun s => x s - y s) 0 t := fun t => by
      refine ((h.position t).sub (hsol.position t)).congr_deriv ?_
      rw [hvw, sub_self]
    funext t
    have h1 := is_const_of_deriv_eq_zero (fun s => (hdx s).differentiableAt)
      (fun s => (hdx s).deriv) t 0
    rw [hxi, hx0, sub_self] at h1
    exact sub_eq_zero.1 h1
  · rintro ⟨rfl, rfl⟩
    exact ⟨hsol, hx0, hv0⟩

/-- **The gyration**: without an electric field the projection of the orbit on the plane across `B`
lies on a circle of radius `m v_⊥/(|q| B)`. -/
theorem uniform_gyration {ω : ℝ} (hω : ω ≠ 0) (x₀ v₀ : Space) (t : ℝ) :
    (uniformPosition ω 0 x₀ v₀ t 0 - (x₀ 0 + v₀ 1 / ω)) ^ 2
      + (uniformPosition ω 0 x₀ v₀ t 1 - (x₀ 1 - v₀ 0 / ω)) ^ 2
      = (v₀ 0 ^ 2 + v₀ 1 ^ 2) / ω ^ 2 := by
  simp only [uniformPosition, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_zero,
    zero_mul, zero_add]
  field_simp
  linear_combination (v₀ 0 ^ 2 + v₀ 1 ^ 2) * Real.cos_sq_add_sin_sq (ω * t)

/-- **The mean velocity**: after a period `2π/|ω|` the particle has moved by the drift velocity
across `B` and by `v_z` along it, for every charge and mass. -/
theorem uniformPosition_add_period {ω : ℝ} (hω : ω ≠ 0) (u x₀ v₀ : Space) (t : ℝ) :
    uniformPosition ω u x₀ v₀ (t + 2 * π / |ω|) - uniformPosition ω u x₀ v₀ t
      = (2 * π / |ω|) • ![u 0, u 1, v₀ 2] := by
  have key : Real.cos (ω * (t + 2 * π / |ω|)) = Real.cos (ω * t)
      ∧ Real.sin (ω * (t + 2 * π / |ω|)) = Real.sin (ω * t) := by
    rcases lt_or_gt_of_ne hω with h | h
    · have e : ω * (t + 2 * π / |ω|) = ω * t - 2 * π := by
        rw [abs_of_neg h]
        field_simp
        ring
      rw [e, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
      exact ⟨rfl, rfl⟩
    · have e : ω * (t + 2 * π / |ω|) = ω * t + 2 * π := by
        rw [abs_of_pos h]
        field_simp
      rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi]
      exact ⟨rfl, rfl⟩
  funext i
  fin_cases i <;>
    simp only [uniformPosition, key.1, key.2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring

/-- **The filter of velocities**: with `E = (0, E, 0)` and `B = (0, 0, b)` a particle that enters
with the velocity `(s, 0, 0)` flies straight on exactly if `s = E/b`. -/
theorem velocityFilter_iff (hm : m ≠ 0) (hq : q ≠ 0) (hb : b ≠ 0) (E₂ s : ℝ) (x₀ : Space)
    (h : IsChargeMotion q m (fun _ _ => ![0, E₂, 0]) (fun _ _ => ![0, 0, b]) x v)
    (hx : x 0 = x₀) (hv : v 0 = ![s, 0, 0]) :
    (∀ t, x t = x₀ + t • ![s, 0, 0]) ↔ s = E₂ / b := by
  have hsol := (isChargeMotion_uniform_iff hm hq hb 0 E₂ x₀ ![s, 0, 0]).1 ⟨h, hx, hv⟩
  have hu : driftVelocity b 0 E₂ = ![E₂ / b, 0, 0] := by
    rw [driftVelocity_eq hb, zero_div, neg_zero]
  set ω := q * b / m
  have hω : ω ≠ 0 := div_ne_zero (mul_ne_zero hq hb) hm
  constructor
  · intro hstr
    have h1 := congrFun ((congrFun hsol.1 (π / ω)).symm.trans (hstr (π / ω))) 1
    have e : ω * (π / ω) = π := by field_simp
    simp only [uniformPosition, hu, e, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi,
      Real.sin_pi, mul_zero, zero_mul, sub_zero, zero_add, zero_sub, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_zero, add_eq_left, div_eq_zero_iff, hω, or_false, neg_eq_zero] at h1
    have h2 : s - E₂ / b = 0 := by linarith
    exact sub_eq_zero.1 h2
  · intro hs t
    rw [hsol.1, hu]
    funext i
    fin_cases i <;> simp [uniformPosition, ← hs, mul_comm]

/-- **The mass spectrometer**: after the filter the particle moves in the field `B'` alone and
returns to the plane of entrance after half a turn, at the distance `2 m s/(q B')` from where it
entered. The distance measures `m/q`. -/
theorem massSpectrometer (hm : m ≠ 0) (hq : q ≠ 0) (hb : b ≠ 0) (s : ℝ) (x₀ : Space)
    (h : IsChargeMotion q m (fun _ _ => ![0, 0, 0]) (fun _ _ => ![0, 0, b]) x v)
    (hx : x 0 = x₀) (hv : v 0 = ![s, 0, 0]) :
    x (π / (q * b / m)) = x₀ - ![0, 2 * m * s / (q * b), 0] := by
  have hsol := (isChargeMotion_uniform_iff hm hq hb 0 0 x₀ ![s, 0, 0]).1 ⟨h, hx, hv⟩
  have hu : driftVelocity b 0 0 = 0 := by
    rw [driftVelocity_eq hb, zero_div, neg_zero]
    funext i
    fin_cases i <;> simp
  have e : q * b / m * (π / (q * b / m)) = π := by
    have := div_ne_zero (mul_ne_zero hq hb) hm
    field_simp
  rw [hsol.1, hu]
  funext i
  fin_cases i <;>
    simp only [uniformPosition, e, Real.cos_pi, Real.sin_pi, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.zero_apply, mul_zero, zero_mul,
      sub_zero, zero_add, zero_sub, add_zero, zero_div]
  field_simp
  ring

/-- **A uniform field confines in two directions only**: across `B` the particle stays on the
circle of `uniform_gyration`, along `B` it escapes if it has a velocity there. -/
theorem tendsto_abs_parallel (ω : ℝ) (u x₀ v₀ : Space) (hv : v₀ 2 ≠ 0) :
    Tendsto (fun t => |uniformPosition ω u x₀ v₀ t 2|) atTop atTop := by
  have h : Tendsto (fun t : ℝ => |v₀ 2| * t + -|x₀ 2|) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (abs_pos.2 hv))
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h1 := abs_sub_abs_le_abs_add (v₀ 2 * t) (x₀ 2)
  rw [abs_mul, abs_of_nonneg ht, add_comm (v₀ 2 * t)] at h1
  simpa only [uniformPosition, Matrix.cons_val, ← sub_eq_add_neg] using h1

end PhysicsMath.Electromagnetism.ChargesInFields
