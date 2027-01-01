module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PhysicsMath.Optics.Optomechanics.Bistability

/-!
# A spring made of light

If the light follows the mirror at once (a cavity that is fast compared with the mirror,
`κ ≫ Ω`), the force of the light depends only on the position,
`F(x) = ħ G E₀² / (κ²/4 + (Δ + G x)²)`, and has the potential
`-(2 ħ E₀² / κ) arctan (2 (Δ + G x)/κ)`. The light changes the spring constant of the mirror to
`m Ω² + 2 ħ G² E₀² (Δ + G x) / (κ²/4 + (Δ + G x)²)²`: softer for red and stiffer for blue
detuning. For `Δ < -(√3/2) κ` and in the window of drives of `Bistability.lean` the potential has
two minima and a maximum between them.

## Physical assumptions
Those of `RadiationPressure.lean`, and the approximation that the light is at every moment in the
stationary state that belongs to the position of the mirror. The approximation leaves no delay, so
it misses the friction of `DynamicalBackaction.lean`.

## Main definitions
- `Setup.lightForce`, `Setup.potential`, `Setup.springConstant`, `Setup.IsFastLightMotion`

## Main results
- `Setup.hasDerivAt_potential`, `Setup.hasDerivAt_potential_slope`
- `Setup.hasDerivAt_energy`: the friction takes away energy
- `Setup.two_minima`: **two stable positions of the mirror** in the window of drives

## References
- M. Aspelmeyer, T. J. Kippenberg, F. Marquardt, *Cavity optomechanics*, Rev. Mod. Phys. 86, 1391
  (2014)
-/

@[expose] public section

open Set Real

namespace PhysicsMath.Optics.Optomechanics.Setup

variable (S : Setup) (E : ℝ)

/-- The force `ħ G |α|²` of the light that has settled for the position `x`. -/
noncomputable def lightForce (x : ℝ) : ℝ := S.hbar * S.pull * ‖S.staticField E x‖ ^ 2

/-- The potential of the spring and of the light. -/
noncomputable def potential (x : ℝ) : ℝ :=
  S.mass * S.freq ^ 2 * x ^ 2 / 2
    - 2 * S.hbar * E ^ 2 / S.loss * arctan (2 * (S.detuning + S.pull * x) / S.loss)

/-- The spring constant of the mirror with the light, the second derivative of the potential. -/
noncomputable def springConstant (x : ℝ) : ℝ :=
  S.mass * S.freq ^ 2 + 2 * S.hbar * S.pull ^ 2 * E ^ 2 * (S.detuning + S.pull * x)
    / S.lorentzDenom (S.detuning + S.pull * x) ^ 2

theorem lightForce_eq (x : ℝ) :
    S.lightForce E x
      = S.hbar * S.pull * E ^ 2 / S.lorentzDenom (S.detuning + S.pull * x) := by
  rw [lightForce, norm_sq_staticField, mul_div_assoc]

/-- The slope of the potential is the force of the spring minus the force of the light. -/
theorem hasDerivAt_potential (x : ℝ) :
    HasDerivAt (S.potential E) (S.mass * S.freq ^ 2 * x - S.lightForce E x) x := by
  have hκ := S.loss_pos
  have h1 : HasDerivAt (fun x => 2 * (S.detuning + S.pull * x) / S.loss)
      (2 * S.pull / S.loss) x := by
    simpa using ((((hasDerivAt_id x).const_mul S.pull).const_add S.detuning).const_mul
      2).div_const S.loss
  have h2 := (((hasDerivAt_pow 2 x).const_mul (S.mass * S.freq ^ 2)).div_const 2).sub
    (h1.arctan.const_mul (2 * S.hbar * E ^ 2 / S.loss))
  refine h2.congr_deriv ?_
  rw [lightForce_eq]
  set y := S.detuning + S.pull * x with hy
  have hD : S.lorentzDenom y = S.loss ^ 2 / 4 + y ^ 2 := rfl
  have h3 : 1 + (2 * y / S.loss) ^ 2 = 4 * S.lorentzDenom y / S.loss ^ 2 := by
    rw [hD]
    field_simp
    ring
  have h4 := (S.lorentzDenom_pos y).ne'
  rw [h3]
  field_simp
  push_cast
  ring

/-- The derivative of the slope of the potential is the spring constant. -/
theorem hasDerivAt_potential_slope (x : ℝ) :
    HasDerivAt (fun x => S.mass * S.freq ^ 2 * x - S.lightForce E x) (S.springConstant E x) x := by
  have h4 := (S.lorentzDenom_pos (S.detuning + S.pull * x)).ne'
  have hD : HasDerivAt (fun x => S.lorentzDenom (S.detuning + S.pull * x))
      (2 * (S.detuning + S.pull * x) * S.pull) x := by
    have h := ((((hasDerivAt_id x).const_mul S.pull).const_add S.detuning).pow 2).const_add
      (S.loss ^ 2 / 4)
    refine h.congr_deriv ?_
    simp
  have h := ((hasDerivAt_id x).const_mul (S.mass * S.freq ^ 2)).sub
    ((hD.inv h4).const_mul (S.hbar * S.pull * E ^ 2))
  have e : (fun x => S.mass * S.freq ^ 2 * x - S.lightForce E x)
      = fun x => S.mass * S.freq ^ 2 * x
        - S.hbar * S.pull * E ^ 2 * (S.lorentzDenom (S.detuning + S.pull * x))⁻¹ := by
    funext y
    rw [lightForce_eq, div_eq_mul_inv]
  rw [e]
  refine h.congr_deriv ?_
  rw [springConstant]
  field_simp
  ring

/-- The equations of the mirror with the light that follows at once, for times `t ≥ 0`. -/
structure IsFastLightMotion (x v : ℝ → ℝ) : Prop where
  /-- The velocity of the mirror. -/
  position : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (v t) (Ici 0) t
  /-- Newton's equation with the force of the settled light. -/
  newton : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v
    (-(S.freq ^ 2 * x t) - S.damping * v t + S.lightForce E (x t) / S.mass) (Ici 0) t

/-- A position of rest is a solution. -/
theorem isFastLightMotion_const {x : ℝ} (h : S.mass * S.freq ^ 2 * x = S.lightForce E x) :
    S.IsFastLightMotion E (fun _ => x) fun _ => 0 := by
  refine ⟨fun _ _ => hasDerivWithinAt_const _ _ _,
    fun _ _ => (hasDerivWithinAt_const _ _ _).congr_deriv ?_⟩
  have := S.mass_pos.ne'
  rw [← h, mul_zero, sub_zero]
  field_simp
  ring

/-- **The energy** `m v²/2 + U(x)` is only lost by friction, at the rate `m Γ v²`. -/
theorem hasDerivAt_energy {x v : ℝ → ℝ} (h : S.IsFastLightMotion E x v) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t => S.mass * v t ^ 2 / 2 + S.potential E (x t))
      (-(S.mass * S.damping * v t ^ 2)) (Ici 0) t := by
  have h1 := (((h.newton t ht).pow 2).const_mul S.mass).div_const 2
  have h2 := (S.hasDerivAt_potential E (x t)).comp_hasDerivWithinAt t (h.position t ht)
  refine (h1.add h2).congr_deriv ?_
  have := S.mass_pos.ne'
  push_cast
  field_simp
  ring

/-- The slope of the potential in terms of the cubic of the stationary states. -/
theorem potential_slope_eq (x : ℝ) :
    S.mass * S.freq ^ 2 * x - S.lightForce E x
      = S.mass * S.freq ^ 2 / (S.pull * S.lorentzDenom (S.detuning + S.pull * x))
        * (S.cubic (S.pull * x) - S.kerrShift * E ^ 2) := by
  have h4 := (S.lorentzDenom_pos (S.detuning + S.pull * x)).ne'
  have := S.mass_pos.ne'
  have := S.freq_pos.ne'
  have := S.pull_pos.ne'
  rw [lightForce_eq, cubic, kerrShift]
  field_simp
  have h5 : S.lorentzDenom (S.detuning + x * S.pull) ≠ 0 := (S.lorentzDenom_pos _).ne'
  rw [eq_div_iff h5, sub_mul, div_mul_cancel₀ _ h5]

/-- At a position of rest the spring constant has the sign of the slope of the cubic. -/
theorem springConstant_eq_of_rest {x : ℝ} (hx : S.cubic (S.pull * x) = S.kerrShift * E ^ 2) :
    S.springConstant E x
      = S.mass * S.freq ^ 2 / S.lorentzDenom (S.detuning + S.pull * x)
        * (S.lorentzDenom (S.detuning + S.pull * x)
          + 2 * (S.pull * x) * (S.detuning + S.pull * x)) := by
  have h4 := (S.lorentzDenom_pos (S.detuning + S.pull * x)).ne'
  have := S.mass_pos.ne'
  have := S.freq_pos.ne'
  have hu : S.pull * x = S.hbar * S.pull ^ 2 * E ^ 2
      / (S.mass * S.freq ^ 2 * S.lorentzDenom (S.detuning + S.pull * x)) := by
    rw [eq_div_iff (by positivity)]
    rw [cubic, kerrShift] at hx
    field_simp at hx
    linear_combination hx
  set y := S.detuning + S.pull * x with hy
  rw [springConstant, ← hy, hu]
  field_simp

/-- **Two stable positions.** For red enough detuning and a drive in the window the potential has
two local minima and a local maximum between them, all positions of rest. -/
theorem two_minima (h : S.Bistable) (h2 : S.cubic S.foldHigh < S.kerrShift * E ^ 2)
    (h1 : S.kerrShift * E ^ 2 < S.cubic S.foldLow) :
    ∃ x₁ x₂ x₃ : ℝ, x₁ < x₂ ∧ x₂ < x₃
      ∧ (∀ x ∈ ({x₁, x₂, x₃} : Set ℝ), S.mass * S.freq ^ 2 * x = S.lightForce E x)
      ∧ IsLocalMin (S.potential E) x₁ ∧ IsLocalMax (S.potential E) x₂
      ∧ IsLocalMin (S.potential E) x₃ := by
  have hG := S.pull_pos
  obtain ⟨a, b, c, ha, hab, hbc, hfa, hfb, hfc⟩ := S.three_states_iff.2 ⟨h, h2, h1⟩
  obtain ⟨o1, o2, o3, o4⟩ := S.order_of_three_states ha hab hbc hfa hfb hfc
  obtain ⟨_, h12, hd⟩ := S.fold_properties h
  have hx : ∀ u : ℝ, S.pull * (u / S.pull) = u := fun u => mul_div_cancel₀ u hG.ne'
  have hslope : ∀ u, S.cubic u = S.kerrShift * E ^ 2 →
      S.mass * S.freq ^ 2 * (u / S.pull) - S.lightForce E (u / S.pull) = 0 := fun u hu => by
    rw [potential_slope_eq, hx, hu, sub_self, mul_zero]
  have hderiv : deriv (S.potential E)
      = fun x => S.mass * S.freq ^ 2 * x - S.lightForce E x :=
    funext fun x => (S.hasDerivAt_potential E x).deriv
  have hsecond : ∀ u, S.cubic u = S.kerrShift * E ^ 2 → ∃ k > 0,
      deriv (deriv (S.potential E)) (u / S.pull)
        = k * (3 * (u - S.foldLow) * (u - S.foldHigh)) := fun u hu => by
    have hk : 0 < S.mass * S.freq ^ 2
        / S.lorentzDenom (S.detuning + S.pull * (u / S.pull)) := by
      have := S.mass_pos
      have := S.freq_pos
      have := S.lorentzDenom_pos (S.detuning + S.pull * (u / S.pull))
      positivity
    refine ⟨_, hk, ?_⟩
    rw [hderiv, (S.hasDerivAt_potential_slope E _).deriv,
      S.springConstant_eq_of_rest E (by rw [hx, hu]), hx]
    rw [(hd u).unique (S.hasDerivAt_cubic u)]
  have hcont : ∀ x, ContinuousAt (S.potential E) x := fun x =>
    (S.hasDerivAt_potential E x).continuousAt
  have hzero : ∀ u, S.cubic u = S.kerrShift * E ^ 2 → deriv (S.potential E) (u / S.pull) = 0 :=
    fun u hu => by
      rw [hderiv]
      exact hslope u hu
  have hmin : ∀ u, S.cubic u = S.kerrShift * E ^ 2 →
      0 < (u - S.foldLow) * (u - S.foldHigh) → IsLocalMin (S.potential E) (u / S.pull) :=
    fun u hu hs => by
      obtain ⟨k, hk, e⟩ := hsecond u hu
      refine isLocalMin_of_deriv_deriv_pos ?_ (hzero u hu) (hcont _)
      rw [e, mul_assoc]
      exact mul_pos hk (mul_pos three_pos hs)
  refine ⟨a / S.pull, b / S.pull, c / S.pull, div_lt_div_of_pos_right hab hG,
    div_lt_div_of_pos_right hbc hG, ?_, ?_, ?_, ?_⟩
  · rintro x (rfl | rfl | rfl)
    · exact sub_eq_zero.1 (hslope a hfa)
    · exact sub_eq_zero.1 (hslope b hfb)
    · exact sub_eq_zero.1 (hslope c hfc)
  · exact hmin a hfa (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  · obtain ⟨k, hk, e⟩ := hsecond b hfb
    refine isLocalMax_of_deriv_deriv_neg ?_ (hzero b hfb) (hcont _)
    rw [e]
    exact mul_neg_of_pos_of_neg hk (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  · exact hmin c hfc (mul_pos (by linarith) (by linarith))

end PhysicsMath.Optics.Optomechanics.Setup
