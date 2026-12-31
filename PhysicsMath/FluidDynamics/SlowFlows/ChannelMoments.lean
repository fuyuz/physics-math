module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.NeumannHeatDecay

/-!
# The moments of a dissolved substance in the flow between two plates

The equations for the moments `mₙ(t, y) = ∫ xⁿ c(t, x, y) dx` of the concentration of a substance
with the diffusion constant `D` in the flow `u(y) = (3U/2) (1 - y²/h²)` between two plates at
`y = ±h`, and the stationary profile of the first moment.

## Physical assumptions
The equations describe a system (`IsChannelMoments`); they are not postulates.
- The model is the three equations for the moments `m₀`, `m₁`, `m₂` with insulating walls. They
  follow from the equation `∂_t c + u ∂_x c = D (∂_x² + ∂_y²) c` with `∂_y c = 0` at the walls
  by multiplying with `xⁿ` and integrating by parts in `x`, if `c` decays fast enough in `x`;
  that derivation is **not** carried out here.
- The flow is the given steady flow between the plates, and does not depend on the substance.

## Main definitions
- `channelVelocity`, `IsChannelMoments`, `meanPosition`, `variance`, `taylorDiffusivity`,
  `channelProfile`

## Main results
- `deriv_deriv_channelProfile`, `integral_channelVelocity_mul_profile`

## References
- R. Aris, *On the dispersion of a solute in a fluid flowing through a tube*, Proc. R. Soc. A
  **235**, 67 (1956)
-/

@[expose] public section

open MeasureTheory Set Real Filter intervalIntegral PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.FluidDynamics.SlowFlows

/-- The velocity `(3U/2) (1 - y²/h²)` between the plates `y = ±h`, with the mean `U`. -/
noncomputable def channelVelocity (U h y : ℝ) : ℝ := 3 * U / 2 * (1 - (y / h) ^ 2)

/-- The equations of the moments `mₙ(t, y) = ∫ xⁿ c dx` of a substance with the diffusion
constant `D` in the flow between two plates, for `t ≥ 0`. -/
structure IsChannelMoments (D U h : ℝ) (m₀ m₁ m₂ : ℝ → ℝ → ℝ) : Prop where
  contDiff₀ : ContDiff ℝ 2 (Function.uncurry m₀)
  contDiff₁ : ContDiff ℝ 2 (Function.uncurry m₁)
  contDiff₂ : ContDiff ℝ 2 (Function.uncurry m₂)
  eq₀ : ∀ t, 0 ≤ t → ∀ y ∈ Icc (-h) h,
    deriv (fun r => m₀ r y) t = D * deriv (deriv (m₀ t)) y
  eq₁ : ∀ t, 0 ≤ t → ∀ y ∈ Icc (-h) h,
    deriv (fun r => m₁ r y) t = D * deriv (deriv (m₁ t)) y + channelVelocity U h y * m₀ t y
  eq₂ : ∀ t, 0 ≤ t → ∀ y ∈ Icc (-h) h,
    deriv (fun r => m₂ r y) t = D * deriv (deriv (m₂ t)) y
      + (2 * channelVelocity U h y * m₁ t y + 2 * D * m₀ t y)
  wall₀ : ∀ t, 0 ≤ t → deriv (m₀ t) (-h) = 0 ∧ deriv (m₀ t) h = 0
  wall₁ : ∀ t, 0 ≤ t → deriv (m₁ t) (-h) = 0 ∧ deriv (m₁ t) h = 0
  wall₂ : ∀ t, 0 ≤ t → deriv (m₂ t) (-h) = 0 ∧ deriv (m₂ t) h = 0

/-- The mean over the cross section. -/
noncomputable def channelMean (h : ℝ) (f : ℝ → ℝ) : ℝ := (∫ y in (-h)..h, f y) / (2 * h)

/-- The mean position `⟨m₁⟩` of the substance along the channel. -/
noncomputable def meanPosition (h : ℝ) (m₁ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := channelMean h (m₁ t)

/-- The variance `⟨m₂⟩ - ⟨m₁⟩²` of the position along the channel. -/
noncomputable def variance (h : ℝ) (m₁ m₂ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  channelMean h (m₂ t) - meanPosition h m₁ t ^ 2

/-- The diffusivity `D (1 + (2/105) (Uh/D)²)` of Taylor and Aris along the channel. -/
noncomputable def taylorDiffusivity (D U h : ℝ) : ℝ := D * (1 + 2 / 105 * (U * h / D) ^ 2)

/-- What the flow adds to the diffusivity is `2U²h²/105D`: less for faster diffusion. -/
theorem taylorDiffusivity_sub {D : ℝ} (hD : D ≠ 0) (U h : ℝ) :
    taylorDiffusivity D U h - D = 2 * U ^ 2 * h ^ 2 / (105 * D) := by
  unfold taylorDiffusivity
  field_simp
  ring

variable {D U h : ℝ}

/-! ### Integrals of the profiles -/

theorem integral_evenPoly_symm (hh : h ≠ 0) (a b c d : ℝ) :
    ∫ y in (-h)..h, (a + b * (y / h) ^ 2 + c * (y / h) ^ 4 + d * (y / h) ^ 6)
      = 2 * h * (a + b / 3 + c / 5 + d / 7) := by
  have i : ∀ (k : ℝ) (n : ℕ), IntervalIntegrable (fun y => k * (y / h) ^ n) volume (-h) h :=
    fun k n => (continuous_const.mul ((continuous_id.div_const h).pow n)).intervalIntegrable _ _
  have v : ∀ (k : ℝ) (n : ℕ), Even n →
      ∫ y in (-h)..h, k * (y / h) ^ n = 2 * h * (k / (n + 1)) := by
    intro k n hn
    have e : (fun y => k * (y / h) ^ n) = fun y => k / h ^ n * y ^ n := by
      funext y
      rw [div_pow]
      ring
    rw [e, intervalIntegral.integral_const_mul, integral_pow, hn.add_one.neg_pow, pow_succ]
    field_simp
    ring
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, v b 2 even_two, v c 4 (by decide), v d 6 (by decide),
    intervalIntegral.integral_const, smul_eq_mul]
  · push_cast
    ring
  · exact intervalIntegrable_const
  · exact i b 2
  · exact intervalIntegrable_const.add (i b 2)
  · exact i c 4
  · exact (intervalIntegrable_const.add (i b 2)).add (i c 4)
  · exact i d 6

/-- The stationary part of `m₁`: `D g'' = -(u - U)` with `g' = 0` at the walls and mean zero. -/
noncomputable def channelProfile (D U h y : ℝ) : ℝ :=
  -(U * h ^ 2 / (2 * D)) * ((y / h) ^ 2 / 2 - (y / h) ^ 4 / 4 - 7 / 60)

/-- The slope of the profile. -/
theorem hasDerivAt_channelProfile (hh : h ≠ 0) (y : ℝ) :
    HasDerivAt (channelProfile D U h) (-(U * h / (2 * D)) * (y / h - (y / h) ^ 3)) y := by
  have d := (hasDerivAt_id' y).div_const h
  refine (((((d.fun_pow 2).div_const 2).sub ((d.fun_pow 4).div_const 4)).sub_const
    (7 / 60)).const_mul (-(U * h ^ 2 / (2 * D)))).congr_deriv ?_
  push_cast
  field_simp

/-- The slope of the profile, as a function. -/
theorem deriv_channelProfile (hh : h ≠ 0) :
    deriv (channelProfile D U h) = fun y => -(U * h / (2 * D)) * (y / h - (y / h) ^ 3) :=
  funext fun y => (hasDerivAt_channelProfile hh y).deriv

/-- The profile solves `D g'' = -(u - U)`. -/
theorem deriv_deriv_channelProfile (hh : h ≠ 0) (hD : D ≠ 0) (y : ℝ) :
    D * deriv (deriv (channelProfile D U h)) y = U - channelVelocity U h y := by
  have d := (hasDerivAt_id' y).div_const h
  have h2 := (d.fun_sub (d.fun_pow 3)).const_mul (-(U * h / (2 * D)))
  rw [deriv_channelProfile hh, h2.deriv, channelVelocity]
  push_cast
  field_simp
  ring

/-- The profile is smooth. -/
theorem contDiff_channelProfile {n : ℕ∞} : ContDiff ℝ n (channelProfile D U h) := by
  have d : ContDiff ℝ n fun y : ℝ => y / h := contDiff_id.div_const h
  exact contDiff_const.mul ((((d.pow 2).div_const 2).sub ((d.pow 4).div_const 4)).sub
    contDiff_const)

/-- The profile has mean zero. -/
theorem integral_channelProfile (hh : h ≠ 0) : ∫ y in (-h)..h, channelProfile D U h y = 0 := by
  have e : channelProfile D U h = fun y => (7 / 60 * (U * h ^ 2 / (2 * D)))
      + (-(U * h ^ 2 / (4 * D))) * (y / h) ^ 2 + (U * h ^ 2 / (8 * D)) * (y / h) ^ 4
      + 0 * (y / h) ^ 6 := by
    funext y
    unfold channelProfile
    ring
  rw [e, integral_evenPoly_symm hh]
  ring

/-- The mean velocity is `U`. -/
theorem integral_channelVelocity (hh : h ≠ 0) :
    ∫ y in (-h)..h, channelVelocity U h y = 2 * h * U := by
  have e : channelVelocity U h = fun y => 3 * U / 2 + (-(3 * U / 2)) * (y / h) ^ 2
      + 0 * (y / h) ^ 4 + 0 * (y / h) ^ 6 := by
    funext y
    unfold channelVelocity
    ring
  rw [e, integral_evenPoly_symm hh]
  ring

/-- The correlation of the velocity with the profile is `2U²h²/105D`. -/
theorem integral_channelVelocity_mul_profile (hh : h ≠ 0) :
    ∫ y in (-h)..h, channelVelocity U h y * channelProfile D U h y
      = 2 * h * (2 * U ^ 2 * h ^ 2 / (105 * D)) := by
  have e : (fun y => channelVelocity U h y * channelProfile D U h y)
      = fun y => (3 * U / 2 * (7 / 60 * (U * h ^ 2 / (2 * D))))
        + (3 * U / 2 * (U * h ^ 2 / (2 * D)) * (-(1 / 2) - 7 / 60)) * (y / h) ^ 2
        + (3 * U / 2 * (U * h ^ 2 / (2 * D)) * (3 / 4)) * (y / h) ^ 4
        + (-(3 * U / 2 * (U * h ^ 2 / (2 * D)) * (1 / 4))) * (y / h) ^ 6 := by
    funext y
    unfold channelVelocity channelProfile
    ring
  rw [e, integral_evenPoly_symm hh]
  ring

/-- The velocity is continuous. -/
theorem continuous_channelVelocity : Continuous (channelVelocity U h) :=
  continuous_const.mul (continuous_const.sub ((continuous_id.div_const h).pow 2))

/-- The largest speed is `3U/2`, in the middle. -/
theorem abs_channelVelocity_le (hh : 0 < h) {y : ℝ} (hy : y ∈ Icc (-h) h) :
    |channelVelocity U h y| ≤ 3 * |U| / 2 := by
  have h1 : (y / h) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hh, div_le_one hh]
    exact abs_le.2 hy
  rw [channelVelocity, abs_mul, abs_div, abs_mul,
    abs_of_nonneg (sub_nonneg.2 h1), abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) (by linarith [sq_nonneg (y / h)])

end PhysicsMath.FluidDynamics.SlowFlows
