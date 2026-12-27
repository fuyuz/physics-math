module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.SpaceTime.Minkowski.Boost

/-!
# The momentum of a relativistic particle

For a particle of mass `m` with velocity `v` in a real inner product space, `γ = 1/√(1 - ‖v‖²/c²)`,
the momentum is `γ m v` and the energy of the free particle is `γ m c²`. This file only contains
definitions and the algebra and calculus of these quantities. That they are the momentum and energy
of a Lagrangian is shown in `FreeParticle.lean`.

## Main definitions
- `gamma`: the Lorentz factor of a velocity
- `relativisticMomentum`: `γ m v`
- `kineticLagrangian`: `-m c² √(1 - ‖v‖²/c²)`

## Main results
- `energy_sq`: `(γ m c²)² = (‖γ m v‖ c)² + (m c²)²`
- `relativisticMomentum_inj`: the momentum determines the velocity
- `hasFDerivAt_kineticLagrangian`: the derivative of the kinetic Lagrangian is `γ m v`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §8, §9
-/

@[expose] public section

open scoped InnerProductSpace
open PhysicsMath.SpaceTime.Minkowski

namespace PhysicsMath.Relativity.Dynamics

section Norm

variable {E : Type*} [NormedAddCommGroup E] {c : ℝ} {v : E}

/-- The Lorentz factor `γ = 1/√(1 - ‖v‖²/c²)` of the velocity `v`. It is meaningful only for
`‖v‖ < c`. -/
noncomputable def gamma (c : ℝ) (v : E) : ℝ := lorentzFactor (‖v‖ / c)

/-- `γ = 1/√(1 - ‖v‖²/c²)`. -/
theorem gamma_eq (c : ℝ) (v : E) : gamma c v = 1 / √(1 - ‖v‖ ^ 2 / c ^ 2) := by
  rw [gamma, lorentzFactor, div_pow]

/-- Below the speed of light the argument of the square root is positive. -/
theorem one_sub_sq_div_pos (hc : 0 < c) (hv : ‖v‖ < c) : 0 < 1 - ‖v‖ ^ 2 / c ^ 2 := by
  rw [sub_pos, div_lt_one (pow_pos hc 2)]
  exact pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero

/-- The Lorentz factor is positive below the speed of light. -/
theorem gamma_pos (hc : 0 < c) (hv : ‖v‖ < c) : 0 < gamma c v := by
  rw [gamma_eq]
  exact one_div_pos.2 (Real.sqrt_pos.2 (one_sub_sq_div_pos hc hv))

/-- At rest `γ = 1`. -/
@[simp]
theorem gamma_zero (c : ℝ) : gamma c (0 : E) = 1 := by
  simp [gamma_eq]

/-- `γ² (c² - ‖v‖²) = c²`. -/
theorem gamma_sq_mul (hc : 0 < c) (hv : ‖v‖ < c) :
    gamma c v ^ 2 * (c ^ 2 - ‖v‖ ^ 2) = c ^ 2 := by
  have h := one_sub_sq_div_pos hc hv
  have hd : c ^ 2 - ‖v‖ ^ 2 ≠ 0 := by
    have : c ^ 2 - ‖v‖ ^ 2 = c ^ 2 * (1 - ‖v‖ ^ 2 / c ^ 2) := by field_simp
    rw [this]
    exact (mul_pos (pow_pos hc 2) h).ne'
  rw [gamma_eq, div_pow, one_pow, Real.sq_sqrt h.le]
  field_simp

end Norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m c : ℝ} {v w : E}

/-- The relativistic momentum `p = γ m v`. -/
noncomputable def relativisticMomentum (m c : ℝ) (v : E) : E := (gamma c v * m) • v

/-- The function `-m c² √(1 - ‖v‖²/c²)` of the velocity: the Lagrangian of a relativistic particle
without its interaction terms. -/
noncomputable def kineticLagrangian (m c : ℝ) (v : E) : ℝ :=
  -(m * c ^ 2) * √(1 - ‖v‖ ^ 2 / c ^ 2)

/-- **Energy–momentum relation**: `E² = (‖p‖ c)² + (m c²)²` with `E = γ m c²` and `p = γ m v`. -/
theorem energy_sq (m : ℝ) (hc : 0 < c) (hv : ‖v‖ < c) :
    (gamma c v * m * c ^ 2) ^ 2
      = (‖relativisticMomentum m c v‖ * c) ^ 2 + (m * c ^ 2) ^ 2 := by
  simp only [relativisticMomentum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination (m ^ 2 * c ^ 2) * gamma_sq_mul hc hv

/-- Below the speed of light, different velocities have different momenta. -/
theorem relativisticMomentum_inj (hm : 0 < m) (hc : 0 < c) (hv : ‖v‖ < c) (hw : ‖w‖ < c)
    (h : relativisticMomentum m c v = relativisticMomentum m c w) : v = w := by
  have hsq : (gamma c v * m * c ^ 2) ^ 2 = (gamma c w * m * c ^ 2) ^ 2 := by
    rw [energy_sq m hc hv, energy_sq m hc hw, h]
  have hv0 := gamma_pos hc hv
  have hw0 := gamma_pos hc hw
  have hγ : gamma c v = gamma c w := by
    have := (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq
    exact mul_right_cancel₀ hm.ne' (mul_right_cancel₀ (pow_pos hc 2).ne' this)
  rw [relativisticMomentum, relativisticMomentum, hγ] at h
  exact smul_right_injective E (mul_pos hw0 hm).ne' h

/-- The derivative of `-m c² √(1 - ‖v‖²/c²)` is the momentum `γ m v`, seen as a covector. -/
theorem hasFDerivAt_kineticLagrangian (m : ℝ) (hc : 0 < c) (hv : ‖v‖ < c) :
    HasFDerivAt (kineticLagrangian (E := E) m c)
      (innerSL ℝ (relativisticMomentum m c v)) v := by
  have h := one_sub_sq_div_pos hc hv
  have hs : HasFDerivAt (fun w : E => 1 - ‖w‖ ^ 2 / c ^ 2)
      (-((c ^ 2)⁻¹ • (2 • innerSL ℝ v))) v := by
    simp only [div_eq_inv_mul]
    exact ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul _).const_sub 1
  refine ((hs.sqrt h.ne').const_mul (-(m * c ^ 2))).congr_fderiv ?_
  have hr : √(1 - ‖v‖ ^ 2 / c ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  ext u
  simp only [relativisticMomentum, gamma_eq, map_smul, smul_apply, neg_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- Below the speed of light, `-m c² √(1 - ‖v‖²/c²)` is smooth. -/
theorem contDiffOn_kineticLagrangian (m : ℝ) (hc : 0 < c) {n : ℕ∞} :
    ContDiffOn ℝ n (kineticLagrangian (E := E) m c) {v | ‖v‖ < c} := by
  refine contDiffOn_const.mul (ContDiffOn.sqrt ?_ fun v hv => (one_sub_sq_div_pos hc hv).ne')
  exact contDiffOn_const.sub ((contDiff_norm_sq ℝ).contDiffOn.div_const _)

/-- The momentum along a path below the speed of light with differentiable velocity is
differentiable. -/
theorem differentiable_relativisticMomentum_comp (m : ℝ) (hc : 0 < c) {u : ℝ → E}
    (hu : Differentiable ℝ u) (hlt : ∀ t, ‖u t‖ < c) :
    Differentiable ℝ fun t => relativisticMomentum m c (u t) := by
  have h (t : ℝ) := one_sub_sq_div_pos hc (hlt t)
  have hs : Differentiable ℝ fun t => √(1 - ‖u t‖ ^ 2 / c ^ 2) :=
    fun t => by
      simp only [div_eq_mul_inv] at h ⊢
      exact (((hu.norm_sq ℝ t).mul_const _).const_sub 1).sqrt (h t).ne'
  simp only [relativisticMomentum, gamma_eq, one_div]
  exact ((hs.fun_inv fun t => (Real.sqrt_pos.2 (h t)).ne').mul_const m).fun_smul hu

end PhysicsMath.Relativity.Dynamics
