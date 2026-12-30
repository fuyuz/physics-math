module

public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import PhysicsMath.Electromagnetism.MovingCharge.Radiation
public import PhysicsMath.Relativity.Dynamics.Kinematics

/-!
# Liénard's formula for the radiated power

The integral of the angular distribution of `Radiation.lean` over all directions is the energy that
the charge radiates per unit time of its own motion,
`P = (q²/6π) γ⁶ (a² - |v × a|²) = (q²/6π) (γ⁴ a² + γ⁶ (v·a)²)`,
and the energy flux through large spheres tends to it. The radiation carries in the direction `n`
the momentum `n` per unit of energy; in total `P v`. Energy and momentum per proper time therefore
form the four-vector `-(q²/6π)(𝐚·𝐚) u^μ`, with the four-velocity `u` and the four-acceleration
`𝐚`, and `P` is the Lorentz scalar `-(q²/6π)(𝐚·𝐚)`, the same for all observers. In the rest frame
of the charge it is Larmor's formula.

## Physical assumptions
- None beyond the Maxwell theory. The path is slower than light by a fixed margin.
- Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `lienardPower q v a`
- `fourVelocity r`, `fourAcceleration r`

## Main results
- `integral_radiationIntensity`: Liénard's formula
- `lienardPower_eq_gamma`, `lienardPower_zero_velocity`
- `tendsto_totalFlux`: the flux through large spheres
- `integral_radiationIntensity_smul`: the radiated momentum is `P v`
- `minkowski_fourAcceleration`, `radiated_fourMomentum`

## Not covered
- The momentum flux of the field is not derived from its stress tensor.
- The reaction of the radiation on the charge.

## References
- A. Liénard, L'Éclairage Électrique **16** (1898) 5
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., ch. 14
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §73
-/

@[expose] public section

open MeasureTheory Filter Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open PhysicsMath.Electromagnetism.Radiation PhysicsMath.Relativity.Dynamics
open scoped Topology Real

namespace PhysicsMath.Electromagnetism.MovingCharge

variable {r : ℝ → Space} {β q s : ℝ} {v a : Space}

/-- **Liénard's power** `(q²/6π) γ⁶ (a² - |v × a|²)`. -/
noncomputable def lienardPower (q : ℝ) (v a : Space) : ℝ :=
  q ^ 2 / (6 * π) * (1 - v ⬝ᵥ v)⁻¹ ^ 3 * (a ⬝ᵥ a - (v ⨯₃ a) ⬝ᵥ (v ⨯₃ a))

theorem cross_dotProduct_cross_self (v a : Space) :
    (v ⨯₃ a) ⬝ᵥ (v ⨯₃ a) = (v ⬝ᵥ v) * (a ⬝ᵥ a) - (v ⬝ᵥ a) ^ 2 := by
  rw [cross_dot_cross, dotProduct_comm a v]
  ring

/-- `γ² = 1/(1 - v²)`. -/
theorem gamma_toLp_sq (hv : radius v < 1) :
    gamma 1 (WithLp.toLp 2 v) ^ 2 = (1 - v ⬝ᵥ v)⁻¹ := by
  have h1 := dotProduct_self_lt_one hv
  have h2 : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [← radius_eq_norm, radius_sq, radiusSq_eq_dotProduct]
  rw [gamma_eq, h2, one_pow, div_one, div_pow, one_pow, Real.sq_sqrt (sub_pos.2 h1).le, one_div]

/-- `P = (q²/6π) (γ⁴ a² + γ⁶ (v·a)²)`. -/
theorem lienardPower_eq_gamma (q : ℝ) (hv : radius v < 1) (a : Space) :
    lienardPower q v a = q ^ 2 / (6 * π)
      * (gamma 1 (WithLp.toLp 2 v) ^ 4 * (a ⬝ᵥ a)
        + gamma 1 (WithLp.toLp 2 v) ^ 6 * (v ⬝ᵥ a) ^ 2) := by
  have h1 : 1 - v ⬝ᵥ v ≠ 0 := (sub_pos.2 (dotProduct_self_lt_one hv)).ne'
  have e4 : gamma 1 (WithLp.toLp 2 v) ^ 4 = (1 - v ⬝ᵥ v)⁻¹ ^ 2 := by
    rw [← gamma_toLp_sq hv, ← pow_mul]
  have e6 : gamma 1 (WithLp.toLp 2 v) ^ 6 = (1 - v ⬝ᵥ v)⁻¹ ^ 3 := by
    rw [← gamma_toLp_sq hv, ← pow_mul]
  rw [lienardPower, cross_dotProduct_cross_self, e4, e6]
  generalize v ⬝ᵥ v = w at h1 ⊢
  field_simp
  ring

/-- **Larmor's formula** in the rest frame of the charge: `P = q² a²/(6π)`. -/
theorem lienardPower_zero_velocity (q : ℝ) (a : Space) :
    lienardPower q 0 a = q ^ 2 / (6 * π) * (a ⬝ᵥ a) := by
  simp [lienardPower]

/-- The intensity as a sum of powers of `1/κ`. -/
private theorem radiationIntensity_eq (q : ℝ) (hv : radius v < 1) (a : Space) {n : Space}
    (hn : n ⬝ᵥ n = 1) :
    radiationIntensity q v a n = q ^ 2 / (16 * π ^ 2)
      * ((a ⬝ᵥ a) * (1 - n ⬝ᵥ v)⁻¹ ^ 3
        + 2 * (v ⬝ᵥ a) * ((n ⬝ᵥ a) * (1 - n ⬝ᵥ v)⁻¹ ^ 4)
        - (1 - v ⬝ᵥ v) * ((n ⬝ᵥ a) * (n ⬝ᵥ a) * (1 - n ⬝ᵥ v)⁻¹ ^ 5)) := by
  have hκ : (1 : ℝ) - n ⬝ᵥ v ≠ 0 :=
    ((sub_pos.2 hv).trans_le (one_sub_radius_le_one_sub_dotProduct hn v)).ne'
  rw [radiationIntensity, radiusSq_radiationVector hn]
  generalize n ⬝ᵥ v = c at hκ ⊢
  field_simp

private theorem continuous_dot (a : Space) : Continuous fun n : Space => n ⬝ᵥ a :=
  continuous_id.dotProduct continuous_const

/-- **Liénard's formula**: the power radiated in all directions. -/
theorem integral_radiationIntensity (q : ℝ) (hv : radius v < 1) (a : Space) :
    ∫ n, radiationIntensity q v a n ∂sphereMeasure 3 = lienardPower q v a := by
  have h1 : 1 - v ⬝ᵥ v ≠ 0 := (sub_pos.2 (dotProduct_self_lt_one hv)).ne'
  have i1 : Integrable (fun n => (a ⬝ᵥ a) * (1 - n ⬝ᵥ v)⁻¹ ^ 3) (sphereMeasure 3) :=
    integrable_sphere_doppler hv continuous_const 3
  have i2 : Integrable (fun n => 2 * (v ⬝ᵥ a) * ((n ⬝ᵥ a) * (1 - n ⬝ᵥ v)⁻¹ ^ 4))
      (sphereMeasure 3) := (integrable_sphere_doppler hv (continuous_dot a) 4).const_mul _
  have i3 : Integrable (fun n => (1 - v ⬝ᵥ v)
      * ((n ⬝ᵥ a) * (n ⬝ᵥ a) * (1 - n ⬝ᵥ v)⁻¹ ^ 5)) (sphereMeasure 3) :=
    (integrable_sphere_doppler hv ((continuous_dot a).mul (continuous_dot a)) 5).const_mul _
  have i12 : Integrable (fun n => (a ⬝ᵥ a) * (1 - n ⬝ᵥ v)⁻¹ ^ 3
      + 2 * (v ⬝ᵥ a) * ((n ⬝ᵥ a) * (1 - n ⬝ᵥ v)⁻¹ ^ 4)) (sphereMeasure 3) := i1.add i2
  have hae : ∀ᵐ n ∂sphereMeasure 3, radiationIntensity q v a n = _ :=
    (ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => radiationIntensity_eq q hv a hn
  rw [integral_congr_ae hae, integral_const_mul, integral_sub i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sphere_doppler_cube hv, integral_sphere_doppler_one_four hv,
    integral_sphere_doppler_two_five hv, lienardPower, cross_dotProduct_cross_self,
    div_eq_mul_inv (4 * π), ← inv_pow]
  generalize v ⬝ᵥ v = w at h1 ⊢
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **The radiated momentum** in the direction `b`: `∮ (n·b) dP = P (v·b)`. -/
theorem integral_radiationIntensity_mul_dotProduct (q : ℝ) (hv : radius v < 1) (a b : Space) :
    ∫ n, radiationIntensity q v a n * (n ⬝ᵥ b) ∂sphereMeasure 3
      = lienardPower q v a * (v ⬝ᵥ b) := by
  have h1 : 1 - v ⬝ᵥ v ≠ 0 := (sub_pos.2 (dotProduct_self_lt_one hv)).ne'
  have i1 : Integrable (fun n => (a ⬝ᵥ a) * ((n ⬝ᵥ b) * (1 - n ⬝ᵥ v)⁻¹ ^ 3))
      (sphereMeasure 3) := (integrable_sphere_doppler hv (continuous_dot b) 3).const_mul _
  have i2 : Integrable (fun n => 2 * (v ⬝ᵥ a) * ((n ⬝ᵥ a) * (n ⬝ᵥ b) * (1 - n ⬝ᵥ v)⁻¹ ^ 4))
      (sphereMeasure 3) :=
    (integrable_sphere_doppler hv ((continuous_dot a).mul (continuous_dot b)) 4).const_mul _
  have i3 : Integrable (fun n => (1 - v ⬝ᵥ v)
      * ((n ⬝ᵥ a) * (n ⬝ᵥ a) * (n ⬝ᵥ b) * (1 - n ⬝ᵥ v)⁻¹ ^ 5)) (sphereMeasure 3) :=
    (integrable_sphere_doppler hv
      (((continuous_dot a).mul (continuous_dot a)).mul (continuous_dot b)) 5).const_mul _
  have i12 : Integrable (fun n => (a ⬝ᵥ a) * ((n ⬝ᵥ b) * (1 - n ⬝ᵥ v)⁻¹ ^ 3)
      + 2 * (v ⬝ᵥ a) * ((n ⬝ᵥ a) * (n ⬝ᵥ b) * (1 - n ⬝ᵥ v)⁻¹ ^ 4)) (sphereMeasure 3) := i1.add i2
  have hae : ∀ᵐ n ∂sphereMeasure 3, radiationIntensity q v a n * (n ⬝ᵥ b)
      = q ^ 2 / (16 * π ^ 2) * ((a ⬝ᵥ a) * ((n ⬝ᵥ b) * (1 - n ⬝ᵥ v)⁻¹ ^ 3)
        + 2 * (v ⬝ᵥ a) * ((n ⬝ᵥ a) * (n ⬝ᵥ b) * (1 - n ⬝ᵥ v)⁻¹ ^ 4)
        - (1 - v ⬝ᵥ v) * ((n ⬝ᵥ a) * (n ⬝ᵥ a) * (n ⬝ᵥ b) * (1 - n ⬝ᵥ v)⁻¹ ^ 5)) :=
    (ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => by
      rw [radiationIntensity_eq q hv a hn]
      ring
  rw [integral_congr_ae hae, integral_const_mul, integral_sub i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sphere_doppler_one_three hv, integral_sphere_doppler_two_four hv,
    integral_sphere_doppler_three_five hv, lienardPower, cross_dotProduct_cross_self]
  generalize v ⬝ᵥ v = w at h1 ⊢
  have := Real.pi_pos.ne'
  field_simp
  ring

theorem integrable_radiationIntensity (q : ℝ) (hv : radius v < 1) (a : Space) :
    Integrable (radiationIntensity q v a) (sphereMeasure 3) := by
  have hc : Continuous fun n => q ^ 2 / (16 * π ^ 2) * radiusSq (radiationVector v a n) := by
    have h : Continuous fun n => radiationVector v a n := by
      unfold radiationVector
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp [cross_apply] <;> fun_prop
    exact continuous_const.mul (continuous_radiusSq.comp h)
  exact integrable_sphere_doppler hv hc 5

/-- **The radiated momentum** is `P v`. -/
theorem integral_radiationIntensity_smul (q : ℝ) (hv : radius v < 1) (a : Space) :
    ∫ n, radiationIntensity q v a n • n ∂sphereMeasure 3 = lienardPower q v a • v := by
  have hi : ∀ i : Fin 3, Integrable (fun n => radiationIntensity q v a n * n i)
      (sphereMeasure 3) := by
    intro i
    have h := integrable_radiationIntensity q hv a
    refine (h.norm.mono' (h.aestronglyMeasurable.mul
      (continuous_apply i).aestronglyMeasurable) ?_)
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have h1 : |n i| ≤ 1 := by
      have := abs_apply_le_radius n i
      rwa [radius_eq_one hn] at this
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  funext i
  rw [eval_integral (f := fun n => radiationIntensity q v a n • n) hi]
  have h := integral_radiationIntensity_mul_dotProduct q hv a (Pi.single i 1)
  simpa only [Pi.smul_apply, smul_eq_mul, dotProduct_single, mul_one] using h

/-- The energy flux through large spheres, per unit time of the emission, tends to Liénard's
power. -/
theorem tendsto_totalFlux (h : SlowerThanLight r β) (q s : ℝ) :
    Tendsto (fun ρ => ∫ n, ρ ^ 2 * (1 - n ⬝ᵥ deriv r s)
        * (poyntingVector (movingPotential q r) (lightSphereEvent r s ρ n) ⬝ᵥ n)
        ∂sphereMeasure 3) atTop
      (𝓝 (lienardPower q (deriv r s) (deriv (deriv r) s))) := by
  have hv : radius (deriv r s) < 1 := h.radius_velocity_lt_one s
  rw [← integral_radiationIntensity q hv]
  set v := deriv r s with hvdef
  set a := deriv (deriv r) s with hadef
  set X : Space → Space := radiationVector v a with hX
  have hXc : Continuous X := by
    rw [hX]
    unfold radiationVector
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [cross_apply] <;> fun_prop
  have hnv : Continuous fun n : Space => n - v := continuous_id.sub continuous_const
  set f1 : Space → ℝ := fun n => q ^ 2 / (16 * π ^ 2) * (2 * (1 - v ⬝ᵥ v) * (X n ⬝ᵥ (n - v)))
  set f2 : Space → ℝ := fun n => q ^ 2 / (16 * π ^ 2)
    * ((1 - v ⬝ᵥ v) ^ 2 * ((n - v) ⬝ᵥ (n - v) - (1 - n ⬝ᵥ v) ^ 2))
  have i0 := integrable_radiationIntensity q hv a
  have i1 : Integrable (fun n => f1 n * (1 - n ⬝ᵥ v)⁻¹ ^ 5) (sphereMeasure 3) :=
    integrable_sphere_doppler hv
      (continuous_const.mul (continuous_const.mul (hXc.dotProduct hnv))) 5
  have i2 : Integrable (fun n => f2 n * (1 - n ⬝ᵥ v)⁻¹ ^ 5) (sphereMeasure 3) :=
    integrable_sphere_doppler hv (continuous_const.mul (continuous_const.mul
      ((hnv.dotProduct hnv).sub ((continuous_const.sub (continuous_dot v)).pow 2)))) 5
  set I1 := ∫ n, f1 n * (1 - n ⬝ᵥ v)⁻¹ ^ 5 ∂sphereMeasure 3
  set I2 := ∫ n, f2 n * (1 - n ⬝ᵥ v)⁻¹ ^ 5 ∂sphereMeasure 3
  have h1 : Tendsto (fun ρ : ℝ => ρ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h2 := ((tendsto_const_nhds (x := ∫ n, radiationIntensity q v a n ∂sphereMeasure 3)).add
    (h1.mul_const I1)).add ((h1.pow 2).mul_const I2)
  rw [zero_mul, add_zero, zero_pow two_ne_zero, zero_mul, add_zero] at h2
  refine h2.congr' ((eventually_gt_atTop 0).mono fun ρ hρ => ?_)
  have hae : ∀ᵐ n ∂sphereMeasure 3, ρ ^ 2 * (1 - n ⬝ᵥ v)
        * (poyntingVector (movingPotential q r) (lightSphereEvent r s ρ n) ⬝ᵥ n)
      = radiationIntensity q v a n + ρ⁻¹ * (f1 n * (1 - n ⬝ᵥ v)⁻¹ ^ 5)
        + ρ⁻¹ ^ 2 * (f2 n * (1 - n ⬝ᵥ v)⁻¹ ^ 5) := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have h3 := sq_mul_flux_lightSphereEvent h hρ hn q s
    dsimp only at h3
    rw [← hvdef, ← hadef] at h3
    rw [h3, radiationIntensity]
    simp only [f1, f2, X]
    ring
  dsimp only
  symm
  rw [integral_congr_ae hae, integral_add, integral_add i0, integral_const_mul,
    integral_const_mul]
  · exact i1.const_mul _
  · exact i0.add (i1.const_mul _)
  · exact i2.const_mul _

/-! ### The four-vector of the radiated energy and momentum -/

/-- The four-velocity `u = γ (1, v)`. -/
noncomputable def fourVelocity (r : ℝ → Space) (s : ℝ) : FourVector :=
  gamma 1 (WithLp.toLp 2 (deriv r s)) • (Fin.cons 1 (deriv r s) : FourVector)

/-- The four-acceleration `𝐚 = du/dτ = γ du/dt`. -/
noncomputable def fourAcceleration (r : ℝ → Space) (s : ℝ) : FourVector :=
  gamma 1 (WithLp.toLp 2 (deriv r s)) • deriv (fourVelocity r) s

/-- `du/dt = γ³ (v·a) (1, v) + γ (0, a)`. -/
theorem hasDerivAt_fourVelocity (h : SlowerThanLight r β) (s : ℝ) :
    HasDerivAt (fourVelocity r)
      ((gamma 1 (WithLp.toLp 2 (deriv r s)) ^ 3 * (deriv r s ⬝ᵥ deriv (deriv r) s))
          • (Fin.cons 1 (deriv r s) : FourVector)
        + gamma 1 (WithLp.toLp 2 (deriv r s))
          • (Fin.cons 0 (deriv (deriv r) s) : FourVector)) s := by
  have hva : HasDerivAt (deriv r) (deriv (deriv r) s) s :=
    (h.contDiff.deriv'.differentiable one_ne_zero s).hasDerivAt
  have hpos : ∀ t, 0 < 1 - deriv r t ⬝ᵥ deriv r t := fun t =>
    sub_pos.2 (dotProduct_self_lt_one (h.radius_velocity_lt_one t))
  have hg : ∀ t, gamma 1 (WithLp.toLp 2 (deriv r t)) = (√(1 - deriv r t ⬝ᵥ deriv r t))⁻¹ := by
    intro t
    have h2 : ‖WithLp.toLp 2 (deriv r t)‖ ^ 2 = deriv r t ⬝ᵥ deriv r t := by
      rw [← radius_eq_norm, radius_sq, radiusSq_eq_dotProduct]
    rw [gamma_eq, h2, one_pow, div_one, one_div]
  have hγ : HasDerivAt (fun t => gamma 1 (WithLp.toLp 2 (deriv r t)))
      (gamma 1 (WithLp.toLp 2 (deriv r s)) ^ 3 * (deriv r s ⬝ᵥ deriv (deriv r) s)) s := by
    simp only [hg]
    have h1 := (((hva.dotProduct_fin hva).const_sub 1).sqrt (hpos s).ne').inv
      (Real.sqrt_pos.2 (hpos s)).ne'
    refine h1.congr_deriv ?_
    have h3 := (Real.sqrt_pos.2 (hpos s)).ne'
    rw [dotProduct_comm (deriv (deriv r) s)]
    field_simp
    ring
  have hu : HasDerivAt (fun t => (Fin.cons 1 (deriv r t) : FourVector))
      (Fin.cons 0 (deriv (deriv r) s)) s := by
    refine hasDerivAt_pi.2 fun μ => ?_
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp only [Fin.cons_zero]
      exact hasDerivAt_const s (1 : ℝ)
    · simp only [Fin.cons_succ]
      exact hasDerivAt_pi.1 hva i
  exact (hγ.smul hu).congr_deriv (add_comm _ _)

/-- `𝐚·𝐚 = -γ⁶ (a² - |v × a|²)`. -/
theorem minkowski_fourAcceleration (h : SlowerThanLight r β) (s : ℝ) :
    minkowski (fourAcceleration r s) (fourAcceleration r s)
      = -((1 - deriv r s ⬝ᵥ deriv r s)⁻¹ ^ 3
        * (deriv (deriv r) s ⬝ᵥ deriv (deriv r) s
          - (deriv r s ⨯₃ deriv (deriv r) s) ⬝ᵥ (deriv r s ⨯₃ deriv (deriv r) s))) := by
  have hv := h.radius_velocity_lt_one s
  have h1 : 1 - deriv r s ⬝ᵥ deriv r s ≠ 0 := (sub_pos.2 (dotProduct_self_lt_one hv)).ne'
  have hg := gamma_toLp_sq hv
  rw [fourAcceleration, (hasDerivAt_fourVelocity h s).deriv, cross_dotProduct_cross_self]
  set v := deriv r s
  set a := deriv (deriv r) s
  set γ := gamma 1 (WithLp.toLp 2 v)
  have key : minkowski (γ • ((γ ^ 3 * (v ⬝ᵥ a)) • (Fin.cons 1 v : FourVector)
        + γ • (Fin.cons 0 a : FourVector)))
      (γ • ((γ ^ 3 * (v ⬝ᵥ a)) • (Fin.cons 1 v : FourVector) + γ • (Fin.cons 0 a : FourVector)))
      = (γ ^ 2) ^ 4 * (v ⬝ᵥ a) ^ 2 * (1 - v ⬝ᵥ v) - 2 * (γ ^ 2) ^ 3 * (v ⬝ᵥ a) ^ 2
        - (γ ^ 2) ^ 2 * (a ⬝ᵥ a) := by
    have s1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    have s2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
    have s3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
    rw [minkowski_apply, s1, s2, s3]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ,
      dotProduct, Fin.sum_univ_three]
    ring
  rw [key, hg]
  generalize v ⬝ᵥ v = w at h1 ⊢
  field_simp
  ring

/-- **Energy and momentum radiated per proper time form a four-vector**: `γ (P, P v)`, which is
`γ` times the rates per unit time, equals `-(q²/6π) (𝐚·𝐚) u`. -/
theorem radiated_fourMomentum (h : SlowerThanLight r β) (q s : ℝ) :
    gamma 1 (WithLp.toLp 2 (deriv r s))
        • (Fin.cons (lienardPower q (deriv r s) (deriv (deriv r) s))
          (lienardPower q (deriv r s) (deriv (deriv r) s) • deriv r s) : FourVector)
      = (-(q ^ 2 / (6 * π)) * minkowski (fourAcceleration r s) (fourAcceleration r s))
        • fourVelocity r s := by
  have e : -(q ^ 2 / (6 * π)) * minkowski (fourAcceleration r s) (fourAcceleration r s)
      = lienardPower q (deriv r s) (deriv (deriv r) s) := by
    rw [minkowski_fourAcceleration h, lienardPower]
    ring
  rw [e, fourVelocity, smul_smul, mul_comm, ← smul_smul]
  refine congrArg _ (funext fun μ => ?_)
  refine Fin.cases ?_ (fun i => ?_) μ <;> simp

end PhysicsMath.Electromagnetism.MovingCharge
