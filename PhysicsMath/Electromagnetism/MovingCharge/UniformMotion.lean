module

public import PhysicsMath.Electromagnetism.MovingCharge.Lienard
public import PhysicsMath.SpaceTime.Minkowski.Boost

/-!
# The field of a charge in uniform motion

For `r(t) = v t` the fields of Liénard and Wiechert can be written with the *present* position
`X = x - v t` of the observer relative to the charge,
`E = (q/4π) γ X / (X² + γ² (v·X)²)^(3/2)`, `B = v × E`.
The field points away from where the charge is now, not from where it was at the retarded time.
Across the motion it is stronger than the field of Coulomb by the factor `γ`, along the motion it
is weaker by `γ²`. There is no radiation: the energy flux through large spheres tends to zero.
For a motion along the first axis the potential is the Lorentz transform of Coulomb's potential.

## Physical assumptions
- None beyond the Maxwell theory. The velocity `v`, `|v| < 1`, describes the system.
- Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `presentSeparation v x`: `X = x - v t`

## Main results
- `electricField_uniform`, `magneticField_uniform`
- `electricField_uniform_transverse`, `electricField_uniform_longitudinal`
- `poyntingVector_uniform_dotProduct`: the energy flux has no component along `X`
- `tendsto_totalFlux_uniform`
- `movingPotential_uniform_eq_boost`: the potential of Coulomb seen by a moving observer

## References
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., ch. 14
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §63
-/

@[expose] public section

open MeasureTheory Filter Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open PhysicsMath.Electromagnetism.Radiation PhysicsMath.Relativity.Dynamics
open scoped Topology Real

namespace PhysicsMath.Electromagnetism.MovingCharge

variable {q : ℝ} {v : Space} {x : FourVector}

/-- The position `X = x - v t` relative to the present position of the charge. -/
def presentSeparation (v : Space) (x : FourVector) : Space :=
  spatial x - x 0 • v

theorem deriv_uniformPath (v : Space) : (deriv fun t : ℝ => t • v) = fun _ => v := by
  funext t
  simpa using ((hasDerivAt_id' t).smul_const v).deriv

/-- A uniform motion with `|v| < 1` is slower than light. -/
theorem slowerThanLight_uniform (hv : radius v < 1) :
    SlowerThanLight (fun t : ℝ => t • v) (radius v) :=
  ⟨contDiff_id.smul contDiff_const, hv, fun t => by simp only [deriv_uniformPath, le_refl]⟩

/-- The separation from the retarded position is `R = X + |R| v`. -/
theorem retardedSeparation_uniform (hv : radius v < 1) (x : FourVector) :
    retardedSeparation (fun t : ℝ => t • v) x
      = presentSeparation v x
        + radius (retardedSeparation (fun t : ℝ => t • v) x) • v := by
  rw [(slowerThanLight_uniform hv).radius_retardedSeparation]
  simp only [retardedSeparation, presentSeparation, sub_smul]
  abel

/-- The distance `|R| - R·v` is `√((v·X)² + (1 - v²) X²)`. -/
theorem retardedDistance_uniform (hv : radius v < 1) (hx : presentSeparation v x ≠ 0) :
    retardedDistance (fun t : ℝ => t • v) x
      = √((v ⬝ᵥ presentSeparation v x) ^ 2
          + (1 - v ⬝ᵥ v) * (presentSeparation v x ⬝ᵥ presentSeparation v x)) := by
  have h := slowerThanLight_uniform hv
  have hx' : spatial x ≠ (fun t : ℝ => t • v) (x 0) := fun e => hx (sub_eq_zero.2 e)
  have hD := h.retardedDistance_pos hx'
  set R := retardedSeparation (fun t : ℝ => t • v) x with hR
  set X := presentSeparation v x
  have hRX : R = X + radius R • v := retardedSeparation_uniform hv x
  set ρ := radius R with hρ
  have h1 : ρ ^ 2 = (X + ρ • v) ⬝ᵥ (X + ρ • v) := by
    rw [hρ, radius_sq, radiusSq_eq_dotProduct, ← hρ, ← hRX]
  have h2 : retardedDistance (fun t : ℝ => t • v) x = ρ * (1 - v ⬝ᵥ v) - v ⬝ᵥ X := by
    rw [retardedDistance, deriv_uniformPath, ← hR, ← hρ]
    dsimp only
    conv_lhs => rw [hRX]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm X]
    ring
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm X v] at h1
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq _ hD.le, h2]
  · linear_combination (-(1 - v ⬝ᵥ v)) * h1
  · exact add_nonneg (sq_nonneg _) (mul_nonneg
      (sub_pos.2 (dotProduct_self_lt_one hv)).le
      (by rw [← radiusSq_eq_dotProduct]; exact radiusSq_nonneg _))

/-- **The electric field of a uniformly moving charge** points away from its present position:
`E = (q/4π) γ X / (X² + γ² (v·X)²)^(3/2)`. -/
theorem electricField_uniform (hv : radius v < 1) (hx : presentSeparation v x ≠ 0) :
    electricField (movingPotential q fun t : ℝ => t • v) x
      = (q / (4 * π) * gamma 1 (WithLp.toLp 2 v)
          / √(presentSeparation v x ⬝ᵥ presentSeparation v x
            + gamma 1 (WithLp.toLp 2 v) ^ 2 * (v ⬝ᵥ presentSeparation v x) ^ 2) ^ 3)
        • presentSeparation v x := by
  have h := slowerThanLight_uniform hv
  have hx' : spatial x ≠ (fun t : ℝ => t • v) (x 0) := fun e => hx (sub_eq_zero.2 e)
  have hD := h.retardedDistance_pos hx'
  have h1 : 0 < 1 - v ⬝ᵥ v := sub_pos.2 (dotProduct_self_lt_one hv)
  set X := presentSeparation v x with hX
  have hRv : retardedSeparation (fun t : ℝ => t • v) x
      - radius (retardedSeparation (fun t : ℝ => t • v) x) • v = X := by
    conv_lhs => arg 1; rw [retardedSeparation_uniform hv x]
    rw [add_sub_cancel_right]
  have hDr : radius (retardedSeparation (fun t : ℝ => t • v) x)
      - retardedSeparation (fun t : ℝ => t • v) x ⬝ᵥ v
      = retardedDistance (fun t : ℝ => t • v) x := by
    rw [retardedDistance, deriv_uniformPath]
  have ha : deriv (fun _ : ℝ => v) (retardedTime (fun t : ℝ => t • v) x) = 0 := deriv_const _ _
  have hγ : gamma 1 (WithLp.toLp 2 v) = (√(1 - v ⬝ᵥ v))⁻¹ := by
    have h2 : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
      rw [← radius_eq_norm, radius_sq, radiusSq_eq_dotProduct]
    rw [gamma_eq, h2, one_pow, div_one, one_div]
  have hroot : √(X ⬝ᵥ X + gamma 1 (WithLp.toLp 2 v) ^ 2 * (v ⬝ᵥ X) ^ 2)
      = gamma 1 (WithLp.toLp 2 v) * retardedDistance (fun t : ℝ => t • v) x := by
    have e : X ⬝ᵥ X + gamma 1 (WithLp.toLp 2 v) ^ 2 * (v ⬝ᵥ X) ^ 2
        = gamma 1 (WithLp.toLp 2 v) ^ 2
          * ((v ⬝ᵥ X) ^ 2 + (1 - v ⬝ᵥ v) * (X ⬝ᵥ X)) := by
      rw [gamma_toLp_sq hv]
      have := h1.ne'
      generalize v ⬝ᵥ v = w at this ⊢
      field_simp
      ring
    have hg : 0 ≤ gamma 1 (WithLp.toLp 2 v) := by
      rw [hγ]
      positivity
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg, hX,
      ← retardedDistance_uniform hv hx]
  rw [electricField_movingPotential h hx', hroot, lwElectricField]
  simp only [deriv_uniformPath, ha, dotProduct_zero, add_zero, smul_zero, sub_zero, hRv, hDr]
  rw [smul_smul]
  congr 1
  have h3 : gamma 1 (WithLp.toLp 2 v) ^ 2 * (1 - v ⬝ᵥ v) = 1 := by
    rw [gamma_toLp_sq hv, inv_mul_cancel₀ h1.ne']
  have h4 : gamma 1 (WithLp.toLp 2 v) ≠ 0 := by
    rw [hγ]
    exact inv_ne_zero (Real.sqrt_pos.2 h1).ne'
  have h5 := hD.ne'
  have := Real.pi_pos.ne'
  field_simp
  linear_combination q * h3

/-- **The magnetic field of a uniformly moving charge** is `B = v × E`. -/
theorem magneticField_uniform (hv : radius v < 1) (hx : presentSeparation v x ≠ 0) :
    magneticField (movingPotential q fun t : ℝ => t • v) x
      = v ⨯₃ electricField (movingPotential q fun t : ℝ => t • v) x := by
  have h := slowerThanLight_uniform hv
  have hx' : spatial x ≠ (fun t : ℝ => t • v) (x 0) := fun e => hx (sub_eq_zero.2 e)
  have hρ := (radius_pos (h.retardedSeparation_ne_zero hx')).ne'
  rw [magneticField_movingPotential h hx', electricField_uniform hv hx, map_smul, map_smul]
  congr 1
  have e : retardedDirection (fun t : ℝ => t • v) x
      = (radius (retardedSeparation (fun t : ℝ => t • v) x))⁻¹ • presentSeparation v x + v := by
    rw [retardedDirection]
    conv_lhs => arg 2; rw [retardedSeparation_uniform hv x]
    rw [smul_add, inv_smul_smul₀ hρ]
  rw [e, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, cross_self, smul_zero,
    zero_add]

/-- Across the motion the field is Coulomb's, stronger by the factor `γ`. -/
theorem electricField_uniform_transverse (hv : radius v < 1) (hx : presentSeparation v x ≠ 0)
    (h0 : v ⬝ᵥ presentSeparation v x = 0) :
    electricField (movingPotential q fun t : ℝ => t • v) x
      = gamma 1 (WithLp.toLp 2 v) • coulombField q (presentSeparation v x) := by
  rw [electricField_uniform hv hx, h0, coulombField, smul_smul, ← radiusSq_eq_dotProduct,
    zero_pow two_ne_zero, mul_zero, add_zero, ← radius]
  congr 1
  ring

/-- Along the motion the field is Coulomb's, weaker by the factor `γ²`. -/
theorem electricField_uniform_longitudinal (hv : radius v < 1)
    (hx : presentSeparation v x ≠ 0) {c : ℝ} (h0 : presentSeparation v x = c • v) :
    electricField (movingPotential q fun t : ℝ => t • v) x
      = (gamma 1 (WithLp.toLp 2 v) ^ 2)⁻¹ • coulombField q (presentSeparation v x) := by
  have h1 : 0 < 1 - v ⬝ᵥ v := sub_pos.2 (dotProduct_self_lt_one hv)
  set X := presentSeparation v x with hX
  set γ := gamma 1 (WithLp.toLp 2 v) with hγ
  have hg : γ ^ 2 * (1 - v ⬝ᵥ v) = 1 := by
    rw [hγ, gamma_toLp_sq hv, inv_mul_cancel₀ h1.ne']
  have hγ0 : 0 < γ := by
    rw [hγ]
    refine gamma_pos ?_
    rwa [← radius_eq_norm]
  have hroot : √(X ⬝ᵥ X + γ ^ 2 * (v ⬝ᵥ X) ^ 2) = γ * radius X := by
    have e : X ⬝ᵥ X + γ ^ 2 * (v ⬝ᵥ X) ^ 2 = γ ^ 2 * (X ⬝ᵥ X) := by
      rw [h0]
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      linear_combination (-(c ^ 2 * (v ⬝ᵥ v))) * hg
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hγ0.le, ← radiusSq_eq_dotProduct, radius]
  rw [electricField_uniform hv hx, ← hX, ← hγ, hroot, coulombField, smul_smul]
  congr 1
  have h2 := hγ0.ne'
  have h3 := (radius_pos hx).ne'
  have := Real.pi_pos.ne'
  field_simp

/-- The energy flux of a uniformly moving charge has no component along the direction from the
present position of the charge. -/
theorem poyntingVector_uniform_dotProduct (hv : radius v < 1)
    (hx : presentSeparation v x ≠ 0) :
    poyntingVector (movingPotential q fun t : ℝ => t • v) x ⬝ᵥ presentSeparation v x = 0 := by
  have e : poyntingVector (movingPotential q fun t : ℝ => t • v) x
      = electricField (movingPotential q fun t : ℝ => t • v) x
        ⨯₃ magneticField (movingPotential q fun t : ℝ => t • v) x := by
    rw [cross_apply, poyntingVector]
  rw [e, magneticField_uniform hv hx, electricField_uniform hv hx]
  simp only [map_smul, LinearMap.smul_apply, smul_dotProduct]
  rw [dotProduct_comm ((crossProduct (presentSeparation v x)) _), dot_self_cross, smul_zero,
    smul_zero]

/-- **No radiation without acceleration**: the energy flux through large spheres tends to zero. -/
theorem tendsto_totalFlux_uniform (hv : radius v < 1) (q s : ℝ) :
    Tendsto (fun ρ => ∫ n, ρ ^ 2 * (1 - n ⬝ᵥ v)
        * (poyntingVector (movingPotential q fun t : ℝ => t • v)
          (lightSphereEvent (fun t : ℝ => t • v) s ρ n) ⬝ᵥ n)
        ∂sphereMeasure 3) atTop (𝓝 0) := by
  have h := tendsto_totalFlux (slowerThanLight_uniform hv) q s
  simpa only [deriv_uniformPath, deriv_const, lienardPower, dotProduct_zero, map_zero, sub_zero,
    mul_zero] using h

/-- **The potential of Coulomb seen by a moving observer**: the potential of a charge that moves
with the velocity `β` along the first axis is the Lorentz transform of the potential of a charge at
rest, `A_μ(x) = Λ^ν_μ A'_ν(Λx)`. -/
theorem movingPotential_uniform_eq_boost {β : ℝ} (hβ : |β| < 1) (x : FourVector)
    (hx : presentSeparation ![β, 0, 0] x ≠ 0) (μ : Fin 4) :
    movingPotential q (fun t : ℝ => t • ![β, 0, 0]) x μ
      = ∑ ν, (boostVelocity β).1 (Pi.single μ 1) ν
          * staticPotential (coulombPotential q) 0 ((boostVelocity β).1 x) ν := by
  have hv : radius (![β, 0, 0] : Space) = |β| := by
    rw [radius, radiusSq, Fin.sum_univ_three]
    simp [Real.sqrt_sq_eq_abs]
  have hv1 : radius (![β, 0, 0] : Space) < 1 := hv.trans_lt hβ
  have h1 : 0 < 1 - β ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one β).2 hβ)
  have hγ := lorentzFactor_pos hβ
  have hγ2 : lorentzFactor β ^ 2 * (1 - β ^ 2) = 1 := by
    rw [lorentzFactor, div_pow, one_pow, Real.sq_sqrt h1.le, one_div, inv_mul_cancel₀ h1.ne']
  have hD := (slowerThanLight_uniform hv1).retardedDistance_pos
    (x := x) (fun e => hx (sub_eq_zero.2 e))
  have hroot : radius (spatial ((boostVelocity β).1 x))
      = lorentzFactor β * retardedDistance (fun t : ℝ => t • ![β, 0, 0]) x := by
    have e : radiusSq (spatial ((boostVelocity β).1 x))
        = lorentzFactor β ^ 2
          * ((![β, 0, 0] ⬝ᵥ presentSeparation ![β, 0, 0] x) ^ 2
            + (1 - ![β, 0, 0] ⬝ᵥ ![β, 0, 0])
              * (presentSeparation ![β, 0, 0] x ⬝ᵥ presentSeparation ![β, 0, 0] x)) := by
      have s1 : (1 : Fin 3).succ = 2 := rfl
      have s2 : (2 : Fin 3).succ = 3 := rfl
      rw [boostVelocity_apply hβ]
      simp only [radiusSq, presentSeparation, dotProduct, Fin.sum_univ_three, spatial_apply,
        Fin.succ_zero_eq_one, s1, s2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (-((x 2) ^ 2 + (x 3) ^ 2)) * hγ2
    rw [radius, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hγ.le,
      ← retardedDistance_uniform hv1 hx]
  have hstat : ∀ ν, staticPotential (coulombPotential q) 0 ((boostVelocity β).1 x) ν
      = (Fin.cons (q / (4 * π * (lorentzFactor β
          * retardedDistance (fun t : ℝ => t • ![β, 0, 0]) x))) 0 : FourVector) ν := by
    intro ν
    refine Fin.cases ?_ (fun i => ?_) ν
    · simp only [staticPotential, Fin.cons_zero, coulombPotential_eq, hroot]
    · simp [staticPotential]
  have s1 : (1 : Fin 3).succ = 2 := rfl
  have s2 : (2 : Fin 3).succ = 3 := rfl
  simp only [hstat, Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero]
  rw [boostVelocity_apply hβ, Matrix.cons_val_zero]
  have h5 := hD.ne'
  have h6 := hγ.ne'
  have := Real.pi_pos.ne'
  refine Fin.cases ?_ (fun i => ?_) μ
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero, movingPotential, Fin.cons_zero]
    field_simp
    ring
  · have h0 : (Pi.single i.succ 1 : FourVector) 0 = 0 :=
      Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm _
    have h1' : (Pi.single i.succ 1 : FourVector) 1 = (Pi.single i 1 : Space) 0 := by
      rw [Pi.single_apply, Pi.single_apply]
      simp only [← Fin.succ_zero_eq_one, Fin.succ_inj]
    rw [movingPotential, Fin.cons_succ, deriv_uniformPath, h0, h1']
    fin_cases i
    · simp only [Fin.zero_eta, Pi.single_eq_same, Matrix.cons_val_zero]
      field_simp
      ring
    · simp
    · simp

end PhysicsMath.Electromagnetism.MovingCharge
