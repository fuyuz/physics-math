module

public import PhysicsMath.Electromagnetism.MovingCharge.Gauss

/-!
# The radiation of an accelerated charge

A detector at the distance `ρ` in the direction `n` from the position `r(s)` receives at the time
`s + ρ` what the charge emits at the time `s`. The energy that arrives per solid angle and per unit
time of the *emission* is `ρ² κ (E × B)·n`; the factor `κ = 1 - n·v` is the time of arrival per time
of emission. For `ρ → ∞` it tends to
`dP/dΩ = (q²/16π²) |n × ((n - v) × a)|² / κ⁵`.
It vanishes without acceleration.

## Physical assumptions
- None beyond the Maxwell theory. The path is slower than light by a fixed margin.
- Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `radiationVector v a n`: `n × ((n - v) × a)`
- `radiationIntensity q v a n`: `dP/dΩ`

## Main results
- `tendsto_angularFlux`: the energy flux per solid angle far away
- `radiusSq_radiationVector`: `κ²a² + 2κ (n·a)(v·a) - (1 - v²)(n·a)²`

## References
- A. Liénard, *Champ électrique et magnétique produit par une charge électrique concentrée en un
  point et animée d'un mouvement quelconque*, L'Éclairage Électrique **16** (1898) 5
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., ch. 14
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §73
-/

@[expose] public section

open Filter Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open PhysicsMath.Electromagnetism.Radiation
open scoped Topology Real

namespace PhysicsMath.Electromagnetism.MovingCharge

variable {r : ℝ → Space} {β q s ρ : ℝ} {n v a : Space}

/-- The vector `n × ((n - v) × a)`, to which the acceleration field is proportional. -/
noncomputable def radiationVector (v a n : Space) : Space :=
  n ⨯₃ ((n - v) ⨯₃ a)

/-- The energy that is radiated in the direction `n` per solid angle and per unit time of the
emission, `(q²/16π²) |n × ((n - v) × a)|²/κ⁵`. -/
noncomputable def radiationIntensity (q : ℝ) (v a n : Space) : ℝ :=
  q ^ 2 / (16 * π ^ 2) * radiusSq (radiationVector v a n) * (1 - n ⬝ᵥ v)⁻¹ ^ 5

theorem radiationVector_eq (hn : n ⬝ᵥ n = 1) (v a : Space) :
    radiationVector v a n = (n ⬝ᵥ a) • (n - v) - (1 - n ⬝ᵥ v) • a := by
  rw [radiationVector, cross_cross_eq_smul_sub_smul', dotProduct_comm (n - v) n, dotProduct_sub,
    hn]

/-- The acceleration field is perpendicular to the direction of observation. -/
theorem radiationVector_dotProduct (hn : n ⬝ᵥ n = 1) (v a : Space) :
    radiationVector v a n ⬝ᵥ n = 0 := by
  rw [radiationVector_eq hn, sub_dotProduct, smul_dotProduct, smul_dotProduct, sub_dotProduct,
    hn, dotProduct_comm v, dotProduct_comm a, smul_eq_mul, smul_eq_mul]
  ring

/-- `|n × ((n - v) × a)|² = κ²a² + 2κ (n·a)(v·a) - (1 - v²)(n·a)²`. -/
theorem radiusSq_radiationVector (hn : n ⬝ᵥ n = 1) (v a : Space) :
    radiusSq (radiationVector v a n)
      = (1 - n ⬝ᵥ v) ^ 2 * (a ⬝ᵥ a) + 2 * (1 - n ⬝ᵥ v) * (n ⬝ᵥ a) * (v ⬝ᵥ a)
        - (1 - v ⬝ᵥ v) * (n ⬝ᵥ a) ^ 2 := by
  rw [radiusSq_eq_dotProduct, radiationVector_eq hn]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hn,
    dotProduct_comm v n, dotProduct_comm a n, dotProduct_comm a v]
  ring

/-- The electric field on the light sphere: a part that falls off like `1/ρ²` and the radiation
part that falls off like `1/ρ`. -/
theorem lwElectricField_smul (q : ℝ) (hρ : 0 < ρ) (hn : n ⬝ᵥ n = 1) (hv : radius v < 1)
    (a : Space) :
    lwElectricField q (ρ • n) v a
      = (q / (4 * π)) • (((1 - v ⬝ᵥ v) * (1 - n ⬝ᵥ v)⁻¹ ^ 3 / ρ ^ 2) • (n - v)
        + ((1 - n ⬝ᵥ v)⁻¹ ^ 3 / ρ) • radiationVector v a n) := by
  have hκ : (1 : ℝ) - n ⬝ᵥ v ≠ 0 :=
    ((sub_pos.2 hv).trans_le (one_sub_radius_le_one_sub_dotProduct hn v)).ne'
  have hr : radius (ρ • n) = ρ := by
    rw [radius_smul, abs_of_pos hρ, radius_eq_one hn, mul_one]
  have h := lwElectricField_eq q (R := ρ • n) (v := v) (a := a) (n := n) (κ := 1 - n ⬝ᵥ v)
    (by rw [hr]; exact hρ.ne') (by rw [hr, inv_smul_smul₀ hρ.ne']) rfl hκ
  rw [h, hr, radiationVector]
  congr 1
  generalize n ⬝ᵥ v = c at hκ ⊢
  congr 2
  · field_simp
  · rw [mul_inv, inv_pow, div_eq_mul_inv]

/-- The radial energy flux on the light sphere, exactly, in powers of `1/ρ`. -/
theorem sq_mul_flux_lightSphereEvent (h : SlowerThanLight r β) (hρ : 0 < ρ) (hn : n ⬝ᵥ n = 1)
    (q s : ℝ) :
    let v := deriv r s
    let X := radiationVector v (deriv (deriv r) s) n
    ρ ^ 2 * (1 - n ⬝ᵥ v)
        * (poyntingVector (movingPotential q r) (lightSphereEvent r s ρ n) ⬝ᵥ n)
      = q ^ 2 / (16 * π ^ 2) * (radiusSq X * (1 - n ⬝ᵥ v)⁻¹ ^ 5
        + 2 * (1 - v ⬝ᵥ v) * (X ⬝ᵥ (n - v)) * (1 - n ⬝ᵥ v)⁻¹ ^ 5 / ρ
        + (1 - v ⬝ᵥ v) ^ 2 * ((n - v) ⬝ᵥ (n - v) - (1 - n ⬝ᵥ v) ^ 2)
          * (1 - n ⬝ᵥ v)⁻¹ ^ 5 / ρ ^ 2) := by
  intro v X
  have hv : radius v < 1 := h.radius_velocity_lt_one s
  have hκ : (1 : ℝ) - n ⬝ᵥ v ≠ 0 :=
    ((sub_pos.2 hv).trans_le (one_sub_radius_le_one_sub_dotProduct hn v)).ne'
  have hx := h.lightSphereEvent_ne_path (s := s) hρ hn
  have hdir : retardedDirection r (lightSphereEvent r s ρ n) = n := by
    rw [retardedDirection, h.retardedSeparation_lightSphereEvent hρ.le hn, radius_smul,
      abs_of_pos hρ, radius_eq_one hn, mul_one, inv_smul_smul₀ hρ.ne']
  have hXn : X ⬝ᵥ n = 0 := radiationVector_dotProduct hn _ _
  have hvn : (n - v) ⬝ᵥ n = 1 - n ⬝ᵥ v := by rw [sub_dotProduct, hn, dotProduct_comm v]
  rw [poyntingVector_movingPotential h hx, hdir, h.electricField_lightSphereEvent hρ hn,
    lwElectricField_smul q hρ hn hv]
  set w := (((1 - v ⬝ᵥ v) * (1 - n ⬝ᵥ v)⁻¹ ^ 3 / ρ ^ 2) • (n - v)
    + ((1 - n ⬝ᵥ v)⁻¹ ^ 3 / ρ) • X) with hw
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct]
  simp only [smul_dotProduct, dotProduct_smul, hn, smul_eq_mul]
  have hwn : w ⬝ᵥ n = (1 - v ⬝ᵥ v) * (1 - n ⬝ᵥ v)⁻¹ ^ 3 / ρ ^ 2 * (1 - n ⬝ᵥ v) := by
    rw [hw, add_dotProduct, smul_dotProduct, smul_dotProduct, hvn, hXn, smul_eq_mul, smul_zero,
      add_zero]
  have hww : w ⬝ᵥ w = ((1 - v ⬝ᵥ v) * (1 - n ⬝ᵥ v)⁻¹ ^ 3 / ρ ^ 2) ^ 2 * ((n - v) ⬝ᵥ (n - v))
      + 2 * ((1 - v ⬝ᵥ v) * (1 - n ⬝ᵥ v)⁻¹ ^ 3 / ρ ^ 2) * ((1 - n ⬝ᵥ v)⁻¹ ^ 3 / ρ)
        * (X ⬝ᵥ (n - v))
      + ((1 - n ⬝ᵥ v)⁻¹ ^ 3 / ρ) ^ 2 * radiusSq X := by
    rw [hw, radiusSq_eq_dotProduct]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (n - v) X]
    ring
  rw [hwn, hww]
  have := Real.pi_pos.ne'
  have := hρ.ne'
  generalize n ⬝ᵥ v = c at hκ ⊢
  field_simp
  ring

/-- **The radiated energy** per solid angle and per unit time of the emission is, far from the
charge, `(q²/16π²) |n × ((n - v) × a)|²/κ⁵`. -/
theorem tendsto_angularFlux (h : SlowerThanLight r β) (hn : n ⬝ᵥ n = 1) (q s : ℝ) :
    Tendsto (fun ρ => ρ ^ 2 * (1 - n ⬝ᵥ deriv r s)
        * (poyntingVector (movingPotential q r) (lightSphereEvent r s ρ n) ⬝ᵥ n)) atTop
      (𝓝 (radiationIntensity q (deriv r s) (deriv (deriv r) s) n)) := by
  have h1 : Tendsto (fun ρ : ℝ => ρ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  set v := deriv r s
  set X := radiationVector v (deriv (deriv r) s) n with hX
  set F1 := 2 * (1 - v ⬝ᵥ v) * (X ⬝ᵥ (n - v)) * (1 - n ⬝ᵥ v)⁻¹ ^ 5
  set F2 := (1 - v ⬝ᵥ v) ^ 2 * ((n - v) ⬝ᵥ (n - v) - (1 - n ⬝ᵥ v) ^ 2) * (1 - n ⬝ᵥ v)⁻¹ ^ 5
  have h2 := ((((tendsto_const_nhds (x := radiusSq X * (1 - n ⬝ᵥ v)⁻¹ ^ 5)).add
    (h1.const_mul F1)).add ((h1.pow 2).const_mul F2)).const_mul (q ^ 2 / (16 * π ^ 2)))
  have e : q ^ 2 / (16 * π ^ 2) * (radiusSq X * (1 - n ⬝ᵥ v)⁻¹ ^ 5 + F1 * 0 + F2 * 0 ^ 2)
      = radiationIntensity q v (deriv (deriv r) s) n := by
    rw [radiationIntensity, ← hX]
    ring
  rw [e] at h2
  refine h2.congr' ((eventually_gt_atTop 0).mono fun ρ hρ => ?_)
  have h3 := sq_mul_flux_lightSphereEvent h hρ hn q s
  dsimp only at h3 ⊢
  rw [h3]
  simp only [F1, F2, X, v]
  ring

end PhysicsMath.Electromagnetism.MovingCharge
