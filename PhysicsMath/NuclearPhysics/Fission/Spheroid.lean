module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import PhysicsMath.Mathematics.SphereZonal
public import PhysicsMath.NuclearPhysics.Fission.ChargedDrop

/-!
# The Coulomb energy of a prolate spheroid

A charged drop drawn out to a prolate spheroid of the same volume, with the eccentricity `e`, has
the Coulomb energy of the sphere times

`(1 - e²)^(1/3)/(2e) · log((1 + e)/(1 - e))`.

## Physical assumptions
Those of `Fission/ChargedDrop.lean`: a uniformly charged drop.

## Main definitions
- `prolateSpheroid e`: the linear map of determinant one that takes the ball to the spheroid

## Main results
- `det_prolateSpheroid`: the volume is kept
- `inverseMean_prolateSpheroid`
- `ChargedDrop.coulomb_prolateSpheroid`

## Not covered
The surface area of the spheroid in closed form, oblate spheroids.

## References
- N. Bohr, J. A. Wheeler, *The Mechanism of Nuclear Fission*, Phys. Rev. **56**, 426 (1939),
  doi 10.1103/PhysRev.56.426
-/

@[expose] public section

open Matrix MeasureTheory Real PhysicsMath.Mathematics

namespace PhysicsMath.NuclearPhysics

variable {e : ℝ}

/-- The map `diag(a, a, c)` with `a = (1 - e²)^(1/6)` and `c = (1 - e²)^(-1/3)`: it takes a ball
to the prolate spheroid of the same volume with the eccentricity `e`, `a² = c² (1 - e²)`. -/
noncomputable def prolateSpheroid (e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![(1 - e ^ 2) ^ (1 / 6 : ℝ), (1 - e ^ 2) ^ (1 / 6 : ℝ), (1 - e ^ 2) ^ (-(1 / 3) : ℝ)]

theorem det_prolateSpheroid (he : e ^ 2 < 1) : (prolateSpheroid e).det = 1 := by
  have h : 0 < 1 - e ^ 2 := sub_pos.2 he
  rw [prolateSpheroid, det_diagonal, Fin.prod_univ_three]
  simp only [cons_val_zero, cons_val_one, cons_val]
  rw [← rpow_add h, ← rpow_add h]
  norm_num

/-- On the unit sphere `|An| = c √(1 - e² + e² n₃²)`. -/
private theorem radius_prolateSpheroid_mulVec (he : e ^ 2 < 1) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    radius (prolateSpheroid e *ᵥ n)
      = (1 - e ^ 2) ^ (-(1 / 3) : ℝ) * √(1 - e ^ 2 + e ^ 2 * n 2 ^ 2) := by
  have h : 0 < 1 - e ^ 2 := sub_pos.2 he
  have hc : 0 ≤ (1 - e ^ 2) ^ (-(1 / 3) : ℝ) := rpow_nonneg h.le _
  have ha : ((1 - e ^ 2) ^ (1 / 6 : ℝ)) ^ 2
      = ((1 - e ^ 2) ^ (-(1 / 3) : ℝ)) ^ 2 * (1 - e ^ 2) := by
    rw [← rpow_natCast, ← rpow_natCast ((1 - e ^ 2) ^ (-(1 / 3) : ℝ)), ← rpow_mul h.le,
      ← rpow_mul h.le, ← rpow_add_one h.ne']
    norm_num
  have h1 : n 0 ^ 2 + n 1 ^ 2 = 1 - n 2 ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three] at hn
    linear_combination hn
  have h2 : radiusSq (prolateSpheroid e *ᵥ n)
      = ((1 - e ^ 2) ^ (-(1 / 3) : ℝ)) ^ 2 * (1 - e ^ 2 + e ^ 2 * n 2 ^ 2) := by
    simp only [radiusSq, prolateSpheroid, mulVec_diagonal, Fin.sum_univ_three, cons_val_zero,
      cons_val_one, cons_val, mul_pow]
    rw [ha]
    linear_combination ((1 - e ^ 2) ^ (-(1 / 3) : ℝ)) ^ 2 * (1 - e ^ 2) * h1
  rw [radius, h2, sqrt_mul (sq_nonneg _), sqrt_sq hc]

/-- `∫_{-1}^{1} dz/√(1 - e² + e² z²) = log((1 + e)/(1 - e))/e`. -/
private theorem integral_inv_sqrt (he0 : 0 < e) (he1 : e < 1) :
    ∫ z in (-1 : ℝ)..1, (√(1 - e ^ 2 + e ^ 2 * z ^ 2))⁻¹ = log ((1 + e) / (1 - e)) / e := by
  have h : 0 < 1 - e ^ 2 := sub_pos.2 (by nlinarith)
  set s := √(1 - e ^ 2) with hs
  have hs0 : 0 < s := sqrt_pos.2 h
  have hs2 : s ^ 2 = 1 - e ^ 2 := sq_sqrt h.le
  have hsqrt : ∀ z : ℝ, √(1 - e ^ 2 + e ^ 2 * z ^ 2) = s * √(1 + (e * z / s) ^ 2) := by
    intro z
    conv_rhs => arg 1; rw [← sqrt_sq hs0.le]
    rw [← sqrt_mul (sq_nonneg _)]
    congr 1
    rw [mul_add, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hs0.ne'), hs2, mul_pow]
  have hd : ∀ z : ℝ, HasDerivAt (fun z => arsinh (e * z / s) / e)
      (√(1 - e ^ 2 + e ^ 2 * z ^ 2))⁻¹ z := by
    intro z
    have h1 : HasDerivAt (fun z => e * z / s) (e / s) z := by
      simpa using ((hasDerivAt_id z).const_mul e).div_const s
    refine (h1.arsinh.div_const e).congr_deriv ?_
    rw [hsqrt, smul_eq_mul]
    field_simp
  have hcont : Continuous fun z : ℝ => (√(1 - e ^ 2 + e ^ 2 * z ^ 2))⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun z => (sqrt_pos.2 ?_).ne'
    exact add_pos_of_pos_of_nonneg h (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have harsinh : arsinh (e / s) = log ((1 + e) / (1 - e)) / 2 := by
    have h1 : √(1 + (e / s) ^ 2) = s⁻¹ := by
      rw [← sqrt_sq (inv_nonneg.2 hs0.le)]
      congr 1
      field_simp
      linear_combination hs2
    have h2 : (e / s + s⁻¹) ^ 2 = (1 + e) / (1 - e) := by
      have h3 : 1 - e ≠ 0 := (sub_pos.2 he1).ne'
      field_simp
      linear_combination -(1 + e) * hs2
    rw [arsinh, h1, ← h2, log_pow]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (hcont.intervalIntegrable _ _), mul_one, mul_neg_one, neg_div, arsinh_neg, harsinh]
  ring

/-- **The mean of `1/|An|` for a prolate spheroid.** -/
theorem inverseMean_prolateSpheroid (he0 : 0 < e) (he1 : e < 1) :
    inverseMean (prolateSpheroid e)
      = (1 - e ^ 2) ^ (1 / 3 : ℝ) / (2 * e) * log ((1 + e) / (1 - e)) := by
  have he : e ^ 2 < 1 := by nlinarith
  have h : 0 < 1 - e ^ 2 := sub_pos.2 he
  set c := (1 - e ^ 2) ^ (-(1 / 3) : ℝ) with hc
  set F : Space3 → ℝ := fun n => c⁻¹ * (√(1 - e ^ 2 + e ^ 2 * n 2 ^ 2))⁻¹ with hF
  have hcont : Continuous F := by
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun n => (sqrt_pos.2 ?_).ne')
    exact add_pos_of_pos_of_nonneg h (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hae : ∫ n, (radius (prolateSpheroid e *ᵥ n))⁻¹ ∂sphereMeasure 3
      = ∫ n, F n ∂sphereMeasure 3 := by
    refine integral_congr_ae (ae_dotProduct_self_eq_one.mono fun n hn => ?_)
    simp only [hF, radius_prolateSpheroid_mulVec he hn, ← hc, mul_inv]
  have hz : ∀ z φ : ℝ, F (spherePoint z φ) = c⁻¹ * (√(1 - e ^ 2 + e ^ 2 * z ^ 2))⁻¹ :=
    fun z φ => by simp [hF, spherePoint]
  have hc' : c⁻¹ = (1 - e ^ 2) ^ (1 / 3 : ℝ) := by
    rw [hc, ← rpow_neg h.le, neg_neg]
  rw [inverseMean, hae, integral_sphereMeasure_three_eq hcont]
  simp only [hz, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  rw [integral_inv_sqrt he0 he1, hc', sub_neg_eq_add]
  field_simp
  ring

/-- **The Coulomb energy of a drop in the shape of a prolate spheroid.** -/
theorem ChargedDrop.coulomb_prolateSpheroid (D : ChargedDrop) (he0 : 0 < e) (he1 : e < 1) :
    D.coulomb (prolateSpheroid e)
      = D.sphereCoulomb * ((1 - e ^ 2) ^ (1 / 3 : ℝ) / (2 * e) * log ((1 + e) / (1 - e))) := by
  have he : e ^ 2 < 1 := by nlinarith
  rw [D.coulomb_eq (by rw [det_prolateSpheroid he, abs_one]),
    inverseMean_prolateSpheroid he0 he1]

end PhysicsMath.NuclearPhysics
