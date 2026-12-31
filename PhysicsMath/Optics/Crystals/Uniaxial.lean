module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import PhysicsMath.Optics.Crystals.Fresnel

/-!
# Double refraction in a uniaxial crystal

A uniaxial crystal has `ε = diag(ε_o, ε_o, ε_e)`; its optic axis is the `z` axis. In the direction
`s = (sin θ, 0, cos θ)` there is an ordinary wave with `n² = ε_o`, polarized perpendicular to the
plane of `s` and the axis, and an extraordinary wave with `1/n² = cos²θ/ε_o + sin²θ/ε_e`. The
energy of the extraordinary wave does not run along `k`: the ray `E × B` is at the angle `θ_S`
with `tan θ_S = (ε_o/ε_e) tan θ` to the axis.

## Physical assumptions
Those of `Crystals/Basic.lean` with `D = εE`, `ε = diag(ε_o, ε_o, ε_e)`.

Not covered: refraction at the surface of the crystal.

## Main results
- `fresnelPolynomial_uniaxial`: Fresnel's equation factorizes
- `isCrystalWave_ordinary`, `isCrystalWave_extraordinary`: the two waves
- `maxwellD_extraordinary`, `extraordinary_ray`: the fields of the extraordinary wave and the
  direction of its energy
- `abs_deviation_le`, `deviation_eq`: the largest angle between `k` and the ray

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
-/

@[expose] public section

open Matrix Real PhysicsMath.Optics.Interfaces PhysicsMath.SpaceTime.Minkowski

namespace PhysicsMath.Optics.Crystals

variable {εo εe θ : ℝ}

/-- The permittivity of a uniaxial crystal with the optic axis along `z`. -/
def uniaxial (εo εe : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![εo, εo, εe]

/-- The direction at the angle `θ` to the optic axis, in the `x`-`z` plane. -/
noncomputable def axisDirection (θ : ℝ) : Fin 3 → ℝ := ![sin θ, 0, cos θ]

theorem axisDirection_unit (θ : ℝ) : axisDirection θ ⬝ᵥ axisDirection θ = 1 := by
  simp [axisDirection, dotProduct, Fin.sum_univ_three, ← sq]

/-- Fresnel's equation of a uniaxial crystal factorizes into a sphere and an ellipsoid. -/
theorem fresnelPolynomial_uniaxial {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) (N : ℝ) :
    fresnelPolynomial ![εo, εo, εe] s N
      = (N - εo) * (fresnelCoefficient ![εo, εo, εe] s * N - εo * εe) := by
  have h := sum_sq_of_unit hs
  simp only [fresnelPolynomial, fresnelCoefficient, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linear_combination (-(εo * εe * N)) * h

/-- The **ordinary wave**: `E` along `y`, with `n² = ε_o` in every direction. -/
theorem isCrystalWave_ordinary (θ : ℝ) {n : ℝ} (hn : n ^ 2 = εo) :
    IsCrystalWave (uniaxial εo εe) (axisDirection θ) n (complexVector ![0, 1, 0]) := by
  have h : uniaxial εo εe *ᵥ ![0, 1, 0] = εo • ![0, 1, 0] := by
    funext i
    fin_cases i <;> simp [uniaxial, mulVec_diagonal]
  have h0 : axisDirection θ ⬝ᵥ ![0, 1, 0] = 0 := by
    simp [axisDirection, dotProduct, Fin.sum_univ_three]
  rw [IsCrystalWave, displacement_complexVector, h, complexVector_dotProduct, h0,
    Complex.ofReal_zero, zero_smul, sub_zero, ← hn]
  funext i
  simp [complexVector]

/-- The amplitude `(cos θ/ε_o, 0, -sin θ/ε_e)` of the extraordinary wave. -/
noncomputable def extraordinaryField (εo εe θ : ℝ) : Fin 3 → ℝ :=
  ![cos θ / εo, 0, -(sin θ / εe)]

/-- The **extraordinary wave**: `D` in the plane of `s` and the axis, with
`1/n² = cos²θ/ε_o + sin²θ/ε_e`. -/
theorem isCrystalWave_extraordinary (ho : εo ≠ 0) (he : εe ≠ 0) {n : ℝ}
    (hn : n ^ 2 * (cos θ ^ 2 / εo + sin θ ^ 2 / εe) = 1) :
    IsCrystalWave (uniaxial εo εe) (axisDirection θ) n
      (complexVector (extraordinaryField εo εe θ)) := by
  have h : uniaxial εo εe *ᵥ extraordinaryField εo εe θ = ![cos θ, 0, -sin θ] := by
    funext i
    fin_cases i <;> simp [uniaxial, extraordinaryField, mulVec_diagonal] <;> field_simp
  have key : n ^ 2 • (extraordinaryField εo εe θ
      - (axisDirection θ ⬝ᵥ extraordinaryField εo εe θ) • axisDirection θ)
      = ![cos θ, 0, -sin θ] := by
    have hsc := sin_sq_add_cos_sq θ
    funext i
    fin_cases i <;>
      simp only [extraordinaryField, axisDirection, dotProduct, Fin.sum_univ_three,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
    · linear_combination (cos θ) * hn + (-(n ^ 2 * cos θ / εo)) * hsc
    · ring
    · linear_combination (-sin θ) * hn + (n ^ 2 * sin θ / εe) * hsc
  rw [IsCrystalWave, displacement_complexVector, h, complexVector_dotProduct]
  conv_rhs => rw [← key]
  funext i
  simp [complexVector]

/-- The fields of the extraordinary wave solve Maxwell's equations, with `B = (0, 1/n, 0)`. -/
theorem maxwellD_extraordinary (ho : εo ≠ 0) (he : εe ≠ 0) {n ω : ℝ} (hω : ω ≠ 0)
    (hn : n ^ 2 * (cos θ ^ 2 / εo + sin θ ^ 2 / εe) = 1) (x : FourVector) :
    MaxwellD
      (planeWave (waveVector n ω (axisDirection θ)) ω
        (displacement (uniaxial εo εe) (complexVector (extraordinaryField εo εe θ))))
      (planeWave (waveVector n ω (axisDirection θ)) ω
        (complexVector (extraordinaryField εo εe θ)))
      (planeWave (waveVector n ω (axisDirection θ)) ω (complexVector ![0, n⁻¹, 0])) x := by
  refine (maxwellD_crystal_iff _ (axisDirection_unit θ) hω _ _ x).2
    ⟨isCrystalWave_extraordinary ho he hn, ?_⟩
  have h : n • (axisDirection θ ⨯₃ extraordinaryField εo εe θ) = ![0, n⁻¹, 0] := by
    funext i
    fin_cases i <;> simp [axisDirection, extraordinaryField, cross_apply]
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination hn
  rw [← h]
  funext i
  fin_cases i <;> simp [complexVector, cross_apply, axisDirection, extraordinaryField]

/-- **The energy of the extraordinary wave does not run along `k`**: the flux `E × B` is in the
`x`-`z` plane, with `tan θ_S = S_x/S_z = (ε_o/ε_e) tan θ`. -/
theorem extraordinary_ray (ho : εo ≠ 0) (he : εe ≠ 0) {n : ℝ} (hn0 : n ≠ 0)
    (hc : cos θ ≠ 0) :
    let S := extraordinaryField εo εe θ ⨯₃ ![0, n⁻¹, 0]
    S 1 = 0 ∧ S 2 ≠ 0 ∧ S 0 / S 2 = εo / εe * tan θ := by
  intro S
  have h0 : S 0 = sin θ / εe * n⁻¹ := by
    simp [S, extraordinaryField, cross_apply]
  have h2 : S 2 = cos θ / εo * n⁻¹ := by
    simp [S, extraordinaryField, cross_apply]
  refine ⟨by simp [S, extraordinaryField, cross_apply], ?_, ?_⟩
  · rw [h2]
    exact mul_ne_zero (div_ne_zero hc ho) (inv_ne_zero hn0)
  · rw [h0, h2, tan_eq_sin_div_cos]
    field_simp

/-- The angle from the direction `θ` of `k` to the direction `θ_S = arctan(r tan θ)` of the ray,
as a function of `t = tan θ` and `r = ε_o/ε_e > 0`. -/
private theorem arctan_sub_arctan {r : ℝ} (hr : 0 < r) (t : ℝ) :
    arctan (r * t) - arctan t = arctan ((r - 1) * t / (1 + r * t ^ 2)) := by
  have h : 0 < 1 + r * t ^ 2 := by positivity
  rw [sub_eq_add_neg, ← arctan_neg, arctan_add (by nlinarith)]
  congr 1
  congr 1 <;> ring

private theorem abs_div_le_sqrt {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |(r - 1) * t / (1 + r * t ^ 2)| ≤ |r - 1| / (2 * √r) := by
  have h : 0 < 1 + r * t ^ 2 := by positivity
  have hs : 0 < √r := sqrt_pos.2 hr
  have key : 2 * √r * |t| ≤ 1 + r * t ^ 2 := by
    have := two_mul_le_add_sq 1 (√r * |t|)
    rw [mul_pow, sq_sqrt hr.le, sq_abs] at this
    linarith
  rw [abs_div, abs_mul, abs_of_pos h, div_le_div_iff₀ h (by positivity)]
  calc |r - 1| * |t| * (2 * √r) = |r - 1| * (2 * √r * |t|) := by ring
    _ ≤ |r - 1| * (1 + r * t ^ 2) := mul_le_mul_of_nonneg_left key (abs_nonneg _)

/-- **The largest deviation of the ray** from `k`: at most `arctan(|r - 1|/(2√r))`,
`r = ε_o/ε_e`. -/
theorem abs_deviation_le (ho : 0 < εo) (he : 0 < εe) (hθ : θ ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    |arctan (εo / εe * tan θ) - θ|
      ≤ arctan (|εo / εe - 1| / (2 * √(εo / εe))) := by
  have hr := div_pos ho he
  have h := arctan_sub_arctan hr (tan θ)
  rw [arctan_tan hθ.1 hθ.2] at h
  rw [h, abs_le, ← arctan_neg]
  have := abs_le.1 (abs_div_le_sqrt hr (tan θ))
  exact ⟨arctan_strictMono.monotone this.1, arctan_strictMono.monotone this.2⟩

/-- The largest deviation is reached at `tan θ = √(ε_e/ε_o)`. -/
theorem deviation_eq (ho : 0 < εo) (he : 0 < εe) :
    let θ := arctan (√(εo / εe))⁻¹
    arctan (εo / εe * tan θ) - θ = arctan ((εo / εe - 1) / (2 * √(εo / εe))) := by
  intro θ
  have hr := div_pos ho he
  have hs : 0 < √(εo / εe) := sqrt_pos.2 hr
  have h2 : √(εo / εe) ^ 2 = εo / εe := sq_sqrt hr.le
  simp only [θ, tan_arctan]
  rw [arctan_sub_arctan hr]
  congr 1
  have h1 : εo / εe * (√(εo / εe))⁻¹ ^ 2 = 1 := by
    rw [inv_pow, h2, mul_inv_cancel₀ hr.ne']
  rw [h1, one_add_one_eq_two, ← div_eq_mul_inv]
  rw [div_div, mul_comm]

end PhysicsMath.Optics.Crystals
