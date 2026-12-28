module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PhysicsMath.SpaceTime.Minkowski.Boost
public import PhysicsMath.SpaceTime.Minkowski.Nondegenerate

/-!
# Decomposition of Lorentz transformations into rotations and boosts

Every proper orthochronous Lorentz transformation is a product of rotations about the coordinate
axes and one boost along the first axis; with space inversion and `-1` these generate the whole
Lorentz group. Pure mathematics; nothing is assumed about nature.

## Main definitions
- `rotation1`, `rotation2`, `rotation3`: rotations about the first, second and third axis
- `spaceInversion`, `totalInversion`: `(t, x) ↦ (t, -x)` and `x ↦ -x`
- `lorentzMatrix Λ`: the matrix `Λ^μ_ν`

## Main results
- `exists_rotation_boost_rotation`: if `det Λ = 1` and `Λ⁰₀ > 0`, then
  `Λ = R₃(a) R₂(b) B(φ) R₃(c) R₂(d) R₁(e)`
- `det_lorentzMatrix_sq`, `lorentzMatrix_zero_zero_ne_zero`: `det Λ = ±1` and `Λ⁰₀ ≠ 0`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §4
- R. U. Sexl, H. K. Urbantke, *Relativity, Groups, Particles*, Ch. 1
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Real PhysicsMath.SpaceTime.Minkowski

/-- The rotation by `θ` about the first axis, as a linear map. -/
noncomputable def rotationMap1 (θ : ℝ) : FourVector →ₗ[ℝ] FourVector where
  toFun x := ![x 0, x 1, cos θ * x 2 - sin θ * x 3, sin θ * x 2 + cos θ * x 3]
  map_add' x y := by
    funext μ
    fin_cases μ <;> simp <;> ring
  map_smul' r x := by
    funext μ
    fin_cases μ <;> simp <;> ring

/-- The rotation by `θ` about the second axis, as a linear map. -/
noncomputable def rotationMap2 (θ : ℝ) : FourVector →ₗ[ℝ] FourVector where
  toFun x := ![x 0, cos θ * x 1 + sin θ * x 3, x 2, cos θ * x 3 - sin θ * x 1]
  map_add' x y := by
    funext μ
    fin_cases μ <;> simp <;> ring
  map_smul' r x := by
    funext μ
    fin_cases μ <;> simp <;> ring

/-- The rotation by `θ` about the third axis, as a linear map. -/
noncomputable def rotationMap3 (θ : ℝ) : FourVector →ₗ[ℝ] FourVector where
  toFun x := ![x 0, cos θ * x 1 - sin θ * x 2, sin θ * x 1 + cos θ * x 2, x 3]
  map_add' x y := by
    funext μ
    fin_cases μ <;> simp <;> ring
  map_smul' r x := by
    funext μ
    fin_cases μ <;> simp <;> ring

theorem minkowski_rotationMap1 (θ : ℝ) (u v : FourVector) :
    minkowski (rotationMap1 θ u) (rotationMap1 θ v) = minkowski u v := by
  simp only [minkowski_apply, rotationMap1, LinearMap.coe_mk, AddHom.coe_mk, cons_val]
  linear_combination -(u 2 * v 2 + u 3 * v 3) * sin_sq_add_cos_sq θ

theorem minkowski_rotationMap2 (θ : ℝ) (u v : FourVector) :
    minkowski (rotationMap2 θ u) (rotationMap2 θ v) = minkowski u v := by
  simp only [minkowski_apply, rotationMap2, LinearMap.coe_mk, AddHom.coe_mk, cons_val]
  linear_combination -(u 1 * v 1 + u 3 * v 3) * sin_sq_add_cos_sq θ

theorem minkowski_rotationMap3 (θ : ℝ) (u v : FourVector) :
    minkowski (rotationMap3 θ u) (rotationMap3 θ v) = minkowski u v := by
  simp only [minkowski_apply, rotationMap3, LinearMap.coe_mk, AddHom.coe_mk, cons_val]
  linear_combination -(u 1 * v 1 + u 2 * v 2) * sin_sq_add_cos_sq θ

/-- The rotation by `θ` about the first axis, as a Lorentz transformation. -/
noncomputable def rotation1 (θ : ℝ) : lorentzGroup :=
  lorentzGroup.ofLinearMap (rotationMap1 θ) (minkowski_rotationMap1 θ)

/-- The rotation by `θ` about the second axis, as a Lorentz transformation. -/
noncomputable def rotation2 (θ : ℝ) : lorentzGroup :=
  lorentzGroup.ofLinearMap (rotationMap2 θ) (minkowski_rotationMap2 θ)

/-- The rotation by `θ` about the third axis, as a Lorentz transformation. -/
noncomputable def rotation3 (θ : ℝ) : lorentzGroup :=
  lorentzGroup.ofLinearMap (rotationMap3 θ) (minkowski_rotationMap3 θ)

/-- Space inversion `(t, x, y, z) ↦ (t, -x, -y, -z)`. -/
noncomputable def spaceInversion : lorentzGroup :=
  lorentzGroup.ofLinearMap
    { toFun := fun x => ![x 0, -x 1, -x 2, -x 3]
      map_add' := fun x y => by
        funext μ
        fin_cases μ <;> simp [add_comm]
      map_smul' := fun r x => by
        funext μ
        fin_cases μ <;> simp }
    (fun u v => by simp [minkowski_apply])

/-- The inversion of space and time, `x ↦ -x`. -/
noncomputable def totalInversion : lorentzGroup :=
  lorentzGroup.ofLinearMap (-LinearMap.id) (fun u v => by simp)

theorem lorentzGroup_mul_apply (Λ Λ' : lorentzGroup) (x : FourVector) :
    (Λ * Λ').1 x = Λ.1 (Λ'.1 x) := by
  rw [Subgroup.coe_mul, mul_apply_eq_comp]

theorem rotation1_apply (θ : ℝ) (x : FourVector) : (rotation1 θ).1 x = rotationMap1 θ x :=
  lorentzGroup.ofLinearMap_apply ..

theorem rotation2_apply (θ : ℝ) (x : FourVector) : (rotation2 θ).1 x = rotationMap2 θ x :=
  lorentzGroup.ofLinearMap_apply ..

theorem rotation3_apply (θ : ℝ) (x : FourVector) : (rotation3 θ).1 x = rotationMap3 θ x :=
  lorentzGroup.ofLinearMap_apply ..

/-- The matrix `Λ^μ_ν` of a Lorentz transformation: `(Λx)^μ = Λ^μ_ν x^ν`. -/
noncomputable def lorentzMatrix (Λ : lorentzGroup) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' Λ.1.toLinearMap

theorem lorentzMatrix_apply (Λ : lorentzGroup) (μ ν : Fin 4) :
    lorentzMatrix Λ μ ν = Λ.1 (Pi.single ν 1) μ := by
  rw [lorentzMatrix, LinearMap.toMatrix'_apply, LinearEquiv.coe_toLinearMap]

theorem lorentzMatrix_mulVec (Λ : lorentzGroup) (x : FourVector) :
    lorentzMatrix Λ *ᵥ x = Λ.1 x := by
  rw [lorentzMatrix, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap]

theorem lorentzMatrix_mul (Λ Λ' : lorentzGroup) :
    lorentzMatrix (Λ * Λ') = lorentzMatrix Λ * lorentzMatrix Λ' := by
  rw [lorentzMatrix, lorentzMatrix, lorentzMatrix, ← LinearMap.toMatrix'_comp]
  exact congrArg _ (LinearMap.ext fun _ => rfl)

@[simp]
theorem lorentzMatrix_one : lorentzMatrix 1 = 1 := by
  rw [lorentzMatrix, ← LinearMap.toMatrix'_id]
  exact congrArg _ (LinearMap.ext fun _ => rfl)

private theorem det_fin4 (M : Matrix (Fin 4) (Fin 4) ℝ) (h01 : M 0 1 = 0) (h02 : M 0 2 = 0)
    (h03 : M 0 3 = 0) :
    M.det = M 0 0 * (Matrix.of fun i j : Fin 3 => M i.succ j.succ).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => ?_, add_zero]
  · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    rfl
  · fin_cases j <;> simp [h01, h02, h03]

theorem det_rotation1 (θ : ℝ) : (lorentzMatrix (rotation1 θ)).det = 1 := by
  rw [det_fin4, det_fin_three] <;>
    simp [lorentzMatrix_apply, rotation1, rotationMap1]
  linear_combination sin_sq_add_cos_sq θ

theorem det_rotation2 (θ : ℝ) : (lorentzMatrix (rotation2 θ)).det = 1 := by
  rw [det_fin4, det_fin_three] <;>
    simp [lorentzMatrix_apply, rotation2, rotationMap2]
  linear_combination sin_sq_add_cos_sq θ

theorem det_rotation3 (θ : ℝ) : (lorentzMatrix (rotation3 θ)).det = 1 := by
  rw [det_fin4, det_fin_three] <;>
    simp [lorentzMatrix_apply, rotation3, rotationMap3]
  linear_combination sin_sq_add_cos_sq θ

theorem det_boost (φ : ℝ) : (lorentzMatrix (boost φ)).det = 1 := by
  have h : ∀ ψ, (lorentzMatrix (boost ψ)).det
      = cosh ψ * cosh ψ - sinh ψ * sinh ψ := by
    intro ψ
    rw [det_succ_row_zero]
    simp [Fin.sum_univ_succ, det_fin_three, lorentzMatrix_apply, boost_apply, Fin.succAbove]
    ring
  rw [h, ← pow_two, ← pow_two, cosh_sq_sub_sinh_sq]

theorem det_spaceInversion : (lorentzMatrix spaceInversion).det = -1 := by
  rw [det_fin4, det_fin_three] <;> simp [lorentzMatrix_apply, spaceInversion]

theorem lorentzMatrix_totalInversion : lorentzMatrix totalInversion = -1 := by
  ext μ ν
  rw [lorentzMatrix_apply]
  simp [totalInversion, Matrix.one_apply, Pi.single_apply]

/-- A Lorentz matrix has determinant `±1`. -/
theorem det_lorentzMatrix_sq (Λ : lorentzGroup) : (lorentzMatrix Λ).det ^ 2 = 1 := by
  set η : Matrix (Fin 4) (Fin 4) ℝ := diagonal metricSign with hη
  have h : (lorentzMatrix Λ)ᵀ * η * lorentzMatrix Λ = η := by
    ext μ ν
    have h1 := lorentzGroup.minkowski_apply_apply Λ (Pi.single μ 1) (Pi.single ν 1)
    rw [minkowski_single_right (Pi.single μ 1), minkowski_eq_sum] at h1
    rw [Matrix.mul_apply]
    simp only [hη, mul_diagonal, transpose_apply, lorentzMatrix_apply,
      mul_comm _ (metricSign _)]
    rw [h1, diagonal_apply]
    rcases eq_or_ne μ ν with rfl | hμν
    · simp
    · rw [ite_eq_right hμν, Pi.single_eq_of_ne hμν.symm, mul_zero]
  have hd := congrArg det h
  rw [det_mul, det_mul, det_transpose] at hd
  have h0 : η.det ≠ 0 := by
    rw [hη, det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun μ _ => metricSign_ne_zero μ
  refine mul_right_cancel₀ h0 ?_
  linear_combination hd

/-- `Λ⁰₀ ≠ 0`: a Lorentz transformation either keeps or reverses the direction of time. -/
theorem lorentzMatrix_zero_zero_ne_zero (Λ : lorentzGroup) : lorentzMatrix Λ 0 0 ≠ 0 := by
  intro h0
  rw [lorentzMatrix_apply] at h0
  have h1 := lorentzGroup.minkowski_apply_apply Λ (Pi.single 0 1) (Pi.single 0 1)
  rw [minkowski_apply, minkowski_apply, h0] at h1
  simp at h1
  nlinarith [sq_nonneg (Λ.1 (Pi.single 0 1) 1), sq_nonneg (Λ.1 (Pi.single 0 1) 2),
    sq_nonneg (Λ.1 (Pi.single 0 1) 3)]

/-- Polar coordinates in the plane. -/
private theorem exists_polar (x y : ℝ) :
    ∃ θ, √(x ^ 2 + y ^ 2) * cos θ = x ∧ √(x ^ 2 + y ^ 2) * sin θ = y := by
  set z : ℂ := ⟨x, y⟩ with hz
  have hn : ‖z‖ = √(x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, pow_two, pow_two]
  exact ⟨z.arg, hn ▸ Complex.norm_mul_cos_arg z, hn ▸ Complex.norm_mul_sin_arg z⟩

/-- Spherical coordinates: the rotations `R₃(a) R₂(b)` take the first axis to any direction. -/
private theorem exists_rotation_apply (t x y z : ℝ) :
    ∃ a b, (rotation3 a * rotation2 b).1 ![t, √(x ^ 2 + y ^ 2 + z ^ 2), 0, 0]
      = ![t, x, y, z] := by
  obtain ⟨a, hax, hay⟩ := exists_polar x y
  set ρ := √(x ^ 2 + y ^ 2) with hρ
  have hρ2 : ρ ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨b, hbx, hby⟩ := exists_polar ρ (-z)
  rw [hρ2, neg_sq] at hbx hby
  refine ⟨a, b, ?_⟩
  rw [lorentzGroup_mul_apply, rotation3_apply, rotation2_apply]
  funext μ
  fin_cases μ <;> simp [rotationMap3, rotationMap2]
  · linear_combination cos a * hbx + hax
  · linear_combination sin a * hbx + hay
  · linear_combination -hby

/-- A transformation that fixes a basis vector `e_ν` keeps the component `ν` of every vector. -/
private theorem apply_eq_of_fixes {Λ : lorentzGroup} {ν : Fin 4}
    (h : Λ.1 (Pi.single ν 1) = Pi.single ν 1) (x : FourVector) : Λ.1 x ν = x ν := by
  have h1 := lorentzGroup.minkowski_apply_apply Λ x (Pi.single ν 1)
  rw [h, minkowski_single_right, minkowski_single_right] at h1
  exact mul_left_cancel₀ (metricSign_ne_zero ν) h1

private theorem self_inv_mul_apply {Λ Λ' : lorentzGroup} {x y : FourVector}
    (h : Λ.1 x = Λ'.1 y) : (Λ'⁻¹ * Λ).1 x = y := by
  rw [lorentzGroup_mul_apply, h, ← lorentzGroup_mul_apply, inv_mul_cancel, Subgroup.coe_one,
    FunLike.coe_one_eq_id, id_eq]

/-- The first two rotations and the boost take `e₀` to `Λ e₀`. -/
private theorem exists_boost_apply_time (Λ : lorentzGroup) (htime : 0 < lorentzMatrix Λ 0 0) :
    ∃ a b φ, Λ.1 (Pi.single 0 1) = (rotation3 a * rotation2 b * boost φ).1 (Pi.single 0 1) := by
  set u := Λ.1 (Pi.single 0 1) with hu
  rw [lorentzMatrix_apply, ← hu] at htime
  have huu : u 0 ^ 2 = 1 + (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
    have h1 := lorentzGroup.minkowski_apply_apply Λ (Pi.single 0 1) (Pi.single 0 1)
    rw [← hu, minkowski_apply, minkowski_apply] at h1
    simp at h1
    linear_combination h1
  set r := √(u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) with hr
  have hu0 : √(1 + r ^ 2) = u 0 := by
    rw [hr, Real.sq_sqrt (by positivity), ← huu, Real.sqrt_sq htime.le]
  obtain ⟨a, b, hab⟩ := exists_rotation_apply (u 0) (u 1) (u 2) (u 3)
  refine ⟨a, b, -arsinh r, ?_⟩
  have hb : (boost (-arsinh r)).1 (Pi.single 0 1) = ![u 0, r, 0, 0] := by
    rw [boost_apply]
    funext μ
    fin_cases μ <;> simp [cosh_arsinh, sinh_arsinh, hu0]
  rw [lorentzGroup_mul_apply _ (boost _), hb, hab]
  funext μ
  fin_cases μ <;> simp

/-- If `N` fixes `e₀`, two rotations agree with it on `e₀` and `e₁`. -/
private theorem exists_rotation_agree {N : lorentzGroup}
    (hN0 : N.1 (Pi.single 0 1) = Pi.single 0 1) :
    ∃ c d, N.1 (Pi.single 0 1) = (rotation3 c * rotation2 d).1 (Pi.single 0 1)
      ∧ N.1 (Pi.single 1 1) = (rotation3 c * rotation2 d).1 (Pi.single 1 1) := by
  set v := N.1 (Pi.single 1 1) with hv
  have hv0 : v 0 = 0 := by
    rw [hv, apply_eq_of_fixes hN0, Pi.single_eq_of_ne (by decide)]
  have hvv : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
    have h1 := lorentzGroup.minkowski_apply_apply N (Pi.single 1 1) (Pi.single 1 1)
    rw [← hv, minkowski_apply, minkowski_apply, hv0] at h1
    simp at h1
    linear_combination -h1
  obtain ⟨c, d, hcd⟩ := exists_rotation_apply 0 (v 1) (v 2) (v 3)
  rw [hvv, Real.sqrt_one] at hcd
  refine ⟨c, d, ?_, ?_⟩
  · rw [hN0, lorentzGroup_mul_apply, rotation3_apply, rotation2_apply]
    funext μ
    fin_cases μ <;> simp [rotationMap3, rotationMap2]
  · have he : (Pi.single 1 1 : FourVector) = ![0, 1, 0, 0] := by
      funext μ
      fin_cases μ <;> simp
    rw [he, hcd]
    funext μ
    fin_cases μ <;> simp [hv0]

/-- If `K` fixes `e₀` and `e₁`, a rotation about the first axis agrees with it on `e₀`, `e₁` and
`e₂`. -/
private theorem exists_rotation1_agree {K : lorentzGroup}
    (hK0 : K.1 (Pi.single 0 1) = Pi.single 0 1) (hK1 : K.1 (Pi.single 1 1) = Pi.single 1 1) :
    ∃ e, ∀ μ : Fin 4, μ ≠ 3 → K.1 (Pi.single μ 1) = (rotation1 e).1 (Pi.single μ 1) := by
  set w := K.1 (Pi.single 2 1) with hw
  have hw0 : w 0 = 0 := by
    rw [hw, apply_eq_of_fixes hK0, Pi.single_eq_of_ne (by decide)]
  have hw1 : w 1 = 0 := by
    rw [hw, apply_eq_of_fixes hK1, Pi.single_eq_of_ne (by decide)]
  have hww : w 2 ^ 2 + w 3 ^ 2 = 1 := by
    have h1 := lorentzGroup.minkowski_apply_apply K (Pi.single 2 1) (Pi.single 2 1)
    rw [← hw, minkowski_apply, minkowski_apply, hw0, hw1] at h1
    simp at h1
    linear_combination -h1
  obtain ⟨e, he1, he2⟩ := exists_polar (w 2) (w 3)
  rw [hww, Real.sqrt_one, one_mul] at he1 he2
  have h4 : ∀ ν : Fin 4, ν ≠ 3 → ν = 0 ∨ ν = 1 ∨ ν = 2 := by decide
  refine ⟨e, fun μ hμ => ?_⟩
  rcases h4 μ hμ with rfl | rfl | rfl
  · rw [hK0, rotation1_apply]
    funext ν
    fin_cases ν <;> simp [rotationMap1]
  · rw [hK1, rotation1_apply]
    funext ν
    fin_cases ν <;> simp [rotationMap1]
  · rw [← hw, rotation1_apply]
    funext ν
    fin_cases ν <;> simp [rotationMap1, hw0, hw1, he1, he2]

/-- A Lorentz transformation of determinant one that fixes three of the four axes is the
identity. -/
private theorem eq_one_of_fixes {J : lorentzGroup}
    (hJ : ∀ μ : Fin 4, μ ≠ 3 → J.1 (Pi.single μ 1) = Pi.single μ 1)
    (hdet : (lorentzMatrix J).det = 1) : J = 1 := by
  have e0 := hJ 0 (by decide)
  have e1 := hJ 1 (by decide)
  have e2 := hJ 2 (by decide)
  have z0 : J.1 (Pi.single 3 1) 0 = 0 := by
    rw [apply_eq_of_fixes e0, Pi.single_eq_of_ne (by decide)]
  have z1 : J.1 (Pi.single 3 1) 1 = 0 := by
    rw [apply_eq_of_fixes e1, Pi.single_eq_of_ne (by decide)]
  have z2 : J.1 (Pi.single 3 1) 2 = 0 := by
    rw [apply_eq_of_fixes e2, Pi.single_eq_of_ne (by decide)]
  have h33 : J.1 (Pi.single 3 1) 3 = 1 := by
    rw [det_fin4, det_fin_three] at hdet
    · simpa [lorentzMatrix_apply, e0, e1, e2, z1, z2] using hdet
    all_goals simp [lorentzMatrix_apply, e1, e2, z0]
  refine Subtype.ext (LinearEquiv.toLinearMap_injective
    ((Pi.basisFun ℝ (Fin 4)).ext fun μ => ?_))
  rw [Pi.basisFun_apply]
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, Subgroup.coe_one,
    FunLike.coe_one_eq_id, id_eq]
  by_cases hμ : μ = 3
  · subst hμ
    funext ν
    fin_cases ν
    · simpa using z0
    · simpa using z1
    · simpa using z2
    · simpa using h33
  · exact hJ μ hμ

/-- **Every proper orthochronous Lorentz transformation is a product of rotations and a boost**:
`Λ = R₃(a) R₂(b) B(φ) R₃(c) R₂(d) R₁(e)`. -/
theorem exists_rotation_boost_rotation (Λ : lorentzGroup) (hdet : (lorentzMatrix Λ).det = 1)
    (htime : 0 < lorentzMatrix Λ 0 0) :
    ∃ a b φ c d e, Λ = rotation3 a * rotation2 b * boost φ * rotation3 c * rotation2 d
      * rotation1 e := by
  obtain ⟨a, b, φ, hL⟩ := exists_boost_apply_time Λ htime
  set L := rotation3 a * rotation2 b * boost φ with hLd
  have hN0 : (L⁻¹ * Λ).1 (Pi.single 0 1) = Pi.single 0 1 := self_inv_mul_apply hL
  obtain ⟨c, d, hR0, hR1⟩ := exists_rotation_agree hN0
  set R := rotation3 c * rotation2 d with hRd
  have hK0 : (R⁻¹ * (L⁻¹ * Λ)).1 (Pi.single 0 1) = Pi.single 0 1 := self_inv_mul_apply hR0
  have hK1 : (R⁻¹ * (L⁻¹ * Λ)).1 (Pi.single 1 1) = Pi.single 1 1 := self_inv_mul_apply hR1
  obtain ⟨e, hfix⟩ := exists_rotation1_agree hK0 hK1
  set J := (rotation1 e)⁻¹ * (R⁻¹ * (L⁻¹ * Λ)) with hJ
  have hΛ : Λ = L * R * rotation1 e * J := by
    rw [hJ]
    group
  have hJdet : (lorentzMatrix J).det = 1 := by
    have h := hdet
    rw [hΛ, hLd, hRd] at h
    simpa only [lorentzMatrix_mul, det_mul, det_rotation1, det_rotation2, det_rotation3,
      det_boost, one_mul] using h
  have hJ1 : J = 1 := eq_one_of_fixes (fun μ hμ => self_inv_mul_apply (hfix μ hμ)) hJdet
  refine ⟨a, b, φ, c, d, e, ?_⟩
  rw [hΛ, hJ1, mul_one, hLd, hRd]
  group

end PhysicsMath.Mathematics
