module

public import PhysicsMath.Mathematics.SphereThree

/-!
# Second moments of the unit sphere of three-dimensional space

`∫ n_i n_j dn = (4π/3) δ_ij`, from the invariance of the surface measure under reflections and
permutations of the coordinates. Pure mathematics; no physical assumption is used.

## Main results
- `integral_sphereMeasure_mul`: the second moments
- `integral_sphereMeasure_dotProduct_mul`: `∫ (n·u)(n·v) dn = (4π/3) u·v`
- `integral_sphereMeasure_transverse`: `∫ (u·v - (n·u)(n·v)) dn = (8π/3) u·v`
-/

@[expose] public section

open MeasureTheory Real

namespace PhysicsMath.Mathematics

instance : NeZero (sphereMeasure 3) := by
  refine ⟨Measure.measure_univ_ne_zero.1 ?_⟩
  rw [sphereMeasure_three_univ]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem sphereMeasure_three_real_univ : (sphereMeasure 3).real Set.univ = 4 * π := by
  rw [measureReal_def, sphereMeasure_three_univ, ENNReal.toReal_ofReal (by positivity)]

theorem integral_sphereMeasure_comp_isometryMap
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) {F : Space3 → ℝ}
    (hF : Continuous F) :
    ∫ n, F (isometryMap L n) ∂sphereMeasure 3 = ∫ n, F n ∂sphereMeasure 3 := by
  have h := measurePreserving_isometryMap_sphereMeasure L
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]

theorem integrable_sphereMeasure_mul (i j : Fin 3) :
    Integrable (fun n : Space3 => n i * n j) (sphereMeasure 3) := by
  refine Integrable.of_bound
    ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
  have h : radius n = 1 := by rw [radius, radiusSq_eq_dotProduct_self, hn, sqrt_one]
  rw [norm_mul, norm_eq_abs, norm_eq_abs]
  have hle : ∀ k, |n k| ≤ 1 := fun k => h ▸ abs_apply_le_radius n k
  refine (mul_le_mul (hle i) (hle j) (abs_nonneg _) zero_le_one).trans ?_
  rw [mul_one]

theorem integral_sphereMeasure_mul_of_ne {i j : Fin 3} (h : i ≠ j) :
    ∫ n, n i * n j ∂sphereMeasure 3 = 0 := by
  -- reflect the `i`-th coordinate
  set L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun k =>
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ with hL
  have hi : ∀ n : Space3, isometryMap L n i = -n i := fun n => by
    simp [isometryMap, hL]
  have hj : ∀ n : Space3, isometryMap L n j = n j := fun n => by
    simp [isometryMap, hL, h.symm]
  have h1 := integral_sphereMeasure_comp_isometryMap L (F := fun n => n i * n j)
    ((continuous_apply i).mul (continuous_apply j))
  simp only [hi, hj, neg_mul, integral_neg] at h1
  linarith

theorem integral_sphereMeasure_sq_eq (i j : Fin 3) :
    ∫ n, n i * n i ∂sphereMeasure 3 = ∫ n, n j * n j ∂sphereMeasure 3 := by
  set L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j) with hL
  have hi : ∀ n : Space3, isometryMap L n i = n j := fun n => by
    simp [isometryMap, hL, Equiv.piCongrLeft', Equiv.symm_swap]
  have h1 := integral_sphereMeasure_comp_isometryMap L (F := fun n => n i * n i)
    ((continuous_apply i).mul (continuous_apply i))
  simp only [hi] at h1
  exact h1.symm

/-- **Second moments of the unit sphere**: `∫ n_i n_j dn = (4π/3) δ_ij`. -/
theorem integral_sphereMeasure_mul (i j : Fin 3) :
    ∫ n, n i * n j ∂sphereMeasure 3 = if i = j then 4 * π / 3 else 0 := by
  split_ifs with h
  swap
  · exact integral_sphereMeasure_mul_of_ne h
  subst h
  have hsum : ∑ k : Fin 3, ∫ n, n k * n k ∂sphereMeasure 3 = 4 * π := by
    rw [← integral_finsetSum _ fun k _ => integrable_sphereMeasure_mul k k]
    have h1 : ∀ᵐ n ∂sphereMeasure 3, ∑ k : Fin 3, n k * n k = (1 : ℝ) :=
      ae_dotProduct_self_eq_one (d := 3)
    rw [integral_congr_ae h1, integral_const, sphereMeasure_three_real_univ, smul_eq_mul,
      mul_one]
  rw [Fin.sum_univ_three, integral_sphereMeasure_sq_eq 0 i, integral_sphereMeasure_sq_eq 1 i,
    integral_sphereMeasure_sq_eq 2 i] at hsum
  linarith

private theorem dotProduct_mul_dotProduct_eq_sum (n u v : Fin 3 → ℝ) :
    (n ⬝ᵥ u) * (n ⬝ᵥ v) = ∑ i, ∑ j, u i * v j * (n i * n j) := by
  rw [dotProduct, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem integrable_sphereMeasure_dotProduct_mul (u v : Fin 3 → ℝ) :
    Integrable (fun n : Fin 3 → ℝ => (n ⬝ᵥ u) * (n ⬝ᵥ v)) (sphereMeasure 3) := by
  simp only [dotProduct_mul_dotProduct_eq_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_sphereMeasure_mul i j).const_mul _

/-- **Second moments along two vectors**: `∫ (n·u)(n·v) dn = (4π/3) u·v`. -/
theorem integral_sphereMeasure_dotProduct_mul (u v : Fin 3 → ℝ) :
    ∫ n, (n ⬝ᵥ u) * (n ⬝ᵥ v) ∂sphereMeasure 3 = 4 * π / 3 * (u ⬝ᵥ v) := by
  have hi : ∀ i j : Fin 3, Integrable (fun n : Fin 3 → ℝ => u i * v j * (n i * n j))
      (sphereMeasure 3) := fun i j => (integrable_sphereMeasure_mul i j).const_mul _
  simp only [dotProduct_mul_dotProduct_eq_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  simp only [integral_const_mul, integral_sphereMeasure_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The average over directions of the product of the parts of two vectors orthogonal to the
direction: `∫ (u·v - (n·u)(n·v)) dn = (8π/3) u·v`. -/
theorem integral_sphereMeasure_transverse (u v : Space3) :
    ∫ n, (u ⬝ᵥ v - (n ⬝ᵥ u) * (n ⬝ᵥ v)) ∂sphereMeasure 3 = 8 * π / 3 * (u ⬝ᵥ v) := by
  rw [integral_sub (integrable_const _) (integrable_sphereMeasure_dotProduct_mul u v),
    integral_const, sphereMeasure_three_real_univ, integral_sphereMeasure_dotProduct_mul,
    smul_eq_mul]
  ring

end PhysicsMath.Mathematics
