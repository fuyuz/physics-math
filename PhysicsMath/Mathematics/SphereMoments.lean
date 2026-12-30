module

public import PhysicsMath.Mathematics.SphereThree

/-!
# Second moments of the unit sphere of three-dimensional space

`∫ n_i n_j dn = (4π/3) δ_ij`, from the invariance of the surface measure under reflections and
permutations of the coordinates. Pure mathematics; no physical assumption is used.

## Main results
- `integral_sphereMeasure_mul`: the second moments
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

/-- The average over directions of the product of the parts of two vectors orthogonal to the
direction: `∫ (u·v - (n·u)(n·v)) dn = (8π/3) u·v`. -/
theorem integral_sphereMeasure_transverse (u v : Space3) :
    ∫ n, (u ⬝ᵥ v - (n ⬝ᵥ u) * (n ⬝ᵥ v)) ∂sphereMeasure 3 = 8 * π / 3 * (u ⬝ᵥ v) := by
  have h : ∀ n : Space3, (n ⬝ᵥ u) * (n ⬝ᵥ v)
      = ∑ i : Fin 3, ∑ j : Fin 3, u i * v j * (n i * n j) := by
    intro n
    simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ i : Fin 3,
      Integrable (fun n : Space3 => ∑ j : Fin 3, u i * v j * (n i * n j)) (sphereMeasure 3) :=
    fun i => integrable_finsetSum _ fun j _ => (integrable_sphereMeasure_mul i j).const_mul _
  have hs : Integrable (fun n : Space3 => ∑ i : Fin 3, ∑ j : Fin 3, u i * v j * (n i * n j))
      (sphereMeasure 3) := integrable_finsetSum _ fun i _ => hi i
  simp only [h]
  rw [integral_sub (integrable_const _) hs, integral_const, sphereMeasure_three_real_univ,
    integral_finsetSum _ fun i _ => hi i]
  have h2 : ∀ i : Fin 3, ∫ n, ∑ j : Fin 3, u i * v j * (n i * n j) ∂sphereMeasure 3
      = u i * v i * (4 * π / 3) := by
    intro i
    rw [integral_finsetSum _ fun j _ => (integrable_sphereMeasure_mul i j).const_mul _]
    simp only [integral_const_mul, integral_sphereMeasure_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [h2, ← Finset.sum_mul, smul_eq_mul]
  rw [dotProduct]
  ring

end PhysicsMath.Mathematics
