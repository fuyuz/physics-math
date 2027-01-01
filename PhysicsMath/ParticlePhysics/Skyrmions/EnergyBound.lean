module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import PhysicsMath.ClassicalFieldTheory.Solitons.Derrick
public import PhysicsMath.ParticlePhysics.Skyrmions.Energy

/-!
# The bound of Faddeev and Skyrme, and the size of a soliton

Since `‖J ∓ cof J‖² = ‖J‖² + ‖cof J‖² ∓ 6 det J ≥ 0`, the energy obeys `E ≥ 12π² |B|`, with
equality only if `J = ± cof J`. Under `x ↦ x/l` the two terms scale as `E(l) = l E₂ + E₄/l`: a
stationary field has `E₂ = E₄`, and without the term of fourth order there are no solitons
(Derrick).

## Physical assumptions
Those of `Energy.lean`.

## Main results
- `twelve_pi_sq_mul_abs_baryonNumber_le`: the bound `12π² |B| ≤ E`
- `IsPionField.exists_current_eq_cofactor_of_energy_eq`: equality forces `J = ± cof J`, so `J = 0`
  or `±J ∈ SO(3)` at every point
- `skyrmeEnergy_comp_inv_smul`, `quadraticEnergy_eq_quarticEnergy_of_stationary`: `E₂ = E₄`
- `IsPionField.eq_const_of_stationary_quadraticEnergy`: no solitons without the second term
- `two_mul_sqrt_le_skyrmeEnergy_comp_inv_smul`: the best size

## Not covered
The existence of a field of least energy (Esteban 1986); the equations of motion of fields without
symmetry; the pion mass.

## References
- L. D. Faddeev, *Some comments on the many-dimensional solitons*, Lett. Math. Phys. **1**, 289
  (1976)
- G. H. Derrick, *Comments on nonlinear wave equations as models for elementary particles*,
  J. Math. Phys. **5**, 1252 (1964)
- M. J. Esteban, *A direct variational approach to Skyrme's model for meson fields*,
  Commun. Math. Phys. **105**, 571 (1986)
-/

@[expose] public section

open MeasureTheory Matrix Module PhysicsMath.Mathematics PhysicsMath.ClassicalFieldTheory.Solitons
open scoped ContDiff Topology Real

namespace PhysicsMath.ParticlePhysics.Skyrmions

variable {φ : (Fin 3 → ℝ) → Fin 4 → ℝ}

/-! ### The bound of Faddeev and Skyrme -/

/-- **The bound of Faddeev and Skyrme**: `12π² |B| ≤ E` for a field with integrable density. -/
theorem twelve_pi_sq_mul_abs_baryonNumber_le (h : Integrable (skyrmeDensity φ)) :
    12 * π ^ 2 * |baryonNumber φ| ≤ ∫ x, skyrmeDensity φ x := by
  have hb : ‖∫ x, (skyrmeCurrent φ x).det‖ ≤ ∫ x, skyrmeDensity φ x / 6 := by
    refine norm_integral_le_of_norm_le (h.div_const 6) (ae_of_all _ fun x => ?_)
    have := six_mul_abs_det_le (skyrmeCurrent φ x)
    rw [Real.norm_eq_abs, skyrmeDensity, quadraticDensity, quarticDensity]
    linarith
  rw [integral_div, Real.norm_eq_abs] at hb
  have hπ : (0 : ℝ) < π ^ 2 := pow_pos Real.pi_pos 2
  rw [baryonNumber, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π ^ 2))]
  rw [show 12 * π ^ 2 * (1 / (2 * π ^ 2) * |∫ x, (skyrmeCurrent φ x).det|)
    = 6 * |∫ x, (skyrmeCurrent φ x).det| by field_simp; ring]
  linarith

/-- **Equality** `E = 12π² |B|` forces `J = s cof J` with one sign `s = ±1` on all of space: at
every point `J = 0` or `s J` is a rotation. -/
theorem IsPionField.exists_current_eq_cofactor_of_energy_eq (h : IsPionField φ)
    (hi : Integrable (skyrmeDensity φ))
    (he : ∫ x, skyrmeDensity φ x = 12 * π ^ 2 * |baryonNumber φ|) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ x, skyrmeCurrent φ x = s • cofactorMatrix (skyrmeCurrent φ x)
      ∧ (skyrmeCurrent φ x = 0
        ∨ skyrmeCurrent φ x * (skyrmeCurrent φ x)ᵀ = 1 ∧ (skyrmeCurrent φ x).det = s) := by
  have hJ := continuous_skyrmeCurrent h.contDiff
  have hdet : Integrable fun x => (skyrmeCurrent φ x).det := by
    refine (hi.div_const 6).mono' hJ.matrix_det.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have := six_mul_abs_det_le (skyrmeCurrent φ x)
    rw [Real.norm_eq_abs, skyrmeDensity, quadraticDensity, quarticDensity]
    linarith
  obtain ⟨s, hs, hsd⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧
      s * ∫ x, (skyrmeCurrent φ x).det = |∫ x, (skyrmeCurrent φ x).det| := by
    rcases abs_cases (∫ x, (skyrmeCurrent φ x).det) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨1, one_pow 2, by rw [h1, one_mul]⟩
    · exact ⟨-1, neg_one_sq, by rw [h1, neg_one_mul]⟩
  have hsq : ∀ x, matrixSqSum (skyrmeCurrent φ x - s • cofactorMatrix (skyrmeCurrent φ x))
      = skyrmeDensity φ x - 6 * s * (skyrmeCurrent φ x).det := by
    intro x
    rw [matrixSqSum_sub_smul_cofactorMatrix, hs, one_mul, skyrmeDensity, quadraticDensity,
      quarticDensity]
  have hint : Integrable fun x => skyrmeDensity φ x - 6 * s * (skyrmeCurrent φ x).det :=
    hi.sub (hdet.const_mul _)
  have hz : ∫ x, (skyrmeDensity φ x - 6 * s * (skyrmeCurrent φ x).det) = 0 := by
    rw [integral_sub hi (hdet.const_mul _), integral_const_mul, he, baryonNumber, abs_mul,
      abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π ^ 2)), mul_assoc 6 s, hsd]
    field_simp
    ring
  have hc : Continuous fun x => skyrmeDensity φ x - 6 * s * (skyrmeCurrent φ x).det := by
    refine Continuous.sub ?_ (continuous_const.mul hJ.matrix_det)
    unfold skyrmeDensity quadraticDensity quarticDensity matrixSqSum cofactorMatrix
    have hc' : Continuous fun y => (adjugate (skyrmeCurrent φ y))ᵀ :=
      hJ.matrix_adjugate.matrix_transpose
    exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hJ.matrix_elem i j).pow 2).add (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (hc'.matrix_elem i j).pow 2)
  have h0 := (hc.ae_eq_iff_eq volume continuous_zero).1 ((integral_eq_zero_iff_of_nonneg
    (fun x => (matrixSqSum_nonneg _).trans_eq (hsq x)) hint).1 hz)
  refine ⟨s, hs, fun x => ?_⟩
  have h1 : skyrmeCurrent φ x = s • cofactorMatrix (skyrmeCurrent φ x) :=
    sub_eq_zero.1 (matrixSqSum_eq_zero.1 ((hsq x).trans (congrFun h0 x)))
  exact ⟨h1, eq_zero_or_orthogonal_of_eq_smul_cofactorMatrix hs h1⟩

/-! ### The scaling of the two terms -/

private theorem skyrmeCurrent_comp_smul (c : ℝ) (φ : (Fin 3 → ℝ) → Fin 4 → ℝ)
    (x : Fin 3 → ℝ) :
    skyrmeCurrent (fun y => φ (c • y)) x = c • skyrmeCurrent φ (c • x) := by
  ext i a
  simp only [skyrmeCurrent, frameCoefficients, of_apply, Matrix.smul_apply,
    partialDeriv_comp_smul c i φ, dotProduct_smul]

private theorem matrixSqSum_smul (c : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixSqSum (c • J) = c ^ 2 * matrixSqSum J := by
  simp only [matrixSqSum, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem integral_comp_inv_smul (f : (Fin 3 → ℝ) → ℝ) {l : ℝ} (hl : 0 < l) :
    ∫ x, f (l⁻¹ • x) = l ^ 3 * ∫ x, f x := by
  rw [Measure.integral_comp_smul, finrank_fin_fun, inv_pow, inv_inv,
    abs_of_pos (pow_pos hl 3), smul_eq_mul]

/-- `E₂(U(x/l)) = l E₂(U)`: the term of second order grows with the size. -/
theorem quadraticEnergy_comp_inv_smul {l : ℝ} (hl : 0 < l) (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) :
    quadraticEnergy (fun x => φ (l⁻¹ • x)) = l * quadraticEnergy φ := by
  have h : ∀ x, quadraticDensity (fun y => φ (l⁻¹ • y)) x
      = (l⁻¹) ^ 2 * quadraticDensity φ (l⁻¹ • x) := by
    intro x
    rw [quadraticDensity, skyrmeCurrent_comp_smul, matrixSqSum_smul,
      quadraticDensity]
  unfold quadraticEnergy
  simp only [h]
  rw [integral_const_mul, integral_comp_inv_smul (quadraticDensity φ) hl]
  field_simp

/-- `E₄(U(x/l)) = E₄(U)/l`: the term of fourth order decreases with the size. -/
theorem quarticEnergy_comp_inv_smul {l : ℝ} (hl : 0 < l) (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) :
    quarticEnergy (fun x => φ (l⁻¹ • x)) = quarticEnergy φ / l := by
  have h : ∀ x, quarticDensity (fun y => φ (l⁻¹ • y)) x
      = (l⁻¹) ^ 4 * quarticDensity φ (l⁻¹ • x) := by
    intro x
    have hc : ∀ (c : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ),
        cofactorMatrix (c • J) = c ^ 2 • cofactorMatrix J := by
      intro c J
      rw [cofactorMatrix, cofactorMatrix, adjugate_smul, Fintype.card_fin, transpose_smul]
    rw [quarticDensity, skyrmeCurrent_comp_smul, hc, matrixSqSum_smul,
      quarticDensity, ← pow_mul]
  unfold quarticEnergy
  simp only [h]
  rw [integral_const_mul, integral_comp_inv_smul (quarticDensity φ) hl]
  field_simp

/-- **The energy of `U(x/l)`** is `l E₂ + E₄/l`. -/
theorem skyrmeEnergy_comp_inv_smul {l : ℝ} (hl : 0 < l) (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) :
    skyrmeEnergy (fun x => φ (l⁻¹ • x)) = l * quadraticEnergy φ + quarticEnergy φ / l := by
  rw [skyrmeEnergy, quadraticEnergy_comp_inv_smul hl, quarticEnergy_comp_inv_smul hl]

/-- **The virial theorem**: if the energy of `U(x/l)` is stationary at `l = 1`, then `E₂ = E₄`. -/
theorem quadraticEnergy_eq_quarticEnergy_of_stationary
    (h : HasDerivAt (fun l : ℝ => skyrmeEnergy fun x => φ (l⁻¹ • x)) 0 1) :
    quadraticEnergy φ = quarticEnergy φ := by
  have h' : HasDerivAt (fun l : ℝ => l * quadraticEnergy φ + quarticEnergy φ * l⁻¹) 0 1 := by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with l hl
    rw [skyrmeEnergy_comp_inv_smul hl, div_eq_mul_inv]
  have hd := ((hasDerivAt_id' (1 : ℝ)).mul_const (quadraticEnergy φ)).add
    ((hasDerivAt_inv (one_ne_zero' ℝ)).const_mul (quarticEnergy φ))
  have := h'.unique hd
  norm_num at this
  linarith

/-- **No solitons without the term of fourth order** (Derrick): a pion field with integrable
density for which `E₂(U(x/l))` is stationary at `l = 1` is constant. -/
theorem IsPionField.eq_const_of_stationary_quadraticEnergy (h : IsPionField φ)
    (hi : Integrable (quadraticDensity φ))
    (hs : HasDerivAt (fun l : ℝ => quadraticEnergy fun x => φ (l⁻¹ • x)) 0 1) :
    ∃ c, φ = fun _ => c := by
  have h0 : quadraticEnergy φ = 0 := by
    have h' : HasDerivAt (fun l : ℝ => l * quadraticEnergy φ) 0 1 := by
      refine hs.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with l hl
      rw [quadraticEnergy_comp_inv_smul hl]
    have := h'.unique ((hasDerivAt_id' (1 : ℝ)).mul_const (quadraticEnergy φ))
    rw [one_mul] at this
    exact this.symm
  have hd : gradientDensity φ = quadraticDensity φ := by
    funext x
    rw [h.quadraticDensity_eq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => sq _
  have hg : gradientEnergy φ = 0 := by
    rw [gradientEnergy, hd, ← quadraticEnergy, h0, mul_zero]
  obtain ⟨c, hc, -⟩ := derrick_vacuum (U := fun _ => 0) le_rfl h.contDiff continuous_const
    (fun _ => le_rfl) (hd ▸ hi) (integrable_zero _ _ _) (by
      refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with l hl
      rw [gradientEnergy_comp_smul hl, hg]
      simp [potentialEnergy])
  exact ⟨c, hc⟩

/-- **The best size**: for `E₂, E₄ > 0` the energy of `U(x/l)` is at least `2 √(E₂ E₄)`, with
equality exactly for `l = √(E₄/E₂)`. -/
theorem two_mul_sqrt_le_skyrmeEnergy_comp_inv_smul (h2 : 0 < quadraticEnergy φ)
    (h4 : 0 < quarticEnergy φ) {l : ℝ} (hl : 0 < l) :
    2 * √(quadraticEnergy φ * quarticEnergy φ) ≤ skyrmeEnergy (fun x => φ (l⁻¹ • x))
      ∧ (skyrmeEnergy (fun x => φ (l⁻¹ • x)) = 2 * √(quadraticEnergy φ * quarticEnergy φ)
        ↔ l = √(quarticEnergy φ / quadraticEnergy φ)) := by
  rw [skyrmeEnergy_comp_inv_smul hl]
  set a := quadraticEnergy φ
  set b := quarticEnergy φ
  have hab : √(a * b) ^ 2 = a * b := Real.sq_sqrt (mul_pos h2 h4).le
  have hs : 0 ≤ √(a * b) := Real.sqrt_nonneg _
  have key : l * a + b / l - 2 * √(a * b) = (l * a - √(a * b)) ^ 2 / (l * a) := by
    field_simp
    linear_combination -hab
  refine ⟨sub_nonneg.1 (key ▸ div_nonneg (sq_nonneg _) (mul_pos hl h2).le), ?_⟩
  rw [← sub_eq_zero, key, div_eq_zero_iff, or_iff_left (mul_pos hl h2).ne',
    pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  have hr : √(b / a) * a = √(a * b) := by
    refine (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) h2.le) hs).1 ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg h4.le h2.le), hab]
    field_simp
  rw [← hr, mul_left_inj' h2.ne']

end PhysicsMath.ParticlePhysics.Skyrmions
