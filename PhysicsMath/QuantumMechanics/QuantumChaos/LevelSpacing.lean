module

public import PhysicsMath.Mathematics.GaussianIsometry
public import PhysicsMath.Mathematics.GaussianLength
public import PhysicsMath.QuantumMechanics.QuantumChaos.GaussianEnsembles
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The spacing of two levels: Wigner's surmise and the repulsion of levels

For the `2 × 2` matrices of the Gaussian ensembles the distance `s = |E₁ - E₀|` of the two
eigenvalues is the length of a Gaussian vector in the plane (with time reversal symmetry) or in
space (without it). In units of its mean it has the density `(π/2) s e^{-πs²/4}`, or
`(32/π²) s² e^{-4s²/π}`: **Wigner's surmise**, exact for two levels. A spacing below `ε` has a
probability of order `ε²`, or `ε³`: the levels repel each other, more strongly without time
reversal symmetry.

## Physical assumptions
That the Hamiltonian of a complicated system behaves like a matrix of a Gaussian ensemble is a
**statistical assumption**, an input (conjectured for quantum systems whose classical motion is
chaotic, not proved). Everything that follows from it is exact.

## Main definitions
- `levelSpacing H`: the distance of the eigenvalues of a Hermitian `2 × 2` matrix
- `wignerOrthogonal`, `wignerUnitary`: the two densities

## Main results
- `levelSpacing_eq_abs_eigenvalues_sub`
- `integral_levelSpacing_orthogonal`, `integral_levelSpacing_unitary`: Wigner's surmise
- `probability_levelSpacing_lt_orthogonal_le`, `probability_levelSpacing_lt_unitary_le`: the
  repulsion of the levels

## Not covered
The spacing of neighbouring levels of large matrices (the surmise is then only a very good
approximation; the exact law needs the sine kernel); the conjecture of Bohigas, Giannoni and
Schmit; the symplectic ensemble.

## References
- E. P. Wigner, *On the Distribution of the Roots of Certain Symmetric Matrices*, Ann. Math.
  **67**, 325 (1958)
- F. J. Dyson, *Statistical Theory of the Energy Levels of Complex Systems. I*, J. Math. Phys.
  **3**, 140 (1962)
- O. Bohigas, M. J. Giannoni, C. Schmit, *Characterization of Chaotic Quantum Spectra and
  Universality of Level Fluctuation Laws*, Phys. Rev. Lett. **52**, 1 (1984) (not covered)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set Real PhysicsMath.Mathematics

namespace PhysicsMath.QuantumMechanics.QuantumChaos

/-- The **level spacing** of a Hermitian `2 × 2` matrix, the square root of the discriminant
`(H₀₀ - H₁₁)² + 4 |H₀₁|²` (`levelSpacing_eq_abs_eigenvalues_sub`). -/
noncomputable def levelSpacing (H : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  √(((H 0 0).re - (H 1 1).re) ^ 2 + 4 * ‖H 0 1‖ ^ 2)

/-- The level spacing is the distance of the two eigenvalues. -/
theorem levelSpacing_eq_abs_eigenvalues_sub {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    levelSpacing H = |hH.eigenvalues 0 - hH.eigenvalues 1| := by
  have h00 : ((H 0 0).re : ℂ) = H 0 0 := hH.coe_re_apply_self 0
  have h11 : ((H 1 1).re : ℂ) = H 1 1 := hH.coe_re_apply_self 1
  have htr : (H 0 0).re + (H 1 1).re = hH.eigenvalues 0 + hH.eigenvalues 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [trace_fin_two, Fin.sum_univ_two] at h
    simpa using congrArg Complex.re h
  have hdet : (H 0 0).re * (H 1 1).re - ‖H 0 1‖ ^ 2
      = hH.eigenvalues 0 * hH.eigenvalues 1 := by
    have h := hH.det_eq_prod_eigenvalues
    have h10 : H 1 0 = starRingEnd ℂ (H 0 1) := (hH.apply 1 0).symm
    rw [det_fin_two, Fin.prod_univ_two, h10, Complex.mul_conj', ← h00, ← h11] at h
    apply Complex.ofReal_injective
    push_cast
    exact h
  rw [levelSpacing, ← sqrt_sq_eq_abs]
  congr 1
  linear_combination ((H 0 0).re + (H 1 1).re + hH.eigenvalues 0 + hH.eigenvalues 1) * htr
    - 4 * hdet

/-- **Wigner's surmise** with time reversal symmetry, `(π/2) s e^{-πs²/4}`. -/
noncomputable def wignerOrthogonal (s : ℝ) : ℝ := π / 2 * s * exp (-(π * s ^ 2) / 4)

/-- **Wigner's surmise** without time reversal symmetry, `(32/π²) s² e^{-4s²/π}`. -/
noncomputable def wignerUnitary (s : ℝ) : ℝ := 32 / π ^ 2 * s ^ 2 * exp (-(4 * s ^ 2) / π)

/-! ### The spacing is the length of a Gaussian vector -/

/-- With time reversal symmetry the spacing is `√2` times the length of a standard Gaussian vector
in the plane. -/
theorem integral_comp_levelSpacing_orthogonal {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ g, f (levelSpacing (gaussianMatrix orthogonalBasis g)) ∂stdGaussianPi (Fin 2 × Fin 2)
      = ∫ r in Ioi (0 : ℝ), r * exp (-r ^ 2 / 2) * f (√2 * r) := by
  set c : ℝ := (√2)⁻¹ with hc
  have hc2 : c * c = 1 / 2 := by
    rw [hc, ← mul_inv, mul_self_sqrt zero_le_two, one_div]
  set A : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
    of fun i k => ![!![c, 0; 0, -c], !![0, c; c, 0]] i k.1 k.2 with hA
  have hAA : A * Aᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;>
      simp [hA, Fin.sum_univ_two, hc2] <;> norm_num
  have h : ∀ g, levelSpacing (gaussianMatrix orthogonalBasis g)
      = √2 * √(∑ i, (A *ᵥ g) i ^ 2) := by
    intro g
    have h4 : √(2 * (Fintype.card (Fin 2) : ℝ)) = 2 := by
      rw [Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
        sqrt_sq zero_le_two]
    rw [levelSpacing, ← sqrt_mul zero_le_two]
    simp only [gaussianMatrix_orthogonalBasis_apply, Complex.ofReal_re, Complex.norm_real,
      norm_eq_abs, sq_abs, h4]
    congr 1
    have e0 : (A *ᵥ g) 0 = c * (g (0, 0) - g (1, 1)) := by
      simp [mulVec, dotProduct, hA, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    have e1 : (A *ᵥ g) 1 = c * (g (0, 1) + g (1, 0)) := by
      simp [mulVec, dotProduct, hA, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    rw [Fin.sum_univ_two, e0, e1]
    linear_combination (-2 * ((g (0, 0) - g (1, 1)) ^ 2 + (g (0, 1) + g (1, 0)) ^ 2)) * hc2
  have hm : ∫ g, f (√2 * √(∑ i, (A *ᵥ g) i ^ 2)) ∂stdGaussianPi (Fin 2 × Fin 2)
      = ∫ y, f (√2 * √(∑ i, y i ^ 2)) ∂stdGaussianPi (Fin 2) := by
    have hmap := map_mulVec_stdGaussianPi hAA
    have hmeas : Measurable fun g : Fin 2 × Fin 2 → ℝ => A *ᵥ g :=
      (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A)).measurable
    rw [← hmap, integral_map hmeas.aemeasurable]
    exact (by fun_prop : Measurable fun y : Fin 2 → ℝ => f (√2 * √(∑ i, y i ^ 2)))
      |>.aestronglyMeasurable
  simp only [h]
  rw [hm, integral_length_two fun r => f (√2 * r)]
  simp only [smul_eq_mul]

/-- Without time reversal symmetry the spacing is the length of a standard Gaussian vector in
space. -/
theorem integral_comp_levelSpacing_unitary {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ g, f (levelSpacing (gaussianMatrix unitaryBasis g))
        ∂stdGaussianPi ((Fin 2 × Fin 2) × Fin 2)
      = ∫ r in Ioi (0 : ℝ), √(2 / π) * r ^ 2 * exp (-r ^ 2 / 2) * f r := by
  set c : ℝ := (√2)⁻¹ with hc
  have hc2 : c * c = 1 / 2 := by
    rw [hc, ← mul_inv, mul_self_sqrt zero_le_two, one_div]
  set A : Matrix (Fin 3) ((Fin 2 × Fin 2) × Fin 2) ℝ :=
    of fun i k => ![![!![c, 0; 0, -c], !![0, 0; 0, 0]], ![!![0, c; c, 0], !![0, 0; 0, 0]],
      ![!![0, 0; 0, 0], !![0, c; -c, 0]]] i k.2 k.1.1 k.1.2 with hA
  have hAA : A * Aᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;>
      simp [hA, Fin.sum_univ_two, hc2] <;> norm_num
  have h : ∀ g, levelSpacing (gaussianMatrix unitaryBasis g)
      = √(∑ i, (A *ᵥ g) i ^ 2) := by
    intro g
    have e0 : (A *ᵥ g) 0 = c * (g ((0, 0), 0) - g ((1, 1), 0)) := by
      simp [mulVec, dotProduct, hA, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    have e1 : (A *ᵥ g) 1 = c * (g ((0, 1), 0) + g ((1, 0), 0)) := by
      simp [mulVec, dotProduct, hA, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    have e2 : (A *ᵥ g) 2 = c * (g ((0, 1), 1) - g ((1, 0), 1)) := by
      simp [mulVec, dotProduct, hA, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    have h2 : √((Fintype.card (Fin 2) : ℝ)) = √2 := by rw [Fintype.card_fin, Nat.cast_ofNat]
    have hd : ∀ a : Fin 2, (gaussianMatrix unitaryBasis g a a).re = c * g ((a, a), 0) := by
      intro a
      rw [gaussianMatrix_unitaryBasis_apply, h2, sub_self, Complex.ofReal_zero, mul_zero,
        add_zero, ← Complex.ofReal_div, Complex.ofReal_re, hc]
      ring
    have ho : ‖gaussianMatrix unitaryBasis g 0 1‖ ^ 2
        = ((g ((0, 1), 0) + g ((1, 0), 0)) ^ 2 + (g ((0, 1), 1) - g ((1, 0), 1)) ^ 2) / 8 := by
      have h8 : (2 * √2) ^ 2 = 8 := by
        rw [mul_pow, sq_sqrt zero_le_two]
        norm_num
      rw [gaussianMatrix_unitaryBasis_apply, h2, norm_div, div_pow, Complex.norm_real,
        norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * √2), h8, mul_comm Complex.I,
        Complex.sq_norm, Complex.normSq_add_mul_I]
    rw [levelSpacing, hd, hd, ho, Fin.sum_univ_three, e0, e1, e2]
    congr 1
    linear_combination (-((g ((0, 1), 0) + g ((1, 0), 0)) ^ 2
      + (g ((0, 1), 1) - g ((1, 0), 1)) ^ 2)) * hc2
  have hmeas : Measurable fun g : (Fin 2 × Fin 2) × Fin 2 → ℝ => A *ᵥ g :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A)).measurable
  have hm : ∫ g, f (√(∑ i, (A *ᵥ g) i ^ 2)) ∂stdGaussianPi ((Fin 2 × Fin 2) × Fin 2)
      = ∫ y, f (√(∑ i, y i ^ 2)) ∂stdGaussianPi (Fin 3) := by
    rw [← map_mulVec_stdGaussianPi hAA, integral_map hmeas.aemeasurable]
    exact (by fun_prop : Measurable fun y : Fin 3 → ℝ => f (√(∑ i, y i ^ 2)))
      |>.aestronglyMeasurable
  simp only [h]
  rw [hm, integral_length_three]
  simp only [smul_eq_mul]

/-! ### The spacing in units of its mean -/

private theorem integral_sq_mul_exp :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * exp (-r ^ 2 / 2) = √(π / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := 1 / 2) two_pos
    (by norm_num) (by norm_num)
  have hG : Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    ring
  have hb : (1 / 2 : ℝ) ^ (-((2 : ℝ) + 1) / 2) = 2 * √2 := by
    rw [one_div, inv_rpow zero_le_two, ← rpow_neg zero_le_two,
      show -(-((2 : ℝ) + 1) / 2) = 1 + 1 / 2 by norm_num, rpow_add two_pos, rpow_one,
      ← sqrt_eq_rpow]
  rw [hG, hb] at h
  have h' : ∫ r in Ioi (0 : ℝ), r ^ 2 * exp (-r ^ 2 / 2)
      = ∫ x in Ioi (0 : ℝ), x ^ (2 : ℝ) * exp (-(1 / 2) * x ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      rw [rpow_two]
      congr 2
      ring
  rw [h', h, sqrt_div pi_pos.le]
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h0 : √2 ≠ 0 := by positivity
  field_simp
  linear_combination h2

private theorem integral_cube_mul_exp :
    ∫ r in Ioi (0 : ℝ), r ^ 3 * exp (-r ^ 2 / 2) = 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := 1 / 2) two_pos
    (by norm_num) (by norm_num)
  have hG : Gamma ((3 + 1) / 2) = 1 := by
    rw [show ((3 : ℝ) + 1) / 2 = (1 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial,
      Nat.factorial_one, Nat.cast_one]
  have hb : (1 / 2 : ℝ) ^ (-((3 : ℝ) + 1) / 2) = 4 := by
    rw [one_div, inv_rpow zero_le_two, ← rpow_neg zero_le_two,
      show -(-((3 : ℝ) + 1) / 2) = 2 by norm_num, rpow_two]
    norm_num
  rw [hG, hb] at h
  have h' : ∫ r in Ioi (0 : ℝ), r ^ 3 * exp (-r ^ 2 / 2)
      = ∫ x in Ioi (0 : ℝ), x ^ (3 : ℝ) * exp (-(1 / 2) * x ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      rw [rpow_two, show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]
      congr 2
      ring
  rw [h', h]
  norm_num

/-- The mean spacing with time reversal symmetry is `√π`. -/
theorem integral_levelSpacing_eq_orthogonal :
    ∫ g, levelSpacing (gaussianMatrix orthogonalBasis g) ∂stdGaussianPi (Fin 2 × Fin 2)
      = √π := by
  have h := integral_comp_levelSpacing_orthogonal (f := fun x => x) measurable_id
  have e : ∀ r : ℝ, r * exp (-r ^ 2 / 2) * (√2 * r) = √2 * (r ^ 2 * exp (-r ^ 2 / 2)) :=
    fun r => by ring
  simp only [e] at h
  rw [h, integral_const_mul, integral_sq_mul_exp, ← sqrt_mul zero_le_two,
    mul_div_cancel₀ π two_ne_zero]

/-- The mean spacing without time reversal symmetry is `√(8/π)`. -/
theorem integral_levelSpacing_eq_unitary :
    ∫ g, levelSpacing (gaussianMatrix unitaryBasis g) ∂stdGaussianPi ((Fin 2 × Fin 2) × Fin 2)
      = √(2 / π) * 2 := by
  have h := integral_comp_levelSpacing_unitary (f := fun x => x) measurable_id
  have e : ∀ r : ℝ, √(2 / π) * r ^ 2 * exp (-r ^ 2 / 2) * r
      = √(2 / π) * (r ^ 3 * exp (-r ^ 2 / 2)) := fun r => by ring
  simp only [e] at h
  rw [h, integral_const_mul, integral_cube_mul_exp]

/-- **Wigner's surmise with time reversal symmetry**: the spacing in units of its mean has the
density `(π/2) s e^{-πs²/4}`. -/
theorem integral_levelSpacing_orthogonal {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ g, f (levelSpacing (gaussianMatrix orthogonalBasis g)
        / ∫ g', levelSpacing (gaussianMatrix orthogonalBasis g')
          ∂stdGaussianPi (Fin 2 × Fin 2)) ∂stdGaussianPi (Fin 2 × Fin 2)
      = ∫ s in Ioi (0 : ℝ), wignerOrthogonal s * f s := by
  set a : ℝ := √(π / 2) with ha
  have ha0 : 0 < a := sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = π / 2 := sq_sqrt (by positivity)
  have hm : √π = √2 * a := by
    rw [ha, ← sqrt_mul zero_le_two, mul_div_cancel₀ π two_ne_zero]
  rw [integral_levelSpacing_eq_orthogonal,
    integral_comp_levelSpacing_orthogonal (f := fun x => f (x / √π)) (by fun_prop)]
  have h := integral_comp_mul_left_Ioi (fun r => r * exp (-r ^ 2 / 2) * f (√2 * r / √π)) 0 ha0
  rw [mul_zero] at h
  have h' := congrArg (fun x => a * x) h
  simp only [smul_eq_mul, mul_inv_cancel_left₀ ha0.ne'] at h'
  rw [← h', ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  have e1 : √2 * (a * s) / √π = s := by
    have h2 : √2 ≠ 0 := by positivity
    rw [hm]
    field_simp
  have e2 : -(a * s) ^ 2 / 2 = -(π * s ^ 2) / 4 := by
    rw [mul_pow, ha2]
    ring
  simp only [wignerOrthogonal, e1, e2]
  rw [← ha2]
  ring

/-- **Wigner's surmise without time reversal symmetry**: the spacing in units of its mean has the
density `(32/π²) s² e^{-4s²/π}`. -/
theorem integral_levelSpacing_unitary {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ g, f (levelSpacing (gaussianMatrix unitaryBasis g)
        / ∫ g', levelSpacing (gaussianMatrix unitaryBasis g')
          ∂stdGaussianPi ((Fin 2 × Fin 2) × Fin 2)) ∂stdGaussianPi ((Fin 2 × Fin 2) × Fin 2)
      = ∫ s in Ioi (0 : ℝ), wignerUnitary s * f s := by
  set a : ℝ := √(2 / π) * 2 with ha
  have ha0 : 0 < a := mul_pos (sqrt_pos.2 (by positivity)) two_pos
  have ha2 : a ^ 2 = 8 / π := by
    rw [ha, mul_pow, sq_sqrt (by positivity)]
    ring
  rw [integral_levelSpacing_eq_unitary,
    integral_comp_levelSpacing_unitary (f := fun x => f (x / a)) (by fun_prop)]
  have h := integral_comp_mul_left_Ioi
    (fun r => √(2 / π) * r ^ 2 * exp (-r ^ 2 / 2) * f (r / a)) 0 ha0
  rw [mul_zero] at h
  have h' := congrArg (fun x => a * x) h
  simp only [smul_eq_mul, mul_inv_cancel_left₀ ha0.ne'] at h'
  rw [← h', ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  have e1 : a * s / a = s := mul_div_cancel_left₀ s ha0.ne'
  have e2 : -(a * s) ^ 2 / 2 = -(4 * s ^ 2) / π := by
    rw [mul_pow, ha2]
    ring
  have e3 : a * (√(2 / π) * (a * s) ^ 2) = 32 / π ^ 2 * s ^ 2 := by
    have h4 : √(2 / π) = a / 2 := by rw [ha]; ring
    have h5 : a * (√(2 / π) * (a * s) ^ 2) = (a ^ 2) ^ 2 / 2 * s ^ 2 := by
      rw [h4]
      ring
    rw [h5, ha2]
    ring
  simp only [wignerUnitary, e1, e2]
  rw [← e3]
  ring

/-! ### The repulsion of the levels -/

private theorem setIntegral_Ioi_mul_indicator (w : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ s in Ioi (0 : ℝ), w s * (Iio ε).indicator 1 s = ∫ s in (0 : ℝ)..ε, w s := by
  have h : ∀ s, w s * (Iio ε).indicator 1 s = (Iio ε).indicator w s := fun s => by
    by_cases hs : s ∈ Iio ε <;> simp [hs]
  simp only [h]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    intervalIntegral.integral_of_le hε, integral_Ioc_eq_integral_Ioo]

private theorem real_setOf_lt_eq_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℝ} (hX : Measurable X) (ε : ℝ) :
    μ.real {ω | X ω < ε} = ∫ ω, (Iio ε).indicator (1 : ℝ → ℝ) (X ω) ∂μ := by
  rw [← integral_indicator_one (measurableSet_lt hX measurable_const)]
  exact integral_congr_ae (.of_forall fun ω => rfl)

private theorem measurable_levelSpacing {κ : Type*} [Fintype κ]
    (M : κ → Matrix (Fin 2) (Fin 2) ℂ) :
    Measurable fun g => levelSpacing (gaussianMatrix M g) := by
  unfold levelSpacing
  simp only [gaussianMatrix_apply]
  fun_prop

/-- The probability of a spacing below `ε` times the mean, with time reversal symmetry:
`1 - e^{-πε²/4}`. -/
theorem probability_levelSpacing_lt_orthogonal {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussianPi (Fin 2 × Fin 2)).real
        {g | levelSpacing (gaussianMatrix orthogonalBasis g)
          / (∫ g', levelSpacing (gaussianMatrix orthogonalBasis g')
            ∂stdGaussianPi (Fin 2 × Fin 2)) < ε}
      = 1 - exp (-(π * ε ^ 2) / 4) := by
  rw [real_setOf_lt_eq_integral _ ((measurable_levelSpacing _).div_const _),
    integral_levelSpacing_orthogonal (measurable_one.indicator measurableSet_Iio),
    setIntegral_Ioi_mul_indicator _ hε]
  have hd : ∀ s : ℝ, HasDerivAt (fun s => -exp (-(π * s ^ 2) / 4)) (wignerOrthogonal s) s := by
    intro s
    have h := ((((hasDerivAt_pow 2 s).const_mul π).neg.div_const 4).exp).neg
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, wignerOrthogonal]
    push_cast
    ring_nf
  have hc : Continuous wignerOrthogonal := by
    unfold wignerOrthogonal
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _)]
  simp
  ring

/-- **The levels repel each other**: with time reversal symmetry a spacing below `ε` times the
mean has a probability of at most `(π/4) ε²`. -/
theorem probability_levelSpacing_lt_orthogonal_le {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussianPi (Fin 2 × Fin 2)).real
        {g | levelSpacing (gaussianMatrix orthogonalBasis g)
          / (∫ g', levelSpacing (gaussianMatrix orthogonalBasis g')
            ∂stdGaussianPi (Fin 2 × Fin 2)) < ε}
      ≤ π / 4 * ε ^ 2 := by
  rw [probability_levelSpacing_lt_orthogonal hε]
  have := add_one_le_exp (-(π * ε ^ 2) / 4)
  linarith

/-- **Without time reversal symmetry the repulsion is stronger**: a spacing below `ε` times the
mean has a probability of at most `(32/(3π²)) ε³`. -/
theorem probability_levelSpacing_lt_unitary_le {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussianPi ((Fin 2 × Fin 2) × Fin 2)).real
        {g | levelSpacing (gaussianMatrix unitaryBasis g)
          / (∫ g', levelSpacing (gaussianMatrix unitaryBasis g')
            ∂stdGaussianPi ((Fin 2 × Fin 2) × Fin 2)) < ε}
      ≤ 32 / (3 * π ^ 2) * ε ^ 3 := by
  rw [real_setOf_lt_eq_integral _ ((measurable_levelSpacing _).div_const _),
    integral_levelSpacing_unitary (measurable_one.indicator measurableSet_Iio),
    setIntegral_Ioi_mul_indicator _ hε]
  have hc : Continuous wignerUnitary := by
    unfold wignerUnitary
    fun_prop
  have hle : ∀ s ∈ Icc 0 ε, wignerUnitary s ≤ 32 / π ^ 2 * s ^ 2 := fun s _ =>
    mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) pi_pos.le))
  refine (intervalIntegral.integral_mono_on hε (hc.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ => 32 / π ^ 2 * s ^ 2).intervalIntegrable _ _)
    hle).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  ring

end PhysicsMath.QuantumMechanics.QuantumChaos
