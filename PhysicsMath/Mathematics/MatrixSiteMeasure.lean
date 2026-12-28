module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# The spectral measure of a basis vector for a Hermitian matrix

For a Hermitian matrix `A` with orthonormal eigenvectors `ψ_i` and eigenvalues `E_i`, the measure
`∑_i |ψ_i(x)|² δ_{E_i}` of the basis vector `x`. It is the functional `f ↦ f(A)_xx`, hence does
not depend on the choice of the eigenvectors.

## Main results
- `lintegral_siteMeasure`, `siteMeasure_univ`, `sum_norm_sq_eigenvectorBasis_apply`
- `continuous_sum_sq_mul_eigenvalues`: `A ↦ ∫ f dμ` is continuous for continuous `f`
- `measurable_siteMeasure`: the measure depends measurably on the matrix
- `diagonalized_apply`: the matrix elements of `g(A)` in terms of the eigenvectors
- `im_inverse_sub_apply`: `Im ((A - z)⁻¹)_xx = ∫ Im z / |E - z|² dμ(E)`

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics I*, §VII.2
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex MeasureTheory
open scoped ComplexConjugate ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- The spectral measure `∑_i |ψ_i(x)|² δ_{E_i}` of the basis vector `x`. -/
noncomputable def siteMeasure (hA : A.IsHermitian) (x : n) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (‖hA.eigenvectorBasis i x‖ ^ 2) • Measure.dirac (hA.eigenvalues i)

theorem lintegral_siteMeasure (hA : A.IsHermitian) (x : n) (f : ℝ → ℝ≥0∞) :
    ∫⁻ E, f E ∂siteMeasure hA x
      = ∑ i, ENNReal.ofReal (‖hA.eigenvectorBasis i x‖ ^ 2) * f (hA.eigenvalues i) := by
  simp only [siteMeasure, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul]

/-- `∑_i |ψ_i(x)|² = 1`. -/
theorem sum_norm_sq_eigenvectorBasis_apply (hA : A.IsHermitian) (x : n) :
    ∑ i, ‖hA.eigenvectorBasis i x‖ ^ 2 = 1 := by
  have h := hA.eigenvectorBasis.sum_sq_norm_inner_right (EuclideanSpace.single x (1 : ℂ))
  simpa only [EuclideanSpace.inner_single_right, one_mul, RCLike.norm_conj,
    PiLp.norm_single, norm_one, one_pow] using h

/-- `∑_x |ψ_i(x)|² = 1`. -/
theorem sum_norm_sq_eigenvectorBasis (hA : A.IsHermitian) (i : n) :
    ∑ x, ‖hA.eigenvectorBasis i x‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq, hA.eigenvectorBasis.norm_eq_one, one_pow]

theorem siteMeasure_univ (hA : A.IsHermitian) (x : n) : siteMeasure hA x Set.univ = 1 := by
  rw [← lintegral_one, lintegral_siteMeasure]
  simp only [mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _,
    sum_norm_sq_eigenvectorBasis_apply, ENNReal.ofReal_one]

instance (hA : A.IsHermitian) (x : n) : IsProbabilityMeasure (siteMeasure hA x) :=
  ⟨siteMeasure_univ hA x⟩

/-- The matrix elements of `U diag(g_i) U⋆`, with the eigenvectors as columns of `U`. -/
theorem diagonalized_apply (hA : A.IsHermitian) (g : n → ℂ) (x y : n) :
    ((hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal g
        * star (hA.eigenvectorUnitary : Matrix n n ℂ)) x y
      = ∑ i, hA.eigenvectorBasis i x * g i * conj (hA.eigenvectorBasis i y) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, star_apply, hA.eigenvectorUnitary_apply, hA.eigenvectorUnitary_apply,
    starRingEnd_apply]

theorem cfc_apply_diag (hA : A.IsHermitian) (f : ℝ → ℝ) (x : n) :
    cfc f A x x = ((∑ i, ‖hA.eigenvectorBasis i x‖ ^ 2 * f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, diagonalized_apply,
    ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Function.comp_apply, mul_right_comm, Complex.mul_conj']
  rw [Complex.ofReal_mul, Complex.ofReal_pow]
  simp only [RCLike.ofReal_eq_complex_ofReal]

open scoped Matrix.Norms.L2Operator in
/-- **`∫ f dμ` depends continuously on the matrix**, for continuous `f`. -/
theorem continuous_sum_sq_mul_eigenvalues {X : Type*} [TopologicalSpace X]
    {M : X → Matrix n n ℂ} (hM : Continuous M) (hH : ∀ p, (M p).IsHermitian) {f : ℝ → ℝ}
    (hf : Continuous f) (x : n) :
    Continuous fun p =>
      ∑ i, ‖(hH p).eigenvectorBasis i x‖ ^ 2 * f ((hH p).eigenvalues i) := by
  have hc : Continuous fun p => cfc f (M p) := by
    refine Continuous.cfc
      (s := fun p => Metric.closedBall (0 : ℝ) (‖M p‖ + 1))
      f hM (fun p => isCompact_closedBall _ _) (fun p₀ => ?_) (fun p => hf.continuousOn)
      (fun p => hH p)
    have h : ∀ᶠ p in nhds p₀, ‖M p‖ < ‖M p₀‖ + 1 :=
      hM.norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
    filter_upwards [h] with p hp t ht
    rw [mem_closedBall_zero_iff]
    exact (spectrum.norm_le_norm_of_mem ht).trans hp.le
  have h := (Complex.continuous_re.comp (hc.matrix_elem x x))
  refine h.congr fun p => ?_
  rw [Function.comp_apply, cfc_apply_diag (hH p), ofReal_re]

/-- The spectral measure depends measurably on a matrix that depends continuously on a
parameter. -/
theorem measurable_siteMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {M : X → Matrix n n ℂ} (hM : Continuous M)
    (hH : ∀ p, (M p).IsHermitian) (x : n) : Measurable fun p => siteMeasure (hH p) x := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := {F | IsClosed F})
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_isClosed)) isPiSystem_isClosed
    fun F hF => ?_
  -- the measure of a closed set is a limit of integrals of continuous functions
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδ
  have hδ0 : ∀ k, 0 < δ k := fun k => Nat.one_div_pos_of_nat
  refine measurable_of_tendsto_metrizable
    (f := fun k p => ∫⁻ E, thickenedIndicator (hδ0 k) F E ∂siteMeasure (hH p) x)
    (fun k => ?_) (tendsto_pi_nhds.2 fun p => ?_)
  · set f : ℝ → ℝ := fun E => (thickenedIndicator (hδ0 k) F E : ℝ) with hf
    have hfc : Continuous f :=
      NNReal.continuous_coe.comp (thickenedIndicator (hδ0 k) F).continuous
    have h : (fun p => ∫⁻ E, thickenedIndicator (hδ0 k) F E ∂siteMeasure (hH p) x)
        = fun p => ENNReal.ofReal
          (∑ i, ‖(hH p).eigenvectorBasis i x‖ ^ 2 * f ((hH p).eigenvalues i)) := by
      funext p
      rw [lintegral_siteMeasure, ENNReal.ofReal_sum_of_nonneg
        fun i _ => mul_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      rw [ENNReal.ofReal_coe_nnreal]
    rw [h]
    exact (continuous_sum_sq_mul_eigenvalues hM hH hfc x).measurable.ennreal_ofReal
  · exact tendsto_lintegral_thickenedIndicator_of_isClosed (siteMeasure (hH p) x) hF hδ0
      tendsto_one_div_add_atTop_nhds_zero_nat

/-- `((A - z)⁻¹)_xy = ∑_i ψ_i(x) ψ̄_i(y) / (E_i - z)`. -/
theorem inverse_sub_apply (hA : A.IsHermitian) {z : ℂ} (hz : ∀ i, (hA.eigenvalues i : ℂ) ≠ z)
    (x y : n) :
    (A - z • (1 : Matrix n n ℂ))⁻¹ x y
      = ∑ i, hA.eigenvectorBasis i x * ((hA.eigenvalues i : ℂ) - z)⁻¹
          * conj (hA.eigenvectorBasis i y) := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have h1 : U * star U = 1 := Unitary.coe_mul_star_self _
  have h2 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hA' : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp only [hU, Function.comp_def, Complex.coe_algebraMap]
  have hsub : A - z • (1 : Matrix n n ℂ)
      = U * diagonal (fun i => (hA.eigenvalues i : ℂ) - z) * star U := by
    have hd : diagonal (fun i => (hA.eigenvalues i : ℂ) - z)
        = diagonal (fun i => (hA.eigenvalues i : ℂ)) - z • (1 : Matrix n n ℂ) := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, ← hA', Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, h1]
  have hinv : (A - z • (1 : Matrix n n ℂ))⁻¹
      = U * diagonal (fun i => ((hA.eigenvalues i : ℂ) - z)⁻¹) * star U := by
    refine inv_eq_right_inv ?_
    rw [hsub]
    have h3 : diagonal (fun i => (hA.eigenvalues i : ℂ) - z)
        * diagonal (fun i => ((hA.eigenvalues i : ℂ) - z)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (sub_ne_zero.2 (hz i)))
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, h2, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _), h3,
      Matrix.one_mul, h1]
  rw [hinv, hU, diagonalized_apply]

/-- `Im ((A - z)⁻¹)_xx` is the Poisson integral of the spectral measure. -/
theorem im_inverse_sub_apply (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (x : n) :
    ∫⁻ E, ENNReal.ofReal (z.im / ((E - z.re) ^ 2 + z.im ^ 2)) ∂siteMeasure hA x
      = ENNReal.ofReal ((A - z • (1 : Matrix n n ℂ))⁻¹ x x).im := by
  have hne : ∀ i, (hA.eigenvalues i : ℂ) ≠ z := fun i h => by
    rw [← h, ofReal_im] at hz
    exact lt_irrefl _ hz
  have hpos : ∀ E : ℝ, 0 ≤ z.im / ((E - z.re) ^ 2 + z.im ^ 2) := fun E =>
    div_nonneg hz.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [lintegral_siteMeasure, inverse_sub_apply hA hne, Complex.im_sum]
  simp only [← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hpos _)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have h1 : hA.eigenvectorBasis i x * ((hA.eigenvalues i : ℂ) - z)⁻¹
        * conj (hA.eigenvectorBasis i x)
      = ((‖hA.eigenvectorBasis i x‖ ^ 2 : ℝ) : ℂ) * ((hA.eigenvalues i : ℂ) - z)⁻¹ := by
    rw [mul_right_comm, Complex.mul_conj']
    push_cast
    ring
  rw [h1, im_ofReal_mul, inv_im, normSq_apply, sub_im, sub_re, ofReal_im, ofReal_re, zero_sub,
    neg_neg]
  ring

/-! ### The exponential -/

/-- `(e^{cA})_xy = ∑_i ψ_i(x) e^{c E_i} ψ̄_i(y)`. -/
theorem exp_smul_apply (hA : A.IsHermitian) (c : ℂ) (x y : n) :
    NormedSpace.exp (c • A) x y
      = ∑ i, hA.eigenvectorBasis i x * NormedSpace.exp (c * hA.eigenvalues i)
          * conj (hA.eigenvectorBasis i y) := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have h1 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUu : IsUnit U := (Unitary.toUnits hA.eigenvectorUnitary).isUnit
  have hUinv : U⁻¹ = star U := inv_eq_right_inv h1
  have hcA : c • A = U * diagonal (fun i => c * hA.eigenvalues i) * U⁻¹ := by
    rw [hUinv]
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    have hd : diagonal (fun i => c * hA.eigenvalues i)
        = c • diagonal (RCLike.ofReal ∘ hA.eigenvalues : n → ℂ) := by
      rw [← diagonal_smul]
      simp only [Function.comp_def, Pi.smul_def, smul_eq_mul, Complex.coe_algebraMap]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
  rw [hcA, Matrix.exp_conj U _ hUu, Matrix.exp_diagonal, hUinv, hU, diagonalized_apply]
  rw [Pi.exp_def]

open scoped Matrix.Norms.L2Operator in
/-- The matrix elements of `e^{M p}` are continuous in the parameter `p`. -/
theorem continuous_exp_apply {X : Type*} [TopologicalSpace X] {M : X → Matrix n n ℂ}
    (hM : Continuous M) (x y : n) : Continuous fun p => NormedSpace.exp (M p) x y := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := NormedSpace.exp_continuous
  exact (h.comp hM).matrix_elem x y

end PhysicsMath.Mathematics
