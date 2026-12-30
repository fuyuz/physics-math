module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Matrix.Normed
public import PhysicsMath.Mathematics.EntrywiseMatrixDerivative
public import PhysicsMath.Mathematics.GaussianIntegrationByParts
public import PhysicsMath.Mathematics.HermitianResolvent
public import PhysicsMath.QuantumMechanics.QuantumChaos.GaussianEnsembles

/-!
# The resolvent of a Gaussian random matrix

The mean and the fluctuations of `g_N = (1/N) tr (z - H)⁻¹`, `Im z ≠ 0`, for the Gaussian
unitary and orthogonal ensembles, for every size `N`. Integration by parts gives

`z E g_N - 1 = E g_N²` (unitary), `z E g_N - 1 = E g_N² + E tr G²/N²` (orthogonal),

exactly. These are the equations of the semicircle up to the fluctuations of `g_N`, which are
estimated in `ResolventVariance`.

## Physical assumptions
That the Hamiltonian of a complicated system behaves like a random matrix of a Gaussian ensemble
is a **statistical assumption**, an input (conjectured for quantum chaotic systems, not proved).
Everything that follows from it is exact.

## Main definitions
- `normalizedResolvent M z g`: `g_N`

## Main results
- `mul_integral_normalizedResolvent_unitary`, `..._orthogonal`

## Not covered
Correlations of `g_N` at different `z` at the order `1/N²`; `Im z → 0` with `N → ∞`.

## References
- L. A. Pastur, *On the spectrum of random matrices*, Theor. Math. Phys. **10**, 67 (1972)
- E. P. Wigner, *On the Distribution of the Roots of Certain Symmetric Matrices*, Ann. Math.
  **67**, 325 (1958)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.QuantumMechanics.QuantumChaos

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {M : κ → Matrix ι ι ℂ} {z : ℂ}

/-- `g_N = (1/N) tr (z - H)⁻¹` for the Gaussian matrix `H = ∑_k g_k M_k`. -/
noncomputable def normalizedResolvent (M : κ → Matrix ι ι ℂ) (z : ℂ) (g : κ → ℝ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * (resolventMatrix z (gaussianMatrix M g)).trace

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private theorem continuous_gaussianMatrix : Continuous (gaussianMatrix M) := by
  unfold gaussianMatrix
  fun_prop

omit [DecidableEq κ] in
theorem continuous_resolventMatrix_gaussianMatrix (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0) :
    Continuous fun g => resolventMatrix z (gaussianMatrix M g) :=
  continuous_resolventMatrix continuous_gaussianMatrix (isHermitian_gaussianMatrix hM) hz

omit [DecidableEq κ] in
theorem continuous_normalizedResolvent (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0) :
    Continuous (normalizedResolvent M z) :=
  continuous_const.mul (continuous_resolventMatrix_gaussianMatrix hM hz).matrix_trace

omit [DecidableEq κ] in
/-- `|g_N| ≤ 1/|Im z|`. -/
theorem norm_normalizedResolvent_le (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0)
    (g : κ → ℝ) : ‖normalizedResolvent M z g‖ ≤ |z.im|⁻¹ := by
  rw [normalizedResolvent, norm_mul, norm_inv, Complex.norm_natCast]
  rcases (Fintype.card ι).eq_zero_or_pos with h | h
  · rw [h]
    simp
  have h' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h
  rw [inv_mul_le_iff₀ h']
  exact norm_trace_resolventMatrix_le (isHermitian_gaussianMatrix hM g) hz

omit [Fintype ι] [DecidableEq ι] in
private theorem gaussianMatrix_update (g : κ → ℝ) (k : κ) (x : ℝ) :
    gaussianMatrix M (Function.update g k x)
      = gaussianMatrix M g + ((x - g k : ℝ) : ℂ) • M k := by
  have h : ∀ j, ((Function.update g k x j : ℝ) : ℂ) • M j
      = (g j : ℂ) • M j + if j = k then ((x - g k : ℝ) : ℂ) • M k else 0 := fun j => by
    rcases eq_or_ne j k with rfl | hj
    · rw [Function.update_self, ite_eq_left rfl, ← add_smul, ← Complex.ofReal_add,
        add_sub_cancel]
    · rw [Function.update_of_ne hj, ite_eq_right hj, add_zero]
  simp only [gaussianMatrix, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- The derivative of an entry of the resolvent with respect to one coefficient. -/
theorem hasDerivAt_resolventMatrix_gaussianMatrix_update
    (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0)
    (g : κ → ℝ) (k : κ) (a b : ι) :
    HasDerivAt
      (fun x => resolventMatrix z (gaussianMatrix M (Function.update g k x)) a b)
      ((resolventMatrix z (gaussianMatrix M g) * M k
        * resolventMatrix z (gaussianMatrix M g)) a b) (g k) := by
  have h := hasDerivAt_resolventMatrix (isHermitian_gaussianMatrix hM g) (hM k) hz 0 a b
  rw [Complex.ofReal_zero, zero_smul, add_zero] at h
  have h' := HasDerivAt.comp_sub_const (g k) (g k) (by rwa [sub_self])
  simpa only [gaussianMatrix_update] using h'

omit [DecidableEq κ] in
open scoped Matrix.Norms.Operator in
/-- `tr G` is a differentiable function of the coefficients. -/
theorem differentiable_trace_resolventMatrix_gaussianMatrix
    (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0) :
    Differentiable ℝ fun g => (resolventMatrix z (gaussianMatrix M g)).trace := by
  have hA : Differentiable ℝ fun g : κ → ℝ => z • 1 - gaussianMatrix M g := by
    unfold gaussianMatrix
    exact (differentiable_const _).sub (Differentiable.fun_sum fun k _ =>
      (Complex.ofRealCLM.differentiable.comp (differentiable_apply k)).smul_const _)
  have hG : Differentiable ℝ fun g => resolventMatrix z (gaussianMatrix M g) := fun g => by
    have hu : IsUnit (z • 1 - gaussianMatrix M g) := (isUnit_iff_isUnit_det _).2
      (det_smul_one_sub_ne_zero (isHermitian_gaussianMatrix hM g) hz).isUnit
    simp only [resolventMatrix, nonsing_inv_eq_ringInverse]
    exact (differentiableAt_inverse hu).comp g (hA g)
  exact (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.differentiable.comp hG

/-- Integration by parts for bounded complex functions. -/
private theorem integral_eval_mul_complex (k : κ) {F F' : (κ → ℝ) → ℂ} (hF : Continuous F)
    (hF' : Continuous F') {C C' : ℝ} (hC : ∀ g, ‖F g‖ ≤ C) (hC' : ∀ g, ‖F' g‖ ≤ C')
    (hd : ∀ g, HasDerivAt (fun x => F (Function.update g k x)) (F' g) (g k)) :
    Integrable (fun g => (g k : ℂ) * F g) (stdGaussianPi κ) ∧
      ∫ g, (g k : ℂ) * F g ∂stdGaussianPi κ = ∫ g, F' g ∂stdGaussianPi κ := by
  have hint : Integrable (fun g => (g k : ℂ) * F g) (stdGaussianPi κ) := by
    have h1 : Integrable (fun g : κ → ℝ => (g k : ℂ)) (stdGaussianPi κ) :=
      ((HasExponentialGrowth.eval k).integrable
        (measurable_pi_apply k).aestronglyMeasurable).ofReal
    exact h1.mul_bdd hF.aestronglyMeasurable (.of_forall hC)
  have hF'i : Integrable F' (stdGaussianPi κ) :=
    Integrable.of_bound hF'.aestronglyMeasurable C' (.of_forall hC')
  refine ⟨hint, ?_⟩
  have key : ∀ L : ℂ →L[ℝ] ℝ,
      L (∫ g, (g k : ℂ) * F g ∂stdGaussianPi κ) = L (∫ g, F' g ∂stdGaussianPi κ) := by
    intro L
    rw [← L.integral_comp_comm hint, ← L.integral_comp_comm hF'i]
    have h : ∀ g : κ → ℝ, L ((g k : ℂ) * F g) = g k * L (F g) := fun g => by
      rw [← Complex.real_smul, map_smul, smul_eq_mul]
    simp only [h]
    have hb : ∀ (G : (κ → ℝ) → ℂ) (D : ℝ), (∀ g, ‖G g‖ ≤ D) →
        HasExponentialGrowth fun g => L (G g) := fun G D hD => by
      refine (HasExponentialGrowth.const (‖L‖ * D)).of_abs_le fun g => ?_
      rw [← Real.norm_eq_abs]
      exact ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hD g) (norm_nonneg _))).trans
        (le_abs_self _)
    exact integral_eval_mul_stdGaussianPi k (L.continuous.comp hF).measurable
      (L.continuous.comp hF').measurable (hb F C hC) (hb F' C' hC')
      fun g => L.hasFDerivAt.comp_hasDerivAt _ (hd g)
  exact Complex.ext (key Complex.reCLM) (key Complex.imCLM)

omit [DecidableEq κ] in
/-- Every trace of products of `M_k` and resolvents is bounded. -/
theorem exists_resolvent_bound (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0)
    (F : Matrix ι ι ℂ → ℂ) (hF : Continuous F) :
    ∃ C, ∀ g, ‖F (resolventMatrix z (gaussianMatrix M g))‖ ≤ C := by
  set R : ℝ := √(Fintype.card ι * (|z.im|⁻¹) ^ 2) with hR
  set K : Set (Matrix ι ι ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 R with hK
  have hKc : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨C, fun g => hC _ fun a _ b _ => ?_⟩
  rw [mem_closedBall_zero_iff]
  exact norm_resolventMatrix_apply_le (isHermitian_gaussianMatrix hM g) hz a b

/-- **Integration by parts**: `z E tr G - N = ∑_k E tr (M_k G M_k G)`. -/
private theorem mul_integral_trace (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0) :
    z * ∫ g, (resolventMatrix z (gaussianMatrix M g)).trace ∂stdGaussianPi κ
        - Fintype.card ι
      = ∫ g, ((∑ k, M k * resolventMatrix z (gaussianMatrix M g) * M k)
          * resolventMatrix z (gaussianMatrix M g)).trace ∂stdGaussianPi κ := by
  set G : (κ → ℝ) → Matrix ι ι ℂ := fun g => resolventMatrix z (gaussianMatrix M g) with hG
  have hGc : Continuous G := continuous_resolventMatrix_gaussianMatrix hM hz
  have htr : Continuous fun g => (G g).trace := hGc.matrix_trace
  have hF : ∀ k, Continuous fun g => (M k * G g).trace := fun k =>
    (continuous_const.matrix_mul hGc).matrix_trace
  have hF' : ∀ k, Continuous fun g => (M k * G g * M k * G g).trace := fun k =>
    (((continuous_const.matrix_mul hGc).matrix_mul continuous_const).matrix_mul
      hGc).matrix_trace
  have hd : ∀ k g, HasDerivAt (fun x => (M k * G (Function.update g k x)).trace)
      (M k * G g * M k * G g).trace (g k) := by
    intro k g
    have hG' : HasDerivAtEntries (fun x => G (Function.update g k x)) (G g * M k * G g) (g k) :=
      hasDerivAt_resolventMatrix_gaussianMatrix_update hM hz g k
    refine ((HasDerivAtEntries.const (M k)).mul hG').trace.congr_deriv ?_
    simp only [Matrix.zero_mul, zero_add, Matrix.mul_assoc]
  have hibp : ∀ k, Integrable (fun g => (g k : ℂ) * (M k * G g).trace) (stdGaussianPi κ) ∧
      ∫ g, (g k : ℂ) * (M k * G g).trace ∂stdGaussianPi κ
        = ∫ g, (M k * G g * M k * G g).trace ∂stdGaussianPi κ := fun k => by
    obtain ⟨C, hC⟩ := exists_resolvent_bound hM hz (fun X => (M k * X).trace)
      (continuous_const.matrix_mul continuous_id).matrix_trace
    obtain ⟨C', hC'⟩ := exists_resolvent_bound hM hz (fun X => (M k * X * M k * X).trace)
      (((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const).matrix_mul continuous_id).matrix_trace
    exact integral_eval_mul_complex k (hF k) (hF' k) hC hC' (hd k)
  have hF'i : ∀ k, Integrable (fun g => (M k * G g * M k * G g).trace) (stdGaussianPi κ) :=
    fun k => by
      obtain ⟨C', hC'⟩ := exists_resolvent_bound hM hz (fun X => (M k * X * M k * X).trace)
        (((continuous_const.matrix_mul continuous_id).matrix_mul
          continuous_const).matrix_mul continuous_id).matrix_trace
      exact Integrable.of_bound (hF' k).aestronglyMeasurable C' (.of_forall hC')
  have htri : Integrable (fun g => (G g).trace) (stdGaussianPi κ) := by
    obtain ⟨C, hC⟩ := exists_resolvent_bound hM hz (fun X => X.trace) continuous_id.matrix_trace
    exact Integrable.of_bound htr.aestronglyMeasurable C (.of_forall hC)
  have hpt : ∀ g, z * (G g).trace - Fintype.card ι = ∑ k, (g k : ℂ) * (M k * G g).trace := by
    intro g
    have h := congrArg Matrix.trace
      (mul_resolventMatrix (isHermitian_gaussianMatrix hM g) hz)
    rw [trace_sub, trace_smul, trace_one, smul_eq_mul] at h
    have hH : gaussianMatrix M g * G g = ∑ k, (g k : ℂ) • (M k * G g) := by
      simp only [gaussianMatrix, Matrix.sum_mul, Matrix.smul_mul]
    refine h.symm.trans ?_
    change (gaussianMatrix M g * G g).trace = _
    simp only [hH, trace_sum, trace_smul, smul_eq_mul]
  have hsum : ∀ g, ((∑ k, M k * G g * M k) * G g).trace
      = ∑ k, (M k * G g * M k * G g).trace := fun g => by
    rw [Matrix.sum_mul, trace_sum]
  change z * ∫ g, (G g).trace ∂stdGaussianPi κ - _
    = ∫ g, ((∑ k, M k * G g * M k) * G g).trace ∂stdGaussianPi κ
  simp only [hsum]
  rw [integral_finsetSum _ fun k _ => hF'i k, sum_congr rfl fun k _ => ((hibp k).2).symm,
    ← integral_finsetSum _ fun k _ => (hibp k).1]
  simp only [← hpt]
  rw [integral_sub (htri.const_mul z) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]

/-- **The self-consistency equation of the unitary ensemble**: `z E g_N - 1 = E g_N²`. -/
theorem mul_integral_normalizedResolvent_unitary [Nonempty ι] (hz : z.im ≠ 0) :
    z * ∫ g, normalizedResolvent unitaryBasis z g ∂stdGaussianPi ((ι × ι) × Fin 2) - 1
      = ∫ g, normalizedResolvent (ι := ι) unitaryBasis z g ^ 2
        ∂stdGaussianPi ((ι × ι) × Fin 2) := by
  have hN : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := mul_integral_trace (M := unitaryBasis (ι := ι)) isHermitian_unitaryBasis hz
  have e : ∀ g : (ι × ι) × Fin 2 → ℝ,
      ((∑ k, unitaryBasis k * resolventMatrix z (gaussianMatrix unitaryBasis g)
          * unitaryBasis k) * resolventMatrix z (gaussianMatrix unitaryBasis g)).trace
        = (Fintype.card ι : ℂ) * normalizedResolvent unitaryBasis z g ^ 2 := fun g => by
    rw [sum_unitaryBasis_mul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      trace_smul, normalizedResolvent]
    simp only [smul_eq_mul]
    field_simp
  simp only [e, integral_const_mul] at h
  simp only [normalizedResolvent, integral_const_mul] at h ⊢
  refine mul_left_cancel₀ hN ?_
  rw [← h]
  field_simp

/-- **The self-consistency equation of the orthogonal ensemble**:
`z E g_N - 1 = E g_N² + E tr G²/N²`. -/
theorem mul_integral_normalizedResolvent_orthogonal [Nonempty ι] (hz : z.im ≠ 0) :
    z * ∫ g, normalizedResolvent orthogonalBasis z g ∂stdGaussianPi (ι × ι) - 1
      = ∫ g, (normalizedResolvent (ι := ι) orthogonalBasis z g ^ 2
          + (resolventMatrix z (gaussianMatrix orthogonalBasis g)
              * resolventMatrix z (gaussianMatrix orthogonalBasis g)).trace
            / (Fintype.card ι : ℂ) ^ 2) ∂stdGaussianPi (ι × ι) := by
  classical
  have hN : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := mul_integral_trace (M := orthogonalBasis (ι := ι)) isHermitian_orthogonalBasis hz
  have hs : ∀ g : ι × ι → ℝ, (gaussianMatrix orthogonalBasis g)ᵀ
      = gaussianMatrix orthogonalBasis g := fun g => by
    ext a b
    rw [transpose_apply, gaussianMatrix_orthogonalBasis_apply,
      gaussianMatrix_orthogonalBasis_apply, add_comm (g (b, a))]
  have e : ∀ g : ι × ι → ℝ,
      ((∑ k, orthogonalBasis k * resolventMatrix z (gaussianMatrix orthogonalBasis g)
          * orthogonalBasis k) * resolventMatrix z (gaussianMatrix orthogonalBasis g)).trace
        = (Fintype.card ι : ℂ) * (normalizedResolvent orthogonalBasis z g ^ 2
          + (resolventMatrix z (gaussianMatrix orthogonalBasis g)
              * resolventMatrix z (gaussianMatrix orthogonalBasis g)).trace
            / (Fintype.card ι : ℂ) ^ 2) := fun g => by
    rw [sum_orthogonalBasis_mul_mul, transpose_resolventMatrix (hs g), Matrix.smul_mul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_add, trace_smul,
      normalizedResolvent]
    simp only [smul_eq_mul]
    field_simp
  simp only [e, integral_const_mul] at h
  simp only [normalizedResolvent, integral_const_mul] at h ⊢
  refine mul_left_cancel₀ hN ?_
  rw [← h]
  field_simp

end PhysicsMath.QuantumMechanics.QuantumChaos
