module

public import PhysicsMath.Mathematics.GaussianPoincare
public import PhysicsMath.Mathematics.HermitianResolvent
public import PhysicsMath.QuantumMechanics.QuantumChaos.GaussianEnsembles

/-!
# The resolvent of a Gaussian random matrix

The mean and the fluctuations of `g_N = (1/N) tr (z - H)⁻¹`, `Im z ≠ 0`, for the Gaussian
unitary and orthogonal ensembles, for every size `N`. Integration by parts gives

`z E g_N - 1 = E g_N²` (unitary), `z E g_N - 1 = E g_N² + E tr G²/N²` (orthogonal),

and Poincaré's inequality gives `E |g_N - E g_N|² ≤ C/(N² |Im z|⁴)`. So `E g_N` satisfies
`m² - z m + 1 = 0`, the equation of the semicircle, up to `O(1/N²)` and `O(1/N)`.

## Physical assumptions
That the Hamiltonian of a complicated system behaves like a random matrix of a Gaussian ensemble
is a **statistical assumption**, an input (conjectured for quantum chaotic systems, not proved).
Everything that follows from it is exact.

## Main definitions
- `normalizedResolvent M z g`: `g_N`

## Main results
- `mul_integral_normalizedResolvent_unitary`, `..._orthogonal`
- `integral_sq_normalizedResolvent_sub_unitary`, `..._orthogonal`: the variance
- `norm_integral_normalizedResolvent_sub_le_unitary`, `..._orthogonal`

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
private theorem continuous_resolvent (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0) :
    Continuous fun g => resolventMatrix z (gaussianMatrix M g) :=
  continuous_resolventMatrix continuous_gaussianMatrix (isHermitian_gaussianMatrix hM) hz

omit [DecidableEq κ] in
theorem continuous_normalizedResolvent (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0) :
    Continuous (normalizedResolvent M z) :=
  continuous_const.mul (continuous_resolvent hM hz).matrix_trace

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
private theorem hasDerivAt_resolvent_update (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0)
    (g : κ → ℝ) (k : κ) (a b : ι) :
    HasDerivAt
      (fun x => resolventMatrix z (gaussianMatrix M (Function.update g k x)) a b)
      ((resolventMatrix z (gaussianMatrix M g) * M k
        * resolventMatrix z (gaussianMatrix M g)) a b) (g k) := by
  have h := hasDerivAt_resolventMatrix (isHermitian_gaussianMatrix hM g) (hM k) hz 0 a b
  rw [Complex.ofReal_zero, zero_smul, add_zero] at h
  have h' := HasDerivAt.comp_sub_const (g k) (g k) (by rwa [sub_self])
  simpa only [gaussianMatrix_update] using h'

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
private theorem exists_bound (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0)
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
  have hGc : Continuous G := continuous_resolvent hM hz
  have htr : Continuous fun g => (G g).trace := hGc.matrix_trace
  have hF : ∀ k, Continuous fun g => (M k * G g).trace := fun k =>
    (continuous_const.matrix_mul hGc).matrix_trace
  have hF' : ∀ k, Continuous fun g => (M k * G g * M k * G g).trace := fun k =>
    (((continuous_const.matrix_mul hGc).matrix_mul continuous_const).matrix_mul
      hGc).matrix_trace
  have hd : ∀ k g, HasDerivAt (fun x => (M k * G (Function.update g k x)).trace)
      (M k * G g * M k * G g).trace (g k) := by
    intro k g
    have e : (M k * G g * M k * G g).trace = (M k * (G g * M k * G g)).trace := by
      simp only [Matrix.mul_assoc]
    rw [e]
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply (M := M k)]
    exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      (hasDerivAt_resolvent_update hM hz g k b a).const_mul _
  have hibp : ∀ k, Integrable (fun g => (g k : ℂ) * (M k * G g).trace) (stdGaussianPi κ) ∧
      ∫ g, (g k : ℂ) * (M k * G g).trace ∂stdGaussianPi κ
        = ∫ g, (M k * G g * M k * G g).trace ∂stdGaussianPi κ := fun k => by
    obtain ⟨C, hC⟩ := exists_bound hM hz (fun X => (M k * X).trace)
      (continuous_const.matrix_mul continuous_id).matrix_trace
    obtain ⟨C', hC'⟩ := exists_bound hM hz (fun X => (M k * X * M k * X).trace)
      (((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const).matrix_mul continuous_id).matrix_trace
    exact integral_eval_mul_complex k (hF k) (hF' k) hC hC' (hd k)
  have hF'i : ∀ k, Integrable (fun g => (M k * G g * M k * G g).trace) (stdGaussianPi κ) :=
    fun k => by
      obtain ⟨C', hC'⟩ := exists_bound hM hz (fun X => (M k * X * M k * X).trace)
        (((continuous_const.matrix_mul continuous_id).matrix_mul
          continuous_const).matrix_mul continuous_id).matrix_trace
      exact Integrable.of_bound (hF' k).aestronglyMeasurable C' (.of_forall hC')
  have htri : Integrable (fun g => (G g).trace) (stdGaussianPi κ) := by
    obtain ⟨C, hC⟩ := exists_bound hM hz (fun X => X.trace) continuous_id.matrix_trace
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

/-! ### The variance -/

omit [DecidableEq ι] [DecidableEq κ] in
/-- `∑_k |tr (M_k X)|²` in terms of the covariances of the entries. -/
private theorem sum_sq_norm_trace (hM : ∀ k, (M k).IsHermitian) (X : Matrix ι ι ℂ) :
    ((∑ k, ‖(M k * X).trace‖ ^ 2 : ℝ) : ℂ)
      = ∑ a, ∑ b, ∑ c, ∑ d, X b a * conj (X d c) * ∑ k, M k a b * M k d c := by
  have h : ∀ k, ((‖(M k * X).trace‖ ^ 2 : ℝ) : ℂ)
      = ∑ a, ∑ b, ∑ c, ∑ d, X b a * conj (X d c) * (M k a b * M k d c) := fun k => by
    have e : (M k * X).trace = ∑ a, ∑ b, M k a b * X b a := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', e, map_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    have hh : conj (M k c d) = M k d c := (hM k).apply d c
    rw [map_mul, hh]
    ring
  rw [Complex.ofReal_sum]
  simp only [h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_comm

private theorem sum_sq_norm_trace_unitary (X : Matrix ι ι ℂ) :
    ∑ k, ‖(unitaryBasis k * X).trace‖ ^ 2
      = (∑ a, ∑ b, ‖X a b‖ ^ 2) / Fintype.card ι := by
  refine Complex.ofReal_injective ?_
  have h : ∀ a b c d : ι, ∑ k, unitaryBasis k a b * unitaryBasis k d c
      = (if a = c ∧ b = d then 1 else 0) / (Fintype.card ι : ℂ) := fun a b c d => by
    rw [← integral_apply_mul_apply, integral_apply_mul_apply_unitary]
  rw [sum_sq_norm_trace isHermitian_unitaryBasis]
  simp only [h, ite_and, mul_div_assoc', mul_ite, mul_one, mul_zero, ite_div, zero_div,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  push_cast
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_div]
  exact sum_congr rfl fun a _ => by rw [Complex.mul_conj']

private theorem sum_sq_norm_trace_orthogonal {X : Matrix ι ι ℂ} (hX : Xᵀ = X) :
    ∑ k, ‖(orthogonalBasis k * X).trace‖ ^ 2
      = 2 * (∑ a, ∑ b, ‖X a b‖ ^ 2) / Fintype.card ι := by
  refine Complex.ofReal_injective ?_
  have h : ∀ a b c d : ι, ∑ k, orthogonalBasis k a b * orthogonalBasis k d c
      = (if a = c ∧ b = d then 1 else 0) / (Fintype.card ι : ℂ)
        + (if a = d ∧ b = c then 1 else 0) / (Fintype.card ι : ℂ) := fun a b c d => by
    rw [← integral_apply_mul_apply, integral_apply_mul_apply_orthogonal, add_div]
  have hs : ∀ a b : ι, X a b = X b a := fun a b => by
    conv_lhs => rw [← hX]
    rfl
  rw [sum_sq_norm_trace isHermitian_orthogonalBasis]
  simp only [h, mul_add, sum_add_distrib, ite_and, mul_div_assoc', mul_ite, mul_one, mul_zero,
    ite_div, zero_div, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  push_cast
  rw [two_mul, add_div]
  congr 1
  · rw [sum_comm, sum_div]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun a _ => by rw [Complex.mul_conj']
  · rw [sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun b _ => by rw [hs a b, Complex.mul_conj']

/-- Poincaré's inequality for the real part of `c g_N`. -/
private theorem variance_re_le (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0) {c : ℂ}
    (hc : ‖c‖ ≤ 1) {L : ℝ}
    (hL : ∀ g, ∑ k, ‖(M k * (resolventMatrix z (gaussianMatrix M g)
      * resolventMatrix z (gaussianMatrix M g))).trace‖ ^ 2 ≤ L) :
    ∫ g, (c * normalizedResolvent M z g).re ^ 2 ∂stdGaussianPi κ
        - (∫ g, (c * normalizedResolvent M z g).re ∂stdGaussianPi κ) ^ 2
      ≤ L / (Fintype.card ι : ℝ) ^ 2 := by
  set N : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hN
  set G : (κ → ℝ) → Matrix ι ι ℂ := fun g => resolventMatrix z (gaussianMatrix M g) with hG
  have hGc : Continuous G := continuous_resolvent hM hz
  set c' : ℂ := c * (Fintype.card ι : ℂ)⁻¹ with hc'
  set F : (κ → ℝ) → ℝ := fun g => (c' * (G g).trace).re with hF
  have hFe : ∀ g, (c * normalizedResolvent M z g).re = F g := fun g => by
    simp only [hF, hc', normalizedResolvent, mul_assoc, hG]
  set D : κ → (κ → ℝ) → ℝ := fun k g => (c' * (G g * M k * G g).trace).re with hD
  set D2 : κ → (κ → ℝ) → ℝ := fun k g =>
    (c' * ((G g * M k * G g * M k * G g).trace + (G g * M k * G g * M k * G g).trace)).re
    with hD2
  have hdG : ∀ g k a b, HasDerivAt (fun x => G (Function.update g k x) a b)
      ((G g * M k * G g) a b) (g k) := fun g k a b => hasDerivAt_resolvent_update hM hz g k a b
  have hre : ∀ {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}, HasDerivAt f f' t →
      HasDerivAt (fun x => (c' * f x).re) (c' * f').re t := fun h =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (h.const_mul c')
  have hdF : ∀ g k, HasDerivAt (fun x => F (Function.update g k x)) (D k g) (g k) := by
    intro g k
    refine hre ?_
    simp only [Matrix.trace, diag_apply]
    exact HasDerivAt.fun_sum fun a _ => hdG g k a a
  have hdD : ∀ k g, HasDerivAt (fun x => D k (Function.update g k x)) (D2 k g) (g k) := by
    intro k g
    refine hre ?_
    have htr : ∀ X Y : Matrix ι ι ℂ, (X * M k * Y).trace
        = ∑ a, ∑ b, (∑ e, X a e * M k e b) * Y b a := fun X Y => by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    have h : HasDerivAt
        (fun x => ∑ a, ∑ b, (∑ e, G (Function.update g k x) a e * M k e b)
          * G (Function.update g k x) b a)
        (∑ a, ∑ b, ((∑ e, (G g * M k * G g) a e * M k e b) * G g b a
          + (∑ e, G g a e * M k e b) * (G g * M k * G g) b a)) (g k) := by
      refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
      have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun e (_ : e ∈ Finset.univ) =>
        (hdG g k a e).mul_const (M k e b)
      simpa only [Function.update_eq_self] using h1.fun_mul (hdG g k b a)
    have e1 : (G g * M k * G g * M k * G g).trace
        = ∑ a, ∑ b, (∑ e, (G g * M k * G g) a e * M k e b) * G g b a := htr _ _
    have e2 : (G g * M k * G g * M k * G g).trace
        = ∑ a, ∑ b, (∑ e, G g a e * M k e b) * (G g * M k * G g) b a := by
      rw [← htr]
      simp only [Matrix.mul_assoc]
    have e : (∑ a, ∑ b, ((∑ e, (G g * M k * G g) a e * M k e b) * G g b a
          + (∑ e, G g a e * M k e b) * (G g * M k * G g) b a))
        = (G g * M k * G g * M k * G g).trace + (G g * M k * G g * M k * G g).trace := by
      simp only [sum_add_distrib]
      exact congrArg₂ (· + ·) e1.symm e2.symm
    rw [e] at h
    simpa only [htr] using h
  have hdiff : Differentiable ℝ F := by
    have hA : ∀ a b, Differentiable ℝ fun g : κ → ℝ => (z • 1 - gaussianMatrix M g) a b := by
      intro a b
      simp only [Matrix.sub_apply, gaussianMatrix_apply]
      exact (differentiable_const _).sub (Differentiable.fun_sum fun k _ =>
        (Complex.ofRealCLM.differentiable.comp (differentiable_apply k)).mul_const _)
    have hdet : ∀ A : (κ → ℝ) → Matrix ι ι ℂ, (∀ a b, Differentiable ℝ fun g => A g a b) →
        Differentiable ℝ fun g => (A g).det := fun A hA => by
      simp only [det_apply']
      have hp : ∀ (σ : Equiv.Perm ι) (s : Finset ι),
          Differentiable ℝ fun g => ∏ i ∈ s, A g (σ i) i := fun σ s => by
        induction s using Finset.induction_on with
        | empty => simpa only [prod_empty] using differentiable_const _
        | insert i s hi ih =>
          simp only [prod_insert hi]
          exact (hA _ _).mul ih
      exact Differentiable.fun_sum fun σ _ => (hp σ _).const_mul _
    have hGd : ∀ a, Differentiable ℝ fun g => G g a a := fun a => by
      have e : (fun g => G g a a) = fun g => ((z • 1 - gaussianMatrix M g).det)⁻¹
          * (z • 1 - gaussianMatrix M g).adjugate a a := by
        funext g
        simp only [hG, resolventMatrix, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
          smul_eq_mul]
      rw [e]
      refine ((hdet _ hA).fun_inv fun g =>
        det_smul_one_sub_ne_zero (isHermitian_gaussianMatrix hM g) hz).mul ?_
      simp only [adjugate_apply]
      refine hdet _ fun i j => ?_
      simp only [updateRow_apply]
      split_ifs
      · exact differentiable_const _
      · exact hA i j
    have htr : Differentiable ℝ fun g => (G g).trace :=
      Differentiable.fun_sum fun a _ => hGd a
    exact Complex.reCLM.differentiable.comp (htr.const_mul c')
  have hfd : ∀ g, HasFDerivAt F (∑ j, D j g • ContinuousLinearMap.proj (R := ℝ) j) g := by
    intro g
    have h := (hdiff g).hasFDerivAt
    have e : fderiv ℝ F g = ∑ j, D j g • ContinuousLinearMap.proj (R := ℝ) j := by
      refine ContinuousLinearMap.coe_inj.1 (LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_)
      have h1 : HasDerivAt (fun x => F (Function.update g k x))
          (fderiv ℝ F g (Pi.single k 1)) (g k) := by
        have h2 : HasFDerivAt F (fderiv ℝ F g) (Function.update g k (g k)) := by
          rwa [Function.update_eq_self]
        exact h2.comp_hasDerivAt (g k) (hasDerivAt_update g k (g k))
      simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
        LinearMap.coe_single, _root_.sum_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        sum_ite_eq', mem_univ, ite_true]
      exact h1.unique (hdF g k)
    rwa [e] at h
  have hDc : ∀ k, Continuous (D k) := fun k =>
    Complex.continuous_re.comp (continuous_const.mul
      ((hGc.matrix_mul continuous_const).matrix_mul hGc).matrix_trace)
  have hD2c : ∀ k, Continuous (D2 k) := fun k => by
    have h : Continuous fun g => (G g * M k * G g * M k * G g).trace :=
      ((((hGc.matrix_mul continuous_const).matrix_mul hGc).matrix_mul
        continuous_const).matrix_mul hGc).matrix_trace
    exact Complex.continuous_re.comp (continuous_const.mul (h.add h))
  have hbound : ∀ (Φ : Matrix ι ι ℂ → ℝ), Continuous Φ →
      HasExponentialGrowth fun g => Φ (G g) := fun Φ hΦ => by
    obtain ⟨C, hC⟩ := exists_bound hM hz (fun X => (Φ X : ℂ))
      (Complex.continuous_ofReal.comp hΦ)
    refine (HasExponentialGrowth.const C).of_abs_le fun g => ?_
    have h := hC g
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (le_abs_self _)
  have hFg : HasExponentialGrowth F :=
    hbound (fun X => (c' * X.trace).re)
      (Complex.continuous_re.comp (continuous_const.mul continuous_id.matrix_trace))
  have hD2g : ∀ k, HasExponentialGrowth (D2 k) := fun k => by
    have h : Continuous fun X : Matrix ι ι ℂ => (X * M k * X * M k * X).trace :=
      ((((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id).matrix_mul
        continuous_const).matrix_mul continuous_id).matrix_trace
    exact hbound (fun X => (c' * ((X * M k * X * M k * X).trace
      + (X * M k * X * M k * X).trace)).re)
      (Complex.continuous_re.comp (continuous_const.mul (h.add h)))
  have hsq : ∀ g, ∑ k, D k g ^ 2 ≤ L / N ^ 2 := fun g => by
    have h : ∀ k, D k g ^ 2 ≤ ‖(M k * (G g * G g)).trace‖ ^ 2 / N ^ 2 := fun k => by
      have e : (G g * M k * G g).trace = (M k * (G g * G g)).trace := by
        rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
      have h1 : |D k g| ≤ ‖(M k * (G g * G g)).trace‖ / N := by
        simp only [hD, e]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, hc', norm_mul, norm_inv, Complex.norm_natCast, ← hN, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (inv_nonneg.2 (Nat.cast_nonneg _)) hc) (norm_nonneg _)
      rw [← sq_abs, ← div_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine (sum_le_sum fun k _ => h k).trans ?_
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (hL g) (sq_nonneg _)
  simp only [hFe]
  exact variance_le_of_sum_sq_deriv_le hfd hdD (fun k => (hDc k).measurable)
    (fun k => (hD2c k).measurable) hFg hD2g hsq

/-- `E |g_N - E g_N|² ≤ 2 L/N²` from a bound `L` for `∑_k |tr (M_k G²)|²`. -/
private theorem integral_sq_normalizedResolvent_sub_le (hM : ∀ k, (M k).IsHermitian)
    (hz : z.im ≠ 0) {L : ℝ}
    (hL : ∀ g, ∑ k, ‖(M k * (resolventMatrix z (gaussianMatrix M g)
      * resolventMatrix z (gaussianMatrix M g))).trace‖ ^ 2 ≤ L) :
    ∫ g, ‖normalizedResolvent M z g
        - ∫ h, normalizedResolvent M z h ∂stdGaussianPi κ‖ ^ 2 ∂stdGaussianPi κ
      ≤ 2 * L / (Fintype.card ι : ℝ) ^ 2 := by
  set f := normalizedResolvent M z with hf
  set s := ∫ h, f h ∂stdGaussianPi κ with hs
  have hfc : Continuous f := continuous_normalizedResolvent hM hz
  have hfi : Integrable f (stdGaussianPi κ) := Integrable.of_bound hfc.aestronglyMeasurable _
    (.of_forall (norm_normalizedResolvent_le hM hz))
  have key : ∀ (c : ℂ), ‖c‖ ≤ 1 →
      Integrable (fun g => ((c * f g).re - (c * s).re) ^ 2) (stdGaussianPi κ) ∧
      ∫ g, ((c * f g).re - (c * s).re) ^ 2 ∂stdGaussianPi κ
        ≤ L / (Fintype.card ι : ℝ) ^ 2 := by
    intro c hc
    set u : (κ → ℝ) → ℝ := fun g => (c * f g).re with hu
    have huc : Continuous u := Complex.continuous_re.comp (continuous_const.mul hfc)
    have hub : ∀ g, ‖u g‖ ≤ |z.im|⁻¹ := fun g => by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
        (norm_normalizedResolvent_le hM hz g)
    have hui : Integrable u (stdGaussianPi κ) :=
      Integrable.of_bound huc.aestronglyMeasurable _ (.of_forall hub)
    have hu2 : Integrable (fun g => u g ^ 2) (stdGaussianPi κ) :=
      Integrable.of_bound (huc.pow 2).aestronglyMeasurable ((|z.im|⁻¹) ^ 2)
        (.of_forall fun g => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hub g) 2)
    have hmean : (c * s).re = ∫ g, u g ∂stdGaussianPi κ := by
      rw [hs, ← integral_const_mul]
      exact (integral_re (hfi.const_mul c)).symm
    set a := (c * s).re with ha
    have e : ∀ g, (u g - a) ^ 2 = u g ^ 2 - 2 * a * u g + a ^ 2 := fun g => by ring
    have h1 : Integrable (fun g => u g ^ 2 - 2 * a * u g) (stdGaussianPi κ) :=
      hu2.sub (hui.const_mul _)
    refine ⟨(h1.add (integrable_const (a ^ 2))).congr (.of_forall fun g => (e g).symm), ?_⟩
    have hv := variance_re_le hM hz hc hL
    rw [← hf] at hv
    change ∫ g, (u g - a) ^ 2 ∂stdGaussianPi κ ≤ _
    simp only [e]
    rw [integral_add h1 (integrable_const _), integral_sub hu2 (hui.const_mul _),
      integral_const_mul, ← hmean, integral_const, probReal_univ, one_smul]
    rw [← hmean] at hv
    change ∫ g, u g ^ 2 ∂stdGaussianPi κ - a ^ 2 ≤ _ at hv
    linarith
  obtain ⟨hi1, h1⟩ := key 1 norm_one.le
  obtain ⟨hi2, h2⟩ := key (-Complex.I) (by rw [norm_neg, Complex.norm_I])
  have e : ∀ g, ‖f g - s‖ ^ 2 = ((1 * f g).re - (1 * s).re) ^ 2
      + ((-Complex.I * f g).re - (-Complex.I * s).re) ^ 2 := fun g => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [one_mul, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, Complex.sub_re,
      Complex.sub_im]
    ring
  simp only [e]
  rw [integral_add hi1 hi2, mul_div_assoc, two_mul]
  exact add_le_add h1 h2

/-- **The fluctuations in the unitary ensemble**: `E |g_N - E g_N|² ≤ 2/(N² |Im z|⁴)`. -/
theorem integral_sq_normalizedResolvent_sub_unitary [Nonempty ι] (hz : z.im ≠ 0) :
    ∫ g, ‖normalizedResolvent (ι := ι) unitaryBasis z g
        - ∫ h, normalizedResolvent unitaryBasis z h ∂stdGaussianPi ((ι × ι) × Fin 2)‖ ^ 2
          ∂stdGaussianPi ((ι × ι) × Fin 2)
      ≤ 2 * (|z.im|⁻¹) ^ 4 / (Fintype.card ι : ℝ) ^ 2 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine integral_sq_normalizedResolvent_sub_le isHermitian_unitaryBasis hz fun g => ?_
  rw [sum_sq_norm_trace_unitary]
  refine (div_le_div_of_nonneg_right (sum_sq_norm_resolventMatrix_sq_le
    (isHermitian_gaussianMatrix isHermitian_unitaryBasis g) hz) (Nat.cast_nonneg _)).trans_eq ?_
  field_simp

/-- **The fluctuations in the orthogonal ensemble**: `E |g_N - E g_N|² ≤ 4/(N² |Im z|⁴)`. -/
theorem integral_sq_normalizedResolvent_sub_orthogonal [Nonempty ι] (hz : z.im ≠ 0) :
    ∫ g, ‖normalizedResolvent (ι := ι) orthogonalBasis z g
        - ∫ h, normalizedResolvent orthogonalBasis z h ∂stdGaussianPi (ι × ι)‖ ^ 2
          ∂stdGaussianPi (ι × ι)
      ≤ 4 * (|z.im|⁻¹) ^ 4 / (Fintype.card ι : ℝ) ^ 2 := by
  classical
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : 4 * (|z.im|⁻¹) ^ 4 / (Fintype.card ι : ℝ) ^ 2
      = 2 * (2 * (|z.im|⁻¹) ^ 4) / (Fintype.card ι : ℝ) ^ 2 := by ring
  rw [e]
  refine integral_sq_normalizedResolvent_sub_le isHermitian_orthogonalBasis hz fun g => ?_
  have hs : (gaussianMatrix orthogonalBasis g)ᵀ = gaussianMatrix (ι := ι) orthogonalBasis g := by
    ext a b
    rw [transpose_apply, gaussianMatrix_orthogonalBasis_apply,
      gaussianMatrix_orthogonalBasis_apply, add_comm (g (b, a))]
  rw [sum_sq_norm_trace_orthogonal (by rw [transpose_mul, transpose_resolventMatrix hs])]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_sq_norm_resolventMatrix_sq_le
      (isHermitian_gaussianMatrix isHermitian_orthogonalBasis g) hz) two_pos.le)
    (Nat.cast_nonneg _)).trans_eq ?_
  field_simp

/-! ### The mean -/

omit [DecidableEq κ] in
/-- From `z E g - 1 - (E g)² = δ` to the distance of `E g` from `m`. -/
private theorem norm_sub_le_of_self_consistent (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0)
    {m : ℂ} (hm : m ^ 2 - z * m + 1 = 0) (him : m.im * z.im < 0) {B : ℝ}
    (hB : ‖z * ∫ g, normalizedResolvent M z g ∂stdGaussianPi κ - 1
      - (∫ g, normalizedResolvent M z g ∂stdGaussianPi κ) ^ 2‖ ≤ B) :
    ‖∫ g, normalizedResolvent M z g ∂stdGaussianPi κ - m‖ ≤ B * |z.im|⁻¹ := by
  set f := normalizedResolvent M z with hf
  set s := ∫ h, f h ∂stdGaussianPi κ with hs
  have hfi : Integrable f (stdGaussianPi κ) := Integrable.of_bound
    (continuous_normalizedResolvent hM hz).aestronglyMeasurable _
    (.of_forall (norm_normalizedResolvent_le hM hz))
  have hsim : z.im * s.im ≤ 0 := by
    have h : s.im = ∫ g, (f g).im ∂stdGaussianPi κ := (integral_im hfi).symm
    rw [h, ← integral_const_mul]
    refine integral_nonpos fun g => ?_
    have h1 := im_mul_im_trace_resolventMatrix_nonpos (isHermitian_gaussianMatrix hM g) hz
    have h2 : (f g).im = (Fintype.card ι : ℝ)⁻¹
        * (resolventMatrix z (gaussianMatrix M g)).trace.im := by
      rw [hf, normalizedResolvent, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        Complex.im_ofReal_mul]
    change z.im * (f g).im ≤ 0
    rw [h2, mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Nat.cast_nonneg _)) h1
  have hfar : |z.im| ≤ ‖z - s - m‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, Complex.sub_im]
    rcases lt_or_gt_of_ne hz with h | h
    · have h1 : 0 ≤ s.im := by
        by_contra hc
        exact absurd hsim (not_le.2 (mul_pos_of_neg_of_neg h (not_le.1 hc)))
      have h2 : 0 < m.im := by
        by_contra hc
        exact absurd him (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hc) h.le))
      rw [abs_of_neg h, abs_of_neg (by linarith)]
      linarith
    · have h1 : s.im ≤ 0 := by
        by_contra hc
        exact absurd hsim (not_le.2 (mul_pos h (not_le.1 hc)))
      have h2 : m.im < 0 := by
        by_contra hc
        exact absurd him (not_lt.2 (mul_nonneg (not_lt.1 hc) h.le))
      rw [abs_of_pos h, abs_of_pos (by linarith)]
      linarith
  have hprod : (s - m) * (z - s - m) = z * s - 1 - s ^ 2 := by linear_combination hm
  have h := congrArg norm hprod
  rw [norm_mul] at h
  have hy : 0 < |z.im| := abs_pos.2 hz
  rw [← div_eq_mul_inv, le_div_iff₀ hy]
  exact (mul_le_mul_of_nonneg_left hfar (norm_nonneg _)).trans (h.le.trans hB)

omit [DecidableEq κ] in
/-- `‖E g² - (E g)²‖ ≤ E ‖g - E g‖²`. -/
private theorem norm_integral_sq_sub_sq_le (hM : ∀ k, (M k).IsHermitian) (hz : z.im ≠ 0) :
    ‖∫ g, normalizedResolvent M z g ^ 2 ∂stdGaussianPi κ
        - (∫ g, normalizedResolvent M z g ∂stdGaussianPi κ) ^ 2‖
      ≤ ∫ g, ‖normalizedResolvent M z g
        - ∫ h, normalizedResolvent M z h ∂stdGaussianPi κ‖ ^ 2 ∂stdGaussianPi κ := by
  set f := normalizedResolvent M z with hf
  set s := ∫ h, f h ∂stdGaussianPi κ with hs
  have hfc : Continuous f := continuous_normalizedResolvent hM hz
  have hfi : Integrable f (stdGaussianPi κ) := Integrable.of_bound hfc.aestronglyMeasurable _
    (.of_forall (norm_normalizedResolvent_le hM hz))
  have hf2 : Integrable (fun g => f g ^ 2) (stdGaussianPi κ) :=
    Integrable.of_bound (hfc.pow 2).aestronglyMeasurable ((|z.im|⁻¹) ^ 2) (.of_forall fun g => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_normalizedResolvent_le hM hz g) 2)
  have h : ∫ g, (f g - s) ^ 2 ∂stdGaussianPi κ = ∫ g, f g ^ 2 ∂stdGaussianPi κ - s ^ 2 := by
    have e : ∀ g, (f g - s) ^ 2 = f g ^ 2 - 2 * s * f g + s ^ 2 := fun g => by ring
    have h1 : Integrable (fun g => f g ^ 2 - 2 * s * f g) (stdGaussianPi κ) :=
      hf2.sub (hfi.const_mul _)
    simp only [e]
    rw [integral_add h1 (integrable_const _), integral_sub hf2 (hfi.const_mul _),
      integral_const_mul, ← hs, integral_const, probReal_univ, one_smul]
    ring
  rw [← h]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun g => ?_))
  exact norm_pow _ _

/-- **The mean in the unitary ensemble**: `|E g_N - m(z)| ≤ 2/(N² |Im z|⁵)`. -/
theorem norm_integral_normalizedResolvent_sub_le_unitary [Nonempty ι] (hz : z.im ≠ 0) {m : ℂ}
    (hm : m ^ 2 - z * m + 1 = 0) (him : m.im * z.im < 0) :
    ‖∫ g, normalizedResolvent (ι := ι) unitaryBasis z g ∂stdGaussianPi ((ι × ι) × Fin 2) - m‖
      ≤ 2 * (|z.im|⁻¹) ^ 5 / (Fintype.card ι : ℝ) ^ 2 := by
  have e : 2 * (|z.im|⁻¹) ^ 5 / (Fintype.card ι : ℝ) ^ 2
      = 2 * (|z.im|⁻¹) ^ 4 / (Fintype.card ι : ℝ) ^ 2 * |z.im|⁻¹ := by ring
  rw [e]
  refine norm_sub_le_of_self_consistent isHermitian_unitaryBasis hz hm him ?_
  rw [mul_integral_normalizedResolvent_unitary hz]
  exact (norm_integral_sq_sub_sq_le isHermitian_unitaryBasis hz).trans
    (integral_sq_normalizedResolvent_sub_unitary hz)

/-- **The mean in the orthogonal ensemble**:
`|E g_N - m(z)| ≤ (4/(N² |Im z|⁴) + 1/(N |Im z|²))/|Im z|`. -/
theorem norm_integral_normalizedResolvent_sub_le_orthogonal [Nonempty ι] (hz : z.im ≠ 0)
    {m : ℂ} (hm : m ^ 2 - z * m + 1 = 0) (him : m.im * z.im < 0) :
    ‖∫ g, normalizedResolvent (ι := ι) orthogonalBasis z g ∂stdGaussianPi (ι × ι) - m‖
      ≤ (4 * (|z.im|⁻¹) ^ 4 / (Fintype.card ι : ℝ) ^ 2
        + (|z.im|⁻¹) ^ 2 / Fintype.card ι) * |z.im|⁻¹ := by
  classical
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hM := isHermitian_orthogonalBasis (ι := ι)
  refine norm_sub_le_of_self_consistent hM hz hm him ?_
  rw [mul_integral_normalizedResolvent_orthogonal hz]
  set T : (ι × ι → ℝ) → ℂ := fun g => (resolventMatrix z (gaussianMatrix orthogonalBasis g)
    * resolventMatrix z (gaussianMatrix orthogonalBasis g)).trace / (Fintype.card ι : ℂ) ^ 2
    with hT
  have hTb : ∀ g, ‖T g‖ ≤ (|z.im|⁻¹) ^ 2 / Fintype.card ι := fun g => by
    have h := norm_trace_resolventMatrix_sq_le (isHermitian_gaussianMatrix hM g) hz
    simp only [hT, norm_div, norm_pow, Complex.norm_natCast]
    refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
    field_simp
  have hTc : Continuous T := by
    have h := continuous_resolvent (M := orthogonalBasis (ι := ι)) hM hz
    exact (h.matrix_mul h).matrix_trace.div_const _
  have hTi : Integrable T (stdGaussianPi (ι × ι)) :=
    Integrable.of_bound hTc.aestronglyMeasurable _ (.of_forall hTb)
  have hf2 : Integrable (fun g => normalizedResolvent (ι := ι) orthogonalBasis z g ^ 2)
      (stdGaussianPi (ι × ι)) :=
    Integrable.of_bound ((continuous_normalizedResolvent hM hz).pow 2).aestronglyMeasurable
      ((|z.im|⁻¹) ^ 2) (.of_forall fun g => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_normalizedResolvent_le hM hz g) 2)
  rw [integral_add hf2 hTi, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_integral_sq_sub_sq_le hM hz).trans
      (integral_sq_normalizedResolvent_sub_orthogonal hz)
  · have h := norm_integral_le_of_norm_le_const (μ := stdGaussianPi (ι × ι))
      (.of_forall hTb)
    rwa [probReal_univ, mul_one] at h

end PhysicsMath.QuantumMechanics.QuantumChaos
