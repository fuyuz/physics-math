module

public import PhysicsMath.Mathematics.GaussianPoincare
public import PhysicsMath.QuantumMechanics.QuantumChaos.ResolventMoments

/-!
# The fluctuations of the resolvent of a Gaussian random matrix

Poincaré's inequality gives `E |g_N - E g_N|² ≤ C/(N² |Im z|⁴)` for `g_N = (1/N) tr (z - H)⁻¹`,
with `C = 2` for the unitary and `C = 4` for the orthogonal ensemble. With the equations of
`ResolventMoments` therefore `E g_N` satisfies `m² - z m + 1 = 0`, the equation of the
semicircle, up to `O(1/N²)` and `O(1/N)`.

## Physical assumptions
That the Hamiltonian of a complicated system behaves like a random matrix of a Gaussian ensemble
is a **statistical assumption**, an input (conjectured for quantum chaotic systems, not proved).
Everything that follows from it is exact.

## Main results
- `integral_sq_normalizedResolvent_sub_unitary`, `..._orthogonal`: the variance
- `norm_integral_normalizedResolvent_sub_le_unitary`, `..._orthogonal`: the mean

## Not covered
Correlations of `g_N` at different `z` at the order `1/N²`; `Im z → 0` with `N → ∞`.

## References
- L. A. Pastur, *On the spectrum of random matrices*, Theor. Math. Phys. **10**, 67 (1972)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.QuantumMechanics.QuantumChaos

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {M : κ → Matrix ι ι ℂ} {z : ℂ}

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
  have hGc : Continuous G := continuous_resolventMatrix_gaussianMatrix hM hz
  set c' : ℂ := c * (Fintype.card ι : ℂ)⁻¹ with hc'
  set F : (κ → ℝ) → ℝ := fun g => (c' * (G g).trace).re with hF
  have hFe : ∀ g, (c * normalizedResolvent M z g).re = F g := fun g => by
    simp only [hF, hc', normalizedResolvent, mul_assoc, hG]
  set D : κ → (κ → ℝ) → ℝ := fun k g => (c' * (G g * M k * G g).trace).re with hD
  set D2 : κ → (κ → ℝ) → ℝ := fun k g =>
    (c' * ((G g * M k * G g * M k * G g).trace + (G g * M k * G g * M k * G g).trace)).re
    with hD2
  have hdG : ∀ g k a b, HasDerivAt (fun x => G (Function.update g k x) a b)
      ((G g * M k * G g) a b) (g k) := fun g k a b => 
    hasDerivAt_resolventMatrix_gaussianMatrix_update hM hz g k a b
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
    obtain ⟨C, hC⟩ := exists_resolvent_bound hM hz (fun X => (Φ X : ℂ))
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
    have h := continuous_resolventMatrix_gaussianMatrix (M := orthogonalBasis (ι := ι)) hM hz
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
