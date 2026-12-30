module

public import PhysicsMath.Mathematics.GaussianIsometry
public import PhysicsMath.QuantumMechanics.QuantumChaos.GaussianEnsembles
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The covariances of the Gaussian ensembles

The second moments of the entries of `H = ∑_k g_k M_k` and, for the orthogonal ensemble, the
independence of the entries. Everything follows from the matrices of `GaussianEnsembles`; no
further assumption is used.

## Main results
- `integral_apply_mul_apply_orthogonal`, `integral_apply_mul_apply_unitary`: the covariances
- `integral_trace_sq_orthogonal`, `integral_trace_sq_unitary`: `E tr H²` is `N + 1` and `N`
- `iIndepFun_orthogonal_entries`: the entries `H_ij`, `i ≤ j`, are independent
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset PhysicsMath.Mathematics

namespace PhysicsMath.QuantumMechanics.QuantumChaos

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-! ### Second moments -/

omit [Fintype ι] [DecidableEq ι] in
private theorem apply_mul_apply_eq_sum (M : κ → Matrix ι ι ℂ) (g : κ → ℝ) (a b c d : ι) :
    gaussianMatrix M g a b * gaussianMatrix M g c d
      = ∑ k, ∑ l, ((g k * g l : ℝ) : ℂ) * (M k a b * M l c d) := by
  rw [gaussianMatrix_apply, gaussianMatrix_apply, sum_mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  push_cast
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem integrable_apply_mul_apply (M : κ → Matrix ι ι ℂ) (a b c d : ι) :
    Integrable (fun g => gaussianMatrix M g a b * gaussianMatrix M g c d)
      (stdGaussianPi κ) := by
  simp only [apply_mul_apply_eq_sum]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    ((integrable_eval_mul_eval_stdGaussianPi k l).ofReal (𝕜 := ℂ)).mul_const _

omit [Fintype ι] [DecidableEq ι] in
/-- `E H_ab H_cd = ∑_k (M_k)_ab (M_k)_cd`. -/
theorem integral_apply_mul_apply (M : κ → Matrix ι ι ℂ) (a b c d : ι) :
    ∫ g, gaussianMatrix M g a b * gaussianMatrix M g c d ∂stdGaussianPi κ
      = ∑ k, M k a b * M k c d := by
  classical
  have hi : ∀ k l : κ, Integrable (fun g : κ → ℝ => ((g k * g l : ℝ) : ℂ)
      * (M k a b * M l c d)) (stdGaussianPi κ) := fun k l =>
    ((integrable_eval_mul_eval_stdGaussianPi k l).ofReal (𝕜 := ℂ)).mul_const _
  simp only [apply_mul_apply_eq_sum]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hi k l]
  simp only [integral_mul_const, integral_complex_ofReal, integral_eval_mul_eval_stdGaussianPi,
    apply_ite, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]

omit [DecidableEq ι] in
/-- `(∑_k M_k X M_k)_ad = ∑_{b,c} X_bc ∑_k (M_k)_ab (M_k)_cd`. -/
private theorem sum_mul_mul_apply (M : κ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) (a d : ι) :
    (∑ k, M k * X * M k) a d = ∑ b, ∑ c, X b c * ∑ k, M k a b * M k c d := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, sum_mul]
  have h : ∀ b, ∑ c, X b c * ∑ k, M k a b * M k c d
      = ∑ k, ∑ c, X b c * (M k a b * M k c d) := fun b => by
    simp only [mul_sum]
    exact sum_comm
  simp only [h]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

/-- `E H_ab H_cd` from the matrices `∑_k M_k E_bc M_k`. -/
private theorem sum_apply_mul_apply (M : κ → Matrix ι ι ℂ) (a b c d : ι) :
    ∑ k, M k a b * M k c d = (∑ k, M k * single b c (1 : ℂ) * M k) a d := by
  rw [sum_mul_mul_apply, Fintype.sum_eq_single b, Fintype.sum_eq_single c]
  · simp
  · intro y hy
    rw [single_apply_of_ne _ _ _ _ _ (fun h => hy h.2.symm), zero_mul]
  · intro x hx
    exact sum_eq_zero fun y _ => by
      rw [single_apply_of_ne _ _ _ _ _ (fun h => hx h.1.symm), zero_mul]

/-- **The covariances of the orthogonal ensemble**:
`E H_ab H_cd = (δ_ac δ_bd + δ_ad δ_bc)/N`. -/
theorem integral_apply_mul_apply_orthogonal (a b c d : ι) :
    ∫ g, gaussianMatrix orthogonalBasis g a b * gaussianMatrix orthogonalBasis g c d
        ∂stdGaussianPi (ι × ι)
      = ((if a = d ∧ b = c then 1 else 0) + if a = c ∧ b = d then 1 else 0)
        / Fintype.card ι := by
  rw [integral_apply_mul_apply, sum_apply_mul_apply, sum_orthogonalBasis_mul_mul,
    div_eq_inv_mul]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, transpose_apply, single_apply,
    smul_eq_mul]
  congr 1
  rcases eq_or_ne b c with rfl | h
  · by_cases h1 : a = b <;> by_cases h2 : b = d <;> simp [h1, h2, eq_comm]
  · simp [trace_single_eq_of_ne _ _ _ h, h, and_comm, eq_comm]

/-- **The covariances of the unitary ensemble**: `E H_ab H_cd = δ_ad δ_bc / N`. -/
theorem integral_apply_mul_apply_unitary (a b c d : ι) :
    ∫ g, gaussianMatrix unitaryBasis g a b * gaussianMatrix unitaryBasis g c d
        ∂stdGaussianPi ((ι × ι) × Fin 2)
      = (if a = d ∧ b = c then 1 else 0) / Fintype.card ι := by
  rw [integral_apply_mul_apply, sum_apply_mul_apply, sum_unitaryBasis_mul_mul,
    div_eq_inv_mul]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  congr 1
  rcases eq_or_ne b c with rfl | h
  · simp
  · simp [trace_single_eq_of_ne _ _ _ h, h]

private theorem integral_trace_sq (M : κ → Matrix ι ι ℂ) :
    ∫ g, (gaussianMatrix M g * gaussianMatrix M g).trace ∂stdGaussianPi κ
      = (∑ k, M k * 1 * M k).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_one, Matrix.sum_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_apply_mul_apply M a b b a]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_apply_mul_apply M a b b a,
    sum_comm (s := univ (α := κ))]
  exact sum_congr rfl fun b _ => integral_apply_mul_apply M a b b a

/-- `E tr H² = N + 1` in the orthogonal ensemble. -/
theorem integral_trace_sq_orthogonal [Nonempty ι] :
    ∫ g, (gaussianMatrix orthogonalBasis g * gaussianMatrix orthogonalBasis g).trace
        ∂stdGaussianPi (ι × ι) = Fintype.card ι + 1 := by
  have h : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [integral_trace_sq, sum_orthogonalBasis_mul_mul, transpose_one, trace_smul, trace_add,
    trace_smul, trace_one, smul_eq_mul, smul_eq_mul]
  field_simp

/-- `E tr H² = N` in the unitary ensemble. -/
theorem integral_trace_sq_unitary :
    ∫ g, (gaussianMatrix unitaryBasis g * gaussianMatrix unitaryBasis g).trace
        ∂stdGaussianPi ((ι × ι) × Fin 2) = Fintype.card ι := by
  rw [integral_trace_sq, sum_unitaryBasis_mul_mul, trace_smul, trace_smul, trace_one,
    smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne (Fintype.card ι : ℂ) 0 with h | h
  · rw [h, mul_zero, mul_zero]
  · rw [inv_mul_cancel_left₀ h]

/-! ### Independence of the entries -/

/-- **The entries `H_ab`, `a ≤ b`, of the orthogonal ensemble are independent.** -/
theorem iIndepFun_orthogonal_entries [LinearOrder ι] :
    iIndepFun (fun (e : {e : ι × ι // e.1 ≤ e.2}) (g : ι × ι → ℝ) =>
      (gaussianMatrix orthogonalBasis g e.1.1 e.1.2).re) (stdGaussianPi (ι × ι)) := by
  have h2 : HasGaussianLaw (WithLp.toLp 2 : (ι × ι → ℝ) → EuclideanSpace ℝ (ι × ι))
      (stdGaussianPi (ι × ι)) := by
    have : IsGaussian ((stdGaussianPi (ι × ι)).map (WithLp.toLp 2)) := by
      rw [map_pi_eq_stdGaussian]
      infer_instance
    exact IsGaussian.hasGaussianLaw (by fun_prop)
  have hid : HasGaussianLaw (fun g : ι × ι → ℝ => g) (stdGaussianPi (ι × ι)) :=
    h2.map_fun (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι × ι => ℝ).toContinuousLinearMap
  set L : (ι × ι → ℝ) →L[ℝ] ({e : ι × ι // e.1 ≤ e.2} → ℝ) :=
    ContinuousLinearMap.pi fun e => (√(2 * Fintype.card ι))⁻¹ •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × ι => ℝ) (e.1.1, e.1.2)
        + ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × ι => ℝ) (e.1.2, e.1.1)) with hL
  have hX : ∀ (e : {e : ι × ι // e.1 ≤ e.2}) (g : ι × ι → ℝ),
      (gaussianMatrix orthogonalBasis g e.1.1 e.1.2).re = L g e := fun e g => by
    rw [gaussianMatrix_orthogonalBasis_apply, Complex.ofReal_re, div_eq_inv_mul]
    rfl
  simp only [hX]
  refine HasGaussianLaw.iIndepFun_of_covariance_eq_zero (hid.map_fun L) fun e f hef => ?_
  have hint : ∀ k : ι × ι, MemLp (fun g : ι × ι → ℝ => g k) 2 (stdGaussianPi (ι × ι)) :=
    fun k => (memLp_two_iff_integrable_sq (measurable_pi_apply k).aestronglyMeasurable).2
      (by simpa only [sq] using integrable_eval_mul_eval_stdGaussianPi k k)
  have h0 : ∀ k l : ι × ι, k ≠ l →
      cov[fun g => g k, fun g => g l; stdGaussianPi (ι × ι)] = 0 := fun k l hkl => by
    rw [covariance_eq_sub (hint k) (hint l)]
    simp only [Pi.mul_apply, integral_eval_mul_eval_stdGaussianPi, ite_eq_right hkl,
      integral_eval_stdGaussianPi, mul_zero, sub_zero]
  have hne : ∀ a b : ι × ι, (a = e.1 ∨ a = e.1.swap) → (b = f.1 ∨ b = f.1.swap) → a ≠ b := by
    rintro a b ha hb rfl
    apply hef
    apply Subtype.ext
    have he := e.2
    have hf := f.2
    rcases ha with rfl | rfl <;> rcases hb with h | h
    · exact h
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_swap, Prod.snd_swap] at h1 h2
      have : f.1.1 = f.1.2 := le_antisymm hf (by rwa [h1, h2] at he)
      exact Prod.ext (h1.trans this.symm) (h2.trans this)
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_swap, Prod.snd_swap] at h1 h2
      have : e.1.1 = e.1.2 := le_antisymm he (by rwa [← h2, ← h1] at hf)
      exact Prod.ext (this.trans h1) (this.symm.trans h2)
    · exact Prod.swap_injective h
  have hLe : ∀ e : {e : ι × ι // e.1 ≤ e.2}, (fun g => L g e)
      = fun g => (√(2 * Fintype.card ι))⁻¹ * (g e.1 + g e.1.swap) := fun e => rfl
  rw [hLe, hLe, covariance_const_mul_left, covariance_const_mul_right,
    ← Pi.add_def, ← Pi.add_def,
    covariance_add_left (hint _) (hint _) ((hint _).add (hint _)),
    covariance_add_right (hint _) (hint _) (hint _),
    covariance_add_right (hint _) (hint _) (hint _),
    h0 _ _ (hne _ _ (.inl rfl) (.inl rfl)), h0 _ _ (hne _ _ (.inl rfl) (.inr rfl)),
    h0 _ _ (hne _ _ (.inr rfl) (.inl rfl)), h0 _ _ (hne _ _ (.inr rfl) (.inr rfl))]
  simp

end PhysicsMath.QuantumMechanics.QuantumChaos
