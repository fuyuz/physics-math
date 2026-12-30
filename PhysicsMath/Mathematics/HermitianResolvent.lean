module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Instances.Matrix

/-!
# The resolvent of a Hermitian matrix

For a Hermitian matrix `H` and `Im z ≠ 0` the matrix `G = (z - H)⁻¹`, its trace and its
derivative with respect to `H`. Pure mathematics; no physical assumption is used.

## Main definitions
- `resolventMatrix z H`: `(z • 1 - H)⁻¹`

## Main results
- `resolventMatrix_eq_spectral`, `trace_resolventMatrix`
- `norm_trace_resolventMatrix_le`: `|tr G| ≤ N/|Im z|`
- `sum_sq_norm_resolventMatrix_sq_le`: `∑ |(G²)_ab|² ≤ N/|Im z|⁴`
- `hasDerivAt_resolventMatrix`: `∂G = G M G`
-/

@[expose] public section

open Matrix Finset Filter
open scoped Topology ComplexConjugate

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H M : Matrix ι ι ℂ} {z : ℂ}

/-- The resolvent `(z - H)⁻¹` of a matrix. -/
noncomputable def resolventMatrix (z : ℂ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ := (z • 1 - H)⁻¹

private theorem sub_ofReal_ne_zero (hz : z.im ≠ 0) (x : ℝ) : z - (x : ℂ) ≠ 0 := fun h => by
  apply hz
  have := congrArg Complex.im h
  simpa using this

theorem norm_inv_sub_ofReal_le (hz : z.im ≠ 0) (x : ℝ) : ‖(z - (x : ℂ))⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [norm_inv]
  have h : |z.im| ≤ ‖z - (x : ℂ)‖ := by
    have := Complex.abs_im_le_norm (z - (x : ℂ))
    simpa using this
  exact inv_anti₀ (abs_pos.2 hz) h

/-- `U diag(d) U*` for the eigenvectors `U` of `H`. -/
private noncomputable def spectralForm (hH : H.IsHermitian) (d : ι → ℂ) : Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary (diagonal d)

private theorem spectralForm_mul (hH : H.IsHermitian) (d e : ι → ℂ) :
    spectralForm hH d * spectralForm hH e = spectralForm hH fun i => d i * e i := by
  rw [spectralForm, spectralForm, ← map_mul, diagonal_mul_diagonal, spectralForm]

private theorem spectralForm_one (hH : H.IsHermitian) : spectralForm hH (fun _ => 1) = 1 := by
  rw [spectralForm, diagonal_one, map_one]

private theorem trace_spectralForm (hH : H.IsHermitian) (d : ι → ℂ) :
    (spectralForm hH d).trace = ∑ i, d i := by
  rw [spectralForm, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, trace_diagonal]

private theorem conjTranspose_spectralForm (hH : H.IsHermitian) (d : ι → ℂ) :
    (spectralForm hH d)ᴴ = spectralForm hH fun i => conj (d i) := by
  rw [← star_eq_conjTranspose, spectralForm, spectralForm, ← map_star, star_eq_conjTranspose,
    diagonal_conjTranspose]
  rfl

private theorem smul_one_sub_eq (hH : H.IsHermitian) (z : ℂ) :
    z • 1 - H = spectralForm hH fun i => z - hH.eigenvalues i := by
  have h : H = spectralForm hH fun i => (hH.eigenvalues i : ℂ) := hH.spectral_theorem
  conv_lhs => rw [h, ← spectralForm_one hH]
  simp only [spectralForm, ← map_smul, ← map_sub, ← diagonal_smul, diagonal_sub]
  congr 2
  funext i
  simp

private theorem mul_spectralForm (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    (z • 1 - H) * spectralForm hH (fun i => (z - hH.eigenvalues i)⁻¹) = 1 := by
  rw [smul_one_sub_eq hH, spectralForm_mul, ← spectralForm_one hH]
  exact congrArg _ (funext fun i => mul_inv_cancel₀ (sub_ofReal_ne_zero hz _))

private theorem resolventMatrix_eq (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    resolventMatrix z H = spectralForm hH fun i => (z - hH.eigenvalues i)⁻¹ :=
  inv_eq_right_inv (mul_spectralForm hH hz)

/-- `G = U diag((z - λ)⁻¹) U*`. -/
theorem resolventMatrix_eq_spectral (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    resolventMatrix z H = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
      (diagonal fun i => (z - hH.eigenvalues i)⁻¹) :=
  resolventMatrix_eq hH hz

theorem det_smul_one_sub_ne_zero (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    (z • 1 - H).det ≠ 0 :=
  (isUnit_det_of_right_inverse (mul_spectralForm hH hz)).ne_zero

/-- `(z - H) G = 1`. -/
theorem smul_one_sub_mul_resolventMatrix (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    (z • 1 - H) * resolventMatrix z H = 1 :=
  mul_nonsing_inv _ (det_smul_one_sub_ne_zero hH hz).isUnit

/-- `H G = z G - 1`. -/
theorem mul_resolventMatrix (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    H * resolventMatrix z H = z • resolventMatrix z H - 1 := by
  have h := smul_one_sub_mul_resolventMatrix hH hz
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h
  rw [← h, sub_sub_cancel]

/-- The resolvent of a symmetric matrix is symmetric. -/
theorem transpose_resolventMatrix (h : Hᵀ = H) (z : ℂ) :
    (resolventMatrix z H)ᵀ = resolventMatrix z H := by
  rw [resolventMatrix, transpose_nonsing_inv, transpose_sub, transpose_smul, transpose_one, h]

/-- `tr G = ∑ (z - λ_i)⁻¹`. -/
theorem trace_resolventMatrix (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    (resolventMatrix z H).trace = ∑ i, (z - hH.eigenvalues i)⁻¹ := by
  rw [resolventMatrix_eq hH hz, trace_spectralForm]

theorem norm_trace_resolventMatrix_le (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    ‖(resolventMatrix z H).trace‖ ≤ Fintype.card ι * |z.im|⁻¹ := by
  rw [trace_resolventMatrix hH hz]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun i _ => norm_inv_sub_ofReal_le hz _).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- The imaginary part of `tr G` has the sign opposite to that of `z`. -/
theorem im_mul_im_trace_resolventMatrix_nonpos (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    z.im * (resolventMatrix z H).trace.im ≤ 0 := by
  rw [trace_resolventMatrix hH hz, Complex.im_sum, mul_sum]
  refine sum_nonpos fun i _ => ?_
  rw [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, sub_zero, mul_div_assoc', mul_neg]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_self_nonneg _))
    (Complex.normSq_nonneg _)

theorem norm_trace_resolventMatrix_sq_le (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    ‖(resolventMatrix z H * resolventMatrix z H).trace‖
      ≤ Fintype.card ι * (|z.im|⁻¹) ^ 2 := by
  rw [resolventMatrix_eq hH hz, spectralForm_mul, trace_spectralForm]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i, ‖(z - (hH.eigenvalues i : ℂ))⁻¹ * (z - hH.eigenvalues i)⁻¹‖ ≤ (|z.im|⁻¹) ^ 2 :=
    fun i => by
      rw [norm_mul, sq]
      exact mul_le_mul (norm_inv_sub_ofReal_le hz _) (norm_inv_sub_ofReal_le hz _)
        (norm_nonneg _) (by positivity)
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

omit [DecidableEq ι] in
/-- `∑_ab |X_ab|² = tr (X* X)`. -/
theorem sum_sq_norm_eq_trace (X : Matrix ι ι ℂ) :
    ((∑ a, ∑ b, ‖X a b‖ ^ 2 : ℝ) : ℂ) = (Xᴴ * X).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum,
    Complex.ofReal_pow]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => (Complex.conj_mul' _).symm

private theorem sum_sq_norm_spectralForm (hH : H.IsHermitian) (d : ι → ℂ) :
    ∑ a, ∑ b, ‖spectralForm hH d a b‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  rw [sum_sq_norm_eq_trace, conjTranspose_spectralForm, spectralForm_mul, trace_spectralForm,
    Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => by rw [Complex.conj_mul', Complex.ofReal_pow]

/-- The squared norm of `G²` is at most `N/|Im z|⁴`. -/
theorem sum_sq_norm_resolventMatrix_sq_le (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    ∑ a, ∑ b, ‖(resolventMatrix z H * resolventMatrix z H) a b‖ ^ 2
      ≤ Fintype.card ι * (|z.im|⁻¹) ^ 4 := by
  rw [resolventMatrix_eq hH hz, spectralForm_mul, sum_sq_norm_spectralForm]
  have hb : ∀ i, ‖(z - (hH.eigenvalues i : ℂ))⁻¹ * (z - hH.eigenvalues i)⁻¹‖ ^ 2
      ≤ (|z.im|⁻¹) ^ 4 := fun i => by
    have e : ‖(z - (hH.eigenvalues i : ℂ))⁻¹ * (z - hH.eigenvalues i)⁻¹‖ ^ 2
        = ‖(z - (hH.eigenvalues i : ℂ))⁻¹‖ ^ 4 := by
      rw [norm_mul]
      ring
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inv_sub_ofReal_le hz _) 4
  refine (sum_le_sum fun i _ => hb i).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- The entries of the resolvent are bounded uniformly in `H`. -/
theorem norm_resolventMatrix_apply_le (hH : H.IsHermitian) (hz : z.im ≠ 0) (a b : ι) :
    ‖resolventMatrix z H a b‖ ≤ √(Fintype.card ι * (|z.im|⁻¹) ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ‖resolventMatrix z H a b‖ ^ 2 ≤ ∑ a, ∑ b, ‖resolventMatrix z H a b‖ ^ 2 :=
    (single_le_sum (f := fun b => ‖resolventMatrix z H a b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ b)).trans (single_le_sum (f := fun a => ∑ b, ‖resolventMatrix z H a b‖ ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a))
  refine h1.trans ?_
  rw [resolventMatrix_eq hH hz, sum_sq_norm_spectralForm]
  refine (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (norm_inv_sub_ofReal_le hz (hH.eigenvalues i)) 2).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- `G` depends continuously on a Hermitian matrix. -/
theorem continuous_resolventMatrix {X : Type*} [TopologicalSpace X] {H : X → Matrix ι ι ℂ}
    (hc : Continuous H) (hH : ∀ x, (H x).IsHermitian) (hz : z.im ≠ 0) :
    Continuous fun x => resolventMatrix z (H x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h1 : Continuous fun x => z • (1 : Matrix ι ι ℂ) - H x := continuous_const.sub hc
  refine ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_) h1.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (det_smul_one_sub_ne_zero (hH x) hz)

/-- **The derivative of the resolvent** in the direction `M` is `G M G`, entry by entry. -/
theorem hasDerivAt_resolventMatrix (hH : H.IsHermitian) (hM : M.IsHermitian) (hz : z.im ≠ 0)
    (t₀ : ℝ) (a b : ι) :
    HasDerivAt (fun t : ℝ => resolventMatrix z (H + (t : ℂ) • M) a b)
      ((resolventMatrix z (H + (t₀ : ℂ) • M) * M
        * resolventMatrix z (H + (t₀ : ℂ) • M)) a b) t₀ := by
  set K : ℝ → Matrix ι ι ℂ := fun t => H + (t : ℂ) • M with hK
  have hKh : ∀ t, (K t).IsHermitian := fun t =>
    hH.add (hM.smul (k := (t : ℂ)) (Complex.conj_ofReal t))
  have hKc : Continuous K :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hG := continuous_resolventMatrix hKc hKh hz
  change HasDerivAt (fun t => resolventMatrix z (K t) a b)
    ((resolventMatrix z (K t₀) * M * resolventMatrix z (K t₀)) a b) t₀
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun t => (resolventMatrix z (K t) * M * resolventMatrix z (K t₀)) a b)
      (𝓝[≠] t₀) (𝓝 ((resolventMatrix z (K t₀) * M * resolventMatrix z (K t₀)) a b)) := by
    have : Continuous fun t => (resolventMatrix z (K t) * M * resolventMatrix z (K t₀)) a b :=
      ((hG.matrix_mul continuous_const).matrix_mul continuous_const).matrix_elem a b
    exact (this.tendsto t₀).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : (t : ℂ) - t₀ ≠ 0 := sub_ne_zero.2 (Complex.ofReal_injective.ne ht)
  have hdiff : resolventMatrix z (K t) - resolventMatrix z (K t₀)
      = ((t : ℂ) - t₀) • (resolventMatrix z (K t) * M * resolventMatrix z (K t₀)) := by
    have h1 := smul_one_sub_mul_resolventMatrix (hKh t₀) hz
    have h2 : resolventMatrix z (K t) * (z • 1 - K t) = 1 :=
      mul_eq_one_comm.1 (smul_one_sub_mul_resolventMatrix (hKh t) hz)
    have h3 : (z • 1 - K t₀) - (z • 1 - K t) = ((t : ℂ) - t₀) • M := by
      simp only [hK]
      module
    calc resolventMatrix z (K t) - resolventMatrix z (K t₀)
        = resolventMatrix z (K t) * ((z • 1 - K t₀) - (z • 1 - K t))
            * resolventMatrix z (K t₀) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_one, h2,
            Matrix.one_mul]
      _ = _ := by rw [h3, Matrix.mul_smul, Matrix.smul_mul]
  have h := congrFun (congrFun hdiff a) b
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [slope_def_module, h, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
    inv_mul_cancel_left₀ hne]

end PhysicsMath.Mathematics
