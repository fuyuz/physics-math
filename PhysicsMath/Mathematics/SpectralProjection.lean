module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.MatrixFieldCalculus

/-!
# The spectral projection of a Hermitian matrix below a gap depends smoothly on the matrix

For an invertible Hermitian matrix `A` the sign of `A` is
`(2/π) ∫₀^{π/2} A (cos²θ A² + sin²θ)⁻¹ dθ`. The integrand is smooth in `A` and `θ` and the
interval is compact, so the projection `(1 - sign (A - μ)) / 2` onto the eigenvalues below a gap
`μ` of `A` is as smooth as `A`. Pure analysis; no physical assumption is used.

## Main definitions
- `spectralProjection A hA μ`: the projection onto the eigenvectors of eigenvalue below `μ`

## Main results
- `contDiffOn_intervalIntegral`: an integral over a compact interval depends smoothly on
  parameters
- `spectralProjection_eq_integral`: the integral formula
- `smoothMatrixAt_spectralProjection`: the projection below a gap of a `C^N` family is `C^N`
-/

@[expose] public section

open Matrix MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace PhysicsMath.Mathematics

/-- The integral over a compact interval of a `C^N` function of a parameter in an open subset of
the plane and the variable of integration is `C^N` in the parameter. -/
theorem contDiffOn_intervalIntegral {U : Set (ℝ × ℝ)} (hU : IsOpen U) (a b : ℝ) (N : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : (ℝ × ℝ) × ℝ → E} (hf : ContDiffOn ℝ N f (U ×ˢ univ)) :
    ContDiffOn ℝ N (fun k => ∫ t in a..b, f (k, t)) U := by
  have hcont : ∀ {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : (ℝ × ℝ) × ℝ → F},
      ContinuousOn g (U ×ˢ univ) → ContinuousOn (fun k => ∫ t in a..b, g (k, t)) U := by
    intro F _ _ g hg
    rw [continuousOn_iff_continuous_domRestrict]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (k : U) t => g (k, t)) ?_ a b
    exact hg.comp_continuous (f := fun z : U × ℝ => (z.1.1, z.2)) (by fun_prop)
      fun z => ⟨z.1.2, mem_univ _⟩
  induction N generalizing E with
  | zero => exact contDiffOn_zero.2 (hcont hf.continuousOn)
  | succ N ih =>
    have hUu : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
    set f' : (ℝ × ℝ) × ℝ → (ℝ × ℝ) →L[ℝ] E := fun z =>
      (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) with hf'
    have hf'N : ContDiffOn ℝ N f' (U ×ˢ univ) :=
      (hf.fderiv_of_isOpen hUu (by norm_cast)).clm_comp contDiffOn_const
    have hfat : ∀ z ∈ U ×ˢ (univ : Set ℝ), DifferentiableAt ℝ f z := fun z hz =>
      (hf.contDiffAt (hUu.mem_nhds hz)).differentiableAt (by simp)
    have hslice : ∀ {F : Type _} [NormedAddCommGroup F] {g : (ℝ × ℝ) × ℝ → F},
        ContinuousOn g (U ×ˢ univ) → ∀ k ∈ U, Continuous fun t => g (k, t) := fun hg k hk =>
      hg.comp_continuous (by fun_prop) fun t => ⟨hk, mem_univ _⟩
    have hder : ∀ k₀ ∈ U, HasFDerivAt (fun k => ∫ t in a..b, f (k, t))
        (∫ t in a..b, f' (k₀, t)) k₀ := by
      intro k₀ hk₀
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU k₀ hk₀
      have hsub' : Metric.closedBall k₀ (r / 2) ⊆ U :=
        (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub
      have hK : IsCompact (Metric.closedBall k₀ (r / 2) ×ˢ uIcc a b) :=
        (isCompact_closedBall _ _).prod isCompact_uIcc
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
        (hf'N.continuousOn.mono (prod_mono hsub' (subset_univ _)))
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
        (F := fun k t => f (k, t)) (F' := fun k t => f' (k, t))
        (Metric.closedBall_mem_nhds k₀ (half_pos hr)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hU.mem_nhds hk₀] with k hk
        exact (hslice hf.continuousOn k hk).aestronglyMeasurable
      · exact (hslice hf.continuousOn k₀ hk₀).intervalIntegrable _ _
      · exact (hslice hf'N.continuousOn k₀ hk₀).aestronglyMeasurable
      · exact ae_of_all _ fun t ht k hk => hC (k, t) ⟨hk, uIoc_subset_uIcc ht⟩
      · refine ae_of_all _ fun t _ k hk => ?_
        exact (hfat (k, t) ⟨hsub' hk, mem_univ _⟩).hasFDerivAt.comp k (hasFDerivAt_prodMk_left k t)
    rw [Nat.cast_add, Nat.cast_one]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      ⟨fun k hk => (hder k hk).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih hf'N).congr fun k hk => (hder k hk).fderiv

/-- `∫₀^{π/2} a / (a² cos²θ + sin²θ) dθ = π/2` for `a > 0`. -/
theorem integral_div_sq_cos_sq_add_sin_sq_of_pos {a : ℝ} (ha : 0 < a) :
    ∫ θ in (0 : ℝ)..π / 2, a / (Real.cos θ ^ 2 * a ^ 2 + Real.sin θ ^ 2) = π / 2 := by
  set z : ℝ → ℂ := fun θ => (a * Real.cos θ : ℝ) + (Real.sin θ : ℝ) * Complex.I with hz
  have hden : ∀ θ, 0 < Real.cos θ ^ 2 * a ^ 2 + Real.sin θ ^ 2 := by
    intro θ
    rcases eq_or_ne (Real.sin θ) 0 with h | h
    · have hc : Real.cos θ ^ 2 = 1 := by rw [Real.cos_sq', h]; ring
      rw [hc, h]
      positivity
    · have := pow_two_pos_of_ne_zero h
      positivity
  have hpi : uIcc (0 : ℝ) (π / 2) = Icc 0 (π / 2) := uIcc_of_le (by positivity)
  have hslit : ∀ θ ∈ uIcc (0 : ℝ) (π / 2), z θ ∈ Complex.slitPlane := by
    intro θ hθ
    rw [hpi] at hθ
    rcases eq_or_lt_of_le hθ.2 with h | h
    · right
      simp [hz, h]
    · left
      have : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], h⟩
      simpa [hz, Complex.cos_ofReal_re, Complex.sin_ofReal_im] using mul_pos ha this
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt (fun θ => (Complex.log (z θ)).im)
      (a / (Real.cos θ ^ 2 * a ^ 2 + Real.sin θ ^ 2)) θ := by
    intro θ hθ
    have h1 : HasDerivAt z ((a * -Real.sin θ : ℝ) + (Real.cos θ : ℝ) * Complex.I) θ :=
      (((Real.hasDerivAt_cos θ).const_mul a).ofReal_comp).add
        (((Real.hasDerivAt_sin θ).ofReal_comp).mul_const Complex.I)
    have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (h1.clog_real (hslit θ hθ))
    refine h2.congr_deriv ?_
    have hre : (z θ).re = a * Real.cos θ := by
      simp [hz, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (z θ).im = Real.sin θ := by
      simp [hz, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    have hns : Complex.normSq (z θ) = Real.cos θ ^ 2 * a ^ 2 + Real.sin θ ^ 2 := by
      rw [Complex.normSq_apply, hre, him]
      ring
    rw [Complex.imCLM_apply, Complex.div_im, hns, hre, him]
    have hnum : ((a * -Real.sin θ : ℝ) + (Real.cos θ : ℝ) * Complex.I : ℂ).re
        = a * -Real.sin θ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    have hnum' : ((a * -Real.sin θ : ℝ) + (Real.cos θ : ℝ) * Complex.I : ℂ).im = Real.cos θ := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    rw [hnum, hnum', ← sub_div]
    congr 1
    linear_combination a * Real.sin_sq_add_cos_sq θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · have h0 : z 0 = (a : ℂ) := by simp [hz]
    have h1 : z (π / 2) = Complex.I := by simp [hz]
    rw [h0, h1, Complex.log_I, ← Complex.ofReal_log ha.le]
    simp
  · refine ContinuousOn.intervalIntegrable (Continuous.continuousOn ?_)
    exact continuous_const.div (by fun_prop) fun θ => (hden θ).ne'

/-- `∫₀^{π/2} a / (a² cos²θ + sin²θ) dθ` is `π/2` times the sign of `a ≠ 0`. -/
theorem integral_div_sq_cos_sq_add_sin_sq {a : ℝ} (ha : a ≠ 0) :
    ∫ θ in (0 : ℝ)..π / 2, a / (Real.cos θ ^ 2 * a ^ 2 + Real.sin θ ^ 2)
      = if a < 0 then -(π / 2) else π / 2 := by
  split_ifs with h
  · have := integral_div_sq_cos_sq_add_sin_sq_of_pos (neg_pos.2 h)
    simp only [neg_sq, neg_div, intervalIntegral.integral_neg] at this
    linarith
  · exact integral_div_sq_cos_sq_add_sin_sq_of_pos (lt_of_le_of_ne (not_lt.1 h) ha.symm)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `U diag(f) U†` in the eigenbasis of the Hermitian matrix `A`. -/
noncomputable def eigenbasisDiagonal {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : n → ℝ) :
    Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => (f i : ℂ))
    * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ

theorem conjTranspose_eigenvectorUnitary_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hA.eigenvectorUnitary = 1 :=
  Unitary.coe_star_mul_self hA.eigenvectorUnitary

theorem eigenbasisDiagonal_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : n → ℝ) :
    eigenbasisDiagonal hA f * eigenbasisDiagonal hA g = eigenbasisDiagonal hA (f * g) := by
  simp only [eigenbasisDiagonal, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ,
    conjTranspose_eigenvectorUnitary_mul, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  simp only [Pi.mul_apply, Complex.ofReal_mul]

theorem eigenbasisDiagonal_one {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    eigenbasisDiagonal hA 1 = 1 := by
  have : (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  simp [eigenbasisDiagonal, this]

theorem eigenbasisDiagonal_add {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : n → ℝ) :
    eigenbasisDiagonal hA (f + g) = eigenbasisDiagonal hA f + eigenbasisDiagonal hA g := by
  have : diagonal (fun i => ((f + g) i : ℂ))
      = diagonal (fun i => (f i : ℂ)) + diagonal fun i => (g i : ℂ) := by
    rw [diagonal_add]
    simp only [Pi.add_apply, Complex.ofReal_add]
  simp only [eigenbasisDiagonal, this, Matrix.mul_add, Matrix.add_mul]

theorem eigenbasisDiagonal_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) (f : n → ℝ) :
    eigenbasisDiagonal hA (c • f) = (c : ℂ) • eigenbasisDiagonal hA f := by
  have : diagonal (fun i => ((c • f) i : ℂ)) = (c : ℂ) • diagonal fun i => (f i : ℂ) := by
    rw [← diagonal_smul]
    congr 1
    funext i
    simp
  simp only [eigenbasisDiagonal, this, Matrix.mul_smul, Matrix.smul_mul]

theorem eigenbasisDiagonal_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    eigenbasisDiagonal hA hA.eigenvalues = A := by
  conv_rhs => rw [hA.spectral_theorem]
  rfl

theorem isHermitian_eigenbasisDiagonal {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : n → ℝ) :
    (eigenbasisDiagonal hA f).IsHermitian := by
  refine isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_of_self_adjoint _ ?_)
  ext i
  simp

/-- The projection onto the eigenvectors of the Hermitian matrix `A` with eigenvalue below `μ`. -/
noncomputable def spectralProjection (A : Matrix n n ℂ) (hA : A.IsHermitian) (μ : ℝ) :
    Matrix n n ℂ :=
  eigenbasisDiagonal hA fun i => if hA.eigenvalues i < μ then 1 else 0

/-- The spectral projection of equal matrices, whatever the proofs of Hermiticity. -/
theorem spectralProjection_congr {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A = B) (μ : ℝ) : spectralProjection A hA μ = spectralProjection B hB μ := by
  subst h
  rfl

theorem spectralProjection_mul_self {A : Matrix n n ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    spectralProjection A hA μ * spectralProjection A hA μ = spectralProjection A hA μ := by
  rw [spectralProjection, eigenbasisDiagonal_mul]
  congr 1
  funext i
  simp [Pi.mul_apply]

theorem isHermitian_spectralProjection {A : Matrix n n ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    (spectralProjection A hA μ).IsHermitian :=
  isHermitian_eigenbasisDiagonal hA _

/-- `μ` is not an eigenvalue of `A` if `det (A - μ) ≠ 0`. -/
theorem eigenvalues_ne_of_det_ne_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) {μ : ℝ}
    (h : (A - (μ : ℂ) • (1 : Matrix n n ℂ)).det ≠ 0) (i : n) : hA.eigenvalues i ≠ μ := by
  intro hi
  refine h (exists_mulVec_eq_zero_iff.1 ⟨⇑(hA.eigenvectorBasis i), ?_, ?_⟩)
  · intro h0
    exact hA.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext fun j => congrFun h0 j)
  · rw [sub_mulVec, hA.mulVec_eigenvectorBasis, smul_mulVec, one_mulVec, hi]
    exact sub_self _

/-- The matrix under the integral of the sign function. -/
noncomputable def signDenominator (B : Matrix n n ℂ) (θ : ℝ) : Matrix n n ℂ :=
  ((Real.cos θ ^ 2 : ℝ) : ℂ) • (B * B) + ((Real.sin θ ^ 2 : ℝ) : ℂ) • 1

/-- **The integral formula** `P = (1 - sign (A - μ)) / 2` for the spectral projection below a gap,
with `sign B = (2/π) ∫₀^{π/2} B (cos²θ B² + sin²θ)⁻¹ dθ`. -/
theorem spectralProjection_eq_integral {A : Matrix n n ℂ} (hA : A.IsHermitian) {μ : ℝ}
    (h : (A - (μ : ℂ) • (1 : Matrix n n ℂ)).det ≠ 0) :
    (∀ θ, (signDenominator (A - (μ : ℂ) • (1 : Matrix n n ℂ)) θ).det ≠ 0) ∧
    ∀ i j, spectralProjection A hA μ i j = (2 : ℂ)⁻¹ * ((1 : Matrix n n ℂ) i j - (2 / π : ℂ)
      * ∫ θ in (0 : ℝ)..π / 2,
        ((A - (μ : ℂ) • (1 : Matrix n n ℂ))
          * (signDenominator (A - (μ : ℂ) • (1 : Matrix n n ℂ)) θ)⁻¹) i j) := by
  set a : n → ℝ := fun i => hA.eigenvalues i - μ with ha
  have ha0 : ∀ i, a i ≠ 0 := fun i => sub_ne_zero.2 (eigenvalues_ne_of_det_ne_zero hA h i)
  have hB : A - (μ : ℂ) • 1 = eigenbasisDiagonal hA a := by
    have : a = hA.eigenvalues + (-μ) • 1 := by
      funext i
      simp [ha, sub_eq_add_neg]
    rw [this, eigenbasisDiagonal_add, eigenbasisDiagonal_smul, eigenbasisDiagonal_eigenvalues,
      eigenbasisDiagonal_one, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]
  set den : ℝ → n → ℝ := fun θ i => Real.cos θ ^ 2 * a i ^ 2 + Real.sin θ ^ 2 with hden
  have hden0 : ∀ θ i, 0 < den θ i := by
    intro θ i
    have := pow_two_pos_of_ne_zero (ha0 i)
    rcases eq_or_ne (Real.sin θ) 0 with hs | hs
    · have hc : Real.cos θ ^ 2 = 1 := by rw [Real.cos_sq', hs]; ring
      simp only [hden, hc, hs]
      positivity
    · have := pow_two_pos_of_ne_zero hs
      simp only [hden]
      positivity
  have hD : ∀ θ, signDenominator (A - (μ : ℂ) • (1 : Matrix n n ℂ)) θ
      = eigenbasisDiagonal hA (den θ) := by
    intro θ
    have : den θ = Real.cos θ ^ 2 • (a * a) + Real.sin θ ^ 2 • 1 := by
      funext i
      simp [hden, sq]
    rw [signDenominator, hB, eigenbasisDiagonal_mul, this, eigenbasisDiagonal_add,
      eigenbasisDiagonal_smul, eigenbasisDiagonal_smul, eigenbasisDiagonal_one]
  have hinv : ∀ θ, eigenbasisDiagonal hA (den θ) * eigenbasisDiagonal hA (den θ)⁻¹ = 1 := by
    intro θ
    rw [eigenbasisDiagonal_mul, ← eigenbasisDiagonal_one hA]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hden0 θ i).ne'
  refine ⟨fun θ => ?_, fun i j => ?_⟩
  · have := congrArg Matrix.det (hinv θ)
    rw [det_mul, det_one] at this
    rw [hD]
    exact left_ne_zero_of_mul_eq_one this
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hentry : ∀ f : n → ℝ, eigenbasisDiagonal hA f i j
      = ∑ l, U i l * star (U j l) * (f l : ℂ) := by
    intro f
    rw [eigenbasisDiagonal, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_diagonal, conjTranspose_apply, ← hU]
    ring
  have hint : ∀ θ : ℝ,
      ((A - (μ : ℂ) • (1 : Matrix n n ℂ))
        * (signDenominator (A - (μ : ℂ) • (1 : Matrix n n ℂ)) θ)⁻¹ : Matrix n n ℂ) i j
      = ∑ l, U i l * star (U j l) * ((a l / den θ l : ℝ) : ℂ) := by
    intro θ
    rw [hD, inv_eq_right_inv (hinv θ), hB, eigenbasisDiagonal_mul, hentry]
    rfl
  have hc : ∀ l, Continuous fun θ => ((a l / den θ l : ℝ) : ℂ) := fun l =>
    Complex.continuous_ofReal.comp
      (continuous_const.div (by fun_prop) fun θ => (hden0 θ l).ne')
  have hI : (∫ θ in (0 : ℝ)..π / 2,
        ((A - (μ : ℂ) • (1 : Matrix n n ℂ))
          * (signDenominator (A - (μ : ℂ) • (1 : Matrix n n ℂ)) θ)⁻¹) i j)
      = ∑ l, U i l * star (U j l) * ((if a l < 0 then -(π / 2) else π / 2 : ℝ) : ℂ) := by
    simp only [hint]
    refine (intervalIntegral.integral_finsetSum fun l _ =>
      (continuous_const.mul (hc l)).intervalIntegrable _ _).trans ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    change ∫ θ in (0 : ℝ)..π / 2, U i l * star (U j l) * ((a l / den θ l : ℝ) : ℂ) = _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_div_sq_cos_sq_add_sin_sq (ha0 l)]
  rw [hI, ← eigenbasisDiagonal_one hA, spectralProjection, hentry, hentry, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hlt : a l < 0 ↔ hA.eigenvalues l < μ := sub_neg
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [hlt]
  split_ifs <;> simp <;> field_simp <;> ring

/-- **The spectral projection below a gap is smooth**: if the entries of the Hermitian family `H`
are `C^N` on an open set on which `μ` is not an eigenvalue, then so are the entries of the
projection onto the eigenvalues below `μ`. -/
theorem smoothMatrixAt_spectralProjection {H : ℝ × ℝ → Matrix n n ℂ}
    (hH : ∀ k, (H k).IsHermitian) {μ : ℝ} {N : ℕ} (hs : ∀ k, SmoothMatrixAt N H k)
    (h : ∀ k, (H k - (μ : ℂ) • (1 : Matrix n n ℂ)).det ≠ 0) (k : ℝ × ℝ) :
    SmoothMatrixAt N (fun q => spectralProjection (H q) (hH q) μ) k := by
  intro i j
  set B : (ℝ × ℝ) × ℝ → Matrix n n ℂ := fun z => H z.1 - (μ : ℂ) • 1 with hB
  have hBs : ∀ z, SmoothMatrixAt N B z := by
    intro z a b
    exact ((hs z.1 a b).comp z contDiffAt_fst).sub contDiffAt_const
  have hD : ∀ z, SmoothMatrixAt N (fun z => signDenominator (B z) z.2) z := by
    intro z a b
    have hc : ∀ g : ℝ → ℝ, ContDiff ℝ N g →
        ContDiffAt ℝ N (fun z : (ℝ × ℝ) × ℝ => (g z.2 : ℂ)) z := fun g hg =>
      (Complex.ofRealCLM.contDiff.comp (hg.comp contDiff_snd)).contDiffAt
    exact ((hc _ (Real.contDiff_cos.pow 2)).mul (((hBs z).mul (hBs z)) a b)).add
      ((hc _ (Real.contDiff_sin.pow 2)).mul contDiffAt_const)
  have hG : ContDiffOn ℝ N
      (fun z => (B z * (signDenominator (B z) z.2)⁻¹) i j) (univ ×ˢ univ) := by
    refine fun z _ => ContDiffAt.contDiffWithinAt ?_
    exact (hBs z).mul ((hD z).inv
      ((spectralProjection_eq_integral (hH z.1) (h z.1)).1 z.2)) i j
  have hI := (contDiffOn_intervalIntegral isOpen_univ 0 (π / 2) N hG).contDiffAt
    (univ_mem (f := 𝓝 k))
  have e : (fun q => spectralProjection (H q) (hH q) μ i j) = fun q => (2 : ℂ)⁻¹
      * ((1 : Matrix n n ℂ) i j - (2 / π : ℂ) * ∫ θ in (0 : ℝ)..π / 2,
        (B (q, θ) * (signDenominator (B (q, θ)) θ)⁻¹) i j) :=
    funext fun q => (spectralProjection_eq_integral (hH q) (h q)).2 i j
  rw [e]
  exact contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul hI))

end PhysicsMath.Mathematics
