module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The matrix equation of Lyapunov

Let all eigenvalues of the real matrix `A` have negative real part. If `C` is symmetric and
`A C + C Aᵀ + D = 0` with `D ≥ 0`, then `C ≥ 0`. In particular `C` is determined by `D`.
Pure linear algebra; no physical assumption is used.

## Main results
- `tendsto_pow_of_forall_eigenvalue_norm_lt_one`: the powers of a matrix with all eigenvalues in
  the open unit disc tend to zero
- `posSemidef_of_lyapunov`
- `mulVec_eq_zero_of_lyapunov`: a vector that `C` annihilates is annihilated by `D`, and `Aᵀ` maps
  it to another vector that `C` annihilates

## References
- R. A. Horn, C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press (1991), §2.2
-/

@[expose] public section

open Matrix Filter
open scoped Topology NNReal ENNReal

namespace PhysicsMath.Mathematics

variable {n : Type*} [Fintype n] [DecidableEq n]

section Powers

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The powers of a complex matrix whose eigenvalues all have modulus less than one tend to zero. -/
theorem tendsto_pow_of_forall_eigenvalue_norm_lt_one (M : Matrix n n ℂ)
    (h : ∀ (ν : ℂ) (v : n → ℂ), v ≠ 0 → M *ᵥ v = ν • v → ‖ν‖ < 1) :
    Tendsto (fun k => M ^ k) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have : ∀ k, M ^ k = 0 := fun k => Subsingleton.elim _ _
    simp [this]
  have hrad : spectralRadius ℂ M < ((1 : ℝ≥0) : ℝ≥0∞) := by
    refine spectrum.spectralRadius_lt_of_forall_lt M fun ν hν => ?_
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff] at hν
    obtain ⟨v, hv, h0⟩ := hν
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at h0
    exact_mod_cast h ν v hv h0.symm
  obtain ⟨r, hr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hrad
  have hev : ∀ᶠ k : ℕ in atTop, ‖M ^ k‖₊ ≤ r ^ k := by
    filter_upwards [(spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius
      M).eventually_lt_const hr, eventually_ge_atTop 1] with k hk hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have h2 := ENNReal.rpow_le_rpow hk.le hk0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hk0.ne', ENNReal.rpow_one,
      ENNReal.rpow_natCast] at h2
    exact_mod_cast h2
  have hr1' : r < 1 := by exact_mod_cast hr1
  refine squeeze_zero_norm' (a := fun k => (r : ℝ) ^ k) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg (by exact_mod_cast hr1'))
  filter_upwards [hev] with k hk
  exact_mod_cast hk

end Powers

/-- **The Cayley transform** maps the left half plane into the unit disc: if all eigenvalues of `A`
have negative real part and `(1 - A) N = 1 + A`, all eigenvalues of `N` have modulus less than
one. -/
private theorem norm_eigenvalue_cayley_lt_one {Ac N : Matrix n n ℂ}
    (hA : ∀ (μ : ℂ) (v : n → ℂ), v ≠ 0 → Ac *ᵥ v = μ • v → μ.re < 0)
    (h1 : (1 - Ac) * N = 1 + Ac) (ν : ℂ) (w : n → ℂ) (hw : w ≠ 0) (he : N *ᵥ w = ν • w) :
    ‖ν‖ < 1 := by
  have h2 := congrArg (fun X => X *ᵥ w) h1
  simp only [← mulVec_mulVec, he, mulVec_smul, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec] at h2
  have h3 : (1 + ν) • (Ac *ᵥ w) = (ν - 1) • w := by
    have : ν • w - ν • (Ac *ᵥ w) = w + Ac *ᵥ w := by rw [← smul_sub]; exact h2
    linear_combination (norm := module) -this
  have hν : 1 + ν ≠ 0 := by
    intro h0
    have hν' : ν = -1 := by linear_combination h0
    rw [h0, zero_smul, hν'] at h3
    exact hw ((smul_eq_zero.1 h3.symm).resolve_left (by norm_num))
  have h4 : Ac *ᵥ w = ((ν - 1) / (1 + ν)) • w := by
    rw [div_eq_inv_mul, mul_smul, ← h3, inv_smul_smul₀ hν]
  have h5 := hA _ w hw h4
  rw [Complex.div_re, ← add_div] at h5
  have h6 : 0 < Complex.normSq (1 + ν) := Complex.normSq_pos.2 hν
  rw [div_lt_iff₀ h6, zero_mul] at h5
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im] at h5
  have h7 : ‖ν‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith
  exact (sq_lt_one_iff₀ (norm_nonneg ν)).1 h7

/-- **Stein's matrix equation**: a symmetric solution of `C = M C Mᵀ + D` with `D ≥ 0` is positive
semidefinite if the powers of `Mᵀ` tend to zero. -/
private theorem posSemidef_of_stein {M C D : Matrix n n ℝ}
    (hM : Tendsto (fun k => Mᵀ ^ k) atTop (𝓝 0))
    (hC : C.IsSymm) (hD : D.PosSemidef) (hstep : C = M * C * Mᵀ + D) : C.PosSemidef := by
  have hiter : ∀ (k : ℕ) (x : n → ℝ),
      ((Mᵀ ^ k) *ᵥ x) ⬝ᵥ (C *ᵥ ((Mᵀ ^ k) *ᵥ x)) ≤ x ⬝ᵥ (C *ᵥ x) := by
    have hone : ∀ y : n → ℝ, (Mᵀ *ᵥ y) ⬝ᵥ (C *ᵥ (Mᵀ *ᵥ y)) ≤ y ⬝ᵥ (C *ᵥ y) := by
      intro y
      have h1 : y ⬝ᵥ (C *ᵥ y) = (Mᵀ *ᵥ y) ⬝ᵥ (C *ᵥ (Mᵀ *ᵥ y)) + y ⬝ᵥ (D *ᵥ y) := by
        conv_lhs => rw [hstep]
        rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec y M, ← mulVec_transpose]
      have h2 := hD.dotProduct_mulVec_nonneg y
      rw [star_trivial] at h2
      linarith
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact (hone _).trans ih
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hC
  rw [star_trivial]
  have hlim : Tendsto (fun k => ((Mᵀ ^ k) *ᵥ x) ⬝ᵥ (C *ᵥ ((Mᵀ ^ k) *ᵥ x))) atTop (𝓝 0) := by
    have hcont : Continuous fun X : Matrix n n ℝ => (X *ᵥ x) ⬝ᵥ (C *ᵥ (X *ᵥ x)) := by
      fun_prop
    have := (hcont.tendsto 0).comp hM
    simpa only [Function.comp_def, Matrix.zero_mulVec, zero_dotProduct] using this
  exact le_of_tendsto' hlim fun k => hiter k x

/-- **Lyapunov's matrix equation**: if every eigenvalue of `Aᵀ` has negative real part, a symmetric
solution of `A C + C Aᵀ + D = 0` with `D ≥ 0` is positive semidefinite. -/
theorem posSemidef_of_lyapunov {A C D : Matrix n n ℝ}
    (hA : ∀ (μ : ℂ) (v : n → ℂ), v ≠ 0 → Aᵀ.map Complex.ofRealHom *ᵥ v = μ • v → μ.re < 0)
    (hC : C.IsSymm) (hD : D.PosSemidef) (h : A * C + C * Aᵀ + D = 0) : C.PosSemidef := by
  have hdet : (1 - A).det ≠ 0 := by
    intro h0
    have h1 : ((1 - A)ᵀ.map Complex.ofRealHom).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_transpose, h0, map_zero]
    obtain ⟨v, hv, h2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    rw [transpose_sub, transpose_one, Matrix.map_sub _ (map_sub _),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at h2
    have := hA 1 v hv (by rw [one_smul, ← h2])
    norm_num at this
  have hu : IsUnit (1 - A).det := isUnit_iff_ne_zero.2 hdet
  set P : Matrix n n ℝ := (1 - A)⁻¹ with hP
  set M : Matrix n n ℝ := P * (1 + A) with hM
  have hP1 : P * (1 - A) = 1 := nonsing_inv_mul _ hu
  have hP1T : (1 - A)ᵀ * Pᵀ = 1 := by rw [← transpose_mul, hP1, transpose_one]
  set D' : Matrix n n ℝ := P * ((2 : ℝ) • D) * Pᵀ with hD'
  have hD'psd : D'.PosSemidef := by
    have := (hD.smul (zero_le_two (α := ℝ))).mul_mul_conjTranspose_same P
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hstep : C = M * C * Mᵀ + D' := by
    have key : (1 - A) * C * (1 - A)ᵀ = (1 + A) * C * (1 + A)ᵀ + (2 : ℝ) • D := by
      have hD0 : D = -(A * C + C * Aᵀ) := eq_neg_of_add_eq_zero_right h
      rw [hD0, transpose_sub, transpose_add, transpose_one, two_smul]
      noncomm_ring
    calc C = P * (1 - A) * C * ((1 - A)ᵀ * Pᵀ) := by rw [hP1, hP1T, Matrix.one_mul, Matrix.mul_one]
      _ = P * ((1 - A) * C * (1 - A)ᵀ) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = M * C * Mᵀ + D' := by
        rw [key, hM, hD', transpose_mul, Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.mul_assoc]
  have hMc : Tendsto (fun k => (Mᵀ.map Complex.ofRealHom) ^ k) atTop (𝓝 0) := by
    refine tendsto_pow_of_forall_eigenvalue_norm_lt_one _
      (norm_eigenvalue_cayley_lt_one hA ?_)
    have hr : (1 - Aᵀ) * Mᵀ = 1 + Aᵀ := by
      have hcomm : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by noncomm_ring
      have : M * (1 - A) = 1 + A := by
        rw [hM, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hP1, Matrix.one_mul]
      have := congrArg transpose this
      rwa [transpose_mul, transpose_sub, transpose_add, transpose_one] at this
    have := congrArg Complex.ofRealHom.mapMatrix hr
    simpa only [map_mul, map_sub, map_add, map_one, RingHom.mapMatrix_apply] using this
  have hMr : Tendsto (fun k => Mᵀ ^ k) atTop (𝓝 0) := by
    have hcont : Continuous fun X : Matrix n n ℂ => X.map Complex.re :=
      continuous_id.matrix_map Complex.continuous_re
    have h1 := (hcont.tendsto 0).comp hMc
    rw [Matrix.map_zero _ Complex.zero_re] at h1
    refine h1.congr fun k => ?_
    rw [Function.comp_apply, ← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply,
      Matrix.map_map]
    ext i j
    simp
  exact posSemidef_of_stein hMr hC hD'psd hstep

omit [DecidableEq n] in
/-- If `C ≥ 0` solves `A C + C Aᵀ + D = 0` with `D ≥ 0` and `C v = 0`, then `D v = 0` and
`C (Aᵀ v) = 0`: the kernel of `C` is invariant under `Aᵀ`. -/
theorem mulVec_eq_zero_of_lyapunov {A C D : Matrix n n ℝ} (hC : C.PosSemidef)
    (hD : D.PosSemidef) (h : A * C + C * Aᵀ + D = 0) {v : n → ℝ} (hv : C *ᵥ v = 0) :
    D *ᵥ v = 0 ∧ C *ᵥ (Aᵀ *ᵥ v) = 0 := by
  have hCT : Cᵀ = C := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hC.isHermitian
  have h1 := congrArg (fun X => X *ᵥ v) h
  simp only [Matrix.add_mulVec, Matrix.zero_mulVec, ← mulVec_mulVec, hv, mulVec_zero,
    zero_add] at h1
  have h2 : v ⬝ᵥ (C *ᵥ (Aᵀ *ᵥ v)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hCT, hv, zero_dotProduct]
  have h3 := congrArg (fun y => v ⬝ᵥ y) h1
  simp only [dotProduct_add, h2, zero_add, dotProduct_zero] at h3
  have h4 : D *ᵥ v = 0 := by
    refine hD.dotProduct_mulVec_zero_iff.1 ?_
    rwa [star_trivial]
  rw [h4, add_zero] at h1
  exact ⟨h4, h1⟩

end PhysicsMath.Mathematics
