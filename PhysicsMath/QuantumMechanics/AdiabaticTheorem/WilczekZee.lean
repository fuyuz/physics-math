module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PhysicsMath.Mathematics.RankOneSmooth
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.BerryPhase
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.ParallelTransport

/-!
# The matrix of Wilczek and Zee

For a degenerate level with an orthonormal frame `v_i s`, Kato's parallel transport is a matrix:
`W s (v_j 0) = ∑_i g_ij s • v_i s`. It solves `g' = -A g` with the connection `A_ij = ⟨v_i, v_j'⟩`
and is unitary. Another frame `v' = v h` gives `h(s)† g h(0)`, so for a closed loop the trace and
the eigenvalues of `g` do not depend on the frame. For a non-degenerate level `g` is
`exp(iγ)` with Berry's phase `γ`. By `IsGappedLevel.exists_norm_sub_parallelTransport_le`, a slowly
driven state in the level is transported by this matrix, up to the dynamical phase.

## Physical assumptions
None beyond the description of the system.

## Main definitions
- `IsOrthonormalFrame P v`: the frame `v` spans the level with the projection `P`
- `connectionMatrix v s`, `holonomyMatrix P v s`

## Main results
- `parallelTransport_apply_frame`: the components of the transported states
- `hasDerivAt_holonomyMatrix`: `g' = -A g`; `eq_holonomyMatrix`: no other solution
- `holonomyMatrix_mem_unitaryGroup`
- `holonomyMatrix_change_frame`, `charpoly_holonomyMatrix_of_loop`: **gauge covariance**
- `holonomyMatrix_eq_exp_berryPhase`: for one state it is Berry's phase

## References
- F. Wilczek, A. Zee, *Appearance of gauge structure in simple dynamical systems*, Phys. Rev. Lett.
  **52**, 2111 (1984)
-/

@[expose] public section

open Set InnerProductSpace Matrix
open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.AdiabaticTheorem

open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A continuously differentiable orthonormal frame `v` of the level with the projections `P`. -/
structure IsOrthonormalFrame (P : ℝ → H →L[ℂ] H) (v : ι → ℝ → H) : Prop where
  /-- The vectors are continuously differentiable. -/
  contDiff : ∀ i, ContDiff ℝ 1 (v i)
  /-- At every parameter they are orthonormal. -/
  orthonormal : ∀ s, Orthonormal ℂ fun i => v i s
  /-- `P s` is the projection on their span. -/
  proj_apply : ∀ s x, P s x = ∑ i, ⟪v i s, x⟫_ℂ • v i s

/-- The connection `A_ij = ⟨v_i, v_j'⟩` of the frame. -/
noncomputable def connectionMatrix (v : ι → ℝ → H) (s : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ⟪v i s, deriv (v j) s⟫_ℂ

/-- The **Wilczek–Zee matrix** `g_ij s = ⟨v_i s, W s (v_j 0)⟩`. -/
noncomputable def holonomyMatrix (P : ℝ → H →L[ℂ] H) (v : ι → ℝ → H) (s : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ⟪v i s, parallelTransport P s (v j 0)⟫_ℂ

namespace IsOrthonormalFrame

variable {P : ℝ → H →L[ℂ] H} {v v' : ι → ℝ → H}

omit [CompleteSpace H] [DecidableEq ι] in
theorem eq_sum_rankOne (h : IsOrthonormalFrame P v) :
    P = fun s => ∑ i, rankOne ℂ (v i s) (v i s) := by
  funext s
  ext x
  simp [h.proj_apply, _root_.sum_apply]

omit [CompleteSpace H] [DecidableEq ι] in
theorem contDiff_proj (h : IsOrthonormalFrame P v) : ContDiff ℝ 1 P := by
  rw [h.eq_sum_rankOne]
  exact ContDiff.sum fun i _ => contDiff_rankOne (h.contDiff i) (h.contDiff i)

omit [CompleteSpace H] in
/-- `P` fixes the frame. -/
theorem proj_frame (h : IsOrthonormalFrame P v) (s : ℝ) (j : ι) : P s (v j s) = v j s := by
  rw [h.proj_apply]
  simp [orthonormal_iff_ite.1 (h.orthonormal s), ite_smul]

theorem isStarProjection (h : IsOrthonormalFrame P v) (s : ℝ) : IsStarProjection (P s) where
  isIdempotentElem := by
    ext x
    rw [mul_apply_eq_comp, h.proj_apply s x, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h.proj_frame]
  isSelfAdjoint := by
    rw [congrFun h.eq_sum_rankOne s]
    exact isSelfAdjoint_sum _ fun i _ => (isStarProjection_rankOne_self
      ((h.orthonormal s).norm_eq_one i)).isSelfAdjoint

/-- **The transported states are combinations of the frame** with the coefficients `g`. -/
theorem parallelTransport_apply_frame (h : IsOrthonormalFrame P v) (s : ℝ) (j : ι) :
    parallelTransport P s (v j 0) = ∑ i, holonomyMatrix P v s i j • v i s := by
  have h1 := DFunLike.congr_fun (parallelTransport_mul h.contDiff_proj h.isStarProjection s) (v j 0)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h.proj_frame] at h1
  conv_lhs => rw [h1, h.proj_apply]
  rfl

theorem holonomyMatrix_zero (h : IsOrthonormalFrame P v) : holonomyMatrix P v 0 = 1 := by
  ext i j
  simp [holonomyMatrix, Matrix.one_apply, orthonormal_iff_ite.1 (h.orthonormal 0)]

omit [CompleteSpace H] in
/-- The connection is skew-adjoint. -/
theorem conjTranspose_connectionMatrix (h : IsOrthonormalFrame P v) (s : ℝ) :
    (connectionMatrix v s)ᴴ = -connectionMatrix v s := by
  ext i j
  have hd : ∀ k, HasDerivAt (v k) (deriv (v k) s) s := fun k =>
    (((h.contDiff k).differentiable one_ne_zero) s).hasDerivAt
  have h1 := (hd i).inner ℂ (hd j)
  have h2 : HasDerivAt (fun u => ⟪v i u, v j u⟫_ℂ) 0 s := by
    have e : (fun u => ⟪v i u, v j u⟫_ℂ) = fun _ => if i = j then 1 else 0 :=
      funext fun u => orthonormal_iff_ite.1 (h.orthonormal u) i j
    rw [e]
    exact hasDerivAt_const _ _
  simp only [conjTranspose_apply, connectionMatrix, of_apply, Matrix.neg_apply]
  rw [← starRingEnd_apply, inner_conj_symm]
  exact eq_neg_of_add_eq_zero_right (h1.unique h2)

/-- **The equation of the Wilczek–Zee matrix**: `g' = -A g`. -/
theorem hasDerivAt_holonomyMatrix (h : IsOrthonormalFrame P v) (s : ℝ) (i j : ι) :
    HasDerivAt (fun u => holonomyMatrix P v u i j)
      ((-(connectionMatrix v s * holonomyMatrix P v s)) i j) s := by
  have hP := h.contDiff_proj
  have hd : HasDerivAt (v i) (deriv (v i) s) s :=
    (((h.contDiff i).differentiable one_ne_zero) s).hasDerivAt
  have hW : HasDerivAt (fun u => parallelTransport P u (v j 0))
      (transportGenerator P s (parallelTransport P s (v j 0))) s :=
    ((ContinuousLinearMap.apply ℂ H (v j 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_parallelTransport hP s)
  refine (hd.inner ℂ hW).congr_deriv ?_
  -- the generator has no components inside the level
  have hA : ⟪v i s, transportGenerator P s (parallelTransport P s (v j 0))⟫_ℂ = 0 := by
    have hx : P s (parallelTransport P s (v j 0)) = parallelTransport P s (v j 0) := by
      have h1 := DFunLike.congr_fun (parallelTransport_mul hP h.isStarProjection s) (v j 0)
      rw [mul_apply_eq_comp, mul_apply_eq_comp, h.proj_frame] at h1
      exact h1.symm
    have hsym : ∀ y, ⟪v i s, P s y⟫_ℂ = ⟪v i s, y⟫_ℂ := fun y => by
      have h1 := (h.isStarProjection s).isSelfAdjoint.isSymmetric (v i s) y
      simp only [ContinuousLinearMap.coe_coe] at h1
      rw [← h1, h.proj_frame]
    have hd2 := ((hP.differentiable one_ne_zero) s).hasDerivAt
    have h2 := hd2.mul hd2
    rw [show P * P = P from funext fun u => (h.isStarProjection u).isIdempotentElem.eq] at h2
    have h3 := mul_deriv_mul_eq_zero (h.isStarProjection s).isIdempotentElem (hd2.unique h2)
    have h4 := DFunLike.congr_fun h3 (parallelTransport P s (v j 0))
    simp only [mul_apply_eq_comp, hx, _root_.zero_apply] at h4
    rw [transportGenerator, _root_.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hx,
      inner_sub_right, hsym, sub_self]
  rw [hA, zero_add, h.parallelTransport_apply_frame s j, inner_sum, Matrix.neg_apply,
    Matrix.mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_right]
  have hc := congrFun (congrFun (h.conjTranspose_connectionMatrix s) i) l
  simp only [conjTranspose_apply, connectionMatrix, of_apply, Matrix.neg_apply] at hc
  have hc' : ⟪deriv (v i) s, v l s⟫_ℂ = -⟪v i s, deriv (v l) s⟫_ℂ := by
    rwa [← starRingEnd_apply, inner_conj_symm] at hc
  rw [hc', connectionMatrix, of_apply]
  ring

omit [CompleteSpace H] in
/-- Two solutions of `G' = -A G` that start at `1` satisfy `G† G' = 1`, because `A` is
skew-adjoint. -/
private theorem conjTranspose_mul_eq_one (h : IsOrthonormalFrame P v) {G G' : ℝ → Matrix ι ι ℂ}
    (h0 : G 0 = 1) (h0' : G' 0 = 1)
    (hG : ∀ s i j, HasDerivAt (fun u => G u i j) ((-(connectionMatrix v s * G s)) i j) s)
    (hG' : ∀ s i j, HasDerivAt (fun u => G' u i j) ((-(connectionMatrix v s * G' s)) i j) s)
    (s : ℝ) : (G s)ᴴ * G' s = 1 := by
  ext i j
  have hd : ∀ u, HasDerivAt (fun u => ((G u)ᴴ * G' u) i j) 0 u := by
    intro u
    have h1 : HasDerivAt (fun u => ∑ l, (starRingEnd ℂ) (G u l i) * G' u l j)
        (∑ l, ((starRingEnd ℂ) ((-(connectionMatrix v u * G u)) l i) * G' u l j
          + (starRingEnd ℂ) (G u l i) * (-(connectionMatrix v u * G' u)) l j)) u :=
      HasDerivAt.fun_sum fun l _ => ((hG u l i).star).mul (hG' u l j)
    have e : (fun u => ((G u)ᴴ * G' u) i j)
        = fun u => ∑ l, (starRingEnd ℂ) (G u l i) * G' u l j := by
      funext u
      simp [Matrix.mul_apply]
    rw [e]
    refine h1.congr_deriv ?_
    have key : (-(connectionMatrix v u * G u))ᴴ * G' u
        + (G u)ᴴ * -(connectionMatrix v u * G' u) = 0 := by
      rw [conjTranspose_neg, conjTranspose_mul, h.conjTranspose_connectionMatrix, Matrix.mul_neg,
        neg_neg, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
    have h2 := congrFun (congrFun key i) j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib] at h2
    exact h2
  have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s 0
  simpa [h0, h0'] using this

/-- **The equation determines the matrix**: a solution of `G' = -A G` with `G 0 = 1` is the
Wilczek–Zee matrix. -/
theorem eq_holonomyMatrix (h : IsOrthonormalFrame P v) {G : ℝ → Matrix ι ι ℂ} (h0 : G 0 = 1)
    (hG : ∀ s i j, HasDerivAt (fun u => G u i j) ((-(connectionMatrix v s * G s)) i j) s)
    (s : ℝ) : holonomyMatrix P v s = G s := by
  have h1 := h.conjTranspose_mul_eq_one h0 h.holonomyMatrix_zero hG h.hasDerivAt_holonomyMatrix s
  have h2 := mul_eq_one_comm.1 (h.conjTranspose_mul_eq_one h0 h0 hG hG s)
  calc holonomyMatrix P v s = G s * (G s)ᴴ * holonomyMatrix P v s := by rw [h2, Matrix.one_mul]
    _ = G s := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

omit [CompleteSpace H] in
/-- The matrix of the change of frame, `h_ij = ⟨v_i, v'_j⟩`, is unitary. -/
theorem change_frame_mem_unitaryGroup (h : IsOrthonormalFrame P v)
    (h' : IsOrthonormalFrame P v') (s : ℝ) :
    Matrix.of (fun i j => ⟪v i s, v' j s⟫_ℂ) ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  have h1 : P s (v' j s) = v' j s := h'.proj_frame s j
  rw [h.proj_apply] at h1
  have h2 := congrArg (fun x => ⟪v' i s, x⟫_ℂ) h1
  simp only [inner_sum, inner_smul_right, orthonormal_iff_ite.1 (h'.orthonormal s)] at h2
  rw [Matrix.one_apply, ← h2, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [star_apply, of_apply, of_apply, ← starRingEnd_apply, inner_conj_symm, mul_comm]

/-- **Gauge covariance**: in another frame `v' = v h` the matrix is `h(s)† g(s) h(0)`. -/
theorem holonomyMatrix_change_frame (h : IsOrthonormalFrame P v)
    (h' : IsOrthonormalFrame P v') (s : ℝ) :
    holonomyMatrix P v' s = (Matrix.of fun i j => ⟪v i s, v' j s⟫_ℂ)ᴴ * holonomyMatrix P v s
      * Matrix.of fun i j => ⟪v i 0, v' j 0⟫_ℂ := by
  ext i j
  have h0 : v' j 0 = ∑ l, ⟪v l 0, v' j 0⟫_ℂ • v l 0 := by
    rw [← h.proj_apply, h'.proj_apply]
    simp [orthonormal_iff_ite.1 (h'.orthonormal 0), ite_smul]
  rw [Matrix.mul_apply]
  change ⟪v' i s, parallelTransport P s (v' j 0)⟫_ℂ = _
  conv_lhs => rw [h0]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, inner_smul_right, h.parallelTransport_apply_frame, inner_sum, mul_comm,
    Matrix.mul_apply, of_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_smul_right, conjTranspose_apply, of_apply, ← starRingEnd_apply, inner_conj_symm,
    mul_comm]

/-- **The Wilczek–Zee matrix is unitary.** -/
theorem holonomyMatrix_mem_unitaryGroup (h : IsOrthonormalFrame P v) (s : ℝ) :
    holonomyMatrix P v s ∈ unitaryGroup ι ℂ := by
  have hW := star_parallelTransport_mul_self h.contDiff_proj h.isStarProjection s
  have hinner : ∀ x y, ⟪parallelTransport P s x, parallelTransport P s y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_right, ← mul_apply_eq_comp,
      ← ContinuousLinearMap.star_eq_adjoint, hW]
    rfl
  rw [mem_unitaryGroup_iff']
  ext i j
  have h1 := hinner (v i 0) (v j 0)
  rw [orthonormal_iff_ite.1 (h.orthonormal 0)] at h1
  rw [Matrix.one_apply, ← h1, Matrix.mul_apply]
  conv_rhs => rw [h.parallelTransport_apply_frame s i, sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left, star_apply, ← starRingEnd_apply]
  rfl

/-- **For a closed loop the eigenvalues of the Wilczek–Zee matrix do not depend on the frame**:
two frames that both return to their initial vectors give matrices with the same characteristic
polynomial, hence also the same trace. -/
theorem charpoly_holonomyMatrix_of_loop (h : IsOrthonormalFrame P v)
    (h' : IsOrthonormalFrame P v') {s : ℝ} (hv : ∀ i, v i s = v i 0)
    (hv' : ∀ i, v' i s = v' i 0) :
    (holonomyMatrix P v' s).charpoly = (holonomyMatrix P v s).charpoly := by
  rw [h.holonomyMatrix_change_frame h']
  have e : (Matrix.of fun i j => ⟪v i s, v' j s⟫_ℂ)
      = Matrix.of fun i j => ⟪v i 0, v' j 0⟫_ℂ := by
    simp only [hv, hv']
  rw [e]
  have hh := h.change_frame_mem_unitaryGroup h' 0
  set M := Matrix.of fun i j => ⟪v i 0, v' j 0⟫_ℂ
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
    show M * Mᴴ = 1 from mem_unitaryGroup_iff.1 hh, Matrix.mul_one]

/-- **For a single state the Wilczek–Zee matrix is Berry's phase factor** `exp(iγ)`. -/
theorem holonomyMatrix_eq_exp_berryPhase {P : ℝ → H →L[ℂ] H} {n : ℝ → H}
    (h : IsOrthonormalFrame P fun _ : Fin 1 => n) (s : ℝ) :
    holonomyMatrix P (fun _ : Fin 1 => n) s 0 0 = Complex.exp (Complex.I * berryPhase n s) := by
  have hn : ContDiff ℝ 1 n := h.contDiff 0
  set G : ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
    fun u => Matrix.of fun _ _ => Complex.exp (Complex.I * berryPhase n u) with hG
  have hre : ∀ u, ⟪n u, deriv n u⟫_ℂ = ((⟪n u, deriv n u⟫_ℂ).im : ℂ) * Complex.I := by
    intro u
    have h1 := congrFun (congrFun (h.conjTranspose_connectionMatrix u) 0) 0
    simp only [conjTranspose_apply, connectionMatrix, of_apply, Matrix.neg_apply] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at h2
    have h3 : (⟪n u, deriv n u⟫_ℂ).re = 0 := by linarith
    refine Complex.ext ?_ ?_ <;> simp [h3]
  have e := h.eq_holonomyMatrix (G := G) (by
    ext i j
    rw [Subsingleton.elim i j]
    simp [hG, berryPhase])
    (fun u i j => by
      have h1 := ((hasDerivAt_berryPhase hn u).ofReal_comp.const_mul Complex.I).cexp
      refine h1.congr_deriv ?_
      simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one, connectionMatrix, of_apply,
        hG]
      conv_rhs => rw [hre u]
      push_cast
      ring) s
  rw [e]
  rfl

end IsOrthonormalFrame

end PhysicsMath.QuantumMechanics.AdiabaticTheorem
