module

public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import PhysicsMath.Mathematics.MatrixCalculus
public import PhysicsMath.Mathematics.MatrixFieldCalculus

/-!
# The Chern integral of a smooth periodic family of projections on the torus

For a smooth family `P(k)` of idempotent matrices, `2π`-periodic in both variables, the integral
`(1 / 2πi) ∫∫ tr (P [∂₁P, ∂₂P])` is an integer: the first Chern number of the bundle of the ranges
of `P`. The proof uses neither differential equations nor bundles. The plane is covered by a grid
of squares, each of which carries a smooth frame `V` of the range of `P`; on a square the integrand
is the curl of the connection `tr (W ∂V)`, where `W` is the left inverse of `V`, and the transition
functions of the frames cancel in the product of all `exp (∮ tr (W ∂V))`.
Pure analysis; no physical assumption is used.

## Main definitions
- `projectionCurvature P`: `tr (P [∂₁P, ∂₂P])`
- `chernIntegral P`: `(1 / 2πi) ∫₀^{2π} ∫₀^{2π} tr (P [∂₁P, ∂₂P])`
- `IsPeriodicIdempotent P`: `P` is a `C²` family of idempotents with period `2π` in both variables
- `ProjectionFrame P U r`: a smooth frame of the range of `P` on the open set `U`

## Main results
- `ProjectionFrame.curvature_eq`: `tr (P [∂₁P, ∂₂P]) = ∂₁A₂ - ∂₂A₁` with `A_i = tr (W ∂_i V)`
- `IsPeriodicIdempotent.exists_frame`: there are frames around every point
- `ProjectionFrame.integral_curvature`: Stokes' theorem on a rectangle
- `IsPeriodicIdempotent.exists_chernIntegral_eq`: **the Chern integral is an integer**
- `chernIntegral_eq_zero_of_frame`: it vanishes if there is a periodic frame on the whole plane
- `chernIntegral_eq_of_continuousOn`: it is constant along continuous families
-/

@[expose] public section

open Matrix MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace PhysicsMath.Mathematics

variable {n : Type*} [Fintype n]

/-- The curvature `tr (P [∂₁P, ∂₂P])` of a family of projections. -/
noncomputable def projectionCurvature (P : ℝ × ℝ → Matrix n n ℂ) (k : ℝ × ℝ) : ℂ :=
  (P k * (matrixDeriv (1, 0) P k * matrixDeriv (0, 1) P k
    - matrixDeriv (0, 1) P k * matrixDeriv (1, 0) P k)).trace

/-- The **Chern integral** `(1 / 2πi) ∫₀^{2π} ∫₀^{2π} tr (P [∂₁P, ∂₂P])`. -/
noncomputable def chernIntegral (P : ℝ × ℝ → Matrix n n ℂ) : ℂ :=
  (2 * π * Complex.I)⁻¹ * ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
    projectionCurvature P (x, y)

/-- A `C²` family of idempotent matrices with period `2π` in both variables. -/
structure IsPeriodicIdempotent (P : ℝ × ℝ → Matrix n n ℂ) : Prop where
  /-- The entries of `P` are twice continuously differentiable. -/
  smooth : ∀ k, SmoothMatrixAt 2 P k
  /-- `P(k)² = P(k)`. -/
  idem : ∀ k, P k * P k = P k
  /-- Period `2π` in the first variable. -/
  periodic_fst : ∀ k, P (k + (2 * π, 0)) = P k
  /-- Period `2π` in the second variable. -/
  periodic_snd : ∀ k, P (k + (0, 2 * π)) = P k

/-- A smooth frame of the range of `P` on the open set `U`: a matrix `V` of `r` columns with a left
inverse `W` such that `V W = P`. -/
structure ProjectionFrame (P : ℝ × ℝ → Matrix n n ℂ) (U : Set (ℝ × ℝ)) (r : ℕ) where
  /-- The frame: its columns are a basis of the range of `P`. -/
  V : ℝ × ℝ → Matrix n (Fin r) ℂ
  /-- The left inverse of the frame. -/
  W : ℝ × ℝ → Matrix (Fin r) n ℂ
  /-- The domain of the frame is open. -/
  isOpen : IsOpen U
  /-- The frame is `C²`. -/
  smooth_V : ∀ k ∈ U, SmoothMatrixAt 2 V k
  /-- The left inverse is `C²`. -/
  smooth_W : ∀ k ∈ U, SmoothMatrixAt 2 W k
  /-- `W V = 1`. -/
  left_inv : ∀ k ∈ U, W k * V k = 1
  /-- `V W = P`. -/
  proj : ∀ k ∈ U, V k * W k = P k

/-- The algebraic identity behind `tr (P [∂P, ∂P]) = curl (tr (W ∂V))`. -/
theorem trace_mul_commutator_of_frame {r : Type*} [Fintype r] [DecidableEq r]
    (V Vx Vy : Matrix n r ℂ) (W Wx Wy : Matrix r n ℂ) (h : W * V = 1)
    (hx : Wx * V = -(W * Vx)) (hy : Wy * V = -(W * Vy)) :
    (V * W * ((Vx * W + V * Wx) * (Vy * W + V * Wy)
        - (Vy * W + V * Wy) * (Vx * W + V * Wx))).trace
      = (Wx * Vy).trace - (Wy * Vx).trace := by
  have key : ∀ (Vx Vy : Matrix n r ℂ) (Wx Wy : Matrix r n ℂ), Wx * V = -(W * Vx) →
      Wy * V = -(W * Vy) →
      (V * W * ((Vx * W + V * Wx) * (Vy * W + V * Wy))).trace
        = (W * Vx * (W * Vy)).trace + (Wx * Vy).trace := by
    intro Vx Vy Wx Wy hx hy
    set B := W * Vx * W + Wx with hB
    have h1 : V * W * (Vx * W + V * Wx) = V * B := by
      have : V * W * (V * Wx) = V * Wx := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc W, h, Matrix.one_mul]
      rw [Matrix.mul_add, this, hB, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
    have h2 : B * V = 0 := by
      rw [hB, Matrix.add_mul, Matrix.mul_assoc (W * Vx), h, Matrix.mul_one, hx, add_neg_cancel]
    have h3 : (Vy * W + V * Wy) * V = Vy - V * (W * Vy) := by
      rw [Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_one, Matrix.mul_assoc, hy,
        Matrix.mul_neg, sub_eq_add_neg]
    calc (V * W * ((Vx * W + V * Wx) * (Vy * W + V * Wy))).trace
        = (V * (B * (Vy * W + V * Wy))).trace := by
          rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc]
      _ = (B * (Vy * W + V * Wy) * V).trace := Matrix.trace_mul_comm _ _
      _ = (B * Vy).trace := by
          rw [Matrix.mul_assoc, h3, Matrix.mul_sub, ← Matrix.mul_assoc B V, h2, Matrix.zero_mul,
            sub_zero]
      _ = (W * Vx * (W * Vy)).trace + (Wx * Vy).trace := by
          rw [hB, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc (W * Vx)]
  rw [Matrix.mul_sub, Matrix.trace_sub, key Vx Vy Wx Wy hx hy, key Vy Vx Wy Wx hy hx,
    Matrix.trace_mul_comm (W * Vx)]
  ring

/-- A matrix is zero if it is idempotent and its trace vanishes. -/
theorem eq_zero_of_idempotent_of_trace_eq_zero [DecidableEq n] {Q : Matrix n n ℂ}
    (h : Q * Q = Q) (ht : Q.trace = 0) : Q = 0 := by
  have hi : IsIdempotentElem (Q.mulVecLin : Module.End ℂ (n → ℂ)) := by
    refine (Module.End.mul_eq_comp _ _).trans ?_
    rw [← Matrix.mulVecLin_mul, h]
  have := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hi).1
    (by rw [Matrix.trace_mulVecLin_eq, ht])
  refine Matrix.toLin'.injective ?_
  rw [Matrix.toLin'_apply', this, map_zero]

/-- An idempotent matrix factors as `V W` with `W V = 1`, and its trace is the number of columns
of `V`. -/
theorem exists_factorization_of_idempotent [DecidableEq n] {Q : Matrix n n ℂ} (h : Q * Q = Q) :
    ∃ (r : ℕ) (V : Matrix n (Fin r) ℂ) (W : Matrix (Fin r) n ℂ),
      V * W = Q ∧ W * V = 1 ∧ Q.trace = r := by
  set f := Q.mulVecLin with hf
  have hff : f ∘ₗ f = f := by rw [hf, ← Matrix.mulVecLin_mul, h]
  set b := Module.finBasis ℂ (LinearMap.range f)
  set r := Module.finrank ℂ (LinearMap.range f)
  set i : (Fin r → ℂ) →ₗ[ℂ] (n → ℂ) := (LinearMap.range f).subtype ∘ₗ b.equivFun.symm.toLinearMap
  set p : (n → ℂ) →ₗ[ℂ] (Fin r → ℂ) := b.equivFun.toLinearMap ∘ₗ f.rangeRestrict
  have hip : i ∘ₗ p = f := by
    refine LinearMap.ext fun x => ?_
    simp [i, p]
  have hpi : p ∘ₗ i = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    have hx : f.rangeRestrict (b.equivFun.symm x : n → ℂ) = b.equivFun.symm x := by
      obtain ⟨y, hy⟩ := (b.equivFun.symm x).2
      refine Subtype.ext ?_
      change f _ = _
      rw [← hy]
      exact congr($hff y)
    change b.equivFun (f.rangeRestrict (b.equivFun.symm x : n → ℂ)) = x
    rw [hx, LinearEquiv.apply_symm_apply]
  have hVW : LinearMap.toMatrix' i * LinearMap.toMatrix' p = Q := by
    rw [← LinearMap.toMatrix'_comp, hip, hf, Matrix.toMatrix'_mulVecLin]
  have hWV : LinearMap.toMatrix' p * LinearMap.toMatrix' i = 1 := by
    rw [← LinearMap.toMatrix'_comp, hpi, LinearMap.toMatrix'_id]
  refine ⟨r, _, _, hVW, hWV, ?_⟩
  rw [← hVW, Matrix.trace_mul_comm, hWV, Matrix.trace_one, Fintype.card_fin]

namespace IsPeriodicIdempotent

variable {P : ℝ × ℝ → Matrix n n ℂ}

theorem continuous_apply (hP : IsPeriodicIdempotent P) (i j : n) : Continuous fun k => P k i j :=
  continuous_iff_continuousAt.2 fun k => (hP.smooth k).continuousAt i j

theorem continuous_matrixDeriv (hP : IsPeriodicIdempotent P) (e : ℝ × ℝ) (i j : n) :
    Continuous fun k => matrixDeriv e P k i j :=
  continuous_iff_continuousAt.2 fun k =>
    ((hP.smooth k).of_le one_le_two).continuousAt_matrixDeriv i j

theorem continuous_curvature (hP : IsPeriodicIdempotent P) :
    Continuous (projectionCurvature P) := by
  have h : ∀ e, Continuous (matrixDeriv e P) := fun e =>
    continuous_matrix (hP.continuous_matrixDeriv e)
  have h0 : Continuous P := continuous_matrix hP.continuous_apply
  exact (h0.matrix_mul (((h _).matrix_mul (h _)).sub ((h _).matrix_mul (h _)))).matrix_trace

theorem curvature_add_period (_hP : IsPeriodicIdempotent P) {τ : ℝ × ℝ}
    (hτ : ∀ k, P (k + τ) = P k) (k : ℝ × ℝ) :
    projectionCurvature P (k + τ) = projectionCurvature P k := by
  have h : ∀ e, matrixDeriv e P (k + τ) = matrixDeriv e P k := by
    intro e
    ext i j
    have := fderiv_comp_add_right τ (𝕜 := ℝ) (f := fun x => P x i j) (x := k)
    simp only [hτ] at this
    rw [matrixDeriv_apply, matrixDeriv_apply, this]
  rw [projectionCurvature, projectionCurvature, h, h, hτ]

/-- The integral of the curvature does not depend on the choice of the period square. -/
theorem integral_curvature_period (hP : IsPeriodicIdempotent P) (a b : ℝ) :
    (∫ x in a..a + 2 * π, ∫ y in b..b + 2 * π, projectionCurvature P (x, y))
      = ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, projectionCurvature P (x, y) := by
  have h1 : ∀ x, Function.Periodic (fun y => projectionCurvature P (x, y)) (2 * π) := by
    intro x y
    have := hP.curvature_add_period hP.periodic_snd (x, y)
    simpa using this
  have h2 : ∀ x, (∫ y in b..b + 2 * π, projectionCurvature P (x, y))
      = ∫ y in (0 : ℝ)..2 * π, projectionCurvature P (x, y) := by
    intro x
    simpa using (h1 x).intervalIntegral_add_eq b 0
  have h3 : Function.Periodic
      (fun x => ∫ y in (0 : ℝ)..2 * π, projectionCurvature P (x, y)) (2 * π) := by
    intro x
    refine intervalIntegral.integral_congr fun y _ => ?_
    have := hP.curvature_add_period hP.periodic_fst (x, y)
    simpa using this
  simp only [h2]
  simpa using h3.intervalIntegral_add_eq a 0

/-- The rank of `P(k)` does not depend on `k`. -/
theorem trace_eq [DecidableEq n] (hP : IsPeriodicIdempotent P) (k k' : ℝ × ℝ) :
    (P k).trace = (P k').trace := by
  have h : ∀ k, ∃ r : ℕ, (P k).trace = r := fun k => by
    obtain ⟨r, _, _, _, _, h⟩ := exists_factorization_of_idempotent (hP.idem k)
    exact ⟨r, h⟩
  choose r hr using h
  have hc : Continuous r := by
    rw [Nat.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have : (Nat.cast ∘ r : ℝ × ℝ → ℝ) = fun k => (P k).trace.re :=
      funext fun k => by simp [hr k]
    rw [this]
    exact Complex.continuous_re.comp (continuous_matrix hP.continuous_apply).matrix_trace
  rw [hr, hr, hc.isConst_of_preconnectedSpace k k']

/-- **Local frames**: if `P` has rank `r`, then around every point there is a smooth frame. It is
`V = P V₀`, where the columns of `V₀` are a basis of the range of `P(k₀)`. -/
theorem exists_frame [DecidableEq n] (hP : IsPeriodicIdempotent P) {r : ℕ}
    (hr : (P 0).trace = r) (k₀ : ℝ × ℝ) :
    ∃ U : Set (ℝ × ℝ), k₀ ∈ U ∧ Nonempty (ProjectionFrame P U r) := by
  obtain ⟨r', V₀, W₀, hVW, hWV, htr⟩ := exists_factorization_of_idempotent (hP.idem k₀)
  obtain rfl : r' = r := by
    rw [hP.trace_eq k₀ 0, hr] at htr
    exact_mod_cast htr.symm
  set G : ℝ × ℝ → Matrix (Fin r') (Fin r') ℂ := fun k => W₀ * P k * V₀ with hG
  have hGs : ∀ k, SmoothMatrixAt 2 G k := fun k =>
    ((smoothMatrixAt_const W₀).mul (hP.smooth k)).mul (smoothMatrixAt_const V₀)
  have hGc : Continuous fun k => (G k).det :=
    continuous_iff_continuousAt.2 fun k => (hGs k).det.continuousAt
  have hVs : ∀ k, SmoothMatrixAt 2 (fun k => P k * V₀) k := fun k =>
    (hP.smooth k).mul (smoothMatrixAt_const V₀)
  set U := {k | (G k).det ≠ 0}
  have h0 : k₀ ∈ U := by
    have : G k₀ = 1 := by
      simp only [hG, ← hVW]
      rw [← Matrix.mul_assoc W₀, hWV, Matrix.one_mul, hWV]
    simp [U, this]
  have hleft : ∀ k ∈ U, (G k)⁻¹ * (W₀ * P k) * (P k * V₀) = 1 := by
    intro k hk
    have : (G k)⁻¹ * (W₀ * P k) * (P k * V₀) = (G k)⁻¹ * G k := by
      simp only [hG, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P k) (P k), hP.idem]
    rw [this, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hk)]
  refine ⟨U, h0, ⟨⟨fun k => P k * V₀, fun k => (G k)⁻¹ * (W₀ * P k),
    isOpen_ne_fun hGc continuous_const, fun k _ => hVs k, fun k hk => ?_, hleft, fun k hk => ?_⟩⟩⟩
  · exact ((hGs k).inv hk).mul ((smoothMatrixAt_const W₀).mul (hP.smooth k))
  · set Q := P k * V₀ * ((G k)⁻¹ * (W₀ * P k)) with hQ
    have hPQ : P k * Q = Q := by
      simp only [hQ, ← Matrix.mul_assoc, hP.idem]
    have hQP : Q * P k = Q := by
      simp only [hQ, Matrix.mul_assoc, hP.idem]
    have hQQ : Q * Q = Q := by
      conv_lhs => rw [hQ]
      rw [Matrix.mul_assoc (P k * V₀), ← Matrix.mul_assoc _ (P k * V₀), hleft k hk,
        Matrix.one_mul]
    have htrQ : Q.trace = r' := by
      rw [hQ, Matrix.trace_mul_comm, hleft k hk, Matrix.trace_one, Fintype.card_fin]
    have : P k - Q = 0 := by
      refine eq_zero_of_idempotent_of_trace_eq_zero ?_ ?_
      · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP.idem, hPQ, hQP, hQQ, sub_self,
          sub_zero]
      · rw [Matrix.trace_sub, htrQ, hP.trace_eq k 0, hr, sub_self]
    exact (sub_eq_zero.1 this).symm

end IsPeriodicIdempotent

namespace ProjectionFrame

variable {P : ℝ × ℝ → Matrix n n ℂ} {U U' : Set (ℝ × ℝ)} {r : ℕ} {k e : ℝ × ℝ}

/-- The connection `A_e = tr (W ∂_e V)` of a frame in the direction `e`. -/
noncomputable def connection (F : ProjectionFrame P U r) (e k : ℝ × ℝ) : ℂ :=
  (F.W k * matrixDeriv e F.V k).trace

theorem smooth_matrixDeriv_V (F : ProjectionFrame P U r) (hk : k ∈ U) :
    SmoothMatrixAt 1 (matrixDeriv e F.V) k :=
  SmoothMatrixAt.matrixDeriv (N := 1) (by rw [one_add_one_eq_two]; exact F.smooth_V k hk)

theorem contDiffAt_connection (F : ProjectionFrame P U r) (hk : k ∈ U) :
    ContDiffAt ℝ 1 (F.connection e) k :=
  (((F.smooth_W k hk).of_le one_le_two).mul (F.smooth_matrixDeriv_V hk)).trace

/-- **The curvature is the curl of the connection**: `tr (P [∂₁P, ∂₂P]) = ∂₁A₂ - ∂₂A₁`. -/
theorem curvature_eq (F : ProjectionFrame P U r) (hk : k ∈ U) :
    projectionCurvature P k
      = fderiv ℝ (F.connection (0, 1)) k (1, 0) - fderiv ℝ (F.connection (1, 0)) k (0, 1) := by
  have hU := F.isOpen.mem_nhds hk
  have hV : ∀ i j, DifferentiableAt ℝ (fun x => F.V x i j) k :=
    (F.smooth_V k hk).differentiableAt two_ne_zero
  have hW : ∀ i j, DifferentiableAt ℝ (fun x => F.W x i j) k :=
    (F.smooth_W k hk).differentiableAt two_ne_zero
  have hDV : ∀ e i j, DifferentiableAt ℝ (fun x => matrixDeriv e F.V x i j) k := fun e =>
    (F.smooth_matrixDeriv_V hk).differentiableAt one_ne_zero
  have hP : ∀ e, matrixDeriv e P k
      = matrixDeriv e F.V k * F.W k + F.V k * matrixDeriv e F.W k := by
    intro e
    rw [← matrixDeriv_mul hV hW]
    exact matrixDeriv_congr (eventually_of_mem hU fun x hx => (F.proj x hx).symm)
  have hWV : ∀ e, matrixDeriv e F.W k * F.V k = -(F.W k * matrixDeriv e F.V k) := by
    intro e
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← matrixDeriv_mul hW hV]
    rw [matrixDeriv_congr (M' := fun _ => (1 : Matrix (Fin r) (Fin r) ℂ))
      (eventually_of_mem hU fun x hx => F.left_inv x hx), matrixDeriv_const]
  have hA : ∀ e f, fderiv ℝ (F.connection e) k f
      = (matrixDeriv f F.W k * matrixDeriv e F.V k).trace
        + (F.W k * matrixDeriv f (matrixDeriv e F.V) k).trace := by
    intro e f
    have h := (((F.smooth_W k hk).of_le one_le_two).mul
      (F.smooth_matrixDeriv_V (e := e) hk)).differentiableAt one_ne_zero
    change fderiv ℝ (fun x => (F.W x * matrixDeriv e F.V x).trace) k f = _
    rw [fderiv_trace h, matrixDeriv_mul hW (hDV e), Matrix.trace_add]
  rw [projectionCurvature, hA, hA, matrixDeriv_comm (F.smooth_V k hk), ← F.proj k hk, hP, hP,
    trace_mul_commutator_of_frame _ _ _ _ _ _ (F.left_inv k hk) (hWV _) (hWV _)]
  ring

theorem continuousOn_connection (F : ProjectionFrame P U r) :
    ContinuousOn (F.connection e) U := fun _ hk =>
  (F.contDiffAt_connection hk).continuousAt.continuousWithinAt

/-- **Stokes' theorem** for the curvature on a rectangle on which there is a frame. -/
theorem integral_curvature (F : ProjectionFrame P U r) {a₁ b₁ a₂ b₂ : ℝ}
    (h : uIcc a₁ b₁ ×ˢ uIcc a₂ b₂ ⊆ U) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, projectionCurvature P (x, y))
      = (∫ x in a₁..b₁, F.connection (1, 0) (x, a₂))
        + (∫ y in a₂..b₂, F.connection (0, 1) (b₁, y))
        - (∫ x in a₁..b₁, F.connection (1, 0) (x, b₂))
        - (∫ y in a₂..b₂, F.connection (0, 1) (a₁, y)) := by
  have hf : ∀ e, ∀ k ∈ U, HasFDerivAt (F.connection e) (fderiv ℝ (F.connection e) k) k :=
    fun e k hk => ((F.contDiffAt_connection hk).differentiableAt one_ne_zero).hasFDerivAt
  have hsub : Ioo (min a₁ b₁) (max a₁ b₁) ×ˢ Ioo (min a₂ b₂) (max a₂ b₂) \ ∅ ⊆ U := by
    refine sdiff_subset.trans (Subset.trans ?_ h)
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hcont : ∀ e v, ContinuousOn (fun k => fderiv ℝ (F.connection e) k v) U := fun e v k hk =>
    (((F.contDiffAt_connection hk).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have key := integral2_divergence_prod_of_hasFDerivAt_off_countable
    (F.connection (0, 1)) (fun k => -F.connection (1, 0) k)
    (fderiv ℝ (F.connection (0, 1))) (fun k => -fderiv ℝ (F.connection (1, 0)) k)
    a₁ a₂ b₁ b₂ ∅ countable_empty (F.continuousOn_connection.mono h)
    (F.continuousOn_connection.mono h).neg (fun k hk => hf _ k (hsub hk))
    (fun k hk => (hf _ k (hsub ⟨hk.1, hk.2⟩)).neg)
    (((hcont _ _).add (hcont (1, 0) (0, 1)).neg |>.mono h).integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc))
  have hcurv : (∫ x in a₁..b₁, ∫ y in a₂..b₂, projectionCurvature P (x, y))
      = ∫ x in a₁..b₁, ∫ y in a₂..b₂, fderiv ℝ (F.connection (0, 1)) (x, y) (1, 0)
        + (-fderiv ℝ (F.connection (1, 0)) (x, y)) (0, 1) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    refine intervalIntegral.integral_congr fun y hy => ?_
    simp only [_root_.neg_apply, ← sub_eq_add_neg]
    exact F.curvature_eq (h ⟨hx, hy⟩)
  rw [hcurv, key]
  simp only [intervalIntegral.integral_neg]
  ring

/-- A frame shifted by a period of `P`. -/
def shift (F : ProjectionFrame P U r) (τ : ℝ × ℝ) (hτ : ∀ k, P (k + τ) = P k) :
    ProjectionFrame P ((fun k => k - τ) ⁻¹' U) r where
  V k := F.V (k - τ)
  W k := F.W (k - τ)
  isOpen := F.isOpen.preimage (continuous_id.sub continuous_const)
  smooth_V k hk i j := by
    exact (F.smooth_V _ hk i j).comp k (contDiffAt_id.sub contDiffAt_const)
  smooth_W k hk i j := by
    exact (F.smooth_W _ hk i j).comp k (contDiffAt_id.sub contDiffAt_const)
  left_inv k hk := F.left_inv _ hk
  proj k hk := by rw [F.proj _ hk, ← hτ, sub_add_cancel]

theorem connection_shift (F : ProjectionFrame P U r) (τ : ℝ × ℝ) (hτ : ∀ k, P (k + τ) = P k)
    (e k : ℝ × ℝ) : (F.shift τ hτ).connection e k = F.connection e (k - τ) := by
  have : matrixDeriv e (F.shift τ hτ).V k = matrixDeriv e F.V (k - τ) := by
    ext i j
    rw [matrixDeriv_apply, matrixDeriv_apply]
    exact congr($(fderiv_comp_sub τ (f := fun x => F.V x i j) (x := k)) e)
  rw [connection, this]
  rfl

/-- The transition matrix from the frame `F` to the frame `F'`: `V' = V g`. -/
def transition (F : ProjectionFrame P U r) (F' : ProjectionFrame P U' r) (k : ℝ × ℝ) :
    Matrix (Fin r) (Fin r) ℂ := F.W k * F'.V k

theorem V_mul_transition (F : ProjectionFrame P U r) (F' : ProjectionFrame P U' r) (hk : k ∈ U)
    (hk' : k ∈ U') : F.V k * F.transition F' k = F'.V k := by
  rw [transition, ← Matrix.mul_assoc, F.proj k hk, ← F'.proj k hk', Matrix.mul_assoc,
    F'.left_inv k hk', Matrix.mul_one]

theorem transition_mul_transition (F : ProjectionFrame P U r) (F' : ProjectionFrame P U' r)
    (hk : k ∈ U) (hk' : k ∈ U') : F.transition F' k * F'.transition F k = 1 := by
  rw [show F'.transition F k = F'.W k * F.V k from rfl, transition, Matrix.mul_assoc,
    ← Matrix.mul_assoc (F'.V k), F'.proj k hk', ← F.proj k hk, Matrix.mul_assoc,
    F.left_inv k hk, Matrix.mul_one, F.left_inv k hk]

/-- **Change of frame**: `A' = A + tr (g⁻¹ ∂g)` for `V' = V g`. -/
theorem connection_eq_add (F : ProjectionFrame P U r) (F' : ProjectionFrame P U' r) (hk : k ∈ U)
    (hk' : k ∈ U') :
    F'.connection e k = F.connection e k
      + (F'.transition F k * matrixDeriv e (F.transition F') k).trace := by
  have hg : SmoothMatrixAt 2 (F.transition F') k := (F.smooth_W k hk).mul (F'.smooth_V k hk')
  have hV : matrixDeriv e F'.V k
      = matrixDeriv e F.V k * F.transition F' k + F.V k * matrixDeriv e (F.transition F') k := by
    rw [← matrixDeriv_mul ((F.smooth_V k hk).differentiableAt two_ne_zero)
      (hg.differentiableAt two_ne_zero)]
    refine matrixDeriv_congr ?_
    filter_upwards [F.isOpen.mem_nhds hk, F'.isOpen.mem_nhds hk'] with x hx hx'
    exact (F.V_mul_transition F' hx hx').symm
  have hW : F'.W k = F'.transition F k * F.W k := by
    rw [transition, Matrix.mul_assoc, F.proj k hk, ← F'.proj k hk', ← Matrix.mul_assoc,
      F'.left_inv k hk', Matrix.one_mul]
  have hWV : F'.W k * F.V k = F'.transition F k := rfl
  rw [connection, connection, hV, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc (F'.W k)
    (F.V k), hWV]
  congr 1
  rw [hW, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    F.transition_mul_transition F' hk hk', Matrix.one_mul]

end ProjectionFrame

/-- **Jacobi's formula** for an invertible complex matrix function: `(det g)' = det g · tr (h g')`
with `h g = 1`. -/
theorem hasDerivAt_det_of_mul_eq_one {r : ℕ} {g : ℝ → Matrix (Fin r) (Fin r) ℂ}
    {g' h : Matrix (Fin r) (Fin r) ℂ} {t : ℝ} (hg : ∀ i j, HasDerivAt (fun s => g s i j) (g' i j) t)
    (hh : h * g t = 1) :
    HasDerivAt (fun s => (g s).det) ((g t).det * (h * g').trace) t := by
  have h1 : ∀ i j, HasDerivAt (fun s => (h * g (t + s)) i j) ((h * g') i j) 0 := by
    intro i j
    simp only [Matrix.mul_apply]
    refine HasDerivAt.fun_sum fun l _ => HasDerivAt.const_mul _ ?_
    have := hg l j
    rw [← add_zero t] at this
    exact this.comp_const_add t 0
  have h2 := (hasDerivAt_det_of_eq_one h1 (by simpa using hh)).const_mul (g t).det
  have h3 : (fun s => (g t).det * (h * g (t + s)).det) = fun s => (g (t + s)).det := by
    funext s
    have : (g t).det * h.det = 1 := by
      rw [mul_comm, ← Matrix.det_mul, hh, Matrix.det_one]
    rw [Matrix.det_mul, ← mul_assoc, this, one_mul]
  rw [h3] at h2
  rw [← sub_self t] at h2
  simpa using h2.comp_sub_const t t

/-- The integral of `tr (h g')` along an interval is a logarithm of `det g`. -/
theorem exp_integral_trace_eq {r : ℕ} {g g' h : ℝ → Matrix (Fin r) (Fin r) ℂ} {L : ℝ}
    (hg : ∀ t ∈ uIcc 0 L, ∀ i j, HasDerivAt (fun s => g s i j) (g' t i j) t)
    (hh : ∀ t ∈ uIcc 0 L, h t * g t = 1)
    (hc : ContinuousOn (fun t => (h t * g' t).trace) (uIcc 0 L)) :
    Complex.exp (∫ t in (0 : ℝ)..L, (h t * g' t).trace) * (g 0).det = (g L).det := by
  set a := fun t => (h t * g' t).trace with ha
  set I := fun t => ∫ s in (0 : ℝ)..t, a s with hI
  have hIc : ContinuousOn I (uIcc 0 L) :=
    intervalIntegral.continuousOn_primitive_interval (hc.integrableOn_compact isCompact_uIcc)
  have hdet : ∀ t ∈ uIcc 0 L, HasDerivAt (fun s => (g s).det) ((g t).det * a t) t := fun t ht =>
    hasDerivAt_det_of_mul_eq_one (hg t ht) (hh t ht)
  have hsub : ∀ t ∈ Ioo (min 0 L) (max 0 L), uIcc 0 L ∈ 𝓝 t := fun t ht =>
    Icc_mem_nhds ht.1 ht.2
  have hIc' : ∀ t ∈ Ioo (min 0 L) (max 0 L), HasDerivAt I (a t) t := by
    intro t ht
    have htm : t ∈ uIcc 0 L := Ioo_subset_Icc_self ht
    exact intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (uIcc_subset_uIcc_left htm)).intervalIntegrable)
      ((hc.mono (Ioo_subset_Icc_self)).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hc.continuousAt (hsub t ht))
  set f := fun t => Complex.exp (-I t) * (g t).det with hf
  have hfc : ContinuousOn f (uIcc 0 L) :=
    (Complex.continuous_exp.comp_continuousOn hIc.neg).mul fun t ht =>
      (hdet t ht).continuousAt.continuousWithinAt
  have hf' : ∀ t ∈ Ioo (min 0 L) (max 0 L), HasDerivAt f 0 t := by
    intro t ht
    have := ((hIc' t ht).neg.cexp).mul (hdet t (Ioo_subset_Icc_self ht))
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have key : f L = f 0 := by
    rcases eq_or_ne 0 L with h0 | h0
    · rw [← h0]
    have hlt : min 0 L < max 0 L := min_lt_max.2 h0
    have hconst : ∀ x ∈ Icc (min 0 L) (max 0 L), f x = f (min 0 L) := by
      refine constant_of_has_deriv_right_zero hfc fun t ht => ?_
      rcases eq_or_lt_of_le ht.1 with h1 | h1
      · rw [← h1]
        refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo (min 0 L) (max 0 L))
          (fun x hx => (hf' x hx).differentiableAt.differentiableWithinAt)
          ((hfc _ (left_mem_Icc.2 hlt.le)).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hlt) ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hlt] with x hx using (hf' x hx).deriv.symm
      · exact (hf' t ⟨h1, ht.2⟩).hasDerivWithinAt
    rw [hconst L right_mem_uIcc, hconst 0 left_mem_uIcc]
  have h0 : I 0 = 0 := intervalIntegral.integral_same
  simp only [hf, h0, neg_zero, Complex.exp_zero, one_mul] at key
  change Complex.exp (I L) * _ = _
  rw [← key, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- A left inverse `Ψ` of a basis of the range of the idempotent `Q`, chosen once for every matrix
`Q`. It is used to compare frames at the corners of a grid. -/
noncomputable def coframe (r : ℕ) (Q : Matrix n n ℂ) : Matrix (Fin r) n ℂ :=
  open Classical in
  if h : ∃ Ψ : Matrix (Fin r) n ℂ, ∃ Φ : Matrix n (Fin r) ℂ, Φ * Ψ = Q ∧ Ψ * Φ = 1 then
    h.choose else 0

namespace ProjectionFrame

variable {P : ℝ × ℝ → Matrix n n ℂ} {U U' : Set (ℝ × ℝ)} {r : ℕ} {p e : ℝ × ℝ} {L : ℝ}

/-- The determinant of the frame at `k` with respect to the reference basis of the range
of `P(k)`. -/
noncomputable def cornerDet (F : ProjectionFrame P U r) (k : ℝ × ℝ) : ℂ :=
  (coframe r (P k) * F.V k).det

/-- The quantity attached to the edge from `p` to `p + L e`:
`exp (-∫ A) · det(q) / det(p)`. It does not depend on the frame. -/
noncomputable def edgeValue (F : ProjectionFrame P U r) (p e : ℝ × ℝ) (L : ℝ) : ℂ :=
  Complex.exp (-∫ t in (0 : ℝ)..L, F.connection e (p + t • e))
    * F.cornerDet (p + L • e) / F.cornerDet p

theorem cornerDet_ne_zero [DecidableEq n] (F : ProjectionFrame P U r) {k : ℝ × ℝ} (hk : k ∈ U)
    (hr : ∃ Ψ : Matrix (Fin r) n ℂ, ∃ Φ : Matrix n (Fin r) ℂ, Φ * Ψ = P k ∧ Ψ * Φ = 1) :
    F.cornerDet k ≠ 0 := by
  have hc : coframe r (P k) = hr.choose := dite_eq_left hr
  obtain ⟨Φ, h1, _⟩ := hr.choose_spec
  have hPV : P k * F.V k = F.V k := by
    rw [← F.proj k hk, Matrix.mul_assoc, F.left_inv k hk, Matrix.mul_one]
  have : (F.W k * Φ) * (coframe r (P k) * F.V k) = 1 := by
    rw [hc, Matrix.mul_assoc, ← Matrix.mul_assoc Φ, h1, hPV, F.left_inv k hk]
  have hdet := congrArg Matrix.det this
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

theorem edgeValue_ne_zero (F : ProjectionFrame P U r) (hp : F.cornerDet p ≠ 0)
    (hq : F.cornerDet (p + L • e) ≠ 0) : F.edgeValue p e L ≠ 0 :=
  div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hq) hp

theorem continuousOn_connection_line (F : ProjectionFrame P U r)
    (h : ∀ t ∈ uIcc 0 L, p + t • e ∈ U) :
    ContinuousOn (fun t => F.connection e (p + t • e)) (uIcc 0 L) :=
  F.continuousOn_connection.comp (by fun_prop) h

/-- **The edge quantity does not depend on the frame.** -/
theorem edgeValue_eq (F : ProjectionFrame P U r) (F' : ProjectionFrame P U' r)
    (h : ∀ t ∈ uIcc 0 L, p + t • e ∈ U) (h' : ∀ t ∈ uIcc 0 L, p + t • e ∈ U') :
    F.edgeValue p e L = F'.edgeValue p e L := by
  set g := fun t : ℝ => F.transition F' (p + t • e)
  set g' := fun t : ℝ => matrixDeriv e (F.transition F') (p + t • e)
  set h'' := fun t : ℝ => F'.transition F (p + t • e)
  have hs : ∀ t ∈ uIcc 0 L, SmoothMatrixAt 2 (F.transition F') (p + t • e) := fun t ht =>
    (F.smooth_W _ (h t ht)).mul (F'.smooth_V _ (h' t ht))
  have hsplit : ∀ t ∈ uIcc 0 L, (h'' t * g' t).trace
      = F'.connection e (p + t • e) - F.connection e (p + t • e) := fun t ht =>
    eq_sub_of_add_eq' (F.connection_eq_add F' (h t ht) (h' t ht)).symm
  have hcont : ContinuousOn (fun t => (h'' t * g' t).trace) (uIcc 0 L) :=
    ((F'.continuousOn_connection_line h').sub (F.continuousOn_connection_line h)).congr hsplit
  have key := exp_integral_trace_eq (g := g) (g' := g') (h := h'') (L := L)
    (fun t ht i j => hasDerivAt_apply_line ((hs t ht).differentiableAt two_ne_zero i j))
    (fun t ht => F'.transition_mul_transition F (h' t ht) (h t ht)) hcont
  rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_sub
    (F'.continuousOn_connection_line h').intervalIntegrable
    (F.continuousOn_connection_line h).intervalIntegrable] at key
  have hcorner : ∀ t ∈ uIcc 0 L, F'.cornerDet (p + t • e)
      = F.cornerDet (p + t • e) * (g t).det := by
    intro t ht
    rw [cornerDet, cornerDet, ← Matrix.det_mul, Matrix.mul_assoc,
      F.V_mul_transition F' (h t ht) (h' t ht)]
  have h0 := hcorner 0 left_mem_uIcc
  simp only [zero_smul, add_zero] at h0
  have hdet0 : (g 0).det ≠ 0 := by
    have := congrArg Matrix.det
      (F.transition_mul_transition F' (h 0 left_mem_uIcc) (h' 0 left_mem_uIcc))
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  rw [edgeValue, edgeValue, hcorner L right_mem_uIcc, h0, ← key]
  set I := ∫ t in (0 : ℝ)..L, F.connection e (p + t • e)
  set I' := ∫ t in (0 : ℝ)..L, F'.connection e (p + t • e)
  have hexp : Complex.exp (-I') * Complex.exp (I' - I) = Complex.exp (-I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [show Complex.exp (-I') * (F.cornerDet (p + L • e) * (Complex.exp (I' - I) * (g 0).det))
      = (Complex.exp (-I') * Complex.exp (I' - I)) * F.cornerDet (p + L • e) * (g 0).det by ring,
    hexp, mul_div_mul_right _ _ hdet0]

theorem edgeValue_shift (F : ProjectionFrame P U r) (τ : ℝ × ℝ) (hτ : ∀ k, P (k + τ) = P k) :
    (F.shift τ hτ).edgeValue (p + τ) e L = F.edgeValue p e L := by
  have h1 : ∀ k, (F.shift τ hτ).cornerDet (k + τ) = F.cornerDet k := by
    intro k
    change (coframe r (P (k + τ)) * F.V (k + τ - τ)).det = _
    rw [hτ, add_sub_cancel_right]
    rfl
  have h2 : ∀ t : ℝ, (F.shift τ hτ).connection e (p + τ + t • e) = F.connection e (p + t • e) := by
    intro t
    rw [connection_shift]
    congr 1
    abel
  rw [edgeValue, edgeValue, add_right_comm p τ, h1, h1]
  simp only [h2]

/-- The boundary integral of the connection over the square of side `L` with the corner `p`,
expressed by the edge quantities. -/
theorem exp_boundary_eq [DecidableEq n] (F : ProjectionFrame P U r) {a b L : ℝ}
    (hL : 0 ≤ L) (hsub : Icc a (a + L) ×ˢ Icc b (b + L) ⊆ U)
    (hr : ∀ k, ∃ Ψ : Matrix (Fin r) n ℂ, ∃ Φ : Matrix n (Fin r) ℂ, Φ * Ψ = P k ∧ Ψ * Φ = 1) :
    Complex.exp (-∫ x in a..a + L, ∫ y in b..b + L, projectionCurvature P (x, y))
      = F.edgeValue (a, b) (1, 0) L * F.edgeValue (a + L, b) (0, 1) L
        / (F.edgeValue (a, b + L) (1, 0) L * F.edgeValue (a, b) (0, 1) L) := by
  have ha : a ≤ a + L := le_add_of_nonneg_right hL
  have hb : b ≤ b + L := le_add_of_nonneg_right hL
  have hmem : ∀ x ∈ Icc a (a + L), ∀ y ∈ Icc b (b + L), F.cornerDet (x, y) ≠ 0 :=
    fun x hx y hy => F.cornerDet_ne_zero (hsub ⟨hx, hy⟩) (hr _)
  have h00 := hmem a (left_mem_Icc.2 ha) b (left_mem_Icc.2 hb)
  have h10 := hmem _ (right_mem_Icc.2 ha) b (left_mem_Icc.2 hb)
  have h01 := hmem a (left_mem_Icc.2 ha) _ (right_mem_Icc.2 hb)
  have h11 := hmem _ (right_mem_Icc.2 ha) _ (right_mem_Icc.2 hb)
  have hx : ∀ c, (∫ t in (0 : ℝ)..L, F.connection (1, 0) ((a, c) + t • (1, 0)))
      = ∫ x in a..a + L, F.connection (1, 0) (x, c) := by
    intro c
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := L)
      (fun x => F.connection (1, 0) (x, c)) a
    rw [add_zero] at this
    rw [← this]
    simp
  have hy : ∀ c, (∫ t in (0 : ℝ)..L, F.connection (0, 1) ((c, b) + t • (0, 1)))
      = ∫ y in b..b + L, F.connection (0, 1) (c, y) := by
    intro c
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := L)
      (fun y => F.connection (0, 1) (c, y)) b
    rw [add_zero] at this
    rw [← this]
    simp
  have e1 : ∀ x y : ℝ, (x, y) + L • ((1, 0) : ℝ × ℝ) = (x + L, y) := fun x y => by simp
  have e2 : ∀ x y : ℝ, (x, y) + L • ((0, 1) : ℝ × ℝ) = (x, y + L) := fun x y => by simp
  rw [F.integral_curvature (by rwa [uIcc_of_le ha, uIcc_of_le hb])]
  simp only [edgeValue, e1, e2, hx, hy]
  set I₁ := ∫ x in a..a + L, F.connection (1, 0) (x, b)
  set I₂ := ∫ y in b..b + L, F.connection (0, 1) (a + L, y)
  set I₃ := ∫ x in a..a + L, F.connection (1, 0) (x, b + L)
  set I₄ := ∫ y in b..b + L, F.connection (0, 1) (a, y)
  have : Complex.exp (-(I₁ + I₂ - I₃ - I₄))
      = Complex.exp (-I₁) * Complex.exp (-I₂) / (Complex.exp (-I₃) * Complex.exp (-I₄)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
    congr 1
    ring
  rw [this]
  have := Complex.exp_ne_zero (-I₃)
  have := Complex.exp_ne_zero (-I₄)
  field_simp

end ProjectionFrame

/-- The integral of a continuous function over a square divided into `N × N` squares. -/
theorem sum_integral_grid {f : ℝ × ℝ → ℂ} (hf : Continuous f) (h : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      ∫ x in (i * h : ℝ)..i * h + h, ∫ y in (j * h : ℝ)..j * h + h, f (x, y))
      = ∫ x in (0 : ℝ)..N * h, ∫ y in (0 : ℝ)..N * h, f (x, y) := by
  have hstep : ∀ i : ℕ, (i * h : ℝ) + h = ((i + 1 : ℕ) : ℝ) * h := fun i => by push_cast; ring
  have hsum : ∀ g : ℝ → ℂ, Continuous g →
      (∑ i ∈ Finset.range N, ∫ x in (i * h : ℝ)..i * h + h, g x) = ∫ x in (0 : ℝ)..N * h, g x := by
    intro g hg
    have := intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i : ℝ) * h)
      (n := N) (μ := volume) (f := g) fun _ _ => hg.intervalIntegrable _ _
    simp only [Nat.cast_zero, zero_mul] at this
    rw [← this]
    simp only [hstep]
  have hc : ∀ a b : ℝ, Continuous fun x => ∫ y in a..b, f (x, y) := fun a b =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => f (x, y)) hf a b
  rw [← hsum _ (hc _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← intervalIntegral.integral_finsetSum fun j _ => (hc _ _).intervalIntegrable _ _]
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact hsum (fun y => f (x, y)) (hf.comp (by fun_prop))

namespace IsPeriodicIdempotent

variable {P : ℝ × ℝ → Matrix n n ℂ}

/-- The exponential of the integral of the curvature over the torus is `1`. -/
theorem exp_integral_curvature (hP : IsPeriodicIdempotent P) :
    Complex.exp (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, projectionCurvature P (x, y))
      = 1 := by
  classical
  obtain ⟨r, V₀, W₀, hVW, hWV, hr⟩ := exists_factorization_of_idempotent (hP.idem 0)
  have hfac : ∀ k, ∃ Ψ : Matrix (Fin r) n ℂ, ∃ Φ : Matrix n (Fin r) ℂ,
      Φ * Ψ = P k ∧ Ψ * Φ = 1 := by
    intro k
    obtain ⟨r', V, W, h1, h2, h3⟩ := exists_factorization_of_idempotent (hP.idem k)
    obtain rfl : r' = r := by
      rw [hP.trace_eq k 0, hr] at h3
      exact_mod_cast h3.symm
    exact ⟨W, V, h1, h2⟩
  choose U hmem hF using hP.exists_frame hr
  have F := fun k => Classical.choice (hF k)
  -- a grid that is fine enough
  have hK : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hK (fun k => (F k).isOpen)
    (fun k _ => mem_iUnion.2 ⟨k, hmem k⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * π / δ)
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (div_pos Real.two_pi_pos hδ) hN
    exact_mod_cast this
  have hNr : (N : ℝ) ≠ 0 := by positivity
  set h : ℝ := 2 * π / N with hh
  have hh0 : 0 ≤ h := by positivity
  have hNh : (N : ℝ) * h = 2 * π := by rw [hh]; field_simp
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have hcorner : ∀ i ∈ Finset.range N, (i : ℝ) * h ∈ Icc (0 : ℝ) (2 * π) := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    rw [← hNh]
    have : (i : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hi).le
    gcongr
  have hcell : ∀ i j : ℕ, ∃ κ, i < N → j < N →
      Icc (i * h : ℝ) (i * h + h) ×ˢ Icc (j * h : ℝ) (j * h + h) ⊆ U κ := by
    intro i j
    by_cases hij : i < N ∧ j < N
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hij⟩
    obtain ⟨κ, hκ⟩ := hball (i * h, j * h)
      ⟨hcorner i (Finset.mem_range.2 hij.1), hcorner j (Finset.mem_range.2 hij.2)⟩
    refine ⟨κ, fun _ _ => Subset.trans ?_ hκ⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have := hx.1
    have := hx.2
    have := hy.1
    have := hy.2
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  choose κ hκ using hcell
  -- frames on all cells, periodic in the labels
  set τ : ℕ → ℕ → ℝ × ℝ := fun i j => (((i / N : ℕ) : ℝ) * (2 * π), ((j / N : ℕ) : ℝ) * (2 * π))
    with hτdef
  have hτ : ∀ i j k, P (k + τ i j) = P k := by
    intro i j k
    have p1 : Function.Periodic P (2 * π, 0) := hP.periodic_fst
    have p2 : Function.Periodic P (0, 2 * π) := hP.periodic_snd
    have : τ i j = (i / N) • ((2 * π, 0) : ℝ × ℝ) + (j / N) • ((0, 2 * π) : ℝ × ℝ) := by
      simp [hτdef]
    rw [this]
    exact (p1.nsmul _).add_period (p2.nsmul _) k
  set c : ℕ → ℕ → ℝ × ℝ := fun i j => (i * h, j * h) with hc
  have hdecomp : ∀ i : ℕ, (i : ℝ) * h = ((i % N : ℕ) : ℝ) * h + ((i / N : ℕ) : ℝ) * (2 * π) := by
    intro i
    have : (i : ℝ) = ((i % N : ℕ) : ℝ) + (N : ℝ) * ((i / N : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div i N).symm
    calc (i : ℝ) * h = ((i % N : ℕ) : ℝ) * h + ((i / N : ℕ) : ℝ) * ((N : ℝ) * h) := by
          conv_lhs => rw [this]
          ring
      _ = _ := by rw [hNh]
  have hcτ : ∀ i j, c i j = c (i % N) (j % N) + τ i j := fun i j =>
    Prod.ext (hdecomp i) (hdecomp j)
  set G := fun i j => (F (κ (i % N) (j % N))).shift (τ i j) (hτ i j)
  have hGsub : ∀ i j : ℕ, ∀ x y : ℝ, x ∈ Icc (i * h : ℝ) (i * h + h) →
      y ∈ Icc (j * h : ℝ) (j * h + h) →
      (x, y) ∈ (fun k => k - τ i j) ⁻¹' U (κ (i % N) (j % N)) := by
    intro i j x y hx hy
    refine hκ _ _ (Nat.mod_lt _ hN0) (Nat.mod_lt _ hN0) ?_
    rw [hdecomp i] at hx
    rw [hdecomp j] at hy
    exact ⟨⟨by simp only [Prod.fst_sub, hτdef]; linarith [hx.1],
      by simp only [Prod.fst_sub, hτdef]; linarith [hx.2]⟩,
      ⟨by simp only [Prod.snd_sub, hτdef]; linarith [hy.1],
      by simp only [Prod.snd_sub, hτdef]; linarith [hy.2]⟩⟩
  set Th := fun i j => (G i j).edgeValue (c i j) (1, 0) h with hTh
  set Tv := fun i j => (G i j).edgeValue (c i j) (0, 1) h with hTv
  have hred : ∀ e i j, (G i j).edgeValue (c i j) e h
      = (F (κ (i % N) (j % N))).edgeValue (c (i % N) (j % N)) e h := by
    intro e i j
    rw [hcτ i j]
    exact ProjectionFrame.edgeValue_shift _ _ _
  have hper : ∀ e i j i' j', i % N = i' % N → j % N = j' % N →
      (G i j).edgeValue (c i j) e h = (G i' j').edgeValue (c i' j') e h := by
    intro e i j i' j' h1 h2
    rw [hred, hred, h1, h2]
  have hThN : ∀ i, Th i N = Th i 0 := fun i => hper _ _ _ _ _ rfl (by simp)
  have hTvN : ∀ j, Tv N j = Tv 0 j := fun j => hper _ _ _ _ _ (by simp) rfl
  have hne : ∀ i j, Th i j ≠ 0 ∧ Tv i j ≠ 0 := by
    intro i j
    have hi : (i * h : ℝ) ≤ i * h + h := le_add_of_nonneg_right hh0
    have hj : (j * h : ℝ) ≤ j * h + h := le_add_of_nonneg_right hh0
    have h0 : (G i j).cornerDet (c i j) ≠ 0 := (G i j).cornerDet_ne_zero
      (hGsub i j _ _ (left_mem_Icc.2 hi) (left_mem_Icc.2 hj)) (hfac _)
    refine ⟨(G i j).edgeValue_ne_zero h0 ((G i j).cornerDet_ne_zero ?_ (hfac _)),
      (G i j).edgeValue_ne_zero h0 ((G i j).cornerDet_ne_zero ?_ (hfac _))⟩
    · have : c i j + h • ((1, 0) : ℝ × ℝ) = (i * h + h, j * h) := by simp [hc]
      rw [this]
      exact hGsub i j _ _ (right_mem_Icc.2 hi) (left_mem_Icc.2 hj)
    · have : c i j + h • ((0, 1) : ℝ × ℝ) = (i * h, j * h + h) := by simp [hc]
      rw [this]
      exact hGsub i j _ _ (left_mem_Icc.2 hi) (right_mem_Icc.2 hj)
  have hstep : ∀ i : ℕ, (i * h : ℝ) + h = ((i + 1 : ℕ) : ℝ) * h := fun i => by push_cast; ring
  -- one square
  have hsq : ∀ i j : ℕ, Complex.exp (-∫ x in (i * h : ℝ)..i * h + h,
        ∫ y in (j * h : ℝ)..j * h + h, projectionCurvature P (x, y))
      = (Th i j / Th i (j + 1)) * (Tv (i + 1) j / Tv i j) := by
    intro i j
    have hi : (i * h : ℝ) ≤ i * h + h := le_add_of_nonneg_right hh0
    have hj : (j * h : ℝ) ≤ j * h + h := le_add_of_nonneg_right hh0
    rw [(G i j).exp_boundary_eq hh0 (fun k hk => hGsub i j k.1 k.2 hk.1 hk.2) hfac]
    have htop : (G i j).edgeValue (i * h, j * h + h) (1, 0) h = Th i (j + 1) := by
      have hc' : ((i * h : ℝ), (j * h : ℝ) + h) = c i (j + 1) := by simp only [hc, hstep]
      rw [hc']
      refine (G i j).edgeValue_eq (G i (j + 1)) (fun t ht => ?_) (fun t ht => ?_)
      all_goals
        rw [uIcc_of_le hh0] at ht
        have hpt : c i (j + 1) + t • ((1, 0) : ℝ × ℝ) = (i * h + t, j * h + h) := by
          simp only [hc, hstep]
          simp
        rw [hpt]
      · exact hGsub i j _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ (right_mem_Icc.2 hj)
      · refine hGsub i (j + 1) _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
        rw [hstep j]
        exact left_mem_Icc.2 (le_add_of_nonneg_right hh0)
    have hright : (G i j).edgeValue (i * h + h, j * h) (0, 1) h = Tv (i + 1) j := by
      have hc' : ((i * h : ℝ) + h, (j * h : ℝ)) = c (i + 1) j := by simp only [hc, hstep]
      rw [hc']
      refine (G i j).edgeValue_eq (G (i + 1) j) (fun t ht => ?_) (fun t ht => ?_)
      all_goals
        rw [uIcc_of_le hh0] at ht
        have hpt : c (i + 1) j + t • ((0, 1) : ℝ × ℝ) = (i * h + h, j * h + t) := by
          simp only [hc, hstep]
          simp
        rw [hpt]
      · exact hGsub i j _ _ (right_mem_Icc.2 hi) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · refine hGsub (i + 1) j _ _ ?_ ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [hstep i]
        exact left_mem_Icc.2 (le_add_of_nonneg_right hh0)
    rw [htop, hright, div_mul_div_comm]
  -- the product over all squares
  have hprod : (∏ i ∈ Finset.range N, ∏ j ∈ Finset.range N,
      (Th i j / Th i (j + 1)) * (Tv (i + 1) j / Tv i j)) = 1 := by
    have tel : ∀ f : ℕ → ℂ, (∀ i, f i ≠ 0) →
        (∏ i ∈ Finset.range N, f i / f (i + 1)) = f 0 / f N := by
      intro f hf
      have := Finset.prod_range_div' (fun i => Units.mk0 (f i) (hf i)) N
      simpa using congr(($this : ℂ))
    have tel' : ∀ f : ℕ → ℂ, (∀ i, f i ≠ 0) →
        (∏ i ∈ Finset.range N, f (i + 1) / f i) = f N / f 0 := by
      intro f hf
      have := Finset.prod_range_div (fun i => Units.mk0 (f i) (hf i)) N
      simpa using congr(($this : ℂ))
    simp only [Finset.prod_mul_distrib]
    rw [Finset.prod_comm (f := fun i j => Tv (i + 1) j / Tv i j)]
    rw [Finset.prod_eq_one fun i _ => ?_, Finset.prod_eq_one fun j _ => ?_, one_mul]
    · rw [tel' (fun i => Tv i j) fun i => (hne i j).2, hTvN, div_self (hne 0 j).2]
    · rw [tel (fun j => Th i j) fun j => (hne i j).1, hThN, div_self (hne i 0).1]
  have htot : Complex.exp (-∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
      projectionCurvature P (x, y)) = 1 := by
    rw [← hNh, ← sum_integral_grid hP.continuous_curvature h N, ← Finset.sum_neg_distrib,
      Complex.exp_sum]
    simp only [← Finset.sum_neg_distrib, Complex.exp_sum, hsq]
    exact hprod
  rwa [Complex.exp_neg, inv_eq_one] at htot

/-- **The Chern integral of a smooth periodic family of projections is an integer.** -/
theorem exists_chernIntegral_eq (hP : IsPeriodicIdempotent P) :
    ∃ m : ℤ, chernIntegral P = m := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hP.exp_integral_curvature
  refine ⟨m, ?_⟩
  rw [chernIntegral, hm]
  have := Complex.two_pi_I_ne_zero
  field_simp

end IsPeriodicIdempotent

/-- The Chern integral vanishes if the range of `P` has a smooth periodic frame on the whole
plane. -/
theorem chernIntegral_eq_zero_of_frame {P : ℝ × ℝ → Matrix n n ℂ} {U : Set (ℝ × ℝ)} {r : ℕ}
    (F : ProjectionFrame P U r) (hU : ∀ k, k ∈ U)
    (hV₁ : ∀ k, F.V (k + (2 * π, 0)) = F.V k) (hV₂ : ∀ k, F.V (k + (0, 2 * π)) = F.V k)
    (hW₁ : ∀ k, F.W (k + (2 * π, 0)) = F.W k) (hW₂ : ∀ k, F.W (k + (0, 2 * π)) = F.W k) :
    chernIntegral P = 0 := by
  have hper : ∀ τ : ℝ × ℝ, (∀ k, F.V (k + τ) = F.V k) → (∀ k, F.W (k + τ) = F.W k) →
      ∀ e k, F.connection e (k + τ) = F.connection e k := by
    intro τ hV hW e k
    have : matrixDeriv e F.V (k + τ) = matrixDeriv e F.V k := by
      ext i j
      have h := fderiv_comp_add_right τ (𝕜 := ℝ) (f := fun x => F.V x i j) (x := k)
      simp only [hV] at h
      rw [matrixDeriv_apply, matrixDeriv_apply, h]
    rw [ProjectionFrame.connection, ProjectionFrame.connection, this, hW]
  have h1 : ∀ x : ℝ, F.connection (1, 0) (x, 2 * π) = F.connection (1, 0) (x, 0) := by
    intro x
    rw [← hper _ hV₂ hW₂ _ (x, 0)]
    simp
  have h2 : ∀ y : ℝ, F.connection (0, 1) (2 * π, y) = F.connection (0, 1) (0, y) := by
    intro y
    rw [← hper _ hV₁ hW₁ _ (0, y)]
    simp
  rw [chernIntegral, F.integral_curvature fun k _ => hU k]
  simp only [h1, h2]
  ring

/-- **Invariance of the Chern integral**: along a family of smooth periodic projections which,
together with its first derivatives, depends continuously on a parameter in a connected set, the
Chern integral is constant. -/
theorem chernIntegral_eq_of_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {P : X → ℝ × ℝ → Matrix n n ℂ}
    (hP : ∀ t ∈ s, IsPeriodicIdempotent (P t))
    (h0 : ∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => P z.1 z.2 i j) (s ×ˢ univ))
    (h1 : ∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => matrixDeriv (1, 0) (P z.1) z.2 i j)
      (s ×ˢ univ))
    (h2 : ∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => matrixDeriv (0, 1) (P z.1) z.2 i j)
      (s ×ˢ univ))
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) : chernIntegral (P a) = chernIntegral (P b) := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  have hres : ∀ {f : X × (ℝ × ℝ) → ℂ}, ContinuousOn f (s ×ˢ univ) →
      Continuous fun z : s × (ℝ × ℝ) => f (z.1, z.2) := fun hf =>
    hf.comp_continuous (by fun_prop) fun z => ⟨z.1.2, mem_univ _⟩
  have hc : Continuous fun z : s × (ℝ × ℝ) => projectionCurvature (P z.1) z.2 := by
    have m0 : Continuous fun z : s × (ℝ × ℝ) => P z.1 z.2 :=
      continuous_matrix fun i j => hres (h0 i j)
    have m1 : Continuous fun z : s × (ℝ × ℝ) => matrixDeriv (1, 0) (P z.1) z.2 :=
      continuous_matrix fun i j => hres (h1 i j)
    have m2 : Continuous fun z : s × (ℝ × ℝ) => matrixDeriv (0, 1) (P z.1) z.2 :=
      continuous_matrix fun i j => hres (h2 i j)
    exact (m0.matrix_mul ((m1.matrix_mul m2).sub (m2.matrix_mul m1))).matrix_trace
  have hI : Continuous fun t : s => chernIntegral (P t) := by
    refine continuous_const.mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (z : s × ℝ) y => projectionCurvature (P z.1) (z.2, y)) ?_ _ _
    exact hc.comp (f := fun w : (s × ℝ) × ℝ => (w.1.1, (w.1.2, w.2))) (by fun_prop)
  choose m hm using fun t : s => (hP t t.2).exists_chernIntegral_eq
  have hmc : Continuous m := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have : (Int.cast ∘ m : s → ℝ) = fun t : s => (chernIntegral (P t)).re :=
      funext fun t => by simp [hm t]
    rw [this]
    exact Complex.continuous_re.comp hI
  have := hmc.isConst_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩
  rw [hm ⟨a, ha⟩, hm ⟨b, hb⟩, this]

end PhysicsMath.Mathematics
