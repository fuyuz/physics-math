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
# Smooth frames of a periodic family of projections

For a smooth family `P(k)` of idempotent matrices, `2π`-periodic in both variables, the curvature
`tr (P [∂₁P, ∂₂P])` is on a neighbourhood of every point the curl of the connection `tr (W ∂V)`,
where `V` is a smooth frame of the range of `P` and `W` its left inverse. Pure analysis; no
physical assumption is used.

## Main definitions
- `projectionCurvature P`: `tr (P [∂₁P, ∂₂P])`
- `chernIntegral P`: `(1 / 2πi) ∫₀^{2π} ∫₀^{2π} tr (P [∂₁P, ∂₂P])`
- `IsPeriodicIdempotent P`: `P` is a `C²` family of idempotents with period `2π` in both variables
- `ProjectionFrame P U r`: a smooth frame of the range of `P` on the open set `U`

## Main results
- `ProjectionFrame.curvature_eq`: `tr (P [∂₁P, ∂₂P]) = ∂₁A₂ - ∂₂A₁` with `A_i = tr (W ∂_i V)`
- `IsPeriodicIdempotent.exists_frame`: there are frames around every point
- `ProjectionFrame.integral_curvature`: Stokes' theorem on a rectangle
- `IsPeriodicIdempotent.integral_curvature_period`, `integral_curvature_comp_add`: the integral
  over a period square does not depend on its choice, nor on a shift of the momenta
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
theorem eq_zero_of_idempotent_of_trace_eq_zero {Q : Matrix n n ℂ}
    (h : Q * Q = Q) (ht : Q.trace = 0) : Q = 0 := by
  classical
  have hi : IsIdempotentElem (Q.mulVecLin : Module.End ℂ (n → ℂ)) := by
    refine (Module.End.mul_eq_comp _ _).trans ?_
    rw [← Matrix.mulVecLin_mul, h]
  have := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hi).1
    (by rw [Matrix.trace_mulVecLin_eq, ht])
  refine Matrix.toLin'.injective ?_
  rw [Matrix.toLin'_apply', this, map_zero]

/-- An idempotent matrix factors as `V W` with `W V = 1`, and its trace is the number of columns
of `V`. -/
theorem exists_factorization_of_idempotent {Q : Matrix n n ℂ} (h : Q * Q = Q) :
    ∃ (r : ℕ) (V : Matrix n (Fin r) ℂ) (W : Matrix (Fin r) n ℂ),
      V * W = Q ∧ W * V = 1 ∧ Q.trace = r := by
  classical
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

theorem curvature_add_period {τ : ℝ × ℝ}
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
    have := curvature_add_period hP.periodic_snd (x, y)
    simpa using this
  have h2 : ∀ x, (∫ y in b..b + 2 * π, projectionCurvature P (x, y))
      = ∫ y in (0 : ℝ)..2 * π, projectionCurvature P (x, y) := by
    intro x
    simpa using (h1 x).intervalIntegral_add_eq b 0
  have h3 : Function.Periodic
      (fun x => ∫ y in (0 : ℝ)..2 * π, projectionCurvature P (x, y)) (2 * π) := by
    intro x
    refine intervalIntegral.integral_congr fun y _ => ?_
    have := curvature_add_period hP.periodic_fst (x, y)
    simpa using this
  simp only [h2]
  simpa using h3.intervalIntegral_add_eq a 0

/-- The integral of the curvature does not change if the momenta are shifted. -/
theorem integral_curvature_comp_add (hP : IsPeriodicIdempotent P) (a b : ℝ) :
    (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, projectionCurvature P (x + a, y + b))
      = ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, projectionCurvature P (x, y) := by
  rw [← hP.integral_curvature_period a b]
  have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
    (fun x => ∫ y in b..b + 2 * π, projectionCurvature P (x, y)) a
  rw [zero_add, add_comm (2 * π)] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
    (fun y => projectionCurvature P (x + a, y)) b
  rwa [zero_add, add_comm (2 * π)] at h2

/-- The rank of `P(k)` does not depend on `k`. -/
theorem trace_eq (hP : IsPeriodicIdempotent P) (k k' : ℝ × ℝ) :
    (P k).trace = (P k').trace := by
  classical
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
theorem exists_frame (hP : IsPeriodicIdempotent P) {r : ℕ}
    (hr : (P 0).trace = r) (k₀ : ℝ × ℝ) :
    ∃ U : Set (ℝ × ℝ), k₀ ∈ U ∧ Nonempty (ProjectionFrame P U r) := by
  classical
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

end PhysicsMath.Mathematics
