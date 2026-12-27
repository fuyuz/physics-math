module

public import PhysicsMath.Mathematics.PseudoRiemannian.Curvature

/-!
# The Ricci tensor, the scalar curvature and the Einstein tensor

Pure geometry; no physical assumption is used.

## Sign convention
`R_bd = R^a_{bad}`, with the Riemann tensor of `Curvature.lean`, `R = g^bd R_bd` and
`G_ab = R_ab - R g_ab / 2`.

## Main definitions
- `ricci`, `scalarCurvature`, `einstein` (`G_ab`), `einsteinUpper` (`G^ab`)
- `divergence`: `∇_a T^ab`

## Main results
- `ricci_comm`: the Ricci tensor is symmetric
- `partialDeriv_scalarCurvature`: the contracted Bianchi identity `∂_e R = 2 ∇^a R_ae`
- `divergence_einsteinUpper`: `∇_a G^ab = 0`

## References
- R. M. Wald, *General Relativity*, §3.2
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter

namespace PhysicsMath.Mathematics.PseudoRiemannian

namespace ChartMetric

variable {n : ℕ} (g : ChartMetric n) {x : Fin n → ℝ}

/-- The **Ricci tensor** `R_bd = R^a_{bad}`. -/
noncomputable def ricci (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun b d => ∑ a, g.riemann x a d a b

/-- The **scalar curvature** `R = g^ab R_ba`. -/
noncomputable def scalarCurvature (x : Fin n → ℝ) : ℝ := (g.inverse x * g.ricci x).trace

/-- The **Einstein tensor** `G_ab = R_ab - R g_ab / 2`. -/
noncomputable def einstein (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  g.ricci x - (g.scalarCurvature x / 2) • g.toFun x

/-- The Einstein tensor with both indices up, `G^ab = g^ac G_cd g^db`. -/
noncomputable def einsteinUpper (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  g.inverse x * g.einstein x * g.inverse x

/-- The divergence `∇_a T^ab` of a tensor with two upper indices. -/
noncomputable def divergence (T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun b => ∑ a, g.covDerivUpper T x a a b

theorem smooth_ricci (hx : x ∈ g.domain) : SmoothMatrixAt g.ricci x := fun b d => by
  simp only [ricci, Matrix.of_apply]
  exact ContDiffAt.sum fun a _ => g.smooth_riemann hx a d a b

theorem smooth_scalarCurvature (hx : x ∈ g.domain) : ContDiffAt ℝ ∞ g.scalarCurvature x := by
  have h : g.scalarCurvature = fun y => ∑ a, (g.inverse y * g.ricci y) a a := rfl
  rw [h]
  exact ContDiffAt.sum fun a _ => (g.smooth_inverse hx).mul (g.smooth_ricci hx) a a

theorem smooth_einstein (hx : x ∈ g.domain) : SmoothMatrixAt g.einstein x :=
  (g.smooth_ricci hx).sub fun a b =>
    ((g.smooth_scalarCurvature hx).div_const 2).mul (g.smooth x hx a b)

theorem riemann_apply_eq (hx : x ∈ g.domain) (a b c d : Fin n) :
    g.riemann x c d a b = ∑ e, g.inverse x a e * g.riemannLower x e b c d := by
  have h : g.inverse x * (g.toFun x * g.riemann x c d) = g.riemann x c d := by
    rw [← Matrix.mul_assoc, g.inverse_mul hx, Matrix.one_mul]
  conv_lhs => rw [← h]
  rfl

/-- **The Ricci tensor is symmetric.** -/
theorem ricci_comm (hx : x ∈ g.domain) (b d : Fin n) : g.ricci x b d = g.ricci x d b := by
  simp only [ricci, Matrix.of_apply, g.riemann_apply_eq hx]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
  rw [g.inverse_comm hx a e, g.riemannLower_pair_symm hx e b a d]

theorem ricci_transpose (hx : x ∈ g.domain) : (g.ricci x)ᵀ = g.ricci x := by
  ext a b
  exact g.ricci_comm hx b a

theorem einstein_transpose (hx : x ∈ g.domain) : (g.einstein x)ᵀ = g.einstein x := by
  simp only [einstein, Matrix.transpose_sub, Matrix.transpose_smul, g.ricci_transpose hx,
    g.transpose_eq hx]

/-! ### Contracting the second Bianchi identity -/

/-- `g_af ∇_e R^f_{bcd}` is the derivative of the tensor `R_abcd`, for the indices `a` and `b`, plus
the terms for `c` and `d`. -/
private theorem metric_mul_covDerivRiemann (hx : x ∈ g.domain) (e c d : Fin n) :
    g.toFun x * g.covDerivRiemann x e c d
      = g.covDerivLower (fun y => g.toFun y * g.riemann y c d) x e
        - ∑ f, g.christoffel x e f c • (g.toFun x * g.riemann x f d)
        - ∑ f, g.christoffel x e f d • (g.toFun x * g.riemann x c f) := by
  rw [covDerivLower, matrixDeriv_mul (g.smooth x hx) (g.smooth_riemann hx c d),
    g.matrixDeriv_metric hx, covDerivRiemann]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul]
  noncomm_ring

/-- `∇_e R_abcd = -∇_e R_bacd`. -/
private theorem transpose_metric_mul_covDerivRiemann (hx : x ∈ g.domain) (e c d : Fin n) :
    (g.toFun x * g.covDerivRiemann x e c d)ᵀ = -(g.toFun x * g.covDerivRiemann x e c d) := by
  have hder : (matrixDeriv e (fun y => g.toFun y * g.riemann y c d) x)ᵀ
      = -matrixDeriv e (fun y => g.toFun y * g.riemann y c d) x := by
    rw [← matrixDeriv_transpose]
    have h : (fun y => (g.toFun y * g.riemann y c d)ᵀ)
        =ᶠ[𝓝 x] fun y => -(g.toFun y * g.riemann y c d) :=
      (g.eventually_mem hx).mono fun y hy => g.transpose_metric_mul_riemann hy c d
    rw [matrixDeriv_congr h]
    ext a b
    exact partialDeriv_neg
  have hS := g.transpose_metric_mul_riemann hx
  have hlow : (g.covDerivLower (fun y => g.toFun y * g.riemann y c d) x e)ᵀ
      = -g.covDerivLower (fun y => g.toFun y * g.riemann y c d) x e := by
    simp only [covDerivLower, Matrix.transpose_sub, Matrix.transpose_mul (g.christoffel x e)ᵀ,
      Matrix.transpose_mul _ (g.christoffel x e), Matrix.transpose_transpose, hder, hS]
    noncomm_ring
  rw [g.metric_mul_covDerivRiemann hx]
  simp only [Matrix.transpose_sub, Matrix.transpose_sum, Matrix.transpose_smul, hlow, hS,
    smul_neg, Finset.sum_neg_distrib]
  abel

private theorem covDerivRiemann_antisymm (x : Fin n → ℝ) (e c d : Fin n) :
    g.covDerivRiemann x e c d = -g.covDerivRiemann x e d c := by
  have hder : matrixDeriv e (fun y => g.riemann y c d) x
      = -matrixDeriv e (fun y => g.riemann y d c) x := by
    have h : (fun y => g.riemann y c d) = fun y => -g.riemann y d c :=
      funext fun y => g.riemann_antisymm y c d
    rw [h]
    ext a b
    exact partialDeriv_neg
  have h1 : ∑ f, g.christoffel x e f c • g.riemann x f d
      = -∑ f, g.christoffel x e f c • g.riemann x d f := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [g.riemann_antisymm x f d, smul_neg]
  have h2 : ∑ f, g.christoffel x e f d • g.riemann x c f
      = -∑ f, g.christoffel x e f d • g.riemann x f c := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [g.riemann_antisymm x c f, smul_neg]
  simp only [covDerivRiemann]
  rw [hder, h1, h2, g.riemann_antisymm x c d]
  noncomm_ring

/-- The derivative of the Ricci tensor is the contraction of the derivative of the Riemann
tensor: `∇_e R_bd = ∇_e R^a_{bad}`. -/
theorem covDerivLower_ricci (hx : x ∈ g.domain) (e b d : Fin n) :
    g.covDerivLower g.ricci x e b d = ∑ a, g.covDerivRiemann x e a d a b := by
  have h1 : matrixDeriv e g.ricci x b d
      = ∑ a, matrixDeriv e (fun y => g.riemann y a d) x a b := by
    simp only [matrixDeriv_apply, ricci, Matrix.of_apply]
    exact partialDeriv_sum (f := fun a y => g.riemann y a d a b) fun a _ =>
      differentiableAt_of_smooth (g.smooth_riemann hx a d a b)
  have h24 : ∑ a, ∑ f, g.christoffel x e a f * g.riemann x a d f b
      = ∑ a, ∑ f, g.christoffel x e f a * g.riemann x f d a b := Finset.sum_comm
  have h3 : ((g.christoffel x e)ᵀ * g.ricci x) b d
      = ∑ a, ∑ f, g.riemann x a d a f * g.christoffel x e f b := by
    rw [Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.transpose_apply, ricci, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have h5 : (g.ricci x * g.christoffel x e) b d
      = ∑ a, ∑ f, g.christoffel x e f d * g.riemann x a f a b := by
    rw [Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [ricci, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  simp only [covDerivLower, covDerivRiemann, Matrix.sub_apply, Matrix.add_apply, h1, h3, h5,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := g.christoffel x e),
    Matrix.mul_apply (N := g.christoffel x e), Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h24]
  ring

/-- The derivative of a contraction with the inverse metric:
`∂_e (g^ab T_ba) = g^ab ∇_e T_ba`. -/
theorem partialDeriv_trace_inverse_mul (hx : x ∈ g.domain)
    {T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hT : SmoothMatrixAt T x) (e : Fin n) :
    partialDeriv e (fun y => (g.inverse y * T y).trace) x
      = (g.inverse x * g.covDerivLower T x e).trace := by
  have hi := g.smooth_inverse hx
  have h : partialDeriv e (fun y => (g.inverse y * T y).trace) x
      = (matrixDeriv e (fun y => g.inverse y * T y) x).trace :=
    partialDeriv_sum (f := fun a y => (g.inverse y * T y) a a) fun a _ =>
      differentiableAt_of_smooth (hi.mul hT a a)
  have hcycle : (g.christoffel x e * g.inverse x * T x).trace
      = (g.inverse x * (T x * g.christoffel x e)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h, matrixDeriv_mul hi hT, g.matrixDeriv_inverse hx, covDerivLower]
  simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_neg,
    Matrix.trace_sub, hcycle, Matrix.mul_assoc (g.inverse x) (g.christoffel x e)ᵀ]
  ring

/-- **Contracted Bianchi identity** `∂_e R = 2 g^ac ∇_c R_ae`. -/
theorem partialDeriv_scalarCurvature (hx : x ∈ g.domain) (e : Fin n) :
    partialDeriv e g.scalarCurvature x
      = 2 * ∑ a, ∑ c, g.inverse x a c * g.covDerivLower g.ricci x c a e := by
  set D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ :=
    fun k a b c d => (g.toFun x * g.covDerivRiemann x k c d) a b with hD
  have anti12 : ∀ k a b c d, D k a b c d = -D k b a c d := fun k a b c d =>
    congrFun (congrFun (g.transpose_metric_mul_covDerivRiemann hx k c d) b) a
  have anti34 : ∀ k a b c d, D k a b c d = -D k a b d c := fun k a b c d => by
    simp only [hD]
    rw [g.covDerivRiemann_antisymm x k c d, Matrix.mul_neg, Matrix.neg_apply]
  have bianchi : ∀ k a b c d, D k a b c d + D c a b d k + D d a b k c = 0 := fun k a b c d => by
    have h := congrArg (fun M => (g.toFun x * M) a b) (g.second_bianchi hx k c d)
    simpa only [Matrix.mul_add, Matrix.add_apply, Matrix.mul_zero, Matrix.zero_apply] using h
  have hric : ∀ k b d, g.covDerivLower g.ricci x k b d
      = ∑ a, ∑ c, g.inverse x a c * D k c b a d := fun k b d => by
    rw [g.covDerivLower_ricci hx]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : g.inverse x * (g.toFun x * g.covDerivRiemann x k a d)
        = g.covDerivRiemann x k a d := by
      rw [← Matrix.mul_assoc, g.inverse_mul hx, Matrix.one_mul]
    conv_lhs => rw [← h]
    rfl
  -- all contractions as sums over quadruples of indices
  set w : Fin n × Fin n × Fin n × Fin n → ℝ :=
    fun i => g.inverse x i.1 i.2.1 * g.inverse x i.2.2.1 i.2.2.2 with hw
  have hS : partialDeriv e g.scalarCurvature x
      = ∑ i, w i * D e i.2.2.2 i.2.1 i.2.2.1 i.1 := by
    have h : partialDeriv e g.scalarCurvature x
        = (g.inverse x * g.covDerivLower g.ricci x e).trace :=
      g.partialDeriv_trace_inverse_mul hx (g.smooth_ricci hx) e
    rw [h]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hric, Finset.mul_sum,
      Fintype.sum_prod_type, hw, mul_assoc]
  have hY : ∑ a, ∑ c, g.inverse x a c * g.covDerivLower g.ricci x c a e
      = ∑ i, w i * D i.2.1 i.2.2.2 i.1 i.2.2.1 e := by
    simp only [hric, Finset.mul_sum, Fintype.sum_prod_type, hw, mul_assoc]
  have h2 : ∑ i, w i * D i.2.2.1 i.2.2.2 i.2.1 i.1 e
      = -∑ i, w i * D i.2.1 i.2.2.2 i.1 i.2.2.1 e := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv
      ⟨fun i => (i.2.2.2, i.2.2.1, i.1, i.2.1), fun i => (i.2.2.1, i.2.2.2, i.2.1, i.1),
        fun _ => rfl, fun _ => rfl⟩ _ _ fun i => ?_
    obtain ⟨b, d, a, c⟩ := i
    simp only [hw, Equiv.coe_fn_mk]
    rw [anti12 a c d, g.inverse_comm hx c a]
    ring
  have h3 : ∑ i, w i * D i.1 i.2.2.2 i.2.1 e i.2.2.1
      = -∑ i, w i * D i.2.1 i.2.2.2 i.1 i.2.2.1 e := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv
      ⟨fun i => (i.2.1, i.1, i.2.2.1, i.2.2.2), fun i => (i.2.1, i.1, i.2.2.1, i.2.2.2),
        fun _ => rfl, fun _ => rfl⟩ _ _ fun i => ?_
    obtain ⟨b, d, a, c⟩ := i
    simp only [hw, Equiv.coe_fn_mk]
    rw [anti34 b c d e a, g.inverse_comm hx d b]
    ring
  have htot : ∑ i, w i * D e i.2.2.2 i.2.1 i.2.2.1 i.1 + ∑ i, w i * D i.2.2.1 i.2.2.2 i.2.1 i.1 e
      + ∑ i, w i * D i.1 i.2.2.2 i.2.1 e i.2.2.1 = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← mul_add, ← mul_add, bianchi, mul_zero]
  rw [hS, hY]
  linarith

/-- **The Einstein tensor has no divergence**: `∇_a G^ab = 0`. -/
theorem divergence_einsteinUpper (hx : x ∈ g.domain) (b : Fin n) :
    g.divergence g.einsteinUpper x b = 0 := by
  set S := g.scalarCurvature with hS
  have hSd : DifferentiableAt ℝ (fun y => S y / 2) x :=
    differentiableAt_of_smooth ((g.smooth_scalarCurvature hx).div_const 2)
  have hgS : SmoothMatrixAt (fun y => (S y / 2) • g.toFun y) x := fun a c =>
    ((g.smooth_scalarCurvature hx).div_const 2).mul (g.smooth x hx a c)
  have hG : ∀ a, g.covDerivLower g.einstein x a
      = g.covDerivLower g.ricci x a - (partialDeriv a S x / 2) • g.toFun x := fun a => by
    have h : partialDeriv a (fun y => S y / 2) x = partialDeriv a S x / 2 := by
      simp only [div_eq_inv_mul]
      exact partialDeriv_const_mul _
        (differentiableAt_of_smooth (g.smooth_scalarCurvature hx))
    have he : g.einstein = fun y => g.ricci y - (S y / 2) • g.toFun y := rfl
    rw [he, g.covDerivLower_sub (g.smooth_ricci hx) hgS,
      g.covDerivLower_smul hSd (g.smooth x hx), g.covDerivLower_metric hx, smul_zero, add_zero, h]
  have hcontr : ∀ c, ∑ a, ∑ d, g.inverse x a d * g.covDerivLower g.einstein x a d c = 0 := by
    intro c
    have h : ∑ a, ∑ d, g.inverse x a d * ((partialDeriv a S x / 2) • g.toFun x) d c
        = partialDeriv c S x / 2 := by
      have h1 : ∀ a, ∑ d, g.inverse x a d * ((partialDeriv a S x / 2) • g.toFun x) d c
          = partialDeriv a S x / 2 * (1 : Matrix (Fin n) (Fin n) ℝ) a c := fun a => by
        rw [← g.inverse_mul hx, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul]
        ring
      simp only [h1, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    simp only [hG, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, h]
    have hb := g.partialDeriv_scalarCurvature hx c
    rw [← hS] at hb
    have hsymm : ∑ a, ∑ d, g.inverse x a d * g.covDerivLower g.ricci x a d c
        = ∑ a, ∑ d, g.inverse x a d * g.covDerivLower g.ricci x d a c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by
        rw [g.inverse_comm hx]
    rw [hsymm, hb]
    ring
  have hraise : ∀ a, g.covDerivUpper g.einsteinUpper x a
      = g.inverse x * g.covDerivLower g.einstein x a * g.inverse x := fun a =>
    g.covDerivUpper_raise hx (g.smooth_einstein hx)
  have h : ∀ a, (g.inverse x * g.covDerivLower g.einstein x a * g.inverse x) a b
      = ∑ c, (∑ d, g.inverse x a d * g.covDerivLower g.einstein x a d c) * g.inverse x c b :=
    fun a => by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_apply]
  simp only [divergence, hraise, h]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← Finset.sum_mul, hcontr, zero_mul]

end ChartMetric

end PhysicsMath.Mathematics.PseudoRiemannian
