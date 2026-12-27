module

public import PhysicsMath.Mathematics.PseudoRiemannian.Metric

/-!
# Covariant derivatives

The covariant derivatives of vectors, covectors and tensors with two indices, for the Levi-Civita
connection of a metric in a chart. Pure geometry; no physical assumption is used.

## Conventions
The direction of differentiation is the first argument after the point: `∇_c T` is
`covDeriv.. T x c`, a tensor of the same type as `T`. A tensor with two indices is a matrix field:

* `covDerivLower` for `T_ab`,
* `covDerivUpper` for `T^ab`,
* `covDerivMixed` for `T^a_b`.

## Main definitions
- `covDerivVec`, `covDerivCovec`, `covDerivLower`, `covDerivUpper`, `covDerivMixed`
- `gradVec`: the tensor `∇_b V^a`

## Main results
- `partialDeriv_dotProduct`, `covDerivUpper_vecMulVec`, `covDerivVec_mulVec`,
  `covDerivMixed_upper_mul_lower`, ...: product rules
- `covDerivLower_metric`, `covDerivUpper_inverse`: `∇g = 0`
- `covDerivUpper_raise`: raising indices commutes with `∇`

## References
- R. M. Wald, *General Relativity*, §3.1
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter

namespace PhysicsMath.Mathematics.PseudoRiemannian

namespace ChartMetric

variable {n : ℕ} (g : ChartMetric n) {x : Fin n → ℝ} {c : Fin n}
variable {V W α η : (Fin n → ℝ) → Fin n → ℝ}
variable {S T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
variable {f : (Fin n → ℝ) → ℝ}

/-- `∇_c V^a = ∂_c V^a + Γ^a_{cb} V^b`, for a vector field. -/
noncomputable def covDerivVec (V : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (c : Fin n) :
    Fin n → ℝ :=
  vecDeriv c V x + g.christoffel x c *ᵥ V x

/-- `∇_c α_a = ∂_c α_a - Γ^b_{ca} α_b`, for a covector field. -/
noncomputable def covDerivCovec (α : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (c : Fin n) :
    Fin n → ℝ :=
  vecDeriv c α x - (g.christoffel x c)ᵀ *ᵥ α x

/-- `∇_c T_ab = ∂_c T_ab - Γ^d_{ca} T_db - Γ^d_{cb} T_ad`. -/
noncomputable def covDerivLower (T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (c : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  matrixDeriv c T x - (g.christoffel x c)ᵀ * T x - T x * g.christoffel x c

/-- `∇_c T^ab = ∂_c T^ab + Γ^a_{cd} T^db + Γ^b_{cd} T^ad`. -/
noncomputable def covDerivUpper (T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (c : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  matrixDeriv c T x + g.christoffel x c * T x + T x * (g.christoffel x c)ᵀ

/-- `∇_c T^a_b = ∂_c T^a_b + Γ^a_{cd} T^d_b - Γ^d_{cb} T^a_d`. -/
noncomputable def covDerivMixed (T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (c : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  matrixDeriv c T x + g.christoffel x c * T x - T x * g.christoffel x c

/-- The tensor `T^a_b = ∇_b V^a`. -/
noncomputable def gradVec (V : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => g.covDerivVec V x b a

/-! ### Product rules -/

/-- `∂_c (α_a V^a) = (∇_c α_a) V^a + α_a ∇_c V^a`. -/
theorem partialDeriv_dotProduct (hα : SmoothVecAt α x) (hV : SmoothVecAt V x) :
    partialDeriv c (fun y => α y ⬝ᵥ V y) x
      = g.covDerivCovec α x c ⬝ᵥ V x + α x ⬝ᵥ g.covDerivVec V x c := by
  have h : partialDeriv c (fun y => α y ⬝ᵥ V y) x
      = vecDeriv c α x ⬝ᵥ V x + α x ⬝ᵥ vecDeriv c V x := by
    have hα' := fun k => differentiableAt_of_smooth (hα k)
    have hV' := fun k => differentiableAt_of_smooth (hV k)
    simp only [dotProduct, vecDeriv_apply]
    rw [partialDeriv_sum (f := fun k y => α y k * V y k) fun k _ => (hα' k).mul (hV' k),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => partialDeriv_mul (hα' k) (hV' k)
  have h2 : ((g.christoffel x c)ᵀ *ᵥ α x) ⬝ᵥ V x = α x ⬝ᵥ (g.christoffel x c *ᵥ V x) := by
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  rw [h, covDerivCovec, covDerivVec, sub_dotProduct, dotProduct_add, h2]
  ring

/-- `∇_c (T^a_b V^b) = (∇_c T^a_b) V^b + T^a_b ∇_c V^b`. -/
theorem covDerivVec_mulVec (hT : SmoothMatrixAt T x) (hV : SmoothVecAt V x) :
    g.covDerivVec (fun y => T y *ᵥ V y) x c
      = g.covDerivMixed T x c *ᵥ V x + T x *ᵥ g.covDerivVec V x c := by
  simp only [covDerivVec, covDerivMixed, vecDeriv_mulVec hT hV, Matrix.sub_mulVec,
    Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel

private theorem matrixDeriv_vecMulVec (hV : SmoothVecAt V x) (hW : SmoothVecAt W x) :
    matrixDeriv c (fun y => Matrix.vecMulVec (V y) (W y)) x
      = Matrix.vecMulVec (vecDeriv c V x) (W x) + Matrix.vecMulVec (V x) (vecDeriv c W x) := by
  ext a b
  exact partialDeriv_mul (differentiableAt_of_smooth (hV a)) (differentiableAt_of_smooth (hW b))

/-- Product rule `∇(V ⊗ W) = ∇V ⊗ W + V ⊗ ∇W` for two vectors. -/
theorem covDerivUpper_vecMulVec (hV : SmoothVecAt V x) (hW : SmoothVecAt W x) :
    g.covDerivUpper (fun y => Matrix.vecMulVec (V y) (W y)) x c
      = Matrix.vecMulVec (g.covDerivVec V x c) (W x)
        + Matrix.vecMulVec (V x) (g.covDerivVec W x c) := by
  simp only [covDerivUpper, covDerivVec, matrixDeriv_vecMulVec hV hW, Matrix.add_vecMulVec,
    Matrix.vecMulVec_add, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  abel

/-- Product rule `∇(α ⊗ η) = ∇α ⊗ η + α ⊗ ∇η` for two covectors. -/
theorem covDerivLower_vecMulVec (hα : SmoothVecAt α x) (hη : SmoothVecAt η x) :
    g.covDerivLower (fun y => Matrix.vecMulVec (α y) (η y)) x c
      = Matrix.vecMulVec (g.covDerivCovec α x c) (η x)
        + Matrix.vecMulVec (α x) (g.covDerivCovec η x c) := by
  simp only [covDerivLower, covDerivCovec, matrixDeriv_vecMulVec hα hη, Matrix.sub_vecMulVec,
    Matrix.vecMulVec_sub, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.mulVec_transpose]
  abel

/-- Product rule `∇(V ⊗ α) = ∇V ⊗ α + V ⊗ ∇α` for a vector and a covector. -/
theorem covDerivMixed_vecMulVec (hV : SmoothVecAt V x) (hα : SmoothVecAt α x) :
    g.covDerivMixed (fun y => Matrix.vecMulVec (V y) (α y)) x c
      = Matrix.vecMulVec (g.covDerivVec V x c) (α x)
        + Matrix.vecMulVec (V x) (g.covDerivCovec α x c) := by
  simp only [covDerivMixed, covDerivVec, covDerivCovec, matrixDeriv_vecMulVec hV hα,
    Matrix.add_vecMulVec, Matrix.vecMulVec_sub, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.mulVec_transpose]
  abel

/-- Product rule `∇(S T) = (∇S) T + S ∇T` for the contraction `S^ab T_bd`. -/
theorem covDerivMixed_upper_mul_lower (hS : SmoothMatrixAt S x) (hT : SmoothMatrixAt T x) :
    g.covDerivMixed (fun y => S y * T y) x c
      = g.covDerivUpper S x c * T x + S x * g.covDerivLower T x c := by
  simp only [covDerivMixed, covDerivUpper, covDerivLower, matrixDeriv_mul hS hT]
  noncomm_ring

/-! ### Sums and multiples -/

theorem covDerivLower_add (hS : SmoothMatrixAt S x) (hT : SmoothMatrixAt T x) :
    g.covDerivLower (fun y => S y + T y) x c
      = g.covDerivLower S x c + g.covDerivLower T x c := by
  simp only [covDerivLower, matrixDeriv_add hS hT]
  noncomm_ring

theorem covDerivLower_sub (hS : SmoothMatrixAt S x) (hT : SmoothMatrixAt T x) :
    g.covDerivLower (fun y => S y - T y) x c
      = g.covDerivLower S x c - g.covDerivLower T x c := by
  simp only [covDerivLower, matrixDeriv_sub hS hT]
  noncomm_ring

/-- `∇_c (f T_ab) = (∂_c f) T_ab + f ∇_c T_ab`. -/
theorem covDerivLower_smul (hf : DifferentiableAt ℝ f x) (hT : SmoothMatrixAt T x) :
    g.covDerivLower (fun y => f y • T y) x c
      = partialDeriv c f x • T x + f x • g.covDerivLower T x c := by
  have h : matrixDeriv c (fun y => f y • T y) x
      = partialDeriv c f x • T x + f x • matrixDeriv c T x := by
    ext a b
    exact partialDeriv_mul hf (differentiableAt_of_smooth (hT a b))
  simp only [covDerivLower, h, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  abel

/-! ### The metric is covariantly constant -/

/-- `∇_c g_ab = 0`. -/
theorem covDerivLower_metric (hx : x ∈ g.domain) : g.covDerivLower g.toFun x c = 0 := by
  rw [covDerivLower, g.matrixDeriv_metric hx]
  abel

/-- `∇_c g^ab = 0`. -/
theorem covDerivUpper_inverse (hx : x ∈ g.domain) : g.covDerivUpper g.inverse x c = 0 := by
  rw [covDerivUpper, g.matrixDeriv_inverse hx]
  abel

/-- **Raising indices commutes with the covariant derivative**:
`∇_c (g^ad T_de g^eb) = g^ad (∇_c T_de) g^eb`. -/
theorem covDerivUpper_raise (hx : x ∈ g.domain) (hT : SmoothMatrixAt T x) :
    g.covDerivUpper (fun y => g.inverse y * T y * g.inverse y) x c
      = g.inverse x * g.covDerivLower T x c * g.inverse x := by
  have hi := g.smooth_inverse hx
  rw [covDerivUpper, matrixDeriv_mul (hi.mul hT) hi, matrixDeriv_mul hi hT,
    g.matrixDeriv_inverse hx, covDerivLower]
  noncomm_ring

theorem smooth_covDerivVec (hx : x ∈ g.domain) (hV : SmoothVecAt V x) :
    SmoothVecAt (fun y => g.covDerivVec V y c) x := fun a =>
  (hV.vecDeriv a).add ((g.smooth_christoffel hx c).mulVec hV a)

theorem smooth_gradVec (hx : x ∈ g.domain) (hV : SmoothVecAt V x) :
    SmoothMatrixAt (g.gradVec V) x := fun a _ => g.smooth_covDerivVec hx hV a

end ChartMetric

end PhysicsMath.Mathematics.PseudoRiemannian
