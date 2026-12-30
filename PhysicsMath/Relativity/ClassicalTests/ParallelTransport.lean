module

public import PhysicsMath.Relativity.General.LocalGeodesic

/-!
# Parallel transport along a worldline

A vector `S` is **parallel** along a worldline `x` of a chart metric if
`S'^μ + Γ^μ_{αβ} S^α x'^β = 0`. The scalar product of two parallel vectors is constant, and the
velocity of a geodesic is parallel along it.

## Physical assumptions
None for the statements. That the spin of a gyroscope without torque is carried along by parallel
transport is an input (`Gyroscope.lean`).

## Main definitions
- `transportTerm`, `IsParallelAlong`

## Main results
- `IsGeodesicOn.isParallelAlong_velocity`
- `IsParallelAlong.hasDerivAt_metric`, `IsParallelAlong.metric_eq`

## References
- C. W. Misner, K. S. Thorne, J. A. Wheeler, *Gravitation* (Freeman, 1973)
- R. M. Wald, *General Relativity* (1984)
-/

@[expose] public section

open Set
open scoped Matrix Topology
open PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.ClassicalTests

variable {n : ℕ} {g : ChartMetric n} {x S T : ℝ → Fin n → ℝ} {s : Set ℝ} {y v w : Fin n → ℝ}

/-- `Γ^μ_{αβ}(y) w^α v^β`. -/
noncomputable def transportTerm (g : ChartMetric n) (y v w : Fin n → ℝ) : Fin n → ℝ :=
  ∑ b, v b • (g.christoffel y b *ᵥ w)

theorem transportTerm_self (g : ChartMetric n) (y v : Fin n → ℝ) :
    transportTerm g y v v = geodesicTerm g y v := rfl

theorem transportTerm_comm (hy : y ∈ g.domain) (v w : Fin n → ℝ) :
    transportTerm g y v w = transportTerm g y w v := by
  funext a
  simp only [transportTerm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [g.christoffel_symm hy]
  ring

/-- The transport term is the polarisation of the term of the geodesic equation. -/
theorem transportTerm_eq_polarization (hy : y ∈ g.domain) (v w : Fin n → ℝ) :
    transportTerm g y v w
      = (2 : ℝ)⁻¹ • (geodesicTerm g y (v + w) - geodesicTerm g y v - geodesicTerm g y w) := by
  have h : geodesicTerm g y (v + w) = geodesicTerm g y v + transportTerm g y v w
      + transportTerm g y w v + geodesicTerm g y w := by
    simp only [← transportTerm_self, transportTerm, Pi.add_apply, Matrix.mulVec_add, add_smul,
      smul_add, Finset.sum_add_distrib]
    abel
  rw [h, transportTerm_comm hy w v]
  module

/-- `S` is **parallel** along the worldline `x`: `S' + Γ S x' = 0`. -/
def IsParallelAlong (g : ChartMetric n) (x S : ℝ → Fin n → ℝ) (s : Set ℝ) : Prop :=
  ∀ l ∈ s, HasDerivAt S (-transportTerm g (x l) (deriv x l) (S l)) l

/-- **The velocity of a geodesic is parallel** along it. -/
theorem _root_.PhysicsMath.Relativity.General.IsGeodesicOn.isParallelAlong_velocity
    (hx : IsGeodesicOn g x s) : IsParallelAlong g x (deriv x) s :=
  fun l hl => hx.equation l hl

namespace IsParallelAlong

/-- The scalar product of two parallel vectors has the derivative zero. -/
theorem hasDerivAt_metric (hS : IsParallelAlong g x S s) (hT : IsParallelAlong g x T s) {l : ℝ}
    (hl : l ∈ s) (hx : DifferentiableAt ℝ x l) (hmem : x l ∈ g.domain) :
    HasDerivAt (fun t => S t ⬝ᵥ (g.toFun (x t) *ᵥ T t)) 0 l := by
  set v := deriv x l with hv
  set GS := transportTerm g (x l) v (S l) with hGS
  set GT := transportTerm g (x l) v (T l) with hGT
  set D := ∑ c, v c • matrixDeriv c g.toFun (x l) with hD
  have hdS : ∀ a, HasDerivAt (fun t => S t a) (-GS a) l := fun a =>
    hasDerivAt_pi.1 (hS l hl) a
  have hdT : ∀ a, HasDerivAt (fun t => T t a) (-GT a) l := fun a =>
    hasDerivAt_pi.1 (hT l hl) a
  have hmet : ∀ a b, HasDerivAt (fun t => g.toFun (x t) a b) (D a b) l := fun a b =>
    hasDerivAt_metric_comp hx hmem a b
  have h : HasDerivAt (fun t => S t ⬝ᵥ (g.toFun (x t) *ᵥ T t))
      ((-GS) ⬝ᵥ (g.toFun (x l) *ᵥ T l)
        + S l ⬝ᵥ (D *ᵥ T l + g.toFun (x l) *ᵥ (-GT))) l := by
    have h1 : ∀ a, HasDerivAt (fun t => (g.toFun (x t) *ᵥ T t) a)
        ((D *ᵥ T l + g.toFun (x l) *ᵥ (-GT)) a) l := fun a => by
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hmet a b).mul (hdT b)
      refine h.congr_deriv ?_
      simp only [Finset.sum_add_distrib, Pi.add_apply, Matrix.mulVec, dotProduct, Pi.neg_apply]
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (hdS a).mul (h1 a)
    refine h.congr_deriv ?_
    simp only [Finset.sum_add_distrib, dotProduct, Pi.neg_apply, Pi.add_apply]
  refine h.congr_deriv ?_
  -- metric compatibility
  have hsum : ∀ w, transportTerm g (x l) v w = ∑ c, v c • (g.christoffel (x l) c *ᵥ w) :=
    fun _ => rfl
  have hD' : S l ⬝ᵥ (D *ᵥ T l)
      = GS ⬝ᵥ (g.toFun (x l) *ᵥ T l) + S l ⬝ᵥ (g.toFun (x l) *ᵥ GT) := by
    have hterm : ∀ c, S l ⬝ᵥ (matrixDeriv c g.toFun (x l) *ᵥ T l)
        = (g.christoffel (x l) c *ᵥ S l) ⬝ᵥ (g.toFun (x l) *ᵥ T l)
          + S l ⬝ᵥ (g.toFun (x l) *ᵥ (g.christoffel (x l) c *ᵥ T l)) := fun c => by
      have h1 : S l ⬝ᵥ (((g.christoffel (x l) c)ᵀ * g.toFun (x l)) *ᵥ T l)
          = (g.christoffel (x l) c *ᵥ S l) ⬝ᵥ (g.toFun (x l) *ᵥ T l) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [g.matrixDeriv_metric hmem, Matrix.add_mulVec, dotProduct_add, h1, Matrix.mulVec_mulVec]
    rw [hD, hGS, hGT, hsum, hsum, Matrix.sum_mulVec, dotProduct_sum, sum_dotProduct,
      Matrix.mulVec_sum, dotProduct_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, hterm, smul_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, smul_add]
  rw [dotProduct_add, hD', Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
  ring

/-- **The scalar product of two parallel vectors is constant** along the worldline. -/
theorem metric_eq (hS : IsParallelAlong g x S s) (hT : IsParallelAlong g x T s)
    (hs : IsOpen s) (hs' : IsPreconnected s) (hx : ∀ l ∈ s, DifferentiableAt ℝ x l)
    (hmem : ∀ l ∈ s, x l ∈ g.domain) {l₁ l₂ : ℝ} (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) :
    S l₁ ⬝ᵥ (g.toFun (x l₁) *ᵥ T l₁) = S l₂ ⬝ᵥ (g.toFun (x l₂) *ᵥ T l₂) :=
  hs.is_const_of_deriv_eq_zero hs'
    (fun l hl => (hS.hasDerivAt_metric hT hl (hx l hl)
      (hmem l hl)).differentiableAt.differentiableWithinAt)
    (fun l hl => (hS.hasDerivAt_metric hT hl (hx l hl) (hmem l hl)).deriv) h₁ h₂

end IsParallelAlong

end PhysicsMath.Relativity.ClassicalTests
