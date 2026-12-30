module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Inner products under a Hermitian generator

Two solutions of `f' = -i c H(t) f`, with Hermitian matrices `H(t)` and a real number `c`, have an
inner product that does not depend on `t`. Pure analysis; no physical assumption is used.

## Main results
- `star_dotProduct_eq_of_hermitian_flow`
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

variable {m : Type*} [Fintype m]

/-- **The inner product of two solutions of `f' = -i c H f` is constant.** -/
theorem star_dotProduct_eq_of_hermitian_flow {H : ℝ → Matrix m m ℂ} (hH : ∀ t, (H t).IsHermitian)
    (c : ℝ) {f g : ℝ → m → ℂ}
    (hf : ∀ t x, HasDerivAt (fun t => f t x) (-(I * c) * (H t *ᵥ f t) x) t)
    (hg : ∀ t x, HasDerivAt (fun t => g t x) (-(I * c) * (H t *ᵥ g t) x) t) (t u : ℝ) :
    star (f t) ⬝ᵥ g t = star (f u) ⬝ᵥ g u := by
  have h : ∀ t, HasDerivAt (fun t => star (f t) ⬝ᵥ g t) 0 t := fun t => by
    have hd : HasDerivAt (fun t => ∑ x, star (f t x) * g t x)
        (∑ x, (star (-(I * c) * (H t *ᵥ f t) x) * g t x
          + star (f t x) * (-(I * c) * (H t *ᵥ g t) x))) t :=
      HasDerivAt.fun_sum fun x _ => (hf t x).star.mul (hg t x)
    refine hd.congr_deriv ?_
    have e : star (H t *ᵥ f t) ⬝ᵥ g t = star (f t) ⬝ᵥ (H t *ᵥ g t) := by
      rw [star_mulVec, (hH t).eq, dotProduct_mulVec]
    have hs : ∀ x, star (-(I * c) * (H t *ᵥ f t) x) = I * c * star ((H t *ᵥ f t) x) := fun x => by
      simp only [star_mul', star_neg, star_def, conj_I, conj_ofReal]
      ring
    simp only [hs, Finset.sum_add_distrib]
    have h1 : ∑ x, I * c * star ((H t *ᵥ f t) x) * g t x
        = I * c * (star (H t *ᵥ f t) ⬝ᵥ g t) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Pi.star_apply, mul_assoc]
    have h2 : ∑ x, star (f t x) * (-(I * c) * (H t *ᵥ g t) x)
        = -(I * c) * (star (f t) ⬝ᵥ (H t *ᵥ g t)) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by
        rw [Pi.star_apply]
        ring
    rw [h1, h2, e]
    ring
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t u

end PhysicsMath.Mathematics
