module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Partial derivatives of complex functions

Rules for the partial derivatives of complex-valued functions of several real variables: the squared
absolute value, `Im (f̄ h)`, the inclusion of the reals and the product with a phase factor. No
physical assumption is used.
-/

@[expose] public section

open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- `∂_i |ψ|² = 2 Re (ψ̄ ∂_i ψ)`. -/
theorem partialDeriv_norm_sq {n : ℕ} {f : (Fin n → ℝ) → ℂ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    partialDeriv i (fun y => ‖f y‖ ^ 2) x = 2 * (conj (f x) * partialDeriv i f x).re := by
  rw [partialDeriv, hf.hasFDerivAt.norm_sq.fderiv]
  change 2 • inner ℝ (f x) (partialDeriv i f x) = _
  rw [nsmul_eq_mul, Nat.cast_ofNat, Complex.inner]
  congr 2
  exact mul_comm _ _

/-- `∂_i Im (ψ̄ h) = Im (∂_i ψ̄ h + ψ̄ ∂_i h)`. -/
theorem partialDeriv_im_conj_mul {n : ℕ} {f h : (Fin n → ℝ) → ℂ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (i : Fin n) :
    partialDeriv i (fun y => (conj (f y) * h y).im) x
      = (conj (partialDeriv i f x) * h x + conj (f x) * partialDeriv i h x).im := by
  have hd := Complex.imCLM.hasFDerivAt.comp x (hf.hasFDerivAt.star.mul hh.hasFDerivAt)
  rw [partialDeriv, show (fun y => (conj (f y) * h y).im)
    = Complex.imCLM ∘ ((fun y => star (f y)) * h) from rfl, hd.fderiv]
  change (conj (f x) * partialDeriv i h x + h x * conj (partialDeriv i f x)).im = _
  rw [add_comm, mul_comm (h x)]

/-- The derivative of `A e^{iθ}`. -/
theorem partialDeriv_mul_exp_I {k : ℕ} {A : (Fin k → ℝ) → ℂ} {θ : (Fin k → ℝ) → ℝ}
    {x : Fin k → ℝ} (hA : DifferentiableAt ℝ A x) (hθ : DifferentiableAt ℝ θ x) (i : Fin k) :
    partialDeriv i (fun y => A y * Complex.exp ((θ y : ℂ) * Complex.I)) x
      = (partialDeriv i A x + Complex.I * ((partialDeriv i θ x : ℝ) : ℂ) * A x)
        * Complex.exp ((θ x : ℂ) * Complex.I) := by
  have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp x hθ.hasFDerivAt).mul_const Complex.I).cexp
  have h2 := hA.hasFDerivAt.mul h1
  rw [partialDeriv, show (fun y => A y * Complex.exp ((θ y : ℂ) * Complex.I))
    = A * fun y => Complex.exp ((Complex.ofRealCLM ∘ θ) y * Complex.I) from rfl, h2.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, Function.comp_apply, smul_eq_mul, partialDeriv]
  ring

theorem partialDeriv_ofReal {k : ℕ} {f : (Fin k → ℝ) → ℝ} {x : Fin k → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin k) :
    partialDeriv i (fun y => (f y : ℂ)) x = ((partialDeriv i f x : ℝ) : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDeriv, show (fun y => (f y : ℂ)) = Complex.ofRealCLM ∘ f from rfl, h.fderiv]
  rfl

/-- The partial derivatives of a continuous linear function are its values on the basis. -/
theorem partialDeriv_clm {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (x : Fin n → ℝ) (i : Fin n) :
    partialDeriv i L x = L (Pi.single i 1) := by
  rw [partialDeriv, L.fderiv]

/-- The chain rule for a function of one linear combination of the variables. -/
theorem partialDeriv_comp_clm {n : ℕ} {f : ℝ → ℂ} {f' : ℂ} (L : (Fin n → ℝ) →L[ℝ] ℝ)
    {x : Fin n → ℝ} (hf : HasDerivAt f f' (L x)) (i : Fin n) :
    partialDeriv i (fun y => f (L y)) x = (L (Pi.single i 1) : ℂ) * f' := by
  have h := hf.hasFDerivAt.comp x L.hasFDerivAt
  rw [partialDeriv, show (fun y => f (L y)) = f ∘ L from rfl, h.fderiv]
  simp

end PhysicsMath.Mathematics
