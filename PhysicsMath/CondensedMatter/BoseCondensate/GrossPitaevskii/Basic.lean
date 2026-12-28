module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import PhysicsMath.Mathematics.SpacetimeOperators

/-!
# The equation of Gross and Pitaevskii in the continuum

The wave function `ψ(t, x)` of a condensate in the potential `V` with a contact interaction of
strength `g` obeys `iħ ∂_t ψ = -(ħ²/2m) Δψ + V ψ + g |ψ|² ψ`. The density of the particles obeys a
local conservation law.

## Physical assumptions
- The equation is a predicate (`SolvesGrossPitaevskii`) on a wave function. It is the continuum
  analogue of the equation of Hartree with a contact interaction, which follows from the Schrödinger
  equation on finitely many sites (`MeanField/Depletion.lean`); that limit is **not** proved in the
  continuum.
- Events are `(t, x₁, .., x_d) : Fin (d+1) → ℝ`. Solutions are classical: `ψ` is twice continuously
  differentiable.

## Main definitions
- `SolvesGrossPitaevskii ħ m g V ψ`
- `current ħ m ψ`: the current density `(ħ/m) Im (ψ̄ ∇ψ)` of particles

## Main results
- `SolvesGrossPitaevskii.continuity`: `∂_t |ψ|² + ∇·j = 0`

## Not covered
- The derivation from the Schrödinger equation of `N` bosons in the continuum, with the scattering
  length (L. Erdős, B. Schlein, H.-T. Yau).
- Existence of solutions for given initial data.

## References
- E. P. Gross, *Structure of a quantized vortex in boson systems*, Nuovo Cimento **20**, 454 (1961)
- L. Erdős, B. Schlein, H.-T. Yau, *Derivation of the Gross–Pitaevskii equation for the dynamics of
  Bose–Einstein condensate*, Ann. Math. **172**, 291 (2010) (not covered)
-/

@[expose] public section

open scoped ComplexConjugate ContDiff
open PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.BoseCondensate

variable {d : ℕ} {ħ m g : ℝ} {V : (Fin (d + 1) → ℝ) → ℝ} {ψ : (Fin (d + 1) → ℝ) → ℂ}

/-- The **equation of Gross and Pitaevskii** `iħ ∂_t ψ = -(ħ²/2m) Δψ + V ψ + g |ψ|² ψ` on events
`(t, x)`. -/
structure SolvesGrossPitaevskii (ħ m g : ℝ) (V : (Fin (d + 1) → ℝ) → ℝ)
    (ψ : (Fin (d + 1) → ℝ) → ℂ) : Prop where
  /-- The reduced Planck constant is positive. -/
  hbar_pos : 0 < ħ
  /-- The mass of a particle is positive. -/
  mass_pos : 0 < m
  /-- The wave function is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 ψ
  /-- The equation at every event. -/
  eq : ∀ x, Complex.I * ħ * partialDeriv 0 ψ x
    = -(ħ ^ 2 / (2 * m) : ℝ) * spatialLaplacian ψ x + (V x + g * ‖ψ x‖ ^ 2 : ℝ) * ψ x

/-- The **current density** `j = (ħ/m) Im (ψ̄ ∇ψ)` of particles. -/
noncomputable def current (ħ m : ℝ) (ψ : (Fin (d + 1) → ℝ) → ℂ) (x : Fin (d + 1) → ℝ) :
    Fin d → ℝ :=
  fun i => ħ / m * (conj (ψ x) * partialDeriv i.succ ψ x).im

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

/-- **Local conservation of the particles**: `∂_t |ψ|² + ∇·j = 0`. -/
theorem SolvesGrossPitaevskii.continuity (hψ : SolvesGrossPitaevskii ħ m g V ψ)
    (x : Fin (d + 1) → ℝ) :
    partialDeriv 0 (fun y => ‖ψ y‖ ^ 2) x + spatialDiv (current ħ m ψ) x = 0 := by
  have h1 : Differentiable ℝ ψ := hψ.contDiff.differentiable two_ne_zero
  have h2 : ∀ i, Differentiable ℝ (partialDeriv i ψ) := fun i =>
    (contDiff_partialDeriv (n := 1) hψ.contDiff).differentiable one_ne_zero
  have hdiv : spatialDiv (current ħ m ψ) x
      = ħ / m * (conj (ψ x) * spatialLaplacian ψ x).im := by
    rw [spatialDiv, spatialLaplacian, Finset.mul_sum, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : DifferentiableAt ℝ (fun y => (conj (ψ y) * partialDeriv i.succ ψ y).im) x :=
      Complex.imCLM.differentiableAt.comp x ((h1 x).star.mul (h2 i.succ x))
    have e : (fun y => current ħ m ψ y i)
        = fun y => ħ / m * (conj (ψ y) * partialDeriv i.succ ψ y).im := rfl
    rw [e, partialDeriv_const_mul _ hd, partialDeriv_im_conj_mul (h1 x) (h2 i.succ x),
      Complex.add_im]
    have : (conj (partialDeriv i.succ ψ x) * partialDeriv i.succ ψ x).im = 0 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]
    rw [this, zero_add]
  rw [partialDeriv_norm_sq (h1 x), hdiv]
  have heq := congrArg (fun z => (conj (ψ x) * z).im) (hψ.eq x)
  set a := conj (ψ x) * partialDeriv 0 ψ x with ha
  set b := conj (ψ x) * spatialLaplacian ψ x with hb
  have e1 : conj (ψ x) * (Complex.I * ħ * partialDeriv 0 ψ x) = (ħ : ℂ) * (Complex.I * a) := by
    rw [ha]
    ring
  have e2 : conj (ψ x) * (-(ħ ^ 2 / (2 * m) : ℝ) * spatialLaplacian ψ x
        + (V x + g * ‖ψ x‖ ^ 2 : ℝ) * ψ x)
      = ((-(ħ ^ 2 / (2 * m)) : ℝ) : ℂ) * b
        + (((V x + g * ‖ψ x‖ ^ 2) * Complex.normSq (ψ x) : ℝ) : ℂ) := by
    rw [hb, Complex.ofReal_mul (V x + g * ‖ψ x‖ ^ 2), Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_neg]
    ring
  simp only [e1, e2, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero,
    Complex.I_mul_im] at heq
  have hħ := hψ.hbar_pos.ne'
  have hm := hψ.mass_pos.ne'
  have h3 : a.re = -(ħ / (2 * m)) * b.im := by
    refine mul_left_cancel₀ hħ ?_
    rw [heq]
    ring
  rw [h3]
  ring

end PhysicsMath.CondensedMatter.BoseCondensate
