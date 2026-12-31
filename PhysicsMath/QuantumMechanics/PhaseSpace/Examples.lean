module

public import PhysicsMath.Mathematics.GaussianFourierMoment
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Eigenfunctions
public import PhysicsMath.QuantumMechanics.PhaseSpace.Wigner

/-!
# Examples of Wigner functions

With `ρ² = x²/ℓ² + p²ℓ²/ħ²`, the ground state of the harmonic oscillator of length `ℓ` has the
positive Gaussian `e^{−ρ²}/(πħ)`, the first excited state has `(2ρ² − 1) e^{−ρ²}/(πħ)`, which is
negative near the origin. A state that is displaced in position and momentum has the displaced
function. The superposition of two displaced ground states has, besides the two Gaussians, a third
one half way between them that oscillates: the interference term.

## Physical input
The oscillator of `HarmonicOscillator`.

## Main definitions
- `displace ħ a b ψ`: `ψ(x − a) e^{ib(x − a/2)/ħ}`

## Main results
- `wigner_groundState`, `wigner_eigenfunction_one`, `wigner_eigenfunction_one_neg`
- `crossWigner_displace`, `wigner_displace`: **Wigner's function moves with the state**
- `wigner_displace_add`: **the interference term** of two displaced ground states

## Not covered
Wigner functions of the higher eigenfunctions (Laguerre polynomials).

## References
- E. Wigner, *On the Quantum Correction For Thermodynamic Equilibrium*, Phys. Rev. 40, 749 (1932),
  doi 10.1103/PhysRev.40.749
-/

@[expose] public section

open MeasureTheory SchwartzMap Polynomial
open scoped ComplexConjugate SchwartzMap Real

namespace PhysicsMath.QuantumMechanics.PhaseSpace

open Mathematics HarmonicOscillator

/-- The state `ψ` displaced by `a` in position and by `b` in momentum (Weyl's operator). -/
noncomputable def displace (ħ a b : ℝ) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  smulLeftCLM ℂ (fun x : ℝ => Complex.exp ((b * (x - a / 2) / ħ : ℝ) * Complex.I))
    (compSubConstCLM ℂ a ψ)

/-- The values of the displaced state. -/
theorem displace_apply (ħ a b : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    displace ħ a b ψ x = Complex.exp ((b * (x - a / 2) / ħ : ℝ) * Complex.I) * ψ (x - a) := by
  have h : (fun x : ℝ => Complex.exp ((b * (x - a / 2) / ħ : ℝ) * Complex.I)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp (by
      simp only [div_eq_mul_inv]
      fun_prop)
  rw [displace, smulLeftCLM_apply_apply h, compSubConstCLM_apply, smul_eq_mul]

/-- **The cross Wigner function of two displaced states** is the one of the states, moved to the
point half way between the displacements, times a phase. -/
theorem crossWigner_displace (ħ a₁ b₁ a₂ b₂ : ℝ) (ψ φ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    crossWigner ħ (displace ħ a₁ b₁ ψ) (displace ħ a₂ b₂ φ) x p
      = Complex.exp (((p * (a₁ - a₂) - x * (b₁ - b₂) + (a₂ * b₁ - a₁ * b₂) / 2) / ħ : ℝ)
          * Complex.I)
        * crossWigner ħ ψ φ (x - (a₁ + a₂) / 2) (p - (b₁ + b₂) / 2) := by
  set θ : ℝ := (p * (a₁ - a₂) - x * (b₁ - b₂) + (a₂ * b₁ - a₁ * b₂) / 2) / ħ with hθ
  rw [crossWigner, crossWigner, mul_left_comm]
  congr 1
  rw [← integral_const_mul, ← integral_sub_right_eq_self (fun z => Complex.exp (θ * Complex.I)
    * (pairKernel ψ φ (x - (a₁ + a₂) / 2) z
      * Complex.exp ((2 * (p - (b₁ + b₂) / 2) * z / ħ : ℝ) * Complex.I))) ((a₁ - a₂) / 2)]
  congr 1
  funext y
  have h1 : x - (a₁ + a₂) / 2 + (y - (a₁ - a₂) / 2) = x + y - a₁ := by ring
  have h2 : x - (a₁ + a₂) / 2 - (y - (a₁ - a₂) / 2) = x - y - a₂ := by ring
  rw [pairKernel_apply, pairKernel_apply, displace_apply, displace_apply, h1, h2, map_mul,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have e : Complex.exp (((b₁ * (x + y - a₁ / 2) / ħ : ℝ) : ℂ) * -Complex.I)
        * Complex.exp (((b₂ * (x - y - a₂ / 2) / ħ : ℝ) : ℂ) * Complex.I)
        * Complex.exp (((2 * p * y / ħ : ℝ) : ℂ) * Complex.I)
      = Complex.exp (θ * Complex.I)
        * Complex.exp (((2 * (p - (b₁ + b₂) / 2) * (y - (a₁ - a₂) / 2) / ħ : ℝ) : ℂ)
          * Complex.I) := by
    simp only [← Complex.exp_add]
    congr 1
    rw [hθ]
    push_cast
    ring
  linear_combination (conj (ψ (x + y - a₁)) * φ (x - y - a₂)) * e

/-- **Wigner's function of a displaced state is the displaced function.** -/
theorem wigner_displace (ħ a b : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wigner ħ (displace ħ a b ψ) x p = wigner ħ ψ (x - a) (p - b) := by
  have h : ∀ c : ℝ, (c + c) / 2 = c := fun c => by ring
  have h0 : (p * (a - a) - x * (b - b) + (a * b - a * b) / 2) / ħ = 0 := by ring
  rw [wigner, crossWigner_displace, h, h, h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_mul, wigner]

variable (o : Oscillator)

/-- `ρ² = x²/ℓ² + p²ℓ²/ħ²`. -/
noncomputable def radiusSq (x p : ℝ) : ℝ := x ^ 2 / o.length ^ 2 + p ^ 2 * o.length ^ 2 / o.hbar ^ 2

private theorem conj_mul_groundState (x y : ℝ) :
    conj (groundState o (x + y)) * groundState o (x - y)
      = (((Real.sqrt π * o.length)⁻¹ * Real.exp (-(x ^ 2 / o.length ^ 2)) : ℝ) : ℂ)
        * Complex.exp (-((o.length ^ 2)⁻¹ : ℝ) * y ^ 2) := by
  have hl := o.length_pos
  have hpos : 0 ≤ Real.sqrt π * o.length := mul_nonneg (Real.sqrt_nonneg _) hl.le
  have hs : ((Real.sqrt (Real.sqrt π * o.length) : ℂ))⁻¹
        * ((Real.sqrt (Real.sqrt π * o.length) : ℂ))⁻¹
      = (((Real.sqrt π * o.length)⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos, Complex.ofReal_inv]
  have he : Complex.exp (-((x + y) ^ 2 / (2 * o.length ^ 2) : ℝ))
        * Complex.exp (-((x - y) ^ 2 / (2 * o.length ^ 2) : ℝ))
      = Complex.exp ((-(x ^ 2 / o.length ^ 2) : ℝ))
        * Complex.exp (-((o.length ^ 2)⁻¹ : ℝ) * y ^ 2) := by
    have hl' := ofReal_length_ne_zero o
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [groundState_apply, groundState_apply, map_mul, map_inv₀, Complex.conj_ofReal,
    ← Complex.exp_conj, map_neg, Complex.conj_ofReal, mul_mul_mul_comm, hs, he,
    Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc]

private theorem sqrt_pi_div_exponent :
    Real.sqrt (π / (o.length ^ 2)⁻¹) = Real.sqrt π * o.length := by
  rw [div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq o.length_pos.le]

private theorem gaussian_integral (p : ℝ) :
    ∫ y : ℝ, Complex.exp (-((o.length ^ 2)⁻¹ : ℝ) * y ^ 2)
        * Complex.exp ((2 * p / o.hbar * y : ℝ) * Complex.I)
      = (Real.sqrt π * o.length * Real.exp (-(p ^ 2 * o.length ^ 2 / o.hbar ^ 2)) : ℝ) := by
  have hl := o.length_pos
  have hħ := o.hbar_pos
  rw [integral_gaussian_mul_cexp (inv_pos.mpr (pow_pos hl 2)), sqrt_pi_div_exponent]
  congr 3
  field_simp
  ring

private theorem exp_radiusSq (x p : ℝ) :
    Real.exp (-radiusSq o x p) = Real.exp (-(x ^ 2 / o.length ^ 2))
      * Real.exp (-(p ^ 2 * o.length ^ 2 / o.hbar ^ 2)) := by
  rw [← Real.exp_add, radiusSq, neg_add]

/-- **The ground state**: `W = e^{−ρ²}/(πħ)`. -/
theorem crossWigner_groundState (x p : ℝ) :
    crossWigner o.hbar (groundState o) (groundState o) x p
      = ((π * o.hbar)⁻¹ * Real.exp (-radiusSq o x p) : ℝ) := by
  have hpt : ∀ y : ℝ, pairKernel (groundState o) (groundState o) x y
        * Complex.exp ((2 * p * y / o.hbar : ℝ) * Complex.I)
      = (((Real.sqrt π * o.length)⁻¹ * Real.exp (-(x ^ 2 / o.length ^ 2)) : ℝ) : ℂ)
        * (Complex.exp (-((o.length ^ 2)⁻¹ : ℝ) * y ^ 2)
          * Complex.exp ((2 * p / o.hbar * y : ℝ) * Complex.I)) := by
    intro y
    rw [pairKernel_apply, conj_mul_groundState, mul_assoc, div_mul_eq_mul_div]
  rw [crossWigner]
  simp only [hpt]
  rw [integral_const_mul, gaussian_integral, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    exp_radiusSq]
  congr 1
  have h1 : Real.sqrt π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2 := o.length_pos.ne'
  field_simp

/-- **The ground state has a positive Gaussian**: `W = e^{−ρ²}/(πħ)`. -/
theorem wigner_groundState (x p : ℝ) :
    wigner o.hbar (groundState o) x p = (π * o.hbar)⁻¹ * Real.exp (-radiusSq o x p) := by
  rw [wigner, crossWigner_groundState, Complex.ofReal_re]

/-- The first excited state is `√2 x φ₀/ℓ`. -/
theorem eigenfunction_one_apply (x : ℝ) :
    eigenfunction o 1 x = ((Real.sqrt 2 * x / o.length : ℝ) : ℂ) * groundState o x := by
  rw [eigenfunction_apply, hermite_one, aeval_X, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, inv_one, one_mul]

/-- **The first excited state**: `W = (2ρ² − 1) e^{−ρ²}/(πħ)`. -/
theorem wigner_eigenfunction_one (x p : ℝ) :
    wigner o.hbar (eigenfunction o 1) x p
      = (π * o.hbar)⁻¹ * (2 * radiusSq o x p - 1) * Real.exp (-radiusSq o x p) := by
  have hl := o.length_pos
  have hħ := o.hbar_pos
  set c : ℝ := (o.length ^ 2)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr (pow_pos hl 2)
  set A : ℝ := (Real.sqrt π * o.length)⁻¹ * Real.exp (-(x ^ 2 / o.length ^ 2))
    * (2 / o.length ^ 2) with hA
  set t : ℝ := 2 * p / o.hbar with ht
  have hpt : ∀ y : ℝ, pairKernel (eigenfunction o 1) (eigenfunction o 1) x y
        * Complex.exp ((2 * p * y / o.hbar : ℝ) * Complex.I)
      = (A : ℂ) * ((x : ℂ) ^ 2 * (Complex.exp (-c * y ^ 2)
            * Complex.exp ((t * y : ℝ) * Complex.I))
          - (y : ℂ) ^ 2 * Complex.exp (-c * y ^ 2) * Complex.exp ((t * y : ℝ) * Complex.I)) := by
    intro y
    have hs : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
    have e : 2 * p * y / o.hbar = t * y := by
      rw [ht]
      ring
    rw [pairKernel_apply, eigenfunction_one_apply, eigenfunction_one_apply, map_mul,
      Complex.conj_ofReal, mul_mul_mul_comm, conj_mul_groundState, e, hA, ← hc]
    push_cast
    have hl' := ofReal_length_ne_zero o
    field_simp
    rw [hs]
    ring
  have hi : ∀ n : ℕ, Integrable fun y : ℝ => (y : ℂ) ^ n * Complex.exp (-c * y ^ 2)
      * Complex.exp ((t * y : ℝ) * Complex.I) := by
    intro n
    refine Integrable.mul_bdd (c := 1) ?_ (by fun_prop)
      (ae_of_all _ fun y => (Complex.norm_exp_ofReal_mul_I _).le)
    refine (polyGaussian hc0 (X ^ n)).integrable.congr (ae_of_all _ fun y => ?_)
    rw [polyGaussian_apply, eval_pow, eval_X]
  have h0 := hi 0
  simp only [pow_zero, one_mul] at h0
  rw [wigner, crossWigner]
  simp only [hpt]
  rw [integral_const_mul, integral_sub (h0.const_mul _) (hi 2), integral_const_mul,
    integral_sq_mul_gaussian_mul_cexp hc0, ← sub_mul, gaussian_integral, ← Complex.ofReal_pow,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re, exp_radiusSq, radiusSq, hA, hc, ht]
  have h1 : Real.sqrt π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp
  ring

/-- **The first excited state has a negative Wigner function** where `ρ² < 1/2`. -/
theorem wigner_eigenfunction_one_neg {x p : ℝ} (h : radiusSq o x p < 1 / 2) :
    wigner o.hbar (eigenfunction o 1) x p < 0 := by
  have := o.hbar_pos
  rw [wigner_eigenfunction_one]
  refine mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ?_ (by linarith)) (Real.exp_pos _)
  positivity

/-- The additivity of the cross Wigner function, for a sum of two states. -/
theorem wigner_add (ħ : ℝ) (ψ φ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wigner ħ (ψ + φ) x p
      = wigner ħ ψ x p + wigner ħ φ x p + 2 * (crossWigner ħ ψ φ x p).re := by
  have hi : ∀ f g : 𝓢(ℝ, ℂ), Integrable fun y : ℝ => pairKernel f g x y
      * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I) := by
    intro f g
    refine (pairKernel f g x).integrable.mul_bdd (c := 1) (by fun_prop)
      (ae_of_all _ fun y => (Complex.norm_exp_ofReal_mul_I _).le)
  have h : crossWigner ħ (ψ + φ) (ψ + φ) x p = crossWigner ħ ψ ψ x p + crossWigner ħ φ φ x p
      + (crossWigner ħ ψ φ x p + conj (crossWigner ħ ψ φ x p)) := by
    have e : ∫ y, pairKernel (ψ + φ) (ψ + φ) x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I)
        = ((∫ y, pairKernel ψ ψ x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I))
          + ∫ y, pairKernel φ φ x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I))
          + ((∫ y, pairKernel ψ φ x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I))
          + ∫ y, pairKernel φ ψ x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I)) := by
      have h1 : Integrable fun y => pairKernel ψ ψ x y
            * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I)
          + pairKernel φ φ x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I) :=
        (hi ψ ψ).add (hi φ φ)
      have h2 : Integrable fun y => pairKernel ψ φ x y
            * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I)
          + pairKernel φ ψ x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I) :=
        (hi ψ φ).add (hi φ ψ)
      rw [← integral_add (hi ψ ψ) (hi φ φ), ← integral_add (hi ψ φ) (hi φ ψ),
        ← integral_add h1 h2]
      congr 1
      funext y
      simp only [pairKernel_apply, add_apply, map_add]
      ring
    rw [conj_crossWigner]
    simp only [crossWigner]
    rw [e]
    ring
  rw [wigner, h, Complex.add_re, Complex.add_re, Complex.add_re, Complex.conj_re, ← wigner,
    ← wigner]
  ring

/-- **The superposition of two displaced ground states**: the two Gaussians and, half way between
them, an interference term that oscillates. -/
theorem wigner_displace_add (a₁ b₁ a₂ b₂ x p : ℝ) :
    wigner o.hbar (displace o.hbar a₁ b₁ (groundState o)
        + displace o.hbar a₂ b₂ (groundState o)) x p
      = wigner o.hbar (groundState o) (x - a₁) (p - b₁)
        + wigner o.hbar (groundState o) (x - a₂) (p - b₂)
        + 2 * Real.cos ((p * (a₁ - a₂) - x * (b₁ - b₂) + (a₂ * b₁ - a₁ * b₂) / 2) / o.hbar)
          * wigner o.hbar (groundState o) (x - (a₁ + a₂) / 2) (p - (b₁ + b₂) / 2) := by
  have hr : crossWigner o.hbar (groundState o) (groundState o) (x - (a₁ + a₂) / 2)
        (p - (b₁ + b₂) / 2)
      = (wigner o.hbar (groundState o) (x - (a₁ + a₂) / 2) (p - (b₁ + b₂) / 2) : ℂ) :=
    crossWigner_self _ _ _ _
  rw [wigner_add, wigner_displace, wigner_displace, crossWigner_displace, hr, Complex.re_mul_ofReal,
    Complex.exp_ofReal_mul_I_re, mul_assoc]

end PhysicsMath.QuantumMechanics.PhaseSpace
