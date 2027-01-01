module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PhysicsMath.ParticlePhysics.CPViolatingDecays.DirectViolation

/-!
# The CP asymmetry of a decaying heavy neutrino

A decay amplitude `c₀ I₀ + c₁ I₁`, with couplings `c` and loop functions `I`, has for the
antiparticle the amplitude `c₀* I₀ + c₁* I₁`. Then

`|A|² - |Ā|² = -4 Im (c₀ c₁*) Im (I₀ I₁*)`:

an asymmetry needs complex couplings and an intermediate state on the mass shell. For a heavy
Majorana neutrino of the mass `M₁` much lighter than the others, which decays into a lepton and the
Higgs particle through the Yukawa couplings `y` (rows: light flavours, columns: heavy neutrinos),

`ε₁ = -(3/16π) ∑_{j≠1} (M₁/M_j) Im ((y†y)₁ⱼ²)/(y†y)₁₁`

(Covi, Roulet, Vissani). It vanishes for real couplings, does not depend on the phases of the light
flavours, and needs two heavy neutrinos.

## Physical assumptions
Inputs: the amplitude with two contributions, and for the heavy neutrinos the value of the loop
functions in the limit `M₁ ≪ M_j`, which is the formula `heavyAsymmetry`.

## Main definitions
- `heavyAsymmetry y M i`

## Main results
- `norm_sq_loopAmplitude_sub`, `rateAsymmetry_loopAmplitude`, `norm_loopAmplitude_eq`
- `heavyAsymmetry_eq_zero_of_real`, `heavyAsymmetry_diagonal_mul`, `heavyAsymmetry_eq_zero_of_one`

## Not covered
The loop functions, degenerate heavy neutrinos (resonant leptogenesis), flavour effects.

## References
- M. Fukugita, T. Yanagida, *Baryogenesis without grand unification*, Phys. Lett. B **174**, 45
  (1986)
- L. Covi, E. Roulet, F. Vissani, *CP violating decays in leptogenesis scenarios*, Phys. Lett. B
  **384**, 169 (1996)
-/

@[expose] public section

open Complex Matrix PhysicsMath.ParticlePhysics.CPViolatingDecays
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.Leptogenesis

/-! ### Two contributions -/

/-- **Couplings and loops**: `|A|² - |Ā|² = -4 Im (c₀ c₁*) Im (I₀ I₁*)` for `A = c₀I₀ + c₁I₁` and
`Ā = c₀*I₀ + c₁*I₁`. -/
theorem norm_sq_loopAmplitude_sub (c₀ c₁ I₀ I₁ : ℂ) :
    ‖c₀ * I₀ + c₁ * I₁‖ ^ 2 - ‖conj c₀ * I₀ + conj c₁ * I₁‖ ^ 2
      = -4 * (c₀ * conj c₁).im * (I₀ * conj I₁).im := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

/-- The asymmetry `ε = (Γ - Γ̄)/(Γ + Γ̄)` of the two rates. -/
theorem rateAsymmetry_loopAmplitude (c₀ c₁ I₀ I₁ : ℂ) :
    rateAsymmetry (conj c₀ * I₀ + conj c₁ * I₁) (c₀ * I₀ + c₁ * I₁)
      = -4 * (c₀ * conj c₁).im * (I₀ * conj I₁).im
        / (‖c₀ * I₀ + c₁ * I₁‖ ^ 2 + ‖conj c₀ * I₀ + conj c₁ * I₁‖ ^ 2) := by
  rw [rateAsymmetry, norm_sq_loopAmplitude_sub]

/-- **Without an intermediate state on the mass shell**, `I₀ I₁*` real, there is no asymmetry. -/
theorem norm_loopAmplitude_eq (c₀ c₁ : ℂ) {I₀ I₁ : ℂ} (h : (I₀ * conj I₁).im = 0) :
    ‖c₀ * I₀ + c₁ * I₁‖ = ‖conj c₀ * I₀ + conj c₁ * I₁‖ := by
  have h' := norm_sq_loopAmplitude_sub c₀ c₁ I₀ I₁
  rw [h, mul_zero, sub_eq_zero] at h'
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-! ### Heavy neutrinos -/

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- **The asymmetry** `ε_i = -(3/16π) ∑_{j≠i} (M_i/M_j) Im ((y†y)_ij²)/(y†y)_ii` of the decays of
the heavy neutrino `i`, in the limit `M_i ≪ M_j`. -/
noncomputable def heavyAsymmetry (y : Matrix α κ ℂ) (M : κ → ℝ) (i : κ) : ℝ :=
  -(3 / (16 * Real.pi)) * ∑ j ∈ Finset.univ.erase i,
    M i / M j * (((yᴴ * y) i j) ^ 2).im / ((yᴴ * y) i i).re

omit [DecidableEq α] in
/-- The sum over `j ≠ i` may be taken over all heavy neutrinos: the term `j = i` vanishes. -/
theorem heavyAsymmetry_eq_sum_univ (y : Matrix α κ ℂ) (M : κ → ℝ) (i : κ) :
    heavyAsymmetry y M i = -(3 / (16 * Real.pi))
      * ((∑ j, M i / M j * (((yᴴ * y) i j) ^ 2).im) / ((yᴴ * y) i i).re) := by
  have h : ((yᴴ * y) i i).im = 0 :=
    conj_eq_iff_im.1 ((isHermitian_conjTranspose_mul_self y).apply i i)
  rw [heavyAsymmetry, ← Finset.sum_div, Finset.sum_erase]
  rw [sq, mul_im, h, mul_zero, zero_mul, add_zero, mul_zero]

omit [DecidableEq α] in
/-- **No asymmetry for real couplings.** -/
theorem heavyAsymmetry_eq_zero_of_real {y : Matrix α κ ℂ} (hy : ∀ a k, (y a k).im = 0)
    (M : κ → ℝ) (i : κ) : heavyAsymmetry y M i = 0 := by
  have h : ∀ j, (((yᴴ * y) i j) ^ 2).im = 0 := fun j => by
    have e : ((yᴴ * y) i j).im = 0 := by
      rw [Matrix.mul_apply, im_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [conjTranspose_apply, star_def, mul_im, conj_im, hy, hy, neg_zero, mul_zero, zero_mul,
        add_zero]
    rw [sq, mul_im, e, mul_zero, zero_mul, add_zero]
  simp only [heavyAsymmetry, h, mul_zero, zero_div, Finset.sum_const_zero]

/-- **The phases of the light flavours do not matter.** -/
theorem heavyAsymmetry_diagonal_mul (θ : α → ℝ) (y : Matrix α κ ℂ) (M : κ → ℝ) (i : κ) :
    heavyAsymmetry (diagonal (fun a => exp (θ a * I)) * y) M i = heavyAsymmetry y M i := by
  have h : (diagonal (fun a => exp (θ a * I)) * y)ᴴ * (diagonal (fun a => exp (θ a * I)) * y)
      = yᴴ * y := by
    have hD : (diagonal fun a => exp (θ a * I))ᴴ * (diagonal fun a => exp (θ a * I)) = 1 := by
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      refine congrArg diagonal (funext fun a => ?_)
      rw [Pi.star_apply, star_def, ← exp_conj, map_mul, conj_ofReal, conj_I, ← exp_add, mul_neg,
        neg_add_cancel, exp_zero]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ y, hD, Matrix.one_mul]
  rw [heavyAsymmetry, heavyAsymmetry, h]

omit [DecidableEq α] in
/-- **A single heavy neutrino gives no asymmetry.** -/
theorem heavyAsymmetry_eq_zero_of_one [Subsingleton κ] (y : Matrix α κ ℂ) (M : κ → ℝ) (i : κ) :
    heavyAsymmetry y M i = 0 := by
  have h : Finset.univ.erase i = (∅ : Finset κ) :=
    Finset.eq_empty_of_forall_notMem fun j hj =>
      Finset.ne_of_mem_erase hj (Subsingleton.elim j i)
  rw [heavyAsymmetry, h, Finset.sum_empty, mul_zero]

end PhysicsMath.ParticlePhysics.Leptogenesis
