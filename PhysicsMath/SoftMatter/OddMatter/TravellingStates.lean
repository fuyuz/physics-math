module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhysicsMath.Mathematics.GradientFlowPeriodic

/-!
# Travelling instead of coming to rest

A system that relaxes towards equilibrium, `φ' = -M(φ) ∇F(φ)` with a positive mobility `M`, cannot
repeat itself: there are no oscillations and no travelling states. With a non-reciprocal coupling
there are. The simplest example is a complex conserved field with an imaginary coefficient,

`∂_t φ = ∂_xx (-φ + |φ|² φ - ∂_xx φ + i δ φ)`,

which has exact travelling waves.

## Physical assumptions
Both equations of motion are inputs that describe the system: relaxation with a symmetric mobility,
and the non-reciprocal model of Cahn and Hilliard of Saha, Agudo-Canalejo and Golestanian and of
You, Baskaran and Marchetti, here without noise, on a line, with the coefficients set to `1`.

## Main results
- `IsRelaxationalMotion.antitone`, `IsRelaxationalMotion.eq_of_periodic`: **no periodic motion in
  equilibrium** (finitely or infinitely many variables of a Hilbert space)
- `isNonreciprocalCahnHilliard_wave`: **`φ = ρ e^{i(qx - δq²t)}` with `ρ² = 1 - q²` solves the full
  nonlinear equation**
- `wave_static_iff`: this wave stands still iff `δ q² = 0`

The stability of the wave is in `TravellingStability.lean`.

## Not covered
Noise, existence and uniqueness of solutions of the field equation, and more than one dimension.

## References
- S. Saha, J. Agudo-Canalejo, R. Golestanian, *Scalar active mixtures: the nonreciprocal
  Cahn–Hilliard model*, Phys. Rev. X **10**, 041009 (2020)
- Z. You, A. Baskaran, M. C. Marchetti, *Nonreciprocity as a generic route to traveling states*,
  Proc. Natl. Acad. Sci. USA **117**, 19767 (2020)
-/

@[expose] public section

open Complex Function PhysicsMath.Mathematics
open scoped ContDiff Gradient

namespace PhysicsMath.SoftMatter.OddMatter

/-! ### Relaxation -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Relaxation towards equilibrium**: `φ' = -M(φ) ∇F(φ)` with a differentiable free energy `F`
and a symmetric positive semidefinite mobility `M`. -/
structure IsRelaxationalMotion (F : E → ℝ) (M : E → E →L[ℝ] E) (φ : ℝ → E) : Prop where
  differentiable : Differentiable ℝ F
  isPositive : ∀ y, (M y).IsPositive
  eq : ∀ t, HasDerivAt φ (-(M (φ t) (∇ F (φ t)))) t

variable {F : E → ℝ} {M : E → E →L[ℝ] E} {φ : ℝ → E}

/-- The free energy does not increase. -/
theorem IsRelaxationalMotion.antitone (h : IsRelaxationalMotion F M φ) :
    Antitone fun t => F (φ t) :=
  antitone_comp_of_gradientFlow h.differentiable h.isPositive h.eq

/-- **No travelling or oscillating states in equilibrium**: a periodic motion is constant. -/
theorem IsRelaxationalMotion.eq_of_periodic (h : IsRelaxationalMotion F M φ) {T : ℝ} (hT : 0 < T)
    (hp : Periodic φ T) (s t : ℝ) : φ s = φ t :=
  eq_of_periodic_gradientFlow h.differentiable h.isPositive h.eq hT hp s t

/-! ### The non-reciprocal equation of Cahn and Hilliard -/

/-- The (complex) chemical potential `-φ + |φ|² φ - φ'' + i δ φ` of the profile `w`. The last term
does not come from a free energy. -/
noncomputable def nrPotential (δ : ℝ) (w : ℝ → ℂ) (x : ℝ) : ℂ :=
  -w x + (normSq (w x) : ℂ) * w x - deriv (deriv w) x + I * δ * w x

/-- A solution of `∂_t φ = ∂_xx (-φ + |φ|² φ - ∂_xx φ + i δ φ)`, four times continuously
differentiable in space. -/
structure IsNonreciprocalCahnHilliard (δ : ℝ) (φ : ℝ → ℝ → ℂ) : Prop where
  contDiff : ∀ t, ContDiff ℝ 4 (φ t)
  eq : ∀ t x, HasDerivAt (fun s => φ s x) (deriv (deriv (nrPotential δ (φ t))) x) t

/-- The wave `ρ e^{i(qx - δq²t)}`. -/
noncomputable def nrWave (ρ q δ : ℝ) : ℝ → ℝ → ℂ :=
  fun t x => ρ * cexp (I * (q * x - δ * q ^ 2 * t))

/-- The derivative of `c e^{i q x}` with respect to `x`. -/
theorem deriv_mul_cexp (c : ℂ) (q b : ℝ) :
    (deriv fun x : ℝ => c * cexp (I * (q * x - b)))
      = fun x : ℝ => I * q * c * cexp (I * (q * x - b)) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => I * ((q : ℂ) * x - b)) (I * q) x := by
    simpa using (((hasDerivAt_id x).ofReal_comp.const_mul (q : ℂ)).sub_const (b : ℂ)).const_mul I
  rw [(h.cexp.const_mul c).deriv]
  ring

theorem nrWave_eq (ρ q δ t : ℝ) :
    nrWave ρ q δ t = fun x : ℝ => (ρ : ℂ) * cexp (I * (q * x - (δ * q ^ 2 * t : ℝ))) := by
  funext x
  rw [nrWave]
  push_cast
  ring_nf

theorem normSq_nrWave (ρ q δ t x : ℝ) : normSq (nrWave ρ q δ t x) = ρ ^ 2 := by
  have h : I * (q * x - δ * q ^ 2 * t) = ((q * x - δ * q ^ 2 * t : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [nrWave, h, map_mul, normSq_ofReal, normSq_eq_norm_sq (cexp _), norm_exp_ofReal_mul_I]
  ring

/-- On the wave with `ρ² = 1 - q²` the chemical potential is `i δ φ`. -/
theorem nrPotential_nrWave {ρ q : ℝ} (h : ρ ^ 2 = 1 - q ^ 2) (δ t : ℝ) :
    nrPotential δ (nrWave ρ q δ t)
      = fun x : ℝ => I * δ * ρ * cexp (I * (q * x - (δ * q ^ 2 * t : ℝ))) := by
  funext x
  have hC : (ρ : ℂ) ^ 2 = 1 - (q : ℂ) ^ 2 := by exact_mod_cast h
  rw [nrPotential, normSq_nrWave, nrWave_eq, deriv_mul_cexp, deriv_mul_cexp]
  push_cast
  linear_combination ((ρ : ℂ) * cexp (I * (q * x - δ * q ^ 2 * t))) * hC
    - (q ^ 2 * ρ * cexp (I * (q * x - δ * q ^ 2 * t))) * I_sq

/-- **An exact travelling wave** of the full nonlinear equation: `ρ e^{i(qx - δq²t)}` with
`ρ² = 1 - q²`. Its frequency is `+δq²`. -/
theorem isNonreciprocalCahnHilliard_wave {ρ q : ℝ} (h : ρ ^ 2 = 1 - q ^ 2) (δ : ℝ) :
    IsNonreciprocalCahnHilliard δ (nrWave ρ q δ) := by
  refine ⟨fun t => ?_, fun t x => ?_⟩
  · unfold nrWave
    exact contDiff_const.mul ((contDiff_const.mul
      ((contDiff_const.mul ofRealCLM.contDiff).sub contDiff_const)).cexp)
  · rw [nrPotential_nrWave h, deriv_mul_cexp, deriv_mul_cexp]
    have ht : HasDerivAt (fun s : ℝ => I * (q * x - δ * q ^ 2 * s)) (I * -(δ * q ^ 2)) t := by
      have := (((hasDerivAt_id t).ofReal_comp.const_mul ((δ : ℂ) * q ^ 2)).const_sub
        ((q : ℂ) * x)).const_mul I
      simpa using this
    refine (ht.cexp.const_mul (ρ : ℂ)).congr_deriv ?_
    push_cast
    linear_combination (-(I * δ * q ^ 2 * ρ * cexp (I * (q * x - δ * q ^ 2 * t)))) * I_sq

/-- **The wave stands still iff `δ q² = 0`**: for `q ≠ 0` it travels exactly if the coupling is
non-reciprocal. -/
theorem wave_static_iff {ρ q δ : ℝ} (hρ : ρ ≠ 0) :
    (∀ t x, nrWave ρ q δ t x = nrWave ρ q δ 0 x) ↔ δ * q ^ 2 = 0 := by
  constructor
  · intro h
    by_contra h0
    have h1 := h (Real.pi / (δ * q ^ 2)) 0
    have hπ : (δ : ℂ) * q ^ 2 * ((Real.pi / (δ * q ^ 2) : ℝ) : ℂ) = (Real.pi : ℂ) := by
      have : δ * q ^ 2 * (Real.pi / (δ * q ^ 2)) = Real.pi := mul_div_cancel₀ _ h0
      exact_mod_cast this
    rw [nrWave, nrWave, hπ] at h1
    simp only [ofReal_zero, mul_zero, zero_sub, sub_self, Complex.exp_zero, mul_one, mul_neg] at h1
    rw [Complex.exp_neg, mul_comm I, exp_pi_mul_I] at h1
    have h2 : (ρ : ℂ) * (-1) = ρ := by simpa using h1
    have h3 : (ρ : ℂ) = 0 := by linear_combination -h2 / 2
    exact hρ (by exact_mod_cast h3)
  · intro h t x
    have h' : (δ : ℂ) * q ^ 2 = 0 := by exact_mod_cast h
    simp only [nrWave, h', zero_mul]

end PhysicsMath.SoftMatter.OddMatter
