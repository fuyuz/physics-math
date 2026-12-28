module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# States that decay

The amplitudes of unstable states that mix, such as the neutral mesons `K⁰`, `B⁰`, `D⁰` and their
antiparticles, obey `iħ ψ' = (M - iΓ/2) ψ` with self-adjoint operators `M` (masses) and `Γ`
(decay widths, `Γ ≥ 0`). The operator `M - iΓ/2` is not self-adjoint: the squared norm of `ψ`, the
probability that the state has not decayed yet, decreases at the rate `⟨ψ, Γ ψ⟩/ħ`. The solutions
exist and are unique.

## Physical assumptions
The equation of motion with the operator `M - iΓ/2` (Weisskopf and Wigner) is an input that
describes the system. `Lindblad.lean` derives it for the block of the density operator on the
states that have not decayed, from a Lindblad evolution.

## Main definitions
- `effectiveHamiltonian M Γ = M - iΓ/2`, `IsDecayEvolution`, `decayEvolution`
- `restEnergy λ = Re λ`, `decayWidth λ = -2 Im λ` of an eigenvalue `λ`

## Main results
- `IsDecayEvolution.hasDerivAt_norm_sq`: `d‖ψ‖²/dt = -⟨ψ, Γψ⟩/ħ`
- `IsDecayEvolution.antitone_norm_sq`: the norm does not increase
- `isDecayEvolution_decayEvolution`, `IsDecayEvolution.eq_decayEvolution`: existence, uniqueness
- `decayEvolution_of_eigenvector`, `norm_sq_decayEvolution_of_eigenvector`: exponential decay of
  an eigenvector with the width `-2 Im λ`

## Not covered
The exponential decay is an input here. For discrete levels that are weakly coupled to a continuum
of final states it is derived in `QuantumMechanics/DecayingStates/WeakCoupling.lean`.

## References
- V. Weisskopf, E. Wigner, *Berechnung der natürlichen Linienbreite auf Grund der Diracschen
  Lichttheorie*, Z. Phys. 63, 54 (1930)
- M. Gell-Mann, A. Pais, *Behavior of neutral particles under charge conjugation*, Phys. Rev. 97,
  1387 (1955)
-/

@[expose] public section

open Complex NormedSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace PhysicsMath.ParticlePhysics.NeutralMesons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The effective Hamiltonian** `M - iΓ/2` of unstable states, with the mass operator `M` and the
decay operator `Γ`. -/
noncomputable def effectiveHamiltonian (M Γ : H →L[ℂ] H) : H →L[ℂ] H := M - (I / 2) • Γ

/-- `ψ` solves `iħ ψ' = (M - iΓ/2) ψ`. -/
def IsDecayEvolution (ħ : ℝ) (M Γ : H →L[ℂ] H) (ψ : ℝ → H) : Prop :=
  ∀ t, HasDerivAt ψ ((-(I / ħ)) • effectiveHamiltonian M Γ (ψ t)) t

/-- The energy `Re λ` of a state with the complex eigenvalue `λ` (its mass times `c²`). -/
def restEnergy (z : ℂ) : ℝ := z.re

/-- The decay width `-2 Im λ` of a state with the complex eigenvalue `λ`. -/
def decayWidth (z : ℂ) : ℝ := -2 * z.im

/-- The solution `exp (-i t (M - iΓ/2)/ħ) ψ₀`. -/
noncomputable def decayEvolution (ħ : ℝ) (M Γ : H →L[ℂ] H) (ψ₀ : H) (t : ℝ) : H :=
  NormedSpace.exp ((t : ℂ) • (-(I / ħ)) • effectiveHamiltonian M Γ) ψ₀

variable {ħ : ℝ} {M Γ : H →L[ℂ] H} {ψ φ : ℝ → H}

/-! ### The norm -/

variable [CompleteSpace H]

/-- **What is missing has decayed**: `d‖ψ‖²/dt = -⟨ψ, Γψ⟩/ħ`. -/
theorem IsDecayEvolution.hasDerivAt_norm_sq (h : IsDecayEvolution ħ M Γ ψ) (hM : IsSelfAdjoint M)
    (hΓ : IsSelfAdjoint Γ) (t : ℝ) :
    HasDerivAt (fun s => ‖ψ s‖ ^ 2) (-((⟪ψ t, Γ (ψ t)⟫_ℂ).re) / ħ) t := by
  have h1 := (h t).inner ℂ (h t)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  have e : (fun s => ‖ψ s‖ ^ 2) = Complex.reCLM ∘ fun s => ⟪ψ s, ψ s⟫_ℂ := by
    funext s
    rw [Function.comp_apply, reCLM_apply, inner_self_eq_norm_sq_to_K]
    exact_mod_cast rfl
  rw [e]
  refine h2.congr_deriv ?_
  have hM' : ⟪M (ψ t), ψ t⟫_ℂ = ⟪ψ t, M (ψ t)⟫_ℂ := hM.isSymmetric _ _
  have hΓ' : ⟪Γ (ψ t), ψ t⟫_ℂ = ⟪ψ t, Γ (ψ t)⟫_ℂ := hΓ.isSymmetric _ _
  have hMim : (⟪ψ t, M (ψ t)⟫_ℂ).im = 0 := by
    have := congrArg Complex.im hM'
    rw [← inner_conj_symm (M (ψ t)), conj_im] at this
    linarith
  have hΓim : (⟪ψ t, Γ (ψ t)⟫_ℂ).im = 0 := by
    have := congrArg Complex.im hΓ'
    rw [← inner_conj_symm (Γ (ψ t)), conj_im] at this
    linarith
  have key : ⟪ψ t, (-(I / ħ)) • effectiveHamiltonian M Γ (ψ t)⟫_ℂ
      + ⟪(-(I / ħ)) • effectiveHamiltonian M Γ (ψ t), ψ t⟫_ℂ = -⟪ψ t, Γ (ψ t)⟫_ℂ / ħ := by
    simp only [effectiveHamiltonian, sub_apply, smul_apply, inner_smul_right, inner_smul_left,
      inner_sub_right, inner_sub_left, hM', hΓ', map_neg, map_div₀, conj_I, conj_ofReal,
      map_ofNat]
    ring_nf
    rw [I_sq]
    ring
  rw [reCLM_apply, key, div_ofReal_re, neg_re]

/-- With `Γ ≥ 0` the probability `‖ψ‖²` that the state has not decayed **does not increase**. -/
theorem IsDecayEvolution.antitone_norm_sq (h : IsDecayEvolution ħ M Γ ψ) (hħ : 0 < ħ)
    (hM : IsSelfAdjoint M) (hΓ : Γ.IsPositive) : Antitone fun t => ‖ψ t‖ ^ 2 := by
  refine antitone_of_hasDerivAt_nonpos (h.hasDerivAt_norm_sq hM hΓ.isSelfAdjoint) fun t => ?_
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hΓ.re_inner_nonneg_right (ψ t))) hħ.le

/-! ### Existence and uniqueness -/

/-- `exp (-i t (M - iΓ/2)/ħ) ψ₀` solves the equation of motion. -/
theorem isDecayEvolution_decayEvolution (ħ : ℝ) (M Γ : H →L[ℂ] H) (ψ₀ : H) :
    IsDecayEvolution ħ M Γ (decayEvolution ħ M Γ ψ₀) := fun t => by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) ((-(I / ħ)) • effectiveHamiltonian M Γ)
    (t : ℂ)).clm_apply (hasDerivAt_const (t : ℂ) ψ₀)
  refine ((h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    Complex.ofRealCLM.hasDerivAt).congr_deriv ?_
  simp [decayEvolution]

omit [CompleteSpace H] in
@[simp]
theorem decayEvolution_zero (ħ : ℝ) (M Γ : H →L[ℂ] H) (ψ₀ : H) :
    decayEvolution ħ M Γ ψ₀ 0 = ψ₀ := by
  rw [decayEvolution, ofReal_zero, zero_smul ℂ ((-(I / ħ)) • effectiveHamiltonian M Γ),
    NormedSpace.exp_zero,
    one_apply_eq_self]

omit [CompleteSpace H] in
/-- Two solutions with the same initial state agree. -/
theorem IsDecayEvolution.unique (h : IsDecayEvolution ħ M Γ ψ) (h' : IsDecayEvolution ħ M Γ φ)
    (h0 : ψ 0 = φ 0) : ψ = φ := by
  set A := ((-(I / ħ)) • effectiveHamiltonian M Γ).restrictScalars ℝ with hA
  refine ODE_solution_unique_univ (v := fun _ x => A x) (s := fun _ => Set.univ) (t₀ := 0)
    (K := ‖A‖₊) (fun _ => A.lipschitzWith.lipschitzOnWith) (fun t => ⟨?_, trivial⟩)
    (fun t => ⟨?_, trivial⟩) h0
  · exact h t
  · exact h' t

/-- **Every solution is `exp (-i t (M - iΓ/2)/ħ) ψ(0)`.** -/
theorem IsDecayEvolution.eq_decayEvolution (h : IsDecayEvolution ħ M Γ ψ) :
    ψ = decayEvolution ħ M Γ (ψ 0) :=
  h.unique (isDecayEvolution_decayEvolution ħ M Γ (ψ 0)) (decayEvolution_zero ..).symm

/-! ### Eigenvectors -/

/-- An eigenvector with the eigenvalue `λ` only gets the factor `exp (-i λ t/ħ)`. -/
theorem decayEvolution_of_eigenvector {a : H} {z : ℂ} (ha : effectiveHamiltonian M Γ a = z • a)
    (ħ t : ℝ) : decayEvolution ħ M Γ a t = Complex.exp (-(I * z * t / ħ)) • a := by
  have h : IsDecayEvolution ħ M Γ fun s => Complex.exp (-(I * z * s / ħ)) • a := fun s => by
    have h1 : HasDerivAt (fun x : ℂ => -(I * z * x / ħ)) (-(I * z / ħ)) (s : ℂ) := by
      simpa using (((hasDerivAt_id (s : ℂ)).const_mul (I * z)).div_const (ħ : ℂ)).fun_neg
    have h2 := (h1.cexp.comp_ofReal).smul_const a
    refine h2.congr_deriv ?_
    rw [map_smul, ha, smul_smul, smul_smul]
    ring_nf
  have e := h.eq_decayEvolution
  simp only [ofReal_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, one_smul] at e
  exact (congrFun e t).symm

/-- **An eigenvector decays exponentially** with the width `-2 Im λ`:
`‖ψ(t)‖² = e^{-Γ_λ t/ħ} ‖a‖²`. -/
theorem norm_sq_decayEvolution_of_eigenvector {a : H} {z : ℂ}
    (ha : effectiveHamiltonian M Γ a = z • a) (ħ t : ℝ) :
    ‖decayEvolution ħ M Γ a t‖ ^ 2 = Real.exp (-(decayWidth z * t / ħ)) * ‖a‖ ^ 2 := by
  have hre : (-(I * z * t / ħ)).re = z.im * t / ħ := by
    rw [neg_re, div_ofReal_re, re_mul_ofReal, I_mul_re]
    ring
  rw [decayEvolution_of_eigenvector ha, norm_smul, mul_pow, norm_exp, hre, ← Real.exp_natCast_mul]
  congr 2
  rw [decayWidth]
  push_cast
  ring

end PhysicsMath.ParticlePhysics.NeutralMesons
