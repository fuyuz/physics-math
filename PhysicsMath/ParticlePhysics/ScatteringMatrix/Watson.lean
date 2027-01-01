module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.LinearCombination

/-!
# Watson's theorem

Let `S` be a unitary symmetric matrix of two channels with `S₁₁ = η e^{2iδ₁}` and
`S₂₂ = η' e^{2iδ₂}`, `η, η' ≥ 0`. Then `η = η'`, and if `η > 0`,
`S₁₂ = ± i √(1 - η²) e^{i(δ₁ + δ₂)}`: **the phase of the transition is fixed by the scattering in
the two channels**. For a transition from a channel without scattering, `δ₁ = 0`, the phase of the
amplitude is that of the scattering of the products (up to a sign and the factor `i`).

## Physical assumptions
The conservation of probability among two channels, `S` unitary, and reversal of time, `S`
symmetric. Both describe the matrix `S`; a third open channel would spoil the statement. Watson's
use for a weak decay or a photoproduction treats the weak channel to first order; here the two
channel statement is exact.

## Main results
- `inelasticity_eq`: `η = η'`
- `watson`: **the phase of the transition**
- `watson_no_initial_scattering`

## Not covered
More than two open channels. A weak interaction is treated to first order, for any number of
channels, in `ParticlePhysics/CPViolatingDecays/TotalRates.lean`.

## References
- K. M. Watson, *The Effect of Final State Interactions on Reaction Cross Sections*, Phys. Rev.
  **88**, 1163 (1952), doi 10.1103/PhysRev.88.1163
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.ScatteringMatrix

variable {S : Matrix (Fin 2) (Fin 2) ℂ} {η η' δ₁ δ₂ : ℝ}

private theorem column_relations (hS : S ∈ unitaryGroup (Fin 2) ℂ) (hsym : Sᵀ = S) :
    normSq (S 0 0) + normSq (S 0 1) = 1 ∧ normSq (S 1 1) + normSq (S 0 1) = 1 ∧
      conj (S 0 0) * S 0 1 + conj (S 0 1) * S 1 1 = 0 := by
  have h10 : S 1 0 = S 0 1 := by
    conv_lhs => rw [← hsym]
    rfl
  have h := mem_unitaryGroup_iff'.1 hS
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, star_apply, star_def, h10, one_apply_eq,
    one_apply_ne (zero_ne_one (α := Fin 2)), ← normSq_eq_conj_mul_self] at h00 h11 h01
  refine ⟨by exact_mod_cast h00, ?_, h01⟩
  rw [add_comm]
  exact_mod_cast h11

private theorem normSq_polar (η δ : ℝ) : normSq ((η : ℂ) * cexp (2 * δ * I)) = η ^ 2 := by
  have h : ‖cexp (2 * δ * I)‖ = 1 := by
    rw [show (2 : ℂ) * δ * I = ((2 * δ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  rw [map_mul, normSq_ofReal, normSq_eq_norm_sq (cexp _), h, one_pow, mul_one, sq]

/-- **The two channels have the same inelasticity.** -/
theorem inelasticity_eq (hS : S ∈ unitaryGroup (Fin 2) ℂ) (hsym : Sᵀ = S) (hη : 0 ≤ η)
    (hη' : 0 ≤ η') (h1 : S 0 0 = η * cexp (2 * δ₁ * I)) (h2 : S 1 1 = η' * cexp (2 * δ₂ * I)) :
    η = η' := by
  obtain ⟨c0, c1, -⟩ := column_relations hS hsym
  rw [h1, normSq_polar] at c0
  rw [h2, normSq_polar] at c1
  exact (sq_eq_sq₀ hη hη').1 (by linarith)

/-- **Watson's theorem**: `S₁₂ = ± i √(1 - η²) e^{i(δ₁ + δ₂)}`. -/
theorem watson (hS : S ∈ unitaryGroup (Fin 2) ℂ) (hsym : Sᵀ = S) (hη : 0 < η) (hη' : 0 ≤ η')
    (h1 : S 0 0 = η * cexp (2 * δ₁ * I)) (h2 : S 1 1 = η' * cexp (2 * δ₂ * I)) :
    S 0 1 = I * √(1 - η ^ 2) * cexp ((δ₁ + δ₂) * I)
      ∨ S 0 1 = -(I * √(1 - η ^ 2) * cexp ((δ₁ + δ₂) * I)) := by
  obtain rfl := inelasticity_eq hS hsym hη.le hη' h1 h2
  obtain ⟨c0, -, c2⟩ := column_relations hS hsym
  rw [h1, normSq_polar] at c0
  set u := S 0 1 * cexp (-((δ₁ + δ₂) * I)) with hu
  have hw : S 0 1 = u * cexp ((δ₁ + δ₂) * I) := by
    rw [hu, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hconj : ∀ x : ℝ, conj (cexp (x * I)) = cexp (-(x * I)) := fun x => by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  -- the columns are orthogonal: `u` is imaginary
  have hre : u.re = 0 := by
    have e : conj (S 0 0) * S 0 1 + conj (S 0 1) * S 1 1
        = (η : ℂ) * cexp (((δ₂ - δ₁ : ℝ) : ℂ) * I) * (u + conj u) := by
      have e1 : (η : ℂ) * cexp (-(((2 * δ₁ : ℝ) : ℂ) * I)) * (u * cexp (((δ₁ + δ₂ : ℝ) : ℂ) * I))
          = η * cexp (((δ₂ - δ₁ : ℝ) : ℂ) * I) * u := by
        have : cexp (-(((2 * δ₁ : ℝ) : ℂ) * I)) * cexp (((δ₁ + δ₂ : ℝ) : ℂ) * I)
            = cexp (((δ₂ - δ₁ : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add]
          push_cast
          ring_nf
        linear_combination (η : ℂ) * u * this
      have e2 : conj u * cexp (-(((δ₁ + δ₂ : ℝ) : ℂ) * I)) * ((η : ℂ) * cexp (2 * δ₂ * I))
          = η * cexp (((δ₂ - δ₁ : ℝ) : ℂ) * I) * conj u := by
        have : cexp (-(((δ₁ + δ₂ : ℝ) : ℂ) * I)) * cexp (2 * δ₂ * I)
            = cexp (((δ₂ - δ₁ : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add]
          push_cast
          ring_nf
        linear_combination (η : ℂ) * conj u * this
      have s00 : conj (S 0 0) = η * cexp (-(((2 * δ₁ : ℝ) : ℂ) * I)) := by
        rw [h1, map_mul, conj_ofReal, ← hconj, ofReal_mul, ofReal_ofNat]
      have s01 : conj (S 0 1) = conj u * cexp (-(((δ₁ + δ₂ : ℝ) : ℂ) * I)) := by
        rw [← hconj, ofReal_add, ← map_mul, ← hw]
      rw [mul_add, ← e1, ← e2, s00, s01, h2, ofReal_add, ← hw]
    rw [c2, eq_comm, mul_eq_zero] at e
    have h := e.resolve_left (mul_ne_zero (ofReal_ne_zero.2 hη.ne') (Complex.exp_ne_zero _))
    rw [add_conj, ofReal_eq_zero] at h
    linarith
  have hn : u.im ^ 2 = 1 - η ^ 2 := by
    have h : normSq (S 0 1) = normSq u := by
      rw [hw, map_mul, normSq_eq_norm_sq (cexp _), ← ofReal_add, norm_exp_ofReal_mul_I, one_pow,
        mul_one]
    rw [h, normSq_apply, hre] at c0
    linear_combination c0
  have huI : u = I * u.im := by
    conv_lhs => rw [← re_add_im u, hre]
    rw [ofReal_zero, zero_add, mul_comm]
  have habs : √(1 - η ^ 2) = |u.im| := by rw [← hn, Real.sqrt_sq_eq_abs]
  rcases abs_choice u.im with h | h
  · left
    rw [hw, habs, h, ← huI]
  · right
    rw [hw, habs, h, ofReal_neg, mul_neg, ← huI]
    ring

/-- **A channel without scattering**, `δ₁ = 0`: the phase of the transition is the phase shift of
the products. -/
theorem watson_no_initial_scattering (hS : S ∈ unitaryGroup (Fin 2) ℂ) (hsym : Sᵀ = S)
    (hη : 0 < η) (hη' : 0 ≤ η') (h1 : S 0 0 = η) (h2 : S 1 1 = η' * cexp (2 * δ₂ * I)) :
    S 0 1 = I * √(1 - η ^ 2) * cexp (δ₂ * I)
      ∨ S 0 1 = -(I * √(1 - η ^ 2) * cexp (δ₂ * I)) := by
  have h := watson (δ₁ := 0) hS hsym hη hη' (by simpa using h1) h2
  simpa using h

end PhysicsMath.ParticlePhysics.ScatteringMatrix
