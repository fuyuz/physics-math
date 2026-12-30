module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Two passages through a crossing

A system passes a crossing twice. Each passage is described by a unitary `2 × 2` matrix in the
basis of the diabatic states that keeps the state with the probability `P` (the formula of Landau
and Zener for a linear sweep), and between the passages the two states collect the relative phase
`θ`. The probability to end in the other state is `4 P (1 - P) sin² Φ` with the phase of
Stückelberg `Φ = (θ + Φ₀) / 2`, where `Φ₀` depends on the two matrices; averaged over `θ` it is
`2 P (1 - P)`.

The matrices are inputs: that a passage through a crossing that is linear only near its centre is
described by such a matrix is not derived.

## Physical assumptions
Unitary evolution and the Born rule.

## Main results
- `exists_normSq_two_passages`: `4 P (1 - P) sin² ((θ + Φ₀) / 2)`
- `average_two_passages`: the mean over the phase is `2 P (1 - P)`

## References
- C. Zener, *Non-adiabatic crossing of energy levels*, Proc. R. Soc. Lond. A 137, 696 (1932)
- L. D. Landau, *Zur Theorie der Energieübertragung. II*, Phys. Z. Sowjetunion 2, 46 (1932)
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate

namespace PhysicsMath.QuantumMechanics.LandauZener

variable {U W : Matrix (Fin 2) (Fin 2) ℂ} {P θ : ℝ}

/-- The moduli of the entries of a unitary `2 × 2` matrix that are used. -/
private theorem norm_sq_entries (hU : U ∈ unitaryGroup (Fin 2) ℂ) (h : ‖U 0 0‖ ^ 2 = P) :
    ‖U 1 0‖ ^ 2 = 1 - P ∧ ‖U 1 1‖ ^ 2 = P := by
  have c := congrFun (congrFun (mem_unitaryGroup_iff'.1 hU) 0) 0
  have r := congrFun (congrFun (mem_unitaryGroup_iff.1 hU) 1) 1
  simp only [Matrix.mul_apply, star_apply, Fin.sum_univ_two, one_apply_eq, star_def, conj_mul',
    mul_conj'] at c r
  have c' : ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by exact_mod_cast c
  have r' : ‖U 1 0‖ ^ 2 + ‖U 1 1‖ ^ 2 = 1 := by exact_mod_cast r
  exact ⟨by linarith, by linarith⟩

/-- **The interference of the two passages** (Stückelberg): the probability to end in the other
state is `4 P (1 - P) sin² ((θ + Φ₀) / 2)`, with `Φ₀` fixed by the two passages. -/
theorem exists_normSq_two_passages (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (hW : W ∈ unitaryGroup (Fin 2) ℂ) (hUP : ‖U 0 0‖ ^ 2 = P) (hWP : ‖W 0 0‖ ^ 2 = P) :
    ∃ Φ₀ : ℝ, ∀ θ : ℝ, ‖(W * diagonal ![1, cexp (θ * I)] * U) 1 0‖ ^ 2
      = 4 * P * (1 - P) * Real.sin ((θ + Φ₀) / 2) ^ 2 := by
  set α := W 1 0 * U 0 0 with hα
  set β := W 1 1 * U 1 0 with hβ
  have hαn : ‖α‖ ^ 2 = P * (1 - P) := by
    rw [hα, norm_mul, mul_pow, (norm_sq_entries hW hWP).1, hUP, mul_comm]
  have hβn : ‖β‖ ^ 2 = P * (1 - P) := by
    rw [hβ, norm_mul, mul_pow, (norm_sq_entries hW hWP).2, (norm_sq_entries hU hUP).1]
  have hP : 0 ≤ P * (1 - P) := hαn ▸ sq_nonneg _
  have hcross : ‖α * conj β‖ = P * (1 - P) := by
    have e : ‖α‖ = ‖β‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (hαn.trans hβn.symm)
    rw [norm_mul, norm_conj, ← e, ← pow_two, hαn]
  set ψ := arg (α * conj β) with hψ
  refine ⟨Real.pi - ψ, fun θ => ?_⟩
  have hentry : (W * diagonal ![1, cexp (θ * I)] * U) 1 0 = α + cexp (θ * I) * β := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, mul_diagonal, mul_diagonal, hα, hβ]
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  have hre : (α * conj (cexp (θ * I) * β)).re = P * (1 - P) * Real.cos (ψ - θ) := by
    have e : α * conj (cexp (θ * I) * β)
        = (P * (1 - P) : ℝ) * cexp ((ψ - θ : ℝ) * I) := by
      have h := norm_mul_exp_arg_mul_I (α * conj β)
      rw [hcross, ← hψ] at h
      have hc : conj (cexp (θ * I)) = cexp (-(θ * I)) := by
        rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
      have he : cexp ((ψ - θ : ℝ) * I) = cexp (ψ * I) * cexp (-(θ * I)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [map_mul, hc, he, ← mul_assoc ((P * (1 - P) : ℝ) : ℂ), h]
      ring
    rw [e, re_ofReal_mul, exp_ofReal_mul_I_re]
  have hsq : Real.sin ((θ + (Real.pi - ψ)) / 2) ^ 2 = (1 + Real.cos (ψ - θ)) / 2 := by
    rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (two_ne_zero' ℝ), ← add_sub_assoc,
      add_sub_right_comm, Real.cos_add_pi, ← neg_sub ψ θ, Real.cos_neg]
    ring
  have hγ : ‖cexp (θ * I) * β‖ ^ 2 = P * (1 - P) := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, hβn]
  rw [hentry, hsq, ← normSq_eq_norm_sq, normSq_add, normSq_eq_norm_sq, normSq_eq_norm_sq, hαn,
    hγ, hre]
  ring

/-- **With a random phase** between the passages the probability is `2 P (1 - P)`. -/
theorem average_two_passages (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (hW : W ∈ unitaryGroup (Fin 2) ℂ) (hUP : ‖U 0 0‖ ^ 2 = P) (hWP : ‖W 0 0‖ ^ 2 = P) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖(W * diagonal ![1, cexp (θ * I)] * U) 1 0‖ ^ 2)
      / (2 * Real.pi) = 2 * P * (1 - P) := by
  obtain ⟨Φ₀, h⟩ := exists_normSq_two_passages hU hW hUP hWP
  have e : ∀ θ : ℝ, ‖(W * diagonal ![1, cexp (θ * I)] * U) 1 0‖ ^ 2
      = 2 * P * (1 - P) - 2 * P * (1 - P) * Real.cos (θ + Φ₀) := fun θ => by
    rw [h, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    ring
  have hi : IntervalIntegrable (fun θ => 2 * P * (1 - P) * Real.cos (θ + Φ₀))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ => 2 * P * (1 - P) * Real.cos (θ + Φ₀)).intervalIntegrable _ _
  simp only [e]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun x => Real.cos x) Φ₀, integral_cos, zero_add,
    add_comm (2 * Real.pi), Real.sin_add_two_pi, sub_self, mul_zero, sub_zero, sub_zero,
    smul_eq_mul, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

end PhysicsMath.QuantumMechanics.LandauZener
