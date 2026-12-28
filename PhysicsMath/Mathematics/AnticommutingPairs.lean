module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.NoncommRing

/-!
# Two pairs of anticommuting involutions

If two pairs `(z₁, x₁)`, `(z₂, x₂)` of involutions of a finite-dimensional complex vector space
anticommute within a pair and commute between the pairs, as two independent pairs of Pauli
matrices do, then the dimension is a multiple of four. Pure mathematics; no physical assumption is
used.

## Main results
- `four_dvd_finrank_of_anticommuting_pairs`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Module LinearMap

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The dimension is a multiple of four if there are two independent pairs of anticommuting
involutions. Only `z₁ z₂ = z₂ z₁` and `xᵢ zⱼ = zⱼ xᵢ` for `i ≠ j` are needed between the
pairs. -/
theorem four_dvd_finrank_of_anticommuting_pairs {z₁ z₂ x₁ x₂ : End ℂ W} (hz₁ : z₁ * z₁ = 1)
    (hz₂ : z₂ * z₂ = 1) (hx₁ : x₁ * x₁ = 1) (hx₂ : x₂ * x₂ = 1) (h₁ : x₁ * z₁ = -(z₁ * x₁))
    (h₂ : x₂ * z₂ = -(z₂ * x₂)) (hzz : Commute z₁ z₂) (h₁₂ : Commute x₁ z₂)
    (h₂₁ : Commute x₂ z₁) : 4 ∣ finrank ℂ W := by
  -- the projector onto the common eigenspace `z₁ = e`, `z₂ = f`
  set P : ℂ → ℂ → End ℂ W := fun e f => (4 : ℂ)⁻¹ • ((1 + e • z₁) * (1 + f • z₂)) with hP
  have conj : ∀ (x : End ℂ W), x * x = 1 → ∀ (e f e' f' : ℂ),
      x * ((1 + e • z₁) * (1 + f • z₂)) = ((1 + e' • z₁) * (1 + f' • z₂)) * x →
      trace ℂ W (P e f) = trace ℂ W (P e' f') := by
    intro x hx e f e' f' h
    have h' : P e' f' = x * P e f * x := by
      simp only [hP, mul_smul_comm, smul_mul_assoc, h, mul_assoc, hx, mul_one]
    rw [h', trace_mul_comm, ← mul_assoc, hx, one_mul]
  have flip : ∀ (x z : End ℂ W), x * z = -(z * x) → ∀ e : ℂ,
      x * (1 + e • z) = (1 + (-e) • z) * x := by
    intro x z h e
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, h, smul_neg, neg_smul]
  have keep : ∀ (x z : End ℂ W), Commute x z → ∀ e : ℂ, x * (1 + e • z) = (1 + e • z) * x :=
    fun x z h e => ((Commute.one_right x).add_right (h.smul_right e)).eq
  have t1 : ∀ e f : ℂ, trace ℂ W (P e f) = trace ℂ W (P (-e) f) := fun e f => by
    refine conj x₁ hx₁ _ _ _ _ ?_
    rw [← mul_assoc, flip x₁ z₁ h₁, mul_assoc, keep x₁ z₂ h₁₂, mul_assoc]
  have t2 : ∀ e f : ℂ, trace ℂ W (P e f) = trace ℂ W (P e (-f)) := fun e f => by
    refine conj x₂ hx₂ _ _ _ _ ?_
    rw [← mul_assoc, keep x₂ z₁ h₂₁, mul_assoc, flip x₂ z₂ h₂, mul_assoc]
  have hsum : P 1 1 + P (-1) 1 + P 1 (-1) + P (-1) (-1) = 1 := by
    simp only [hP, ← smul_add, one_smul, neg_smul]
    have two : ∀ z : End ℂ W, (1 + z) + (1 + -z) = (2 : ℂ) • 1 := fun z => by
      rw [two_smul]
      abel
    have h : (1 + z₁) * (1 + z₂) + (1 + -z₁) * (1 + z₂) + (1 + z₁) * (1 + -z₂)
        + (1 + -z₁) * (1 + -z₂) = ((1 + z₁) + (1 + -z₁)) * ((1 + z₂) + (1 + -z₂)) := by
      noncomm_ring
    rw [h, two, two, smul_mul_smul_comm, one_mul, smul_smul]
    norm_num
  have hidem : IsIdempotentElem (P 1 1) := by
    have sq : ∀ z : End ℂ W, z * z = 1 → (1 + z) * (1 + z) = (2 : ℂ) • (1 + z) := fun z hz => by
      rw [two_smul, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, hz]
      abel
    have hc : Commute (1 + z₂) (1 + z₁) :=
      ((Commute.one_left _).add_left ((Commute.one_right _).add_right hzz.symm))
    change P 1 1 * P 1 1 = P 1 1
    simp only [hP, one_smul, smul_mul_smul_comm]
    rw [hc.mul_mul_mul_comm, sq z₁ hz₁, sq z₂ hz₂, smul_mul_smul_comm, smul_smul]
    norm_num
  have htr : trace ℂ W (P 1 1) = finrank ℂ (range (P 1 1)) :=
    (IsIdempotentElem.isProj_range _ hidem).trace
  have h4 : (finrank ℂ W : ℂ) = 4 * finrank ℂ (range (P 1 1)) := by
    rw [← htr, ← trace_one ℂ W, ← hsum]
    simp only [map_add]
    rw [← t1 1 1, ← t2 1 1, ← t2 (-1) 1, ← t1 1 1]
    ring
  exact ⟨_, by exact_mod_cast h4⟩

end PhysicsMath.Mathematics
