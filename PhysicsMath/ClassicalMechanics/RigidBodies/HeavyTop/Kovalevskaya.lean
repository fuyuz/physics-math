module

public import PhysicsMath.ClassicalMechanics.RigidBodies.HeavyTop.Conservation

/-!
# Kovalevskaya's integral

For the top with `I₁ = I₂ = 2 I₃` whose centre of mass lies on the first axis of the body,
`d = M g ρ = h e₁` with `h = M g x₀`, the complex number
`(Ω₁ + i Ω₂)² - (h/I₃) (Γ₁ + i Γ₂)` changes only by a phase, `ż = -i Ω₃ z`. So its squared modulus
is conserved.

## Physical assumptions
- The equations `IsHeavyTop`, derived from Newton's laws in `HeavyTop/Equations.lean`.

No friction at the support, no rolling or sliding tip, no air resistance.

## Main results
- `IsHeavyTop.kovalevskaya_eq`

## References
- S. Kowalevski, "Sur le problème de la rotation d'un corps solide autour d'un point fixe",
  *Acta Math.* 12 (1889)
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer, 2nd ed. 1989, §30
-/

@[expose] public section

open Set
open scoped InnerProductSpace

open PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Mathematics

open Kepler

/-- **Kovalevskaya's integral**
`|(Ω₁ + iΩ₂)² - (h/I₃)(Γ₁ + iΓ₂)|²`, written with real and imaginary part. -/
noncomputable def kovalevskaya (k : ℝ) (a c : Space) : ℝ :=
  (a 0 ^ 2 - a 1 ^ 2 - k * c 0) ^ 2 + (2 * a 0 * a 1 - k * c 1) ^ 2

variable {I : Space →L[ℝ] Space} {J : Fin 3 → ℝ} {h : ℝ} {s : Set ℝ} {Ω Γ : ℝ → Space} {t₁ t₂ : ℝ}

/-- **Conservation of Kovalevskaya's integral** for `I₁ = I₂ = 2 I₃` and `d = h e₁`. -/
theorem IsHeavyTop.kovalevskaya_eq (ht : IsHeavyTop I (h • unitVec 0) s Ω Γ)
    (hI : HasPrincipalMoments I J) (h0 : J 0 = 2 * J 2) (h1 : J 1 = 2 * J 2) (hJ : 0 < J 2)
    (hs : IsOpen s) (hs' : IsPreconnected s) (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    kovalevskaya (h / J 2) (Ω t₁) (Γ t₁) = kovalevskaya (h / J 2) (Ω t₂) (Γ t₂) := by
  refine eq_of_hasDerivAt_zero (f := fun t => kovalevskaya (h / J 2) (Ω t) (Γ t)) hs hs'
    (fun t hts => ?_) h₁ h₂
  obtain ⟨W, hW, heq, hΓ⟩ := ht t hts
  have e : ∀ k : Fin 3, J k * W k + cross (Ω t) (I (Ω t)) k = cross (Γ t) (h • unitVec 0) k := by
    intro k
    have h := congrArg (fun y : Space => y k) heq
    simpa only [PiLp.add_apply, hI.apply] using h
  have e0 := e 0
  have e1 := e 1
  simp only [cross_apply_zero, cross_apply_one, hI.apply, cross_smul_right, PiLp.smul_apply,
    smul_eq_mul] at e0 e1
  simp at e0 e1
  rw [h0, h1] at e0
  rw [h0, h1] at e1
  have hJ' := hJ.ne'
  have w0 : W 0 = Ω t 1 * Ω t 2 / 2 := by
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hJ') ?_
    linear_combination e0
  have w1 : W 1 = -(Ω t 2 * Ω t 0) / 2 + h / J 2 * Γ t 2 / 2 := by
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hJ') ?_
    have : 2 * J 2 * (h / J 2 * Γ t 2 / 2) = h * Γ t 2 := by field_simp
    linear_combination e1 - this
  have g0 : HasDerivAt (fun r => Γ r 0) (Γ t 1 * Ω t 2 - Γ t 2 * Ω t 1) t :=
    (hasDerivAt_component hΓ 0).congr_deriv (cross_apply_zero _ _)
  have g1 : HasDerivAt (fun r => Γ r 1) (Γ t 2 * Ω t 0 - Γ t 0 * Ω t 2) t :=
    (hasDerivAt_component hΓ 1).congr_deriv (cross_apply_one _ _)
  have a0 := hasDerivAt_component hW 0
  have a1 := hasDerivAt_component hW 1
  have hre := ((a0.fun_pow 2).fun_sub (a1.fun_pow 2)).fun_sub (g0.const_mul (h / J 2))
  have him := ((a0.const_mul 2).fun_mul a1).fun_sub (g1.const_mul (h / J 2))
  refine ((hre.fun_pow 2).fun_add (him.fun_pow 2)).congr_deriv ?_
  rw [w0, w1]
  push_cast
  ring

end PhysicsMath.ClassicalMechanics.RigidBodies
