module

public import PhysicsMath.Mathematics.IntegrationByParts

/-!
# The integral of a Jacobian determinant

`∂₁f ∂₂g - ∂₂f ∂₁g` is a divergence, so its integral over the plane vanishes if `f` has compact
support. Pure analysis; no physical assumption is used.

## Main results
- `integral_jacobian_eq_zero`
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.Mathematics

/-- `∫ (∂₁f ∂₂g - ∂₂f ∂₁g) = 0` for `f` of compact support and `g` twice continuously
differentiable. -/
theorem integral_jacobian_eq_zero {f g : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) (hg : ContDiff ℝ 2 g) :
    ∫ x, (partialDeriv 0 f x * partialDeriv 1 g x - partialDeriv 1 f x * partialDeriv 0 g x)
      = 0 := by
  have hg1 : ∀ i : Fin 2, ContDiff ℝ 1 (partialDeriv i g) := fun i =>
    contDiff_partialDeriv (n := 1) hg
  have hc : ∀ i : Fin 2, ContDiff ℝ 1 fun x => f x * partialDeriv i g x := fun i => hf.mul (hg1 i)
  have hcs : ∀ i : Fin 2, HasCompactSupport fun x => f x * partialDeriv i g x := fun i =>
    hfs.mul_right
  have hi : ∀ i j : Fin 2, Integrable (partialDeriv j fun x => f x * partialDeriv i g x) :=
    fun i j => (continuous_partialDeriv (hc i)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (hcs i))
  have hmul : ∀ (i j : Fin 2) x, partialDeriv j (fun x => f x * partialDeriv i g x) x
      = partialDeriv j f x * partialDeriv i g x
        + f x * partialDeriv j (partialDeriv i g) x := by
    intro i j x
    have h1 : HasFDerivAt (fun x => f x * partialDeriv i g x)
        (f x • fderiv ℝ (partialDeriv i g) x + partialDeriv i g x • fderiv ℝ f x) x :=
      (hf.differentiable one_ne_zero x).hasFDerivAt.mul
        ((hg1 i).differentiable one_ne_zero x).hasFDerivAt
    conv_lhs => rw [partialDeriv, h1.fderiv]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [partialDeriv]
    ring
  have e : (fun x => partialDeriv 0 f x * partialDeriv 1 g x
        - partialDeriv 1 f x * partialDeriv 0 g x)
      = fun x => partialDeriv 0 (fun x => f x * partialDeriv 1 g x) x
        - partialDeriv 1 (fun x => f x * partialDeriv 0 g x) x := by
    funext x
    rw [hmul, hmul, partialDeriv_comm hg 0 1]
    ring
  rw [e, integral_sub (hi 1 0) (hi 0 1), integral_partialDeriv_eq_zero (hc 1) (hcs 1),
    integral_partialDeriv_eq_zero (hc 0) (hcs 0), sub_zero]

end PhysicsMath.Mathematics
