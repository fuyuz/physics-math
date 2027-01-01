module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Mathematics.ParameterDeriv
public import PhysicsMath.Mathematics.SpaceCurl

/-!
# Divergence and curl of fields that depend on a parameter

For a jointly `C²` family of functions or fields on `ℝ³` the derivative in the parameter commutes
with the derivatives in space, and the derivatives in space are jointly `C¹`. Pure analysis; no
physical assumption is used.

## Main results
- `contDiff_slice_partialDeriv`, `contDiff_slice_curl`
- `hasDerivAt_slice_partialDeriv`, `hasDerivAt_slice_curl`
-/

@[expose] public section

open Matrix
open scoped ContDiff

namespace PhysicsMath.Mathematics

/-- A partial derivative in space of a `C²` family is `C¹` jointly. -/
theorem contDiff_slice_partialDeriv {G : ℝ × (Fin 3 → ℝ) → ℝ} (hG : ContDiff ℝ 2 G)
    (i : Fin 3) : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => partialDeriv i (fun y => G (z.1, y)) z.2 :=
    by
  have e : (fun z : ℝ × (Fin 3 → ℝ) => partialDeriv i (fun y => G (z.1, y)) z.2)
      = fun z => fderiv ℝ G z (0, Pi.single i 1) := by
    funext z
    have h : HasFDerivAt (fun y => G (z.1, y))
        ((fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ))) z.2 :=
      ((hG.differentiable two_ne_zero z).hasFDerivAt).comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
    rw [partialDeriv, h.fderiv]
    rfl
  rw [e]
  exact (hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem contDiff_slice_curl {G : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hG : ContDiff ℝ 2 fun z : ℝ × (Fin 3 → ℝ) => G z.1 z.2) :
    ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => vecCurl (G z.1) z.2 := by
  have h : ∀ i j : Fin 3, ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) =>
      partialDeriv i (fun y => G z.1 y j) z.2 :=
    fun i j => contDiff_slice_partialDeriv (G := fun z => G z.1 z.2 j) (contDiff_pi.1 hG j) i
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> exact (h _ _).sub (h _ _)

theorem hasDerivAt_slice_partialDeriv {G : ℝ × (Fin 3 → ℝ) → ℝ} (hG : ContDiff ℝ 2 G)
    {g : (Fin 3 → ℝ) → ℝ} {t : ℝ} (hg : ∀ x, HasDerivAt (fun s => G (s, x)) (g x) t)
    (i : Fin 3) (x : Fin 3 → ℝ) :
    HasDerivAt (fun s => partialDeriv i (fun y => G (s, y)) x) (partialDeriv i g x) t := by
  have h := hasDerivAt_partialDeriv_param hG i x t
  rwa [show (fun y => deriv (fun r => G (r, y)) t) = g from funext fun y => (hg y).deriv] at h

theorem hasDerivAt_slice_curl {G : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hG : ContDiff ℝ 2 fun z : ℝ × (Fin 3 → ℝ) => G z.1 z.2)
    {g : (Fin 3 → ℝ) → Fin 3 → ℝ} {t : ℝ} (hg : ∀ x, HasDerivAt (fun s => G s x) (g x) t)
    (x : Fin 3 → ℝ) : HasDerivAt (fun s => vecCurl (G s) x) (vecCurl g x) t := by
  have h : ∀ i j : Fin 3, HasDerivAt (fun s => partialDeriv i (fun y => G s y j) x)
      (partialDeriv i (fun y => g y j) x) t := fun i j =>
    hasDerivAt_slice_partialDeriv (G := fun z => G z.1 z.2 j) (contDiff_pi.1 hG j)
      (fun y => hasDerivAt_pi.1 (hg y) j) i x
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i <;> exact (h _ _).sub (h _ _)

theorem hasDerivAt_dotProduct {a b : ℝ → Fin 3 → ℝ} {a' b' : Fin 3 → ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => a s ⬝ᵥ b s) (a' ⬝ᵥ b t + a t ⬝ᵥ b') t := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 ha i).mul (hasDerivAt_pi.1 hb i)

end PhysicsMath.Mathematics
