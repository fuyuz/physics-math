module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Partial derivatives and smoothness of slices

On `Fin (n + 1) → ℝ` the partial derivatives are those of the function of the first coordinate, or
of the other coordinates, with the rest held fixed. A function of two variables that is `Cⁿ` jointly
is `Cⁿ` in the second variable. Pure analysis; no physical assumption is used.

## Main results
- `partialDeriv_succ_eq_slice`, `partialDeriv_zero_eq_slice`
- `contDiff_slice`
-/

@[expose] public section

open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {n : ℕ} {G : (Fin (n + 1) → ℝ) → ℝ} {p : Fin (n + 1) → ℝ}

/-- `∂_(j+1) G` is `∂_j` of `G` with the coordinate `0` held fixed. -/
theorem partialDeriv_succ_eq_slice (hG : DifferentiableAt ℝ G p) (j : Fin n) :
    partialDeriv j.succ G p
      = partialDeriv j (fun x => G (Fin.cons (p 0) x)) (Fin.tail p) := by
  have h : HasFDerivAt (fun x : Fin n → ℝ => (Fin.cons (p 0) x : Fin (n + 1) → ℝ))
      (ContinuousLinearMap.pi (Fin.cons (0 : (Fin n → ℝ) →L[ℝ] ℝ) fun i =>
        ContinuousLinearMap.proj i)) (Fin.tail p) := by
    rw [hasFDerivAt_pi']
    refine Fin.cases ?_ fun i => ?_
    · exact hasFDerivAt_const (p 0) (Fin.tail p)
    · exact hasFDerivAt_apply i (Fin.tail p)
  have hG' : HasFDerivAt G (fderiv ℝ G p) (Fin.cons (p 0) (Fin.tail p)) := by
    rw [Fin.cons_self_tail]
    exact hG.hasFDerivAt
  have hc : HasFDerivAt (fun x : Fin n → ℝ => G (Fin.cons (p 0) x)) _ (Fin.tail p) := hG'.comp _ h
  unfold partialDeriv
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [(Fin.succ_ne_zero j).symm]
  · simp [Pi.single_apply]

/-- `∂_0 G` is the derivative of `G` with the other coordinates held fixed. -/
theorem partialDeriv_zero_eq_slice (hG : DifferentiableAt ℝ G p) :
    partialDeriv 0 G p = deriv (fun s => G (Fin.cons s (Fin.tail p))) (p 0) := by
  have h : HasDerivAt (fun s : ℝ => (Fin.cons s (Fin.tail p) : Fin (n + 1) → ℝ))
      (Pi.single 0 1) (p 0) := by
    rw [hasDerivAt_pi]
    refine Fin.cases ?_ fun i => ?_
    · exact hasDerivAt_id (p 0)
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
      exact hasDerivAt_const (p 0) (Fin.tail p i)
  have hG' : HasFDerivAt G (fderiv ℝ G p) (Fin.cons (p 0) (Fin.tail p)) := by
    rw [Fin.cons_self_tail]
    exact hG.hasFDerivAt
  have hc : HasDerivAt (fun s : ℝ => G (Fin.cons s (Fin.tail p))) _ (p 0) :=
    hG'.comp_hasDerivAt _ h
  exact hc.deriv.symm

/-- A function of two variables that is `Cⁿ` jointly is `Cⁿ` in the second variable. -/
theorem contDiff_slice {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ∞ω} {z : E → F → G} (hz : ContDiff ℝ n (Function.uncurry z)) (t : E) :
    ContDiff ℝ n (z t) :=
  hz.comp (contDiff_const.prodMk contDiff_id)

end PhysicsMath.Mathematics
