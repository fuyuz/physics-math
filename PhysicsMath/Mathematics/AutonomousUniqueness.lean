module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Uniqueness for continuously differentiable autonomous equations

Two global solutions of `y' = V (y)` with a continuously differentiable field `V` that agree at one
time agree at all times. No bound on the solutions or global Lipschitz constant is needed, since the
set of times at which they agree is open and closed. Pure analysis; no physical assumption is used.

## Main results
- `eq_of_hasDerivAt_contDiff`
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- Two solutions of `y' = V (y)` on the whole line, with `V` continuously differentiable, that
agree at one time are equal. -/
theorem eq_of_hasDerivAt_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → E}
    (hV : ContDiff ℝ 1 V) {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (V (f t)) t)
    (hg : ∀ t, HasDerivAt g (V (g t)) t) {t₀ : ℝ} (h : f t₀ = g t₀) : f = g := by
  have fc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have gc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hopen : IsOpen {t | f t = g t} := isOpen_iff_mem_nhds.2 fun t (ht : f t = g t) => by
    obtain ⟨K, s, hs, hK⟩ := (hV.contDiffAt (x := f t)).exists_lipschitzOnWith
    exact ODE_solution_unique_of_eventually (v := fun _ => V) (s := fun _ => s) (K := K)
      (Eventually.of_forall fun _ => hK)
      ((fc.continuousAt.eventually_mem hs).mono fun u hu => ⟨hf u, hu⟩)
      ((gc.continuousAt.eventually_mem (ht ▸ hs)).mono fun u hu => ⟨hg u, hu⟩) ht
  have hall : {t | f t = g t} = univ := IsClopen.eq_univ ⟨isClosed_eq fc gc, hopen⟩ ⟨t₀, h⟩
  exact funext (eq_univ_iff_forall.1 hall)

end PhysicsMath.Mathematics
