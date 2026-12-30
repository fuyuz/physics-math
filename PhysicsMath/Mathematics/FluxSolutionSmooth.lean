module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import PhysicsMath.Mathematics.FrozenSolutions

/-!
# The solutions of `(p φ')' + λ p φ = 0` are smooth

If `p` is smooth and does not vanish on an open set, then every solution there is smooth, together
with its flux. Pure analysis; no physical assumption is used.

## Main results
- `IsFluxSolutionOn.contDiffOn`
-/

@[expose] public section

open Set
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
  {φ π : ℝ → E}

/-- A solution of `φ' = π/p`, `π' = -λ p φ` with a smooth `p ≠ 0` is smooth. -/
theorem IsFluxSolutionOn.contDiffOn (h : IsFluxSolutionOn p lam I φ π) (hI : IsOpen I)
    (hp : ContDiffOn ℝ ∞ p I) (h0 : ∀ x ∈ I, p x ≠ 0) :
    ContDiffOn ℝ ∞ φ I ∧ ContDiffOn ℝ ∞ π I := by
  have step : ∀ (n : ℕ), ∀ {f g : ℝ → E}, (∀ x ∈ I, HasDerivAt f (g x) x) →
      ContDiffOn ℝ n g I → ContDiffOn ℝ (n + 1 : ℕ) f I := by
    intro n f g hf hg
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt,
      fun hn => absurd hn (by simp), hg.congr fun x hx => (hf x hx).deriv⟩
  have key : ∀ n : ℕ, ContDiffOn ℝ n φ I ∧ ContDiffOn ℝ n π I := by
    intro n
    induction n with
    | zero =>
      exact ⟨contDiffOn_zero.2 fun x hx => (h.hasDerivAt x hx).continuousAt.continuousWithinAt,
        contDiffOn_zero.2 fun x hx => (h.hasDerivAt_flux x hx).continuousAt.continuousWithinAt⟩
    | succ n ih =>
      have hpn : ContDiffOn ℝ n p I := hp.of_le (WithTop.coe_le_coe.2 le_top)
      exact ⟨step n h.hasDerivAt ((hpn.inv h0).smul ih.2),
        step n h.hasDerivAt_flux ((contDiffOn_const.mul hpn).neg.smul ih.1)⟩
  exact ⟨contDiffOn_infty.2 fun n => (key n).1, contDiffOn_infty.2 fun n => (key n).2⟩

end PhysicsMath.Mathematics
