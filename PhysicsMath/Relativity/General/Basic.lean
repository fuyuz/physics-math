module

public import PhysicsMath.ClassicalMechanics.Lagrangian.Basic
public import PhysicsMath.Mathematics.PseudoRiemannian.Ricci

/-!
# Spacetime in a coordinate chart: worldlines and geodesics

Definitions used by general relativity; no physical assumption is made here. A spacetime is a metric
`g` in one coordinate chart (`ChartMetric`). The physical reading assumes `n = 4`, coordinates with
`x⁰` in units of length, and the signature `(+,-,-,-)`; no theorem needs the signature, so it is not
a hypothesis.

## Main definitions
- `freeFallLagrangian`: `L = ½ g_μν(x) v^μ v^ν`
- `geodesicTerm`: `Γ^μ_{αβ}(x) v^α v^β`
- `IsGeodesic`: `x'' + Γ x' x' = 0`

## Not covered
Global structure (several charts, topology), singularities and spinors. A worldline here is defined
for every value of its parameter and stays in the chart.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §87
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open PhysicsMath.ClassicalMechanics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {n : ℕ} (g : ChartMetric n)

/-- The Lagrangian `L = ½ g_μν(x) v^μ v^ν` of a freely falling body, on the states with a position
in the chart. It does not contain the mass of the body. -/
noncomputable def freeFallLagrangian : Lagrangian (Fin n → ℝ) where
  toFun _ y v := 1 / 2 * (v ⬝ᵥ (g.toFun y *ᵥ v))
  domain := {p | p.2.1 ∈ g.domain}
  isOpen_domain := g.isOpen_domain.preimage (continuous_fst.comp continuous_snd)
  contDiffOn p hp := by
    have hv : ∀ a, ContDiffAt ℝ 2 (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => p.2.2 a) p :=
      fun a => (contDiffAt_pi.1 contDiffAt_snd.snd) a
    have hg : ∀ a b, ContDiffAt ℝ 2
        (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => g.toFun p.2.1 a b) p := fun a b =>
      ((g.smooth _ hp a b).of_le (WithTop.coe_le_coe.2 le_top)).comp p contDiffAt_snd.fst
    simp only [dotProduct, Matrix.mulVec]
    exact (contDiffAt_const.mul (ContDiffAt.sum fun a _ =>
      (hv a).mul (ContDiffAt.sum fun b _ => (hg a b).mul (hv b)))).contDiffWithinAt

/-- The term `Γ^μ_{αβ}(x) v^α v^β` of the geodesic equation. -/
noncomputable def geodesicTerm (y v : Fin n → ℝ) : Fin n → ℝ :=
  ∑ b, v b • (g.christoffel y b *ᵥ v)

/-- A **geodesic** `x(λ)` in the chart, with an affine parameter `λ`: it solves
`x''^μ + Γ^μ_{αβ} x'^α x'^β = 0`. -/
structure IsGeodesic (x : ℝ → Fin n → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 x
  /-- The worldline stays in the chart. -/
  mem_domain : ∀ l, x l ∈ g.domain
  equation : ∀ l, HasDerivAt (deriv x) (-geodesicTerm g (x l) (deriv x l)) l

end PhysicsMath.Relativity.General
