module

public import Mathlib.Analysis.Complex.Basic
public import PhysicsMath.Electromagnetism.Electrostatics.Static

/-!
# The order parameter, the free energy and the supercurrent

Definitions of the Ginzburg–Landau theory of superconductors; nothing is assumed about nature here
(the assumption is in `Postulates.lean`).

The state of a superconductor is described by a complex order parameter `ψ` and the vector
potential `A`, both time independent, on points of space `Fin 3 → ℝ`. The magnetic field is
`B = ∇×A` and the kinetic momentum of the carriers is `Π = -iħ∇ - qA`.

## Units and inputs
- Heaviside–Lorentz units with `c = 1`; `ħ` is kept explicit.
- The constants `α` (any sign), `β > 0`, `m > 0` and the charge `q ≠ 0` of the carriers describe
  the material. That the carriers are electron pairs, `q = 2e`, is an input. Microscopic theory
  (BCS) is not treated.

## Main definitions
- `Material`, `kineticMomentum`, `freeEnergyDensity`
- `supercurrent`: `j = (q/m) Re(ψ̄ Πψ)`
- `glOperator`: `αψ + β|ψ|²ψ + Π²ψ/(2m)`, the left side of the first Ginzburg–Landau equation

## References
- M. Tinkham, *Introduction to Superconductivity*, ch. 4
- E. M. Lifshitz, L. P. Pitaevskii, *Statistical Physics*, Part 2, ch. V
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff ComplexConjugate

namespace PhysicsMath.CondensedMatter.Superconductivity

/-- The constants of a superconducting material, together with `ħ`. -/
structure Material where
  /-- The coefficient of `|ψ|²` in the free energy; negative below the transition temperature. -/
  α : ℝ
  /-- The coefficient of `|ψ|⁴/2` in the free energy. -/
  β : ℝ
  /-- The effective mass of the carriers. -/
  m : ℝ
  /-- The charge of the carriers, `2e` for electron pairs. -/
  q : ℝ
  /-- The reduced Planck constant. -/
  ħ : ℝ
  β_pos : 0 < β
  m_pos : 0 < m
  q_ne_zero : q ≠ 0
  ħ_pos : 0 < ħ

variable (M : Material)

/-- The component `Π_i ψ = -iħ ∂_i ψ - q A_i ψ` of the kinetic momentum of the carriers. -/
noncomputable def kineticMomentum (A : Space → Space) (ψ : Space → ℂ) (i : Fin 3) (x : Space) :
    ℂ :=
  -(Complex.I * M.ħ) * partialDeriv i ψ x - (M.q * A x i : ℝ) * ψ x

/-- The free energy density
`α|ψ|² + (β/2)|ψ|⁴ + |(-iħ∇ - qA)ψ|²/(2m) + |∇×A|²/2`. -/
noncomputable def freeEnergyDensity (ψ : Space → ℂ) (A : Space → Space) (x : Space) : ℝ :=
  M.α * ‖ψ x‖ ^ 2 + M.β / 2 * ‖ψ x‖ ^ 4
    + (∑ i, ‖kineticMomentum M A ψ i x‖ ^ 2) / (2 * M.m) + (∑ i, curl A x i ^ 2) / 2

/-- The supercurrent density `j = (q/m) Re(ψ̄ (-iħ∇ - qA)ψ)`. -/
noncomputable def supercurrent (ψ : Space → ℂ) (A : Space → Space) (x : Space) : Space :=
  fun i => M.q / M.m * (conj (ψ x) * kineticMomentum M A ψ i x).re

/-- The left side `αψ + β|ψ|²ψ + (-iħ∇ - qA)²ψ/(2m)` of the first Ginzburg–Landau equation. -/
noncomputable def glOperator (ψ : Space → ℂ) (A : Space → Space) (x : Space) : ℂ :=
  M.α * ψ x + (M.β * ‖ψ x‖ ^ 2 : ℝ) * ψ x
    + (∑ i, kineticMomentum M A (kineticMomentum M A ψ i) i x) / (2 * M.m : ℝ)

variable {M} {ψ : Space → ℂ} {A : Space → Space}

theorem contDiff_kineticMomentum {n : ℕ∞ω} (hA : ContDiff ℝ n A) (hψ : ContDiff ℝ (n + 1) ψ)
    (i : Fin 3) : ContDiff ℝ n (kineticMomentum M A ψ i) := by
  have h1 : ContDiff ℝ n ψ := hψ.of_le le_self_add
  have h2 : ContDiff ℝ n fun x => ((M.q * A x i : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_pi.1 hA i))
  exact (contDiff_const.mul (contDiff_partialDeriv hψ)).sub (h2.mul h1)

theorem contDiff_supercurrent {n : ℕ∞ω} (hA : ContDiff ℝ n A) (hψ : ContDiff ℝ (n + 1) ψ) :
    ContDiff ℝ n (supercurrent M ψ A) := by
  refine contDiff_pi.2 fun i => ?_
  have h1 : ContDiff ℝ n fun x => conj (ψ x) :=
    Complex.conjCLE.contDiff.comp (hψ.of_le le_self_add)
  exact contDiff_const.mul
    (Complex.reCLM.contDiff.comp (h1.mul (contDiff_kineticMomentum hA hψ i)))

theorem continuous_freeEnergyDensity (hψ : ContDiff ℝ 1 ψ) (hA : ContDiff ℝ 1 A) :
    Continuous (freeEnergyDensity M ψ A) := by
  have hψc : Continuous ψ := hψ.continuous
  have hK : ∀ i, Continuous (kineticMomentum M A ψ i) := fun i =>
    (contDiff_kineticMomentum (n := 0) (hA.of_le zero_le_one) (by simpa using hψ) i).continuous
  have hd : ∀ m k : Fin 3, Continuous (partialDeriv m fun z => A z k) := fun m k =>
    continuous_partialDeriv (contDiff_pi.1 hA k)
  have hB : ∀ i, Continuous fun x => curl A x i := by
    intro i
    fin_cases i <;> exact (hd _ _).sub (hd _ _)
  unfold freeEnergyDensity
  fun_prop

end PhysicsMath.CondensedMatter.Superconductivity
