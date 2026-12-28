module

public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.Mathematics.SecondOrderLinear

/-!
# Stationary states in one dimension

A particle of mass `m` on a line in a potential `V` that may jump obeys

`-(ħ²/2m) ψ'' + V ψ = E ψ`.

Here `ψ` is differentiable with a continuous derivative `φ`, and `φ' = (2m/ħ²)(V - E) ψ` outside a
countable set of points, where the potential may jump. This form contains the usual matching
conditions (`ψ` and `ψ'` are continuous), and existence and uniqueness for given `ψ(x₀)` and
`ψ'(x₀)` follow from the theory of linear differential equations.

## Physical assumptions
- The time-independent Schrödinger equation with a real potential.

## Main definitions
- `waveCoefficient m ħ V E`: the function `(2m/ħ²)(V - E)`
- `IsStationaryState m ħ V E ψ φ`
- `current m ħ ψ φ`: the probability current `(ħ/m) Im(ψ̄ ψ')`

## Main results
- `IsStationaryState.schrodinger`: the Schrödinger equation
- `IsStationaryState.ext`: **uniqueness** for given `ψ(x₀)`, `ψ'(x₀)`
- `exists_isStationaryState`: **existence** for a continuous potential;
  `exists_isStationaryState_piecewise` for a potential with a jump
- `IsStationaryState.wronskian_eq`, `IsStationaryState.current_eq`: the Wronskian of two
  solutions and the current are constant

## Not covered
The time evolution and the self-adjointness of the Hamiltonian in `L²(ℝ)`; potentials that are not
bounded on bounded intervals (point interactions are in `PointInteraction.lean`).

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §18 and §21
-/

@[expose] public section

open Set MeasureTheory
open scoped ComplexConjugate

namespace PhysicsMath.QuantumMechanics.OneDimension

open Mathematics

/-- The coefficient `(2m/ħ²)(V - E)` of the stationary Schrödinger equation `ψ'' = q ψ`. -/
noncomputable def waveCoefficient (m ħ : ℝ) (V : ℝ → ℝ) (E : ℝ) : ℝ → ℝ :=
  fun x => 2 * m / ħ ^ 2 * (V x - E)

/-- A **stationary state** of energy `E`: `ψ` with the continuous derivative `φ` solves
`-(ħ²/2m) ψ'' + V ψ = E ψ` outside a countable set. No normalization is required. -/
def IsStationaryState (m ħ : ℝ) (V : ℝ → ℝ) (E : ℝ) (ψ φ : ℝ → ℂ) : Prop :=
  IsSecondOrderSolution (waveCoefficient m ħ V E) ψ φ

/-- The **probability current** `(ħ/m) Im(ψ̄ ψ')`. -/
noncomputable def current (m ħ : ℝ) (ψ φ : ℝ → ℂ) (x : ℝ) : ℝ :=
  ħ / m * (conj (ψ x) * φ x).im

theorem isRegularCoefficient_waveCoefficient {V : ℝ → ℝ} (hV : IsRegularCoefficient V)
    (m ħ E : ℝ) : IsRegularCoefficient (waveCoefficient m ħ V E) := by
  refine ⟨fun a b => ((hV.intervalIntegrable a b).sub intervalIntegrable_const).const_mul _,
    fun a b => ?_⟩
  obtain ⟨M, hM⟩ := hV.bounded a b
  refine ⟨|2 * m / ħ ^ 2| * (M + |E|), fun x hx => ?_⟩
  rw [waveCoefficient, abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hM x hx) le_rfl))
    (abs_nonneg _)

theorem continuous_waveCoefficient {V : ℝ → ℝ} (hV : Continuous V) (m ħ E : ℝ) :
    Continuous (waveCoefficient m ħ V E) :=
  continuous_const.mul (hV.sub continuous_const)

namespace IsStationaryState

variable {m ħ E : ℝ} {V : ℝ → ℝ} {ψ φ η ξ : ℝ → ℂ}

/-- A stationary state satisfies `-(ħ²/2m) ψ'' + V ψ = E ψ` outside a countable set. -/
theorem schrodinger (h : IsStationaryState m ħ V E ψ φ) (hm : m ≠ 0) (hħ : ħ ≠ 0) :
    ∃ s : Set ℝ, s.Countable ∧ ∀ x ∉ s, ∃ d : ℂ, HasDerivAt φ d x ∧
      -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * d + (V x : ℂ) * ψ x = (E : ℂ) * ψ x := by
  obtain ⟨s, hs, he⟩ := h.equation
  refine ⟨s, hs, fun x hx => ⟨_, he x hx, ?_⟩⟩
  have key : (ħ ^ 2 / (2 * m) : ℝ) * waveCoefficient m ħ V E x = V x - E := by
    rw [waveCoefficient]
    field_simp
  rw [Complex.real_smul, neg_mul, ← mul_assoc, ← Complex.ofReal_mul, key, Complex.ofReal_sub]
  ring

/-- **Uniqueness**: a stationary state is determined by `ψ(x₀)` and `ψ'(x₀)`. -/
theorem ext (h : IsStationaryState m ħ V E ψ φ) (h' : IsStationaryState m ħ V E η ξ)
    (hV : IsRegularCoefficient V) {x₀ : ℝ} (h0 : ψ x₀ = η x₀) (h1 : φ x₀ = ξ x₀) :
    ψ = η ∧ φ = ξ :=
  IsSecondOrderSolution.ext h h' (isRegularCoefficient_waveCoefficient hV m ħ E) h0 h1

/-- The complex conjugate of a stationary state is a stationary state, since `V` and `E` are
real. -/
theorem complexConj (h : IsStationaryState m ħ V E ψ φ) :
    IsStationaryState m ħ V E (fun x => conj (ψ x)) fun x => conj (φ x) :=
  h.map Complex.conjCLE.toContinuousLinearMap

/-- **The Wronskian of two stationary states of the same energy is constant.** -/
theorem wronskian_eq (h : IsStationaryState m ħ V E ψ φ) (h' : IsStationaryState m ħ V E η ξ)
    (x y : ℝ) : ψ x * ξ x - φ x * η x = ψ y * ξ y - φ y * η y :=
  IsSecondOrderSolution.wronskian_eq h h' x y

/-- **The probability current is constant** (for a real energy). -/
theorem current_eq (h : IsStationaryState m ħ V E ψ φ) (x y : ℝ) :
    current m ħ ψ φ x = current m ħ ψ φ y := by
  have key : ∀ z, (starRingEnd ℂ (ψ z) * φ z).im
      = (starRingEnd ℂ (ψ z) * φ z - starRingEnd ℂ (φ z) * ψ z).im / 2 := fun z => by
    simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [current, current, key x, key y, h.complexConj.wronskian_eq h x y]

end IsStationaryState

/-- **Existence** of a stationary state with given `ψ(x₀)`, `ψ'(x₀)` for a continuous
potential. -/
theorem exists_isStationaryState (m ħ E : ℝ) {V : ℝ → ℝ} (hV : Continuous V) (x₀ : ℝ)
    (y z : ℂ) : ∃ ψ φ, IsStationaryState m ħ V E ψ φ ∧ ψ x₀ = y ∧ φ x₀ = z :=
  hasSecondOrderSolutions_of_continuous (continuous_waveCoefficient hV m ħ E) x₀ y z

/-- **Existence** for a potential that jumps at `c` from one continuous function to another. -/
theorem exists_isStationaryState_piecewise (m ħ E : ℝ) {U W : ℝ → ℝ} (hU : Continuous U)
    (hW : Continuous W) (c x₀ : ℝ) (y z : ℂ) :
    ∃ ψ φ, IsStationaryState m ħ ((Iic c).piecewise U W) E ψ φ ∧ ψ x₀ = y ∧ φ x₀ = z := by
  have e : waveCoefficient m ħ ((Iic c).piecewise U W) E
      = (Iic c).piecewise (waveCoefficient m ħ U E) (waveCoefficient m ħ W E) := by
    funext x
    by_cases hx : x ∈ Iic c
    · simp only [waveCoefficient, piecewise_eq_of_mem _ _ _ hx]
    · simp only [waveCoefficient, piecewise_eq_of_notMem _ _ _ hx]
  unfold IsStationaryState
  rw [e]
  exact (hasSecondOrderSolutions_of_continuous (continuous_waveCoefficient hU m ħ E)).piecewise
    (hasSecondOrderSolutions_of_continuous (continuous_waveCoefficient hW m ħ E)) c x₀ y z

end PhysicsMath.QuantumMechanics.OneDimension
