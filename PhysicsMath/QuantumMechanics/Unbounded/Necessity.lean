module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import PhysicsMath.Mathematics.Wielandt

/-!
# Why unbounded observables are needed

The canonical commutation relation `[X, P] = iħ` with `ħ ≠ 0` cannot hold for two bounded
operators on a nonzero Hilbert space. So position and momentum cannot both be observables in the
sense of `QuantumMechanics/Foundations`. No physical assumption is used.

## Main results
- `not_commutator_eq_of_bounded`: there are no bounded `X`, `P` with `XP - PX = iħ 1`

## References
- A. Wintner, *The unboundedness of quantum-mechanical matrices*, Phys. Rev. 71, 738 (1947); H.
  Wielandt, *Über die Unbeschränktheit der Operatoren der Quantenmechanik*, Math. Ann. 121, 21
  (1949)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

/-- **The canonical commutation relation has no bounded realization** (Wintner, Wielandt): on a
nonzero Hilbert space no two bounded operators satisfy `XP - PX = iħ 1` with `ħ ≠ 0`. -/
theorem not_commutator_eq_of_bounded (X P : H →L[ℂ] H) {ħ : ℝ} (hħ : ħ ≠ 0) :
    X * P - P * X ≠ (Complex.I * ħ) • 1 :=
  Mathematics.commutator_ne_algebraMap X P
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hħ))

end PhysicsMath.QuantumMechanics.Unbounded
