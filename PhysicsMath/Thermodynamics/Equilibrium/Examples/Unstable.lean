module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import PhysicsMath.Thermodynamics.Equilibrium.Stability

/-!
# Example: an entropy that violates the second law

`S = U²/N` on positive `U`, `V`, `N` is extensive and has a positive temperature, but it is not
concave. So the second law does not follow from the other postulates. Its states are unstable.

## Main results
- `isExtensive`, `hasPositiveTemperature`: these postulates hold
- `entropy_split`: dividing the system into two parts raises the entropy
- `not_isSuperadditive`, `not_concaveOn`
- `hasDerivAt_energy_temperature`: the heat capacity is negative

## References
- H. B. Callen, *Thermodynamics*, 2nd ed., §8-1
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.Equilibrium.Examples.Unstable

/-- The entropy `U²/N`, which does not describe a stable substance. -/
noncomputable def entropy (X : State) : ℝ :=
  X 0 ^ 2 / X 2

variable {X : State}

/-- The entropy `U²/N` is extensive. -/
theorem isExtensive : IsExtensive positiveStates entropy := by
  intro t ht X hX
  have h2 := (hX 2).ne'
  simp only [entropy, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- `1/T = 2 U/N`. -/
theorem invTemperature_eq (hX : X ∈ positiveStates) :
    invTemperature entropy X = 2 * X 0 / X 2 := by
  have h : ∀ i, HasFDerivAt (fun Y : State => Y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) X := fun i =>
    hasFDerivAt_apply i X
  have hF := ((h 0).pow 2).mul ((hasFDerivAt_inv (hX 2).ne').comp X (h 2))
  have e : entropy = (fun Y : State => Y 0 ^ 2) * (Inv.inv ∘ fun Y : State => Y 2) := by
    funext Y; rw [entropy, div_eq_mul_inv]; rfl
  rw [invTemperature, e, hF.fderiv]
  simp [div_eq_mul_inv, mul_comm]

/-- The temperature is positive. -/
theorem hasPositiveTemperature : HasPositiveTemperature positiveStates entropy := fun X hX => by
  have h := invTemperature_eq hX
  unfold invTemperature at h
  rw [h]
  exact div_pos (mul_pos two_pos (hX 0)) (hX 2)

/-- **Instability**: the system with `(U, V, N) = (3, 2, 2)` raises its entropy by dividing into two
parts with `(1, 1, 1)` and `(2, 1, 1)`. -/
theorem entropy_split :
    entropy (![1, 1, 1] + ![2, 1, 1]) < entropy ![1, 1, 1] + entropy ![2, 1, 1] := by
  norm_num [entropy]

/-- The second law fails. -/
theorem not_isSuperadditive : ¬ IsSuperadditive positiveStates entropy := fun h =>
  entropy_split.not_ge <| h ![1, 1, 1] (fun i => by fin_cases i <;> simp) ![2, 1, 1]
    (fun i => by fin_cases i <;> simp)

/-- The entropy is not concave. -/
theorem not_concaveOn : ¬ ConcaveOn ℝ positiveStates entropy := fun h =>
  not_isSuperadditive
    ((isSuperadditive_iff_concaveOn isStateCone_positiveStates isExtensive).mpr h)

/-- **Negative heat capacity**: the energy `N/(2 T)` belongs to the temperature `T`, and it
decreases with `T`. -/
theorem hasDerivAt_energy_temperature (hX : X ∈ positiveStates) {τ : ℝ} (hτ : 0 < τ) :
    temperature entropy (Function.update X 0 (X 2 / (2 * τ))) = τ
      ∧ HasDerivAt (fun t => X 2 / (2 * t)) (-(X 2 / (2 * τ ^ 2))) τ := by
  have h2 := (hX 2).ne'
  have hτ' := hτ.ne'
  have hmem : Function.update X 0 (X 2 / (2 * τ)) ∈ positiveStates := by
    intro i
    fin_cases i
    · simpa using div_pos (hX 2) (mul_pos two_pos hτ)
    · simpa using hX 1
    · simpa using hX 2
  constructor
  · rw [temperature, invTemperature_eq hmem]
    simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne]
    field_simp
  · have h := (hasDerivAt_inv hτ').const_mul (X 2 / 2)
    have e : (fun t => X 2 / (2 * t)) = fun t => X 2 / 2 * t⁻¹ := by
      funext t; rw [← div_eq_mul_inv, div_div]
    rw [e]
    exact h.congr_deriv (by field_simp)

end PhysicsMath.Thermodynamics.Equilibrium.Examples.Unstable
