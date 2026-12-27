module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PhysicsMath.Thermodynamics.Equilibrium.Euler
public import PhysicsMath.Thermodynamics.Equilibrium.Stability

/-!
# Example: the ideal gas

The entropy `S = N (c R log (U/N) + R log (V/N) + s₀)` on positive `U`, `V`, `N`. The constant `R`
is the gas constant per unit of `N`, `c R` the heat capacity at constant volume per unit of `N`
(`c = 3/2` for a monatomic gas), and `s₀` an arbitrary constant. It is an input, not derived here.

## Main results
- `isExtensive`, `isSuperadditive`, `concaveOn`, `hasPositiveTemperature`: all postulates hold
- `energy_eq`: `U = c N R T`
- `pressure_mul_volume`: `p V = N R T`
- `adiabat`: at constant `S` and `N`, `p V ^ (1 + 1/c)` is constant
- `entropy_free_expansion`: free expansion from `V` to `2 V` raises `S` by `N R log 2`
- `entropy_join_equal`: removing the wall between two equal parts does not change `S`

The last two are **Gibbs' paradox**: if each of the two halves of a gas expands into the whole
volume, one might expect the entropy to rise by `2 N R log 2`. For parts of the same gas it does not
rise, because the entropy of the joined gas is that of `2 N` particles in `2 V`. Mixtures of
different gases are not described by this entropy.

## References
- H. B. Callen, *Thermodynamics*, 2nd ed., §3-4
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.Thermodynamics.Equilibrium.Examples.IdealGas

/-- The entropy `N (c R log (U/N) + R log (V/N) + s₀)` of an ideal gas. -/
noncomputable def entropy (c R s₀ : ℝ) (X : State) : ℝ :=
  X 2 * (c * R * log (X 0 / X 2) + R * log (X 1 / X 2) + s₀)

variable {c R s₀ : ℝ} {X Y : State}

/-- The ideal gas satisfies extensivity. -/
theorem isExtensive : IsExtensive positiveStates (entropy c R s₀) := by
  intro t ht X _
  simp only [entropy, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht.ne']
  ring

/-- `n log (u/n)` is superadditive. -/
private theorem mul_log_div_add_le {u₁ n₁ u₂ n₂ : ℝ} (hu₁ : 0 < u₁) (hn₁ : 0 < n₁)
    (hu₂ : 0 < u₂) (hn₂ : 0 < n₂) :
    n₁ * log (u₁ / n₁) + n₂ * log (u₂ / n₂) ≤ (n₁ + n₂) * log ((u₁ + u₂) / (n₁ + n₂)) := by
  have hn : 0 < n₁ + n₂ := add_pos hn₁ hn₂
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show u₁ / n₁ ∈ Ioi 0 from div_pos hu₁ hn₁)
    (show u₂ / n₂ ∈ Ioi 0 from div_pos hu₂ hn₂)
    (div_nonneg hn₁.le hn.le) (div_nonneg hn₂.le hn.le)
    (by rw [← add_div, div_self hn.ne'])
  have e : (n₁ / (n₁ + n₂)) • (u₁ / n₁) + (n₂ / (n₁ + n₂)) • (u₂ / n₂)
      = (u₁ + u₂) / (n₁ + n₂) := by
    simp only [smul_eq_mul]
    field_simp
  rw [e] at h
  have h' := mul_le_mul_of_nonneg_left h hn.le
  simp only [smul_eq_mul] at h'
  have e' : (n₁ + n₂) * (n₁ / (n₁ + n₂) * log (u₁ / n₁) + n₂ / (n₁ + n₂) * log (u₂ / n₂))
      = n₁ * log (u₁ / n₁) + n₂ * log (u₂ / n₂) := by
    field_simp
  rwa [e'] at h'

/-- The ideal gas satisfies the second law. -/
theorem isSuperadditive (hc : 0 < c) (hR : 0 < R) :
    IsSuperadditive positiveStates (entropy c R s₀) := by
  intro X hX Y hY
  have hU := mul_log_div_add_le (hX 0) (hX 2) (hY 0) (hY 2)
  have hV := mul_log_div_add_le (hX 1) (hX 2) (hY 1) (hY 2)
  have h₁ := mul_le_mul_of_nonneg_left hU (mul_pos hc hR).le
  have h₂ := mul_le_mul_of_nonneg_left hV hR.le
  simp only [entropy, Pi.add_apply]
  linear_combination h₁ + h₂

/-- The entropy of the ideal gas is concave. -/
theorem concaveOn (hc : 0 < c) (hR : 0 < R) :
    ConcaveOn ℝ positiveStates (entropy c R s₀) :=
  (isSuperadditive_iff_concaveOn isStateCone_positiveStates isExtensive).mp
    (isSuperadditive hc hR)

/-- The derivative of the entropy of the ideal gas. -/
theorem hasFDerivAt_entropy (hX : X ∈ positiveStates) :
    HasFDerivAt (entropy c R s₀)
      ((c * X 2 * R / X 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
        + (X 2 * R / X 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
        + (c * R * log (X 0 / X 2) + R * log (X 1 / X 2) + s₀ - c * R - R)
          • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) X := by
  have h : ∀ i, HasFDerivAt (fun Y : State => Y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) X := fun i =>
    hasFDerivAt_apply i X
  have hl := fun i => (h i).log (hX i).ne'
  have hF := (h 2).mul (((((hl 0).sub (hl 2)).const_mul (c * R)).add
    (((hl 1).sub (hl 2)).const_mul R)).add_const s₀)
  have heq : entropy c R s₀ =ᶠ[𝓝 X] fun Y =>
      Y 2 * (c * R * (log (Y 0) - log (Y 2)) + R * (log (Y 1) - log (Y 2)) + s₀) := by
    filter_upwards [isStateCone_positiveStates.isOpen.mem_nhds hX] with Y hY
    rw [entropy, log_div (hY 0).ne' (hY 2).ne', log_div (hY 1).ne' (hY 2).ne']
  refine (hF.congr_of_eventuallyEq heq).congr_fderiv ?_
  have h0 := (hX 0).ne'
  have h1 := (hX 1).ne'
  have h2 := (hX 2).ne'
  ext v
  simp only [Pi.add_apply, Pi.sub_apply, add_apply, smul_apply, sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, log_div h0 h2, log_div h1 h2]
  field_simp
  ring

/-- `1/T = c N R / U`. -/
theorem invTemperature_eq (hX : X ∈ positiveStates) :
    invTemperature (entropy c R s₀) X = c * X 2 * R / X 0 := by
  simp [invTemperature, (hasFDerivAt_entropy hX).fderiv]

/-- The ideal gas has a positive temperature. -/
theorem hasPositiveTemperature (hc : 0 < c) (hR : 0 < R) :
    HasPositiveTemperature positiveStates (entropy c R s₀) := fun X hX => by
  have h := invTemperature_eq (c := c) (R := R) (s₀ := s₀) hX
  unfold invTemperature at h
  rw [h]
  exact div_pos (mul_pos (mul_pos hc (hX 2)) hR) (hX 0)

/-- **Caloric equation of state** `U = c N R T`. -/
theorem energy_eq (hc : 0 < c) (hR : 0 < R) (hX : X ∈ positiveStates) :
    X 0 = c * X 2 * R * temperature (entropy c R s₀) X := by
  have h0 := (hX 0).ne'
  have h2 := (hX 2).ne'
  rw [temperature, invTemperature_eq hX, inv_div]
  field_simp

/-- **Thermal equation of state** `p V = N R T`. -/
theorem pressure_mul_volume (hX : X ∈ positiveStates) :
    pressure (entropy c R s₀) X * X 1 = X 2 * R * temperature (entropy c R s₀) X := by
  have h : fderiv ℝ (entropy c R s₀) X (Pi.single 1 1) = X 2 * R / X 1 := by
    simp [(hasFDerivAt_entropy hX).fderiv]
  have h1 := (hX 1).ne'
  rw [pressure, h]
  field_simp

/-- **Adiabats**: two states with the same entropy and amount of matter have the same value of
`p V ^ (1 + 1/c)`. -/
theorem adiabat (hc : 0 < c) (hR : 0 < R) (hX : X ∈ positiveStates) (hY : Y ∈ positiveStates)
    (hS : entropy c R s₀ X = entropy c R s₀ Y) (hN : X 2 = Y 2) :
    pressure (entropy c R s₀) X * X 1 ^ (1 + 1 / c)
      = pressure (entropy c R s₀) Y * Y 1 ^ (1 + 1 / c) := by
  -- `p V ^ (1 + 1/c) = U V ^ (1/c) / c`
  have key : ∀ Z ∈ positiveStates,
      pressure (entropy c R s₀) Z * Z 1 ^ (1 + 1 / c) = Z 0 * Z 1 ^ (1 / c) / c := by
    intro Z hZ
    have hp := pressure_mul_volume (c := c) (R := R) (s₀ := s₀) hZ
    have hu := energy_eq (s₀ := s₀) hc hR hZ
    rw [rpow_add (hZ 1), rpow_one, ← mul_assoc, hp, eq_div_iff hc.ne']
    linear_combination -(Z 1 ^ (1 / c)) * hu
  have hlog : log (X 0 * X 1 ^ (1 / c)) = log (Y 0 * Y 1 ^ (1 / c)) := by
    rw [log_mul (hX 0).ne' (rpow_pos_of_pos (hX 1) _).ne',
      log_mul (hY 0).ne' (rpow_pos_of_pos (hY 1) _).ne', log_rpow (hX 1), log_rpow (hY 1)]
    have h2 := (hY 2).ne'
    simp only [entropy, hN, log_div (hX 0).ne' h2, log_div (hX 1).ne' h2,
      log_div (hY 0).ne' h2, log_div (hY 1).ne' h2] at hS
    have h := mul_left_cancel₀ h2 hS
    have h' : c * log (X 0) + log (X 1) = c * log (Y 0) + log (Y 1) :=
      mul_left_cancel₀ hR.ne' (by linear_combination h)
    field_simp
    linear_combination h'
  have heq := log_injOn_pos (mul_pos (hX 0) (rpow_pos_of_pos (hX 1) _))
    (mul_pos (hY 0) (rpow_pos_of_pos (hY 1) _)) hlog
  rw [key X hX, key Y hY, heq]

/-- **Free expansion**: doubling the volume at constant `U` and `N` raises the entropy by
`N R log 2`. -/
theorem entropy_free_expansion (hX : X ∈ positiveStates) :
    entropy c R s₀ (Function.update X 1 (2 * X 1)) - entropy c R s₀ X = X 2 * R * log 2 := by
  have h1 := (hX 1).ne'
  have h2 := (hX 2).ne'
  have h : log (2 * X 1 / X 2) = log 2 + log (X 1 / X 2) := by
    rw [mul_div_assoc, log_mul two_ne_zero (div_ne_zero h1 h2)]
  simp only [entropy, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
    Function.update_of_ne, h]
  ring

/-- Removing the wall between two equal parts of the same gas does not change the entropy. -/
theorem entropy_join_equal (hX : X ∈ positiveStates) :
    entropy c R s₀ (X + X) = entropy c R s₀ X + entropy c R s₀ X := by
  rw [← two_smul ℝ X, isExtensive 2 two_pos X hX, two_mul]

/-- The heat capacity of the ideal gas is `c N R`: the energy `c N R T` belongs to the temperature
`T`. -/
theorem temperature_update (hc : 0 < c) (hR : 0 < R) (hX : X ∈ positiveStates) {τ : ℝ}
    (hτ : 0 < τ) :
    Function.update X 0 (c * X 2 * R * τ) ∈ positiveStates
      ∧ temperature (entropy c R s₀) (Function.update X 0 (c * X 2 * R * τ)) = τ := by
  have hk : 0 < c * X 2 * R := mul_pos (mul_pos hc (hX 2)) hR
  have hmem : Function.update X 0 (c * X 2 * R * τ) ∈ positiveStates := by
    intro i
    fin_cases i
    · simpa using mul_pos hk hτ
    · simpa using hX 1
    · simpa using hX 2
  refine ⟨hmem, ?_⟩
  rw [temperature, invTemperature_eq hmem, inv_div]
  simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne]
  exact mul_div_cancel_left₀ τ hk.ne'

end PhysicsMath.Thermodynamics.Equilibrium.Examples.IdealGas
