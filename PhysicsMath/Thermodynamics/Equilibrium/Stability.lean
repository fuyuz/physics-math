module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import PhysicsMath.Thermodynamics.Equilibrium.Variables

/-!
# Thermal stability

States with the same volume and amount of matter differ in their energy only. Concavity of the
entropy then fixes the sign of the heat capacity. The other consequence of concavity, a negative
semidefinite second derivative, is `ConcaveOn.fderiv_fderiv_nonpos`. By
`isSuperadditive_iff_concaveOn`, concavity follows from extensivity and the second law.
`Examples/Unstable.lean` shows what happens without it.

## Main results
- `temperature_le_of_energy_le`: at fixed `V` and `N`, the temperature does not decrease when the
  energy increases
- `energy_lt_of_temperature_lt`: a hotter state has a larger energy
- `heatCapacity_nonneg`: the heat capacity `C_V = dU/dT` is nonnegative wherever it exists

## References
- H. B. Callen, *Thermodynamics*, 2nd ed., Ch. 8
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Thermodynamics.Equilibrium

variable {D : Set State} {S : State → ℝ} {X Y : State}

/-- Two states that differ only in the energy differ by a multiple of the unit of energy. -/
theorem eq_add_smul_of_eq (hV : X 1 = Y 1) (hN : X 2 = Y 2) :
    Y = X + (Y 0 - X 0) • Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [hV, hN]

/-- At fixed `V` and `N`, the inverse temperature does not increase with the energy. -/
theorem invTemperature_le_of_energy_lt (hc : ConcaveOn ℝ D S) (hT : HasPositiveTemperature D S)
    (hX : X ∈ D) (hY : Y ∈ D) (hV : X 1 = Y 1) (hN : X 2 = Y 2) (hU : X 0 < Y 0) :
    invTemperature S Y ≤ invTemperature S X := by
  have hXY := eq_add_smul_of_eq hV hN
  have a := hc.le_add_fderiv hX hY (hT.differentiableAt hX)
  have b := hc.le_add_fderiv hY hX (hT.differentiableAt hY)
  have h₁ : Y - X = (Y 0 - X 0) • Pi.single 0 1 := sub_eq_iff_eq_add'.mpr hXY
  have h₂ : X - Y = -((Y 0 - X 0) • Pi.single 0 1) := by rw [← h₁, neg_sub]
  rw [h₁, map_smul, smul_eq_mul] at a
  rw [h₂, map_neg, map_smul, smul_eq_mul] at b
  refine le_of_mul_le_mul_left ?_ (sub_pos.mpr hU)
  unfold invTemperature
  linarith

/-- At fixed `V` and `N`, the temperature does not decrease when the energy increases. -/
theorem temperature_le_of_energy_le (hc : ConcaveOn ℝ D S) (hT : HasPositiveTemperature D S)
    (hX : X ∈ D) (hY : Y ∈ D) (hV : X 1 = Y 1) (hN : X 2 = Y 2) (hU : X 0 ≤ Y 0) :
    temperature S X ≤ temperature S Y := by
  rcases hU.eq_or_lt with h | h
  · have : X = Y := by ext i; fin_cases i <;> simp [h, hV, hN]
    rw [this]
  exact inv_anti₀ (hT Y hY) (invTemperature_le_of_energy_lt hc hT hX hY hV hN h)

/-- At fixed `V` and `N`, a hotter state has a larger energy. -/
theorem energy_lt_of_temperature_lt (hc : ConcaveOn ℝ D S) (hT : HasPositiveTemperature D S)
    (hX : X ∈ D) (hY : Y ∈ D) (hV : X 1 = Y 1) (hN : X 2 = Y 2)
    (h : temperature S X < temperature S Y) : X 0 < Y 0 := by
  by_contra hU
  exact h.not_ge (temperature_le_of_energy_le hc hT hY hX hV.symm hN.symm (not_lt.mp hU))

/-- **The heat capacity `C_V` is nonnegative**: let `u τ` be an energy at which the system with the
volume and amount of matter of `X` has the temperature `τ`, for all `τ` near `τ₀`. If `u` has the
derivative `C` at `τ₀`, then `C ≥ 0`. -/
theorem heatCapacity_nonneg (hc : ConcaveOn ℝ D S) (hT : HasPositiveTemperature D S) (X : State)
    {u : ℝ → ℝ} {C τ₀ : ℝ}
    (hu : ∀ᶠ τ in 𝓝 τ₀, Function.update X 0 (u τ) ∈ D
      ∧ temperature S (Function.update X 0 (u τ)) = τ)
    (hC : HasDerivAt u C τ₀) : 0 ≤ C := by
  set I := {τ | Function.update X 0 (u τ) ∈ D
    ∧ temperature S (Function.update X 0 (u τ)) = τ} with hI
  have hmono : MonotoneOn u I := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    have h := energy_lt_of_temperature_lt hc hT ha.1 hb.1 (by simp) (by simp)
      (by rw [ha.2, hb.2]; exact hab)
    simpa using h.le
  refine hC.hasDerivWithinAt.nonneg_of_monotoneOn (s := I) ?_ hmono
  refine accPt_principal_iff_nhdsWithin.mpr ?_
  rw [sdiff_eq, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (show I ∈ 𝓝 τ₀ from hu))]
  infer_instance

end PhysicsMath.Thermodynamics.Equilibrium
