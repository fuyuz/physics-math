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
  energy increases up to a state of positive temperature
- `energy_lt_of_temperature_lt`: a state hotter than one of positive temperature has a larger energy
- `heatCapacity_nonneg`: the heat capacity `C_V = dU/dT` is nonnegative wherever it exists, also at
  negative temperatures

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
theorem invTemperature_le_of_energy_lt (hc : ConcaveOn ℝ D S) (hX : X ∈ D) (hY : Y ∈ D)
    (hd₁ : DifferentiableAt ℝ S X) (hd₂ : DifferentiableAt ℝ S Y)
    (hV : X 1 = Y 1) (hN : X 2 = Y 2) (hU : X 0 ≤ Y 0) :
    invTemperature S Y ≤ invTemperature S X := by
  rcases hU.eq_or_lt with h | hU
  · have : X = Y := by ext i; fin_cases i <;> simp [h, hV, hN]
    rw [this]
  have hXY := eq_add_smul_of_eq hV hN
  have a := hc.le_add_fderiv hX hY hd₁
  have b := hc.le_add_fderiv hY hX hd₂
  have h₁ : Y - X = (Y 0 - X 0) • Pi.single 0 1 := sub_eq_iff_eq_add'.mpr hXY
  have h₂ : X - Y = -((Y 0 - X 0) • Pi.single 0 1) := by rw [← h₁, neg_sub]
  rw [h₁, map_smul, smul_eq_mul] at a
  rw [h₂, map_neg, map_smul, smul_eq_mul] at b
  refine le_of_mul_le_mul_left ?_ (sub_pos.mpr hU)
  unfold invTemperature
  linarith

/-- At fixed `V` and `N`, the temperature does not decrease when the energy increases, as long as
the temperature at the larger energy is positive. -/
theorem temperature_le_of_energy_le (hc : ConcaveOn ℝ D S) (hX : X ∈ D) (hY : Y ∈ D)
    (hT : 0 < invTemperature S Y) (hV : X 1 = Y 1) (hN : X 2 = Y 2) (hU : X 0 ≤ Y 0) :
    temperature S X ≤ temperature S Y := by
  by_cases hd : DifferentiableAt ℝ S X
  · exact inv_anti₀ hT (invTemperature_le_of_energy_lt hc hX hY hd
      (differentiableAt_of_invTemperature_ne_zero hT.ne') hV hN hU)
  · have h0 : temperature S X = 0 := by
      rw [temperature, invTemperature, fderiv_zero_of_not_differentiableAt hd, _root_.zero_apply,
        inv_zero]
    rw [h0]
    exact (inv_pos.mpr hT).le

/-- At fixed `V` and `N`, a hotter state has a larger energy, if the colder temperature is
positive. -/
theorem energy_lt_of_temperature_lt (hc : ConcaveOn ℝ D S) (hX : X ∈ D) (hY : Y ∈ D)
    (hT : 0 < invTemperature S X) (hV : X 1 = Y 1) (hN : X 2 = Y 2)
    (h : temperature S X < temperature S Y) : X 0 < Y 0 := by
  by_contra hU
  exact h.not_ge (temperature_le_of_energy_le hc hY hX hT hV.symm hN.symm (not_lt.mp hU))

/-- **The heat capacity `C_V` is nonnegative**: let `u τ` be an energy at which the system with the
volume and amount of matter of `X` has the temperature `τ`, for all `τ` near `τ₀`. If `u` has the
derivative `C` at `τ₀`, then `C ≥ 0`. The temperature may have either sign. -/
theorem heatCapacity_nonneg (hc : ConcaveOn ℝ D S) (X : State) {u : ℝ → ℝ} {C τ₀ : ℝ}
    (hu : ∀ᶠ τ in 𝓝 τ₀, Function.update X 0 (u τ) ∈ D
      ∧ temperature S (Function.update X 0 (u τ)) = τ)
    (hC : HasDerivAt u C τ₀) : 0 ≤ C := by
  set I := {τ | Function.update X 0 (u τ) ∈ D
    ∧ temperature S (Function.update X 0 (u τ)) = τ} with hI
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hu
  -- an interval to the right of `τ₀` on which the temperature has one sign
  obtain ⟨b, hb, hsign, hbδ⟩ : ∃ b, τ₀ < b ∧ (0 ≤ τ₀ ∨ b ≤ 0) ∧ b < τ₀ + δ := by
    rcases le_or_gt 0 τ₀ with h | h
    · exact ⟨τ₀ + δ / 2, by linarith, Or.inl h, by linarith⟩
    · refine ⟨min (τ₀ + δ / 2) 0, lt_min (by linarith) h, Or.inr (min_le_right _ _), ?_⟩
      exact (min_le_left _ _).trans_lt (by linarith)
  have hsub : Ioo τ₀ b ⊆ I := fun τ hτ => by
    refine hball τ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]
    linarith [hτ.2]
  have hmono : MonotoneOn u (Ioo τ₀ b) := by
    intro σ hσ τ hτ hστ
    by_contra hlt
    have h₁ := hsub hσ
    have h₂ := hsub hτ
    have hne : ∀ ρ ∈ Ioo τ₀ b, ρ ≠ 0 := fun ρ hρ => by
      rcases hsign with h | h
      · exact (h.trans_lt hρ.1).ne'
      · exact (hρ.2.trans_le h).ne
    have hinv : ∀ ρ ∈ Ioo τ₀ b, invTemperature S (Function.update X 0 (u ρ)) = ρ⁻¹ :=
      fun ρ hρ => by
        rw [← inv_inv (invTemperature S _)]
        exact congrArg (·⁻¹) (hsub hρ).2
    have hd : ∀ ρ ∈ Ioo τ₀ b, DifferentiableAt ℝ S (Function.update X 0 (u ρ)) := fun ρ hρ =>
      differentiableAt_of_invTemperature_ne_zero (by
        rw [hinv ρ hρ]; exact inv_ne_zero (hne ρ hρ))
    have h := invTemperature_le_of_energy_lt hc h₂.1 h₁.1 (hd τ hτ) (hd σ hσ) (by simp)
      (by simp) (by simpa using (not_le.mp hlt).le)
    rw [hinv σ hσ, hinv τ hτ] at h
    have hστ' : σ < τ := lt_of_le_of_ne hστ (by rintro rfl; exact hlt le_rfl)
    refine h.not_gt ?_
    rcases hsign with hs | hs
    · exact (inv_lt_inv₀ (hs.trans_lt hτ.1) (hs.trans_lt hσ.1)).mpr hστ'
    · exact (inv_lt_inv_of_neg (hτ.2.trans_le hs) (hσ.2.trans_le hs)).mpr hστ'
  refine hC.hasDerivWithinAt.nonneg_of_monotoneOn (s := Ioo τ₀ b ∪ {τ₀}) ?_ ?_
  · refine accPt_principal_iff_nhdsWithin.mpr ?_
    rw [union_sdiff_right, sdiff_singleton_eq_self (by simp), nhdsWithin_Ioo_eq_nhdsGT hb]
    infer_instance
  · have hle : ∀ τ ∈ Ioo τ₀ b, u τ₀ ≤ u τ := fun τ hτ => by
      have ht : Tendsto u (𝓝[>] τ₀) (𝓝 (u τ₀)) := hC.continuousAt.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT hτ.1] with σ hσ
      exact hmono ⟨hσ.1, hσ.2.trans hτ.2⟩ hτ hσ.2.le
    intro σ hσ τ hτ hστ
    rcases hσ with hσ | rfl <;> rcases hτ with hτ | rfl
    · exact hmono hσ hτ hστ
    · exact absurd hστ (not_le.mpr hσ.1)
    · exact hle τ hτ
    · exact le_rfl

end PhysicsMath.Thermodynamics.Equilibrium
