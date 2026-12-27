module

public import PhysicsMath.Thermodynamics.HeatEngines.AbsoluteTemperature

/-!
# Carnot's theorem

No engine between two reservoirs is more efficient than a reversible one, and the efficiency of a
reversible engine depends only on the two temperatures.

## Physical assumptions
The first law (`Postulates.lean`) and an absolute temperature, which exists by
`exists_isAbsoluteTemperature`.

## Main results
- `IsAbsoluteTemperature.efficiency_le`: `W / Q₁ ≤ 1 - T θ₂ / T θ₁`
- `IsAbsoluteTemperature.efficiency_eq`: equality for reversible engines
- `IsAbsoluteTemperature.efficiency_le_reversible`: no engine beats a reversible one

## References
- E. Fermi, *Thermodynamics*, §8
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.HeatEngines

variable {Θ : Type*} {P : Set (Record Θ)} {T : Θ → ℝ} {θ₁ θ₂ : Θ} {Q₁ Q₂ W : ℝ}

/-- The **efficiency** of an engine: the work delivered per heat absorbed from the hot
reservoir. -/
noncomputable def efficiency (W Q₁ : ℝ) : ℝ := W / Q₁

/-- **Carnot's theorem, inequality**: an engine between `θ₁` and `θ₂` that absorbs `Q₁ > 0` from
`θ₁` has efficiency at most `1 - T θ₂ / T θ₁`. Here `Q₂` is the heat absorbed from `θ₂`; it is
negative for an engine that delivers work. -/
theorem IsAbsoluteTemperature.efficiency_le (hT : IsAbsoluteTemperature P T)
    (h1 : SatisfiesFirstLaw P)
    (hc : (Finsupp.single θ₁ Q₁ + Finsupp.single θ₂ Q₂, W) ∈ P) (hQ : 0 < Q₁) :
    efficiency W Q₁ ≤ 1 - T θ₂ / T θ₁ := by
  have hW : W = Q₁ + Q₂ := by simpa using h1 _ hc
  have hcl := hT.clausius _ hc
  simp only [clausiusSum_add, clausiusSum_single] at hcl
  have h₁ := hT.pos θ₁
  have h₂ := hT.pos θ₂
  have hQ₂ : Q₂ ≤ -(Q₁ / T θ₁) * T θ₂ := (div_le_iff₀ h₂).1 (by linarith)
  rw [efficiency, div_le_iff₀ hQ, hW]
  have e : (1 - T θ₂ / T θ₁) * Q₁ = Q₁ + -(Q₁ / T θ₁) * T θ₂ := by
    field_simp
    ring
  rw [e]
  linarith

/-- **Carnot's theorem, equality**: a reversible engine between `θ₁` and `θ₂` has efficiency
`1 - T θ₂ / T θ₁`. -/
theorem IsAbsoluteTemperature.efficiency_eq (hT : IsAbsoluteTemperature P T)
    (h1 : SatisfiesFirstLaw P)
    (hc : IsReversible P (Finsupp.single θ₁ Q₁ + Finsupp.single θ₂ Q₂, W)) (hQ : Q₁ ≠ 0) :
    efficiency W Q₁ = 1 - T θ₂ / T θ₁ := by
  have hW : W = Q₁ + Q₂ := by simpa using h1 _ hc.1
  have hcl := hT.clausiusSum_eq_zero hc
  simp only [clausiusSum_add, clausiusSum_single] at hcl
  have h₁ := (hT.pos θ₁).ne'
  have h₂ := (hT.pos θ₂).ne'
  have hQ₂ : Q₂ = -(Q₁ / T θ₁) * T θ₂ := (div_eq_iff h₂).1 (by linarith)
  rw [efficiency, hW, hQ₂]
  field_simp
  ring

/-- **No engine is more efficient than a reversible one** between the same two reservoirs. In
particular all reversible engines between them have the same efficiency. -/
theorem IsAbsoluteTemperature.efficiency_le_reversible (hT : IsAbsoluteTemperature P T)
    (h1 : SatisfiesFirstLaw P) {Q₁' Q₂' W' : ℝ}
    (hc : (Finsupp.single θ₁ Q₁ + Finsupp.single θ₂ Q₂, W) ∈ P) (hQ : 0 < Q₁)
    (hr : IsReversible P (Finsupp.single θ₁ Q₁' + Finsupp.single θ₂ Q₂', W')) (hQ' : Q₁' ≠ 0) :
    efficiency W Q₁ ≤ efficiency W' Q₁' :=
  (hT.efficiency_le h1 hc hQ).trans_eq (hT.efficiency_eq h1 hr hQ').symm

end PhysicsMath.Thermodynamics.HeatEngines
