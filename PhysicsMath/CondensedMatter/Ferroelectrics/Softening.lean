module

public import PhysicsMath.CondensedMatter.Ferroelectrics.IonicCrystal

/-!
# The soft mode

By the relation of Lyddane, Sachs and Teller, at fixed `ε_∞` and `ω_L` the transverse frequency
tends to `0` exactly if the static permittivity diverges (Cochran). If `ω_T² = a (T - T₀)`, this
is the law of Curie and Weiss, `ε_s = ε_∞ ω_L²/(a (T - T₀))`.

## Physical assumptions
- Huang's equations (`IonicCrystal`), an input that describes the crystal.
- The temperature dependence `ω_T² = a (T - T₀)` is a further input (mean field); it is not
  derived from the anharmonic forces that stabilize the mode.

## Main results
- `staticPermittivity_eq_lst`, `tendsto_ωT_zero_iff`, `curie_weiss_of_soft_mode`

## References
- W. Cochran, *Crystal Stability and the Theory of Ferroelectricity*, Phys. Rev. Lett. **3**, 412
  (1959), doi 10.1103/PhysRevLett.3.412
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.CondensedMatter.Ferroelectrics

namespace IonicCrystal

/-- `ε_s = ε_∞ ω_L²/ω_T²`. -/
theorem staticPermittivity_eq_lst (C : IonicCrystal) :
    C.staticPermittivity = C.εInf * C.longitudinalFrequency ^ 2 / C.ωT ^ 2 := by
  have h := (pow_pos C.ωT_pos 2).ne'
  rw [mul_div_assoc, C.lyddane_sachs_teller, mul_div_cancel₀ _ C.εInf_pos.ne']

/-- **The soft mode** (Cochran): along a family of crystals with the same `ε_∞` and `ω_L`, the
transverse frequency tends to `0` exactly if the static permittivity tends to infinity. -/
theorem tendsto_ωT_zero_iff {ι : Type*} {l : Filter ι} {C : ι → IonicCrystal} {εInf ωL : ℝ}
    (hε : ∀ i, (C i).εInf = εInf) (hL : ∀ i, (C i).longitudinalFrequency = ωL) :
    Tendsto (fun i => (C i).ωT) l (𝓝 0) ↔
      Tendsto (fun i => (C i).staticPermittivity) l atTop := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  obtain ⟨i⟩ := l.nonempty_of_neBot
  have hεpos : 0 < εInf := hε i ▸ (C i).εInf_pos
  have hLpos : 0 < ωL := hL i ▸ (C i).longitudinalFrequency_pos
  have hK : 0 < εInf * ωL ^ 2 := mul_pos hεpos (pow_pos hLpos 2)
  have e : (fun i => (C i).staticPermittivity) = fun i => εInf * ωL ^ 2 * ((C i).ωT ^ 2)⁻¹ :=
    funext fun i => by rw [staticPermittivity_eq_lst, hε, hL, div_eq_mul_inv]
  rw [e]
  constructor
  · intro h
    have h2 : Tendsto (fun i => (C i).ωT ^ 2) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i => pow_pos (C i).ωT_pos 2⟩
      simpa using h.pow 2
    exact (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hK
  · intro h
    have h1 := (h.const_mul_atTop (inv_pos.mpr hK)).inv_tendsto_atTop
    have h2 : Tendsto (fun i => (C i).ωT ^ 2) l (𝓝 0) := by
      refine h1.congr fun i => ?_
      rw [Pi.inv_apply, inv_mul_cancel_left₀ hK.ne', inv_inv]
    have h3 := h2.sqrt
    rw [Real.sqrt_zero] at h3
    exact h3.congr fun i => Real.sqrt_sq (C i).ωT_pos.le

/-- **The law of Curie and Weiss from a soft mode**: if `ω_T² = a (T - T₀)`, then
`ε_s = ε_∞ ω_L²/(a (T - T₀))`, and also `ε_s - ε_∞ = g²/(a (T - T₀))`. -/
theorem curie_weiss_of_soft_mode (C : IonicCrystal) {a T T₀ : ℝ} (h : C.ωT ^ 2 = a * (T - T₀)) :
    C.staticPermittivity = C.εInf * C.longitudinalFrequency ^ 2 / (a * (T - T₀)) ∧
      C.staticPermittivity - C.εInf = C.g ^ 2 / (a * (T - T₀)) := by
  refine ⟨h ▸ C.staticPermittivity_eq_lst, ?_⟩
  rw [C.staticPermittivity_eq, add_sub_cancel_left, h]

end IonicCrystal

end PhysicsMath.CondensedMatter.Ferroelectrics
