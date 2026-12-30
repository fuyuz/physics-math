module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.ParticlePhysics.RadiativeCorrections.HeavyBoson
public import PhysicsMath.ParticlePhysics.RadiativeCorrections.MagneticMoment

/-!
# Numbers for the anomalous magnetic moment

`α/2π` compared with the measured anomalous moments `a = (g - 2)/2` of the electron and of the
muon.

## Inputs
Rounded measured values: `1/α = 137.036`, `a_e = 0.0011596522`, `a_μ = 0.00116592` and
`m_μ/m_e = 206.768`. They are not derived from anything.

## Main results
- `alpha_div_two_pi_bounds`: `α/2π = 0.0011614…`
- `electron_anomaly_close`, `muon_anomaly_close`: the measured values differ from `α/2π` by less
  than `0.2 %` and `0.4 %`
- `heavy_boson_factor`: an unknown heavy boson changes the moment of the muon about `43 000`
  times more than that of the electron

## References
- X. Fan, T. G. Myers, B. A. D. Sukra, G. Gabrielse, *Measurement of the Electron Magnetic
  Moment*, Phys. Rev. Lett. 130, 071801 (2023)
- P. Kusch, H. M. Foley, *The Magnetic Moment of the Electron*, Phys. Rev. 74, 250 (1948)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.RadiativeCorrections

open Filter
open scoped Real Topology

/-- Schwinger's `F₂(0)` for `1/α = 137.036` lies between `0.00116140` and `0.00116142`. -/
theorem alpha_div_two_pi_bounds {m : ℝ} (hm : m ≠ 0) :
    0.00116140 < pauliFormFactor (137.036 : ℝ)⁻¹ m 0 0 ∧
      pauliFormFactor (137.036 : ℝ)⁻¹ m 0 0 < 0.00116142 := by
  rw [pauliFormFactor_zero _ hm]
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hπ := Real.pi_pos
  have e : (137.036 : ℝ)⁻¹ / (2 * π) = 1 / (274.072 * π) := by
    field_simp
    ring
  rw [e, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

/-- The measured anomaly of the electron differs from `α/2π` by less than `0.2 %`. -/
theorem electron_anomaly_close {m : ℝ} (hm : m ≠ 0) :
    |pauliFormFactor (137.036 : ℝ)⁻¹ m 0 0 - 0.0011596522| < 0.002 * 0.0011596522 := by
  obtain ⟨h1, h2⟩ := alpha_div_two_pi_bounds hm
  rw [abs_lt]
  constructor <;> linarith

/-- The measured anomaly of the muon differs from `α/2π` by less than `0.4 %`. -/
theorem muon_anomaly_close {m : ℝ} (hm : m ≠ 0) :
    |pauliFormFactor (137.036 : ℝ)⁻¹ m 0 0 - 0.00116592| < 0.004 * 0.00116592 := by
  obtain ⟨h1, h2⟩ := alpha_div_two_pi_bounds hm
  rw [abs_lt]
  constructor <;> linarith

/-- For `m_μ/m_e = 206.768` the changes of the two moments by a very heavy boson are in a ratio
close to `43 000`. -/
theorem heavy_boson_factor {α m : ℝ} (hα : α ≠ 0) (hm : m ≠ 0) :
    ∃ r : ℝ, 42000 < r ∧ r < 43000 ∧
      Tendsto (fun M => pauliFormFactor α (206.768 * m) M 0 / pauliFormFactor α m M 0) atTop
        (𝓝 r) := by
  refine ⟨206.768 ^ 2, by norm_num, by norm_num, ?_⟩
  have h := tendsto_pauliFormFactor_ratio hα (m₁ := 206.768 * m) (m₂ := m)
    (mul_ne_zero (by norm_num) hm) hm
  rwa [mul_div_cancel_right₀ _ hm] at h

end PhysicsMath.ParticlePhysics.RadiativeCorrections
