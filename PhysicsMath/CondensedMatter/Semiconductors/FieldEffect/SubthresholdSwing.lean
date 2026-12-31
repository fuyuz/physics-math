module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The limit of Boltzmann for a switch

The voltage `V_G` at the gate of a field-effect device divides between the oxide, a capacitor of the
capacitance `C` per area, and the semiconductor: `V_G = ψ + Q(ψ)/C`, where `ψ` is the potential of
the surface and `Q(ψ)` the charge per area that the semiconductor needs for it. A charge that grows
with `ψ` can only take part of the gate voltage: `ψ` changes at most as much as `V_G`. A current
proportional to the density `e^{eψ/T}` of the electrons at the surface therefore needs at least
`(T/e) ln 10` of gate voltage to change by one decade, `59.5 mV` at `300 K`.

## Physical assumptions
- A gate that is an ideal capacitor: no charge in the oxide or at the interface, no difference of
  work functions: inputs.
- The charge of the semiconductor does not decrease when the surface potential grows
  (`SurfaceCharge.lean` shows this for Boltzmann's carriers).
- A current proportional to `e^{eψ/T}`: carriers in equilibrium with Boltzmann's statistics that
  cross a barrier; no tunnelling. An input.

## Main definitions
- `gateVoltage`

## Main results
- `sub_le_gateVoltage_sub`: `Δψ ≤ ΔV_G`
- `log_current_ratio_le`, `le_gateVoltage_sub_of_current`: **the limit of Boltzmann**
- `boltzmann_swing_si`: between `59` and `60 mV` at `300 K`

## References
- C. T. Sah, *Characteristics of the metal-oxide-semiconductor transistors*, IEEE Trans. Electron
  Devices **11**, 324 (1964), doi 10.1109/T-ED.1964.15336
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real

/-- The gate voltage `ψ + Q(ψ)/C` that gives the surface the potential `ψ`. -/
noncomputable def gateVoltage (Q : ℝ → ℝ) (C ψ : ℝ) : ℝ := ψ + Q ψ / C

variable {Q : ℝ → ℝ} {C e T I0 ψ₁ ψ₂ : ℝ}

/-- **The surface potential changes at most as much as the gate voltage.** -/
theorem sub_le_gateVoltage_sub (hQ : Monotone Q) (hC : 0 ≤ C) (h : ψ₁ ≤ ψ₂) :
    ψ₂ - ψ₁ ≤ gateVoltage Q C ψ₂ - gateVoltage Q C ψ₁ := by
  have : Q ψ₁ / C ≤ Q ψ₂ / C := div_le_div_of_nonneg_right (hQ h) hC
  unfold gateVoltage
  linarith

/-- The gate voltage grows strictly with the surface potential: it determines it. -/
theorem strictMono_gateVoltage (hQ : Monotone Q) (hC : 0 ≤ C) : StrictMono (gateVoltage Q C) :=
  fun _ _ h => sub_pos.1 ((sub_pos.2 h).trans_le (sub_le_gateVoltage_sub hQ hC h.le))

/-- **The current `I₀ e^{eψ/T}` changes by at most the factor `e^{eΔV_G/T}`.** -/
theorem log_current_ratio_le (hQ : Monotone Q) (hC : 0 ≤ C) (he : 0 ≤ e) (hT : 0 < T)
    (hI : I0 ≠ 0) (h : ψ₁ ≤ ψ₂) :
    log (I0 * exp (e * ψ₂ / T) / (I0 * exp (e * ψ₁ / T)))
      ≤ e * (gateVoltage Q C ψ₂ - gateVoltage Q C ψ₁) / T := by
  rw [mul_div_mul_left _ _ hI, ← exp_sub, log_exp, ← sub_div, ← mul_sub]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_gateVoltage_sub hQ hC h) he) hT.le

/-- **The limit of Boltzmann**: to raise the current by `k` decades the gate voltage has to rise
by at least `k (T/e) ln 10`. -/
theorem le_gateVoltage_sub_of_current (hQ : Monotone Q) (hC : 0 ≤ C) (he : 0 < e) (hT : 0 < T)
    (hI : I0 ≠ 0) (h : ψ₁ ≤ ψ₂) {k : ℝ}
    (hk : I0 * exp (e * ψ₂ / T) = (10 : ℝ) ^ k * (I0 * exp (e * ψ₁ / T))) :
    k * (T / e * log 10) ≤ gateVoltage Q C ψ₂ - gateVoltage Q C ψ₁ := by
  have bound := log_current_ratio_le hQ hC he.le hT hI h
  rw [hk, mul_div_cancel_right₀ _ (mul_ne_zero hI (exp_pos _).ne'), log_rpow (by norm_num),
    le_div_iff₀ hT] at bound
  rw [show k * (T / e * log 10) = k * log 10 * T / e by ring, div_le_iff₀ he]
  linear_combination bound

/-- **At `300 K` one decade costs between `59` and `60 mV`**: `(k_B · 300 K/e) ln 10`. -/
theorem boltzmann_swing_si :
    (1.380649e-23 : ℝ) * 300 / 1.602176634e-19 * log 10 ∈ Set.Ioo (0.059 : ℝ) 0.060 := by
  have low : (2.30258 : ℝ) < log 10 := by
    rw [log_ten_eq]
    linarith [log_two_gt_d9, log_five_gt_d9]
  have high : log 10 < (2.30259 : ℝ) := by
    rw [log_ten_eq]
    linarith [log_two_lt_d9, log_five_lt_d9]
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_left low (by norm_num))
    norm_num
  · refine (mul_lt_mul_of_pos_left high (by norm_num)).trans ?_
    norm_num

end PhysicsMath.CondensedMatter.Semiconductors
