module

public import PhysicsMath.CondensedMatter.ElectronEmission.Thermionic
public import PhysicsMath.Mathematics.DivSin

/-!
# Between heat and field: Murphy and Good

Around the chemical potential the transmission of a barrier is nearly exponential in the energy,
`D(x) = D₀ e^{dx}`. The current `(em/(2π²ħ³)) ∫ T ln(1 + e^{-x/T}) D(x) dx` then is

`j = (em D₀/(2π²ħ³ d²)) πdT/sin(πdT)` for `0 < dT < 1`.

The emission grows with the temperature, `j(T)/j(0) = 1 + (πdT)²/6 + …`, and the integral ceases
to exist at `dT = 1`: then the electrons far above the chemical potential carry the current, and
the expansion of the exponent around it is no longer valid; thermal emission takes over.

## Physical assumptions
- Free electrons with Fermi's function, as in `Thermionic.lean`.
- An exponential transmission for all energies: the expansion of the exponent of the barrier to
  first order, an input.

## Main results
- `integral_supply_exp`: `∫ T ln(1 + e^{-x/T}) e^{dx} dx = (πdT/sin(πdT))/d²`
- `suppliedCurrent_exp`: the current
- `strictMonoOn_suppliedCurrent_exp`, `tendsto_suppliedCurrent_exp_correction`: it grows with the
  temperature like `1 + (πdT)²/6`
- `tendsto_suppliedCurrent_exp_atTop`, `not_integrable_supply_exp`: it diverges at `dT = 1`

## References
- E. L. Murphy, R. H. Good, *Thermionic Emission, Field Emission, and the Transition Region*,
  Phys. Rev. **102**, 1464 (1956), doi 10.1103/PhysRev.102.1464
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ElectronEmission

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

variable {d T : ℝ}

/-- `∫ T ln(1 + e^{-x/T}) e^{dx} dx = (πdT/sin(πdT))/d²` for `0 < dT < 1`. -/
theorem integral_supply_exp (hd : 0 < d) (hT : 0 < T) (h1 : d * T < 1) :
    ∫ x, T * fermiLog (x / T) * exp (d * x) = π * d * T / sin (π * d * T) / d ^ 2 := by
  have scale := Measure.integral_comp_mul_left (fun x => T * fermiLog (x / T) * exp (d * x)) T
  have e : (fun y => T * fermiLog (T * y / T) * exp (d * (T * y)))
      = fun y => T * (fermiLog y * exp (d * T * y)) := by
    funext y
    rw [mul_div_cancel_left₀ _ hT.ne', mul_assoc, mul_assoc d]
  rw [e, integral_const_mul, integral_fermiLog_mul_exp (mul_pos hd hT) h1,
    abs_of_pos (inv_pos.2 hT), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hT.ne'] at scale
  rw [← scale, ← mul_assoc π d T]
  have s : sin (π * d * T) ≠ 0 := by
    rw [mul_assoc]
    exact (sin_pi_mul_pos (mul_pos hd hT) h1).ne'
  rw [mul_assoc π d T] at s ⊢
  field_simp

/-- **The current through an exponential transmission** `D₀ e^{dx}`. -/
theorem suppliedCurrent_exp (e m ħ D0 : ℝ) (hd : 0 < d) (hT : 0 < T) (h1 : d * T < 1) :
    suppliedCurrent e m ħ T (fun x => D0 * exp (d * x))
      = e * m * D0 / (2 * π ^ 2 * ħ ^ 3 * d ^ 2) * (π * d * T / sin (π * d * T)) := by
  have pull : (fun x => T * fermiLog (x / T) * (D0 * exp (d * x)))
      = fun x => D0 * (T * fermiLog (x / T) * exp (d * x)) := funext fun x => by ring
  rw [suppliedCurrent, pull, integral_const_mul, integral_supply_exp hd hT h1]
  ring

private theorem pi_mul_mem (hd : 0 < d) (hT : 0 < T) (h1 : d * T < 1) :
    π * d * T ∈ Ioo 0 π := by
  rw [mul_assoc]
  exact ⟨mul_pos pi_pos (mul_pos hd hT), mul_lt_of_lt_one_right pi_pos h1⟩

/-- **The emission grows with the temperature.** -/
theorem strictMonoOn_suppliedCurrent_exp {e m ħ D0 : ℝ} (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ)
    (hD : 0 < D0) (hd : 0 < d) :
    StrictMonoOn (fun T => suppliedCurrent e m ħ T fun x => D0 * exp (d * x)) (Ioo 0 d⁻¹) := by
  have small : ∀ T ∈ Ioo 0 d⁻¹, d * T < 1 := fun T hT => by
    have := mul_lt_mul_of_pos_left hT.2 hd
    rwa [mul_inv_cancel₀ hd.ne'] at this
  intro a ha b hb hab
  dsimp only
  rw [suppliedCurrent_exp e m ħ D0 hd ha.1 (small a ha),
    suppliedCurrent_exp e m ħ D0 hd hb.1 (small b hb)]
  have c : 0 < e * m * D0 / (2 * π ^ 2 * ħ ^ 3 * d ^ 2) := by
    have := pi_pos
    positivity
  exact mul_lt_mul_of_pos_left (strictMonoOn_div_sin (pi_mul_mem hd ha.1 (small a ha))
    (pi_mul_mem hd hb.1 (small b hb))
    (mul_lt_mul_of_pos_left hab (mul_pos pi_pos hd))) c

private theorem eventually_small (hd : 0 < d) : ∀ᶠ T in 𝓝[>] (0 : ℝ), 0 < T ∧ d * T < 1 := by
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hd)] with T hT
  have := mul_lt_mul_of_pos_left hT.2 hd
  rw [mul_inv_cancel₀ hd.ne'] at this
  exact ⟨hT.1, this⟩

/-- **The correction of first order in `T²`**: `j(T)/j₀ = 1 + (πdT)²/6 + o(T²)`, where
`j₀ = emD₀/(2π²ħ³d²)` is the current at zero temperature. -/
theorem tendsto_suppliedCurrent_exp_correction {e m ħ D0 : ℝ} (he : e ≠ 0) (hm : m ≠ 0)
    (hħ : ħ ≠ 0) (hD : D0 ≠ 0) (hd : 0 < d) :
    Tendsto (fun T => (suppliedCurrent e m ħ T (fun x => D0 * exp (d * x))
        / (e * m * D0 / (2 * π ^ 2 * ħ ^ 3 * d ^ 2)) - 1) / (π * d * T) ^ 2)
      (𝓝[>] 0) (𝓝 (1 / 6)) := by
  have c : e * m * D0 / (2 * π ^ 2 * ħ ^ 3 * d ^ 2) ≠ 0 := by
    have := pi_ne_zero
    have := hd.ne'
    positivity
  have arg : Tendsto (fun T => π * d * T) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_const (y := π * d)).mul continuous_id).tendsto (0 : ℝ)
      simp only [Pi.mul_apply, id_eq, mul_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · exact eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) =>
        mul_pos (mul_pos pi_pos hd) hT
  refine (tendsto_div_sin_sub_one_div_sq.comp arg).congr' ?_
  filter_upwards [eventually_small hd] with T hT
  rw [Function.comp_apply, suppliedCurrent_exp e m ħ D0 hd hT.1 hT.2, mul_div_cancel_left₀ _ c]

/-- **The current diverges as `dT → 1`.** -/
theorem tendsto_suppliedCurrent_exp_atTop {e m ħ D0 : ℝ} (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ)
    (hD : 0 < D0) (hd : 0 < d) :
    Tendsto (fun T => suppliedCurrent e m ħ T fun x => D0 * exp (d * x)) (𝓝[<] d⁻¹) atTop := by
  have c : 0 < e * m * D0 / (2 * π ^ 2 * ħ ^ 3 * d ^ 2) := by
    have := pi_pos
    positivity
  have end_ : π * d * d⁻¹ = π := by rw [mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
  have arg : Tendsto (fun T => π * d * T) (𝓝[<] d⁻¹) (𝓝[<] π) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_const (y := π * d)).mul continuous_id).tendsto d⁻¹
      simp only [Pi.mul_apply, id_eq, end_] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · exact eventually_mem_nhdsWithin.mono fun T (hT : T < d⁻¹) =>
        (mul_lt_mul_of_pos_left hT (mul_pos pi_pos hd)).trans_eq end_
  refine ((tendsto_div_sin_pi.comp arg).const_mul_atTop c).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (inv_pos.2 hd)] with T hT
  have h1 : d * T < 1 := by
    have := mul_lt_mul_of_pos_left hT.2 hd
    rwa [mul_inv_cancel₀ hd.ne'] at this
  rw [Function.comp_apply, suppliedCurrent_exp e m ħ D0 hd hT.1 h1]

/-- **For `dT ≥ 1` there is no current integral.** -/
theorem not_integrable_supply_exp (hT : 0 < T) (h1 : 1 ≤ d * T) :
    ¬ Integrable fun x => T * fermiLog (x / T) * exp (d * x) := by
  intro h
  have scaled := h.comp_mul_left' hT.ne'
  refine not_integrable_fermiLog_mul_exp h1 ((scaled.const_mul T⁻¹).congr
    (ae_of_all _ fun y => ?_))
  dsimp only
  rw [mul_div_cancel_left₀ _ hT.ne', mul_assoc d, mul_assoc, inv_mul_cancel_left₀ hT.ne']

end PhysicsMath.CondensedMatter.ElectronEmission
