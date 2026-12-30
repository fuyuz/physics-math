module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The solar cell in Boltzmann's approximation: the point of maximal power

Far below the gap the emission of the cell grows like `e^{eV/T_c}`, and the current is that of a
diode in the light, `J = J_L - J_0 (e^v - 1)` with `v = eV/T_c`, a light current `J_L > 0` and a
saturation current `J_0 > 0`. The open-circuit voltage is `v_oc = log (1 + J_L/J_0)`. The power
`v J` has exactly one maximum on `[0, v_oc]`, at

`(1 + v) e^v = 1 + J_L/J_0`,

below the open-circuit voltage by `v_oc - v = log (1 + v)`.

## Physical assumptions
- The law `J = J_L - J_0 (e^v - 1)`: Boltzmann's approximation of the detailed balance of
  `SolarCell.lean` (equivalently, Shockley's diode in the light), an input.

## Main results
- `boltzmannCurrent_openCircuit`
- `existsUnique_maximalPower`
- `openCircuit_sub_maximalPower`

## References
- W. Shockley, H. J. Queisser, *Detailed Balance Limit of Efficiency of p-n Junction Solar Cells*,
  J. Appl. Phys. **32**, 510 (1961)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real Set

/-- The current `J_L - J_0 (e^v - 1)` of a cell in the light, `v = eV/T_c`. -/
noncomputable def boltzmannCurrent (JL J0 v : ℝ) : ℝ := JL - J0 * (exp v - 1)

/-- The open-circuit voltage `v_oc = log (1 + J_L/J_0)`. -/
noncomputable def boltzmannOpenCircuit (JL J0 : ℝ) : ℝ := log (1 + JL / J0)

variable {JL J0 v : ℝ}

/-- The current vanishes at exactly one voltage, `v_oc`. -/
theorem boltzmannCurrent_openCircuit (hL : 0 < JL) (h0 : 0 < J0) :
    boltzmannCurrent JL J0 v = 0 ↔ v = boltzmannOpenCircuit JL J0 := by
  have A : 0 < 1 + JL / J0 := by positivity
  have e : boltzmannCurrent JL J0 v = J0 * (1 + JL / J0 - exp v) := by
    unfold boltzmannCurrent
    field_simp
    ring
  rw [e, mul_eq_zero, or_iff_right h0.ne', sub_eq_zero, boltzmannOpenCircuit]
  constructor
  · intro h
    rw [h, log_exp]
  · intro h
    rw [h, exp_log A]

private theorem strictMonoOn_add_one_mul_exp :
    StrictMonoOn (fun v : ℝ => (1 + v) * exp v) (Ici 0) := fun a (ha : 0 ≤ a) b _ h =>
  mul_lt_mul'' (add_lt_add_right h 1) (exp_lt_exp.2 h) (by linarith) (exp_pos _).le

private theorem hasDerivAt_power (JL : ℝ) (h0 : J0 ≠ 0) (v : ℝ) :
    HasDerivAt (fun v => v * boltzmannCurrent JL J0 v)
      (J0 * (1 + JL / J0 - (1 + v) * exp v)) v := by
  have h := (hasDerivAt_id v).mul ((((hasDerivAt_exp v).sub_const 1).const_mul J0).const_sub JL)
  refine h.congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

/-- **The power has exactly one maximum** between short circuit and open circuit, at the
solution of `(1 + v) e^v = 1 + J_L/J_0`. -/
theorem existsUnique_maximalPower (hL : 0 < JL) (h0 : 0 < J0) :
    ∃ vm ∈ Ioo 0 (boltzmannOpenCircuit JL J0), (1 + vm) * exp vm = 1 + JL / J0
      ∧ ∀ v ∈ Icc 0 (boltzmannOpenCircuit JL J0), v ≠ vm →
        v * boltzmannCurrent JL J0 v < vm * boltzmannCurrent JL J0 vm := by
  set A := 1 + JL / J0 with hA
  have A1 : 1 < A := lt_add_of_pos_right _ (div_pos hL h0)
  have voc0 : 0 < boltzmannOpenCircuit JL J0 := log_pos A1
  have end' : A < (1 + boltzmannOpenCircuit JL J0) * exp (boltzmannOpenCircuit JL J0) := by
    rw [boltzmannOpenCircuit, ← hA, exp_log (one_pos.trans A1)]
    have := log_pos A1
    nlinarith
  obtain ⟨vm, hvm, eq⟩ := intermediate_value_Ioo voc0.le
    (f := fun v : ℝ => (1 + v) * exp v) (by fun_prop) (show A ∈ Ioo _ _ by
      simp only [add_zero, exp_zero, mul_one]
      exact ⟨A1, end'⟩)
  have vm0 : 0 ≤ vm := hvm.1.le
  have cont : Continuous fun v => v * boltzmannCurrent JL J0 v :=
    continuous_iff_continuousAt.2 fun v => (hasDerivAt_power JL h0.ne' v).continuousAt
  have up : StrictMonoOn (fun v => v * boltzmannCurrent JL J0 v) (Icc 0 vm) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn fun v hv => ?_
    rw [interior_Icc] at hv
    rw [(hasDerivAt_power JL h0.ne' v).deriv, ← hA, ← eq]
    exact mul_pos h0 (sub_pos.2 (strictMonoOn_add_one_mul_exp hv.1.le vm0 hv.2))
  have down : StrictAntiOn (fun v => v * boltzmannCurrent JL J0 v) (Ici vm) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) cont.continuousOn fun v hv => ?_
    rw [interior_Ici] at hv
    have hv' : vm < v := hv
    rw [(hasDerivAt_power JL h0.ne' v).deriv, ← hA, ← eq]
    exact mul_neg_of_pos_of_neg h0
      (sub_neg.2 (strictMonoOn_add_one_mul_exp vm0 (vm0.trans hv'.le) hv'))
  refine ⟨vm, hvm, eq, fun v hv hne => ?_⟩
  rcases hne.lt_or_gt with h | h
  · exact up ⟨hv.1, h.le⟩ (right_mem_Icc.2 vm0) h
  · exact down self_mem_Ici h.le h

/-- **The voltage of maximal power lies below the open-circuit voltage by `log (1 + v)`.** -/
theorem openCircuit_sub_maximalPower (hv : 0 ≤ v) (h : (1 + v) * exp v = 1 + JL / J0) :
    boltzmannOpenCircuit JL J0 - v = log (1 + v) := by
  rw [boltzmannOpenCircuit, ← h, log_mul (by linarith) (exp_pos _).ne', log_exp,
    add_sub_cancel_right]

end PhysicsMath.CondensedMatter.Semiconductors
