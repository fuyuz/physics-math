module

public import PhysicsMath.Thermodynamics.StateFunctions.Examples.VanDerWaals
public import PhysicsMath.Thermodynamics.StateFunctions.IdealGas

/-!
# Examples: an ideal gas, and state functions that violate the fundamental relation

The ideal gas with constant `C_V` is the van der Waals gas with `a = b = 0`. It shows that the
fundamental relation together with `p V = n R T` can be satisfied. The second example shows that
the fundamental relation does not follow from the differentiability of the state functions.

## Main results
- `idealGas_isFundamentalRelation`, `idealGas_equation_of_state`,
  `idealGas_heatCapacity_sub`: consistency
- `not_exists_entropy`: for `p = T / V` and `U = T + V` there is no entropy
-/

@[expose] public section

open Set

namespace PhysicsMath.Thermodynamics.StateFunctions

open Mathematics

variable (n R cV : ℝ) {x : ℝ × ℝ}

/-- **Consistency**: an ideal gas with constant `C_V`, in coordinates `(T, V)`. -/
theorem idealGas_isFundamentalRelation :
    IsFundamentalRelation (vdwStates n 0) Prod.fst (vdwPressure n R 0 0) Prod.snd
      (vdwEntropy n R 0 cV) (vdwEnergy n 0 cV) :=
  vdw_isFundamentalRelation R 0 cV (by simp)

/-- It obeys `p V = n R T`. -/
theorem idealGas_equation_of_state (hx : x ∈ vdwStates n 0) :
    vdwPressure n R 0 0 x * x.2 = n * R * x.1 := by
  have h : x.2 ≠ 0 := (vdwStates_ne (by simp) hx).2.2
  simp [vdwPressure, h]

/-- Hence `C_p = C_V + n R` for it. -/
theorem idealGas_heatCapacity_sub (hnR : n * R ≠ 0) (hx : x ∈ vdwStates n 0) :
    heatCapacity Prod.fst (vdwEntropy n R 0 cV) (vdwPressure n R 0 0) x = cV + n * R := by
  have h := idealGas_isFundamentalRelation n R cV
  have hTV : jacobian Prod.fst Prod.snd x = 1 := by
    simp [jacobian, partial_of_eqOn_fst h.isOpen (fun _ _ => rfl) hx,
      partial_of_eqOn_snd h.isOpen (fun _ _ => rfl) hx]
  have h1 := h.heatCapacity_sub_idealGas (fun y hy => idealGas_equation_of_state n R hy) hx
    (by simp [hTV]) hnR (ne_of_gt hx.1)
  rw [vdw_heatCapacity R cV (by simp) hx] at h1
  linear_combination h1

/-- State functions that violate the fundamental relation: with `p = T / V` and `U = T + V` in
coordinates `(T, V)`, no function `S` satisfies it, although all functions are smooth on the
states. -/
theorem not_exists_entropy :
    ¬ ∃ S : ℝ × ℝ → ℝ, IsFundamentalRelation (vdwStates 1 0) Prod.fst (fun x => x.1 / x.2)
      Prod.snd S (fun x => x.1 + x.2) := by
  rintro ⟨S, h⟩
  have hx : ((1, 1) : ℝ × ℝ) ∈ vdwStates 1 0 := ⟨by norm_num, by norm_num⟩
  have h1 := h.sndDeriv_energy_of_coords_TV (fun _ _ => rfl) (fun _ _ => rfl) hx
  have eU : sndDeriv (fun x : ℝ × ℝ => x.1 + x.2) (1, 1) = 1 := by
    refine sndDeriv_eq_of_hasDerivAt (h.differentiableAt_energy hx) ?_
    exact (hasDerivAt_id (1 : ℝ)).const_add 1
  have ep : fstDeriv (fun x : ℝ × ℝ => x.1 / x.2) (1, 1) = 1 := by
    refine fstDeriv_eq_of_hasDerivAt (h.differentiableAt_pressure hx) ?_
    exact ((hasDerivAt_id (1 : ℝ)).div_const 1).congr_deriv (by norm_num)
  rw [eU, ep] at h1
  norm_num at h1

end PhysicsMath.Thermodynamics.StateFunctions
