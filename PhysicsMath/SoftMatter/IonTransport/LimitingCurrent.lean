module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.ConstantOnClosedInterval
public import PhysicsMath.SoftMatter.IonTransport.NernstPlanck

/-!
# The limiting current between two electrodes

A salt `±1` between two electrodes that exchange only the positive ions (`J₋ = 0`), with the mean
concentration `c̄`: the concentration is linear, the flux of the positive ions stays below
`J_lim = 4D₊c̄/L`, the potential drop in the solution is `ln(c(0)/c(L))`, and with electrodes in
equilibrium with the solution the voltage `V` gives `J/J_lim = tanh(V/4)`.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Nernst and Planck** for each ion, stationary, in one dimension, potentials in units of
  `k_B T / e`.
- **Electroneutrality** `c₊ = c₋ = c` (an **approximation**), so that the salt is the same
  everywhere it is measured; no convection.
- **The electrodes exchange only the positive ions**: `J₋ = 0`.
- **The electrodes are in equilibrium** with the solution next to them (Nernst): the potential of
  an electrode differs from that of the solution by `ln c` up to a constant.

## Main definitions
- `limitingFlux`, `cellVoltage`

## Main results
- `saltCell_density`, `saltCell_boundary_densities`: **linear concentration**
- `saltCell_abs_flux_lt`: **the limiting current**
- `saltCell_potential_drop`, `saltCell_flux_div_eq_tanh`: **`J/J_lim = tanh(V/4)`**
- `exists_saltCell`: a solution for every flux below the limit

## References
- W. Nernst, *Die elektromotorische Wirksamkeit der Jonen*, Z. Phys. Chem. **4U**, 129 (1889),
  doi 10.1515/zpch-1889-0412
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics intervalIntegral

namespace PhysicsMath.SoftMatter.IonTransport

variable {Dp Dm J L cbar x : ℝ} {φ φ' c c' : ℝ → ℝ}

/-- **The limiting flux** `4 D₊ c̄ / L`. -/
noncomputable def limitingFlux (Dp cbar L : ℝ) : ℝ := 4 * Dp * cbar / L

/-- **The voltage of the cell**: the difference of the potentials of the two electrodes, each in
equilibrium with the solution at its surface. -/
noncomputable def cellVoltage (φ c : ℝ → ℝ) (L : ℝ) : ℝ := (φ 0 + log (c 0)) - (φ L + log (c L))

/-- The density of the salt satisfies `c' = c φ'`, because the negative ions have no flux. -/
private theorem saltCell_balance (hm : IsIonProfile Dm (-1) 0 L φ φ' c c') (hDm : Dm ≠ 0)
    (hx : x ∈ Ioo 0 L) : c' x = c x * φ' x := by
  have h := hm.flux x hx
  rw [ionFlux, mul_eq_zero, or_iff_right (neg_ne_zero.2 hDm)] at h
  linear_combination h

/-- **The concentration is linear**: `c(x) = c(0) - J x / (2D₊)`. -/
theorem saltCell_density (hp : IsIonProfile Dp 1 J L φ φ' c c')
    (hm : IsIonProfile Dm (-1) 0 L φ φ' c c') (hDp : Dp ≠ 0) (hDm : Dm ≠ 0) (hx : x ∈ Icc 0 L) :
    c x = c 0 - J / (2 * Dp) * x := by
  have hd : ∀ y ∈ Ioo 0 L, HasDerivAt (fun y => c y + J / (2 * Dp) * y) 0 y := fun y hy => by
    refine ((hp.hasDerivAt_density y hy).add
      ((hasDerivAt_id y).const_mul (J / (2 * Dp)))).congr_deriv ?_
    have h := hp.flux y hy
    rw [ionFlux, one_mul, ← saltCell_balance hm hDm hy] at h
    rw [← h]
    field_simp
    ring
  have e := eq_left_of_hasDerivAt_zero (hp.continuousOn_density.add
    (continuousOn_const.mul continuousOn_id)) hd hx
  simp only [Pi.add_apply, Pi.mul_apply, id_eq, mul_zero, add_zero] at e
  linear_combination e

private theorem integral_linear (a b L : ℝ) :
    ∫ x in (0 : ℝ)..L, (a - b * x) = a * L - b * L ^ 2 / 2 := by
  rw [integral_sub (Continuous.intervalIntegrable continuous_const _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- **The densities at the electrodes** for the mean density `c̄`:
`c(0) = c̄ + JL/(4D₊)` and `c(L) = c̄ - JL/(4D₊)`. -/
theorem saltCell_boundary_densities (hp : IsIonProfile Dp 1 J L φ φ' c c')
    (hm : IsIonProfile Dm (-1) 0 L φ φ' c c') (hDp : Dp ≠ 0) (hDm : Dm ≠ 0) (hL : 0 < L)
    (hbar : (∫ x in (0 : ℝ)..L, c x) = cbar * L) :
    c 0 = cbar + J * L / (4 * Dp) ∧ c L = cbar - J * L / (4 * Dp) := by
  have h : ∫ x in (0 : ℝ)..L, c x = ∫ x in (0 : ℝ)..L, (c 0 - J / (2 * Dp) * x) :=
    integral_congr fun x hx => saltCell_density hp hm hDp hDm (by rwa [uIcc_of_le hL.le] at hx)
  rw [integral_linear, hbar] at h
  have h0 : c 0 = cbar + J * L / (4 * Dp) := by
    refine mul_right_cancel₀ hL.ne' ?_
    linear_combination -h
  refine ⟨h0, ?_⟩
  rw [saltCell_density hp hm hDp hDm (right_mem_Icc.2 hL.le), h0]
  field_simp
  ring

/-- **The limiting current**: as long as the salt is present at both electrodes, the flux is
smaller than `4D₊c̄/L` in either direction. -/
theorem saltCell_abs_flux_lt (hp : IsIonProfile Dp 1 J L φ φ' c c')
    (hm : IsIonProfile Dm (-1) 0 L φ φ' c c') (hDp : 0 < Dp) (hDm : Dm ≠ 0) (hL : 0 < L)
    (hbar : (∫ x in (0 : ℝ)..L, c x) = cbar * L) (h0 : 0 < c 0) (h1 : 0 < c L) :
    |J| < limitingFlux Dp cbar L := by
  obtain ⟨e0, e1⟩ := saltCell_boundary_densities hp hm hDp.ne' hDm hL hbar
  have h4 : 0 < 4 * Dp := by positivity
  have h : |J * L / (4 * Dp)| < cbar := abs_lt.2 ⟨by linarith, by linarith⟩
  rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos h4, div_lt_iff₀ h4] at h
  rw [limitingFlux, lt_div_iff₀ hL]
  linear_combination h

/-- **The potential drop in the solution** is `ln(c(0)/c(L))`. -/
theorem saltCell_potential_drop (hm : IsIonProfile Dm (-1) 0 L φ φ' c c') (hDm : Dm ≠ 0)
    (hL : 0 ≤ L) (hc : ∀ x ∈ Icc 0 L, 0 < c x) : φ 0 - φ L = log (c 0 / c L) := by
  have hd : ∀ y ∈ Ioo 0 L, HasDerivAt (fun y => log (c y) - φ y) 0 y := fun y hy => by
    have hy0 := (hc y (Ioo_subset_Icc_self hy)).ne'
    refine (((hm.hasDerivAt_density y hy).log hy0).sub
      (hm.hasDerivAt_potential y hy)).congr_deriv ?_
    rw [saltCell_balance hm hDm hy, mul_div_cancel_left₀ _ hy0, sub_self]
  have e := eq_left_of_hasDerivAt_zero ((hm.continuousOn_density.log fun x hx =>
    (hc x hx).ne').sub hm.continuousOn_potential) hd (right_mem_Icc.2 hL)
  simp only [Pi.sub_apply] at e
  rw [log_div (hc 0 (left_mem_Icc.2 hL)).ne' (hc L (right_mem_Icc.2 hL)).ne']
  linear_combination e

private theorem tanh_log_half {u : ℝ} (hu : 0 < u) : tanh (log u / 2) = (u - 1) / (u + 1) := by
  have h2 : exp (log u / 2) * exp (log u / 2) = u := by
    rw [← exp_add, add_halves, exp_log hu]
  have h3 := (exp_pos (log u / 2)).ne'
  have h4 : exp (log u / 2) + (exp (log u / 2))⁻¹ ≠ 0 :=
    (add_pos (exp_pos _) (inv_pos.2 (exp_pos _))).ne'
  have h5 : u + 1 ≠ 0 := (add_pos hu one_pos).ne'
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg, div_div_div_cancel_right₀ two_ne_zero,
    div_eq_div_iff h4 h5]
  field_simp
  linear_combination 2 * h2

/-- **The current and the voltage**: `J / J_lim = tanh(V/4)`. -/
theorem saltCell_flux_div_eq_tanh (hp : IsIonProfile Dp 1 J L φ φ' c c')
    (hm : IsIonProfile Dm (-1) 0 L φ φ' c c') (hDp : 0 < Dp) (hDm : Dm ≠ 0) (hL : 0 < L)
    (hbar : (∫ x in (0 : ℝ)..L, c x) = cbar * L) (hc : ∀ x ∈ Icc 0 L, 0 < c x) :
    J / limitingFlux Dp cbar L = tanh (cellVoltage φ c L / 4) := by
  have h0 := hc 0 (left_mem_Icc.2 hL.le)
  have h1 := hc L (right_mem_Icc.2 hL.le)
  obtain ⟨e0, e1⟩ := saltCell_boundary_densities hp hm hDp.ne' hDm hL hbar
  have hV : cellVoltage φ c L / 4 = log (c 0 / c L) / 2 := by
    have h := saltCell_potential_drop hm hDm hL.le hc
    rw [log_div h0.ne' h1.ne'] at h ⊢
    rw [cellVoltage]
    linear_combination h / 4
  have hsum : 0 < c 0 + c L := add_pos h0 h1
  have hcbar : cbar = (c 0 + c L) / 2 := by linear_combination -(e0 + e1) / 2
  have hJ : J = 2 * Dp * (c 0 - c L) / L := by
    rw [e0, e1]
    field_simp
    ring
  rw [hV, tanh_log_half (div_pos h0 h1), limitingFlux, hcbar, hJ]
  have := hDp.ne'
  field_simp
  ring

/-- **Existence**: for every flux below the limiting one there is a solution with positive
density and the mean density `c̄`. -/
theorem exists_saltCell (hDp : 0 < Dp) (hL : 0 < L) (hJ : |J| < limitingFlux Dp cbar L)
    (Dm : ℝ) : ∃ φ φ' c c' : ℝ → ℝ, IsIonProfile Dp 1 J L φ φ' c c'
      ∧ IsIonProfile Dm (-1) 0 L φ φ' c c' ∧ (∀ x ∈ Icc 0 L, 0 < c x)
      ∧ (∫ x in (0 : ℝ)..L, c x) = cbar * L := by
  set c : ℝ → ℝ := fun x => (cbar + J * L / (4 * Dp)) - J / (2 * Dp) * x with hc
  have h4 : 0 < 4 * Dp := by positivity
  have hpos : ∀ x ∈ Icc 0 L, 0 < c x := fun x hx => by
    have h : |J / (4 * Dp) * (L - 2 * x)| < cbar := by
      have h1 : |L - 2 * x| ≤ L := abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [abs_mul, abs_div, abs_of_pos h4]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_lt ?_
      rw [limitingFlux, lt_div_iff₀ hL] at hJ
      rw [div_mul_eq_mul_div, div_lt_iff₀ h4]
      linear_combination hJ
    have e : c x = cbar + J / (4 * Dp) * (L - 2 * x) := by
      simp only [hc]
      field_simp
      ring
    rw [e]
    linarith [(abs_lt.1 h).1]
  have hd : ∀ x, HasDerivAt c (-(J / (2 * Dp))) x := fun x => by
    refine (((hasDerivAt_id x).const_mul (J / (2 * Dp))).const_sub _).congr_deriv ?_
    rw [mul_one]
  have hcont : Continuous c := by fun_prop
  have hlog : ContinuousOn (fun x => log (c x)) (Icc 0 L) :=
    hcont.continuousOn.log fun x hx => (hpos x hx).ne'
  have hdl : ∀ x ∈ Ioo 0 L, HasDerivAt (fun x => log (c x)) (-(J / (2 * Dp)) / c x) x :=
    fun x hx => (hd x).log (hpos x (Ioo_subset_Icc_self hx)).ne'
  refine ⟨fun x => log (c x), fun x => -(J / (2 * Dp)) / c x, c, fun _ => -(J / (2 * Dp)),
    ⟨hlog, hcont.continuousOn, hdl, fun x _ => hd x, fun x hx => ?_⟩,
    ⟨hlog, hcont.continuousOn, hdl, fun x _ => hd x, fun x hx => ?_⟩, hpos, ?_⟩
  · have := (hpos x (Ioo_subset_Icc_self hx)).ne'
    have := hDp.ne'
    rw [ionFlux]
    field_simp
    ring
  · have := (hpos x (Ioo_subset_Icc_self hx)).ne'
    rw [ionFlux]
    field_simp
    ring
  · rw [hc, integral_linear]
    field_simp
    ring

end PhysicsMath.SoftMatter.IonTransport
