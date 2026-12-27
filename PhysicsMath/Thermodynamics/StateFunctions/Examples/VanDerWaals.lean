module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Thermodynamics.StateFunctions.HeatCapacity
public import PhysicsMath.Thermodynamics.StateFunctions.Potentials

/-!
# Example: the van der Waals gas

The equation of state `p = n R T / (V - n b) - a n² / V²` with a constant heat capacity `C_V`, in
coordinates `(T, V)` with `T > 0` and `V > n b`. A free energy gives it, so it is consistent with
the fundamental relation. The inputs are the equation of state and `C_V`.

## Main results
- `vdw_isFundamentalRelation`: consistency
- `vdw_energy_unique`: `U = C_V T - a n² / V` up to a constant
- `vdw_critical_point_iff`: the only point with `∂p/∂V = 0` and `∂²p/∂V² = 0` is `V = 3 n b`,
  `R T = 8 a / (27 b)`; the pressure there is `a / (27 b²)` (`vdw_critical_pressure`)
- `vdw_unstable_below_critical`: below the critical temperature there are states with
  `∂p/∂V > 0`, which are mechanically unstable

## References
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., §3.5, §9.4
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, Part 1, §76, §84
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.Thermodynamics.StateFunctions

variable (n R a b cV : ℝ) {x : ℝ × ℝ}

/-- The states `(T, V)` of the gas: `T > 0` and `V > n b`. -/
def vdwStates : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi (n * b)

/-- The van der Waals pressure `n R T / (V - n b) - a n² / V²`. -/
noncomputable def vdwPressure (x : ℝ × ℝ) : ℝ := n * R * x.1 / (x.2 - n * b) - a * n ^ 2 / x.2 ^ 2

/-- A free energy of the van der Waals gas with constant heat capacity `cV`. -/
noncomputable def vdwFreeEnergy (x : ℝ × ℝ) : ℝ :=
  -(n * R * x.1 * Real.log (x.2 - n * b)) - a * n ^ 2 / x.2 + cV * (x.1 - x.1 * Real.log x.1)

/-- The entropy of the van der Waals gas. -/
noncomputable def vdwEntropy (x : ℝ × ℝ) : ℝ :=
  n * R * Real.log (x.2 - n * b) + cV * Real.log x.1

/-- The internal energy of the van der Waals gas. -/
noncomputable def vdwEnergy (x : ℝ × ℝ) : ℝ := cV * x.1 - a * n ^ 2 / x.2

theorem isOpen_vdwStates : IsOpen (vdwStates n b) := isOpen_Ioi.prod isOpen_Ioi

variable {n b}

theorem vdwStates_ne (hnb : 0 ≤ n * b) (hx : x ∈ vdwStates n b) :
    x.1 ≠ 0 ∧ x.2 - n * b ≠ 0 ∧ x.2 ≠ 0 :=
  ⟨ne_of_gt hx.1, sub_ne_zero.2 (ne_of_gt hx.2), ne_of_gt (hnb.trans_lt hx.2)⟩

theorem contDiffOn_vdwFreeEnergy (hnb : 0 ≤ n * b) :
    ContDiffOn ℝ 2 (vdwFreeEnergy n R a b cV) (vdwStates n b) := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := vdwStates_ne hnb hx
  unfold vdwFreeEnergy
  fun_prop (disch := assumption)

theorem vdwFreeEnergy_partials (hnb : 0 ≤ n * b) (hx : x ∈ vdwStates n b) :
    partialFst (vdwFreeEnergy n R a b cV) x = -vdwEntropy n R b cV x ∧
      partialSnd (vdwFreeEnergy n R a b cV) x = -vdwPressure n R a b x := by
  obtain ⟨h1, h2, h3⟩ := vdwStates_ne hnb hx
  have hF : DifferentiableAt ℝ (vdwFreeEnergy n R a b cV) x :=
    ((contDiffOn_vdwFreeEnergy R a cV hnb).differentiableOn two_ne_zero).differentiableAt
      ((isOpen_vdwStates n b).mem_nhds hx)
  constructor
  · refine partialFst_eq_of_hasDerivAt hF ?_
    refine (((((hasDerivAt_id x.1).const_mul (n * R)).mul_const
      (Real.log (x.2 - n * b))).neg.sub_const (a * n ^ 2 / x.2)).add
      (((hasDerivAt_id x.1).sub ((hasDerivAt_id x.1).mul
        (Real.hasDerivAt_log h1))).const_mul cV)).congr_deriv ?_
    simp only [vdwEntropy, id]
    field_simp
    ring
  · refine partialSnd_eq_of_hasDerivAt hF ?_
    refine (((((hasDerivAt_id x.2).sub_const (n * b)).log h2).const_mul (n * R * x.1)).neg.sub
      ((hasDerivAt_const x.2 (a * n ^ 2)).div (hasDerivAt_id x.2) h3)
      |>.add_const (cV * (x.1 - x.1 * Real.log x.1))).congr_deriv ?_
    simp only [vdwPressure, id]
    field_simp
    ring

/-- **Consistency**: the van der Waals gas satisfies the fundamental relation. -/
theorem vdw_isFundamentalRelation (hnb : 0 ≤ n * b) :
    IsFundamentalRelation (vdwStates n b) Prod.fst (vdwPressure n R a b) Prod.snd
      (vdwEntropy n R b cV) (vdwEnergy n a cV) := by
  refine isFundamentalRelation_of_freeEnergy (isOpen_vdwStates n b)
    (contDiffOn_vdwFreeEnergy R a cV hnb) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · simp [(vdwFreeEnergy_partials R a cV hnb hx).1]
  · simp [(vdwFreeEnergy_partials R a cV hnb hx).2]
  · simp only [vdwEnergy, vdwFreeEnergy, vdwEntropy]
    ring

/-- The heat capacity at constant volume of this gas is the constant `cV`. -/
theorem vdw_heatCapacity (hnb : 0 ≤ n * b) (hx : x ∈ vdwStates n b) :
    heatCapacity Prod.fst (vdwEntropy n R b cV) Prod.snd x = cV := by
  -- the entropy does not depend on `a`, so `a = 0` can be used
  have h := vdw_isFundamentalRelation R 0 cV hnb
  rw [(h.heatCapacity_of_coords_TV (fun _ _ => rfl) (fun _ _ => rfl) hx).2]
  refine partialFst_eq_of_hasDerivAt (h.differentiableAt_energy hx) ?_
  simpa [vdwEnergy] using (hasDerivAt_id x.1).const_mul cV

/-- Every internal energy that goes with the van der Waals equation of state and a constant `C_V`
is `C_V T - a n² / V` up to a constant. -/
theorem vdw_energy_unique (hnb : 0 ≤ n * b) {S U : ℝ × ℝ → ℝ}
    (h : IsFundamentalRelation (vdwStates n b) Prod.fst (vdwPressure n R a b) Prod.snd S U)
    (hCV : ∀ x ∈ vdwStates n b, partialFst U x = cV) :
    ∃ U₀ : ℝ, ∀ x ∈ vdwStates n b, U x = vdwEnergy n a cV x + U₀ := by
  have h' := vdw_isFundamentalRelation R a cV hnb
  have hd : ∀ x ∈ vdwStates n b,
      HasFDerivAt (fun y => U y - vdwEnergy n a cV y) (0 : ℝ × ℝ →L[ℝ] ℝ) x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := vdwStates_ne hnb hx
    have hU := h.differentiableAt_energy hx
    have hE := h'.differentiableAt_energy hx
    have e1 : partialFst (vdwEnergy n a cV) x = cV := by
      refine partialFst_eq_of_hasDerivAt hE ?_
      simpa [vdwEnergy] using ((hasDerivAt_id x.1).const_mul cV).sub_const (a * n ^ 2 / x.2)
    have e2 : partialSnd U x = partialSnd (vdwEnergy n a cV) x := by
      rw [h.partialSnd_energy_of_coords_TV (fun _ _ => rfl) (fun _ _ => rfl) hx,
        h'.partialSnd_energy_of_coords_TV (fun _ _ => rfl) (fun _ _ => rfl) hx]
    refine (hU.hasFDerivAt.sub hE.hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    rw [_root_.sub_apply, fderiv_apply_eq_partial U, fderiv_apply_eq_partial (vdwEnergy n a cV),
      hCV x hx, e1, e2, sub_self, _root_.zero_apply]
  obtain ⟨c, hc⟩ := (isOpen_vdwStates n b).exists_is_const_of_fderiv_eq_zero
    (𝕜 := ℝ) (f := fun y => U y - vdwEnergy n a cV y) (isPreconnected_Ioi.prod isPreconnected_Ioi)
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).fderiv)
  exact ⟨c, fun x hx => by linear_combination hc x hx⟩

/-- `∂p/∂V = -n R T / (V - n b)² + 2 a n² / V³`. -/
theorem partialSnd_vdwPressure (h2 : x.2 - n * b ≠ 0) (h3 : x.2 ≠ 0) :
    partialSnd (vdwPressure n R a b) x
      = -(n * R * x.1) / (x.2 - n * b) ^ 2 + 2 * a * n ^ 2 / x.2 ^ 3 := by
  have hd : DifferentiableAt ℝ (vdwPressure n R a b) x := by
    unfold vdwPressure
    fun_prop (disch := first | assumption | exact pow_ne_zero _ h3)
  refine partialSnd_eq_of_hasDerivAt hd ?_
  refine (((hasDerivAt_const x.2 (n * R * x.1)).div ((hasDerivAt_id x.2).sub_const (n * b)) h2).sub
    ((hasDerivAt_const x.2 (a * n ^ 2)).div (hasDerivAt_pow 2 x.2)
      (pow_ne_zero 2 h3))).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- `∂²p/∂V² = 2 n R T / (V - n b)³ - 6 a n² / V⁴`. -/
theorem partialSnd_partialSnd_vdwPressure (h2 : x.2 - n * b ≠ 0) (h3 : x.2 ≠ 0) :
    partialSnd (partialSnd (vdwPressure n R a b)) x
      = 2 * (n * R * x.1) / (x.2 - n * b) ^ 3 - 6 * a * n ^ 2 / x.2 ^ 4 := by
  have hev : partialSnd (vdwPressure n R a b) =ᶠ[𝓝 x]
      fun y => -(n * R * y.1) / (y.2 - n * b) ^ 2 + 2 * a * n ^ 2 / y.2 ^ 3 := by
    have e2 : ∀ᶠ y : ℝ × ℝ in 𝓝 x, y.2 - n * b ≠ 0 :=
      (continuous_snd.sub continuous_const).continuousAt.eventually_ne h2
    have e3 : ∀ᶠ y : ℝ × ℝ in 𝓝 x, y.2 ≠ 0 := continuous_snd.continuousAt.eventually_ne h3
    filter_upwards [e2, e3] with y hy2 hy3
    exact partialSnd_vdwPressure R a hy2 hy3
  have hd : DifferentiableAt ℝ
      (fun y : ℝ × ℝ => -(n * R * y.1) / (y.2 - n * b) ^ 2 + 2 * a * n ^ 2 / y.2 ^ 3) x := by
    fun_prop (disch := exact pow_ne_zero _ (by assumption))
  rw [partialSnd, hev.fderiv_eq, ← partialSnd]
  refine partialSnd_eq_of_hasDerivAt hd ?_
  refine (((hasDerivAt_const x.2 (-(n * R * x.1))).div
    (((hasDerivAt_id x.2).sub_const (n * b)).pow 2) (pow_ne_zero 2 h2)).add
    ((hasDerivAt_const x.2 (2 * a * n ^ 2)).div (hasDerivAt_pow 3 x.2)
      (pow_ne_zero 3 h3))).congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp
  ring

/-- **The critical point**: `∂p/∂V = 0` and `∂²p/∂V² = 0` hold together exactly at `V = 3 n b`,
`R T = 8 a / (27 b)`. -/
theorem vdw_critical_point_iff (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hx : n * b < x.2) :
    partialSnd (vdwPressure n R a b) x = 0 ∧
        partialSnd (partialSnd (vdwPressure n R a b)) x = 0 ↔
      x.2 = 3 * n * b ∧ R * x.1 = 8 * a / (27 * b) := by
  have hnb : 0 < n * b := mul_pos hn hb
  have h2 : x.2 - n * b ≠ 0 := sub_ne_zero.2 hx.ne'
  have h3 : x.2 ≠ 0 := (hnb.trans hx).ne'
  rw [partialSnd_vdwPressure R a h2 h3, partialSnd_partialSnd_vdwPressure R a h2 h3]
  constructor
  · rintro ⟨e1, e2⟩
    have k1 : n * R * x.1 * x.2 ^ 3 = 2 * a * n ^ 2 * (x.2 - n * b) ^ 2 := by
      rw [div_add_div _ _ (pow_ne_zero 2 h2) (pow_ne_zero 3 h3), div_eq_zero_iff] at e1
      have := e1.resolve_right (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 3 h3))
      linear_combination (-1 : ℝ) * this
    have k2 : 2 * (n * R * x.1) * x.2 ^ 4 = 6 * a * n ^ 2 * (x.2 - n * b) ^ 3 := by
      rw [div_sub_div _ _ (pow_ne_zero 3 h2) (pow_ne_zero 4 h3), div_eq_zero_iff] at e2
      have := e2.resolve_right (mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 4 h3))
      linear_combination this
    have hV : x.2 = 3 * n * b := by
      have : a * n ^ 2 * (x.2 - n * b) ^ 2 * (x.2 - 3 * n * b) = 0 := by
        linear_combination x.2 * k1 - (1 / 2 : ℝ) * k2
      have h4 : a * n ^ 2 * (x.2 - n * b) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha.ne' (pow_ne_zero 2 hn.ne')) (pow_ne_zero 2 h2)
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h4)
    refine ⟨hV, ?_⟩
    rw [hV] at k1
    rw [eq_div_iff (by positivity)]
    have h5 : n ^ 4 * b ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hn.ne') (pow_ne_zero 2 hb.ne')
    refine mul_left_cancel₀ h5 ?_
    linear_combination k1
  · rintro ⟨hV, hT⟩
    have hT' : x.1 * (R * (27 * b)) = 8 * a := by
      rw [eq_div_iff (by positivity)] at hT
      linear_combination hT
    have h4 : 3 * n * b - n * b = 2 * n * b := by ring
    have hR : R * x.1 = 8 * a / (27 * b) := hT
    rw [hV, h4, mul_assoc n R x.1, hR]
    constructor <;>
    · field_simp
      ring

/-- The pressure at the critical point is `a / (27 b²)`. -/
theorem vdw_critical_pressure (hn : 0 < n) (hb : 0 < b) (hV : x.2 = 3 * n * b)
    (hT : R * x.1 = 8 * a / (27 * b)) : vdwPressure n R a b x = a / (27 * b ^ 2) := by
  have h4 : 3 * n * b - n * b = 2 * n * b := by ring
  rw [vdwPressure, hV, h4, mul_assoc n R x.1, hT]
  field_simp
  ring

/-- Below the critical temperature, `R T < 8 a / (27 b)`, the state with `V = 3 n b` has
`∂p/∂V > 0`: compressing it lowers its pressure, so it is unstable. -/
theorem vdw_unstable_below_critical (hn : 0 < n) (hb : 0 < b) {T : ℝ}
    (hT : R * T < 8 * a / (27 * b)) :
    0 < partialSnd (vdwPressure n R a b) (T, 3 * n * b) := by
  have h4 : 3 * n * b - n * b = 2 * n * b := by ring
  have h2 : 3 * n * b - n * b ≠ 0 := by rw [h4]; positivity
  have h3 : 3 * n * b ≠ 0 := by positivity
  rw [partialSnd_vdwPressure R a (x := (T, 3 * n * b)) h2 h3]
  have key : -(n * R * T) / (3 * n * b - n * b) ^ 2 + 2 * a * n ^ 2 / (3 * n * b) ^ 3
      = (8 * a / (27 * b) - R * T) / (4 * n * b ^ 2) := by
    rw [h4]
    field_simp
    ring
  rw [key]
  exact div_pos (sub_pos.2 hT) (by positivity)

end PhysicsMath.Thermodynamics.StateFunctions
