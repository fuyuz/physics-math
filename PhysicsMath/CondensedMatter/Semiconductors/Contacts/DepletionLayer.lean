module

public import PhysicsMath.CondensedMatter.Semiconductors.Junctions.Depletion

/-!
# The depletion layer of a metal on a semiconductor

Next to the metal the n-type semiconductor is emptied of its electrons up to the depth `w`: the
charge of the donors, `eN_d`, remains, and Poisson's equation reads `-εφ'' = eN_d` for
`0 < x < w`. The field vanishes where the neutral bulk begins, and the potential rises by
`V = V_bi - V_a` across the layer (`V_a` the forward voltage). Then

`w = √(2εV/(eN_d))`, `φ'(0)² = 2eN_dV/ε`, `1/C² = 2(V_bi - V_a)/(eεN_d)`,

where `C = ε/w` is the capacitance per area. The straight line `1/C²` against `V_a` gives the
doping from its slope and `V_bi`, hence the barrier, from its zero. It is the limit `N_a → ∞` of
the p–n junction of `Junctions/Depletion.lean`.

## Physical assumptions
- Poisson's equation in one dimension.
- The depletion approximation: no mobile carriers inside the layer, neutrality outside, all donors
  ionized; no interface charges: inputs.

## Main definitions
- `IsContactDepletion`, `contactWidth`

## Main results
- `IsContactDepletion.width_eq`, `IsContactDepletion.field_sq`, `exists_isContactDepletion`
- `hasDerivAt_contactCharge`: `C = ε/w`
- `inverse_contactCapacitance_sq`, `doping_and_barrier_of_capacitance`
- `tendsto_depletionWidth_contactWidth`

## References
- W. Schottky, *Zur Halbleitertheorie der Sperrschicht- und Spitzengleichrichter*, Z. Phys.
  **113**, 367 (1939), doi 10.1007/BF01340116
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real Set Filter
open scoped Topology

/-- **The depletion layer of a contact**: potential `φ` and its derivative `φ'` on `[0, w]`. -/
structure IsContactDepletion (e ϵ Nd w V : ℝ) (φ φ' : ℝ → ℝ) : Prop where
  /-- The depth of the layer. -/
  width_nonneg : 0 ≤ w
  /-- `φ'` is the derivative of the potential. -/
  hasDeriv : ∀ x ∈ Icc 0 w, HasDerivWithinAt φ (φ' x) (Icc 0 w) x
  /-- Poisson's equation with the charge of the donors. -/
  poisson : ∀ x ∈ Icc 0 w, HasDerivWithinAt φ' (-(e * Nd / ϵ)) (Icc 0 w) x
  /-- No field in the neutral bulk. -/
  field_edge : φ' w = 0
  /-- The voltage across the layer. -/
  voltage : φ w - φ 0 = V

/-- The width `√(2εV/(eN_d))`. -/
noncomputable def contactWidth (e ϵ Nd V : ℝ) : ℝ := √(2 * ϵ * V / (e * Nd))

variable {e ϵ Nd w V : ℝ} {φ φ' : ℝ → ℝ}

/-- The field falls linearly. -/
theorem IsContactDepletion.field_eq (h : IsContactDepletion e ϵ Nd w V φ φ') {x : ℝ}
    (hx : x ∈ Icc 0 w) : φ' x = e * Nd / ϵ * (w - x) := by
  have d : ∀ y ∈ Icc 0 w,
      HasDerivWithinAt (fun y => φ' y + e * Nd / ϵ * y) 0 (Icc 0 w) y := fun y hy =>
    ((h.poisson y hy).add ((hasDerivWithinAt_id y _).const_mul (e * Nd / ϵ))).congr_deriv
      (by ring)
  have const := constant_of_has_deriv_right_zero (a := 0) (b := w)
    (fun y hy => (d y hy).continuousWithinAt)
    fun y hy => (d y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hy)
  have h1 := const x hx
  have h2 := const w (right_mem_Icc.2 h.width_nonneg)
  rw [h.field_edge, zero_add] at h2
  linear_combination h1 - h2

/-- `V = eN_d w²/(2ε)`. -/
theorem IsContactDepletion.voltage_eq (h : IsContactDepletion e ϵ Nd w V φ φ') :
    V = e * Nd / ϵ * w ^ 2 / 2 := by
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.width_nonneg (f := φ)
    (f' := fun x => e * Nd / ϵ * (w - x)) (fun x hx => (h.hasDeriv x hx).continuousWithinAt)
    (fun x hx => h.field_eq (Ioo_subset_Icc_self hx) ▸
      (h.hasDeriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x => x), sub_self, sub_zero, integral_id,
    h.voltage] at ftc
  linear_combination -ftc

/-- **The width of the layer** is `√(2εV/(eN_d))`. -/
theorem IsContactDepletion.width_eq (h : IsContactDepletion e ϵ Nd w V φ φ') (he : e ≠ 0)
    (hϵ : ϵ ≠ 0) (hN : Nd ≠ 0) : w = contactWidth e ϵ Nd V := by
  have s : 2 * ϵ * V / (e * Nd) = w ^ 2 := by
    rw [h.voltage_eq]
    field_simp
  rw [contactWidth, s, sqrt_sq h.width_nonneg]

/-- **The field at the interface**: `φ'(0)² = 2eN_dV/ε`. -/
theorem IsContactDepletion.field_sq (h : IsContactDepletion e ϵ Nd w V φ φ') :
    φ' 0 ^ 2 = 2 * e * Nd * V / ϵ := by
  rw [h.field_eq (left_mem_Icc.2 h.width_nonneg), h.voltage_eq]
  ring

/-- **The layer exists** for every voltage `V ≥ 0`. -/
theorem exists_isContactDepletion (he : 0 < e) (hϵ : 0 < ϵ) (hN : 0 < Nd) (hV : 0 ≤ V) :
    ∃ φ φ', IsContactDepletion e ϵ Nd (contactWidth e ϵ Nd V) V φ φ' := by
  set w := contactWidth e ϵ Nd V with hw
  set c := e * Nd / ϵ with hc
  refine ⟨fun x => c * (w * x - x ^ 2 / 2), fun x => c * (w - x),
    ⟨sqrt_nonneg _, fun x _ => ?_, fun x _ => ?_, ?_, ?_⟩⟩
  · refine ((((hasDerivAt_id x).const_mul w).sub
      ((hasDerivAt_pow 2 x).div_const 2)).const_mul c).hasDerivWithinAt.congr_deriv ?_
    push_cast
    ring
  · exact (((hasDerivAt_id x).const_sub w).const_mul c).hasDerivWithinAt.congr_deriv (by
      rw [hc]
      ring)
  · rw [sub_self, mul_zero]
  · have w2 : w ^ 2 = 2 * ϵ * V / (e * Nd) := sq_sqrt (by positivity)
    rw [show c * (w * w - w ^ 2 / 2) - c * (w * 0 - 0 ^ 2 / 2) = c * w ^ 2 / 2 by ring, w2, hc]
    field_simp

/-- **The capacitance per area is `ε/w`**: the charge `eN_d w` grows by `ε/w` per volt. -/
theorem hasDerivAt_contactCharge (he : 0 < e) (hϵ : 0 < ϵ) (hN : 0 < Nd) (hV : 0 < V) :
    HasDerivAt (fun V => e * Nd * contactWidth e ϵ Nd V) (ϵ / contactWidth e ϵ Nd V) V := by
  set k := 2 * ϵ / (e * Nd) with hk
  have k0 : 0 < k := by positivity
  have width : ∀ V, contactWidth e ϵ Nd V = √(k * V) := fun V => by
    rw [contactWidth, hk, div_mul_eq_mul_div]
  simp only [width]
  have pos : 0 < k * V := mul_pos k0 hV
  refine ((((hasDerivAt_id V).const_mul k).sqrt pos.ne').const_mul (e * Nd)).congr_deriv ?_
  have s := (sqrt_pos.2 pos).ne'
  have s2 := sq_sqrt pos.le
  have kN : e * Nd * k = 2 * ϵ := by
    rw [hk]
    field_simp
  simp only [id_eq, mul_one]
  field_simp
  linear_combination kN

/-- **`1/C²` is linear in the voltage**: `1/C² = 2(V_bi - V_a)/(eεN_d)`. -/
theorem inverse_contactCapacitance_sq (he : 0 < e) (hϵ : 0 < ϵ) (hN : 0 < Nd) {Vbi Va : ℝ}
    (hV : Va ≤ Vbi) :
    (ϵ / contactWidth e ϵ Nd (Vbi - Va))⁻¹ ^ 2 = 2 * (Vbi - Va) / (e * ϵ * Nd) := by
  have h0 : 0 ≤ 2 * ϵ * (Vbi - Va) / (e * Nd) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hV)) (by positivity)
  rw [inv_div, div_pow, contactWidth, sq_sqrt h0]
  field_simp

/-- **Doping and barrier are read off**: two contacts whose `1/C²` agree at two different
voltages have the same doping and the same built-in voltage. -/
theorem doping_and_barrier_of_capacitance {Nd' Vbi Vbi' V1 V2 : ℝ} (he : e ≠ 0) (hϵ : ϵ ≠ 0)
    (hN : Nd ≠ 0) (hN' : Nd' ≠ 0) (hV : V1 ≠ V2)
    (h1 : 2 * (Vbi - V1) / (e * ϵ * Nd) = 2 * (Vbi' - V1) / (e * ϵ * Nd'))
    (h2 : 2 * (Vbi - V2) / (e * ϵ * Nd) = 2 * (Vbi' - V2) / (e * ϵ * Nd')) :
    Nd = Nd' ∧ Vbi = Vbi' := by
  field_simp at h1 h2
  have N : Nd = Nd' := by
    have : (Nd - Nd') * (V1 - V2) = 0 := by linear_combination h1 - h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hV))
  subst N
  exact ⟨rfl, sub_left_inj.1 (mul_right_cancel₀ hN (h1.trans (mul_comm _ _)))⟩

/-- **The one-sided junction**: for `N_a → ∞` the width of the layer of a p–n junction tends to
that of the contact. -/
theorem tendsto_depletionWidth_contactWidth (he : e ≠ 0) (hN : Nd ≠ 0) (ϵ V : ℝ) :
    Tendsto (fun Na => depletionWidth e ϵ Na Nd V) atTop (𝓝 (contactWidth e ϵ Nd V)) := by
  have lim : Tendsto (fun Na : ℝ => 2 * ϵ * V / (e * Nd) * (1 + Nd / Na)) atTop
      (𝓝 (2 * ϵ * V / (e * Nd) * (1 + 0))) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).const_add 1).const_mul _
  rw [add_zero, mul_one] at lim
  refine lim.sqrt.congr' ((eventually_gt_atTop 0).mono fun Na hNa => ?_)
  have := hNa.ne'
  dsimp only
  rw [depletionWidth]
  congr 1
  field_simp

end PhysicsMath.CondensedMatter.Semiconductors
