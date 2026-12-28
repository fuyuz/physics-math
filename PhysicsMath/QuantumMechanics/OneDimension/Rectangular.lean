module

public import PhysicsMath.Mathematics.ConstantCoefficient
public import PhysicsMath.QuantumMechanics.OneDimension.Scattering

/-!
# The rectangular barrier and the rectangular well

The potential is `V₀` on `[0, L]` and zero outside, `V₀` of either sign.

## Physical assumptions
Those of `Scattering.lean`.

## Main results
- `inv_transmission_rectangle_of_lt`: for `E < V₀` the particle passes, although a classical
  particle never does: `1/T = 1 + V₀² sinh²(κL)/(4E(V₀-E))`, `ħκ = √(2m(V₀-E))`
- `inv_transmission_rectangle_of_gt`: for `E > V₀`, `1/T = 1 + V₀² sin²(qL)/(4E(E-V₀))`,
  `ħq = √(2m(E-V₀))`; this includes the well `V₀ < 0`
- `inv_transmission_rectangle_of_eq`: for `E = V₀`, `1/T = 1 + mV₀L²/(2ħ²)`
- `transmission_rectangle_eq_one_iff`: for `V₀ ≠ 0` and `E > V₀`, the barrier is transparent
  exactly if `qL ∈ πℤ`

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §25
-/

@[expose] public section

open Set

namespace PhysicsMath.QuantumMechanics.OneDimension

open Mathematics Complex

/-- The potential `V₀` on `[0, L]`, zero outside, for a particle of mass `m`. -/
def rectangle (m : ℝ) (hm : 0 < m) (V₀ L : ℝ) (hL : 0 ≤ L) : Scatterer where
  mass := m
  mass_pos := hm
  left := 0
  right := L
  left_le_right := hL
  inner := fun _ => V₀
  continuous_inner := continuous_const

variable {m V₀ L ħ E : ℝ} (hm : 0 < m) (hL : 0 ≤ L)

/-- Inside `[0, L]`, `χ` agrees with the solution `η` of the equation with constant coefficient
that has the same data at `L`. -/
private theorem data_left {η ξ : ℝ → ℂ} {c : ℝ}
    (h : IsSecondOrderSolution (fun _ => c) η ξ) (hc : c = 2 * m / ħ ^ 2 * (V₀ - E))
    (h0 : η L = 1)
    (h1 : ξ L = I * (rectangle m hm V₀ L hL).wavenumber ħ E) :
    (rectangle m hm V₀ L hL).rightSolution ħ E 0 = η 0 ∧
      (rectangle m hm V₀ L hL).rightDeriv ħ E 0 = ξ 0 := by
  set S := rectangle m hm V₀ L hL with hS
  have e := IsSecondOrderSolution.eqOn_Icc (S.isState_rightSolution ħ E) h
    (S.isRegularCoefficient_coefficient ħ E) (a := 0) (b := L)
    (fun x hx => by
      have m' : x ∈ Icc S.left S.right := Ioo_subset_Icc_self hx
      rw [hc, waveCoefficient, Scatterer.potential, indicator_of_mem m']
      simp only [hS, rectangle])
    ((S.rightSolution_right ħ E).trans h0.symm) ((S.rightDeriv_right ħ E).trans h1.symm)
  exact ⟨e.1 ⟨le_rfl, hL⟩, e.2 ⟨le_rfl, hL⟩⟩

/-- `1/T` in terms of real and imaginary parts of the data of `χ` at the left end. -/
private theorem inv_transmission_eq {A B C D : ℝ} (_ : (rectangle m hm V₀ L hL).wavenumber ħ E ≠ 0)
    (h0 : (rectangle m hm V₀ L hL).rightSolution ħ E 0 = (A : ℂ) + (B : ℂ) * I)
    (h1 : (rectangle m hm V₀ L hL).rightDeriv ħ E 0 = (C : ℂ) + (D : ℂ) * I) :
    ((rectangle m hm V₀ L hL).transmission ħ E)⁻¹ = (2 + (A ^ 2 + B ^ 2)
      + (C ^ 2 + D ^ 2) / (rectangle m hm V₀ L hL).wavenumber ħ E ^ 2) / 4 := by
  have h0' : (rectangle m hm V₀ L hL).rightSolution ħ E (rectangle m hm V₀ L hL).left
      = (A : ℂ) + (B : ℂ) * I := h0
  have h1' : (rectangle m hm V₀ L hL).rightDeriv ħ E (rectangle m hm V₀ L hL).left
      = (C : ℂ) + (D : ℂ) * I := h1
  rw [Scatterer.transmission, inv_div, h0', h1', normSq_add_mul_I, normSq_add_mul_I]

variable (hħ : 0 < ħ) (hE : 0 < E)
include hħ hE

/-- **Tunnelling through a rectangular barrier**: for `E < V₀`,
`1/T = 1 + V₀² sinh²(κL)/(4E(V₀-E))`. -/
theorem inv_transmission_rectangle_of_lt (hV : E < V₀) :
    ((rectangle m hm V₀ L hL).transmission ħ E)⁻¹
      = 1 + V₀ ^ 2 * Real.sinh (√(2 * m * (V₀ - E)) / ħ * L) ^ 2 / (4 * E * (V₀ - E)) := by
  set S := rectangle m hm V₀ L hL with hS
  have hk := S.wavenumber_pos hħ hE
  have hk2 : S.wavenumber ħ E ^ 2 = 2 * m * E / ħ ^ 2 := S.wavenumber_sq hE.le
  set k := S.wavenumber ħ E with hkd
  set κ := √(2 * m * (V₀ - E)) / ħ with hκd
  have hVE : 0 < V₀ - E := sub_pos.2 hV
  have hκ : 0 < κ := div_pos (Real.sqrt_pos.2 (by positivity)) hħ
  have hκ2 : κ ^ 2 = 2 * m * (V₀ - E) / ħ ^ 2 := by
    rw [hκd, div_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨d0, d1⟩ := data_left hm hL (isSecondOrderSolution_cosh L 1 (I * k) hκ.ne')
    (ħ := ħ) (E := E) (V₀ := V₀) (by rw [hκ2]; ring) (by simp) (by simp [← hS, ← hkd])
  have e : κ * (0 - L) = -(κ * L) := by ring
  rw [inv_transmission_eq hm hL (A := Real.cosh (κ * L)) (B := -(k * Real.sinh (κ * L) / κ))
    (C := -(κ * Real.sinh (κ * L))) (D := k * Real.cosh (κ * L)) hk.ne'
    (by rw [d0, e, Real.cosh_neg, Real.sinh_neg]; push_cast; ring)
    (by rw [d1, e, Real.cosh_neg, Real.sinh_neg]; push_cast; ring), ← hS, ← hkd]
  have h1 : V₀ ^ 2 / (4 * E * (V₀ - E)) = (κ ^ 2 + k ^ 2) ^ 2 / (4 * κ ^ 2 * k ^ 2) := by
    rw [hκ2, hk2]
    field_simp
    ring
  rw [mul_div_right_comm (V₀ ^ 2), h1]
  have := hk.ne'
  field_simp
  rw [Real.cosh_sq]
  ring

/-- **Above the barrier** (or across a well): for `E > V₀`,
`1/T = 1 + V₀² sin²(qL)/(4E(E-V₀))`. -/
theorem inv_transmission_rectangle_of_gt (hV : V₀ < E) :
    ((rectangle m hm V₀ L hL).transmission ħ E)⁻¹
      = 1 + V₀ ^ 2 * Real.sin (√(2 * m * (E - V₀)) / ħ * L) ^ 2 / (4 * E * (E - V₀)) := by
  set S := rectangle m hm V₀ L hL with hS
  have hk := S.wavenumber_pos hħ hE
  have hk2 : S.wavenumber ħ E ^ 2 = 2 * m * E / ħ ^ 2 := S.wavenumber_sq hE.le
  set k := S.wavenumber ħ E with hkd
  set q := √(2 * m * (E - V₀)) / ħ with hqd
  have hVE : 0 < E - V₀ := sub_pos.2 hV
  have hq : 0 < q := div_pos (Real.sqrt_pos.2 (by positivity)) hħ
  have hq2 : q ^ 2 = 2 * m * (E - V₀) / ħ ^ 2 := by
    rw [hqd, div_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨d0, d1⟩ := data_left hm hL (isSecondOrderSolution_cos L 1 (I * k) hq.ne')
    (ħ := ħ) (E := E) (V₀ := V₀) (by rw [hq2]; ring) (by simp) (by simp [← hS, ← hkd])
  have e : q * (0 - L) = -(q * L) := by ring
  rw [inv_transmission_eq hm hL (A := Real.cos (q * L)) (B := -(k * Real.sin (q * L) / q))
    (C := q * Real.sin (q * L)) (D := k * Real.cos (q * L)) hk.ne'
    (by rw [d0, e, Real.cos_neg, Real.sin_neg]; push_cast; ring)
    (by rw [d1, e, Real.cos_neg, Real.sin_neg]; push_cast; ring), ← hS, ← hkd]
  have h1 : V₀ ^ 2 / (4 * E * (E - V₀)) = (k ^ 2 - q ^ 2) ^ 2 / (4 * q ^ 2 * k ^ 2) := by
    rw [hq2, hk2]
    field_simp
    ring
  rw [mul_div_right_comm (V₀ ^ 2), h1]
  have := hk.ne'
  field_simp
  rw [Real.cos_sq']
  ring

/-- At the top of the barrier, `E = V₀`: `1/T = 1 + mV₀L²/(2ħ²)`. -/
theorem inv_transmission_rectangle_of_eq (hV : V₀ = E) :
    ((rectangle m hm V₀ L hL).transmission ħ E)⁻¹ = 1 + m * V₀ * L ^ 2 / (2 * ħ ^ 2) := by
  set S := rectangle m hm V₀ L hL with hS
  have hk := S.wavenumber_pos hħ hE
  have hk2 : S.wavenumber ħ E ^ 2 = 2 * m * E / ħ ^ 2 := S.wavenumber_sq hE.le
  set k := S.wavenumber ħ E with hkd
  obtain ⟨d0, d1⟩ := data_left hm hL (isSecondOrderSolution_affine L 1 (I * k))
    (ħ := ħ) (E := E) (V₀ := V₀) (by rw [hV, sub_self, mul_zero]) (by simp)
    (by simp [← hS, ← hkd])
  rw [inv_transmission_eq hm hL (A := 1) (B := -(k * L)) (C := 0) (D := k) hk.ne'
    (by rw [d0]; push_cast; ring) (by rw [d1]; push_cast; ring), ← hS, ← hkd]
  have := hk.ne'
  have h1 : m * V₀ * L ^ 2 / (2 * ħ ^ 2) = k ^ 2 * L ^ 2 / 4 := by
    rw [hk2, hV]
    field_simp
    ring
  rw [h1]
  field_simp
  ring

/-- **Transparency**: for `E > V₀ ≠ 0` the transmission is complete exactly if `qL` is a
multiple of `π`. -/
theorem transmission_rectangle_eq_one_iff (hV : V₀ < E) (h0 : V₀ ≠ 0) :
    (rectangle m hm V₀ L hL).transmission ħ E = 1
      ↔ ∃ n : ℤ, (n : ℝ) * Real.pi = √(2 * m * (E - V₀)) / ħ * L := by
  have hVE : 0 < E - V₀ := sub_pos.2 hV
  have hc : V₀ ^ 2 / (4 * E * (E - V₀)) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 h0) (by positivity)
  rw [← inv_eq_one, inv_transmission_rectangle_of_gt hm hL hħ hE hV, add_eq_left,
    mul_div_right_comm, mul_eq_zero, or_iff_right hc, sq_eq_zero_iff, Real.sin_eq_zero_iff]

end PhysicsMath.QuantumMechanics.OneDimension
