module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Matthiessen's rule

Two mechanisms of scattering with the rates `r₁(x) = 1/τ₁(x)` and `r₂(x) = 1/τ₂(x)`, which
depend on the state `x`, act together with the rate `r₁ + r₂`. If the conductivity is
`σ = ∫ τ dm` over a measure `m` of the states, with `τ` integrable (for a band `m` has the density
`2e² v² (-f₀')`, see `bandConductivity`), then the resistivity `ρ = 1/σ` satisfies

`ρ ≥ ρ₁ + ρ₂`,

with equality exactly if `τ₁/τ₂` is constant almost everywhere. Matthiessen's rule `ρ = ρ₁ + ρ₂`
is exact only then: the measured resistivity is never below the sum.

## Physical assumptions
The rates of independent mechanisms add; a relaxation time for every state, and the conductivity
`∫ τ dm`.

## Main results
- `matthiessen_le`: `ρ₁ + ρ₂ ≤ ρ`
- `matthiessen_eq_iff`

## References
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 16
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.CondensedMatter.ElectronTransport

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {r₁ r₂ : X → ℝ}

/-- The resistivity `1/∫ τ dm` for the scattering rate `r = 1/τ`. -/
noncomputable def resistivityOfRate (m : Measure X) (r : X → ℝ) : ℝ := (∫ x, (r x)⁻¹ ∂m)⁻¹

/-- The integral of `τ = τ₁τ₂/(τ₁ + τ₂)` falls short of the harmonic sum of the integrals by the
integral of a square. -/
private theorem gap (hm : m ≠ 0) (h1 : ∀ x, 0 < r₁ x) (h2 : ∀ x, 0 < r₂ x)
    (i1 : Integrable (fun x => (r₁ x)⁻¹) m) (i2 : Integrable (fun x => (r₂ x)⁻¹) m) :
    let S := ∫ x, (r₁ x)⁻¹ ∂m
    let U := ∫ x, (r₂ x)⁻¹ ∂m
    let D := fun x => (U * (r₁ x)⁻¹ - S * (r₂ x)⁻¹) ^ 2
      / ((S + U) ^ 2 * ((r₁ x)⁻¹ + (r₂ x)⁻¹))
    0 < S ∧ 0 < U ∧ 0 < ∫ x, (r₁ x + r₂ x)⁻¹ ∂m ∧ Integrable D m
      ∧ ∫ x, D x ∂m = S * U / (S + U) - ∫ x, (r₁ x + r₂ x)⁻¹ ∂m := by
  intro S U D
  have : NeZero m := ⟨hm⟩
  have pos : ∀ {r : X → ℝ}, (∀ x, 0 < r x) → Integrable (fun x => (r x)⁻¹) m →
      0 < ∫ x, (r x)⁻¹ ∂m := by
    intro r hr hi
    have supp : Function.support (fun x => (r x)⁻¹) = Set.univ :=
      Set.eq_univ_of_forall fun x => (inv_pos.2 (hr x)).ne'
    rw [integral_pos_iff_support_of_nonneg (fun x => (inv_pos.2 (hr x)).le) hi, supp]
    exact NeZero.pos _
  have S0 : 0 < S := pos h1 i1
  have U0 : 0 < U := pos h2 i2
  have i : Integrable (fun x => (r₁ x + r₂ x)⁻¹) m := by
    have meas : AEStronglyMeasurable (fun x => (r₁ x + r₂ x)⁻¹) m := by
      have a := i1.aemeasurable.inv
      have b := i2.aemeasurable.inv
      exact ((a.add b).inv.congr (ae_of_all _ fun x => by simp)).aestronglyMeasurable
    refine i1.mono' meas (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (inv_pos.2 (add_pos (h1 x) (h2 x))).le]
    exact inv_anti₀ (h1 x) (le_add_of_nonneg_right (h2 x).le)
  -- the pointwise identity
  set a := U / (S + U) with ha
  set b := S / (S + U) with hb
  have id : D = fun x => a ^ 2 * (r₁ x)⁻¹ + b ^ 2 * (r₂ x)⁻¹ - (r₁ x + r₂ x)⁻¹ := by
    funext x
    have := (h1 x).ne'
    have := (h2 x).ne'
    have := (add_pos (h1 x) (h2 x)).ne'
    have := (add_pos (h2 x) (h1 x)).ne'
    have := (add_pos S0 U0).ne'
    simp only [D, ha, hb]
    field_simp
    ring
  have ia := i1.const_mul (a ^ 2)
  have ib := i2.const_mul (b ^ 2)
  refine ⟨S0, U0, pos (fun x => add_pos (h1 x) (h2 x)) i, id ▸ (ia.add ib).sub i, ?_⟩
  rw [id, integral_sub, integral_add ia ib, integral_const_mul, integral_const_mul]
  · change a ^ 2 * S + b ^ 2 * U - _ = _
    have := (add_pos S0 U0).ne'
    congr 1
    rw [ha, hb]
    field_simp
    ring
  · exact ia.add ib
  · exact i

private theorem resistivity_sum {S U I : ℝ} (hS : 0 < S) (hU : 0 < U) (hI : 0 < I) :
    (S⁻¹ + U⁻¹ ≤ I⁻¹ ↔ I ≤ S * U / (S + U)) ∧ (I⁻¹ = S⁻¹ + U⁻¹ ↔ S * U / (S + U) - I = 0) := by
  have e : S⁻¹ + U⁻¹ = (S * U / (S + U))⁻¹ := by
    have := hS.ne'
    have := hU.ne'
    rw [inv_div]
    field_simp
    ring
  have h0 : 0 < S * U / (S + U) := div_pos (mul_pos hS hU) (add_pos hS hU)
  rw [e, inv_le_inv₀ h0 hI, inv_inj, sub_eq_zero, eq_comm]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Matthiessen's inequality**: with both mechanisms the resistivity is at least the sum of the
resistivities with one of them. -/
theorem matthiessen_le (h1 : ∀ x, 0 < r₁ x) (h2 : ∀ x, 0 < r₂ x)
    (i1 : Integrable (fun x => (r₁ x)⁻¹) m) (i2 : Integrable (fun x => (r₂ x)⁻¹) m) :
    resistivityOfRate m r₁ + resistivityOfRate m r₂
      ≤ resistivityOfRate m fun x => r₁ x + r₂ x := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [resistivityOfRate]
  obtain ⟨S0, U0, I0, -, val⟩ := gap hm h1 h2 i1 i2
  refine (resistivity_sum S0 U0 I0).1.2 (sub_nonneg.1 (val ▸ integral_nonneg fun x => ?_))
  have := (inv_pos.2 (h1 x)).le
  have := (inv_pos.2 (h2 x)).le
  positivity

/-- **Matthiessen's rule** `ρ = ρ₁ + ρ₂` holds exactly if the two relaxation times are
proportional almost everywhere. -/
theorem matthiessen_eq_iff (h1 : ∀ x, 0 < r₁ x) (h2 : ∀ x, 0 < r₂ x)
    (i1 : Integrable (fun x => (r₁ x)⁻¹) m) (i2 : Integrable (fun x => (r₂ x)⁻¹) m) :
    resistivityOfRate m (fun x => r₁ x + r₂ x)
        = resistivityOfRate m r₁ + resistivityOfRate m r₂
      ↔ ∃ c : ℝ, ∀ᵐ x ∂m, (r₁ x)⁻¹ = c * (r₂ x)⁻¹ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [resistivityOfRate]
  obtain ⟨S0, U0, I0, iD, val⟩ := gap hm h1 h2 i1 i2
  have D0 : ∀ x, 0 ≤ ((∫ x, (r₂ x)⁻¹ ∂m) * (r₁ x)⁻¹ - (∫ x, (r₁ x)⁻¹ ∂m) * (r₂ x)⁻¹) ^ 2
      / (((∫ x, (r₁ x)⁻¹ ∂m) + ∫ x, (r₂ x)⁻¹ ∂m) ^ 2 * ((r₁ x)⁻¹ + (r₂ x)⁻¹)) := by
    intro x
    have := (inv_pos.2 (h1 x)).le
    have := (inv_pos.2 (h2 x)).le
    positivity
  unfold resistivityOfRate
  rw [(resistivity_sum S0 U0 I0).2, ← val, integral_eq_zero_iff_of_nonneg D0 iD]
  have point : ∀ x, ((∫ x, (r₂ x)⁻¹ ∂m) * (r₁ x)⁻¹ - (∫ x, (r₁ x)⁻¹ ∂m) * (r₂ x)⁻¹) ^ 2
        / (((∫ x, (r₁ x)⁻¹ ∂m) + ∫ x, (r₂ x)⁻¹ ∂m) ^ 2 * ((r₁ x)⁻¹ + (r₂ x)⁻¹)) = 0
      ↔ (r₁ x)⁻¹ = (∫ x, (r₁ x)⁻¹ ∂m) / (∫ x, (r₂ x)⁻¹ ∂m) * (r₂ x)⁻¹ := by
    intro x
    have den : ((∫ x, (r₁ x)⁻¹ ∂m) + ∫ x, (r₂ x)⁻¹ ∂m) ^ 2 * ((r₁ x)⁻¹ + (r₂ x)⁻¹) ≠ 0 :=
      (mul_pos (pow_pos (add_pos S0 U0) 2) (add_pos (inv_pos.2 (h1 x)) (inv_pos.2 (h2 x)))).ne'
    rw [div_eq_zero_iff, or_iff_left den, sq_eq_zero_iff, sub_eq_zero, div_mul_eq_mul_div,
      eq_div_iff U0.ne', mul_comm (r₁ x)⁻¹]
  constructor
  · exact fun h => ⟨_, h.mono fun x hx => (point x).1 hx⟩
  · rintro ⟨c, hc⟩
    have hS : ∫ x, (r₁ x)⁻¹ ∂m = c * ∫ x, (r₂ x)⁻¹ ∂m := by
      rw [← integral_const_mul]
      exact integral_congr_ae hc
    have ratio : (∫ x, (r₁ x)⁻¹ ∂m) / (∫ x, (r₂ x)⁻¹ ∂m) = c := by
      rw [hS, mul_div_cancel_right₀ _ U0.ne']
    exact hc.mono fun x hx => (point x).2 (ratio.symm ▸ hx)

end PhysicsMath.CondensedMatter.ElectronTransport
