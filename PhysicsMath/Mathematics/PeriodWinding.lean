module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.ContinuousLogarithm

/-!
# The winding number of a function with an arbitrary period

`ContinuousLogarithm.lean` defines the winding number of a loop with the period `2π`. Here it is
rescaled to a period `ℓ`. It is the integral of the logarithmic derivative, it changes its sign
under conjugation and under the reflection `x ↦ -x`, and a positive factor does not change it. Pure
mathematics; no physical assumption is used.

## Main definitions
- `periodWinding ℓ u`: the winding number of a function with the period `ℓ`

## Main results
- `integral_logDeriv_eq`: **`∫ u'/u = 2πi W`**
- `periodWinding_conj`, `periodWinding_comp_neg`, `periodWinding_div`
-/

@[expose] public section

open Complex Function

namespace PhysicsMath.Mathematics

/-- The winding number of a complex function with the period `ℓ` and without zeros around the
origin, in one period. -/
noncomputable def periodWinding (ℓ : ℝ) (u : ℝ → ℂ) : ℤ :=
  loopWinding fun s => u (s * (ℓ / (2 * Real.pi)))

theorem isLoop_period {ℓ : ℝ} {u : ℝ → ℂ} (hu : Continuous u) (hper : Periodic u ℓ)
    (h0 : ∀ x, u x ≠ 0) : IsLoop fun s => u (s * (ℓ / (2 * Real.pi))) :=
  ⟨hu.comp (by fun_prop), fun s => by
    have e : (s + 2 * Real.pi) * (ℓ / (2 * Real.pi)) = s * (ℓ / (2 * Real.pi)) + ℓ := by
      have := Real.pi_ne_zero
      field_simp
    simp only [e, hper _], fun _ => h0 _⟩

/-- **The logarithmic derivative computes the winding number**:
`∫ u'/u = 2πi W` over one period. -/
theorem integral_logDeriv_eq {ℓ : ℝ} {u z : ℝ → ℂ} (hz : Continuous z)
    (hu : ∀ x, HasDerivAt u (z x * u x) x) (hper : Periodic u ℓ) (h0 : ∀ x, u x ≠ 0) :
    ∫ x in 0..ℓ, z x = periodWinding ℓ u * (2 * Real.pi * I) := by
  have hL : ∀ x, HasDerivAt (fun x => ∫ y in 0..x, z y) (z x) x := fun x =>
    (hz.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hLc : Continuous fun x => ∫ y in 0..x, z y :=
    continuous_iff_continuousAt.2 fun x => (hL x).continuousAt
  have hd : ∀ x, HasDerivAt (fun x => u x * exp (-∫ y in 0..x, z y)) 0 x := fun x => by
    refine ((hu x).mul (hL x).neg.cexp).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hexp : ∀ x, exp (log (u 0) + ∫ y in 0..x, z y) = u x := fun x => by
    have h1 := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) x 0
    simp only [intervalIntegral.integral_same, neg_zero, exp_zero, mul_one] at h1
    rw [exp_add, exp_log (h0 0), ← h1, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hc : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have h2 := (isLoop_period hc hper h0).apply_add_log
    (L := fun s => log (u 0) + ∫ y in 0..s * (ℓ / (2 * Real.pi)), z y)
    (continuous_const.add (hLc.comp (by fun_prop))) (fun s => hexp _) 0
  have e : (0 + 2 * Real.pi) * (ℓ / (2 * Real.pi)) = ℓ := by
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [e, zero_mul, intervalIntegral.integral_same, add_zero] at h2
  exact add_left_cancel h2

variable {ℓ : ℝ} {u : ℝ → ℂ}

theorem periodWinding_conj (hu : Continuous u) (hper : Periodic u ℓ) (h0 : ∀ x, u x ≠ 0) :
    periodWinding ℓ (fun x => starRingEnd ℂ (u x)) = -periodWinding ℓ u :=
  loopWinding_conj (isLoop_period hu hper h0)

theorem periodWinding_comp_neg (hu : Continuous u) (hper : Periodic u ℓ) (h0 : ∀ x, u x ≠ 0) :
    periodWinding ℓ (fun x => u (-x)) = -periodWinding ℓ u := by
  rw [periodWinding, periodWinding, ← loopWinding_comp_neg (isLoop_period hu hper h0)]
  simp only [neg_mul]

/-- A positive factor does not change the winding number. -/
theorem periodWinding_div {P : ℝ → ℝ} (hu : Continuous u) (hper : Periodic u ℓ)
    (h0 : ∀ x, u x ≠ 0) (hP : Continuous P) (hPper : Periodic P ℓ) (hP0 : ∀ x, 0 < P x) :
    periodWinding ℓ (fun x => u x / P x) = periodWinding ℓ u := by
  have hP1 : ∀ x, ((P x : ℂ)⁻¹) ≠ 0 := fun x => inv_ne_zero (ofReal_ne_zero.2 (hP0 x).ne')
  have hl : IsLoop fun s => ((P (s * (ℓ / (2 * Real.pi))) : ℂ)⁻¹) :=
    isLoop_period (u := fun x => (P x : ℂ)⁻¹)
      ((continuous_ofReal.comp hP).inv₀ fun x => ofReal_ne_zero.2 (hP0 x).ne')
      (fun x => by simp only [hPper x]) hP1
  have hw : loopWinding (fun s => ((P (s * (ℓ / (2 * Real.pi))) : ℂ)⁻¹)) = 0 := by
    refine hl.loopWinding_eq (L := fun s => ((-Real.log (P (s * (ℓ / (2 * Real.pi)))) : ℝ) : ℂ))
      (continuous_ofReal.comp ((hP.comp (by fun_prop)).log fun s => (hP0 _).ne').neg)
      (fun s => by rw [← ofReal_exp, Real.exp_neg, Real.exp_log (hP0 _), ofReal_inv]) ?_
    have e : 2 * Real.pi * (ℓ / (2 * Real.pi)) = 0 + ℓ := by
      have := Real.pi_ne_zero
      field_simp
      ring
    rw [e, hPper 0, zero_mul, Int.cast_zero, zero_mul, add_zero]
  unfold periodWinding
  rw [funext fun s => div_eq_mul_inv (u (s * (ℓ / (2 * Real.pi)))) _,
    loopWinding_mul (isLoop_period hu hper h0) hl, hw, add_zero]

theorem periodic_comp_neg {α : Type*} {f : ℝ → α} (hf : Periodic f ℓ) :
    Periodic (fun x => f (-x)) ℓ := fun x => by
  simp only [neg_add, ← sub_eq_add_neg, hf.sub_eq]

/-- The reflection does not change the integral over a period. -/
theorem integral_period_comp_neg {f : ℝ → ℝ} (hf : Periodic f ℓ) :
    ∫ x in 0..ℓ, f (-x) = ∫ x in 0..ℓ, f x := by
  have h := hf.intervalIntegral_add_eq (-ℓ) 0
  rw [neg_add_cancel, zero_add] at h
  rw [intervalIntegral.integral_comp_neg, neg_zero, h]

end PhysicsMath.Mathematics
