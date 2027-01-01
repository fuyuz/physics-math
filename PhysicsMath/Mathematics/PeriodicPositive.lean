module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The sign of a periodic solution of `G' = h - c G`

A periodic function whose derivative is not negative is constant. If `c` has a positive integral
over the period and `h ≥ 0` does not vanish everywhere, then every periodic solution of
`G' = h - c G` is positive. Pure analysis; no physical assumption is used.

## Main results
- `periodic_deriv_eq_zero`
- `periodic_pos_of_hasDerivAt`
-/

@[expose] public section

open Function Real Set

namespace PhysicsMath.Mathematics

variable {G : ℝ → ℝ} {ℓ : ℝ}

/-- A periodic function whose derivative is not negative has the derivative zero. -/
theorem periodic_deriv_eq_zero {G' : ℝ → ℝ} (hℓ : 0 < ℓ) (hG : ∀ x, HasDerivAt G (G' x) x)
    (hper : Periodic G ℓ) (h : ∀ x, 0 ≤ G' x) (x : ℝ) : G' x = 0 := by
  have hm : Monotone G := monotone_of_hasDerivAt_nonneg hG h
  have hc : G = fun _ => G 0 := funext fun y => by
    obtain ⟨z, hz, hyz⟩ := hper.exists_mem_Ico hℓ y 0
    rw [hyz]
    exact le_antisymm ((hm hz.2.le).trans_eq (hper 0)) (hm hz.1)
  exact (hG x).unique (hc ▸ hasDerivAt_const x (G 0))

/-- **Every periodic solution of `G' = h - c G` is positive** if `∫ c > 0` and `h ≥ 0` does not
vanish everywhere. -/
theorem periodic_pos_of_hasDerivAt {c h : ℝ → ℝ} (hℓ : 0 < ℓ) (hc : Continuous c)
    (hcper : Periodic c ℓ) (hc0 : 0 < ∫ x in 0..ℓ, c x)
    (hG : ∀ x, HasDerivAt G (h x - c x * G x) x) (hper : Periodic G ℓ) (hh : ∀ x, 0 ≤ h x)
    {x₀ : ℝ} (hx₀ : h x₀ ≠ 0) (x : ℝ) : 0 < G x := by
  have hd : ∀ x y, HasDerivAt (fun y => G y * exp (∫ s in x..y, c s))
      (h y * exp (∫ s in x..y, c s)) y := fun x y => by
    refine ((hG y).mul (hc.integral_hasStrictDerivAt x y).hasDerivAt.exp).congr_deriv ?_
    ring
  have hm : ∀ x, Monotone fun y => G y * exp (∫ s in x..y, c s) := fun x =>
    monotone_of_hasDerivAt_nonneg (hd x) fun y => mul_nonneg (hh y) (exp_pos _).le
  have hE : ∀ x, 1 < exp (∫ s in x..x + ℓ, c s) := fun x => by
    rw [hcper.intervalIntegral_add_eq x 0, zero_add]
    exact one_lt_exp_iff.2 hc0
  have h0 : ∀ x, 0 ≤ G x := fun x => by
    have h1 := hm x (by linarith : x ≤ x + ℓ)
    simp only [intervalIntegral.integral_same, exp_zero, mul_one, hper x] at h1
    nlinarith [hE x]
  refine (h0 x).lt_of_ne' fun hx => hx₀ ?_
  have hz : G = fun _ => 0 := funext fun y => by
    obtain ⟨z, hz, hyz⟩ := hper.exists_mem_Ico hℓ y x
    have h1 := hm x hz.2.le
    simp only [hper x, hx, zero_mul] at h1
    rw [hyz]
    exact le_antisymm (nonpos_of_mul_nonpos_left h1 (exp_pos _)) (h0 z)
  have h2 := (hG x₀).unique (hz ▸ hasDerivAt_const x₀ 0)
  rwa [hz, mul_zero, sub_zero] at h2

end PhysicsMath.Mathematics
