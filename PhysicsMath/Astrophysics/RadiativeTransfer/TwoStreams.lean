module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt

/-!
# Two streams: how much light a scattering layer lets through

Schuster replaces the directions by two, `μ = ±1/√3`, with the intensities `I_u` (towards the side
`τ = 0`) and `I_d`. For a layer of optical thickness `t` that only scatters, lit from the side
`τ = t` with `I₀`, the fraction `1/(1 + (√3/2) t)` comes through. It falls like `1/t`, not like the
`e^{-t}` of a layer that absorbs.

## Physical assumptions
- Two streams and isotropic scattering, `S = J = (I_u + I_d)/2`, are inputs that describe the
  system.

## Main definitions
- `IsTwoStream t Iu Id`

## Main results
- `IsTwoStream.transmission`, `exists_isTwoStream`

## References
- A. Schuster, *Radiation Through a Foggy Atmosphere*, Astrophys. J. 21, 1 (1905)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Astrophysics.RadiativeTransfer

/-- The equations of transfer of the two streams `μ = ±1/√3` with `S = (I_u + I_d)/2` in the layer
`0 ≤ τ ≤ t`. -/
structure IsTwoStream (t : ℝ) (Iu Id : ℝ → ℝ) : Prop where
  up : ∀ τ ∈ Icc 0 t, HasDerivAt Iu (√3 * (Iu τ - (Iu τ + Id τ) / 2)) τ
  down : ∀ τ ∈ Icc 0 t, HasDerivAt Id (-(√3 * (Id τ - (Iu τ + Id τ) / 2))) τ

variable {t I₀ : ℝ} {Iu Id : ℝ → ℝ}

/-- **The transmitted fraction** is `1/(1 + (√3/2) t)`: with no light on the side `τ = 0` and `I₀`
on the side `τ = t`, the intensity that leaves at `τ = 0` is `I₀/(1 + (√3/2) t)`. -/
theorem IsTwoStream.transmission (h : IsTwoStream t Iu Id) (ht : 0 ≤ t) (h0 : Id 0 = 0)
    (h1 : Iu t = I₀) : Iu 0 = I₀ / (1 + √3 / 2 * t) := by
  have hz : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hD : ∀ x ∈ Icc 0 t, Iu x - Id x = Iu 0 := by
    intro x hx
    have := constant_of_has_deriv_right_zero (a := 0) (b := t) (f := fun x => Iu x - Id x)
      (fun y hy => ((h.up y hy).sub (h.down y hy)).continuousAt.continuousWithinAt)
      (fun y hy => (((h.up y (Ico_subset_Icc_self hy)).sub
        (h.down y (Ico_subset_Icc_self hy))).congr_deriv (by ring)).hasDerivWithinAt) x hx
    simpa [h0] using this
  have hL : ∀ x ∈ Icc 0 t, Iu x - √3 / 2 * Iu 0 * x = Iu 0 := by
    intro x hx
    have hd : ∀ y ∈ Icc 0 t, HasDerivAt (fun y => Iu y - √3 / 2 * Iu 0 * y) 0 y := fun y hy => by
      refine ((h.up y hy).sub ((hasDerivAt_id y).const_mul (√3 / 2 * Iu 0))).congr_deriv ?_
      rw [← hD y hy]
      ring
    have := constant_of_has_deriv_right_zero (a := 0) (b := t)
      (f := fun y => Iu y - √3 / 2 * Iu 0 * y)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (Ico_subset_Icc_self hy)).hasDerivWithinAt) x hx
    simpa using this
  have h2 := hL t ⟨ht, le_rfl⟩
  have h3 : 0 < 1 + √3 / 2 * t := by positivity
  rw [eq_div_iff h3.ne', ← h1]
  linear_combination -h2

/-- The two streams that belong to these boundary values. -/
theorem exists_isTwoStream (ht : 0 ≤ t) (I₀ : ℝ) :
    ∃ Iu Id : ℝ → ℝ, IsTwoStream t Iu Id ∧ Id 0 = 0 ∧ Iu t = I₀ := by
  set D := I₀ / (1 + √3 / 2 * t) with hD
  have h3 : 0 < 1 + √3 / 2 * t := by positivity
  refine ⟨fun x => D + √3 / 2 * D * x, fun x => √3 / 2 * D * x, ⟨fun x _ => ?_, fun x _ => ?_⟩,
    mul_zero _, ?_⟩
  · refine (((hasDerivAt_id x).const_mul (√3 / 2 * D)).const_add D).congr_deriv ?_
    ring
  · refine ((hasDerivAt_id x).const_mul (√3 / 2 * D)).congr_deriv ?_
    ring
  · dsimp only
    rw [hD]
    field_simp

end PhysicsMath.Astrophysics.RadiativeTransfer
