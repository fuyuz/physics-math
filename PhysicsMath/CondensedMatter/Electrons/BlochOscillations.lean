module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.CondensedMatter.Electrons.TightBinding

/-!
# Bloch oscillations

In the semiclassical description an electron of one band `E(k)` in a homogeneous electric field has
a wave number and a position that obey `ħ k' = -F` and `x' = E'(k)/ħ`, where `F = e𝓔` is the
strength of the force. In a crystal the band is periodic in `k`, so the electron does not move on
to infinity: it oscillates, with the period `2πħ/(Fa)`, between bounds given by the width of the
band.

## Physical assumptions
The **semiclassical equations of motion** are an input that describes the model. They are not
derived from the Schrödinger equation here.

## Not covered
Transitions between bands, wave packets. For the current with scattering see
`ElectronTransport/NarrowBand.lean`.

## Main definitions
- `IsSemiclassicalMotion ħ F band k x`

## Main results
- `IsSemiclassicalMotion.wavenumber_eq`, `position_eq`: the motion is determined by the band
- `IsSemiclassicalMotion.periodic_position`: **Bloch oscillations**
- `IsSemiclassicalMotion.abs_position_sub_le`: the motion is bounded
- `exists_isSemiclassicalMotion`: such motions exist

## References
- F. Bloch, *Über die Quantenmechanik der Elektronen in Kristallgittern*, Z. Phys. **52**, 555
  (1929)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 12
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open scoped Real

/-- The semiclassical equations of motion `ħ k' = -F`, `x' = E'(k)/ħ` of an electron of the band
`E` under a constant force of strength `F` in the negative direction. -/
structure IsSemiclassicalMotion (ħ F : ℝ) (band : ℝ → ℝ) (k x : ℝ → ℝ) : Prop where
  /-- The force changes the wave number. -/
  hasDerivAt_wavenumber : ∀ t, HasDerivAt k (-F / ħ) t
  /-- The electron moves with the group velocity. -/
  hasDerivAt_position : ∀ t, HasDerivAt x (groupVelocity ħ band (k t)) t

variable {ħ F : ℝ} {band k x : ℝ → ℝ}

private theorem eq_of_hasDerivAt_eq {f g f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hg : ∀ t, HasDerivAt g (f' t) t) (h0 : f 0 = g 0) (t : ℝ) : f t = g t := by
  have h : ∀ s, HasDerivAt (fun u => f u - g u) 0 s := fun s =>
    ((hf s).sub (hg s)).congr_deriv (sub_self _)
  have := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  rwa [h0, sub_self, sub_eq_zero] at this

/-- The wave number changes uniformly. -/
theorem IsSemiclassicalMotion.wavenumber_eq (h : IsSemiclassicalMotion ħ F band k x) (t : ℝ) :
    k t = k 0 - F / ħ * t := by
  refine eq_of_hasDerivAt_eq (g := fun t => k 0 - F / ħ * t) h.hasDerivAt_wavenumber
    (fun s => ?_) (by simp) t
  exact (((hasDerivAt_id s).const_mul (F / ħ)).const_sub (k 0)).congr_deriv (by ring)

/-- **Conservation of energy** `E(k) + F x` gives the position. -/
theorem IsSemiclassicalMotion.position_eq (h : IsSemiclassicalMotion ħ F band k x)
    (hF : F ≠ 0) (hb : Differentiable ℝ band) (t : ℝ) :
    x t = x 0 + (band (k 0) - band (k t)) / F := by
  refine eq_of_hasDerivAt_eq (g := fun t => x 0 + (band (k 0) - band (k t)) / F)
    h.hasDerivAt_position (fun s => ?_) (by simp) t
  have hc := (hb (k s)).hasDerivAt.comp s (h.hasDerivAt_wavenumber s)
  refine (((hc.const_sub (band (k 0))).div_const F).const_add (x 0)).congr_deriv ?_
  rw [groupVelocity]
  field_simp

/-- **Bloch oscillations**: in a band of period `2π/a` the position is periodic in time with the
period `2πħ/(Fa)`. -/
theorem IsSemiclassicalMotion.periodic_position (h : IsSemiclassicalMotion ħ F band k x)
    (hF : F ≠ 0) (hb : Differentiable ℝ band) {a : ℝ}
    (hper : Function.Periodic band (2 * π / a)) :
    Function.Periodic x (2 * π * ħ / (F * a)) := by
  intro t
  -- for `ħ = 0` or `a = 0` the expression for the period is zero
  rcases eq_or_ne ħ 0 with rfl | hħ
  · simp
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have shift : k (t + 2 * π * ħ / (F * a)) = k t - 2 * π / a := by
    rw [h.wavenumber_eq, h.wavenumber_eq t]
    field_simp
    ring
  rw [h.position_eq hF hb, h.position_eq hF hb t, shift, hper.sub_eq]

/-- **The motion is bounded**: the electron never moves farther than the width of the band divided
by the force. -/
theorem IsSemiclassicalMotion.abs_position_sub_le (h : IsSemiclassicalMotion ħ F band k x)
    (hF : F ≠ 0) (hb : Differentiable ℝ band) {lo hi : ℝ} (hw : ∀ q, band q ∈ Set.Icc lo hi)
    (t : ℝ) : |x t - x 0| ≤ (hi - lo) / |F| := by
  rw [h.position_eq hF hb t, add_sub_cancel_left, abs_div]
  gcongr
  exact abs_sub_le_iff.2 ⟨sub_le_sub (hw _).2 (hw _).1, sub_le_sub (hw _).2 (hw _).1⟩

/-- The motion with the initial wave number `k₀` and position `x₀`. -/
theorem exists_isSemiclassicalMotion (hF : F ≠ 0) (hb : Differentiable ℝ band)
    (k₀ x₀ : ℝ) : ∃ k x : ℝ → ℝ, IsSemiclassicalMotion ħ F band k x ∧ k 0 = k₀ ∧ x 0 = x₀ := by
  have hk : ∀ t, HasDerivAt (fun t => k₀ - F / ħ * t) (-F / ħ) t := fun t =>
    (((hasDerivAt_id t).const_mul (F / ħ)).const_sub k₀).congr_deriv (by ring)
  refine ⟨fun t => k₀ - F / ħ * t, fun t => x₀ + (band k₀ - band (k₀ - F / ħ * t)) / F,
    ⟨hk, fun t => ?_⟩, by simp, by simp⟩
  have hc := (hb (k₀ - F / ħ * t)).hasDerivAt.comp t (hk t)
  refine (((hc.const_sub (band k₀)).div_const F).const_add x₀).congr_deriv ?_
  rw [groupVelocity]
  field_simp

/-- In the tight-binding chain the electron stays within `4|t|/F` of its initial position. -/
theorem IsSemiclassicalMotion.abs_position_sub_le_chain {t a : ℝ}
    (h : IsSemiclassicalMotion ħ F (chainBand t a) k x) (hF : F ≠ 0) (s : ℝ) :
    |x s - x 0| ≤ 4 * |t| / |F| := by
  have hw : ∀ q, chainBand t a q ∈ Set.Icc (-(2 * |t|)) (2 * |t|) := by
    intro q
    refine abs_le.1 ?_
    rw [chainBand, abs_mul, abs_neg, abs_mul, abs_two]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  refine (h.abs_position_sub_le hF (fun q => (hasDerivAt_chainBand t a q).differentiableAt)
    hw s).trans_eq ?_
  ring

end PhysicsMath.CondensedMatter.Electrons
