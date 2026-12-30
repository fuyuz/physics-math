module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PhysicsMath.SoftMatter.PolymerDynamics.Reptation

/-!
# Reptation: the dependence on the length of the chain

A chain of `N` links of the length `b` with the friction `ζ` each, in a tube of the width `a`,
has the diffusion constant `T/(Nζ)` along the tube of the length `N b²/a`. The disengagement time
is `ζ N³ b⁴/(π² T a²)`, the viscosity `G₀ ∫₀^∞ ψ(t) dt = (π²/12) G₀ τ_d` is proportional to
`N³`, and the diffusion constant of the chain in space is proportional to `N^{-2}`. The chain of
Rouse, without the tube, has viscosity proportional to `N` (`RouseViscosity.lean`) and diffusion
constant proportional to `N^{-1}` (`RouseMotion.lean`).

## Physical assumptions
The assumptions of `Reptation.lean`, and further:
- the length of the tube is `N b²/a` and the diffusion constant along it is that of the chain of
  Rouse, `T/(Nζ)` (**inputs**);
- the stress relaxes like the surviving part of the tube, `G(t) = G₀ ψ(t)` (an input);
- **the diffusion constant in space** is estimated as the square of the size `N b²` of the coil
  divided by `τ_d` (a scaling argument that fixes it only up to a number).

## Main definitions
- `reptationTime`, `reptationViscosity`, `reptationDiffusivity`

## Main results
- `reptationTime_eq`: `τ_d = ζ N³ b⁴/(π² T a²)`
- `integral_tubeSurvival`: `∫₀^∞ ψ = π² τ_d/12`
- `reptationViscosity_eq`: proportional to `N³`
- `reptationDiffusivity_eq`: proportional to `N^{-2}`

## References
- P. G. de Gennes, *Reptation of a Polymer Chain in the Presence of Fixed Obstacles*, J. Chem.
  Phys. **55**, 572 (1971)
- M. Doi, S. F. Edwards, *The Theory of Polymer Dynamics* (Oxford, 1986)
-/

@[expose] public section

open MeasureTheory Set Real

namespace PhysicsMath.SoftMatter.PolymerDynamics

variable {N b a T ζ τ : ℝ}

/-- `∑_{p odd} p^{-4} = π⁴/96`. -/
theorem hasSum_inv_pow_four_odd :
    HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 4) (π ^ 4 / 96) := by
  have h := hasSum_zeta_four
  have he : HasSum (fun k : ℕ => 1 / (((2 * k : ℕ)) : ℝ) ^ 4) (π ^ 4 / 1440) := by
    have h1 := h.mul_left (1 / 16)
    rw [show 1 / 16 * (π ^ 4 / 90) = π ^ 4 / 1440 by ring] at h1
    refine h1.congr_fun fun k => ?_
    push_cast
    ring
  have hs : Summable fun k : ℕ => 1 / (((2 * k + 1 : ℕ)) : ℝ) ^ 4 :=
    h.summable.comp_injective (i := fun k => 2 * k + 1) fun a b hab => by
      simp only at hab
      omega
  have h2 := (he.even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 4) hs.hasSum).unique h
  have h3 : ∑' k : ℕ, 1 / (((2 * k + 1 : ℕ)) : ℝ) ^ 4 = π ^ 4 / 96 := by linarith
  have h4 := hs.hasSum
  rw [h3] at h4
  refine h4.congr_fun fun k => ?_
  push_cast
  ring

/-- **The integral of the surviving part of the tube** is `π² τ/12`. -/
theorem integral_tubeSurvival (hτ : 0 < τ) :
    ∫ t in Ioi 0, tubeSurvival τ t = π ^ 2 * τ / 12 := by
  set F : ℕ → ℝ → ℝ := fun k t =>
    8 / (π ^ 2 * (2 * k + 1) ^ 2) * exp (-((2 * k + 1) ^ 2 / τ) * t) with hF
  have hp : ∀ k : ℕ, 0 < (2 * (k : ℝ) + 1) ^ 2 / τ := fun k => by positivity
  have hint : ∀ k, IntegrableOn (F k) (Ioi 0) := fun k =>
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (hp k)) 0).const_mul _
  have hval : ∀ k, ∫ t in Ioi 0, F k t = 8 * τ / π ^ 2 * (1 / (2 * (k : ℝ) + 1) ^ 4) := by
    intro k
    simp only [hF]
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (hp k)), mul_zero, exp_zero]
    have := pi_ne_zero
    have := hτ.ne'
    have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hsum : HasSum (fun k => ∫ t in Ioi 0, F k t) (8 * τ / π ^ 2 * (π ^ 4 / 96)) := by
    simp only [hval]
    exact hasSum_inv_pow_four_odd.mul_left _
  have hnorm : ∀ k, ∫ t in Ioi 0, ‖F k t‖ = ∫ t in Ioi 0, F k t := fun k => by
    refine integral_congr_ae (ae_of_all _ fun t => Real.norm_of_nonneg ?_)
    exact mul_nonneg (by positivity) (exp_pos _).le
  have h := hasSum_integral_of_summable_integral_norm hint (by simpa only [hnorm] using
    hsum.summable)
  have heq : ∀ t, tubeSurvival τ t = ∑' k, F k t := fun t => by
    refine tsum_congr fun k => ?_
    simp only [hF]
    ring_nf
  simp only [heq]
  rw [h.unique hsum]
  have := pi_ne_zero
  field_simp
  ring

/-- **The disengagement time** of a chain of `N` links: the tube has the length `N b²/a`, the
chain diffuses along it with `T/(Nζ)`. -/
noncomputable def reptationTime (N b a T ζ : ℝ) : ℝ :=
  disengagementTime (T / (N * ζ)) (N * b ^ 2 / a)

/-- `τ_d = ζ N³ b⁴/(π² T a²)`. -/
theorem reptationTime_eq (N b a T ζ : ℝ) :
    reptationTime N b a T ζ = ζ * N ^ 3 * b ^ 4 / (π ^ 2 * T * a ^ 2) := by
  unfold reptationTime disengagementTime
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp
  field_simp

/-- **The viscosity of the tube model**, `G₀ ∫₀^∞ ψ(t) dt`. -/
noncomputable def reptationViscosity (G0 N b a T ζ : ℝ) : ℝ :=
  G0 * ∫ t in Ioi 0, tubeSurvival (reptationTime N b a T ζ) t

/-- **The viscosity grows like the third power of the length**,
`η = (π²/12) G₀ τ_d = G₀ ζ N³ b⁴/(12 T a²)`. -/
theorem reptationViscosity_eq (G0 : ℝ) (hN : 0 < N) (hb : 0 < b) (ha : 0 < a) (hT : 0 < T)
    (hζ : 0 < ζ) :
    reptationViscosity G0 N b a T ζ = G0 * ζ * N ^ 3 * b ^ 4 / (12 * T * a ^ 2) := by
  have h : 0 < reptationTime N b a T ζ := by
    rw [reptationTime_eq]
    positivity
  rw [reptationViscosity, integral_tubeSurvival h, reptationTime_eq]
  have := pi_ne_zero
  field_simp

/-- The estimate `N b²/τ_d` of the diffusion constant of the chain in space. -/
noncomputable def reptationDiffusivity (N b a T ζ : ℝ) : ℝ :=
  N * b ^ 2 / reptationTime N b a T ζ

/-- **The diffusion constant falls like the square of the length**,
`π² T a²/(ζ b² N²)`. -/
theorem reptationDiffusivity_eq (N a T ζ : ℝ) (hb : b ≠ 0) :
    reptationDiffusivity N b a T ζ = π ^ 2 * T * a ^ 2 / (ζ * b ^ 2 * N ^ 2) := by
  rw [reptationDiffusivity, reptationTime_eq, div_div_eq_mul_div]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp
  field_simp

end PhysicsMath.SoftMatter.PolymerDynamics
