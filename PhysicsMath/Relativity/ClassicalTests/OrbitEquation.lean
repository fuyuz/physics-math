module

public import PhysicsMath.Mathematics.InverseOnOpen
public import PhysicsMath.Relativity.ClassicalTests.Equatorial

/-!
# The equation of the orbit

Along an equatorial geodesic with `L ≠ 0` the angle `φ` is strictly monotone, so the orbit can be
described by `u = 1/r` as a function of `φ`. It satisfies

`u'² = E²/L² - (1 - r_s u)(η/L² + u²)`, `u'' + u = η r_s/(2 L²) + (3/2) r_s u²`,

with `η = 1` for bodies and `η = 0` for light. Without the last term this is Binet's equation of
Newtonian gravity, `u'' + u = G M/h²`, whose solutions are the conic sections.

## Physical assumptions
- Free fall follows geodesics (`General/Postulates.lean`); bodies have `g(u, u) = 1`, light
  `g(u, u) = 0`.

## Main results
- `IsEquatorialGeodesic.strictMonoOn_angle`, `IsEquatorialGeodesic.strictAntiOn_angle`
- `IsEquatorialGeodesic.exists_orbit`: the equation of the orbit

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §101
- R. M. Wald, *General Relativity*, §6.3
-/

@[expose] public section

open scoped Topology
open Filter Set Function PhysicsMath.Mathematics
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles

namespace PhysicsMath.Relativity.ClassicalTests

namespace IsEquatorialGeodesic

variable {rs η : ℝ} {hrs : 0 ≤ rs} {x : ℝ → Fin 4 → ℝ} {s : Set ℝ} {l₀ : ℝ}
  (h : IsEquatorialGeodesic rs hrs η x s)
include h

/-- With `L > 0` the angle increases strictly. -/
theorem strictMonoOn_angle (h₀ : l₀ ∈ s) (hL : 0 < angularMomentum x l₀) :
    StrictMonoOn (fun l => x l 3) s := by
  refine strictMonoOn_of_deriv_pos h.isPreconnected.ordConnected.convex
    (fun l hl => (h.hasDerivAt_angle hl h₀).continuousAt.continuousWithinAt) fun l hl => ?_
  rw [h.isOpen.interior_eq] at hl
  rw [(h.hasDerivAt_angle hl h₀).deriv]
  exact div_pos hL (pow_pos (h.radius_pos hl) 2)

/-- With `L < 0` the angle decreases strictly. -/
theorem strictAntiOn_angle (h₀ : l₀ ∈ s) (hL : angularMomentum x l₀ < 0) :
    StrictAntiOn (fun l => x l 3) s := by
  refine strictAntiOn_of_deriv_neg h.isPreconnected.ordConnected.convex
    (fun l hl => (h.hasDerivAt_angle hl h₀).continuousAt.continuousWithinAt) fun l hl => ?_
  rw [h.isOpen.interior_eq] at hl
  rw [(h.hasDerivAt_angle hl h₀).deriv]
  exact div_neg_of_neg_of_pos hL (pow_pos (h.radius_pos hl) 2)

/-- **The equation of the orbit**: for an equatorial geodesic with `L ≠ 0` there are a function
`u` of the angle and its derivative `u'` with `u(φ) = 1/r` along the geodesic,
`u'² = E²/L² - (1 - r_s u)(η/L² + u²)` and `u'' = η r_s/(2 L²) + (3/2) r_s u² - u`. -/
theorem exists_orbit (h₀ : l₀ ∈ s) (hL : angularMomentum x l₀ ≠ 0) :
    ∃ u u' : ℝ → ℝ, ∀ l ∈ s, u (x l 3) = (x l 1)⁻¹ ∧ HasDerivAt u (u' (x l 3)) (x l 3)
      ∧ u' (x l 3) ^ 2 = energy rs x l₀ ^ 2 / angularMomentum x l₀ ^ 2
          - (1 - rs * u (x l 3)) * (η / angularMomentum x l₀ ^ 2 + u (x l 3) ^ 2)
      ∧ HasDerivAt u' (η * rs / (2 * angularMomentum x l₀ ^ 2)
          + 3 / 2 * rs * u (x l 3) ^ 2 - u (x l 3)) (x l 3) := by
  set L := angularMomentum x l₀ with hLdef
  set φ : ℝ → ℝ := fun l => x l 3 with hφ
  have hdφ : ∀ l ∈ s, HasDerivAt φ (L / x l 1 ^ 2) l := fun l hl => h.hasDerivAt_angle hl h₀
  have hne : ∀ l ∈ s, L / x l 1 ^ 2 ≠ 0 := fun l hl =>
    div_ne_zero hL (pow_ne_zero 2 (h.radius_pos hl).ne')
  have hinj : InjOn φ s := by
    rcases lt_or_gt_of_ne hL with hL' | hL'
    · exact (h.strictAntiOn_angle h₀ hL').injOn
    · exact (h.strictMonoOn_angle h₀ hL').injOn
  set τ := invFunOn φ s with hτ
  have hτφ : ∀ l ∈ s, τ (φ l) = l := fun l hl => hinj.leftInvOn_invFunOn hl
  have hopen : IsOpen (φ '' s) :=
    isOpen_image_of_injOn h.isOpen
      (fun l hl => (hdφ l hl).continuousAt.continuousWithinAt) hinj
  have hdτ : ∀ l ∈ s, HasDerivAt τ (L / x l 1 ^ 2)⁻¹ (φ l) := fun l hl => by
    have h' := hasDerivAt_invFunOn h.isOpen hinj hdφ hne (mem_image_of_mem φ hl)
    rwa [← hτ, hτφ l hl] at h'
  set u : ℝ → ℝ := fun a => (x (τ a) 1)⁻¹ with hu
  set u' : ℝ → ℝ := fun a => -(deriv x (τ a) 1) / L with hu'
  refine ⟨u, u', fun l hl => ?_⟩
  have hr := (h.radius_pos hl).ne'
  have hul : u (φ l) = (x l 1)⁻¹ := by simp only [hu, hτφ l hl]
  have hu'l : u' (φ l) = -(deriv x l 1) / L := by simp only [hu', hτφ l hl]
  have hrad := h.radial hl h₀
  rw [← hLdef] at hrad
  refine ⟨hul, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun l => (x l 1)⁻¹) (-(deriv x l 1) / x l 1 ^ 2) (τ (φ l)) := by
      rw [hτφ l hl]
      exact (h.hasDerivAt_radius hl).fun_inv hr
    refine (h1.comp (φ l) (hdτ l hl)).congr_deriv ?_
    change _ = u' (φ l)
    rw [hu'l]
    field_simp
  · change u' (φ l) ^ 2 = _ - (1 - rs * u (φ l)) * (_ + u (φ l) ^ 2)
    rw [hu'l, hul, ← hrad]
    simp only [effectivePotential]
    field_simp
    ring
  · have h1 : HasDerivAt (fun l => -(deriv x l 1) / L)
        (-(radialAcceleration rs η L (x l 1)) / L) (τ (φ l)) := by
      rw [hτφ l hl]
      exact ((h.hasDerivAt_radialVelocity hl h₀).neg).div_const L
    refine (h1.comp (φ l) (hdτ l hl)).congr_deriv ?_
    change _ = _ + _ * u (φ l) ^ 2 - u (φ l)
    rw [hul, radialAcceleration]
    field_simp
    ring

end IsEquatorialGeodesic

end PhysicsMath.Relativity.ClassicalTests
