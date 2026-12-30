module

public import PhysicsMath.Relativity.BlackHoles.Geodesics

/-!
# Geodesics in the equatorial plane of a Schwarzschild black hole

The tools for all orbits that are not circular: a geodesic in the equatorial plane with its
conserved energy `E` and angular momentum `L`, the first and second order equations of its radius,
and the converse, that solutions of these equations are geodesics. Every geodesic can be turned
into the equatorial plane, `BlackHoles.equatorial`.

## Physical assumptions
- Free fall follows geodesics (`General/Postulates.lean`); bodies have `g_μν u^μ u^ν = η > 0` and
  light has `η = 0`.
- The metric is an input.

## Main definitions
- `IsEquatorialGeodesic rs hrs η x s`: `x` is a geodesic on the open interval `s`, in the plane
  `θ = π/2`, with `g(u, u) = η`
- `radialAcceleration`

## Main results
- `IsEquatorialGeodesic.of_initial`
- `IsEquatorialGeodesic.radial`, `IsEquatorialGeodesic.hasDerivAt_radialVelocity`
- `isEquatorialGeodesic_of_equations`: solutions of the equations of the orbit are geodesics

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §101
- R. M. Wald, *General Relativity*, §6.3
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles

namespace PhysicsMath.Relativity.ClassicalTests

variable {rs η E L k : ℝ} {hrs : 0 ≤ rs} {x : ℝ → Fin 4 → ℝ} {s : Set ℝ} {l l₀ l₁ l₂ : ℝ}

/-- A geodesic `x` on the open interval `s` of parameter values that moves in the equatorial plane
`θ = π/2`, with `g_μν u^μ u^ν = η`: `η = 1` for a body with proper time as parameter, `η = 0` for
light. -/
structure IsEquatorialGeodesic (rs : ℝ) (hrs : 0 ≤ rs) (η : ℝ) (x : ℝ → Fin 4 → ℝ)
    (s : Set ℝ) : Prop where
  /-- The parameter values form an open set. -/
  isOpen : IsOpen s
  /-- The parameter values form an interval. -/
  isPreconnected : IsPreconnected s
  /-- The worldline is a geodesic. -/
  geodesic : IsGeodesicOn (schwarzschildMetric rs hrs) x s
  /-- The worldline is in the equatorial plane. -/
  polar : ∀ l ∈ s, x l 2 = Real.pi / 2
  /-- The square of the velocity. -/
  normalization : ∀ l ∈ s,
    deriv x l ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l) *ᵥ deriv x l) = η

/-- A geodesic that starts tangentially to the equatorial plane is an equatorial geodesic. -/
theorem IsEquatorialGeodesic.of_initial (hx : IsGeodesicOn (schwarzschildMetric rs hrs) x s)
    (hs : IsOpen s) (hs' : IsPreconnected s) (h₀ : l₀ ∈ s) (hθ : x l₀ 2 = Real.pi / 2)
    (hθ' : deriv x l₀ 2 = 0)
    (hη : deriv x l₀ ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l₀) *ᵥ deriv x l₀) = η) :
    IsEquatorialGeodesic rs hrs η x s :=
  ⟨hs, hs', hx, fun _ hl => BlackHoles.equatorial hx hs hs' h₀ hθ hθ' hl,
    fun _ hl => (hx.metric_velocity_eq hs hs' hl h₀).trans hη⟩

/-- The **radial acceleration** `r'' = -r_s (η + L²/r²)/(2 r²) + (r - r_s) L²/r⁴`, minus half the
derivative of the effective potential. -/
noncomputable def radialAcceleration (rs η L r : ℝ) : ℝ :=
  -(rs * (η + L ^ 2 / r ^ 2)) / (2 * r ^ 2) + (r - rs) * L ^ 2 / r ^ 4

namespace IsEquatorialGeodesic

variable (h : IsEquatorialGeodesic rs hrs η x s)
include h

theorem lt_radius (hl : l ∈ s) : rs < x l 1 := (h.geodesic.mem_domain l hl).1

theorem radius_pos (hl : l ∈ s) : 0 < x l 1 := lt_of_le_of_lt hrs (h.lt_radius hl)

theorem lapse_pos (hl : l ∈ s) : 0 < 1 - rs / x l 1 := by
  rw [sub_pos, div_lt_one (h.radius_pos hl)]
  exact h.lt_radius hl

theorem mono {t : Set ℝ} (ht : t ⊆ s) (ho : IsOpen t) (hc : IsPreconnected t) :
    IsEquatorialGeodesic rs hrs η x t :=
  ⟨ho, hc, h.geodesic.mono ht, fun l hl => h.polar l (ht hl),
    fun l hl => h.normalization l (ht hl)⟩

theorem deriv_polar (hl : l ∈ s) : deriv x l 2 = 0 := by
  have heq : (fun l => x l 2) =ᶠ[𝓝 l] fun _ => Real.pi / 2 :=
    Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hl) h.polar
  exact (hasDerivAt_coordinate h.geodesic hl 2).unique
    ((hasDerivAt_const l (Real.pi / 2)).congr_of_eventuallyEq heq)

theorem energy_const (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) : energy rs x l₁ = energy rs x l₂ :=
  energy_eq h.geodesic h.isOpen h.isPreconnected h₁ h₂

theorem angularMomentum_const (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) :
    angularMomentum x l₁ = angularMomentum x l₂ :=
  angularMomentum_eq h.geodesic h.isOpen h.isPreconnected h₁ h₂

theorem angularMomentum_apply (hl : l ∈ s) : angularMomentum x l = x l 1 ^ 2 * deriv x l 3 := by
  rw [angularMomentum, h.polar l hl, Real.sin_pi_div_two, one_pow, mul_one]

theorem hasDerivAt_time (hl : l ∈ s) (h₀ : l₀ ∈ s) :
    HasDerivAt (fun l => x l 0) (energy rs x l₀ / (1 - rs / x l 1)) l := by
  refine (hasDerivAt_coordinate h.geodesic hl 0).congr_deriv ?_
  rw [h.energy_const h₀ hl, energy, mul_div_cancel_left₀ _ (h.lapse_pos hl).ne']

theorem hasDerivAt_radius (hl : l ∈ s) : HasDerivAt (fun l => x l 1) (deriv x l 1) l :=
  hasDerivAt_coordinate h.geodesic hl 1

theorem hasDerivAt_angle (hl : l ∈ s) (h₀ : l₀ ∈ s) :
    HasDerivAt (fun l => x l 3) (angularMomentum x l₀ / x l 1 ^ 2) l := by
  refine (hasDerivAt_coordinate h.geodesic hl 3).congr_deriv ?_
  rw [h.angularMomentum_const h₀ hl, h.angularMomentum_apply hl,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (h.radius_pos hl).ne')]

/-- **The radial equation** `r'² + (1 - r_s/r) (η + L²/r²) = E²`. -/
theorem radial (hl : l ∈ s) (h₀ : l₀ ∈ s) :
    deriv x l 1 ^ 2 + effectivePotential rs η (angularMomentum x l₀) (x l 1)
      = energy rs x l₀ ^ 2 :=
  radial_equation h.geodesic h.isOpen h.isPreconnected h₀ (h.polar l₀ h₀) (h.deriv_polar h₀)
    (h.normalization l₀ h₀) hl

/-- **The second order equation of the radius**, which also holds at the turning points. -/
theorem hasDerivAt_radialVelocity (hl : l ∈ s) (h₀ : l₀ ∈ s) :
    HasDerivAt (fun l => deriv x l 1)
      (radialAcceleration rs η (angularMomentum x l₀) (x l 1)) l := by
  refine (hasDerivAt_velocity h.geodesic hl 1).congr_deriv ?_
  have hr := (h.radius_pos hl).ne'
  have hrr : x l 1 - rs ≠ 0 := (sub_pos.2 (h.lt_radius hl)).ne'
  have ht : deriv x l 0 = energy rs x l₀ / (1 - rs / x l 1) :=
    (hasDerivAt_coordinate h.geodesic hl 0).unique (h.hasDerivAt_time hl h₀)
  have hφ : deriv x l 3 = angularMomentum x l₀ / x l 1 ^ 2 :=
    (hasDerivAt_coordinate h.geodesic hl 3).unique (h.hasDerivAt_angle hl h₀)
  have hE : energy rs x l₀ ^ 2 = deriv x l 1 ^ 2
      + (1 - rs / x l 1) * (η + angularMomentum x l₀ ^ 2 / x l 1 ^ 2) := (h.radial hl h₀).symm
  rw [geodesicTerm_schwarzschildMetric hrs (h.geodesic.mem_domain l hl)]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [ht, hφ, h.polar l hl, h.deriv_polar hl, Real.sin_pi_div_two, radialAcceleration]
  set L := angularMomentum x l₀
  set E := energy rs x l₀
  set r := x l 1
  set p := deriv x l 1
  have e : rs * (r - rs) / (2 * r ^ 3) * (E / (1 - rs / r)) ^ 2
      = rs * E ^ 2 / (2 * r * (r - rs)) := by
    rw [one_sub_div hr]
    field_simp
  rw [e, hE]
  field_simp
  ring

/-- The velocity in terms of `r`, `r'`, `E` and `L`. -/
theorem deriv_eq (hl : l ∈ s) (h₀ : l₀ ∈ s) :
    deriv x l = ![energy rs x l₀ / (1 - rs / x l 1), deriv x l 1, 0,
      angularMomentum x l₀ / x l 1 ^ 2] := by
  ext a
  fin_cases a
  · exact (hasDerivAt_coordinate h.geodesic hl 0).unique (h.hasDerivAt_time hl h₀)
  · rfl
  · exact h.deriv_polar hl
  · exact (hasDerivAt_coordinate h.geodesic hl 3).unique (h.hasDerivAt_angle hl h₀)

end IsEquatorialGeodesic

/-- **Solutions of the equations of the orbit are geodesics.** Functions `T`, `r`, `φ` of the
parameter with `T' = E/(1 - r_s/r)`, `r' = p`, `p' = radialAcceleration`, `φ' = L/r²` and the
first integral `p² + V(r) = E²` form an equatorial geodesic. -/
theorem isEquatorialGeodesic_of_equations (hrs : 0 ≤ rs) (hs : IsOpen s)
    (hs' : IsPreconnected s) {T r p φ : ℝ → ℝ} (hr : ∀ l ∈ s, rs < r l)
    (hdr : ∀ l ∈ s, HasDerivAt r (p l) l)
    (hdp : ∀ l ∈ s, HasDerivAt p (radialAcceleration rs η L (r l)) l)
    (hdT : ∀ l ∈ s, HasDerivAt T (E / (1 - rs / r l)) l)
    (hdφ : ∀ l ∈ s, HasDerivAt φ (L / r l ^ 2) l)
    (hfirst : ∀ l ∈ s, p l ^ 2 + effectivePotential rs η L (r l) = E ^ 2) :
    IsEquatorialGeodesic rs hrs η (fun l => ![T l, r l, Real.pi / 2, φ l]) s := by
  set x : ℝ → Fin 4 → ℝ := fun l => ![T l, r l, Real.pi / 2, φ l] with hx
  set v : ℝ → Fin 4 → ℝ := fun l => ![E / (1 - rs / r l), p l, 0, L / r l ^ 2] with hv
  have hpos : ∀ l ∈ s, 0 < r l := fun l hl => lt_of_le_of_lt hrs (hr l hl)
  have hf : ∀ l ∈ s, 0 < 1 - rs / r l := fun l hl => by
    rw [sub_pos, div_lt_one (hpos l hl)]
    exact hr l hl
  have hdx : ∀ l ∈ s, HasDerivAt x (v l) l := fun l hl => by
    refine hasDerivAt_pi.2 fun a => ?_
    fin_cases a
    · exact hdT l hl
    · exact hdr l hl
    · exact hasDerivAt_const l (Real.pi / 2)
    · exact hdφ l hl
  have hderiv : ∀ l ∈ s, deriv x l = v l := fun l hl => (hdx l hl).deriv
  have hmem : ∀ l ∈ s, x l ∈ schwarzschildDomain rs := fun l hl =>
    ⟨hr l hl, div_pos Real.pi_pos two_pos, half_lt_self Real.pi_pos⟩
  have h1 : ∀ l, x l 1 = r l := fun l => by simp [hx]
  have h2 : ∀ l, x l 2 = Real.pi / 2 := fun l => by simp [hx]
  refine ⟨hs, hs', ⟨hmem, fun l hl => (hdx l hl).differentiableAt, fun l hl => ?_⟩,
    fun l _ => h2 l, fun l hl => ?_⟩
  · have hr0 := (hpos l hl).ne'
    have hrr : r l - rs ≠ 0 := (sub_pos.2 (hr l hl)).ne'
    have hf0 := (hf l hl).ne'
    have hacc : HasDerivAt v ![-(rs / (r l * (r l - rs)) * (E / (1 - rs / r l)) * p l),
        radialAcceleration rs η L (r l), 0, -(2 / r l * p l * (L / r l ^ 2))] l := by
      refine hasDerivAt_pi.2 fun a => ?_
      fin_cases a
      · change HasDerivAt (fun l => E / (1 - rs / r l))
          (-(rs / (r l * (r l - rs)) * (E / (1 - rs / r l)) * p l)) l
        refine ((hasDerivAt_const l E).fun_div
          ((hasDerivAt_lapse rs hr0).comp l (hdr l hl)) hf0).congr_deriv ?_
        simp only [Function.comp_apply]
        rw [one_sub_div hr0]
        field_simp
        ring
      · exact hdp l hl
      · exact hasDerivAt_const l 0
      · change HasDerivAt (fun l => L / r l ^ 2) (-(2 / r l * p l * (L / r l ^ 2))) l
        refine ((hasDerivAt_const l L).fun_div ((hdr l hl).fun_pow 2)
          (pow_ne_zero 2 hr0)).congr_deriv ?_
        push_cast
        field_simp
        ring
    have heq : deriv x =ᶠ[𝓝 l] v := Filter.eventuallyEq_of_mem (hs.mem_nhds hl) hderiv
    refine (hacc.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [geodesicTerm_schwarzschildMetric hrs (hmem l hl), hderiv l hl]
    have hE : E ^ 2 = p l ^ 2 + (1 - rs / r l) * (η + L ^ 2 / r l ^ 2) := (hfirst l hl).symm
    have e : rs * (r l - rs) / (2 * r l ^ 3) * (E / (1 - rs / r l)) ^ 2
        = rs * E ^ 2 / (2 * r l * (r l - rs)) := by
      rw [one_sub_div hr0]
      field_simp
    ext a
    fin_cases a <;> simp [hv, h1, h2]
    rw [e, hE, radialAcceleration]
    field_simp
    ring
  · have hr0 := (hpos l hl).ne'
    have hf0 := (hf l hl).ne'
    have hE : E ^ 2 = p l ^ 2 + (1 - rs / r l) * (η + L ^ 2 / r l ^ 2) := (hfirst l hl).symm
    rw [hderiv l hl, metric_schwarzschildMetric, h1, h2, Real.sin_pi_div_two]
    simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have e : (1 - rs / r l) * (E / (1 - rs / r l)) ^ 2 = E ^ 2 / (1 - rs / r l) := by
      field_simp
    rw [e, hE]
    have hrr : r l - rs ≠ 0 := (sub_pos.2 (hr l hl)).ne'
    rw [one_sub_div hr0]
    field_simp
    ring

end PhysicsMath.Relativity.ClassicalTests
