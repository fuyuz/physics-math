module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.InverseOnOpen
public import PhysicsMath.Relativity.ClassicalTests.Equatorial

/-!
# Geodesics from orbits given by a parameter of the angle

An orbit `u = 1/r` as a function of the angle `φ` is often only known through a parameter `t`:
`u = u(t)`, `dφ/dt = w(t) > 0` and `du/dφ = v(t)`. If it solves the equations of the orbit,
`v² = E²/L² - (1 - r_s u)(η/L² + u²)` and `dv/dφ = η r_s/(2 L²) + (3/2) r_s u² - u`, there is an
equatorial geodesic that runs along it. Its affine parameter is `λ = ∫ w/(L u²) dt` and its time
`x⁰ = ∫ E w/(L u² (1 - r_s u)) dt`.

## Physical assumptions
- Free fall follows geodesics (`General/Postulates.lean`).

## Main results
- `exists_isEquatorialGeodesic_of_angle`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §101
-/

@[expose] public section

open scoped Topology Interval
open Filter Set Function intervalIntegral PhysicsMath.Mathematics
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles

namespace PhysicsMath.Relativity.ClassicalTests

/-- The derivative of `t ↦ ∫₀ᵗ f` for a function that is continuous on an open interval around
`0`. -/
private theorem hasDerivAt_primitive {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I)
    (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun t => ∫ a in (0 : ℝ)..t, f a) (f t) t := by
  have hsub : uIcc 0 t ⊆ I := hI'.ordConnected.uIcc_subset h0 ht
  exact integral_hasDerivAt_right (hf.mono hsub).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hI t ht) (hf.continuousAt (hI.mem_nhds ht))

/-- **Geodesics from orbits**: let `u`, `v`, `w` on an open interval `I` around `0` describe an
orbit, with `du/dt = v w`, `dv/dt` given by the equation of the orbit, the first integral, and such
that the affine parameter `∫₀ᵗ w/(L u²)` takes every value. Then there is an equatorial geodesic
for all parameter values `λ` that runs along this orbit: at `λ` the parameter of the orbit is `τ λ`,
with `r = 1/u` and `φ = ∫₀^{τ λ} w`. -/
theorem exists_isEquatorialGeodesic_of_angle {rs η E L : ℝ} (hrs : 0 ≤ rs) (hL : 0 < L)
    {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) (h0 : (0 : ℝ) ∈ I) {u v w : ℝ → ℝ}
    (hu : ∀ t ∈ I, 0 < u t) (hur : ∀ t ∈ I, rs * u t < 1) (hw : ∀ t ∈ I, 0 < w t)
    (hwc : ContinuousOn w I) (hdu : ∀ t ∈ I, HasDerivAt u (v t * w t) t)
    (hdv : ∀ t ∈ I, HasDerivAt v
      ((η * rs / (2 * L ^ 2) + 3 / 2 * rs * u t ^ 2 - u t) * w t) t)
    (hfirst : ∀ t ∈ I, v t ^ 2 = E ^ 2 / L ^ 2 - (1 - rs * u t) * (η / L ^ 2 + u t ^ 2))
    (hsurj : ∀ l : ℝ, ∃ t ∈ I, ∫ a in (0 : ℝ)..t, w a / (L * u a ^ 2) = l) :
    ∃ x : ℝ → Fin 4 → ℝ, ∃ τ : ℝ → ℝ, IsEquatorialGeodesic rs hrs η x univ
      ∧ (∀ l, τ l ∈ I ∧ x l 1 = (u (τ l))⁻¹ ∧ x l 3 = (∫ a in (0 : ℝ)..τ l, w a)
        ∧ x l 0 = (∫ a in (0 : ℝ)..τ l, E * w a / (L * u a ^ 2 * (1 - rs * u a)))
        ∧ deriv x l 1 = -(L * v (τ l)) ∧ energy rs x l = E ∧ angularMomentum x l = L)
      ∧ (∀ t ∈ I, τ (∫ a in (0 : ℝ)..t, w a / (L * u a ^ 2)) = t)
      ∧ Continuous τ ∧ StrictMono τ := by
  have huc : ContinuousOn u I := fun t ht => (hdu t ht).continuousAt.continuousWithinAt
  have hf : ∀ t ∈ I, 0 < 1 - rs * u t := fun t ht => sub_pos.2 (hur t ht)
  have hden : ∀ t ∈ I, L * u t ^ 2 ≠ 0 := fun t ht =>
    mul_ne_zero hL.ne' (pow_ne_zero 2 (hu t ht).ne')
  set g : ℝ → ℝ := fun t => w t / (L * u t ^ 2) with hg
  set lam : ℝ → ℝ := fun t => ∫ a in (0 : ℝ)..t, g a with hlam
  set φ : ℝ → ℝ := fun t => ∫ a in (0 : ℝ)..t, w a with hφ
  set k : ℝ → ℝ := fun t => E * w t / (L * u t ^ 2 * (1 - rs * u t)) with hk
  set T : ℝ → ℝ := fun t => ∫ a in (0 : ℝ)..t, k a with hT
  have hgc : ContinuousOn g I := hwc.div (continuousOn_const.mul (huc.pow 2)) hden
  have hgpos : ∀ t ∈ I, 0 < g t := fun t ht =>
    div_pos (hw t ht) (mul_pos hL (pow_pos (hu t ht) 2))
  have hkc : ContinuousOn k I := by
    refine (continuousOn_const.mul hwc).div ((continuousOn_const.mul (huc.pow 2)).mul
      (continuousOn_const.sub (continuousOn_const.mul huc))) fun t ht => ?_
    exact mul_ne_zero (hden t ht) (hf t ht).ne'
  have hdlam : ∀ t ∈ I, HasDerivAt lam (g t) t := fun t ht =>
    hasDerivAt_primitive hI hI' h0 hgc ht
  have hdφ : ∀ t ∈ I, HasDerivAt φ (w t) t := fun t ht => hasDerivAt_primitive hI hI' h0 hwc ht
  have hdT : ∀ t ∈ I, HasDerivAt T (k t) t := fun t ht => hasDerivAt_primitive hI hI' h0 hkc ht
  have hmono : StrictMonoOn lam I := by
    refine strictMonoOn_of_deriv_pos hI'.ordConnected.convex
      (fun t ht => (hdlam t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [hI.interior_eq] at ht
    rw [(hdlam t ht).deriv]
    exact hgpos t ht
  have himg : lam '' I = univ := eq_univ_of_forall fun l => by
    obtain ⟨t, ht, h⟩ := hsurj l
    exact ⟨t, ht, h⟩
  set τ : ℝ → ℝ := invFunOn lam I with hτ
  have hmem : ∀ l, τ l ∈ I := fun l => invFunOn_mem (hsurj l)
  have hlamτ : ∀ l, lam (τ l) = l := fun l => invFunOn_eq (hsurj l)
  have hτlam : ∀ t ∈ I, τ (lam t) = t := fun t ht => hmono.injOn.leftInvOn_invFunOn ht
  have hdτ : ∀ l, HasDerivAt τ (g (τ l))⁻¹ l := fun l => by
    have hl : l ∈ lam '' I := himg ▸ mem_univ l
    exact hasDerivAt_invFunOn hI hmono.injOn hdlam (fun t ht => (hgpos t ht).ne') hl
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun l => (hdτ l).continuousAt
  have hτmono : StrictMono τ := fun a b hab => by
    refine (hmono.lt_iff_lt (hmem a) (hmem b)).1 ?_
    rwa [hlamτ, hlamτ]
  have hinv : ∀ t ∈ I, (g t)⁻¹ = L * u t ^ 2 / w t := fun t _ => by rw [hg, inv_div]
  have h := isEquatorialGeodesic_of_equations (rs := rs) (η := η) (E := E) (L := L) hrs
    isOpen_univ isPreconnected_univ (T := fun l => T (τ l)) (r := fun l => (u (τ l))⁻¹)
    (p := fun l => -(L * v (τ l))) (φ := fun l => φ (τ l))
    (fun l _ => by
      rw [inv_eq_one_div, lt_div_iff₀ (hu _ (hmem l))]
      exact hur _ (hmem l))
    (fun l _ => by
      have ht := hmem l
      refine (((hdu _ ht).comp l (hdτ l)).fun_inv (hu _ ht).ne').congr_deriv ?_
      rw [hinv _ ht]
      simp only [Function.comp_apply]
      have := (hw _ ht).ne'
      have := (hu _ ht).ne'
      field_simp)
    (fun l _ => by
      have ht := hmem l
      refine ((((hdv _ ht).comp l (hdτ l)).const_mul L).neg).congr_deriv ?_
      rw [hinv _ ht, radialAcceleration]
      have := (hw _ ht).ne'
      have := (hu _ ht).ne'
      have := hL.ne'
      field_simp
      ring)
    (fun l _ => by
      have ht := hmem l
      refine ((hdT _ ht).comp l (hdτ l)).congr_deriv ?_
      rw [hinv _ ht, hk, div_inv_eq_mul]
      have := (hw _ ht).ne'
      have := (hu _ ht).ne'
      have := (hf _ ht).ne'
      have := hL.ne'
      field_simp)
    (fun l _ => by
      have ht := hmem l
      refine ((hdφ _ ht).comp l (hdτ l)).congr_deriv ?_
      rw [hinv _ ht, inv_pow, div_inv_eq_mul]
      have := (hw _ ht).ne'
      field_simp)
    (fun l _ => by
      have ht := hmem l
      have h1 := hfirst _ ht
      have := hL.ne'
      have := (hu _ ht).ne'
      simp only [effectivePotential, neg_sq, mul_pow, h1, div_inv_eq_mul]
      field_simp
      ring)
  refine ⟨_, τ, h, fun l => ?_, hτlam, hτc, hτmono⟩
  have ht := hmem l
  have hr1 : HasDerivAt (fun l => (u (τ l))⁻¹) (-(L * v (τ l))) l := by
    refine (((hdu _ ht).comp l (hdτ l)).fun_inv (hu _ ht).ne').congr_deriv ?_
    rw [hinv _ ht]
    simp only [Function.comp_apply]
    have := (hw _ ht).ne'
    have := (hu _ ht).ne'
    field_simp
  have hd0 : HasDerivAt (fun l => T (τ l)) (E / (1 - rs / (u (τ l))⁻¹)) l := by
    refine ((hdT _ ht).comp l (hdτ l)).congr_deriv ?_
    rw [hinv _ ht, hk, div_inv_eq_mul]
    have := (hw _ ht).ne'
    have := (hu _ ht).ne'
    have := (hf _ ht).ne'
    have := hL.ne'
    field_simp
  have hd3 : HasDerivAt (fun l => φ (τ l)) (L / (u (τ l))⁻¹ ^ 2) l := by
    refine ((hdφ _ ht).comp l (hdτ l)).congr_deriv ?_
    rw [hinv _ ht, inv_pow, div_inv_eq_mul]
    have := (hw _ ht).ne'
    field_simp
  refine ⟨ht, by simp, by simp [hφ], by simp [hT, hk], ?_, ?_, ?_⟩
  · exact (h.hasDerivAt_radius (mem_univ l)).unique (by simpa using hr1)
  · have e := (hasDerivAt_coordinate h.geodesic (mem_univ l) 0).unique (by simpa using hd0)
    rw [energy, e]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, div_inv_eq_mul]
    rw [mul_div_cancel₀ _ (hf _ ht).ne']
  · have e := (hasDerivAt_coordinate h.geodesic (mem_univ l) 3).unique (by simpa using hd3)
    rw [h.angularMomentum_apply (mem_univ l), e]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have := (hu _ ht).ne'
    field_simp

end PhysicsMath.Relativity.ClassicalTests
