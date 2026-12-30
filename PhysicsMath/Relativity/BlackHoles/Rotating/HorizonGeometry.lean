module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Relativity.BlackHoles.Rotating.Connection
public import PhysicsMath.Relativity.BlackHoles.Rotating.Horizons

/-!
# The area and the surface gravity of the horizon

Both are computed from the metric of `Metric.lean`. On the surface `v = const`, `r = r_h` with
`Δ(r_h) = 0` the metric of the surface has `g_uu g_φφ = (r_h² + a²)²`, so its area is
`4π (r_h² + a²) = 8π M r_h`. The Killing vector `χ = ∂_v + Ω_H ∂_φ`, which is null on the horizon,
has `∂_μ (χ·χ) = -2 κ χ_μ` there with the **surface gravity** `κ = (r_h - M)/(r_h² + a²)`, at the
outer horizon `κ = √(M² - a²)/(2 M r_+)`.

## Physical assumptions
None: this is the geometry of a given metric.

## Main definitions
- `kerrHorizonArea`, `kerrGenerator`, `kerrSurfaceGravity`

## Main results
- `kerrHorizonArea_eq`
- `partialDeriv_norm_kerrGenerator`
- `kerrSurfaceGravity_kerrRPlus`

## References
- J. M. Bardeen, B. Carter, S. W. Hawking, *The four laws of black hole mechanics*, Commun. Math.
  Phys. 31, 161 (1973), doi 10.1007/BF01645742
-/

@[expose] public section

open scoped Matrix
open MeasureTheory PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.BlackHoles

/-- The **area** of the surface `v = const`, `r = r_h`: the integral of `√(g_uu g_φφ)` over
`-1 < u < 1` and `0 < φ < 2π`. -/
noncomputable def kerrHorizonArea (M a rh : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, ∫ _ in (0 : ℝ)..2 * Real.pi,
    √(kerrMatrix M a rh u 2 2 * kerrMatrix M a rh u 3 3)

/-- The Killing vector `χ = ∂_v + Ω_H ∂_φ` that generates the horizon at `r_h`. -/
noncomputable def kerrGenerator (a rh : ℝ) : Fin 4 → ℝ := ![1, 0, 0, kerrOmegaH a rh]

/-- The **surface gravity** `κ = (r_h - M)/(r_h² + a²)` of the horizon at `r_h`, in units of
`1/length`. -/
noncomputable def kerrSurfaceGravity (M a rh : ℝ) : ℝ := (rh - M) / (rh ^ 2 + a ^ 2)

variable {M a rh u : ℝ}

/-- On a horizon the metric of the surface has `g_uu g_φφ = (r_h² + a²)²` away from the poles. -/
theorem kerrMatrix_horizon_det (hD : kerrDelta M a rh = 0) (hS : kerrSigma a rh u ≠ 0)
    (hu : 1 - u ^ 2 ≠ 0) :
    kerrMatrix M a rh u 2 2 * kerrMatrix M a rh u 3 3 = (rh ^ 2 + a ^ 2) ^ 2 := by
  simp [kerrMatrix, hD]
  field_simp
  ring

/-- **The area of the horizon** is `4π (r_h² + a²)`. -/
theorem kerrHorizonArea_eq (hD : kerrDelta M a rh = 0) :
    kerrHorizonArea M a rh = 4 * Real.pi * (rh ^ 2 + a ^ 2) := by
  rcases eq_or_ne rh 0 with rfl | hrh
  · have ha : a = 0 := by simpa [kerrDelta] using hD
    simp [kerrHorizonArea, kerrMatrix, kerrSigma, ha]
  have h : ∀ᵐ u : ℝ, u ∈ Set.uIoc (-1 : ℝ) 1 →
      (∫ _ in (0 : ℝ)..2 * Real.pi, √(kerrMatrix M a rh u 2 2 * kerrMatrix M a rh u 3 3))
        = 2 * Real.pi * (rh ^ 2 + a ^ 2) := by
    filter_upwards [volume.ae_ne (1 : ℝ)] with u hu1 hu
    rw [Set.uIoc_of_le (by norm_num)] at hu
    have hs : 0 < 1 - u ^ 2 := by
      have := hu.2.lt_of_ne hu1
      nlinarith [hu.1]
    have hS : 0 < kerrSigma a rh u :=
      add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero hrh) (by positivity)
    rw [kerrMatrix_horizon_det hD hS.ne' hs.ne', Real.sqrt_sq (by positivity),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [kerrHorizonArea, intervalIntegral.integral_congr_ae h, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- `4π (r_h² + a²) = 8π M r_h`. -/
theorem kerrHorizonArea_eq_mass (hD : kerrDelta M a rh = 0) :
    kerrHorizonArea M a rh = 8 * Real.pi * M * rh := by
  rw [kerrHorizonArea_eq hD]
  unfold kerrDelta at hD
  linear_combination 4 * Real.pi * hD

/-- At the outer horizon `κ = √(M² - a²)/(2 M r_+)`. -/
theorem kerrSurfaceGravity_kerrRPlus (h : a ^ 2 ≤ M ^ 2) :
    kerrSurfaceGravity M a (kerrRPlus M a) = √(M ^ 2 - a ^ 2) / (2 * M * kerrRPlus M a) := by
  have hD := kerrDelta_kerrRPlus h
  unfold kerrDelta at hD
  have e : kerrRPlus M a ^ 2 + a ^ 2 = 2 * M * kerrRPlus M a := by linarith
  rw [kerrSurfaceGravity, e, kerrRPlus, add_sub_cancel_left]

/-- **The surface gravity**: on the horizon `∂_μ (χ·χ) = -2 κ χ_μ` for the generator `χ`. -/
theorem partialDeriv_norm_kerrGenerator {y : Fin 4 → ℝ} (hy : y ∈ kerrDomain a)
    (hD : kerrDelta M a (y 1) = 0) (c : Fin 4) :
    partialDeriv c (fun z => kerrGenerator a (y 1) ⬝ᵥ
        ((kerrMetric M a).toFun z *ᵥ kerrGenerator a (y 1))) y
      = -2 * kerrSurfaceGravity M a (y 1)
        * ((kerrMetric M a).toFun y *ᵥ kerrGenerator a (y 1)) c := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have hr := sq_add_sq_ne_zero_of_kerrSigma_ne_zero hS
  set W := kerrOmegaH a (y 1) with hW
  have hN : ∀ r u : ℝ, kerrGenerator a (y 1) ⬝ᵥ (kerrMatrix M a r u *ᵥ kerrGenerator a (y 1))
      = kerrMatrix M a r u 0 0 + 2 * W * kerrMatrix M a r u 0 3
        + W ^ 2 * kerrMatrix M a r u 3 3 := fun r u => by
    simp [kerrGenerator, ← hW, kerrMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    ring
  have hrh : y 1 ≠ 0 := fun h0 => hr (by
    have ha : a ^ 2 = 0 := by simpa [kerrDelta, h0] using hD
    rw [h0, ha]
    ring)
  have hM : M = (y 1 ^ 2 + a ^ 2) / (2 * y 1) := by
    unfold kerrDelta at hD
    field_simp
    linear_combination -hD
  have hd := differentiableAt_kerrMatrix (M := M) hS hu
  have hF : DifferentiableAt ℝ (fun p : ℝ × ℝ => kerrMatrix M a p.1 p.2 0 0
      + 2 * W * kerrMatrix M a p.1 p.2 0 3 + W ^ 2 * kerrMatrix M a p.1 p.2 3 3) (y 1, y 2) :=
    ((hd 0 0).fun_add ((hd 0 3).const_mul _)).fun_add ((hd 3 3).const_mul _)
  have h₁ := ((hasDerivAt_kerrMatrix_radius (M := M) hS hu 0 0).fun_add
    ((hasDerivAt_kerrMatrix_radius (M := M) hS hu 0 3).const_mul (2 * W))).fun_add
    ((hasDerivAt_kerrMatrix_radius (M := M) hS hu 3 3).const_mul (W ^ 2))
  have h₂ := ((hasDerivAt_kerrMatrix_cosine (M := M) hS hu 0 0).fun_add
    ((hasDerivAt_kerrMatrix_cosine (M := M) hS hu 0 3).const_mul (2 * W))).fun_add
    ((hasDerivAt_kerrMatrix_cosine (M := M) hS hu 3 3).const_mul (W ^ 2))
  change partialDeriv c (fun z => kerrGenerator a (y 1) ⬝ᵥ
      (kerrMatrix M a (z 1) (z 2) *ᵥ kerrGenerator a (y 1))) y
    = -2 * kerrSurfaceGravity M a (y 1)
      * (kerrMatrix M a (y 1) (y 2) *ᵥ kerrGenerator a (y 1)) c
  simp only [hN]
  rw [partialDeriv_two_coords (F := fun r u => kerrMatrix M a r u 0 0
      + 2 * W * kerrMatrix M a r u 0 3 + W ^ 2 * kerrMatrix M a r u 3 3) hF h₁ h₂ c,
    show kerrMatrix M a (y 1) (y 2) *ᵥ kerrGenerator a (y 1) = _ from
      kerrMatrix_mulVec_generator hD hS]
  have hS' : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 ≠ 0 := hS
  have hu' : kerrDerivU M a (y 1) (y 2) 0 0 + 2 * W * kerrDerivU M a (y 1) (y 2) 0 3
      + W ^ 2 * kerrDerivU M a (y 1) (y 2) 3 3 = 0 := by
    simp [kerrDerivU, hW, kerrOmegaH, kerrSigma]
    rw [hM]
    field_simp
    ring
  have hr' : kerrDerivR M a (y 1) (y 2) 0 0 + 2 * W * kerrDerivR M a (y 1) (y 2) 0 3
      + W ^ 2 * kerrDerivR M a (y 1) (y 2) 3 3
      = -2 * kerrSurfaceGravity M a (y 1) * (-kerrSigma a (y 1) (y 2) / (y 1 ^ 2 + a ^ 2)) := by
    simp [kerrDerivR, hW, kerrOmegaH, kerrSigma, kerrSurfaceGravity]
    rw [hM]
    field_simp
    ring
  rw [hr', hu']
  fin_cases c <;> simp

end PhysicsMath.Relativity.BlackHoles
