module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.Mathematics.CoordinateLine
public import PhysicsMath.Relativity.BlackHoles.Charged.RadialField

/-!
# Birkhoff's theorem with charge and cosmological constant

A spherically symmetric solution of the Einstein–Maxwell equations with a radial field is static:
for the metrics

`ds² = e^{ν(t,r)} dt² - e^{λ(t,r)} dr² - r² (dθ² + sin² θ dφ²)`

on `t ∈ I`, `r ∈ J`, with intervals `I` and `J`, and the field `F_01 = E(t, r)`, there are constants
`Q`, `r_s` and a function `f(t)` with `e^{-λ} = 1 - r_s/r + κ Q²/(32 π² r²) - Λ r²/3`,
`ν = -λ + f(t)` and `E = Q e^{f/2}/(4π r²)`. In the time `τ` with `dτ/dt = e^{f/2}` this is the
Reissner–Nordström solution with a cosmological constant. `Q = 0` and `Λ = 0` is Birkhoff's theorem
(`Birkhoff.lean`).

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`), and Maxwell's equations without charges,
  `SolvesVacuumMaxwell`, which for a field with a potential follow from stationary action
  (`General/Electromagnetism/StationaryAction.lean`).

The form of the metric and of the field is an assumption about the chart, as in `Birkhoff.lean`; a
radial magnetic field is not included.

## Main results
- `einsteinMaxwell_equations`: the equations at a point
- `birkhoff_charged`

## References
- G. D. Birkhoff, *Relativity and Modern Physics* (1923)
- H. Reissner, *Über die Eigengravitation des elektrischen Feldes nach der Einsteinschen
  Theorie*, Ann. Phys. 355, 106 (1916)
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

variable (P : SphericalProfile) {E : ℝ → ℝ → ℝ} {y : Fin 4 → ℝ} {Λ κ c : ℝ}

/-- The content of the Einstein–Maxwell equations at a point, for the flux `c` of the field:
`∂_t λ = 0`, `∂_r (ν + λ) = 0` and `∂_r (r e^{-λ}) = 1 - κ c²/(2 r²) - Λ r²`. -/
theorem einsteinMaxwell_equations
    (hflux : ∀ t ∈ P.times, ∀ r ∈ P.radii, P.radialFlux E t r = c)
    (h : SatisfiesEinsteinEquation (sphericalMetric P) Λ κ
      (electromagneticStressEnergy (sphericalMetric P) (radialField E)))
    (hy : y ∈ P.domain) :
    partialDeriv 0 P.radialExponent y = 0
      ∧ partialDeriv 1 P.timeExponent y + partialDeriv 1 P.radialExponent y = 0
      ∧ 1 + Real.exp (-P.radialExponent y) * (y 1 * partialDeriv 1 P.radialExponent y - 1)
        = κ * c ^ 2 / (2 * (y 1) ^ 2) + Λ * (y 1) ^ 2 := by
  have hr : y 1 ≠ 0 := (P.radii_pos _ hy.2.1).ne'
  -- the Ricci tensor
  have hric : ∀ z ∈ P.domain, (sphericalMetric P).ricci z
      = Matrix.diagonal
        ![(κ * c ^ 2 / (2 * (z 1) ^ 4) - Λ) * Real.exp (P.timeExponent z),
          -((κ * c ^ 2 / (2 * (z 1) ^ 4) - Λ) * Real.exp (P.radialExponent z)),
          (κ * c ^ 2 / (2 * (z 1) ^ 4) + Λ) * (z 1) ^ 2,
          (κ * c ^ 2 / (2 * (z 1) ^ 4) + Λ) * (z 1) ^ 2 * Real.sin (z 2) ^ 2] := by
    intro z hz
    have hz1 : z 1 ≠ 0 := (P.radii_pos _ hz.2.1).ne'
    have hE : E (z 0) (z 1) ^ 2 * Real.exp (-(P.nu (z 0) (z 1) + P.lam (z 0) (z 1)))
        = c ^ 2 / (z 1) ^ 4 := by
      rw [← hflux _ hz.1 _ hz.2.1, SphericalProfile.radialFlux]
      have e : Real.exp (-(P.nu (z 0) (z 1) + P.lam (z 0) (z 1)) / 2) ^ 2
          = Real.exp (-(P.nu (z 0) (z 1) + P.lam (z 0) (z 1))) := by
        rw [sq, ← Real.exp_add, add_halves]
      rw [mul_pow, e]
      field_simp
    rw [h.ricci_eq_of_electromagneticField hz, electromagneticStressEnergy_radialField P hz,
      sphericalMetric_toFun, hE]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [sphericalDiagonal, SphericalProfile.timeExponent,
        SphericalProfile.radialExponent] <;> ring
  have hqt : ∀ z ∈ P.domain, partialDeriv 0 P.radialExponent z = 0 := fun z hz => by
    have h01 := congrFun (congrFun (hric z hz) 0) 1
    rw [ricci_sphericalMetric P hz] at h01
    have h2 : partialDeriv 0 P.radialExponent z / z 1 = 0 := by simpa using h01
    exact (div_eq_zero_iff.1 h2).resolve_right (P.radii_pos _ hz.2.1).ne'
  have hqtt : partialDeriv 0 (partialDeriv 0 P.radialExponent) y = 0 := by
    have h0 : partialDeriv 0 P.radialExponent =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.eventually_of_mem (P.isOpen_domain.mem_nhds hy) hqt
    rw [partialDeriv_congr h0, partialDeriv_const]
  have h00 := congrFun (congrFun (hric y hy) 0) 0
  have h11 := congrFun (congrFun (hric y hy) 1) 1
  have h22 := congrFun (congrFun (hric y hy) 2) 2
  rw [ricci_sphericalMetric P hy] at h00 h11 h22
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq, hqt y hy, hqtt, zero_div,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero]
    at h00 h11 h22
  set A := partialDeriv 1 (partialDeriv 1 P.timeExponent) y / 2
    + partialDeriv 1 P.timeExponent y ^ 2 / 4
    - partialDeriv 1 P.timeExponent y * partialDeriv 1 P.radialExponent y / 4
    + partialDeriv 1 P.timeExponent y / y 1 with hA
  set w := κ * c ^ 2 / (2 * (y 1) ^ 4) with hw
  have hA' : A = (w - Λ) * Real.exp (P.radialExponent y) := by
    refine mul_left_cancel₀ (Real.exp_pos (P.timeExponent y - P.radialExponent y)).ne' ?_
    rw [h00, Real.exp_sub, Real.exp_neg] at *
    field_simp
  rw [hA'] at h11
  have hsum : partialDeriv 1 P.timeExponent y + partialDeriv 1 P.radialExponent y = 0 := by
    have : (partialDeriv 1 P.timeExponent y + partialDeriv 1 P.radialExponent y) / y 1 = 0 := by
      linear_combination h11
    exact (div_eq_zero_iff.1 this).resolve_right hr
  refine ⟨hqt y hy, hsum, ?_⟩
  have hp : partialDeriv 1 P.timeExponent y = -partialDeriv 1 P.radialExponent y := by
    linear_combination hsum
  rw [hp] at h22
  have e : κ * c ^ 2 / (2 * (y 1) ^ 2) = w * (y 1) ^ 2 := by
    rw [hw]
    field_simp
  rw [e]
  linear_combination h22

/-- **Birkhoff's theorem with charge**: a solution of the Einstein–Maxwell equations with a radial
field has `e^{-λ} = 1 - r_s/r + κ Q²/(32 π² r²) - Λ r²/3`, `ν = -λ + f(t)` and
`E = Q e^{(ν+λ)/2}/(4π r²)`, with constants `Q` and `r_s`. -/
theorem birkhoff_charged (hI : IsPreconnected P.times) (hJ : IsPreconnected P.radii)
    (hE : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => E p.1 p.2) (P.times ×ˢ P.radii))
    (hM : SolvesVacuumMaxwell (sphericalMetric P) (radialField E))
    (h : SatisfiesEinsteinEquation (sphericalMetric P) Λ κ
      (electromagneticStressEnergy (sphericalMetric P) (radialField E))) :
    ∃ Q rs : ℝ, ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f P.times ∧ ∀ t ∈ P.times, ∀ r ∈ P.radii,
      E t r = Q / (4 * Real.pi * r ^ 2) * Real.exp ((P.nu t r + P.lam t r) / 2)
        ∧ Real.exp (-P.lam t r)
          = 1 - rs / r + κ * Q ^ 2 / (32 * Real.pi ^ 2 * r ^ 2) - Λ * r ^ 2 / 3
        ∧ P.nu t r = -P.lam t r + f t := by
  rcases P.radii.eq_empty_or_nonempty with hJ0 | ⟨r₀, hr₀⟩
  · exact ⟨0, 0, fun _ => 0, contDiffOn_const, fun t _ r hr => by simp [hJ0] at hr⟩
  rcases P.times.eq_empty_or_nonempty with hI0 | ⟨t₀, ht₀⟩
  · exact ⟨0, 0, fun _ => 0, contDiffOn_const, fun t ht => by simp [hI0] at ht⟩
  obtain ⟨c, hflux⟩ := (solvesVacuumMaxwell_radialField_iff P hI hJ hE).1 hM
  have eq := fun t (ht : t ∈ P.times) r (hr : r ∈ P.radii) =>
    einsteinMaxwell_equations P hflux h (y := ![t, r, Real.pi / 2, 0])
      ⟨ht, hr, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  -- the derivatives in `t` and `r`
  have hder : ∀ t ∈ P.times, ∀ r ∈ P.radii, ∃ p q : ℝ,
      HasDerivAt (fun s => P.lam s r) 0 t ∧ HasDerivAt (fun s => P.nu t s) p r
        ∧ HasDerivAt (fun s => P.lam t s) q r ∧ p + q = 0
        ∧ 1 + Real.exp (-P.lam t r) * (r * q - 1) = κ * c ^ 2 / (2 * r ^ 2) + Λ * r ^ 2 :=
    fun t ht r hr => by
      set y : Fin 4 → ℝ := ![t, r, Real.pi / 2, 0] with hy
      have hmem : y ∈ P.domain := ⟨ht, hr, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
      have hN := differentiableAt_of_smooth (P.smooth_timeExponent hmem)
      have hL := differentiableAt_of_smooth (P.smooth_radialExponent hmem)
      have hlt : HasDerivAt (fun s => P.lam s r) (partialDeriv 0 P.radialExponent y) t := by
        simpa [hy, SphericalProfile.radialExponent] using hasDerivAt_comp_update hL 0
      have hlr : HasDerivAt (fun s => P.lam t s) (partialDeriv 1 P.radialExponent y) r := by
        simpa [hy, SphericalProfile.radialExponent] using hasDerivAt_comp_update hL 1
      have hnr : HasDerivAt (fun s => P.nu t s) (partialDeriv 1 P.timeExponent y) r := by
        simpa [hy, SphericalProfile.timeExponent] using hasDerivAt_comp_update hN 1
      obtain ⟨h1, h2, h3⟩ := eq t ht r hr
      exact ⟨_, _, hlt.congr_deriv h1, hnr, hlr, h2, h3⟩
  -- `r (1 - e^{-λ}) + κ c²/(2r) - Λ r³/3` is constant
  set m : ℝ → ℝ → ℝ := fun t r =>
    r * (1 - Real.exp (-P.lam t r)) + κ * c ^ 2 / 2 * r⁻¹ - Λ / 3 * r ^ 3 with hm
  have hmr : ∀ t ∈ P.times, ∀ r ∈ P.radii, HasDerivAt (fun s => m t s) 0 r :=
    fun t ht r hr => by
      obtain ⟨p, q, -, -, hq, -, he⟩ := hder t ht r hr
      have hr0 : r ≠ 0 := (P.radii_pos r hr).ne'
      refine ((((hasDerivAt_id r).fun_mul (hq.fun_neg.exp.const_sub 1)).fun_add
        ((hasDerivAt_inv hr0).const_mul (κ * c ^ 2 / 2))).fun_sub
        ((hasDerivAt_pow 3 r).const_mul (Λ / 3))).congr_deriv ?_
      have e : κ * c ^ 2 / 2 * -(r ^ 2)⁻¹ = -(κ * c ^ 2 / (2 * r ^ 2)) := by
        field_simp
      simp only [id_eq]
      push_cast
      rw [e]
      linear_combination he
  have hmt : ∀ t ∈ P.times, HasDerivAt (fun s => m s r₀) 0 t := fun t ht => by
    obtain ⟨p, q, hlt, -⟩ := hder t ht r₀ hr₀
    refine ((((hlt.fun_neg.exp.const_sub 1).const_mul r₀).add_const _).sub_const _).congr_deriv ?_
    ring
  have hmconst : ∀ t ∈ P.times, ∀ r ∈ P.radii, m t r = m t₀ r₀ := fun t ht r hr => by
    have h1 : m t r = m t r₀ := P.isOpen_radii.is_const_of_deriv_eq_zero hJ
      (fun s hs => (hmr t ht s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hmr t ht s hs).deriv) hr hr₀
    have h2 : m t r₀ = m t₀ r₀ :=
      P.isOpen_times.is_const_of_deriv_eq_zero (f := fun s => m s r₀) hI
        (fun s hs => (hmt s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hmt s hs).deriv) ht ht₀
    rw [h1, h2]
  -- `ν + λ` depends on `t` only
  have hsum : ∀ t ∈ P.times, ∀ r ∈ P.radii,
      P.nu t r + P.lam t r = P.nu t r₀ + P.lam t r₀ := fun t ht r hr => by
    have hd : ∀ s ∈ P.radii, HasDerivAt (fun u => P.nu t u + P.lam t u) 0 s := fun s hs => by
      obtain ⟨p, q, -, hp, hq, hpq, -⟩ := hder t ht s hs
      exact (hp.add hq).congr_deriv hpq
    exact P.isOpen_radii.is_const_of_deriv_eq_zero (f := fun u => P.nu t u + P.lam t u) hJ
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) hr hr₀
  have hsm : ContDiffOn ℝ ∞ (fun t => P.nu t r₀ + P.lam t r₀) P.times := by
    have hline : ContDiffOn ℝ ∞ (fun t : ℝ => (t, r₀)) P.times :=
      contDiffOn_id.prodMk contDiffOn_const
    have hmaps : Set.MapsTo (fun t : ℝ => (t, r₀)) P.times (P.times ×ˢ P.radii) :=
      fun t ht => Set.mk_mem_prod ht hr₀
    exact (P.smooth_nu.comp hline hmaps).add (P.smooth_lam.comp hline hmaps)
  refine ⟨4 * Real.pi * c, m t₀ r₀, fun t => P.nu t r₀ + P.lam t r₀, hsm,
    fun t ht r hr => ⟨?_, ?_, by linear_combination hsum t ht r hr⟩⟩
  · have hr0 : r ≠ 0 := (P.radii_pos r hr).ne'
    have hπ := Real.pi_ne_zero
    have e : Real.exp (-(P.nu t r + P.lam t r) / 2) * Real.exp ((P.nu t r + P.lam t r) / 2)
        = 1 := by
      rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
    rw [← hflux t ht r hr, SphericalProfile.radialFlux]
    have e' : ∀ a : ℝ, 4 * Real.pi * (r ^ 2 * a) / (4 * Real.pi * r ^ 2) = a := fun a => by
      field_simp
    rw [mul_assoc (r ^ 2), e', mul_assoc, e, mul_one]
  · have hr0 : r ≠ 0 := (P.radii_pos r hr).ne'
    have hπ := Real.pi_ne_zero
    rw [← hmconst t ht r hr, hm]
    field_simp
    ring

end PhysicsMath.Relativity.BlackHoles
