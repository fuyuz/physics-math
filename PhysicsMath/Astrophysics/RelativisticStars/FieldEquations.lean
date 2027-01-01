module

public import PhysicsMath.Relativity.BlackHoles.SphericalMetric
public import PhysicsMath.Relativity.Cosmology.Friedmann

/-!
# Einstein's equation for a static fluid sphere

A perfect fluid at rest in the metric `e^{ν(r)} dt² - e^{λ(r)} dr² - r² dΩ²`, with the energy
density `ε(r)` and the pressure `p(r)`. For `κ ≠ 0`, Einstein's equation with `Λ = 0` holds
exactly if

- `e^{-λ} λ'/r + (1 - e^{-λ})/r² = κ ε`,
- `e^{-λ} (ν'/r + 1/r²) - 1/r² = κ p`,
- `p' = -(ε + p) ν'/2`, the balance of forces.

`TOV.lean` turns these into the equation of Tolman, Oppenheimer and Volkoff.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`), with `Λ = 0`.

The form of the metric is an assumption about the chart, not derived from spherical symmetry.

## Inputs
The matter is a perfect fluid, `T_μν = (ε + p) u_μ u_ν - p g_μν`, at rest.

## Main definitions
- `staticProfile`, `staticFluid`

## Main results
- `einstein_staticProfile`: the Einstein tensor
- `satisfiesEinsteinEquation_staticFluid_iff`

## References
- R. C. Tolman, *Static solutions of Einstein's field equations for spheres of fluid*, Phys. Rev.
  **55**, 364 (1939)
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §100
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles
open PhysicsMath.Relativity.Cosmology

namespace PhysicsMath.Astrophysics.RelativisticStars

/-- The functions of a static spherically symmetric metric, on the radii in `J`. -/
def staticProfile (J : Set ℝ) (hJ : IsOpen J) (hpos : ∀ r ∈ J, 0 < r) (nu lam : ℝ → ℝ)
    (hnu : ContDiffOn ℝ ∞ nu J) (hlam : ContDiffOn ℝ ∞ lam J) : SphericalProfile where
  times := univ
  radii := J
  isOpen_times := isOpen_univ
  isOpen_radii := hJ
  radii_pos := hpos
  nu _ r := nu r
  lam _ r := lam r
  smooth_nu := hnu.comp contDiffOn_snd fun _ h => h.2
  smooth_lam := hlam.comp contDiffOn_snd fun _ h => h.2

/-- The stress-energy tensor of a perfect fluid at rest, with the energy density `ε(r)` and the
pressure `p(r)`. Its velocity is `u = e^{-ν/2} ∂_t`. -/
noncomputable def staticFluid (P : SphericalProfile) (ε p : ℝ → ℝ) (y : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  perfectFluid (sphericalMetric P) (ε (y 1)) (p (y 1))
    (Pi.single 0 (Real.exp (-P.timeExponent y / 2))) y

/-- In the rest frame `T = diag(ε e^ν, p e^λ, p r², p r² sin² θ)`. -/
theorem staticFluid_eq (P : SphericalProfile) (ε p : ℝ → ℝ) (y : Fin 4 → ℝ) :
    staticFluid P ε p y = Matrix.diagonal
      ![ε (y 1) * Real.exp (P.timeExponent y), p (y 1) * Real.exp (P.radialExponent y),
        p (y 1) * y 1 ^ 2, p (y 1) * (y 1 ^ 2 * Real.sin (y 2) ^ 2)] := by
  set h := Real.exp (P.timeExponent y / 2) with hh
  have hsq : Real.exp (P.timeExponent y) = h ^ 2 := by
    rw [hh, sq, ← Real.exp_add, add_halves]
  have hinv : Real.exp (-P.timeExponent y / 2) = h⁻¹ := by
    rw [neg_div, Real.exp_neg]
  have h0 : h ≠ 0 := (Real.exp_pos _).ne'
  have hu : (sphericalMetric P).toFun y *ᵥ Pi.single 0 h⁻¹ = Pi.single 0 h := by
    rw [sphericalMetric_toFun]
    ext i
    rw [Matrix.mulVec_diagonal]
    fin_cases i <;> simp [sphericalDiagonal, hsq]
    field_simp
  rw [staticFluid, perfectFluid, hinv, hu, sphericalMetric_toFun]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, sphericalDiagonal, hsq]
  ring

variable {J : Set ℝ} {hJ : IsOpen J} {hpos : ∀ r ∈ J, 0 < r} {nu lam ε p : ℝ → ℝ}
  {hnu : ContDiffOn ℝ ∞ nu J} {hlam : ContDiffOn ℝ ∞ lam J}

/-- The expression `ν''/2 + ν'²/4 - ν'λ'/4 + (ν' - λ')/(2r)` of the angular components. -/
noncomputable def angularTerm (nu lam : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv nu) r / 2 + deriv nu r ^ 2 / 4 - deriv nu r * deriv lam r / 4
    + (deriv nu r - deriv lam r) / (2 * r)

/-- The Einstein tensor of `e^{ν(r)} dt² - e^{λ(r)} dr² - r² dΩ²`. -/
theorem einstein_staticProfile {y : Fin 4 → ℝ}
    (hy : y ∈ (staticProfile J hJ hpos nu lam hnu hlam).domain) :
    (sphericalMetric (staticProfile J hJ hpos nu lam hnu hlam)).einstein y = Matrix.diagonal
      ![Real.exp (nu (y 1)) * (Real.exp (-lam (y 1)) * deriv lam (y 1) / y 1
          + (1 - Real.exp (-lam (y 1))) / y 1 ^ 2),
        Real.exp (lam (y 1)) * (Real.exp (-lam (y 1)) * (deriv nu (y 1) / y 1 + 1 / y 1 ^ 2)
          - 1 / y 1 ^ 2),
        y 1 ^ 2 * (Real.exp (-lam (y 1)) * angularTerm nu lam (y 1)),
        y 1 ^ 2 * Real.sin (y 2) ^ 2 * (Real.exp (-lam (y 1)) * angularTerm nu lam (y 1))] := by
  set P := staticProfile J hJ hpos nu lam hnu hlam with hP
  have hr : y 1 ∈ J := hy.2.1
  have hr0 : y 1 ≠ 0 := (hpos _ hr).ne'
  have hs : Real.sin (y 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hy.2.2.1 hy.2.2.2).ne'
  have htime : P.timeExponent = fun z => nu (z 1) := rfl
  have hrad : P.radialExponent = fun z => lam (z 1) := rfl
  have hd : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f J → ∀ r ∈ J,
      HasDerivAt f (deriv f r) r ∧ HasDerivAt (deriv f) (deriv (deriv f) r) r := by
    intro f hf r hrJ
    have hf' : ContDiffOn ℝ ∞ (deriv f) J :=
      ((contDiffOn_infty_iff_deriv_of_isOpen hJ).1 hf).2
    exact ⟨((hf.differentiableOn (by simp)).differentiableAt (hJ.mem_nhds hrJ)).hasDerivAt,
      ((hf'.differentiableOn (by simp)).differentiableAt (hJ.mem_nhds hrJ)).hasDerivAt⟩
  have h1 : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f J → ∀ z : Fin 4 → ℝ, z 1 ∈ J → ∀ c : Fin 4,
      partialDeriv c (fun z => f (z 1)) z = if c = 1 then deriv f (z 1) else 0 :=
    fun f hf z hz c => partialDeriv_coord (F := f) (hd f hf _ hz).1 c
  have h2 : partialDeriv 1 (partialDeriv 1 P.timeExponent) y = deriv (deriv nu) (y 1) := by
    have h : partialDeriv 1 P.timeExponent =ᶠ[𝓝 y] fun z => deriv nu (z 1) :=
      Filter.eventually_of_mem (P.isOpen_domain.mem_nhds hy) fun z hz => by
        rw [htime, h1 nu hnu z hz.2.1, ite_eq_left rfl]
    rw [partialDeriv_congr h,
      partialDeriv_coord (F := deriv nu) (hd nu hnu _ hr).2, ite_eq_left rfl]
  have h3 : partialDeriv 0 (partialDeriv 0 P.radialExponent) y = 0 := by
    have h : partialDeriv 0 P.radialExponent =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.eventually_of_mem (P.isOpen_domain.mem_nhds hy) fun z hz => by
        rw [hrad, h1 lam hlam z hz.2.1, ite_eq_right (by decide)]
    rw [partialDeriv_congr h, partialDeriv_const]
  have hinv : (sphericalMetric P).inverse y
      = Matrix.diagonal fun i => (sphericalDiagonal P i y)⁻¹ := ChartMetric.inverse_ofDiagonal hy
  have hE : Real.exp (nu (y 1) - lam (y 1)) = Real.exp (nu (y 1)) / Real.exp (lam (y 1)) :=
    Real.exp_sub _ _
  have hn : Real.exp (-lam (y 1)) = (Real.exp (lam (y 1)))⁻¹ := Real.exp_neg _
  have e0 := (Real.exp_pos (nu (y 1))).ne'
  have e1 := (Real.exp_pos (lam (y 1))).ne'
  rw [ChartMetric.einstein, ChartMetric.scalarCurvature, hinv, sphericalMetric_toFun,
    ricci_sphericalMetric P hy]
  simp only [h2, h3]
  simp only [htime, hrad, h1 nu hnu y hr, h1 lam hlam y hr,
    show (0 : Fin 4) ≠ 1 by decide, ite_false, ite_true]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, sphericalDiagonal,
      angularTerm, htime, hrad, hE, hn] <;>
    field_simp <;> ring

/-- **The third field equation is the balance of forces**: given the first two, the angular
components say that `p' = -(ε + p) ν'/2`. -/
private theorem angular_iff_balance {κ r : ℝ} (hκ : κ ≠ 0) (hr : r ∈ J)
    (hJ : IsOpen J) (hpos : ∀ r ∈ J, 0 < r) (hnu : ContDiffOn ℝ ∞ nu J)
    (hlam : ContDiffOn ℝ ∞ lam J)
    (h1 : ∀ s ∈ J, Real.exp (-lam s) * deriv lam s / s + (1 - Real.exp (-lam s)) / s ^ 2
      = κ * ε s)
    (h2 : ∀ s ∈ J, Real.exp (-lam s) * (deriv nu s / s + 1 / s ^ 2) - 1 / s ^ 2 = κ * p s) :
    Real.exp (-lam r) * angularTerm nu lam r = κ * p r
      ↔ HasDerivAt p (-(ε r + p r) * deriv nu r / 2) r := by
  have hr0 : r ≠ 0 := (hpos r hr).ne'
  have hnu' : ContDiffOn ℝ ∞ (deriv nu) J := ((contDiffOn_infty_iff_deriv_of_isOpen hJ).1 hnu).2
  have hN := ((hnu.differentiableOn (by simp)).differentiableAt (hJ.mem_nhds hr)).hasDerivAt
  have hN' := ((hnu'.differentiableOn (by simp)).differentiableAt (hJ.mem_nhds hr)).hasDerivAt
  have hL := ((hlam.differentiableOn (by simp)).differentiableAt (hJ.mem_nhds hr)).hasDerivAt
  -- the second equation gives `p` near `r`
  have hp : p =ᶠ[𝓝 r] fun s =>
      κ⁻¹ * (Real.exp (-lam s) * (deriv nu s / s + 1 / s ^ 2) - 1 / s ^ 2) :=
    Filter.eventually_of_mem (hJ.mem_nhds hr) fun s hs => by
      beta_reduce
      rw [h2 s hs, inv_mul_cancel_left₀ hκ]
  have hd : HasDerivAt p (κ⁻¹ * (Real.exp (-lam r) * -deriv lam r
          * (deriv nu r / r + 1 / r ^ 2)
        + Real.exp (-lam r) * (deriv (deriv nu) r / r - deriv nu r / r ^ 2 - 2 / r ^ 3)
        + 2 / r ^ 3)) r := by
    have hsq : HasDerivAt (fun s : ℝ => 1 / s ^ 2) (-(2 / r ^ 3)) r := by
      refine ((hasDerivAt_const r (1 : ℝ)).fun_div (hasDerivAt_pow 2 r)
        (pow_ne_zero 2 hr0)).congr_deriv ?_
      field_simp
      push_cast
      ring
    refine ((((hL.fun_neg.exp).fun_mul ((hN'.fun_div (hasDerivAt_id r) hr0).fun_add hsq)).fun_sub
      hsq).const_mul κ⁻¹ |>.congr_of_eventuallyEq hp).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have key : κ⁻¹ * (Real.exp (-lam r) * -deriv lam r * (deriv nu r / r + 1 / r ^ 2)
          + Real.exp (-lam r) * (deriv (deriv nu) r / r - deriv nu r / r ^ 2 - 2 / r ^ 3)
          + 2 / r ^ 3)
      = -(ε r + p r) * deriv nu r / 2
        + 2 / (κ * r) * (Real.exp (-lam r) * angularTerm nu lam r - κ * p r) := by
    have e1 : ε r = κ⁻¹ * (Real.exp (-lam r) * deriv lam r / r
        + (1 - Real.exp (-lam r)) / r ^ 2) := by
      rw [h1 r hr, inv_mul_cancel_left₀ hκ]
    have e2 : p r = κ⁻¹ * (Real.exp (-lam r) * (deriv nu r / r + 1 / r ^ 2) - 1 / r ^ 2) := by
      rw [h2 r hr, inv_mul_cancel_left₀ hκ]
    rw [e1, e2, angularTerm]
    field_simp
    ring
  have hc : 2 / (κ * r) ≠ 0 := div_ne_zero two_ne_zero (mul_ne_zero hκ hr0)
  constructor
  · intro h3
    refine hd.congr_deriv ?_
    rw [key, h3, sub_self, mul_zero, add_zero]
  · intro h
    have h0 := hd.unique h
    rw [key, add_eq_left, mul_eq_zero] at h0
    exact sub_eq_zero.1 (h0.resolve_left hc)

/-- **Einstein's equation for a static fluid sphere**: two equations for the metric and the balance
of forces in the fluid. -/
theorem satisfiesEinsteinEquation_staticFluid_iff {κ : ℝ} (hκ : κ ≠ 0) :
    SatisfiesEinsteinEquation (sphericalMetric (staticProfile J hJ hpos nu lam hnu hlam)) 0 κ
        (staticFluid (staticProfile J hJ hpos nu lam hnu hlam) ε p)
      ↔ ∀ r ∈ J,
        Real.exp (-lam r) * deriv lam r / r + (1 - Real.exp (-lam r)) / r ^ 2 = κ * ε r ∧
        Real.exp (-lam r) * (deriv nu r / r + 1 / r ^ 2) - 1 / r ^ 2 = κ * p r ∧
        HasDerivAt p (-(ε r + p r) * deriv nu r / 2) r := by
  set P := staticProfile J hJ hpos nu lam hnu hlam with hP
  -- the components at one point
  have key : ∀ y ∈ P.domain,
      ((sphericalMetric P).einstein y - (0 : ℝ) • (sphericalMetric P).toFun y
          = κ • staticFluid P ε p y ↔
        Real.exp (-lam (y 1)) * deriv lam (y 1) / y 1
            + (1 - Real.exp (-lam (y 1))) / y 1 ^ 2 = κ * ε (y 1) ∧
          Real.exp (-lam (y 1)) * (deriv nu (y 1) / y 1 + 1 / y 1 ^ 2) - 1 / y 1 ^ 2
            = κ * p (y 1) ∧
          Real.exp (-lam (y 1)) * angularTerm nu lam (y 1) = κ * p (y 1)) := by
    intro y hy
    have hr : y 1 ^ 2 ≠ 0 := pow_ne_zero 2 (hpos _ hy.2.1).ne'
    have hs : y 1 ^ 2 * Real.sin (y 2) ^ 2 ≠ 0 :=
      mul_ne_zero hr (pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi hy.2.2.1 hy.2.2.2).ne')
    have htime : P.timeExponent y = nu (y 1) := rfl
    have hrad : P.radialExponent y = lam (y 1) := rfl
    rw [zero_smul, sub_zero, einstein_staticProfile hy, staticFluid_eq, ← Matrix.diagonal_smul,
      Matrix.diagonal_eq_diagonal_iff]
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_succ, htime, hrad]
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [show κ * (ε (y 1) * Real.exp (nu (y 1))) = Real.exp (nu (y 1)) * (κ * ε (y 1)) by ring]
      exact mul_right_inj' (Real.exp_pos _).ne'
    · rw [show κ * (p (y 1) * Real.exp (lam (y 1))) = Real.exp (lam (y 1)) * (κ * p (y 1)) by ring]
      exact mul_right_inj' (Real.exp_pos _).ne'
    · rw [show κ * (p (y 1) * y 1 ^ 2) = y 1 ^ 2 * (κ * p (y 1)) by ring,
        show κ * (p (y 1) * (y 1 ^ 2 * Real.sin (y 2) ^ 2))
          = y 1 ^ 2 * Real.sin (y 2) ^ 2 * (κ * p (y 1)) by ring,
        mul_right_inj' hr, mul_right_inj' hs, and_self_iff]
  have hmem : ∀ r ∈ J, ∃ y ∈ P.domain, y 1 = r := fun r hr =>
    ⟨![0, r, Real.pi / 2, 0], ⟨mem_univ _, hr, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩,
      rfl⟩
  constructor
  · intro h
    have h' : ∀ r ∈ J,
        Real.exp (-lam r) * deriv lam r / r + (1 - Real.exp (-lam r)) / r ^ 2 = κ * ε r ∧
          Real.exp (-lam r) * (deriv nu r / r + 1 / r ^ 2) - 1 / r ^ 2 = κ * p r ∧
          Real.exp (-lam r) * angularTerm nu lam r = κ * p r := fun r hr => by
      obtain ⟨y, hy, rfl⟩ := hmem r hr
      exact (key y hy).1 (h y hy)
    exact fun r hr => ⟨(h' r hr).1, (h' r hr).2.1,
      (angular_iff_balance hκ hr hJ hpos hnu hlam (fun s hs => (h' s hs).1)
        fun s hs => (h' s hs).2.1).1 (h' r hr).2.2⟩
  · intro h y hy
    have hr : y 1 ∈ J := hy.2.1
    exact (key y hy).2 ⟨(h _ hr).1, (h _ hr).2.1,
      (angular_iff_balance hκ hr hJ hpos hnu hlam (fun s hs => (h s hs).1)
        fun s hs => (h s hs).2.1).2 (h _ hr).2.2⟩

end PhysicsMath.Astrophysics.RelativisticStars
