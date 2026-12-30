module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Electromagnetism.Magnetostatics.BiotSavart

/-!
# Ampère's law in integral form

For a `C¹` field the circulation around a parallelogram is the flux of the curl through it
(Stokes' theorem). Hence the circulation of the field of a stationary current around any
parallelogram is the current through it, and the circulation of the vector potential is the
magnetic flux.

## Physical assumptions
- **Stationary smooth currents** in vacuum and the law of Biot and Savart (Heaviside–Lorentz units
  with `c = 1`).
- The loops are parallelograms; rectangles are among them.

## Main definitions
- `parallelogramCirculation F p u v`, `parallelogramFlux F p u v`

## Main results
- `circulation_eq_flux_curl`: Stokes' theorem for parallelograms
- `ampere_law`, `flux_eq_circulation_potential`

## References
- J. D. Jackson, *Classical Electrodynamics*, §5.3
-/

@[expose] public section

open MeasureTheory Matrix Set PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Real

namespace PhysicsMath.Electromagnetism.Magnetostatics

variable {F j : Space → Space} {p u v : Space}

/-- The circulation `∮ F · dl` around the parallelogram with the corner `p` and the edges `u` and
`v`, from `p` along `u` first. -/
noncomputable def parallelogramCirculation (F : Space → Space) (p u v : Space) : ℝ :=
  (∫ s in (0 : ℝ)..1, F (p + s • u) ⬝ᵥ u) + (∫ t in (0 : ℝ)..1, F (p + u + t • v) ⬝ᵥ v)
    - (∫ s in (0 : ℝ)..1, F (p + v + s • u) ⬝ᵥ u) - ∫ t in (0 : ℝ)..1, F (p + t • v) ⬝ᵥ v

/-- The flux `∫ F · n dA` through the same parallelogram, with `n dA = (u × v) ds dt`. -/
noncomputable def parallelogramFlux (F : Space → Space) (p u v : Space) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F (p + s • u + t • v) ⬝ᵥ (u ⨯₃ v)

private theorem hasDerivAt_dot_line (hF : ∀ i, ContDiff ℝ 1 fun y => F y i) (q w e : Space)
    (s : ℝ) : HasDerivAt (fun s => F (q + s • w) ⬝ᵥ e)
      (∑ i, (∑ k, w k * partialDeriv k (fun y => F y i) (q + s • w)) * e i) s := by
  unfold dotProduct
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.mul_const ?_ _
  have h1 : HasDerivAt (fun s : ℝ => q + s • w) w s := by
    simpa using ((hasDerivAt_id' s).smul_const w).const_add q
  have h2 := ((hF i).differentiable one_ne_zero (q + s • w)).hasFDerivAt.comp_hasDerivAt s h1
  refine h2.congr_deriv ?_
  rw [fderiv_apply_eq_sum]
  simp only [smul_eq_mul]

/-- **Stokes' theorem** for a parallelogram: `∮ F · dl = ∫ (∇ × F) · n dA`. -/
theorem circulation_eq_flux_curl (hF : ∀ i, ContDiff ℝ 1 fun y => F y i) (p u v : Space) :
    parallelogramCirculation F p u v = parallelogramFlux (curl F) p u v := by
  have hFc : Continuous F := continuous_pi fun i => (hF i).continuous
  have hd : ∀ m i : Fin 3, Continuous (partialDeriv m fun y => F y i) := fun m i =>
    continuous_partialDeriv (hF i)
  have hpt : Continuous fun q : ℝ × ℝ => p + q.1 • u + q.2 • v := by fun_prop
  set D : Space → Space → ℝ × ℝ → ℝ := fun w e q =>
    ∑ i, (∑ k, w k * partialDeriv k (fun y => F y i) (p + q.1 • u + q.2 • v)) * e i with hD
  have hDc : ∀ w e, Continuous (D w e) := fun w e =>
    continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((hd k i).comp hpt)).mul continuous_const
  have hcurl : ∀ s t : ℝ, curl F (p + s • u + t • v) ⬝ᵥ (u ⨯₃ v)
      = D u v (s, t) - D v u (s, t) := by
    intro s t
    simp only [hD, curl, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hi : ∀ w e, IntegrableOn (Function.uncurry fun t s => D w e (s, t))
      (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) 1) := by
    intro w e
    have hc : Continuous (Function.uncurry fun t s => D w e (s, t)) :=
      (hDc w e).comp continuous_swap
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hIc : ∀ w e, Continuous fun t => ∫ s in (0 : ℝ)..1, D w e (s, t) := fun w e =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s => D w e (s, t)) ((hDc w e).comp continuous_swap) _ _
  have hline : ∀ q w e : Space, Continuous fun s : ℝ => F (q + s • w) ⬝ᵥ e := fun q w e =>
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_dot_line hF q w e s).continuousAt
  -- the derivative along `u`, integrated over `s` first
  have h1 : ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, D u v (s, t)
      = (∫ t in (0 : ℝ)..1, F (p + u + t • v) ⬝ᵥ v)
        - ∫ t in (0 : ℝ)..1, F (p + t • v) ⬝ᵥ v := by
    rw [← intervalIntegral.integral_sub ((hline _ _ _).intervalIntegrable _ _)
      ((hline _ _ _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hder : ∀ s : ℝ, HasDerivAt (fun s => F (p + s • u + t • v) ⬝ᵥ v) (D u v (s, t)) s := by
      intro s
      have e : ∀ s : ℝ, p + s • u + t • v = p + t • v + s • u := fun s => by
        rw [add_right_comm]
      simp only [hD, e]
      exact hasDerivAt_dot_line hF _ _ _ s
    have hc : Continuous fun s => D u v (s, t) := (hDc u v).comp (Continuous.prodMk_left t)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => hder s) (hc.intervalIntegrable _ _)
    simpa only [one_smul, zero_smul, add_zero] using h
  -- the derivative along `v`, integrated over `t` first
  have h2 : ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, D v u (s, t)
      = (∫ s in (0 : ℝ)..1, F (p + v + s • u) ⬝ᵥ u)
        - ∫ s in (0 : ℝ)..1, F (p + s • u) ⬝ᵥ u := by
    rw [intervalIntegral_intervalIntegral_swap (hi v u),
      ← intervalIntegral.integral_sub ((hline _ _ _).intervalIntegrable _ _)
        ((hline _ _ _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hder : ∀ t : ℝ, HasDerivAt (fun t => F (p + s • u + t • v) ⬝ᵥ u) (D v u (s, t)) t :=
      fun t => hasDerivAt_dot_line hF _ _ _ t
    have hc : Continuous fun t => D v u (s, t) := (hDc v u).comp (Continuous.prodMk_right s)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => hder t) (hc.intervalIntegrable _ _)
    simpa only [one_smul, zero_smul, add_zero, add_right_comm p (s • u) v] using h
  have h3 : parallelogramFlux (curl F) p u v
      = (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, D u v (s, t))
        - ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, D v u (s, t) := by
    rw [parallelogramFlux, ← intervalIntegral.integral_sub ((hIc u v).intervalIntegrable _ _)
      ((hIc v u).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hc : ∀ w e, Continuous fun s => D w e (s, t) := fun w e =>
      (hDc w e).comp (Continuous.prodMk_left t)
    rw [← intervalIntegral.integral_sub ((hc u v).intervalIntegrable _ _)
      ((hc v u).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun s _ => hcurl s t
  rw [h3, h1, h2, parallelogramCirculation]
  ring

/-- **Ampère's law**: the circulation of the field of a stationary current around a parallelogram
is the current that flows through it. -/
theorem ampere_law (h : SmoothCurrent j) (p u v : Space) :
    parallelogramCirculation (biotSavart j) p u v = parallelogramFlux j p u v := by
  rw [circulation_eq_flux_curl (contDiff_biotSavart h), funext (curl_biotSavart h)]

/-- **The magnetic flux** through a parallelogram is the circulation of the vector potential
around it. -/
theorem flux_eq_circulation_potential (h : SmoothCurrent j) (p u v : Space) :
    parallelogramFlux (biotSavart j) p u v
      = parallelogramCirculation (currentPotential j) p u v := by
  rw [circulation_eq_flux_curl fun i =>
    (contDiff_pi.1 h.contDiff_currentPotential i).of_le one_le_two,
    curl_currentPotential h.toIsStationaryCurrent]

end PhysicsMath.Electromagnetism.Magnetostatics
