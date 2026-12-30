module

public import PhysicsMath.ClassicalFieldTheory.Vortices.RadialBound

/-!
# A global string has no finite energy

Without a gauge field, `A = 0`, the energy density of the field `φ = f(r) e^{iNθ}` contains
`N² f²/(2 r²)`, which is not integrable in the plane if `f` does not tend to zero. For `f ≥ 1/2`
beyond the radius `r₀` the energy per length in `r₀ ≤ r ≤ R` is at least `(π/4) N² log(R/r₀)`.

## Physical assumptions
The energy of the field (see `Fields.lean`), without a gauge field, is an input that describes the
system.

## Main results
- `le_integral_annulus_globalString`: the logarithmic lower bound
- `not_integrable_globalString`: the energy density is not integrable over the plane

## Not covered
Existence of global vortex solutions, and the interaction between them.

## References
- T. W. B. Kibble, *Topology of cosmic domains and strings*, J. Phys. A **9**, 1387 (1976),
  doi 10.1088/0305-4470/9/8/029
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology Real

namespace PhysicsMath.ClassicalFieldTheory.Vortices

variable {N : ℕ} {f : ℝ → ℝ} {β r₀ R : ℝ}

/-- Without a gauge field the energy density of the ansatz is at least `N²/(8 r²)` where
`f ≥ 1/2`. -/
private theorem le_vortexDensity_global (hβ : 0 ≤ β) {x : Fin 2 → ℝ} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ f (radius x)) (hh : 1 / 2 ≤ f (radius x)) :
    N ^ 2 / 8 * (radius x ^ 2)⁻¹
      ≤ vortexDensity β (vortexPotential N fun _ => 0) (vortexField N f) x := by
  have hr := radius_pos hx
  rw [vortexDensity_vortexField β hx hf (differentiableAt_const _), radialDensity, sub_zero,
    mul_one]
  have h1 : (N : ℝ) ^ 2 / 4 * (radius x ^ 2)⁻¹ ≤ (N * f (radius x) / radius x) ^ 2 := by
    have h2 : (1 : ℝ) / 4 ≤ f (radius x) ^ 2 := by nlinarith
    rw [div_pow, mul_pow, div_eq_mul_inv ((N : ℝ) ^ 2 * f (radius x) ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg (N : ℝ)]
  have h3 : 0 ≤ β / 4 * (1 - f (radius x) ^ 2) ^ 2 := by positivity
  linarith [sq_nonneg (deriv f (radius x)), sq_nonneg (N * deriv (fun _ => (0 : ℝ)) (radius x)
    / radius x)]

/-- **The energy of a global string grows like the logarithm of the size**: if `f ≥ 1/2` for
`r ≥ r₀`, the energy per length in `r₀ ≤ r ≤ R` is at least `(π/4) N² log(R/r₀)`. -/
theorem le_integral_annulus_globalString (hβ : 0 ≤ β) (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hh : ∀ r, r₀ ≤ r → 1 / 2 ≤ f r) :
    π / 4 * N ^ 2 * Real.log (R / r₀)
      ≤ ∫ x in {x : Fin 2 → ℝ | radius x ∈ Icc r₀ R},
        vortexDensity β (vortexPotential N fun _ => 0) (vortexField N f) x := by
  set A : Set (Fin 2 → ℝ) := {x | radius x ∈ Icc r₀ R} with hA
  have hAm : MeasurableSet A := continuous_radius.measurable measurableSet_Icc
  have hd : ∀ r, 0 < r → DifferentiableAt ℝ f r := fun r hr =>
    (hf.differentiableOn one_ne_zero r hr).differentiableAt (Ioi_mem_nhds hr)
  have hne : ∀ x ∈ A, x ≠ 0 := fun x hx h => by
    have : r₀ ≤ radius x := hx.1
    rw [h, radius_zero] at this
    exact absurd this (not_le.2 hr₀)
  have hAc : IsCompact A := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_radius) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := R)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    exact (norm_le_radius x).trans hx.2
  -- the density of the ansatz, continuous on the annulus
  set D : (Fin 2 → ℝ) → ℝ := fun x => radialDensity β N f (fun _ => 0) (radius x) / 2 with hD
  have hmaps : MapsTo radius A (Ioi 0) := fun x hx => hr₀.trans_le hx.1
  have hDc : ContinuousOn D A := by
    have h1 : ContinuousOn (fun r => radialDensity β N f (fun _ => 0) r / 2) (Ioi 0) := by
      have hfc := hf.continuousOn
      have hdc := hf.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
      have h0 : ∀ r ∈ Ioi (0 : ℝ), r ≠ 0 := fun r hr => hr.out.ne'
      simp only [radialDensity, deriv_const, mul_zero, zero_div, sub_zero, mul_one]
      refine (((hdc.pow 2).add (ContinuousOn.pow ?_ 2)).add continuousOn_const |>.add
        (by fun_prop)).div_const 2
      exact (continuousOn_const.mul hfc).div continuousOn_id h0
    exact h1.comp continuous_radius.continuousOn hmaps
  have heq : EqOn (vortexDensity β (vortexPotential N fun _ => 0) (vortexField N f)) D A :=
    fun x hx => vortexDensity_vortexField β (hne x hx) (hd _ (hmaps hx))
      (differentiableAt_const _)
  have hg : ContinuousOn (fun x : Fin 2 → ℝ => N ^ 2 / 8 * (radius x ^ 2)⁻¹) A :=
    continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx =>
      pow_ne_zero 2 (hmaps hx).out.ne')
  have hle : ∫ x in A, N ^ 2 / 8 * (radius x ^ 2)⁻¹
      ≤ ∫ x in A, vortexDensity β (vortexPotential N fun _ => 0) (vortexField N f) x := by
    refine setIntegral_mono_on (hg.integrableOn_compact hAc)
      ((hDc.integrableOn_compact hAc).congr_fun heq.symm hAm) hAm fun x hx => ?_
    exact le_vortexDensity_global hβ (hne x hx) (hd _ (hmaps hx)) (hh _ hx.1)
  refine le_trans (le_of_eq ?_) hle
  have hind : A.indicator (fun x => (N : ℝ) ^ 2 / 8 * (radius x ^ 2)⁻¹)
      = fun x => (Icc r₀ R).indicator (fun r => (N : ℝ) ^ 2 / 8 * (r ^ 2)⁻¹) (radius x) := rfl
  have hrad : ∫ r in Ioi (0 : ℝ), r • (Icc r₀ R).indicator (fun r => (N : ℝ) ^ 2 / 8 * (r ^ 2)⁻¹) r
      = N ^ 2 / 8 * Real.log (R / r₀) := by
    have h1 : ∫ r in Ioi (0 : ℝ), r • (Icc r₀ R).indicator (fun r => (N : ℝ) ^ 2 / 8 * (r ^ 2)⁻¹) r
        = ∫ r in Ioi (0 : ℝ), (Icc r₀ R).indicator (fun r => (N : ℝ) ^ 2 / 8 * r⁻¹) r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      by_cases hrR : r ∈ Icc r₀ R
      · simp only [indicator_of_mem hrR, smul_eq_mul]
        field_simp
      · simp only [indicator_of_notMem hrR, smul_zero]
    have h2 : Ioi (0 : ℝ) ∩ Icc r₀ R = Icc r₀ R :=
      inter_eq_right.2 fun r hr => hr₀.trans_le hr.1
    rw [h1, setIntegral_indicator measurableSet_Icc, h2, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hr₀ (hr₀.trans_le hR)]
  rw [← integral_indicator hAm, hind,
    integral_comp_radius_fin_two ((Icc r₀ R).indicator fun r => (N : ℝ) ^ 2 / 8 * (r ^ 2)⁻¹), hrad,
    smul_eq_mul]
  ring

/-- **A global string has no finite energy per length**: the energy density is not integrable over
the plane. -/
theorem not_integrable_globalString (hβ : 0 ≤ β) (hN : N ≠ 0) (hr₀ : 0 < r₀)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hh : ∀ r, r₀ ≤ r → 1 / 2 ≤ f r) :
    ¬Integrable (vortexDensity β (vortexPotential N fun _ => 0) (vortexField N f)) := by
  intro hint
  set E := ∫ x, vortexDensity β (vortexPotential N fun _ => 0) (vortexField N f) x with hE
  have hlim : Tendsto (fun R => π / 4 * N ^ 2 * Real.log (R / r₀)) atTop atTop := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    exact (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hr₀)).const_mul_atTop
      (by positivity)
  obtain ⟨R, hR, hR'⟩ := ((hlim.eventually_gt_atTop E).and (eventually_ge_atTop r₀)).exists
  refine absurd hR (not_lt.2 ((le_integral_annulus_globalString hβ hr₀ hR' hf hh).trans ?_))
  exact setIntegral_le_integral hint (Eventually.of_forall fun x => vortexDensity_nonneg hβ)

end PhysicsMath.ClassicalFieldTheory.Vortices
