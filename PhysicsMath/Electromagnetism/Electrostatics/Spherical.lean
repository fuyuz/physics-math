module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import PhysicsMath.Electromagnetism.Electrostatics.Coulomb
public import PhysicsMath.Electromagnetism.Electrostatics.Uniqueness

/-!
# Spherically symmetric charge distributions

Outside a spherically symmetric charge distribution the potential is that of a point charge with
the total charge at the centre, and inside a spherical cavity of the distribution (a shell) there
is no field (Newton's shell theorem).

## Physical assumptions
- Poisson's equation, through its solution `Electrostatics/Poisson.lean`.
- The charge density is `C²`, has compact support and depends on `|x|` only.

## Main results
- `newtonPotential_isRadial`: the potential of a spherical distribution is spherical
- `potential_outside`: `φ = Q/(4π|x|)` outside the charge
- `potential_inside_shell`, `field_inside_shell`: `φ` is constant inside a shell

## References
- E. M. Purcell, *Electricity and Magnetism*, §1.11
-/

@[expose] public section

open MeasureTheory Filter Set PhysicsMath.Mathematics
open scoped Topology ContDiff Real

namespace PhysicsMath.Electromagnetism.Electrostatics

variable {ρ : Space → ℝ} {R a : ℝ}

/-- `f` depends only on the distance from the origin. -/
def IsRadial (f : Space → ℝ) : Prop :=
  ∀ x y, radius x = radius y → f x = f y

/-- The potential of a spherically symmetric charge distribution is spherically symmetric. -/
theorem newtonPotential_isRadial (hρ : IsRadial ρ) : IsRadial (newtonPotential ρ) := by
  intro x y hxy
  -- the reflection that maps `x` to `y`
  set S := (Submodule.span ℝ {WithLp.toLp 2 x - WithLp.toLp 2 y})ᗮ.reflection with hS
  have hSx : S (WithLp.toLp 2 x) = WithLp.toLp 2 y :=
    Submodule.reflection_sub (by rwa [← radius_eq_norm, ← radius_eq_norm])
  set e : Space → Space := fun t => WithLp.ofLp (S (WithLp.toLp 2 t)) with he
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 3)).comp
      (S.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3)))
  have hemb : MeasurableEmbedding e :=
    (MeasurableEquiv.toLp 2 Space).symm.measurableEmbedding.comp
      (S.toHomeomorph.measurableEmbedding.comp (MeasurableEquiv.toLp 2 Space).measurableEmbedding)
  have hr : ∀ t, radius (e t) = radius t := fun t => by
    rw [radius_eq_norm, radius_eq_norm, he, WithLp.toLp_ofLp, S.norm_map]
  have hsub : ∀ t, y - e t = e (x - t) := fun t => by
    simp only [he, WithLp.toLp_sub, map_sub, hSx, WithLp.ofLp_sub]
  rw [newtonPotential_eq_integral, newtonPotential_eq_integral,
    ← hmp.integral_comp hemb (fun t => newtonKernel t * ρ (y - t))]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have h1 : newtonKernel (e t) = newtonKernel t := by simp only [newtonKernel, hr]
  have h2 : ρ (y - e t) = ρ (x - t) := by rw [hsub]; exact hρ _ _ (hr _)
  simp only [h1, h2]

/-- A point at distance `s` from the origin. -/
theorem radius_single (s : ℝ) (hs : 0 ≤ s) : radius (Pi.single 0 s : Space) = s := by
  simp [radius, radiusSq, Fin.sum_univ_three, Real.sqrt_sq hs]

/-- Far away, a charge distribution looks like a point charge: `|x| φ(x) → Q/4π`. -/
theorem tendsto_radius_mul_newtonPotential (hρ : Continuous ρ) (hρs : HasCompactSupport ρ) :
    Tendsto (fun x => radius x * newtonPotential ρ x) (cocompact Space)
      (𝓝 ((∫ y, ρ y) / (4 * π))) := by
  obtain ⟨R, hR0, hR⟩ := hρs.exists_supportedInRadius
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun x : Space => R / (4 * π * (radius x - R)) * ∫ y, |ρ y|)
      (cocompact Space) (𝓝 0) := by
    rw [← zero_mul (∫ y, |ρ y|)]
    refine Tendsto.mul_const _ (Tendsto.const_div_atTop ?_ R)
    exact (tendsto_atTop_add_const_right _ (-R) tendsto_radius_cocompact).const_mul_atTop
      (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [tendsto_radius_cocompact.eventually_gt_atTop R] with x hx
  have hρi : Integrable ρ := hρ.integrable_of_hasCompactSupport hρs
  have h1 : radius x * newtonPotential ρ x - (∫ y, ρ y) / (4 * π)
      = ∫ y, (radius x * (newtonKernel (x - y) * ρ y) - ρ y / (4 * π)) := by
    rw [integral_sub ((integrable_newtonKernel_sub_mul hρ hρs x).const_mul _) (hρi.div_const _),
      integral_const_mul, integral_div, newtonPotential]
  rw [h1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hρi.abs.const_mul _) (ae_of_all _ fun y => ?_)
  rcases le_or_gt (radius y) R with hy | hy
  swap
  · simp [hR y hy]
  have h2 := sub_le_radius_sub_of_supported hy x
  have h3 : 0 < radius (x - y) := lt_of_lt_of_le (by linarith) h2
  have h4 : |radius x - radius (x - y)| ≤ R := by
    have h5 := radius_sub_le_radius_sub x (x - y)
    have h6 := radius_sub_le_radius_sub (x - y) x
    rw [sub_sub_cancel] at h5
    rw [radius_sub_comm (x - y) x, sub_sub_cancel] at h6
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h7 : radius x * (newtonKernel (x - y) * ρ y) - ρ y / (4 * π)
      = (radius x - radius (x - y)) / (4 * π * radius (x - y)) * ρ y := by
    have := Real.pi_pos.ne'
    have := h3.ne'
    rw [newtonKernel]
    field_simp
  have hπ := Real.pi_pos
  rw [h7, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < 4 * π * radius (x - y))]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h8 : 0 < radius x - R := by linarith
  exact div_le_div₀ hR0.le h4 (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- **Outside a spherical charge distribution** the potential is that of a point charge with the
total charge `Q = ∫ρ` at the centre. -/
theorem potential_outside (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ) (hrad : IsRadial ρ)
    (hR0 : 0 ≤ R) (hR : SupportedInRadius ρ R) {x : Space} (hx : R < radius x) :
    newtonPotential ρ x = coulombPotential (∫ y, ρ y) x := by
  obtain ⟨s, hRs, hsx⟩ := exists_between hx
  have hs : 0 < s := hR0.trans_lt hRs
  set φ := newtonPotential ρ with hφ
  set p : Space := Pi.single 0 s with hp
  have hps : radius p = s := radius_single s hs.le
  have hG : ∀ y : Space, radius y = s → newtonKernel y = (4 * π * s)⁻¹ := fun y hy => by
    rw [newtonKernel, hy, one_div]
  set c := φ p * (4 * π * s) with hc
  set U : Set Space := {y | s < radius y} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_radius
  have hcl : closure U ⊆ {y | s ≤ radius y} :=
    closure_lt_subset_le continuous_const continuous_radius
  have h0 : ∀ y ∈ closure U, y ≠ 0 := fun y hy h => by
    have := hcl hy
    rw [h] at this
    simp only [mem_ofPred_eq, radius_zero] at this
    linarith
  have hφ2 : ContDiff ℝ 2 φ := contDiff_coulombSolution hρ hρs
  have hφh : IsHarmonicOn φ U := by
    refine ⟨hφ2.contDiffOn, fun y hy => ?_⟩
    rw [hφ, laplacian_newtonPotential hρ hρs, hR y (hRs.trans hy), neg_zero]
  have hw : IsHarmonicOn (fun y => φ y + (-c) * newtonKernel y) U :=
    hφh.add_const_mul (isHarmonicOn_newtonKernel.mono fun y hy => h0 y (subset_closure hy)) hUo _
  have hwc : ContinuousOn (fun y => φ y + (-c) * newtonKernel y) (closure U) :=
    hφ2.continuous.continuousOn.add <| continuousOn_const.mul fun y hy =>
      (contDiffAt_newtonKernel (n := 0) (h0 y hy)).continuousAt.continuousWithinAt
  have hfr : EqOn (fun y => φ y + (-c) * newtonKernel y) 0 (frontier U) := by
    intro y hy
    have hys : radius y = s :=
      (frontier_lt_subset_eq continuous_const continuous_radius hy).symm
    have h1 : φ y = φ p := newtonPotential_isRadial hrad y p (by rw [hys, hps])
    have := Real.pi_pos.ne'
    have := hs.ne'
    simp only [hG y hys, h1, hc, Pi.zero_apply]
    field_simp
    ring
  have hlim : Tendsto (fun y => φ y + (-c) * newtonKernel y) (cocompact Space) (𝓝 0) := by
    have h1 : Tendsto newtonKernel (cocompact Space) (𝓝 0) := by
      have h2 := ((tendsto_radius_cocompact (d := 3)).const_mul_atTop
        (by positivity : (0 : ℝ) < 4 * π)).inv_tendsto_atTop
      exact h2.congr fun y => by simp [newtonKernel]
    simpa using (tendsto_coulombSolution hρ.continuous hρs).add (h1.const_mul (-c))
  have hzero := hw.eqOn_zero_of_tendsto hUo hwc hfr (hlim.mono_left inf_le_left)
  -- so `φ = c G` outside the sphere, and `c` is the total charge
  have hφc : ∀ y ∈ U, φ y = c * newtonKernel y := fun y hy => by
    have := hzero hy
    simp only [Pi.zero_apply] at this
    linarith
  have hcQ : c = ∫ y, ρ y := by
    have h1 : Tendsto (fun y => radius y * φ y) (cocompact Space) (𝓝 (c / (4 * π))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_radius_cocompact.eventually_gt_atTop s] with y hy
      have := Real.pi_pos.ne'
      have := (hs.trans hy).ne'
      rw [hφc y hy, newtonKernel]
      field_simp
    have h2 := tendsto_nhds_unique h1 (tendsto_radius_mul_newtonPotential hρ.continuous hρs)
    exact (div_left_inj₀ (by positivity)).1 h2
  rw [hφc x hsx, hcQ, coulombPotential]

/-- **Outside a spherical charge distribution** the field is the Coulomb field of the total
charge. -/
theorem field_outside (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ) (hrad : IsRadial ρ)
    (hR0 : 0 ≤ R) (hR : SupportedInRadius ρ R) {x : Space} (hx : R < radius x) :
    negGrad (newtonPotential ρ) x = coulombField (∫ y, ρ y) x := by
  have hx0 : x ≠ 0 := fun h => by
    rw [h, radius_zero] at hx
    linarith
  have he : newtonPotential ρ =ᶠ[𝓝 x] coulombPotential (∫ y, ρ y) := by
    filter_upwards [(isOpen_lt continuous_const continuous_radius).mem_nhds hx] with y hy
    exact potential_outside hρ hρs hrad hR0 hR hy
  rw [← negGrad_coulombPotential _ hx0]
  funext i
  simp only [negGrad, partialDeriv_congr_of_eventuallyEq he]

/-- **Inside a spherical shell** of charge the potential is constant. -/
theorem potential_inside_shell (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ)
    (hrad : IsRadial ρ) (ha : ∀ y, radius y < a → ρ y = 0) {x : Space} (hx : radius x < a) :
    newtonPotential ρ x = newtonPotential ρ 0 := by
  obtain ⟨s, hxs, hsa⟩ := exists_between hx
  have hs : 0 < s := (radius_nonneg x).trans_lt hxs
  set φ := newtonPotential ρ with hφ
  set p : Space := Pi.single 0 s with hp
  have hps : radius p = s := radius_single s hs.le
  set U : Set Space := {y | radius y < s} with hU
  have hUo : IsOpen U := isOpen_lt continuous_radius continuous_const
  have hUb : Bornology.IsBounded U :=
    (Metric.isBounded_closedBall (x := (0 : Space)) (r := s)).subset fun y hy =>
      mem_closedBall_zero_iff.2 ((norm_le_radius y).trans (le_of_lt hy))
  have hφ2 : ContDiff ℝ 2 φ := contDiff_coulombSolution hρ hρs
  have hφh : IsHarmonicOn φ U := by
    refine ⟨hφ2.contDiffOn, fun y hy => ?_⟩
    rw [hφ, laplacian_newtonPotential hρ hρs, ha y (lt_trans hy hsa), neg_zero]
  have h : EqOn φ (fun _ => φ p) U := by
    refine hφh.eqOn_of_eqOn_frontier ⟨contDiffOn_const, fun y _ => laplacian_const _ y⟩ hUo hUb
      hφ2.continuous.continuousOn continuousOn_const fun y hy => ?_
    have hys : radius y = s := frontier_lt_subset_eq continuous_radius continuous_const hy
    exact newtonPotential_isRadial hrad y p (by rw [hys, hps])
  have h0 : (0 : Space) ∈ U := by simpa [hU] using hs
  rw [h hxs, h h0]

/-- **Inside a spherical shell** of charge there is no field. -/
theorem field_inside_shell (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ) (hrad : IsRadial ρ)
    (ha : ∀ y, radius y < a → ρ y = 0) {x : Space} (hx : radius x < a) :
    negGrad (newtonPotential ρ) x = 0 := by
  have he : newtonPotential ρ =ᶠ[𝓝 x] fun _ => newtonPotential ρ 0 := by
    filter_upwards [(isOpen_lt continuous_radius continuous_const).mem_nhds hx] with y hy
    exact potential_inside_shell hρ hρs hrad ha hy
  funext i
  simp [negGrad, partialDeriv_congr_of_eventuallyEq he]

end PhysicsMath.Electromagnetism.Electrostatics
