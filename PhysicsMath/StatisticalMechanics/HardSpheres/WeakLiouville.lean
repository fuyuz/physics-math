module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import PhysicsMath.StatisticalMechanics.HardSpheres.Liouville

/-!
# The weak form of the Liouville equation for hard spheres

For a test function `φ` of the states that takes the same value before and after every collision,

`d/dt ∫ φ f_t = ∫ (∑ v_i·∇_{x_i} φ) f_t`.

The collisions enter only through the condition on `φ`; this is the Liouville equation with the
collisions as boundary conditions.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`). The initial density `f₀` is any integrable
function on the phase space.

## Main definitions
- `afterCollisions ε y u`: the velocities after all pairs in contact have collided
- `IsCollisionInvariantTest ε φ`: `φ` does not change in collisions
- `freeDerivative φ z = ∑ v_i·∇_{x_i} φ`

## Main results
- `hasDerivAt_integral_mul_density`: the weak Liouville equation

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.KineticTheory
open scoped Topology ContDiff

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ} {ε t : ℝ} {x v : ℝ → Fin N → Space3}

/-- The state with the positions `y` and the velocities `u`. -/
def stateOf (y u : Fin N → Space3) : State N := fun i => (y i, u i)

/-- The velocities after every sphere that is in contact has collided with its partner. -/
noncomputable def afterCollisions (ε : ℝ) (y u : Fin N → Space3) : Fin N → Space3 := by
  classical
  exact fun i => if ∃ j, InContact ε y i j then
    (collide (ε⁻¹ • (y i - y (partner ε y i))) (u i) (u (partner ε y i))).1 else u i

/-- `φ` has the same value before and after collisions: at every position without overlap, and
with contacts of separate pairs only. -/
def IsCollisionInvariantTest (ε : ℝ) (φ : State N → ℝ) : Prop :=
  ∀ y u, (∀ i j, i ≠ j → ε ^ 2 ≤ radiusSq (y i - y j)) → HasBinaryContacts ε y →
    φ (stateOf y (afterCollisions ε y u)) = φ (stateOf y u)

/-- The rate of change `∑ v_i·∇_{x_i} φ` of `φ` in free flight. -/
noncomputable def freeDerivative (φ : State N → ℝ) (z : State N) : ℝ :=
  fderiv ℝ φ z (fun i => ((z i).2, 0))

/-- At a time of contact the velocities are those after the collisions. -/
theorem IsHardSphereMotion.velocity_eq_afterCollisions {T : ℝ} (h : IsHardSphereMotion ε T x v)
    (hε : 0 < ε) (ht : t ∈ Ioc 0 T) {w : Fin N → Space3} (hw : IsIncomingVelocity x v t w)
    (hb : HasBinaryContacts ε (x t)) : v t = afterCollisions ε (x t) w := by
  classical
  funext i
  unfold afterCollisions
  split
  · rename_i hc
    obtain ⟨j, hj⟩ := hc
    rw [hb.partner_eq hj]
    exact congrArg Prod.fst (h.collision hε ht hw (hb.isBinaryContact hj))
  · rename_i hc
    exact h.velocity_of_no_contact t ht w hw i (not_exists.1 hc)

/-- Along a motion the rate of change of a collision invariant test function is that of free
flight, and the function does not jump. -/
private theorem test_along_motion {φ : State N → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hinv : IsCollisionInvariantTest ε φ) (hε : 0 < ε) (hm : IsEternalMotion ε x v)
    (hb : ∀ t, HasBinaryContacts ε (x t)) :
    (∀ t, ∀ᶠ s in 𝓝[≥] t, φ (stateOf (x s) (v s))
        = φ (stateOf (x t + (s - t) • v t) (v t))) ∧
      Continuous fun t => φ (stateOf (x t) (v t)) := by
  -- a window around a time, with the clock shifted
  have hwin : ∀ t : ℝ, IsHardSphereMotion ε 2 (fun r => x (t - 1 + r))
      (fun r => v (t - 1 + r)) := fun t => hm _ _
  have h1 : ∀ t : ℝ, t - 1 + 1 = t := fun t => sub_add_cancel t 1
  have hge : ∀ t : ℝ, Tendsto (fun s => s - (t - 1)) (𝓝[≥] t) (𝓝[≥] 1) := fun t => by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun s (hs : t ≤ s) => show 1 ≤ s - (t - 1) by linarith)
    have := (by fun_prop : Continuous fun s : ℝ => s - (t - 1)).tendsto t
    rw [sub_sub_cancel] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlt : ∀ t : ℝ, Tendsto (fun s => s - (t - 1)) (𝓝[<] t) (𝓝[<] 1) := fun t => by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun s (hs : s < t) => show s - (t - 1) < 1 by linarith)
    have := (by fun_prop : Continuous fun s : ℝ => s - (t - 1)).tendsto t
    rw [sub_sub_cancel] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hright : ∀ t, ∀ᶠ s in 𝓝[≥] t, v s = v t ∧ x s = x t + (s - t) • v t := by
    intro t
    refine ((hge t).eventually ((hwin t).free_after 1 ⟨zero_le_one, one_lt_two⟩)).mono
      fun s hs => ?_
    simp only [add_sub_cancel, h1] at hs
    refine ⟨hs.1, hs.2.trans ?_⟩
    congr 2
    ring
  refine ⟨fun t => (hright t).mono fun s hs => by rw [hs.1, hs.2], ?_⟩
  have hstate : Continuous fun p : (Fin N → Space3) × (Fin N → Space3) => stateOf p.1 p.2 := by
    unfold stateOf
    fun_prop
  have hfree : ∀ (t : ℝ) (u : Fin N → Space3),
      Tendsto (fun s => φ (stateOf (x t + (s - t) • u) u)) (𝓝 t) (𝓝 (φ (stateOf (x t) u))) := by
    intro t u
    have hc : Continuous fun s : ℝ => φ (stateOf (x t + (s - t) • u) u) :=
      hφ.continuous.comp (hstate.comp (Continuous.prodMk (by fun_prop) continuous_const))
    have := hc.tendsto t
    rwa [sub_self, zero_smul, add_zero] at this
  refine continuous_iff_continuousAt.2 fun t => continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
  · have hmem : (1 : ℝ) ∈ Ioc (0 : ℝ) 2 := ⟨one_pos, one_le_two⟩
    obtain ⟨w, hw⟩ := (hwin t).free_before 1 hmem
    have hvt := (hwin t).velocity_eq_afterCollisions hε hmem hw (hb _)
    simp only [h1] at hvt
    have hval : φ (stateOf (x t) (v t)) = φ (stateOf (x t) w) := by
      rw [hvt]
      refine hinv _ _ (fun i j hij => ?_) (hb t)
      have := (hwin t).outside 1 ⟨zero_le_one, one_le_two⟩ i j hij
      simpa only [h1] using this
    have hev : ∀ᶠ s in 𝓝[<] t, φ (stateOf (x t + (s - t) • w) w) = φ (stateOf (x s) (v s)) := by
      refine ((hlt t).eventually hw).mono fun s hs => ?_
      simp only [add_sub_cancel, h1] at hs
      have e : s - (t - 1) - 1 = s - t := by ring
      rw [hs.1, hs.2, e]
    rw [ContinuousWithinAt, hval]
    exact ((hfree t w).mono_left nhdsWithin_le_nhds).congr' hev
  · have hev : ∀ᶠ s in 𝓝[>] t, φ (stateOf (x t + (s - t) • v t) (v t))
        = φ (stateOf (x s) (v s)) :=
      ((hright t).filter_mono (nhdsWithin_mono t Ioi_subset_Ici_self)).mono fun s hs => by
        rw [hs.1, hs.2]
    exact ((hfree t (v t)).mono_left nhdsWithin_le_nhds).congr' hev

private theorem hasDerivAt_free {φ : State N → ℝ} (hφ : ContDiff ℝ 1 φ) (y u : Fin N → Space3)
    (t : ℝ) : HasDerivAt (fun s => φ (stateOf (y + (s - t) • u) u))
      (freeDerivative φ (stateOf y u)) t := by
  have h : HasDerivAt (fun s : ℝ => stateOf (y + (s - t) • u) u) (fun i => (u i, 0)) t := by
    refine hasDerivAt_pi.2 fun i => HasDerivAt.prodMk ?_ (hasDerivAt_const t (u i))
    have := (((hasDerivAt_id t).sub_const t).smul_const (u i)).const_add (y i)
    simpa using this
  have h0 : stateOf (y + (t - t) • u) u = stateOf y u := by
    rw [sub_self, zero_smul, add_zero]
  have hd := (hφ.differentiable one_ne_zero (stateOf (y + (t - t) • u) u)).hasFDerivAt
  have := hd.comp_hasDerivAt t h
  rw [h0] at this
  exact this

/-- **The weak Liouville equation**: for a continuously differentiable test function `φ` with
compact support that does not change in collisions,
`d/dt ∫ φ f_t = ∫ (∑ v_i·∇_{x_i} φ) f_t`. -/
theorem hasDerivAt_integral_mul_density (hε : 0 < ε) {φ : State N → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (hinv : IsCollisionInvariantTest ε φ) {f₀ : State N → ℝ}
    (hfm : Measurable f₀) (hf : IntegrableOn f₀ (phaseSpace ε N)) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ z in phaseSpace ε N, φ z * density ε f₀ t z)
      (∫ z in phaseSpace ε N, freeDerivative φ z * density ε f₀ t₀ z) t₀ := by
  classical
  set μ := volume.restrict (phaseSpace ε N) with hμ
  have hLc : Continuous (freeDerivative φ) := by
    have h1 : Continuous fun z : State N => (fun i => ((z i).2, (0 : Space3)) : State N) := by
      fun_prop
    exact (hφ.continuous_fderiv one_ne_zero).clm_apply h1
  have hLs : HasCompactSupport (freeDerivative φ) := by
    refine (hsupp.fderiv ℝ).mono fun z hz h => hz ?_
    rw [freeDerivative, h]
    rfl
  obtain ⟨C, hC⟩ := hLs.exists_bound_of_continuous hLc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- a motion from every state that has one
  set Good : State N → Prop := fun w => ∃ x v : ℝ → Fin N → Space3, IsEternalMotion ε x v
    ∧ (∀ i, (x 0 i, v 0 i) = w i) ∧ ∀ t, HasBinaryContacts ε (x t) with hGood
  set g : State N → ℝ → ℝ := fun w t =>
    if h : Good w then φ (stateOf (h.choose t) (h.choose_spec.choose t)) else 0 with hg
  have hgood : ∀ᵐ w ∂μ, Good w := by
    rw [hμ, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    refine (ae_exists_isEternalMotion (N := N) hε).mono fun w h hD => ?_
    obtain ⟨x, v, h1, h2, h3, -⟩ := h hD
    exact ⟨x, v, h1, h2, h3⟩
  have hflow : ∀ (t : ℝ) (F : State N → ℝ), ∀ᵐ w ∂μ, ∀ h : Good w,
      F (flow ε t w) = F (stateOf (h.choose t) (h.choose_spec.choose t)) := by
    intro t F
    rw [hμ, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    refine (ae_flow_eq_motion (N := N) hε t).mono fun w hw hD h => ?_
    obtain ⟨h1, h2, -⟩ := h.choose_spec.choose_spec
    refine congrArg F (funext fun i => ?_)
    exact (hw hD _ _ h1 h2).1 i
  -- the integrals in terms of the initial states
  have hchange : ∀ (t : ℝ) (F : State N → ℝ), Measurable F →
      ∫ z, F z * density ε f₀ t z ∂μ = ∫ w, F (flow ε t w) * f₀ w ∂μ := by
    intro t F hF
    have hmp : MeasurePreserving (flow ε t) μ μ := measurePreserving_flow (N := N) hε t
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable]
    · refine integral_congr_ae ?_
      filter_upwards [show ∀ᵐ w ∂μ, flow ε (-t) (flow ε t w) = w by
        rw [hμ, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
        refine (ae_flow_add (N := N) hε (-t) t).mono fun w h hD => ?_
        rw [← h hD, neg_add_cancel, flow_zero]] with w hw
      rw [density, hw]
    · exact (hF.mul (hfm.comp (measurable_flow ε (-t)))).aestronglyMeasurable
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun w => g w t * f₀ w) μ := by
    intro t
    refine AEStronglyMeasurable.congr
      (hφ.continuous.measurable.comp (measurable_flow ε t) |>.mul hfm).aestronglyMeasurable ?_
    filter_upwards [hgood, hflow t φ] with w hw h
    simp only [Pi.mul_apply, Function.comp_apply, hg, dite_eq_left_of_eq_true (eq_true hw), h hw]
  have hbound : ∀ᵐ w ∂μ, ∀ t : ℝ, HasDerivWithinAt (g w)
      (freeDerivative φ (stateOf (if h : Good w then h.choose t else 0)
        (if h : Good w then h.choose_spec.choose t else 0))) (Ici t) t ∧ Continuous (g w) := by
    filter_upwards [hgood] with w hw t
    obtain ⟨h1, -, h3⟩ := hw.choose_spec.choose_spec
    have h := test_along_motion hφ hinv hε h1 h3
    have e : g w = fun t => φ (stateOf (hw.choose t) (hw.choose_spec.choose t)) := by
      funext t
      simp only [hg, dite_eq_left_of_eq_true (eq_true hw)]
    rw [e, dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hw)]
    refine ⟨?_, h.2⟩
    refine (hasDerivAt_free hφ _ _ t).hasDerivWithinAt.congr_of_eventuallyEq (h.1 t) ?_
    rw [sub_self, zero_smul, add_zero]
  have hlip : ∀ᵐ w ∂μ, LipschitzOnWith (Real.nnabs (C * |f₀ w|)) (fun t => g w t * f₀ w)
      univ := by
    filter_upwards [hbound] with w hw
    refine LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
    have key : ∀ a b : ℝ, a ≤ b → ‖g w b - g w a‖ ≤ C * (b - a) := fun a b hab =>
      norm_image_sub_le_of_norm_deriv_right_le_segment (hw a).2.continuousOn
        (fun r _ => (hw r).1) (fun r _ => hC _) b ⟨hab, le_rfl⟩
    have hab : ‖g w a - g w b‖ ≤ C * |a - b| := by
      rcases le_total a b with h | h
      · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
        exact key a b h
      · rw [abs_of_nonneg (sub_nonneg.2 h)]
        exact key b a h
    rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg hC0 (abs_nonneg _)), dist_eq_norm,
      Real.dist_eq, ← sub_mul, norm_mul, Real.norm_eq_abs (f₀ w)]
    refine (mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans_eq ?_
    ring
  have hder : ∀ᵐ w ∂μ, HasDerivAt (fun t => g w t * f₀ w)
      (freeDerivative φ (flow ε t₀ w) * f₀ w) t₀ := by
    have hsep : ∀ᵐ w ∂μ, flow ε t₀ w ∈ separated ε N := by
      rw [hμ, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
      exact ae_flow_mem hε t₀
    filter_upwards [hgood, hsep, hflow t₀ (freeDerivative φ), hflow t₀ (fun z =>
      if z ∈ separated ε N then 1 else 0)] with w hw hs hF hS
    refine HasDerivAt.mul_const ?_ _
    rw [hF hw]
    obtain ⟨h1, -, h3⟩ := hw.choose_spec.choose_spec
    set x := hw.choose with hx
    set v := hw.choose_spec.choose with hv
    have hsep' : stateOf (x t₀) (v t₀) ∈ separated ε N := by
      have := hS hw
      rw [ite_eq_left hs] at this
      by_contra h
      rw [ite_eq_right h] at this
      exact one_ne_zero this
    have e : g w = fun t => φ (stateOf (x t) (v t)) := by
      funext t
      simp only [hg, dite_eq_left_of_eq_true (eq_true hw), hx, hv]
    rw [e]
    -- no spheres touch at `t₀`, so the motion is free on both sides
    have hwin : IsHardSphereMotion ε 2 (fun r => x (t₀ - 1 + r)) (fun r => v (t₀ - 1 + r)) :=
      h1 _ _
    have h11 : t₀ - 1 + 1 = t₀ := sub_add_cancel t₀ 1
    have hmem : (1 : ℝ) ∈ Ioc (0 : ℝ) 2 := ⟨one_pos, one_le_two⟩
    obtain ⟨u, hu⟩ := hwin.free_before 1 hmem
    have hvu : v t₀ = u := by
      have h : (fun r => v (t₀ - 1 + r)) 1 = u := funext fun i =>
        hwin.velocity_of_no_contact 1 hmem u hu i fun j hc => by
          simp only [h11] at hc
          exact (hsep' i j hc.1).ne' hc.2
      simpa only [h11] using h
    have hfree : ∀ᶠ s in 𝓝 t₀, x s = x t₀ + (s - t₀) • v t₀ ∧ v s = v t₀ := by
      rw [← nhdsLT_sup_nhdsGE t₀, eventually_sup]
      constructor
      · have hlt : Tendsto (fun s => s - (t₀ - 1)) (𝓝[<] t₀) (𝓝[<] 1) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (eventually_mem_nhdsWithin.mono fun s (hs : s < t₀) =>
              show s - (t₀ - 1) < 1 by linarith)
          have := (by fun_prop : Continuous fun s : ℝ => s - (t₀ - 1)).tendsto t₀
          rw [sub_sub_cancel] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine (hlt.eventually hu).mono fun s hs => ?_
        simp only [add_sub_cancel, h11] at hs
        have e : s - (t₀ - 1) - 1 = s - t₀ := by ring
        rw [hvu, ← e]
        exact ⟨hs.2, hs.1⟩
      · have hge : Tendsto (fun s => s - (t₀ - 1)) (𝓝[≥] t₀) (𝓝[≥] 1) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (eventually_mem_nhdsWithin.mono fun s (hs : t₀ ≤ s) =>
              show 1 ≤ s - (t₀ - 1) by linarith)
          have := (by fun_prop : Continuous fun s : ℝ => s - (t₀ - 1)).tendsto t₀
          rw [sub_sub_cancel] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine (hge.eventually (hwin.free_after 1 ⟨zero_le_one, one_lt_two⟩)).mono fun s hs => ?_
        simp only [add_sub_cancel, h11] at hs
        have e : s - (t₀ - 1) - 1 = s - t₀ := by ring
        rw [← e]
        exact ⟨hs.2, hs.1⟩
    refine (hasDerivAt_free hφ (x t₀) (v t₀) t₀).congr_of_eventuallyEq
      (hfree.mono fun s hs => ?_)
    show φ (stateOf (x s) (v s)) = φ (stateOf (x t₀ + (s - t₀) • v t₀) (v t₀))
    rw [hs.1, hs.2]
  have h0 : Integrable (fun w => g w t₀ * f₀ w) μ := by
    obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuous hφ.continuous
    refine hf.bdd_mul (c := B) ?_ ?_
    · refine AEStronglyMeasurable.congr
        (hφ.continuous.measurable.comp (measurable_flow ε t₀)).aestronglyMeasurable ?_
      filter_upwards [hgood, hflow t₀ φ] with w hw h
      simp only [Function.comp_apply, hg, dite_eq_left_of_eq_true (eq_true hw), h hw]
    · filter_upwards [hgood] with w hw
      simp only [hg, dite_eq_left_of_eq_true (eq_true hw)]
      exact hB _
  have hmain := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ)
    (F := fun t w => g w t * f₀ w) (F' := fun w => freeDerivative φ (flow ε t₀ w) * f₀ w)
    (x₀ := t₀) (bound := fun w => C * |f₀ w|) univ_mem
    (Eventually.of_forall hmeas) h0
    ((hLc.measurable.comp (measurable_flow ε t₀)).mul hfm).aestronglyMeasurable hlip
    (hf.abs.const_mul C) hder
  have e1 : (fun t => ∫ z, φ z * density ε f₀ t z ∂μ) = fun t => ∫ w, g w t * f₀ w ∂μ := by
    funext t
    rw [hchange t φ hφ.continuous.measurable]
    refine integral_congr_ae ?_
    filter_upwards [hgood, hflow t φ] with w hw h
    simp only [hg, dite_eq_left_of_eq_true (eq_true hw), h hw]
  rw [e1, hchange t₀ _ hLc.measurable]
  exact hmain.2

end PhysicsMath.StatisticalMechanics.HardSpheres
