module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PhysicsMath.Mathematics.Radius

/-!
# The surface measure of the unit sphere in `Fin d → ℝ`

Mathlib's surface measure `Measure.toSphere` lives on the unit sphere of a normed space; the norm
of `Fin d → ℝ` is the maximum norm. Here it is taken on `EuclideanSpace` and moved to
`Fin d → ℝ`, as a measure on the whole space that is concentrated on the Euclidean unit sphere
`n ⬝ᵥ n = 1`. Pure mathematics; no physical assumption is used.

## Main definitions
- `sphereMeasure d`: the surface measure `dn` of the unit sphere

## Main results
- `ae_dotProduct_self_eq_one`: it is concentrated on the unit sphere
- `measurePreserving_neg_sphereMeasure`: it is invariant under `n ↦ -n`
- `mem_of_ae_sphereMeasure`: a closed set of full measure contains every unit vector
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped Pointwise Topology

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- The surface measure of the unit sphere `n ⬝ᵥ n = 1`, as a measure on `Fin d → ℝ`. -/
noncomputable def sphereMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).map
    fun n : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => WithLp.ofLp (n : EuclideanSpace ℝ (Fin d))

theorem measurable_ofLp_sphere :
    Measurable fun n : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      WithLp.ofLp (n : EuclideanSpace ℝ (Fin d)) :=
  ((PiLp.continuous_ofLp 2 fun _ : Fin d => ℝ).comp continuous_subtypeVal).measurable

instance : IsFiniteMeasure (sphereMeasure d) := by
  unfold sphereMeasure; infer_instance

private theorem dotProduct_ofLp_sphere (n : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    WithLp.ofLp (n : EuclideanSpace ℝ (Fin d))
      ⬝ᵥ WithLp.ofLp (n : EuclideanSpace ℝ (Fin d)) = 1 := by
  have h : ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere n, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq] at h
  simpa only [dotProduct, sq] using h

/-- The surface measure is concentrated on the unit sphere. -/
theorem ae_dotProduct_self_eq_one : ∀ᵐ n ∂sphereMeasure d, n ⬝ᵥ n = 1 := by
  have hS : MeasurableSet {n : Fin d → ℝ | n ⬝ᵥ n = 1} :=
    (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const).measurableSet
  exact (ae_map_iff measurable_ofLp_sphere.aemeasurable hS).2
    (Filter.Eventually.of_forall dotProduct_ofLp_sphere)

/-- A closed set of full surface measure contains every unit vector. -/
theorem mem_of_ae_sphereMeasure {S : Set (Fin d → ℝ)} (hS : IsClosed S)
    (h : ∀ᵐ n ∂sphereMeasure d, n ∈ S) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) : n ∈ S := by
  have hc : Continuous fun n : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      WithLp.ofLp (n : EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuous_ofLp 2 fun _ : Fin d => ℝ).comp continuous_subtypeVal
  have h' := (ae_map_iff measurable_ofLp_sphere.aemeasurable hS.measurableSet).1 h
  have hmem : WithLp.toLp 2 n ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    have h2 : ‖WithLp.toLp 2 n‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [dotProduct, sq] using hn
    have h3 := norm_nonneg (WithLp.toLp 2 n)
    rw [mem_sphere_zero_iff_norm]
    nlinarith
  have hcl : IsClosed ((fun n : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      WithLp.ofLp (n : EuclideanSpace ℝ (Fin d))) ⁻¹' S) := hS.preimage hc
  have huniv := (hcl.ae_eq_univ_iff_eq
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)).1
    (ae_eq_univ.2 h')
  have := huniv.symm ▸ mem_univ (⟨_, hmem⟩ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  simpa using this

/-- The Euclidean unit sphere of `Fin d → ℝ` is compact. -/
theorem isCompact_setOf_dotProduct_self_eq_one :
    IsCompact {n : Fin d → ℝ | n ⬝ᵥ n = 1} := by
  refine isCompact_of_isClosed_isBounded
    (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const)
    ((isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := 1)).subset fun n hn => ?_)
  rw [mem_closedBall_zero_iff]
  refine (norm_le_radius n).trans ?_
  rw [radius, radiusSq_eq_dotProduct, show n ⬝ᵥ n = 1 from hn, Real.sqrt_one]

/-- An integral over the unit sphere is continuous in a parameter `x₀` if the integrand is
continuous on a neighbourhood of `{x₀} × sphere`. -/
theorem continuousAt_integral_sphereMeasure {X G : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : X × (Fin d → ℝ) → G} {U : Set (X × (Fin d → ℝ))} (hU : IsOpen U)
    (hF : ContinuousOn F U) {x₀ : X} (h0 : ∀ n : Fin d → ℝ, n ⬝ᵥ n = 1 → (x₀, n) ∈ U) :
    ContinuousAt (fun x => ∫ n, F (x, n) ∂sphereMeasure d) x₀ := by
  set S : Set (Fin d → ℝ) := {n | n ⬝ᵥ n = 1} with hS
  have hSc : IsCompact S := isCompact_setOf_dotProduct_self_eq_one
  have htube : ∀ᶠ x in 𝓝 x₀, ∀ n ∈ S, (x, n) ∈ U :=
    hSc.eventually_forall_of_forall_eventually fun n hn => hU.mem_nhds (h0 n hn)
  obtain ⟨V, hV, hVU, hVc⟩ := local_compact_nhds htube
  obtain ⟨C, hC⟩ := (hVc.prod hSc).exists_bound_of_continuousOn
    (hF.mono fun p hp => hVU hp.1 p.2 hp.2)
  have hae : ∀ᵐ n ∂sphereMeasure d, n ∈ S := ae_dotProduct_self_eq_one
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · filter_upwards [htube] with x hx
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    refine ContinuousOn.aestronglyMeasurable ?_ hSc.isClosed.measurableSet
    exact hF.comp (continuous_const.prodMk continuous_id).continuousOn hx
  · filter_upwards [hV] with x hx
    exact hae.mono fun n hn => hC (x, n) ⟨hx, hn⟩
  · filter_upwards [hae] with n hn
    exact (hF.continuousAt (hU.mem_nhds (h0 n hn))).comp (f := fun x => (x, n))
      (continuous_id.prodMk continuous_const).continuousAt

/-- The surface measure is invariant under `n ↦ -n`. -/
theorem measurePreserving_neg_sphereMeasure :
    MeasurePreserving (fun n : Fin d → ℝ => -n) (sphereMeasure d) (sphereMeasure d) := by
  refine ⟨measurable_neg, ?_⟩
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere with hμ
  have hneg : Measurable fun n : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => -n :=
    continuous_neg.measurable
  have h : μ.map (fun n => -n) = μ := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hneg hs, hμ, Measure.toSphere_apply' _ (hneg hs),
      Measure.toSphere_apply' _ hs]
    have himg : ((↑) : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)) ''
        ((fun n => -n) ⁻¹' s) = -(((↑) : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → _) '' s) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨-y, hy, by simp⟩
      · rintro ⟨y, hy, hxy⟩
        refine ⟨-y, by simpa using hy, ?_⟩
        rw [coe_neg_sphere, hxy, neg_neg]
    have hsmul : ∀ (A : Set ℝ) (B : Set (EuclideanSpace ℝ (Fin d))), A • -B = -(A • B) := by
      intro A B
      simp only [← image2_smul, ← image_neg_eq_neg, image2_image_right, image_image2, smul_neg]
    have hpre : ∀ A : Set (EuclideanSpace ℝ (Fin d)), volume (-A) = volume A := fun A => by
      have h := (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))).measurePreserving
      exact h.measure_preimage_emb
        (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding A
    rw [himg, hsmul, hpre]
  unfold sphereMeasure
  rw [Measure.map_map measurable_neg measurable_ofLp_sphere]
  have hcomp : ((fun n : Fin d → ℝ => -n) ∘
      fun n : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => WithLp.ofLp (n : EuclideanSpace ℝ (Fin d)))
      = (fun n : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
          WithLp.ofLp (n : EuclideanSpace ℝ (Fin d))) ∘
        fun n : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => -n := by
    funext n
    simp
  rw [hcomp, ← Measure.map_map measurable_ofLp_sphere hneg, ← hμ, h]

/-- `∫ n_i dn = 0`. -/
theorem integral_sphereMeasure_apply (i : Fin d) : ∫ n, n i ∂sphereMeasure d = 0 := by
  have h := (measurePreserving_neg_sphereMeasure (d := d)).integral_comp
    (MeasurableEquiv.neg _).measurableEmbedding fun n : Fin d → ℝ => n i
  simp only [Pi.neg_apply, integral_neg] at h
  exact CharZero.neg_eq_self_iff.1 h

end PhysicsMath.Mathematics
