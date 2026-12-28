module

public import Mathlib.Dynamics.Ergodic.Conservative
public import PhysicsMath.ClassicalMechanics.Hamiltonian.Liouville

/-!
# Zermelo's objection: no function of the microscopic state can increase

If a motion preserves a finite measure and a measurable function `S` of the state never
decreases along it, then `S` is constant along almost every orbit. So no function of the
microscopic state can play the role of the entropy. With Poincaré's recurrence theorem, this is
applied to Hamiltonian motion on a region of phase space of finite volume that the motion does
not leave: almost every state returns arbitrarily close to where it started.

## Physical assumptions
None beyond those of the results used: for the Hamiltonian case Hamilton's equations, with a flow
as in `Hamiltonian/Liouville.lean`, and a measurable region `D` of finite volume that the flow
map at the time `t` sends into itself. The map at one time `t` is applied repeatedly (discrete
time).

## Main results
- `ae_comp_eq_of_ae_le_comp`: a function that does not decrease is constant along the motion
- `ae_comp_eq_of_hamiltonFlow`: the same for Hamiltonian motion
- `ae_frequently_hamiltonFlow_mem`: recurrence

## Not covered
The recurrence time. Functions of a probability distribution on the states, or of a coarse
description, can increase (`MultibakerDiffusion`).

## References
- E. Zermelo, *Ueber einen Satz der Dynamik und die mechanische Wärmetheorie*, Ann. Phys.
  **293**, 485 (1896)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.Irreversibility

open PhysicsMath.ClassicalMechanics

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {T : α → α} {S : α → ℝ}

/-- **No function of the state can increase**: if `T` preserves a finite measure and
`S (T x) ≥ S x` for almost every `x`, then `S (T x) = S x` for almost every `x`. -/
theorem ae_comp_eq_of_ae_le_comp [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hS : Measurable S) (h : ∀ᵐ x ∂μ, S x ≤ S (T x)) : ∀ᵐ x ∂μ, S (T x) = S x := by
  have key : ∀ q : ℚ, ∀ᵐ x ∂μ, (q : ℝ) < S (T x) → (q : ℝ) < S x := by
    intro q
    set A : Set α := {x | (q : ℝ) < S x} with hA
    have hAm : MeasurableSet A := measurableSet_lt measurable_const hS
    have hsub : A ≤ᵐ[μ] T ⁻¹' A := h.mono fun x hx (hq : (q : ℝ) < S x) => hq.trans_le hx
    have heq : A =ᵐ[μ] T ⁻¹' A :=
      ae_eq_of_ae_subset_of_measure_ge hsub (hT.measure_preimage hAm.nullMeasurableSet).le
        hAm.nullMeasurableSet (measure_ne_top _ _)
    exact heq.mem_iff.mono fun x hx => hx.2
  filter_upwards [h, ae_all_iff.2 key] with x hx hq
  refine le_antisymm (le_of_not_gt fun hlt => ?_) hx
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
  exact (hq q h2).not_gt h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace (Phase E)] [BorelSpace (Phase E)]
variable {H : Hamiltonian E} {U D : Set (Phase E)} {I : Set ℝ} {φ : ℝ → Phase E → Phase E}
variable {t : ℝ} {ν : Measure (Phase E)} [ν.IsAddHaarMeasure]

open Classical in
/-- The flow map at the time `t`, continued by the identity outside of an invariant region,
preserves the volume of the region. -/
private theorem measurePreserving_piecewise_flow (h : IsHamiltonFlow H U I φ) (ht : t ∈ I)
    (hD : MeasurableSet D) (hDU : D ⊆ U) (hinv : MapsTo (φ t) D D) (hfin : ν D ≠ ∞) :
    MeasurePreserving (D.piecewise (φ t) id) (ν.restrict D) (ν.restrict D) := by
  have hcont : ContinuousOn (φ t) D := fun x hx =>
    (h.differentiableAt ht (hDU hx)).continuousAt.continuousWithinAt
  have hm : Measurable (D.piecewise (φ t) id) := by
    refine measurable_of_restrict_of_restrict_compl hD ?_ ?_
    · have : D.domRestrict (D.piecewise (φ t) id) = D.domRestrict (φ t) := by
        funext x
        exact piecewise_eq_of_mem _ _ _ x.2
      rw [this]
      exact (continuousOn_iff_continuous_domRestrict.1 hcont).measurable
    · have : Dᶜ.domRestrict (D.piecewise (φ t) id) = Subtype.val := by
        funext x
        exact piecewise_eq_of_notMem _ _ _ x.2
      rw [this]
      exact measurable_subtypeVal
  have himage : φ t '' D =ᵐ[ν] D := by
    have := FiniteDimensional.proper_real (Phase E)
    have hsub : φ t '' D ⊆ D := hinv.image_subset
    refine ae_eq_of_subset_of_measure_ge hsub (h.measure_image ν ht hD hDU).ge ?_ hfin
    exact (hD.image_of_continuousOn_injOn hcont ((h.injOn ht).mono hDU)).nullMeasurableSet
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  have hpre : D.piecewise (φ t) id ⁻¹' s ∩ D = D ∩ φ t ⁻¹' s := by
    ext x
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by rwa [piecewise_eq_of_mem _ _ _ h2] at h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [piecewise_eq_of_mem _ _ _ h1], h1⟩
  have hsub : D ∩ φ t ⁻¹' s ⊆ U := inter_subset_left.trans hDU
  have hcm : MeasurableSet (D ∩ φ t ⁻¹' s) := by
    rw [← hpre]
    exact (hm hs).inter hD
  have himg : φ t '' (D ∩ φ t ⁻¹' s) = φ t '' D ∩ s := image_inter_preimage _ _ _
  rw [hpre, ← h.measure_image ν ht hcm hsub, himg, inter_comm s D]
  exact measure_congr (himage.inter EventuallyEqSet.rfl)

/-- **Zermelo's objection for Hamiltonian motion**: on an invariant region of finite volume, a
function of the state that does not decrease from time `0` to time `t` does not change. -/
theorem ae_comp_eq_of_hamiltonFlow (h : IsHamiltonFlow H U I φ) (ht : t ∈ I)
    (hD : MeasurableSet D) (hDU : D ⊆ U) (hinv : MapsTo (φ t) D D) (hfin : ν D ≠ ∞)
    {S : Phase E → ℝ} (hS : Measurable S) (hle : ∀ᵐ x ∂ν.restrict D, S x ≤ S (φ t x)) :
    ∀ᵐ x ∂ν.restrict D, S (φ t x) = S x := by
  classical
  have : IsFiniteMeasure (ν.restrict D) := isFiniteMeasure_restrict.2 hfin
  have hae : ∀ᵐ x ∂ν.restrict D, D.piecewise (φ t) id x = φ t x :=
    (ae_restrict_mem hD).mono fun x hx => piecewise_eq_of_mem _ _ _ hx
  have := ae_comp_eq_of_ae_le_comp
    (measurePreserving_piecewise_flow h ht hD hDU hinv hfin) hS
    (by filter_upwards [hle, hae] with x h1 h2 using by rwa [h2])
  filter_upwards [this, hae] with x h1 h2
  rwa [h2] at h1

/-- **Poincaré recurrence for Hamiltonian motion**: in an invariant region of finite volume,
almost every state returns again and again to every neighbourhood of itself. -/
theorem ae_frequently_hamiltonFlow_mem (h : IsHamiltonFlow H U I φ) (ht : t ∈ I)
    (hD : MeasurableSet D) (hDU : D ⊆ U) (hinv : MapsTo (φ t) D D) (hfin : ν D ≠ ∞) :
    ∀ᵐ x ∂ν.restrict D, ∀ s ∈ 𝓝 x, ∃ᶠ n in atTop, (φ t)^[n] x ∈ s := by
  classical
  have : IsFiniteMeasure (ν.restrict D) := isFiniteMeasure_restrict.2 hfin
  have hc := (measurePreserving_piecewise_flow h ht hD hDU hinv hfin).conservative
  filter_upwards [hc.ae_frequently_mem_of_mem_nhds, ae_restrict_mem hD] with x hx hxD s hs
  have hiter : ∀ n, (D.piecewise (φ t) id)^[n] x = (φ t)^[n] x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        piecewise_eq_of_mem _ _ _ (hinv.iterate n hxD)]
  simpa only [hiter] using hx s hs

end PhysicsMath.StatisticalMechanics.Irreversibility
