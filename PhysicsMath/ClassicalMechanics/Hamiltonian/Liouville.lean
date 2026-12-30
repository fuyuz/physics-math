module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Function.Jacobian
public import PhysicsMath.ClassicalMechanics.Hamiltonian.Evolution
public import PhysicsMath.Mathematics.DetDerivative

/-!
# Liouville's theorem

The Hamiltonian vector field has divergence zero, and the flow of Hamilton's equations preserves
the volume of phase space. No physical assumption is used.

The flow `φ t x`, the state at time `t` that starts in `x` at time `0`, is given, on an open set
`U` of initial states and an open interval `I` of times around `0` (`IsHamiltonFlow`). The
assumption on its regularity is that it is `C²` in `(t, x)` jointly; this is what is needed to
exchange the derivatives in `t` and in `x`. It is true for a `C³` Hamiltonian, but that is not
proved here. That the flow is injective is not assumed: it follows from the uniqueness of
solutions.

The volume is any additive Haar measure on `E × E*`; all of them differ by a constant factor.

## Not covered
The existence of the flow and its regularity, and Liouville's equation for probability densities.
For Poincaré recurrence and Zermelo's objection, which follow from the conservation of volume, see
`StatisticalMechanics/Irreversibility/Zermelo.lean`.

## Main results
- `divergence_vectorField`: `div X_H = 0`
- `IsHamiltonFlow.det_fderiv_eq_one`: the Jacobian determinant of the flow is `1`
- `IsHamiltonFlow.injOn`
- `IsHamiltonFlow.measure_image`: `μ(φ t '' s) = μ s`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §46
-/

@[expose] public section

open PhysicsMath.Mathematics Set MeasureTheory
open scoped ContDiff Topology

namespace PhysicsMath.ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **divergence** of a vector field: the trace of its derivative. -/
noncomputable def divergence {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (X : V → V)
    (x : V) : ℝ :=
  LinearMap.trace ℝ V (fderiv ℝ X x).toLinearMap

/-- The derivative of the Hamiltonian vector field is `J` composed with the second derivative of
`H`. -/
theorem hasFDerivAt_vectorField (H : Hamiltonian E) {t : ℝ} {x : Phase E}
    (hx : (t, x) ∈ H.domain) :
    HasFDerivAt (H.vectorField t)
      (poissonTensor.comp (fderiv ℝ (fderiv ℝ (H.slice t)) x)) x := by
  have h := hasFDerivAt_fderiv_of_contDiffAt (H.contDiffAt_slice hx)
  have h1 := h.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inr ℝ E (StrongDual ℝ E)) x)
  have h2 := h.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inl ℝ E (StrongDual ℝ E)) x)
  have hX := (((evalDual E).symm.hasFDerivAt).comp x h1).prodMk h2.neg
  have heq : H.vectorField t = fun y =>
      ((evalDual E).symm ((fderiv ℝ (H.slice t) y).comp
          (ContinuousLinearMap.inr ℝ E (StrongDual ℝ E))),
        -(fderiv ℝ (H.slice t) y).comp (ContinuousLinearMap.inl ℝ E (StrongDual ℝ E))) :=
    funext fun y => poissonTensor_apply _
  rw [heq]
  refine hX.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change _ = poissonTensor (fderiv ℝ (fderiv ℝ (H.slice t)) x v)
  rw [poissonTensor_apply]
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun w => ?_)
  · simp
  · simp

/-- **The Hamiltonian vector field has no sources**: `div X_H = 0`. -/
theorem divergence_vectorField (H : Hamiltonian E) {t : ℝ} {x : Phase E}
    (hx : (t, x) ∈ H.domain) : divergence (H.vectorField t) x = 0 := by
  rw [divergence, (hasFDerivAt_vectorField H hx).fderiv]
  exact trace_antisymm_comp_symm poissonTensor_antisymm
    fun v w => ((H.contDiffAt_slice hx).isSymmSndFDerivAt (by simp)).eq v w

/-- `φ` is a **flow** of Hamilton's equations for initial states in the open set `U` and times in
the open interval `I`, and it is `C²` in time and initial state together. -/
structure IsHamiltonFlow (H : Hamiltonian E) (U : Set (Phase E)) (I : Set ℝ)
    (φ : ℝ → Phase E → Phase E) : Prop where
  isOpen_states : IsOpen U
  isOpen_times : IsOpen I
  isPreconnected_times : IsPreconnected I
  zero_mem : (0 : ℝ) ∈ I
  contDiffOn : ContDiffOn ℝ 2 (fun w : ℝ × Phase E => φ w.1 w.2) (I ×ˢ U)
  /-- At time `0` the state is the initial state. -/
  map_zero : ∀ x ∈ U, φ 0 x = x
  mem_domain : ∀ t ∈ I, ∀ x ∈ U, (t, φ t x) ∈ H.domain
  /-- Every curve `t ↦ φ t x` solves Hamilton's equations. -/
  hasDerivAt : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => φ s x) (H.vectorField t (φ t x)) t

namespace IsHamiltonFlow

variable {H : Hamiltonian E} {U : Set (Phase E)} {I : Set ℝ} {φ : ℝ → Phase E → Phase E}
  {t : ℝ} {x : Phase E}

theorem contDiffAt (h : IsHamiltonFlow H U I φ) (ht : t ∈ I) (hx : x ∈ U) :
    ContDiffAt ℝ 2 (fun w : ℝ × Phase E => φ w.1 w.2) (t, x) :=
  h.contDiffOn.contDiffAt ((h.isOpen_times.prod h.isOpen_states).mem_nhds ⟨ht, hx⟩)

theorem differentiableAt (h : IsHamiltonFlow H U I φ) (ht : t ∈ I) (hx : x ∈ U) :
    DifferentiableAt ℝ (φ t) x :=
  ((h.contDiffAt ht hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    two_ne_zero

/-- **The variational equation**: `d/dt Dφ_t = DX(φ_t) ∘ Dφ_t`. -/
theorem hasDerivAt_fderiv (h : IsHamiltonFlow H U I φ) (ht : t ∈ I) (hx : x ∈ U) :
    HasDerivAt (fun s => fderiv ℝ (φ s) x)
      ((fderiv ℝ (H.vectorField t) (φ t x)).comp (fderiv ℝ (φ t) x)) t := by
  set Φ : ℝ × Phase E → Phase E := fun w => φ w.1 w.2 with hΦ
  set D := fderiv ℝ (fderiv ℝ Φ) (t, x)
  have hC := h.contDiffAt ht hx
  have hD : HasFDerivAt (fderiv ℝ Φ) D (t, x) := hasFDerivAt_fderiv_of_contDiffAt hC
  have hev : ∀ᶠ w in 𝓝 (t, x), w ∈ I ×ˢ U :=
    (h.isOpen_times.prod h.isOpen_states).mem_nhds ⟨ht, hx⟩
  have hdiff : ∀ w ∈ I ×ˢ U, DifferentiableAt ℝ Φ w := fun w hw =>
    (h.contDiffAt hw.1 hw.2).differentiableAt two_ne_zero
  -- the derivative at fixed time is the restriction of the derivative in both variables
  have hslice : ∀ᶠ s in 𝓝 t, fderiv ℝ (φ s) x
      = (fderiv ℝ Φ (s, x)).comp (.inr ℝ ℝ (Phase E)) := by
    filter_upwards [h.isOpen_times.mem_nhds ht] with s hs
    exact (HasFDerivAt.comp (g := Φ) (f := fun y : Phase E => (s, y)) x
      (hdiff (s, x) ⟨hs, hx⟩).hasFDerivAt (hasFDerivAt_prodMk_right s x)).fderiv
  have htime : HasDerivAt (fun s => (fderiv ℝ Φ (s, x)).comp (.inr ℝ ℝ (Phase E)))
      ((D (1, 0)).comp (.inr ℝ ℝ (Phase E))) t := by
    have h0 : HasDerivAt (fun s => fderiv ℝ Φ (s, x)) (D (1, 0)) t :=
      HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ Φ) (f := fun s : ℝ => (s, x)) t hD
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have h1 := h0.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ (Phase E)))
    rw [ContinuousLinearMap.comp_zero, add_zero] at h1
    exact h1
  -- exchange the derivatives
  have hspace : HasFDerivAt (fun y => fderiv ℝ Φ (t, y) (1, 0))
      ((D (1, 0)).comp (.inr ℝ ℝ (Phase E))) x := by
    have h0 := (HasFDerivAt.comp (g := fderiv ℝ Φ) (f := fun y : Phase E => (t, y)) x hD
      (hasFDerivAt_prodMk_right t x)).clm_apply (hasFDerivAt_const ((1, 0) : ℝ × Phase E) x)
    refine h0.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have symm := (hC.isSymmSndFDerivAt (by simp)).eq (0, v) (1, 0)
    simpa using symm
  have hfield : (fun y => fderiv ℝ Φ (t, y) (1, 0))
      =ᶠ[𝓝 x] fun y => H.vectorField t (φ t y) := by
    filter_upwards [h.isOpen_states.mem_nhds hx] with y hy
    have h1 : HasDerivAt (fun s => φ s y) (fderiv ℝ Φ (t, y) (1, 0)) t :=
      HasFDerivAt.comp_hasDerivAt (l := Φ) (f := fun s : ℝ => (s, y)) t
        (hdiff (t, y) ⟨ht, hy⟩).hasFDerivAt ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    exact h1.unique (h.hasDerivAt t ht y hy)
  have hX : HasFDerivAt (fun y => H.vectorField t (φ t y))
      ((fderiv ℝ (H.vectorField t) (φ t x)).comp (fderiv ℝ (φ t) x)) x :=
    HasFDerivAt.comp (g := H.vectorField t) (f := φ t) x
      (hasFDerivAt_vectorField H (h.mem_domain t ht x hx)).differentiableAt.hasFDerivAt
      (h.differentiableAt ht hx).hasFDerivAt
  have key := hspace.unique (hX.congr_of_eventuallyEq hfield)
  rw [← key]
  exact htime.congr_of_eventuallyEq hslice

/-- **Liouville's theorem**: the Jacobian determinant of the Hamiltonian flow is `1`. -/
theorem det_fderiv_eq_one (h : IsHamiltonFlow H U I φ) (ht : t ∈ I) (hx : x ∈ U) :
    (fderiv ℝ (φ t) x).det = 1 := by
  have hd : ∀ s ∈ I, HasDerivAt (fun r => (fderiv ℝ (φ r) x).det) 0 s := by
    intro s hs
    have := hasDerivAt_det_of_linear_ode (W := fun r => fderiv ℝ (φ r) x)
      (h.hasDerivAt_fderiv hs hx)
    have hdiv : LinearMap.trace ℝ (Phase E)
        (fderiv ℝ (H.vectorField s) (φ s x)).toLinearMap = 0 :=
      divergence_vectorField H (h.mem_domain s hs x hx)
    rwa [hdiv, zero_mul] at this
  have hconst := h.isOpen_times.is_const_of_deriv_eq_zero h.isPreconnected_times
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht h.zero_mem
  have h0 : fderiv ℝ (φ 0) x = ContinuousLinearMap.id ℝ (Phase E) := by
    have : φ 0 =ᶠ[𝓝 x] id := by
      filter_upwards [h.isOpen_states.mem_nhds hx] with y hy
      exact h.map_zero y hy
    rw [this.fderiv_eq, fderiv_id]
  rw [hconst, h0]
  exact LinearMap.det_id

/-- The flow at a fixed time is injective: solutions that meet are the same. -/
theorem injOn (h : IsHamiltonFlow H U I φ) (ht : t ∈ I) : InjOn (φ t) U := by
  intro x hx y hy hxy
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set A : Set ℝ := interior {s | φ s x = φ s y} with hA
  have hcont : ∀ z ∈ U, ∀ s ∈ I, ContinuousAt (fun r => φ r z) s :=
    fun z hz s hs => (h.hasDerivAt s hs z hz).continuousAt
  -- two solutions that agree at one time agree near it
  have local_unique : ∀ s ∈ I, φ s x = φ s y → s ∈ A := by
    intro s hs heq
    obtain ⟨K, W, hW, hlip⟩ :=
      (contDiffAt_vectorField (H := H) (h.mem_domain s hs x hx)).exists_lipschitzOnWith
    obtain ⟨T, hT, V, hV, hsub⟩ := mem_nhds_prod_iff.1 hW
    have hsol : ∀ z ∈ U, φ s z = φ s x → ∀ᶠ r in 𝓝 s,
        HasDerivAt (fun r => φ r z) (H.vectorField r (φ r z)) r ∧ φ r z ∈ V := by
      intro z hz hzs
      have hV' : ∀ᶠ r in 𝓝 s, φ r z ∈ V :=
        (hcont z hz s hs).preimage_mem_nhds (by rw [hzs]; exact hV)
      filter_upwards [h.isOpen_times.mem_nhds hs, hV'] with r hr hrV
      exact ⟨h.hasDerivAt r hr z hz, hrV⟩
    have hL : ∀ᶠ r in 𝓝 s, LipschitzOnWith K (H.vectorField r) V := by
      filter_upwards [hT] with r hr
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      have := hlip.dist_le_mul (r, a) (hsub ⟨hr, ha⟩) (r, b) (hsub ⟨hr, hb⟩)
      simpa [Prod.dist_eq] using this
    have := ODE_solution_unique_of_eventually (v := H.vectorField) (s := fun _ => V) hL
      (hsol x hx rfl) (hsol y hy heq.symm) heq
    exact mem_interior_iff_mem_nhds.2 this
  have hsub : I ⊆ A := by
    refine h.isPreconnected_times.subset_of_closure_inter_subset isOpen_interior
      ⟨t, ht, local_unique t ht hxy⟩ fun s hs => local_unique s hs.2 ?_
    by_contra hne
    have hne' : ∀ᶠ r in 𝓝 s, φ r x ≠ φ r y :=
      ((hcont x hx s hs.2).prodMk (hcont y hy s hs.2)).preimage_mem_nhds
        (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hne)
    obtain ⟨r, hr1, hr2⟩ := ((mem_closure_iff_frequently.1 hs.1).and_eventually hne').exists
    exact hr2 (interior_subset hr1)
  have h0 : φ 0 x = φ 0 y := interior_subset (s := {s | φ s x = φ s y}) (hsub h.zero_mem)
  rwa [h.map_zero x hx, h.map_zero y hy] at h0

/-- **Liouville's theorem**: the Hamiltonian flow preserves the volume of phase space. -/
theorem measure_image (h : IsHamiltonFlow H U I φ) [MeasurableSpace (Phase E)]
    [BorelSpace (Phase E)] (μ : Measure (Phase E)) [μ.IsAddHaarMeasure] (ht : t ∈ I)
    {s : Set (Phase E)} (hs : MeasurableSet s) (hsU : s ⊆ U) : μ (φ t '' s) = μ s := by
  have := FiniteDimensional.proper_real (Phase E)
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image μ hs
    (fun x hx => (h.differentiableAt ht (hsU hx)).hasFDerivAt.hasFDerivWithinAt)
    ((h.injOn ht).mono hsU)]
  rw [setLIntegral_congr_fun (g := fun _ => 1) hs fun x hx => by
    simp only [h.det_fderiv_eq_one ht (hsU hx), abs_one, ENNReal.ofReal_one]]
  exact setLIntegral_one s

end IsHamiltonFlow

end PhysicsMath.ClassicalMechanics
