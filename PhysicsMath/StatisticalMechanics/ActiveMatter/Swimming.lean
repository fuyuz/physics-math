module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import PhysicsMath.Mathematics.RectangleCirculation

/-!
# Swimming without inertia

In a slow (Stokes) flow the velocity `X'` of a swimming body depends linearly on the velocities of
its shape `ξ`: `X' = g(ξ) ξ'`, with a linear form `g(ξ)` on the velocities of the shape.

* The displacement depends only on the path of shapes, not on how fast it is run through.
* **Purcell's scallop theorem**: a stroke that is the same backwards leads nowhere, and so does
  every periodic motion of a single degree of freedom.
* With two degrees of freedom the displacement in a stroke around a rectangle is the integral of
  the curl `∂₁g₂ - ∂₂g₁` over its area. The swimmer can move exactly if the curl does not vanish
  somewhere.

## Physical assumptions
`X' = g(ξ) ξ'` (`IsSwimming`) is the description of the swimmer: it holds for slow flow without
inertia. The form `g` is an input; see `ThreeSphereSwimmer.lean` for a swimmer for which it is
derived from the flow around spheres.

Not covered: the flow of the liquid; the drag law is assumed to be given by `g`.

## Main definitions
- `IsSwimming`: the equation of motion

## Main results
- `IsSwimming.comp`, `IsSwimming.sub_eq_of_reparam`: independence of the speed of the stroke
- `IsSwimming.eq_of_reciprocal`, `IsSwimming.eq_of_one_degree_of_freedom`: the scallop theorem
- `sum_legs_eq_rectangleCirculation`, `sum_legs_eq_integral_curl`: the rectangular stroke
- `exists_stroke_displacement_ne_zero_iff`: the swimmer moves iff the curl is not zero

## References
- E. M. Purcell, *Life at low Reynolds number*, Am. J. Phys. **45**, 3 (1977)
- A. Shapere, F. Wilczek, *Geometry of self-propulsion at low Reynolds number*, J. Fluid Mech.
  **198**, 557 (1989)
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

open Mathematics

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {g : E → E →L[ℝ] F} {ξ ξ' : ℝ → E} {X Y : ℝ → F}

/-- **The motion of a swimmer** with the shape `ξ(t)`, of velocity `ξ'(t)`: the position `X`
obeys `X' = g(ξ) ξ'` at all times. -/
structure IsSwimming (g : E → E →L[ℝ] F) (ξ ξ' : ℝ → E) (X : ℝ → F) : Prop where
  /-- `ξ'` is the velocity of the shape. -/
  shape : ∀ t, HasDerivAt ξ (ξ' t) t
  /-- `X' = g(ξ) ξ'`. -/
  position : ∀ t, HasDerivAt X (g (ξ t) (ξ' t)) t

/-- The same stroke run through at another speed `φ` is again a motion. -/
theorem IsSwimming.comp (h : IsSwimming g ξ ξ' X) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) :
    IsSwimming g (fun t => ξ (φ t)) (fun t => φ' t • ξ' (φ t)) (fun t => X (φ t)) where
  shape t := (h.shape (φ t)).scomp t (hφ t)
  position t := by
    refine ((h.position (φ t)).scomp t (hφ t)).congr_deriv ?_
    rw [map_smul]

/-- Two motions with the same shape differ by a constant. -/
theorem IsSwimming.sub_eq (h : IsSwimming g ξ ξ' X) (h' : IsSwimming g ξ ξ' Y) (s t : ℝ) :
    X t - X s = Y t - Y s := by
  have hd : ∀ u, HasDerivAt (fun u => X u - Y u) 0 u := fun u =>
    ((h.position u).sub (h'.position u)).congr_deriv (sub_self _)
  have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t s
  rwa [sub_eq_sub_iff_sub_eq_sub] at this

/-- **The displacement does not depend on how fast the stroke is done**: a swimmer with the shape
`ξ(φ(t))` moves from `s` to `t` as far as one with the shape `ξ` from `φ(s)` to `φ(t)`. -/
theorem IsSwimming.sub_eq_of_reparam (h : IsSwimming g ξ ξ' X) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (h' : IsSwimming g (fun t => ξ (φ t)) (fun t => φ' t • ξ' (φ t)) Y) (s t : ℝ) :
    Y t - Y s = X (φ t) - X (φ s) :=
  h'.sub_eq (h.comp hφ) s t

/-- **The scallop theorem**: if the stroke of duration `τ` is the same backwards,
`ξ(τ - t) = ξ(t)`, the swimmer is at the end where it started. -/
theorem IsSwimming.eq_of_reciprocal (h : IsSwimming g ξ ξ' X) {τ : ℝ}
    (hξ : ∀ t, ξ (τ - t) = ξ t) : X τ = X 0 := by
  have hv : ∀ t, ξ' (τ - t) = -ξ' t := fun t => by
    have h1 := (h.shape (τ - t)).scomp t ((hasDerivAt_id t).const_sub τ)
    rw [show ξ ∘ HSub.hSub τ = ξ from funext hξ, neg_one_smul] at h1
    rw [← h1.unique (h.shape t), neg_neg]
  have hd : ∀ t, HasDerivAt (fun t => X t - X (τ - t)) 0 t := fun t => by
    have h1 := (h.position (τ - t)).scomp t ((hasDerivAt_id t).const_sub τ)
    refine ((h.position t).sub h1).congr_deriv ?_
    simp only [hξ, hv, map_neg, neg_one_smul, neg_neg, sub_self]
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    τ (τ / 2)
  rw [sub_self, sub_half, sub_self, sub_eq_zero] at this
  exact this

/-- **One degree of freedom is not enough**: if the shape `ξ = ζ(s(t))` depends on one parameter
`s`, the swimmer is back whenever `s` is. -/
theorem IsSwimming.eq_of_one_degree_of_freedom [CompleteSpace F] {ζ ζ' : ℝ → E} {s s' : ℝ → ℝ}
    (h : IsSwimming g (fun t => ζ (s t)) (fun t => s' t • ζ' (s t)) X) (hg : Continuous g)
    (hζ : ∀ u, HasDerivAt ζ (ζ' u) u) (hζ' : Continuous ζ') (hs : ∀ t, HasDerivAt s (s' t) t)
    {t₀ t₁ : ℝ} (heq : s t₁ = s t₀) : X t₁ = X t₀ := by
  have hζc : Continuous ζ := continuous_iff_continuousAt.2 fun u => (hζ u).continuousAt
  have hc : Continuous fun u => g (ζ u) (ζ' u) := (hg.comp hζc).clm_apply hζ'
  set H : ℝ → F := fun u => ∫ v in 0..u, g (ζ v) (ζ' v) with hH
  have hHd : ∀ u, HasDerivAt H (g (ζ u) (ζ' u)) u := fun u =>
    (hc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hd : ∀ t, HasDerivAt (fun t => X t - H (s t)) 0 t := fun t => by
    refine ((h.position t).sub ((hHd (s t)).scomp t (hs t))).congr_deriv ?_
    rw [map_smul, sub_self]
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    t₁ t₀
  rwa [heq, sub_left_inj] at this

/-! ### Two degrees of freedom: the rectangular stroke -/

/-- A motion on `[t₀, t₁]` along one side of a rectangle: the shape is `φ (s t)` with a coordinate
`s`. -/
private theorem leg {G : ℝ → ℝ} {s s' X : ℝ → ℝ} {a b t₀ t₁ : ℝ}
    (hs : ∀ t ∈ uIcc t₀ t₁, HasDerivAt s (s' t) t) (hs' : ContinuousOn s' (uIcc t₀ t₁))
    (hmaps : ∀ t ∈ uIcc t₀ t₁, s t ∈ uIcc a b) (hG : ContinuousOn G (uIcc a b))
    (hX : ∀ t ∈ uIcc t₀ t₁, HasDerivAt X (G (s t) * s' t) t) (h0 : s t₀ = a) (h1 : s t₁ = b) :
    X t₁ - X t₀ = ∫ x in a..b, G x := by
  have hsc : ContinuousOn s (uIcc t₀ t₁) := fun t ht => (hs t ht).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun t => G (s t) * s' t) volume t₀ t₁ :=
    ((hG.comp hsc hmaps).mul hs').intervalIntegrable
  have key := integral_deriv_smul_comp' (f := s) (f' := s') (g := G) hs hs'
    (hG.mono (image_subset_iff.2 hmaps))
  rw [h0, h1] at key
  rw [← integral_eq_sub_of_hasDerivAt hX hi, ← key]
  exact integral_congr fun t _ => mul_comm _ _

variable {g₁ g₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {a₁ b₁ a₂ b₂ : ℝ}

/-- One side of a stroke: from the time `t₀` to `t₁` the shape parameter `s` goes from `a` to `b`,
and the position `X` obeys `X' = G(s) s'`. -/
structure IsStrokeLeg (G : ℝ → ℝ) (a b : ℝ) (s s' X : ℝ → ℝ) (t₀ t₁ : ℝ) : Prop where
  deriv_shape : ∀ t ∈ uIcc t₀ t₁, HasDerivAt s (s' t) t
  continuous_velocity : ContinuousOn s' (uIcc t₀ t₁)
  maps : ∀ t ∈ uIcc t₀ t₁, s t ∈ uIcc a b
  position : ∀ t ∈ uIcc t₀ t₁, HasDerivAt X (G (s t) * s' t) t
  start : s t₀ = a
  stop : s t₁ = b

theorem IsStrokeLeg.displacement {G : ℝ → ℝ} {a b t₀ t₁ : ℝ} {s s' X : ℝ → ℝ}
    (h : IsStrokeLeg G a b s s' X t₀ t₁) (hG : ContinuousOn G (uIcc a b)) :
    X t₁ - X t₀ = ∫ x in a..b, G x :=
  leg h.deriv_shape h.continuous_velocity h.maps hG h.position h.start h.stop

/-- **A rectangular stroke** of two shape parameters: first `ξ₁` from `a₁` to `b₁`, then `ξ₂` from
`a₂` to `b₂`, then `ξ₁` back and `ξ₂` back, each side at any speed. The total displacement is the
circulation of `(g₁, g₂)` around the rectangle. -/
theorem sum_legs_eq_rectangleCirculation {s s' X : Fin 4 → ℝ → ℝ} {t₀ t₁ : Fin 4 → ℝ}
    (h0 : IsStrokeLeg (fun x => g₁ (x, a₂)) a₁ b₁ (s 0) (s' 0) (X 0) (t₀ 0) (t₁ 0))
    (h1 : IsStrokeLeg (fun y => g₂ (b₁, y)) a₂ b₂ (s 1) (s' 1) (X 1) (t₀ 1) (t₁ 1))
    (h2 : IsStrokeLeg (fun x => g₁ (x, b₂)) b₁ a₁ (s 2) (s' 2) (X 2) (t₀ 2) (t₁ 2))
    (h3 : IsStrokeLeg (fun y => g₂ (a₁, y)) b₂ a₂ (s 3) (s' 3) (X 3) (t₀ 3) (t₁ 3))
    (hg₁ : ContinuousOn g₁ (uIcc a₁ b₁ ×ˢ uIcc a₂ b₂))
    (hg₂ : ContinuousOn g₂ (uIcc a₁ b₁ ×ˢ uIcc a₂ b₂)) :
    ∑ i, (X i (t₁ i) - X i (t₀ i)) = rectangleCirculation g₁ g₂ a₁ b₁ a₂ b₂ := by
  have hx : ∀ y ∈ uIcc a₂ b₂, ContinuousOn (fun x => g₁ (x, y)) (uIcc a₁ b₁) := fun y hy =>
    hg₁.comp (by fun_prop) fun x hx => ⟨hx, hy⟩
  have hy : ∀ x ∈ uIcc a₁ b₁, ContinuousOn (fun y => g₂ (x, y)) (uIcc a₂ b₂) := fun x hx =>
    hg₂.comp (by fun_prop) fun y hy => ⟨hx, hy⟩
  rw [Fin.sum_univ_four, h0.displacement (hx a₂ left_mem_uIcc),
    h1.displacement (hy b₁ right_mem_uIcc),
    h2.displacement (uIcc_comm a₁ b₁ ▸ hx b₂ right_mem_uIcc),
    h3.displacement (uIcc_comm a₂ b₂ ▸ hy a₁ left_mem_uIcc), integral_symm a₁ b₁,
    integral_symm a₂ b₂, rectangleCirculation]
  ring

/-- **The displacement in a rectangular stroke is the integral of the curl** over the
rectangle. -/
theorem sum_legs_eq_integral_curl {s s' X : Fin 4 → ℝ → ℝ} {t₀ t₁ : Fin 4 → ℝ}
    (h0 : IsStrokeLeg (fun x => g₁ (x, a₂)) a₁ b₁ (s 0) (s' 0) (X 0) (t₀ 0) (t₁ 0))
    (h1 : IsStrokeLeg (fun y => g₂ (b₁, y)) a₂ b₂ (s 1) (s' 1) (X 1) (t₀ 1) (t₁ 1))
    (h2 : IsStrokeLeg (fun x => g₁ (x, b₂)) b₁ a₁ (s 2) (s' 2) (X 2) (t₀ 2) (t₁ 2))
    (h3 : IsStrokeLeg (fun y => g₂ (a₁, y)) b₂ a₂ (s 3) (s' 3) (X 3) (t₀ 3) (t₁ 3))
    (hU : IsOpen U) (hg₁ : ContDiffOn ℝ 1 g₁ U) (hg₂ : ContDiffOn ℝ 1 g₂ U)
    (h : uIcc a₁ b₁ ×ˢ uIcc a₂ b₂ ⊆ U) :
    ∑ i, (X i (t₁ i) - X i (t₀ i))
      = ∫ x in a₁..b₁, ∫ y in a₂..b₂, planeCurl g₁ g₂ (x, y) := by
  rw [sum_legs_eq_rectangleCirculation h0 h1 h2 h3 (hg₁.continuousOn.mono h)
      (hg₂.continuousOn.mono h),
    rectangleCirculation_eq_integral hU hg₁ hg₂ h]

/-- Every side can be run through, for example at a constant speed in the time `[0, 1]`. -/
theorem exists_isStrokeLeg {G : ℝ → ℝ} {a b : ℝ} (hG : ContinuousOn G (uIcc a b)) :
    ∃ s s' X, IsStrokeLeg G a b s s' X 0 1 := by
  set s : ℝ → ℝ := fun t => a + t * (b - a) with hs
  have hmaps : ∀ t ∈ uIcc (0 : ℝ) 1, s t ∈ uIcc a b := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    rw [← segment_eq_uIcc]
    exact ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel _ _, by
      simp only [hs, smul_eq_mul]
      ring⟩
  set H : ℝ → ℝ := IccExtend inf_le_sup ((Icc (a ⊓ b) (a ⊔ b)).domRestrict G) with hH
  have hHc : Continuous H := hG.domRestrict.Icc_extend'
  have hF : Continuous fun t => H (s t) * (b - a) := by
    rw [hs]
    fun_prop
  refine ⟨s, fun _ => b - a, fun t => ∫ u in 0..t, H (s u) * (b - a),
    fun t _ => ?_, continuousOn_const, hmaps, fun t ht => ?_, by simp [hs], by simp [hs]⟩
  · exact (((hasDerivAt_id t).mul_const (b - a)).const_add a).congr_deriv (one_mul _)
  · refine (hF.integral_hasStrictDerivAt 0 t).hasDerivAt.congr_deriv ?_
    rw [hH, IccExtend_of_mem inf_le_sup _ (hmaps t ht), domRestrict_apply]

/-- **A swimmer with two degrees of freedom moves exactly if the curl does not vanish
everywhere**: there is a rectangular stroke with a nonzero displacement. -/
theorem exists_stroke_displacement_ne_zero_iff (hU : IsOpen U) (hg₁ : ContDiffOn ℝ 1 g₁ U)
    (hg₂ : ContDiffOn ℝ 1 g₂ U) :
    (∃ (a₁ b₁ a₂ b₂ : ℝ) (s s' X : Fin 4 → ℝ → ℝ) (t₀ t₁ : Fin 4 → ℝ),
        uIcc a₁ b₁ ×ˢ uIcc a₂ b₂ ⊆ U
        ∧ IsStrokeLeg (fun x => g₁ (x, a₂)) a₁ b₁ (s 0) (s' 0) (X 0) (t₀ 0) (t₁ 0)
        ∧ IsStrokeLeg (fun y => g₂ (b₁, y)) a₂ b₂ (s 1) (s' 1) (X 1) (t₀ 1) (t₁ 1)
        ∧ IsStrokeLeg (fun x => g₁ (x, b₂)) b₁ a₁ (s 2) (s' 2) (X 2) (t₀ 2) (t₁ 2)
        ∧ IsStrokeLeg (fun y => g₂ (a₁, y)) b₂ a₂ (s 3) (s' 3) (X 3) (t₀ 3) (t₁ 3)
        ∧ ∑ i, (X i (t₁ i) - X i (t₀ i)) ≠ 0)
      ↔ ∃ q ∈ U, planeCurl g₁ g₂ q ≠ 0 := by
  rw [← exists_rectangleCirculation_ne_zero_iff hU hg₁ hg₂]
  constructor
  · rintro ⟨a₁, b₁, a₂, b₂, s, s', X, t₀, t₁, h, h0, h1, h2, h3, hne⟩
    rw [sum_legs_eq_rectangleCirculation h0 h1 h2 h3 (hg₁.continuousOn.mono h)
      (hg₂.continuousOn.mono h)] at hne
    exact ⟨a₁, b₁, a₂, b₂, h, hne⟩
  · rintro ⟨a₁, b₁, a₂, b₂, h, hne⟩
    have hx : ∀ y ∈ uIcc a₂ b₂, ContinuousOn (fun x => g₁ (x, y)) (uIcc a₁ b₁) := fun y hy =>
      hg₁.continuousOn.comp (by fun_prop) fun x hx => h ⟨hx, hy⟩
    have hy : ∀ x ∈ uIcc a₁ b₁, ContinuousOn (fun y => g₂ (x, y)) (uIcc a₂ b₂) := fun x hx =>
      hg₂.continuousOn.comp (by fun_prop) fun y hy => h ⟨hx, hy⟩
    obtain ⟨s₀, s₀', X₀, h0⟩ := exists_isStrokeLeg (hx a₂ left_mem_uIcc)
    obtain ⟨s₁, s₁', X₁, h1⟩ := exists_isStrokeLeg (hy b₁ right_mem_uIcc)
    obtain ⟨s₂, s₂', X₂, h2⟩ := exists_isStrokeLeg (G := fun x => g₁ (x, b₂)) (a := b₁) (b := a₁)
      (uIcc_comm a₁ b₁ ▸ hx b₂ right_mem_uIcc)
    obtain ⟨s₃, s₃', X₃, h3⟩ := exists_isStrokeLeg (G := fun y => g₂ (a₁, y)) (a := b₂) (b := a₂)
      (uIcc_comm a₂ b₂ ▸ hy a₁ left_mem_uIcc)
    refine ⟨a₁, b₁, a₂, b₂, ![s₀, s₁, s₂, s₃], ![s₀', s₁', s₂', s₃'], ![X₀, X₁, X₂, X₃],
      fun _ => 0, fun _ => 1, h, h0, h1, h2, h3, ?_⟩
    rwa [sum_legs_eq_rectangleCirculation (s := ![s₀, s₁, s₂, s₃]) (s' := ![s₀', s₁', s₂', s₃'])
      (X := ![X₀, X₁, X₂, X₃]) (t₀ := fun _ => 0) (t₁ := fun _ => 1) h0 h1 h2 h3
      (hg₁.continuousOn.mono h) (hg₂.continuousOn.mono h)]

end PhysicsMath.StatisticalMechanics.ActiveMatter
