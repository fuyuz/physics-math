module

public import PhysicsMath.ClassicalMechanics.Kepler.CentralForce

/-!
# The two-body problem

Two particles with the positions `x₁`, `x₂` and an interaction potential `V(x₁ - x₂)`, during an
open set of times. The action of the two particles is stationary exactly if the centre of mass
`(m₁ x₁ + m₂ x₂)/(m₁ + m₂)` has no acceleration and the action of one particle of the **reduced
mass** `m₁ m₂/(m₁ + m₂)` in the potential `V` is stationary for the relative position `x₁ - x₂`.
The Kepler problem of two bodies is thereby reduced to that of one body with a fixed centre.

## Physical assumptions
- The principle of stationary action on an open set of times, `IsStationaryOn` (from
  `Lagrangian/Postulates.lean`).

The system itself is an input: `L = m₁‖v₁‖²/2 + m₂‖v₂‖²/2 - V(x₁ - x₂)`, with `V` of class `C²` on
an open set of relative positions.

## Main results
- `isStationaryOn_twoBody_iff_newton`: the equations `m₁ a₁ = F = -m₂ a₂`
- `isStationaryOn_twoBody_iff`: separation into the centre of mass and the relative motion
- `centreOfMass_eq`: the centre of mass moves uniformly

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §13
-/

@[expose] public section

open Set
open scoped Gradient InnerProductSpace

open PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.Kepler

open Newtonian Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two particles of masses `m₁`, `m₂` with the interaction potential `V(x₁ - x₂)`, defined for
relative positions in the open set `U`. -/
noncomputable def twoBody (m₁ m₂ : ℝ) (V : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hV : ContDiffOn ℝ 2 V U) : Lagrangian (E × E) where
  toFun := fun _ x v => m₁ / 2 * ‖v.1‖ ^ 2 + m₂ / 2 * ‖v.2‖ ^ 2 - V (x.1 - x.2)
  domain := {p | p.2.1.1 - p.2.1.2 ∈ U}
  isOpen_domain := hU.preimage (by fun_prop)
  contDiffOn :=
    ((contDiff_const.mul (contDiff_snd.snd.fst.norm_sq ℝ)).add
        (contDiff_const.mul (contDiff_snd.snd.snd.norm_sq ℝ))).contDiffOn.sub
      (hV.comp (contDiff_snd.fst.fst.sub contDiff_snd.fst.snd).contDiffOn fun _ hp => hp)

/-- The system of the relative motion: one particle of the reduced mass `m₁ m₂/(m₁ + m₂)` in the
potential `V`. -/
noncomputable def reducedSystem (m₁ m₂ : ℝ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (V : E → ℝ) (U : Set E)
    (hU : IsOpen U) (hV : ContDiffOn ℝ 2 V U) : ConservativeSystem E where
  mass := m₁ * m₂ / (m₁ + m₂)
  mass_pos := div_pos (mul_pos h₁ h₂) (add_pos h₁ h₂)
  potential := V
  domain := U
  isOpen_domain := hU
  differentiableOn_potential := hV.differentiableOn two_ne_zero

/-- The position of the centre of mass. -/
noncomputable def centreOfMass (m₁ m₂ : ℝ) (x : ℝ → E × E) (t : ℝ) : E :=
  (m₁ + m₂)⁻¹ • (m₁ • (x t).1 + m₂ • (x t).2)

variable {m₁ m₂ : ℝ} {V : E → ℝ} {U : Set E} {hU : IsOpen U} {hV : ContDiffOn ℝ 2 V U}
  {x : ℝ → E × E} {s : Set ℝ}

/-- The momentum of the two particles, as a covector. -/
theorem momentum_twoBody (t : ℝ) (y v : E × E) :
    (twoBody m₁ m₂ V U hU hV).momentum t y v
      = (m₁ • innerSL ℝ v.1).comp (ContinuousLinearMap.fst ℝ E E)
        + (m₂ • innerSL ℝ v.2).comp (ContinuousLinearMap.snd ℝ E E) := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := v)).norm_sq).const_mul (m₁ / 2)
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := v)).norm_sq).const_mul (m₂ / 2)
  have h := (h1.add h2).sub_const (V (y.1 - y.2))
  refine h.fderiv.trans ?_
  ext w <;> simp <;> ring

/-- The force on the two particles: `F = -∇V(x₁ - x₂)` on the first and `-F` on the second. -/
theorem force_twoBody [CompleteSpace E] (t : ℝ) {y : E × E} (v : E × E) (hy : y.1 - y.2 ∈ U) :
    (twoBody m₁ m₂ V U hU hV).force t y v
      = (innerSL ℝ (-∇ V (y.1 - y.2))).comp
        (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E) := by
  have hd : DifferentiableAt ℝ V (y.1 - y.2) :=
    (hV.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
  have hsub : HasFDerivAt (fun z : E × E => z.1 - z.2)
      (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E) y :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have h := (hd.hasGradientAt.hasFDerivAt.comp y hsub).const_sub
    (m₁ / 2 * ‖v.1‖ ^ 2 + m₂ / 2 * ‖v.2‖ ^ 2)
  refine h.fderiv.trans ?_
  ext w <;> simp

variable [CompleteSpace E]

/-- The action of the two particles is stationary exactly if Newton's equations
`m₁ x₁'' = F(x₁ - x₂)` and `m₂ x₂'' = -F(x₁ - x₂)` hold. -/
theorem isStationaryOn_twoBody_iff_newton :
    IsStationaryOn (twoBody m₁ m₂ V U hU hV) s x ↔
      IsOpen s ∧ ContDiffOn ℝ 2 x s ∧ (∀ t ∈ s, (x t).1 - (x t).2 ∈ U)
        ∧ ∀ t ∈ s, m₁ • (deriv (deriv x) t).1 = -∇ V ((x t).1 - (x t).2)
          ∧ m₂ • (deriv (deriv x) t).2 = ∇ V ((x t).1 - (x t).2) := by
  rw [isStationaryOn_iff_solvesEulerLagrangeOn]
  -- the time derivative of the momentum
  have hmom : IsOpen s → ContDiffOn ℝ 2 x s → ∀ t ∈ s, HasDerivAt
      (fun r => (twoBody m₁ m₂ V U hU hV).momentum r (x r) (deriv x r))
      ((m₁ • innerSL ℝ (deriv (deriv x) t).1).comp (ContinuousLinearMap.fst ℝ E E)
        + (m₂ • innerSL ℝ (deriv (deriv x) t).2).comp (ContinuousLinearMap.snd ℝ E E)) t := by
    intro hs hx t ht
    have hv := hasDerivAt_deriv_of_contDiffOn hs hx ht
    have h1 := (innerSL ℝ (E := E)).hasFDerivAt.comp_hasDerivAt t hv.fst
    have h2 := (innerSL ℝ (E := E)).hasFDerivAt.comp_hasDerivAt t hv.snd
    have h := ((h1.const_smul m₁).clm_comp
        (hasDerivAt_const t (ContinuousLinearMap.fst ℝ E E))).add
      ((h2.const_smul m₂).clm_comp (hasDerivAt_const t (ContinuousLinearMap.snd ℝ E E)))
    simp only [ContinuousLinearMap.comp_zero, add_zero] at h
    simp only [momentum_twoBody]
    exact h
  constructor
  · intro h
    refine ⟨h.isOpen, h.contDiffOn, h.mem_domain, fun t ht => ?_⟩
    have heq := (hmom h.isOpen h.contDiffOn t ht).unique (h.equation t ht)
    rw [force_twoBody t _ (h.mem_domain t ht)] at heq
    constructor
    · refine ext_inner_right ℝ fun w => ?_
      have := DFunLike.congr_fun heq (w, 0)
      simpa [real_inner_smul_left] using this
    · refine ext_inner_right ℝ fun w => ?_
      have := DFunLike.congr_fun heq (0, w)
      simpa [real_inner_smul_left] using this
  · rintro ⟨hs, hx, hmem, h⟩
    refine ⟨hs, hx, hmem, fun t ht => ?_⟩
    refine (hmom hs hx t ht).congr_deriv ?_
    rw [force_twoBody t _ (hmem t ht)]
    refine ContinuousLinearMap.ext fun w => ?_
    change m₁ * ⟪(deriv (deriv x) t).1, w.1⟫_ℝ + m₂ * ⟪(deriv (deriv x) t).2, w.2⟫_ℝ
      = ⟪-∇ V ((x t).1 - (x t).2), w.1 - w.2⟫_ℝ
    rw [← real_inner_smul_left, ← real_inner_smul_left, (h t ht).1, (h t ht).2, inner_sub_right,
      inner_neg_left, inner_neg_left]
    ring

/-- **Separation of the two-body problem**: the action of the two particles is stationary exactly
if the centre of mass has no acceleration and the action of the reduced system is stationary for
the relative position. -/
theorem isStationaryOn_twoBody_iff (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    IsStationaryOn (twoBody m₁ m₂ V U hU hV) s x ↔
      IsStationaryOn (natural (reducedSystem m₁ m₂ h₁ h₂ V U hU hV) hV) s
          (fun t => (x t).1 - (x t).2)
        ∧ ContDiffOn ℝ 2 (centreOfMass m₁ m₂ x) s
        ∧ ∀ t ∈ s, deriv (deriv (centreOfMass m₁ m₂ x)) t = 0 := by
  set r : ℝ → E := fun t => (x t).1 - (x t).2 with hr
  set c := centreOfMass m₁ m₂ x with hc
  have hM : m₁ + m₂ ≠ 0 := (add_pos h₁ h₂).ne'
  -- the particles in terms of the centre of mass and the relative position
  have hx1 : ∀ t, (x t).1 = c t + (m₂ / (m₁ + m₂)) • r t := fun t => by
    simp only [hc, hr, centreOfMass]
    match_scalars <;> field_simp
    ring
  have hx2 : ∀ t, (x t).2 = c t - (m₁ / (m₁ + m₂)) • r t := fun t => by
    simp only [hc, hr, centreOfMass]
    match_scalars <;> field_simp <;> ring
  have hcontDiff : ContDiffOn ℝ 2 x s ↔ ContDiffOn ℝ 2 r s ∧ ContDiffOn ℝ 2 c s := by
    constructor
    · exact fun h => ⟨h.fst.sub h.snd, ((h.fst.const_smul m₁).add (h.snd.const_smul m₂)).const_smul
        (m₁ + m₂)⁻¹⟩
    · rintro ⟨hrs, hcs⟩
      refine ((hcs.add (hrs.const_smul (m₂ / (m₁ + m₂)))).prodMk
        (hcs.sub (hrs.const_smul (m₁ / (m₁ + m₂))))).congr fun t _ => ?_
      exact Prod.ext (hx1 t) (hx2 t)
  -- the accelerations
  have hacc : IsOpen s → ContDiffOn ℝ 2 r s → ContDiffOn ℝ 2 c s → ∀ t ∈ s,
      (deriv (deriv x) t).1 = deriv (deriv c) t + (m₂ / (m₁ + m₂)) • deriv (deriv r) t
      ∧ (deriv (deriv x) t).2 = deriv (deriv c) t - (m₁ / (m₁ + m₂)) • deriv (deriv r) t := by
    intro hs hrs hcs t ht
    have hxs : ContDiffOn ℝ 2 x s := hcontDiff.2 ⟨hrs, hcs⟩
    have hv : EqOn (deriv x) (fun u => (deriv c u + (m₂ / (m₁ + m₂)) • deriv r u,
        deriv c u - (m₁ / (m₁ + m₂)) • deriv r u)) s := by
      intro u hu
      have hdr := hasDerivAt_of_contDiffOn hs hrs hu
      have hdc := hasDerivAt_of_contDiffOn hs hcs hu
      refine HasDerivAt.deriv ?_
      have h := (hdc.fun_add (hdr.fun_const_smul (m₂ / (m₁ + m₂)))).prodMk
        (hdc.fun_sub (hdr.fun_const_smul (m₁ / (m₁ + m₂))))
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w =>
        Prod.ext (hx1 w) (hx2 w))
    have hdr := hasDerivAt_deriv_of_contDiffOn hs hrs ht
    have hdc := hasDerivAt_deriv_of_contDiffOn hs hcs ht
    have h := (hdc.fun_add (hdr.fun_const_smul (m₂ / (m₁ + m₂)))).prodMk
      (hdc.fun_sub (hdr.fun_const_smul (m₁ / (m₁ + m₂))))
    have h' := h.congr_of_eventuallyEq (hv.eventuallyEq_of_mem (hs.mem_nhds ht))
    rw [h'.deriv]
    exact ⟨rfl, rfl⟩
  rw [isStationaryOn_twoBody_iff_newton, isStationaryOn_iff_solvesEulerLagrangeOn]
  constructor
  · rintro ⟨hs, hxs, hmem, h⟩
    obtain ⟨hrs, hcs⟩ := hcontDiff.1 hxs
    have key : ∀ t ∈ s, deriv (deriv c) t = 0
        ∧ (m₁ * m₂ / (m₁ + m₂)) • deriv (deriv r) t = -∇ V (r t) := by
      intro t ht
      obtain ⟨ha1, ha2⟩ := hacc hs hrs hcs t ht
      obtain ⟨he1, he2⟩ := h t ht
      rw [ha1] at he1
      rw [ha2] at he2
      constructor
      · have hsum : (m₁ + m₂) • deriv (deriv c) t = 0 := by
          have := congrArg₂ (· + ·) he1 he2
          simp only [neg_add_cancel] at this
          rw [← this]
          match_scalars <;> field_simp
          ring
        exact (smul_eq_zero.1 hsum).resolve_left hM
      · have hrel : (m₁ * m₂ / (m₁ + m₂)) • deriv (deriv r) t
            = (m₂ / (m₁ + m₂)) • (m₁ • (deriv (deriv c) t + (m₂ / (m₁ + m₂)) • deriv (deriv r) t))
              - (m₁ / (m₁ + m₂))
                • (m₂ • (deriv (deriv c) t - (m₁ / (m₁ + m₂)) • deriv (deriv r) t)) := by
          match_scalars <;> field_simp <;> ring
        rw [hrel, he1, he2]
        change _ = -∇ V ((x t).1 - (x t).2)
        match_scalars
        field_simp
        ring
    refine ⟨(solvesEulerLagrangeOn_natural_iff _ _ hs r).2 ⟨hrs, hmem, fun t ht => (key t ht).2⟩,
      hcs, fun t ht => (key t ht).1⟩
  · rintro ⟨hrel, hcs, hca⟩
    have hs := hrel.isOpen
    obtain ⟨hrs, hmem, hn⟩ := (solvesEulerLagrangeOn_natural_iff _ _ hs r).1 hrel
    refine ⟨hs, hcontDiff.2 ⟨hrs, hcs⟩, hmem, fun t ht => ?_⟩
    obtain ⟨ha1, ha2⟩ := hacc hs hrs hcs t ht
    have he : (m₁ * m₂ / (m₁ + m₂)) • deriv (deriv r) t = -∇ V (r t) := hn t ht
    rw [ha1, ha2, hca t ht, zero_add, zero_sub, smul_neg, smul_smul, smul_smul]
    constructor
    · rw [← mul_div_assoc, he]
    · rw [← mul_div_assoc, mul_comm m₂, he, neg_neg]

omit [CompleteSpace E] in
/-- A path without acceleration during an open interval of times is uniform: the centre of mass of
two bodies moves as `R(t) = R₀ + t V₀`. -/
theorem centreOfMass_eq (hs : IsOpen s) (hs' : IsPreconnected s)
    (hc : ContDiffOn ℝ 2 (centreOfMass m₁ m₂ x) s)
    (ha : ∀ t ∈ s, deriv (deriv (centreOfMass m₁ m₂ x)) t = 0) :
    ∃ R₀ V₀ : E, ∀ t ∈ s, centreOfMass m₁ m₂ x t = R₀ + t • V₀ := by
  set c := centreOfMass m₁ m₂ x with hcdef
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, h₀⟩
  · exact ⟨0, 0, fun t ht => ht.elim⟩
  have hv : ∀ t ∈ s, deriv c t = deriv c t₀ := fun t ht =>
    eq_of_hasDerivAt_zero hs hs' (fun u hu => by
      have h := hasDerivAt_deriv_of_contDiffOn hs hc hu
      rwa [ha u hu] at h) ht h₀
  refine ⟨c t₀ - t₀ • deriv c t₀, deriv c t₀, fun t ht => ?_⟩
  have h : c t - t • deriv c t₀ = c t₀ - t₀ • deriv c t₀ := by
    refine eq_of_hasDerivAt_zero (f := fun u => c u - u • deriv c t₀) hs hs' (fun u hu => ?_) ht h₀
    have h := (hasDerivAt_of_contDiffOn hs hc hu).fun_sub
      ((hasDerivAt_id u).smul_const (deriv c t₀))
    rwa [one_smul, hv u hu, sub_self] at h
  rw [← h, sub_add_cancel]

end PhysicsMath.ClassicalMechanics.Kepler
