module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PhysicsMath.ClassicalMechanics.Hamiltonian.Evolution

/-!
# Symmetries and conservation laws in Hamiltonian form

A function `G` on phase space generates a **flow**: the curves `x' = J dG(x)`. Since
`{H, G} = dH(J dG)`, the bracket `{H, G}` is the rate at which `H` changes along the flow of `G`.
Hence `{G, H} = 0` if and only if `H` is constant along the flow curves of `G`, and, by
`Hamiltonian/Evolution.lean`, if and only if `G` is conserved by `H`. This is Noether's theorem
and its converse in Hamiltonian form.

The flow curves that are needed are local ones: for `G` of class `C²` on an open set they exist
through every point (Picard–Lindelöf), so existence is not a hypothesis. No new physical
assumption is used.

For a bounded linear `A : E → E`, the point transformations `q ↦ exp(sA) q` of the configuration
space, together with `p ↦ p ∘ exp(-sA)`, are the flow of `G_A(q, p) = p(A q)`, and translations
`q ↦ q + s a` are the flow of the momentum component `p(a)`. Invariance of `H` under them gives the
conservation of `G_A` and of `p(a)`.

## Not covered
Generators that depend on time, and symmetries that change `H` by a total derivative (Galilean
boosts).

## Main results
- `bracket_eq_zero_iff_const_along_flow`
- `isConserved_iff_const_along_flow`
- `isConserved_momentum_of_translation_invariant`
- `isConserved_linearGenerator_of_invariant`
- `poissonBracket_linearGenerator`: `{G_A, G_B} = G_{[A, B]}`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §9, §42
-/

@[expose] public section

open PhysicsMath.Mathematics Set NormedSpace
open scoped ContDiff Topology

namespace PhysicsMath.ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A **flow curve** of the generator `G` in the set `U`, on the times `I`: `x' = J dG(x)`. -/
def IsFlowCurveOn (G : Phase E → ℝ) (U : Set (Phase E)) (I : Set ℝ) (z : ℝ → Phase E) : Prop :=
  ∀ s ∈ I, z s ∈ U ∧ HasDerivAt z (poissonTensor (fderiv ℝ G (z s))) s

variable {G F : Phase E → ℝ} {U : Set (Phase E)}

/-- Through every point of `U` passes a flow curve of a `C²` generator `G`. -/
theorem exists_isFlowCurveOn (hU : IsOpen U) (hG : ContDiffOn ℝ 2 G U) {x : Phase E}
    (hx : x ∈ U) : ∃ ε > (0 : ℝ), ∃ z : ℝ → Phase E, z 0 = x ∧
      IsFlowCurveOn G U (Ioo (-ε) ε) z := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- `G` as a Hamiltonian that does not depend on time
  let K : Hamiltonian E :=
    { toFun := fun _ q p => G (q, p)
      domain := {w | w.2 ∈ U}
      isOpen_domain := hU.preimage continuous_snd
      contDiffOn := hG.comp contDiffOn_snd fun _ hw => hw }
  obtain ⟨ε, hε, z, hz0, hz⟩ := exists_isHamiltonSolutionOn (H := K) (t₀ := 0) (x₀ := x) hx
  rw [zero_sub, zero_add] at hz
  exact ⟨ε, hε, z, hz0, fun s hs => hz s hs⟩

omit [FiniteDimensional ℝ E] in
/-- The rate of change of `F` along a flow curve of `G` is `{F, G}`. -/
theorem hasDerivAt_along_flow [FiniteDimensional ℝ E] {I : Set ℝ} {z : ℝ → Phase E}
    (hz : IsFlowCurveOn G U I z) {s : ℝ} (hs : s ∈ I) (hF : DifferentiableAt ℝ F (z s)) :
    HasDerivAt (fun r => F (z r)) (poissonBracket F G (z s)) s :=
  HasFDerivAt.comp_hasDerivAt (l := F) (f := z) s hF.hasFDerivAt (hz s hs).2

/-- **`{F, G} = 0` iff `F` is constant along the flow of `G`**, on an open set `U`. -/
theorem bracket_eq_zero_iff_const_along_flow (hU : IsOpen U) (hG : ContDiffOn ℝ 2 G U)
    (hF : ∀ x ∈ U, DifferentiableAt ℝ F x) :
    (∀ x ∈ U, poissonBracket F G x = 0) ↔
      ∀ (I : Set ℝ) (z : ℝ → Phase E), IsOpen I → IsPreconnected I → IsFlowCurveOn G U I z →
        ∀ s₁ ∈ I, ∀ s₂ ∈ I, F (z s₁) = F (z s₂) := by
  constructor
  · intro h I z hI hI' hz s₁ hs₁ s₂ hs₂
    have hd : ∀ s ∈ I, HasDerivAt (fun r => F (z r)) 0 s := fun s hs => by
      have := hasDerivAt_along_flow hz hs (hF _ (hz s hs).1)
      rwa [h _ (hz s hs).1] at this
    exact hI.is_const_of_deriv_eq_zero hI'
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) hs₁ hs₂
  · intro h x hx
    obtain ⟨ε, hε, z, hz0, hz⟩ := exists_isFlowCurveOn hU hG hx
    have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    have hd := hasDerivAt_along_flow hz h0 (hF _ (hz 0 h0).1)
    have hconst : (fun r => F (z r)) =ᶠ[𝓝 0] fun _ => F (z 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs
      exact h _ _ isOpen_Ioo isPreconnected_Ioo hz s hs 0 h0
    have := hd.unique ((hasDerivAt_const (0 : ℝ) (F (z 0))).congr_of_eventuallyEq hconst)
    rwa [hz0] at this

/-- **Noether's theorem and its converse**: a time-independent `G` of class `C²` is conserved by
`H` if and only if at every time `H` is constant along the flow curves of `G`. -/
theorem isConserved_iff_const_along_flow (H : Hamiltonian E)
    (hG : ∀ w ∈ H.domain, ContDiffAt ℝ 2 G w.2) :
    IsConserved H (fun _ => G) ↔
      ∀ (t : ℝ) (I : Set ℝ) (z : ℝ → Phase E), IsOpen I → IsPreconnected I →
        IsFlowCurveOn G {x | (t, x) ∈ H.domain} I z →
        ∀ s₁ ∈ I, ∀ s₂ ∈ I, H.slice t (z s₁) = H.slice t (z s₂) := by
  rw [isConserved_iff_bracket_eq_zero fun w hw => (hG w hw).differentiableAt two_ne_zero]
  have key : ∀ t : ℝ, (∀ x, (t, x) ∈ H.domain → poissonBracket G (H.slice t) x = 0) ↔
      ∀ (I : Set ℝ) (z : ℝ → Phase E), IsOpen I → IsPreconnected I →
        IsFlowCurveOn G {x | (t, x) ∈ H.domain} I z →
        ∀ s₁ ∈ I, ∀ s₂ ∈ I, H.slice t (z s₁) = H.slice t (z s₂) := by
    intro t
    have hU : IsOpen {x : Phase E | (t, x) ∈ H.domain} :=
      H.isOpen_domain.preimage (Continuous.prodMk_right t)
    refine Iff.trans (forall₂_congr fun x _ => ?_)
      (bracket_eq_zero_iff_const_along_flow hU
        (fun x hx => (hG (t, x) hx).contDiffWithinAt)
        fun x hx => (H.contDiffAt_slice hx).differentiableAt two_ne_zero)
    rw [poissonBracket_antisymm, neg_eq_zero]
  exact ⟨fun h t => (key t).1 fun x hx => h t x hx, fun h t x hx => (key t).2 (h t) x hx⟩

/-- If `H` is constant along the curves `s ↦ γ s` through every state, which are the flow of `G`
at `s = 0`, then `G` is conserved. -/
theorem isConserved_of_invariant_curve (H : Hamiltonian E)
    (hG : ∀ w ∈ H.domain, DifferentiableAt ℝ G w.2)
    (h : ∀ t x, (t, x) ∈ H.domain → ∃ γ : ℝ → Phase E, γ 0 = x ∧
      HasDerivAt γ (poissonTensor (fderiv ℝ G x)) 0 ∧
      ∀ s, (t, γ s) ∈ H.domain → H.slice t (γ s) = H.slice t x) :
    IsConserved H (fun _ => G) := by
  rw [isConserved_iff_bracket_eq_zero hG]
  intro t x hx
  obtain ⟨γ, h0, hγ, hinv⟩ := h t x hx
  have hd : HasDerivAt (fun s => H.slice t (γ s)) (poissonBracket (H.slice t) G x) 0 := by
    subst h0
    exact HasFDerivAt.comp_hasDerivAt (l := H.slice t) (f := γ) 0
      ((H.contDiffAt_slice hx).differentiableAt two_ne_zero).hasFDerivAt hγ
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), (t, γ s) ∈ H.domain := by
    have hc : ContinuousAt (fun s => (t, γ s)) 0 := continuousAt_const.prodMk hγ.continuousAt
    exact hc.preimage_mem_nhds (H.isOpen_domain.mem_nhds (by rw [h0]; exact hx))
  have hconst : (fun s => H.slice t (γ s)) =ᶠ[𝓝 0] fun _ => H.slice t x :=
    hmem.mono hinv
  have := hd.unique ((hasDerivAt_const (0 : ℝ) (H.slice t x)).congr_of_eventuallyEq hconst)
  rw [poissonBracket_antisymm, this, neg_zero]

/-- The generator `G_A(q, p) = p(A q)` of the point transformations `q ↦ exp(sA) q`. -/
def linearGenerator (A : E →L[ℝ] E) : Phase E → ℝ := fun x => x.2 (A x.1)

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_linearGenerator (A : E →L[ℝ] E) (x : Phase E) :
    HasFDerivAt (linearGenerator A)
      (x.2.comp (A.comp (.fst ℝ E (StrongDual ℝ E)))
        + (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).flip (A x.1)) x :=
  hasFDerivAt_snd.clm_apply (A.comp (.fst ℝ E (StrongDual ℝ E))).hasFDerivAt

omit [FiniteDimensional ℝ E] in
theorem fderiv_linearGenerator_apply (A : E →L[ℝ] E) (x : Phase E) (v : E)
    (π : StrongDual ℝ E) : fderiv ℝ (linearGenerator A) x (v, π) = x.2 (A v) + π (A x.1) := by
  rw [(hasFDerivAt_linearGenerator A x).fderiv]
  rfl

/-- The vector field of `G_A`: `q' = A q`, `p' = -p ∘ A`. -/
theorem poissonTensor_fderiv_linearGenerator (A : E →L[ℝ] E) (x : Phase E) :
    poissonTensor (fderiv ℝ (linearGenerator A) x) = (A x.1, -x.2.comp A) := by
  rw [poissonTensor_apply]
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun v => ?_)
  · apply (evalDual E).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    refine ContinuousLinearMap.ext fun π => ?_
    simp [fderiv_linearGenerator_apply]
  · simp [fderiv_linearGenerator_apply]

/-- **The brackets of linear generators** are those of the commutators:
`{G_A, G_B} = G_{AB - BA}`. -/
theorem poissonBracket_linearGenerator (A B : E →L[ℝ] E) :
    poissonBracket (linearGenerator A) (linearGenerator B)
      = linearGenerator (A.comp B - B.comp A) := by
  funext x
  rw [poissonBracket, bracket, poissonTensor_fderiv_linearGenerator,
    fderiv_linearGenerator_apply]
  simp [linearGenerator, sub_eq_add_neg]

/-- `{G_A, p(a)} = p(A a)`. -/
theorem poissonBracket_linearGenerator_momentumFn (A : E →L[ℝ] E) (a : E) :
    poissonBracket (linearGenerator A) (momentumFn a) = momentumFn (A a) := by
  funext x
  rw [poissonBracket_momentumFn, fderiv_linearGenerator_apply]
  simp [momentumFn]

/-- **Momentum conservation**: if `H` is invariant under the translations `q ↦ q + s a`, the
momentum component `p(a)` is conserved. -/
theorem isConserved_momentum_of_translation_invariant (H : Hamiltonian E) (a : E)
    (h : ∀ (t s : ℝ) (q : E) (p : StrongDual ℝ E), (t, q, p) ∈ H.domain →
      (t, q + s • a, p) ∈ H.domain → H.toFun t (q + s • a) p = H.toFun t q p) :
    IsConserved H (fun _ => momentumFn a) := by
  refine isConserved_of_invariant_curve H
    (fun w _ => (hasFDerivAt_momentumFn a w.2).differentiableAt) fun t x hx => ?_
  refine ⟨fun s => (x.1 + s • a, x.2), by simp, ?_, fun s hs => h t s _ _ hx hs⟩
  have hX : poissonTensor (fderiv ℝ (momentumFn a) x) = (a, 0) := by
    rw [(hasFDerivAt_momentumFn a x).fderiv, poissonTensor_apply]
    refine Prod.ext ?_ (ContinuousLinearMap.ext fun v => by simp)
    apply (evalDual E).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ContinuousLinearMap.ext fun π => by simp
  rw [hX]
  have hq : HasDerivAt (fun s : ℝ => x.1 + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x.1
  exact hq.prodMk (hasDerivAt_const 0 x.2)

/-- **Conservation of `p(A q)`**: if `H` is invariant under the point transformations
`(q, p) ↦ (exp(sA) q, p ∘ exp(-sA))`, then `p(A q)` is conserved. For the rotations of space these
are the components of the angular momentum. -/
theorem isConserved_linearGenerator_of_invariant (H : Hamiltonian E) (A : E →L[ℝ] E)
    (h : ∀ (t s : ℝ) (q : E) (p : StrongDual ℝ E), (t, q, p) ∈ H.domain →
      (t, exp (s • A) q, p.comp (exp (-(s • A)))) ∈ H.domain →
      H.toFun t (exp (s • A) q) (p.comp (exp (-(s • A)))) = H.toFun t q p) :
    IsConserved H (fun _ => linearGenerator A) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine isConserved_of_invariant_curve H
    (fun w _ => (hasFDerivAt_linearGenerator A w.2).differentiableAt) fun t x hx => ?_
  refine ⟨fun s => (exp (s • A) x.1, x.2.comp (exp (-(s • A)))), by simp [ContinuousLinearMap.one_def], ?_,
    fun s hs => h t s _ _ hx hs⟩
  rw [poissonTensor_fderiv_linearGenerator]
  have h1 : HasDerivAt (fun s : ℝ => exp (s • A)) A 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => exp (-(s • A))) (-A) 0 := by
    simpa [smul_neg] using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) (0 : ℝ)
  have hq : HasDerivAt (fun s : ℝ => exp (s • A) x.1) (A x.1) 0 := by
    simpa using h1.clm_apply (hasDerivAt_const (0 : ℝ) x.1)
  have hp : HasDerivAt (fun s : ℝ => x.2.comp (exp (-(s • A)))) (-x.2.comp A) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x.2).clm_comp h2
  exact hq.prodMk hp

end PhysicsMath.ClassicalMechanics
