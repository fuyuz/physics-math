module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Mathematics.JumpFunction
public import PhysicsMath.StatisticalMechanics.HardSpheres.CollisionSums
public import PhysicsMath.StatisticalMechanics.HardSpheres.Marginals

/-!
# The BBGKY hierarchy of hard spheres

The density `f⁽ˢ⁾` of `s` out of `N` hard spheres is not given by an equation of its own: the
collisions with the other spheres involve the density of `s + 1` spheres. For a test function `φ`
of `s` spheres that does not change in the collisions among them, in weak form,

`∫ φ f⁽ˢ⁾_t - ∫ φ f⁽ˢ⁾_0 = ∫₀ᵗ ∫ (∑ v_i·∇_{x_i} φ) f⁽ˢ⁾_r`
`  + (N - s) ε² ∑_{i ≤ s} ∫₀ᵗ ∫ ∫ ∫ ((v - v_i)·ω)₋ (φ(a') - φ(a)) f⁽ˢ⁺¹⁾_r(a, x_i + εω, v)`
`  dω dv da`,

where `a'` is `a` with `v_i` changed by the collision with the sphere at `x_i + εω` with the
velocity `v`. The density `f⁽ˢ⁺¹⁾` is needed where two spheres touch, a set without volume. Its
values there are given by the initial density at the initial state of the motion through that
configuration (`boundaryMarginal`).

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`). The spheres are indistinguishable: the initial
density `f₀` is symmetric under their exchange.

## What is assumed about the density
`f₀` is measurable and integrable on the phase space, and the initial density carried by the
collisions up to the time `t` is finite:
`(r, y) ↦ f₀ (backState ε r y)` is integrable with respect to `dr × contactMeasure`. Integrability
of `f₀` alone does not give this, since the number of collisions need not have a finite mean.

## Main definitions
- `boundaryMarginal ε h f₀ r`: the density of `s + 1` spheres at the time `r` in contact
- `collisionTerm ε i F φ`: the term of the collisions of the sphere `i` with a further sphere

## Main results
- `bbgky`: the hierarchy in weak form
- `bbgky_one`: its first equation
- `bbgky_one_duhamel`: Duhamel's formula for the first equation

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open MeasureTheory Set Filter Matrix PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.KineticTheory
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N s m : ℕ} {ε t r : ℝ} {z : State N} {f₀ : State N → ℝ}

/-! ## The motion from almost every state -/

/-- For almost every state the flow is the trajectory. -/
theorem ae_flow_eq_trajectory (hε : 0 < ε) (t : ℝ) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N → flow ε t z = trajectory ε t z := by
  filter_upwards [ae_mem_regularSet (N := N) hε, ae_flow_eq_motion (N := N) hε t] with z h1 h3 hD
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem (h1 hD)
  rw [trajectory_eq (h1 hD) hf]
  exact funext (h3 hD x v hf.motion fun k => congrFun hf.init k).1

/-- A mean of `F` at the time `t` is a mean over the initial states. -/
theorem integral_mul_density (hε : 0 < ε) (t : ℝ) {F : State N → ℝ} (hF : Measurable F)
    (hf : Measurable f₀) :
    ∫ z in phaseSpace ε N, F z * density ε f₀ t z
      = ∫ z in phaseSpace ε N, F (flow ε t z) * f₀ z := by
  have hmp := measurePreserving_flow (N := N) hε t
  have hm : Measurable fun z => F z * density ε f₀ t z :=
    hF.mul (hf.comp (measurable_flow ε (-t)))
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
  refine (ae_flow_add (N := N) hε (-t) t).mono fun z h hD => ?_
  have h' := h hD
  rw [neg_add_cancel, flow_zero] at h'
  rw [density, ← h']

theorem integrableOn_density (hε : 0 < ε) (t : ℝ) (hf : IntegrableOn f₀ (phaseSpace ε N)) :
    IntegrableOn (density ε f₀ t) (phaseSpace ε N) :=
  (measurePreserving_flow (N := N) hε (-t)).integrable_comp_of_integrable hf

/-! ## Exchanging spheres -/

private theorem follows_comp_perm (hε : 0 < ε) (σ : Equiv.Perm (Fin N))
    (hzσ : z ∘ σ ∈ regularSet ε N) {x v x' v' : ℝ → Fin N → Space3}
    (hf : Follows ε z x v) (hf' : Follows ε (z ∘ σ) x' v') :
    (∀ r, x' r = x r ∘ σ) ∧ ∀ r, v' r = v r ∘ σ := by
  have hm : IsEternalMotion ε (fun r => x r ∘ σ) (fun r => v r ∘ σ) := fun a T =>
    (hf.motion a T).comp_perm σ
  have h0 : ∀ i j, ¬InContact ε (x' 0) i j := by
    intro i j hc
    have hsep := (exists_follows_of_mem hzσ).1
    have e : ∀ k, x' 0 k = ((z ∘ σ) k).1 := fun k => congrArg Prod.fst (congrFun hf'.init k)
    refine (hsep i j hc.1).ne' ?_
    rw [← e, ← e]
    exact hc.2
  have h := hf'.motion.unique hm hε hf'.binary h0
    (funext fun k => (congrArg Prod.fst (congrFun hf.init (σ k))).trans
      (congrArg Prod.fst (congrFun hf'.init k)).symm)
    (funext fun k => (congrArg Prod.snd (congrFun hf.init (σ k))).trans
      (congrArg Prod.snd (congrFun hf'.init k)).symm)
  exact ⟨fun r => (congrFun h.1 r).symm, fun r => (congrFun h.2 r).symm⟩

/-- Exchanging the spheres in the initial state exchanges them in the sum over the collisions. -/
private theorem collisionSum_comp_perm (hε : 0 < ε) (σ : Equiv.Perm (Fin N))
    (hz : z ∈ regularSet ε N) (hzσ : z ∘ σ ∈ regularSet ε N) (t : ℝ) (i j : Fin N)
    (g g' : ℝ × State N → ℝ) (hg : ∀ (r : ℝ) (y : State N), g (r, y ∘ σ) = g' (r, y)) :
    collisionSum ε t i j g (z ∘ σ) = collisionSum ε t (σ i) (σ j) g' z := by
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
  obtain ⟨-, x', v', hf'⟩ := exists_follows_of_mem hzσ
  obtain ⟨hx, hv⟩ := follows_comp_perm hε σ hzσ hf hf'
  have htimes : contactTimes ε i j (z ∘ σ) = contactTimes ε (σ i) (σ j) z := by
    ext r
    rw [mem_contactTimes_iff hzσ hf', mem_contactTimes_iff hz hf, hx]
    exact and_congr σ.injective.ne_iff.symm Iff.rfl
  have hstate : ∀ r, incomingState ε r (z ∘ σ) = incomingState ε r z ∘ σ := by
    intro r
    obtain ⟨u, hu⟩ := hf.motion.exists_incoming r
    have hu' : IsIncomingVelocity x' v' r (u ∘ σ) := by
      refine hu.mono fun q hq => ?_
      refine ⟨by rw [hv, hq.1], ?_⟩
      rw [hx, hx, hq.2]
      rfl
    rw [incomingState_eq hzσ hf' hu', incomingState_eq hz hf hu, hx]
    rfl
  refine Finset.sum_congr (Set.Finite.toFinset_inj.2 (by rw [htimes])) fun r _ => ?_
  simp only [hstate, hg]

/-! ## The collisions that change a function of the first spheres -/

private theorem measurable_comp_incoming {F : State N → ℝ} (hF : Measurable F) :
    Measurable fun p : ℝ × State N => F (incomingState ε p.1 p.2) :=
  hF.comp (measurable_incomingState ε)

/-- The index of the sphere `i` among the first `s`. -/
private def first (h : s + m = N) (i : Fin s) : Fin N := Fin.cast h (Fin.castAdd m i)

/-- The index of the sphere `j` among the others. -/
private def rest (h : s + m = N) (j : Fin m) : Fin N := Fin.cast h (Fin.natAdd s j)

private theorem first_ne_rest (h : s + m = N) (i : Fin s) (j : Fin m) : first h i ≠ rest h j := by
  intro e
  have := congrArg Fin.val e
  simp only [first, rest, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

private theorem first_injective (h : s + m = N) : Function.Injective (first h) := fun _ _ e =>
  Fin.castAdd_injective _ _ (Fin.cast_injective _ e)

private theorem rest_injective (h : s + m = N) : Function.Injective (rest h) := fun _ _ e =>
  Fin.natAdd_injective _ _ (Fin.cast_injective _ e)

private theorem first_or_rest (h : s + m = N) (k : Fin N) :
    (∃ i, k = first h i) ∨ ∃ j, k = rest h j := by
  obtain ⟨x, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective k
  rcases x with i | j
  exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨j, rfl⟩]

/-- **The jumps of a function of the first spheres** come from the collisions of one of them with
one of the others, if the function does not change in the collisions among the first. -/
private theorem sum_jumps (hε : 0 < ε) (h : s + m = N) (hz : z ∈ regularSet ε N)
    (honly : ∀ i j : Fin N, ∀ r ∈ contactTimes ε i j z ∩ Ioi 0, ∀ a b : Fin N,
      InContact ε (fun k => (trajectory ε r z k).1) a b → a = i ∧ b = j ∨ a = j ∧ b = i)
    {ψ : ℝ → State s → ℝ} (hinv : ∀ r, IsCollisionInvariantTest ε (ψ r)) (t : ℝ) :
    ∑ r ∈ (finite_allContactTimes ε z 0 t).toFinset,
        (ψ r (firstStates h (trajectory ε r z)) - ψ r (firstStates h (incomingState ε r z)))
      = ∑ i : Fin s, ∑ j : Fin m, collisionSum ε t (rest h j) (first h i)
          (fun p => ψ p.1 (firstStates h (collidePair ε (rest h j) (first h i) p.2))
            - ψ p.1 (firstStates h p.2)) z := by
  classical
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
  set J : ℝ → ℝ := fun r =>
    ψ r (firstStates h (trajectory ε r z)) - ψ r (firstStates h (incomingState ε r z)) with hJ
  set C : Fin s × Fin m → Set ℝ := fun p => contactTimes ε (rest h p.2) (first h p.1) z with hC
  -- at each time of contact at most one of the pairs touches
  have key : ∀ r ∈ (finite_allContactTimes ε z 0 t).toFinset,
      J r = ∑ p : Fin s × Fin m, if r ∈ C p then J r else 0 := by
    intro r hr
    rw [Set.Finite.mem_toFinset] at hr
    obtain ⟨⟨a, b, hab⟩, hr0, hrt⟩ := hr
    have hone := honly a b r ⟨hab, hr0⟩
    by_cases hp : ∃ p, r ∈ C p
    · obtain ⟨p, hp⟩ := hp
      have huniq : ∀ q, r ∈ C q → q = p := by
        intro q hq
        have h1 := honly _ _ r ⟨hp, hr0⟩ _ _ hq.2
        rcases h1 with ⟨e1, e2⟩ | ⟨e1, -⟩
        · exact Prod.ext (first_injective h e2) (rest_injective h e1)
        · exact absurd e1.symm (first_ne_rest h _ _)
      rw [Finset.sum_eq_single p (fun q _ hqp => ite_eq_right fun hq => hqp (huniq q hq))
        (fun hp' => absurd (Finset.mem_univ p) hp'), ite_eq_left hp]
    rw [Finset.sum_eq_zero fun p _ => ite_eq_right fun hq => hp ⟨p, hq⟩]
    -- the pair is among the first spheres or among the others
    have hab' : InContact ε (x r) a b := (mem_contactTimes_iff hz hf).1 hab
    have htr : firstStates h (trajectory ε r z)
        = stateOf (fun i => x r (first h i)) (fun i => v r (first h i)) := by
      rw [trajectory_eq hz hf]
      rfl
    obtain ⟨u, hu⟩ := hf.motion.exists_incoming r
    have hin : firstStates h (incomingState ε r z)
        = stateOf (fun i => x r (first h i)) (fun i => u (first h i)) := by
      rw [incomingState_eq hz hf hu]
      rfl
    have hv := hf.motion.velocity_eq_afterCollisions hε hu (hf.binary r)
    have honly' : ∀ c d : Fin N, InContact ε (x r) c d → c = a ∧ d = b ∨ c = b ∧ d = a := by
      intro c d hcd
      refine hone c d ?_
      rw [trajectory_eq hz hf]
      exact hcd
    rcases first_or_rest h a with ⟨ia, rfl⟩ | ⟨ja, rfl⟩ <;>
      rcases first_or_rest h b with ⟨ib, rfl⟩ | ⟨jb, rfl⟩
    · -- a collision among the first spheres
      have hsub : HasBinaryContacts ε (fun i => x r (first h i)) := by
        intro c d e h1 h2
        have h1' : InContact ε (x r) (first h c) (first h d) :=
          ⟨(first_injective h).ne h1.1, h1.2⟩
        have h2' : InContact ε (x r) (first h c) (first h e) :=
          ⟨(first_injective h).ne h2.1, h2.2⟩
        exact first_injective h (hf.binary r _ _ _ h1' h2')
      have hav : (fun i => v r (first h i))
          = afterCollisions ε (fun i => x r (first h i)) (fun i => u (first h i)) := by
        funext c
        rw [hv]
        unfold afterCollisions
        by_cases hc : ∃ d, InContact ε (fun i => x r (first h i)) c d
        · obtain ⟨d, hd⟩ := hc
          have hd' : InContact ε (x r) (first h c) (first h d) :=
            ⟨(first_injective h).ne hd.1, hd.2⟩
          rw [ite_eq_left (show ∃ l, InContact ε (x r) (first h c) l from ⟨_, hd'⟩),
            ite_eq_left (show ∃ l, InContact ε (fun i => x r (first h i)) c l from ⟨d, hd⟩),
            (hf.binary r).partner_eq hd', hsub.partner_eq hd]
        rw [ite_eq_right hc, ite_eq_right]
        rintro ⟨l, hl⟩
        have hl' : ∃ d, l = first h d := by
          rcases honly' _ _ hl with ⟨-, e⟩ | ⟨-, e⟩
          exacts [⟨ib, e⟩, ⟨ia, e⟩]
        obtain ⟨d, rfl⟩ := hl'
        exact hc ⟨d, fun e => hl.1 (congrArg _ e), hl.2⟩
      simp only [hJ]
      rw [htr, hin, hav, sub_eq_zero]
      refine hinv r _ _ (fun i j hij => ?_) hsub
      exact hf.motion.outside r ((first_injective h).ne hij)
    · exact absurd (show ∃ p, r ∈ C p from
        ⟨(ia, jb), (mem_contactTimes_iff hz hf).2 hab'.symm⟩) hp
    · exact absurd (show ∃ p, r ∈ C p from
        ⟨(ib, ja), (mem_contactTimes_iff hz hf).2 hab'⟩) hp
    · -- a collision among the other spheres
      have hfree : ∀ c, v r (first h c) = u (first h c) := by
        intro c
        rw [hv]
        unfold afterCollisions
        refine ite_eq_right fun ⟨l, hl⟩ => ?_
        rcases honly' _ _ hl with ⟨e, -⟩ | ⟨e, -⟩
        exacts [first_ne_rest h _ _ e, first_ne_rest h _ _ e]
      simp only [hJ]
      rw [htr, hin, funext hfree, sub_self]
  change ∑ r ∈ (finite_allContactTimes ε z 0 t).toFinset, J r = _
  rw [Finset.sum_congr rfl key, Finset.sum_comm,
    ← Fintype.sum_prod_type' (f := fun i j => collisionSum ε t (rest h j) (first h i)
      (fun p => ψ p.1 (firstStates h (collidePair ε (rest h j) (first h i) p.2))
        - ψ p.1 (firstStates h p.2)) z)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter, collisionSum]
  refine Finset.sum_congr (Finset.ext fun r => ?_) fun r hr => ?_
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, hC, mem_inter_iff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨_, _, h.1⟩, h.2⟩, h.1⟩⟩
  rw [Set.Finite.mem_toFinset] at hr
  have hr0 : 0 < r := hr.2.1
  have htr := trajectory_eq_collidePair hε hz hr.1 (honly _ _ r ⟨hr.1, hr0⟩)
  simp only [hJ, htr]

/-! ## Adding a sphere in contact -/

/-- The state of the first `s` spheres after the sphere `i` has collided with a further sphere at
`x_i + εω` that has the velocity `v`. -/
def afterAdded (a : State s) (i : Fin s) (v ω : Space3) : State s :=
  Function.update a i ((a i).1, (a i).2 + ((v - (a i).2) ⬝ᵥ ω) • ω)

/-- The state of `s + 1` spheres in which the last one touches the sphere `i`, at `x_i + εω`, with
the velocity `v`. -/
def addSphere (ε : ℝ) (a : State s) (i : Fin s) (v ω : Space3) : State (s + 1) :=
  Fin.snoc a ((a i).1 + ε • ω, v)

/-- **The density of `s + 1` spheres in contact** at the time `r`: at a configuration of all
spheres it is the initial density at the initial state of the motion through it, and the other
spheres are integrated out. -/
noncomputable def boundaryMarginal (ε : ℝ) (h : s + 1 + m = N) (f₀ : State N → ℝ) (r : ℝ)
    (w : State (s + 1)) : ℝ :=
  marginal ε h (fun y => f₀ (backState ε r y)) w

/-- **The collision term** of the sphere `i` with a further sphere, for the density `F` of the
`s + 1` spheres in contact and the test function `φ`. -/
noncomputable def collisionTerm (ε : ℝ) (i : Fin s) (F : State (s + 1) → ℝ) (φ : State s → ℝ) : ℝ :=
  ∫ a : State s, ∫ v : Space3, ∫ ω, max (-((v - (a i).2) ⬝ᵥ ω)) 0
    * (φ (afterAdded a i v ω) - φ a) * F (addSphere ε a i v ω) ∂sphereMeasure 3

/-! ## The change of variables at the boundary -/

private theorem measurePreserving_prod_right_comm {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (κ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite κ] :
    MeasurePreserving (fun x : (α × β) × γ => ((x.1.1, x.2), x.1.2)) ((μ.prod ν).prod κ)
      ((μ.prod κ).prod ν) := by
  have h1 := measurePreserving_prodAssoc μ ν κ
  have h2 := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := κ))
  have h3 := (measurePreserving_prodAssoc μ κ ν).symm
  exact h3.comp (h2.comp h1)

/-- An integral over `a, b, u, ω` with `b` moved to the inside. -/
private theorem integral_inner_second {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    {ρ : Measure δ} [SFinite μ] [SFinite ν] [SFinite κ] [SFinite ρ]
    {H : ((α × β) × γ) × δ → ℝ} (hH : Integrable H (((μ.prod ν).prod κ).prod ρ)) :
    ∫ p, H p ∂((μ.prod ν).prod κ).prod ρ
      = ∫ a, ∫ u, ∫ n, ∫ b, H (((a, b), u), n) ∂ν ∂ρ ∂κ ∂μ := by
  set T : ((α × γ) × δ) × β → ((α × β) × γ) × δ := fun q => (((q.1.1.1, q.2), q.1.1.2), q.1.2)
    with hT
  have h1 := measurePreserving_prod_right_comm (μ.prod κ) ρ ν
  have h2 := (measurePreserving_prod_right_comm μ κ ν).prod (MeasurePreserving.id ρ)
  have hmp : MeasurePreserving T (((μ.prod κ).prod ρ).prod ν) (((μ.prod ν).prod κ).prod ρ) :=
    h2.comp h1
  have hTm : MeasurableEmbedding T := by
    refine MeasurableEquiv.measurableEmbedding
      { toFun := T
        invFun := fun p => (((p.1.1.1, p.1.2), p.2), p.1.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        measurable_toFun := hmp.measurable
        measurable_invFun := ?_ }
    change Measurable fun p : ((α × β) × γ) × δ => (((p.1.1.1, p.1.2), p.2), p.1.1.2)
    fun_prop
  have hint := (hmp.integrable_comp_emb hTm).2 hH
  have hint2 := hint.integral_prod_left
  have e1 := integral_prod _ hint
  have e2 := integral_prod _ hint2
  have e3 := integral_prod _ hint2.integral_prod_left
  rw [← hmp.integral_comp hTm]
  exact e1.trans (e2.trans e3)

/-- The spheres other than the further one. -/
private def otherIndex (h : s + 1 + m = N) (x : Fin s ⊕ Fin m) :
    {l : Fin N // l ≠ Fin.cast h (Fin.castAdd m (Fin.last s))} :=
  Sum.elim (fun i => ⟨Fin.cast h (Fin.castAdd m i.castSucc), fun e => by
      have := congrArg Fin.val e
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc, Fin.val_last] at this
      omega⟩)
    (fun j => ⟨Fin.cast h (Fin.natAdd (s + 1) j), fun e => by
      have := congrArg Fin.val e
      simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, Fin.val_last] at this
      omega⟩) x

private theorem otherIndex_bijective (h : s + 1 + m = N) : Function.Bijective (otherIndex h) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro (i | j) (i' | j') e <;>
      have := congrArg (fun l => (l.1 : ℕ)) e <;>
      simp only [otherIndex, Sum.elim_inl, Sum.elim_inr, Fin.val_cast, Fin.val_castAdd,
        Fin.val_castSucc, Fin.val_natAdd] at this
    · rw [Fin.ext this]
    · omega
    · omega
    · have e' : (j : ℕ) = j' := by omega
      rw [Fin.ext e']
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
    omega

/-- The integral against the flux of a further sphere onto the sphere `i`, in the variables of the
first `s` spheres, the other spheres, and the velocity and direction of the further one. -/
private theorem integral_contactMeasure_added (h : s + 1 + m = N) (i : Fin s)
    {g : State N → ℝ} (hg : Measurable g)
    (hint : Integrable g (contactMeasure ε (Fin.cast h (Fin.castAdd m (Fin.last s)))
      (Fin.cast h (Fin.castAdd m i.castSucc)))) :
    ∫ y, g y ∂contactMeasure ε (Fin.cast h (Fin.castAdd m (Fin.last s)))
        (Fin.cast h (Fin.castAdd m i.castSucc))
      = ε ^ 2 * ∫ a : State s, ∫ v : Space3, ∫ ω, ∫ b : State m,
          max (-((v - (a i).2) ⬝ᵥ ω)) 0
            * (phaseSpace ε N).indicator g (joinStates h (addSphere ε a i v ω) b)
          ∂volume ∂sphereMeasure 3 := by
  set k : Fin N := Fin.cast h (Fin.castAdd m (Fin.last s)) with hk
  set l : Fin N := Fin.cast h (Fin.castAdd m i.castSucc) with hl
  have hlk : l ≠ k := (otherIndex h (Sum.inl i)).2
  set e : Fin s ⊕ Fin m ≃ {l : Fin N // l ≠ k} :=
    Equiv.ofBijective _ (otherIndex_bijective h) with he
  set Q : State s × State m ≃ᵐ Others k :=
    (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin s ⊕ Fin m => Particle).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : {l : Fin N // l ≠ k} => Particle) e) with hQ
  have hQmp : MeasurePreserving Q volume volume := by
    have h1 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin s ⊕ Fin m => Particle)
    have h2 := volume_measurePreserving_piCongrLeft (fun _ : {l : Fin N // l ≠ k} => Particle) e
    have h3 := h2.comp h1
    convert h3 using 6
    funext p
    rfl
  have hQe : ∀ (p : State s × State m) (x : Fin s ⊕ Fin m),
      Q p (e x) = Sum.elim p.1 p.2 x := by
    intro p x
    rw [hQ, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    rcases x with x | x <;> rfl
  have hQl : ∀ p : State s × State m, Q p ⟨l, hlk⟩ = p.1 i := fun p => hQe p (Sum.inl i)
  have hjoin : ∀ (p : State s × State m) (q : Particle),
      joinState k q (Q p) = joinStates h (Fin.snoc p.1 q) p.2 := by
    intro p q
    funext n
    by_cases hn : n = k
    · subst hn
      rw [joinState_self, hk, joinStates_first, Fin.snoc_last]
    obtain ⟨x, hx⟩ := e.surjective ⟨n, hn⟩
    have hxn : n = (e x).1 := by rw [hx]
    rw [joinState_of_ne _ _ hn, show (⟨n, hn⟩ : {l : Fin N // l ≠ k}) = e x from hx.symm, hQe, hxn]
    rcases x with x | x
    · have e1 : (e (Sum.inl x)).1 = Fin.cast h (Fin.castAdd m x.castSucc) := rfl
      rw [e1, joinStates_first, Fin.snoc_castSucc]
      rfl
    · have e1 : (e (Sum.inr x)).1 = Fin.cast h (Fin.natAdd (s + 1) x) := rfl
      rw [e1, joinStates_rest]
      rfl
  set G : State N → ℝ := (phaseSpace ε N).indicator g with hG
  have hGm : Measurable G := hg.indicator (measurableSet_phaseSpace ε N)
  set c : ContactParam k → State N := fun p => contactState ε k l hlk p.1.1 p.1.2 p.2 with hc
  have hcm : Measurable c := measurable_contactState ε k l hlk
  have hwm := measurable_contactWeight ε k l hlk
  -- the integral over the parameters of the contact
  have hμ : ∫ y, g y ∂contactMeasure ε k l
      = ∫ p, (contactWeight ε k l hlk p).toReal * G (c p) ∂paramMeasure k := by
    have h1 : contactMeasureAll ε k l = ((paramMeasure k).withDensity
        (contactWeight ε k l hlk)).map c := by
      rw [contactMeasureAll, dite_eq_left_of_eq_true (eq_true hlk)]
    rw [contactMeasure, ← integral_indicator (measurableSet_phaseSpace ε N), ← hG, h1,
      integral_map hcm.aemeasurable hGm.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hwm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul]
  have hH : Integrable (fun p => (contactWeight ε k l hlk p).toReal * G (c p))
      (paramMeasure k) := by
    have h1 : Integrable G (contactMeasureAll ε k l) := by
      rw [hG, integrable_indicator_iff (measurableSet_phaseSpace ε N)]
      exact hint
    rw [contactMeasureAll, dite_eq_left_of_eq_true (eq_true hlk)] at h1
    have h2 := (integrable_map_measure hGm.aestronglyMeasurable hcm.aemeasurable).1 h1
    have h3 := (integrable_withDensity_iff_integrable_smul' hwm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).1 h2
    simpa only [smul_eq_mul, Function.comp_apply] using h3
  -- in the variables of the first spheres and the others
  set T : ((State s × State m) × Space3) × Space3 → ContactParam k :=
    Prod.map (Prod.map Q id) id with hT
  have hsf : SFinite ((volume : Measure (Others k)).prod (volume : Measure Space3)) := by
    apply Measure.prod.instSFinite
  have hTmp : MeasurePreserving T
      ((((volume : Measure (State s)).prod (volume : Measure (State m))).prod
        (volume : Measure Space3)).prod (sphereMeasure 3)) (paramMeasure k) := by
    have h4 : MeasurePreserving Q ((volume : Measure (State s)).prod (volume : Measure (State m)))
        volume := by
      rw [← Measure.volume_eq_prod]
      exact hQmp
    have h5 : SFinite ((volume : Measure (State s)).prod (volume : Measure (State m))) := by
      apply Measure.prod.instSFinite
    unfold paramMeasure
    exact (h4.prod (MeasurePreserving.id _)).prod (MeasurePreserving.id _)
  have hTe : MeasurableEmbedding T :=
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.prodCongr Q (MeasurableEquiv.refl _))
      (MeasurableEquiv.refl _))).measurableEmbedding
  have hHT := (hTmp.integrable_comp_emb hTe).2 hH
  rw [hμ, ← hTmp.integral_comp hTe, integral_inner_second (by exact hHT),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  have hw : (contactWeight ε k l hlk ((Q (a, b), v), n)).toReal
      = ε ^ 2 * max (-((v - (a i).2) ⬝ᵥ n)) 0 := by
    rw [contactWeight, ENNReal.toReal_ofReal', mul_max_of_nonneg _ _ (sq_nonneg ε), mul_zero]
    dsimp only
    rw [hQl]
  have hcs : c ((Q (a, b), v), n) = joinStates h (addSphere ε a i v n) b := by
    simp only [hc, contactState, hQl]
    exact hjoin (a, b) _
  have hTv : T (((a, b), v), n) = ((Q (a, b), v), n) := rfl
  dsimp only
  rw [hTv, hw, hcs, mul_assoc]

/-! ## The hierarchy -/

private theorem firstStates_contDiff (h : s + m = N) {φ : State s → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 fun z : State N => φ (firstStates h z) :=
  hφ.comp (ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Particle) (first h i)).contDiff

private theorem freeDerivative_firstStates (h : s + m = N) {φ : State s → ℝ}
    (hφ : ContDiff ℝ 1 φ) (z : State N) :
    freeDerivative (fun z : State N => φ (firstStates h z)) z
      = freeDerivative φ (firstStates h z) := by
  set L : State N →L[ℝ] State s :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (first h i) with hL
  have hd : HasFDerivAt (fun z : State N => φ (firstStates h z))
      ((fderiv ℝ φ (firstStates h z)).comp L) z :=
    HasFDerivAt.comp z (hφ.differentiable one_ne_zero (firstStates h z)).hasFDerivAt
      L.hasFDerivAt
  rw [freeDerivative, freeDerivative, hd.fderiv]
  rfl

/-- **The collisions in the mean**: the jumps of a function of the first spheres, which may
depend on the time, averaged with the initial density, are the collision term. -/
private theorem integral_mul_sum_jumps (hε : 0 < ε) (h : s + (m + 1) = N)
    (h' : s + 1 + m = N) (hfm : Measurable f₀)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) z, f₀ (z ∘ σ) = f₀ z) (ht : 0 ≤ t)
    (hcoll : ∀ i : Fin s, Integrable (fun p : ℝ × State N => f₀ (backState ε p.1 p.2))
      ((volume.restrict (Ioc 0 t)).prod (contactMeasure ε
        (Fin.cast h' (Fin.castAdd m (Fin.last s))) (Fin.cast h' (Fin.castAdd m i.castSucc)))))
    {ψ : ℝ → State s → ℝ} (hψ : Measurable fun p : ℝ × State s => ψ p.1 p.2) {C : ℝ}
    (hC : ∀ r a, ‖ψ r a‖ ≤ C) (hinv : ∀ r, IsCollisionInvariantTest ε (ψ r)) :
    Integrable (fun z => f₀ z * ∑ r ∈ (finite_allContactTimes ε z 0 t).toFinset,
        (ψ r (firstStates h (trajectory ε r z)) - ψ r (firstStates h (incomingState ε r z))))
        (volume.restrict (phaseSpace ε N))
      ∧ ∫ z in phaseSpace ε N, f₀ z * ∑ r ∈ (finite_allContactTimes ε z 0 t).toFinset,
          (ψ r (firstStates h (trajectory ε r z)) - ψ r (firstStates h (incomingState ε r z)))
        = (m + 1) * ε ^ 2 * ∑ i : Fin s,
          ∫ r in (0 : ℝ)..t, collisionTerm ε i (boundaryMarginal ε h' f₀ r) (ψ r) := by
  classical
  set μ := volume.restrict (phaseSpace ε N) with hμ
  set Φ : ℝ → State N → ℝ := fun r z => ψ r (firstStates h z) with hΦ
  have hΦm : Measurable fun p : ℝ × State N => Φ p.1 p.2 :=
    hψ.comp (measurable_fst.prodMk ((measurable_firstStates h).comp measurable_snd))
  -- the collisions
  set k : Fin N := Fin.cast h' (Fin.castAdd m (Fin.last s)) with hk
  have hk0 : rest h 0 = k := Fin.ext rfl
  set g : Fin N → Fin s → ℝ × State N → ℝ := fun c i p =>
    Φ p.1 (collidePair ε c (first h i) p.2) - Φ p.1 p.2 with hg
  have hgm : ∀ c i, Measurable (g c i) := fun c i =>
    (hΦm.comp (measurable_fst.prodMk
      ((measurable_collidePair ε c (first h i)).comp measurable_snd))).sub hΦm
  set G : Fin s → ℝ × State N → ℝ := fun i p => g k i p * f₀ (backState ε p.1 p.2) with hG
  have hGm : ∀ i, Measurable (G i) := fun i =>
    (hgm k i).mul (hfm.comp (measurable_backState ε))
  have hGint : ∀ i, Integrable (G i)
      ((volume.restrict (Ioc 0 t)).prod (contactMeasure ε k (first h i))) := fun i => by
    refine (hcoll i).bdd_mul (c := C + C)
      (hgm k i).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    exact (norm_sub_le _ _).trans (add_le_add (hC _ _) (hC _ _))
  have hkl : ∀ i, k ≠ first h i := fun i => hk0 ▸ (first_ne_rest h i 0).symm
  have hsum := fun i => integral_sum_collisions (t := t) hε (hkl i) (hGm i) (hGint i)
  -- with the density of the initial state
  have hreg : ∀ᵐ z ∂μ, z ∈ regularSet ε N := by
    rw [hμ, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    exact ae_mem_regularSet hε
  set S : Fin s → Fin (m + 1) → State N → ℝ := fun i j z =>
    f₀ z * collisionSum ε t (rest h j) (first h i) (g (rest h j) i) z with hS
  have hS0 : ∀ i, S i 0 =ᵐ[μ] collisionSum ε t k (first h i) (G i) := by
    intro i
    refine hreg.mono fun z hz => ?_
    simp only [hS, hk0, collisionSum, hG, backState_incomingState hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hperm : ∀ i j, ∃ σ : Equiv.Perm (Fin N), S i j =ᵐ[μ] fun z => S i 0 (z ∘ σ) := by
    intro i j
    set σ : Equiv.Perm (Fin N) := Equiv.swap (rest h 0) (rest h j) with hσ
    have hσ0 : σ (rest h 0) = rest h j := Equiv.swap_apply_left _ _
    have hσf : ∀ c, σ (first h c) = first h c := fun c =>
      Equiv.swap_apply_of_ne_of_ne (first_ne_rest h c 0) (first_ne_rest h c j)
    have hΦσ : ∀ (r : ℝ) (y : State N), Φ r (y ∘ σ) = Φ r y := fun r y =>
      congrArg (ψ r) (funext fun c => congrArg y (hσf c))
    have hgσ : ∀ (r : ℝ) (y : State N),
        g (rest h 0) i (r, y ∘ σ) = g (rest h j) i (r, y) := by
      intro r y
      have e : collidePair ε (rest h 0) (first h i) (y ∘ σ)
          = collidePair ε (rest h j) (first h i) y ∘ σ := by
        funext n
        have e1 : n = rest h 0 ↔ σ n = rest h j := by
          rw [← hσ0, σ.injective.eq_iff]
        have e2 : n = first h i ↔ σ n = first h i := by
          conv_rhs => rw [← hσf i]
          rw [σ.injective.eq_iff]
        simp only [collidePair, Function.comp_apply, hσ0, hσf, ← e1, ← e2]
      simp only [hg, e, hΦσ]
    refine ⟨σ, ?_⟩
    have hregσ : ∀ᵐ z ∂μ, z ∘ σ ∈ regularSet ε N := by
      have h1 : ∀ᵐ z : State N, z ∘ σ ∈ phaseSpace ε N → z ∘ σ ∈ regularSet ε N :=
        (measurePreserving_comp_perm σ).quasiMeasurePreserving.ae (ae_mem_regularSet hε)
      rw [hμ, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
      exact h1.mono fun z hz hD => hz ((comp_perm_mem_phaseSpace σ).2 hD)
    filter_upwards [hreg, hregσ] with z hz hzσ
    simp only [hS, hsym]
    rw [collisionSum_comp_perm hε σ hz hzσ t (rest h 0) (first h i) (g (rest h 0) i)
      (g (rest h j) i) hgσ, hσ0, hσf]
  have hmpσ : ∀ σ : Equiv.Perm (Fin N), MeasurePreserving (fun z : State N => z ∘ σ) μ μ := by
    intro σ
    have h1 := (measurePreserving_comp_perm σ).restrict_preimage (measurableSet_phaseSpace ε N)
    have e : (fun z : State N => z ∘ σ) ⁻¹' phaseSpace ε N = phaseSpace ε N := by
      ext z
      exact comp_perm_mem_phaseSpace σ
    rwa [e] at h1
  have hS0int : ∀ i, Integrable (S i 0) μ := fun i => (hsum i).1.congr (hS0 i).symm
  have hSm : ∀ i, AEStronglyMeasurable (S i 0) μ := fun i => (hS0int i).aestronglyMeasurable
  have hSint : ∀ i j, Integrable (S i j) μ ∧ ∫ z, S i j z ∂μ = ∫ z, S i 0 z ∂μ := by
    intro i j
    obtain ⟨σ, hσ⟩ := hperm i j
    have h1 : Integrable (fun z => S i 0 (z ∘ σ)) μ :=
      (hmpσ σ).integrable_comp_of_integrable (hS0int i)
    refine ⟨h1.congr hσ.symm, ?_⟩
    rw [integral_congr_ae hσ]
    conv_rhs => rw [← (hmpσ σ).map_eq]
    rw [integral_map (hmpσ σ).measurable.aemeasurable]
    rw [(hmpσ σ).map_eq]
    exact hSm i
  have hsumint : Integrable (fun z => ∑ i, ∑ j, S i j z) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hSint i j).1
  have hae : (fun z => f₀ z * ∑ r ∈ (finite_allContactTimes ε z 0 t).toFinset,
        (ψ r (firstStates h (trajectory ε r z)) - ψ r (firstStates h (incomingState ε r z))))
      =ᵐ[μ] fun z => ∑ i, ∑ j, S i j z := by
    have honly : ∀ᵐ z ∂μ, z ∈ regularSet ε N → ∀ i j : Fin N,
        ∀ r ∈ contactTimes ε i j z ∩ Ioi 0, ∀ a b : Fin N,
        InContact ε (fun k => (trajectory ε r z k).1) a b → a = i ∧ b = j ∨ a = j ∧ b = i :=
      ae_restrict_of_ae (ae_contact_only hε)
    filter_upwards [hreg, honly] with z hz hone
    rw [sum_jumps hε h hz (hone hz) hinv t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  refine ⟨hsumint.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_finsetSum _
    fun i _ => integrable_finsetSum _ fun j _ => (hSint i j).1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hSint i j).1,
    Finset.sum_congr rfl fun j _ => (hSint i j).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
  congr 1
  -- the collision term
  rw [integral_congr_ae (hS0 i), (hsum i).2, integral_prod _ (hGint i),
    intervalIntegral.integral_of_le ht, ← integral_const_mul]
  refine integral_congr_ae ((hGint i).prod_right_ae.mono fun r hr => ?_)
  have hl : first h i = Fin.cast h' (Fin.castAdd m i.castSucc) := Fin.ext rfl
  have hGr : Measurable fun y => G i (r, y) := (hGm i).comp measurable_prodMk_left
  change ∫ y, G i (r, y) ∂contactMeasure ε k (first h i) = _
  rw [hl] at hr ⊢
  rw [hk, integral_contactMeasure_added h' i hGr (hk ▸ hr)]
  unfold collisionTerm
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [boundaryMarginal, marginal, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  dsimp only
  set y := joinStates h' (addSphere ε a i v n) b with hy
  by_cases hD : y ∈ phaseSpace ε N
  swap
  · rw [indicator_of_notMem hD, indicator_of_notMem hD, mul_zero, mul_zero]
  rw [indicator_of_mem hD, indicator_of_mem hD]
  -- the values of the test function before and after the collision
  have hyf : ∀ c : Fin s, y (first h c) = a c := by
    intro c
    have e : first h c = Fin.cast h' (Fin.castAdd m c.castSucc) := Fin.ext rfl
    rw [hy, e, joinStates_first, addSphere, Fin.snoc_castSucc]
  have hyk : y k = ((a i).1 + ε • n, v) := by
    rw [hy, hk, joinStates_first, addSphere, Fin.snoc_last]
  have hΦy : Φ r y = ψ r a := congrArg (ψ r) (funext hyf)
  have hΦc : Φ r (collidePair ε k (first h i) y) = ψ r (afterAdded a i v n) := by
    refine congrArg (ψ r) (funext fun c => ?_)
    have hck : first h c ≠ k := (hkl c).symm
    have hn : ε⁻¹ • ((y k).1 - (y (first h i)).1) = n := by
      rw [hyk, hyf, add_sub_cancel_left, inv_smul_smul₀ hε.ne']
    have hcol : (collide n v (a i).2).2 = (a i).2 + ((v - (a i).2) ⬝ᵥ n) • n := rfl
    change collidePair ε k (first h i) y (first h c) = afterAdded a i v n c
    unfold collidePair afterAdded
    rw [hn, ite_eq_right hck]
    by_cases hci : c = i
    · subst hci
      rw [Function.update_self, ite_eq_left rfl, hyk, hyf, hcol]
    · rw [Function.update_of_ne hci, ite_eq_right ((first_injective h).ne hci), hyf]
  have hGy : G i (r, y) = (ψ r (afterAdded a i v n) - ψ r a) * f₀ (backState ε r y) := by
    simp only [hG, hg, hΦc, hΦy]
  rw [hGy, mul_assoc]

/-- **The BBGKY hierarchy** of the hard sphere gas in weak form: the change of the density of `s`
spheres is that of free flight and of the collisions with the other `N - s = m + 1` spheres, which
involve the density of `s + 1` spheres. -/
theorem bbgky (hε : 0 < ε) (h : s + (m + 1) = N) (h' : s + 1 + m = N)
    (hfm : Measurable f₀) (hf : IntegrableOn f₀ (phaseSpace ε N))
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) z, f₀ (z ∘ σ) = f₀ z) (ht : 0 ≤ t)
    (hcoll : ∀ i : Fin s, Integrable (fun p : ℝ × State N => f₀ (backState ε p.1 p.2))
      ((volume.restrict (Ioc 0 t)).prod (contactMeasure ε
        (Fin.cast h' (Fin.castAdd m (Fin.last s))) (Fin.cast h' (Fin.castAdd m i.castSucc)))))
    {φ : State s → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hinv : IsCollisionInvariantTest ε φ) :
    (∫ a, φ a * marginal ε h (density ε f₀ t) a) - ∫ a, φ a * marginal ε h f₀ a
      = (∫ r in (0 : ℝ)..t, ∫ a, freeDerivative φ a * marginal ε h (density ε f₀ r) a)
        + (m + 1) * ε ^ 2 * ∑ i : Fin s,
          ∫ r in (0 : ℝ)..t, collisionTerm ε i (boundaryMarginal ε h' f₀ r) φ := by
  classical
  set μ := volume.restrict (phaseSpace ε N) with hμ
  set Φ : State N → ℝ := fun z => φ (firstStates h z) with hΦ
  have hΦ1 : ContDiff ℝ 1 Φ := firstStates_contDiff h hφ
  have hφm : Measurable φ := hφ.continuous.measurable
  have hΦm : Measurable Φ := hφm.comp (measurable_firstStates h)
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  -- the rate of change in free flight is bounded
  have hLc : Continuous (freeDerivative φ) := continuous_freeDerivative hφ
  have hLs : HasCompactSupport (freeDerivative φ) := by
    refine (hsupp.fderiv ℝ).mono fun z hz h0 => hz ?_
    rw [freeDerivative, h0]
    rfl
  obtain ⟨C', hC'⟩ := hLs.exists_bound_of_continuous hLc
  -- the density of the first spheres as a mean over the initial states
  have hmarg : ∀ (r : ℝ) (ψ : State s → ℝ), Measurable ψ → ∀ B : ℝ, (∀ a, |ψ a| ≤ B) →
      ∫ a, ψ a * marginal ε h (density ε f₀ r) a
        = ∫ z, ψ (firstStates h (trajectory ε r z)) * f₀ z ∂μ := by
    intro r ψ hψ B hB
    rw [integral_mul_marginal h (integrableOn_density hε r hf) hψ hB,
      integral_mul_density hε r (F := fun z => ψ (firstStates h z))
        (hψ.comp (measurable_firstStates h)) hfm]
    refine integral_congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    refine (ae_flow_eq_trajectory (N := N) hε r).mono fun z hz hD => ?_
    rw [hz hD]
  have h0 : ∫ a, φ a * marginal ε h f₀ a = ∫ z, Φ z * f₀ z ∂μ :=
    integral_mul_marginal h hf hφm hC
  have hΦint : ∀ r, Integrable (fun z => Φ (trajectory ε r z) * f₀ z) μ := fun r =>
    hf.bdd_mul (c := C) (hΦm.comp (Measurable.comp (g := fun p : ℝ × State N =>
      trajectory ε p.1 p.2) (f := fun z => (r, z)) (measurable_trajectory ε)
      measurable_prodMk_left)).aestronglyMeasurable (Eventually.of_forall fun _ => hC _)
  have hΦ0 : Integrable (fun z => Φ z * f₀ z) μ :=
    hf.bdd_mul (c := C) hΦm.aestronglyMeasurable (Eventually.of_forall fun _ => hC _)
  rw [hmarg t φ hφm C hC, h0, ← integral_sub (hΦint t) hΦ0]
  -- the free flight
  set F : ℝ → State N → ℝ := fun r z =>
    freeDerivative φ (firstStates h (trajectory ε r z)) * f₀ z with hF
  have hFint : Integrable (fun p : ℝ × State N => F p.1 p.2)
      ((volume.restrict (Ioc 0 t)).prod μ) := by
    refine (hf.comp_snd (volume.restrict (Ioc 0 t))).bdd_mul (c := C') ?_
      (Eventually.of_forall fun _ => hC' _)
    exact (hLc.measurable.comp ((measurable_firstStates h).comp
      (measurable_trajectory ε))).aestronglyMeasurable
  have hfree : ∫ z, (∫ r in Ioc 0 t, F r z) ∂μ
      = ∫ r in (0 : ℝ)..t, ∫ a, freeDerivative φ a * marginal ε h (density ε f₀ r) a := by
    rw [intervalIntegral.integral_of_le ht, ← integral_integral_swap hFint]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    exact (hmarg r _ hLc.measurable C' hC').symm
  -- the collisions
  have hjumps := integral_mul_sum_jumps hε h h' hfm hsym ht hcoll (ψ := fun _ => φ)
    (hφm.comp measurable_snd) (C := C) (fun _ => hC) (fun _ => hinv)
  -- the change along the motion
  have hreg : ∀ᵐ z ∂μ, z ∈ regularSet ε N := by
    rw [hμ, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    exact ae_mem_regularSet hε
  have hFz : ∀ᵐ z ∂μ, Integrable (fun r => F r z) (volume.restrict (Ioc 0 t)) :=
    hFint.prod_left_ae
  set J : State N → ℝ := fun z => ∑ r ∈ (finite_allContactTimes ε z 0 t).toFinset,
    (φ (firstStates h (trajectory ε r z)) - φ (firstStates h (incomingState ε r z))) with hJ
  have hae : (fun z => Φ (trajectory ε t z) * f₀ z - Φ z * f₀ z)
      =ᵐ[μ] fun z => (∫ r in Ioc 0 t, F r z) + f₀ z * J z := by
    filter_upwards [hreg] with z hz
    have h1 := sub_eq_integral_add_sum_collisions hε hz hΦ1 ht
    have h3 : ∫ r in (0 : ℝ)..t, freeDerivative Φ (trajectory ε r z)
        = ∫ r in Ioc 0 t, freeDerivative φ (firstStates h (trajectory ε r z)) := by
      rw [intervalIntegral.integral_of_le ht]
      exact integral_congr_ae (Eventually.of_forall fun r =>
        freeDerivative_firstStates h hφ _)
    rw [← sub_mul, h1, h3, add_mul, ← integral_mul_const, mul_comm (f₀ z)]
  have hfreeint : Integrable (fun z => ∫ r in Ioc 0 t, F r z) μ := hFint.integral_prod_right
  rw [integral_congr_ae hae, integral_add hfreeint hjumps.1, hfree, hjumps.2]

/-- A test function of one sphere does not change in collisions among it. -/
theorem isCollisionInvariantTest_one (ε : ℝ) (φ : State 1 → ℝ) : IsCollisionInvariantTest ε φ := by
  intro y u _ _
  have h : afterCollisions ε y u = u := by
    funext i
    exact ite_eq_right fun ⟨j, hj⟩ => hj.1 (Subsingleton.elim _ _)
  rw [h]

/-- **The first equation of the hierarchy**: the density of one sphere changes by free flight and
by the collisions with the other `N - 1 = m + 1` spheres, which involve the density of two spheres.
It becomes the Boltzmann equation if that density factorizes and `N ε²` has a limit. -/
theorem bbgky_one (hε : 0 < ε) (h : 1 + (m + 1) = N) (h' : 1 + 1 + m = N)
    (hfm : Measurable f₀) (hf : IntegrableOn f₀ (phaseSpace ε N))
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) z, f₀ (z ∘ σ) = f₀ z) (ht : 0 ≤ t)
    (hcoll : Integrable (fun p : ℝ × State N => f₀ (backState ε p.1 p.2))
      ((volume.restrict (Ioc 0 t)).prod (contactMeasure ε
        (Fin.cast h' (Fin.castAdd m (Fin.last 1))) (Fin.cast h' (Fin.castAdd m 0)))))
    {φ : State 1 → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    (∫ a, φ a * marginal ε h (density ε f₀ t) a) - ∫ a, φ a * marginal ε h f₀ a
      = (∫ r in (0 : ℝ)..t, ∫ a, freeDerivative φ a * marginal ε h (density ε f₀ r) a)
        + (m + 1) * ε ^ 2
          * ∫ r in (0 : ℝ)..t, collisionTerm ε 0 (boundaryMarginal ε h' f₀ r) φ := by
  have h1 := bbgky hε h h' hfm hf hsym ht (fun i => by
    rw [Subsingleton.elim i 0]
    exact hcoll) hφ hsupp (isCollisionInvariantTest_one ε φ)
  rwa [Fin.sum_univ_one] at h1

/-! ## Duhamel's formula -/

/-- The change of a function against free flight comes from the collisions alone. -/
private theorem sub_freeFlight_eq_sum (hε : 0 < ε) (hz : z ∈ regularSet ε N) (Φ : State N → ℝ)
    (ht : 0 ≤ t) :
    Φ (trajectory ε t z) - Φ (freeFlight t z)
      = ∑ r ∈ (finite_allContactTimes ε z 0 t).toFinset,
        (Φ (freeFlight (t - r) (trajectory ε r z))
          - Φ (freeFlight (t - r) (incomingState ε r z))) := by
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
  have hw := fun s => hf.motion.exists_incoming s
  choose w hw using hw
  have htr : ∀ s, trajectory ε s z = stateOf (x s) (v s) := trajectory_eq hz hf
  have hin : ∀ s, incomingState ε s z = stateOf (x s) (w s) := fun s =>
    incomingState_eq hz hf (hw s)
  set F : ℝ → ℝ := fun r => Φ (freeFlight (t - r) (stateOf (x r) (v r))) with hF
  -- a free piece of the motion does not change `F`
  have hconst : ∀ (r q : ℝ) (u : Fin N → Space3), v q = u → x q = x r + (q - r) • u →
      F q = Φ (freeFlight (t - r) (stateOf (x r) u)) := by
    intro r q u hv hx
    refine congrArg Φ (funext fun i => Prod.ext ?_ ?_)
    · change x q i + (t - q) • v q i = x r i + (t - r) • u i
      rw [hv, hx, Pi.add_apply, Pi.smul_apply]
      module
    · change v q i = u i
      rw [hv]
  have hright : ∀ r, ∀ᶠ q in 𝓝[≥] r, F q = F r := by
    intro r
    refine (hf.motion.eventually_ge r).mono fun q hq => ?_
    exact hconst r q (v r) hq.1 hq.2
  have hD : ∀ r, HasDerivWithinAt F 0 (Ici r) r := fun r =>
    (hasDerivWithinAt_const r (Ici r) (F r)).congr_of_eventuallyEq (hright r) rfl
  have hl : ∀ r, Tendsto F (𝓝[<] r) (𝓝 (Φ (freeFlight (t - r) (stateOf (x r) (w r))))) := by
    intro r
    refine tendsto_const_nhds.congr' ((hw r).mono fun q hq => ?_)
    exact (hconst r q (w r) hq.1 hq.2).symm
  have key := sub_eq_integral_add_sum_jumps (F := F)
    (Fl := fun r => Φ (freeFlight (t - r) (stateOf (x r) (w r))))
    (D := fun _ => 0) (a := 0) (b := t)
    (S := (finite_allContactTimes ε z 0 t).toFinset) ht
    (fun s hs => ((finite_allContactTimes ε z 0 t).mem_toFinset.1 hs).2)
    (fun s _ => hD s) (fun s _ => hl s) (fun s hs hns => ?_) intervalIntegrable_const
    (hD t).continuousWithinAt
  · have h0 : F 0 = Φ (freeFlight t z) := by
      simp only [hF, sub_zero, hf.init]
    have h1 : F t = Φ (trajectory ε t z) := by
      refine congrArg Φ (funext fun i => Prod.ext ?_ ?_)
      · change x t i + (t - t) • v t i = (trajectory ε t z i).1
        rw [sub_self, zero_smul, add_zero, htr]
        rfl
      · change v t i = (trajectory ε t z i).2
        rw [htr]
        rfl
    rw [h1, h0, intervalIntegral.integral_zero, zero_add] at key
    simpa only [htr, hin] using key
  · have hno : ∀ i j, ¬InContact ε (x s) i j := by
      intro i j hc
      exact hns ((finite_allContactTimes ε z 0 t).mem_toFinset.2
        ⟨⟨i, j, (mem_contactTimes_iff hz hf).2 hc⟩, hs⟩)
    have hv : v s = w s := by
      rw [hf.motion.velocity_eq_afterCollisions hε (hw s) (hf.binary s)]
      funext i
      unfold afterCollisions
      exact ite_eq_right (not_exists.2 (hno i))
    simp only [hF, hv]

/-- **Duhamel's formula** for the first equation: the density of one sphere is that of free
flight, plus the collisions up to the time `t`, each followed by free flight. -/
theorem bbgky_one_duhamel (hε : 0 < ε) (h : 1 + (m + 1) = N) (h' : 1 + 1 + m = N)
    (hfm : Measurable f₀) (hf : IntegrableOn f₀ (phaseSpace ε N))
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) z, f₀ (z ∘ σ) = f₀ z) (ht : 0 ≤ t)
    (hcoll : Integrable (fun p : ℝ × State N => f₀ (backState ε p.1 p.2))
      ((volume.restrict (Ioc 0 t)).prod (contactMeasure ε
        (Fin.cast h' (Fin.castAdd m (Fin.last 1))) (Fin.cast h' (Fin.castAdd m 0)))))
    {φ : State 1 → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ a, |φ a| ≤ C) :
    (∫ a, φ a * marginal ε h (density ε f₀ t) a)
        - ∫ a, φ (freeFlight t a) * marginal ε h f₀ a
      = (m + 1) * ε ^ 2 * ∫ r in (0 : ℝ)..t,
          collisionTerm ε 0 (boundaryMarginal ε h' f₀ r) (fun a => φ (freeFlight (t - r) a)) := by
  set μ := volume.restrict (phaseSpace ε N) with hμ
  have hφt : Measurable fun a : State 1 => φ (freeFlight t a) :=
    hφ.comp (Measurable.comp (g := fun p : ℝ × State 1 => freeFlight p.1 p.2)
      (f := fun a => (t, a)) measurable_freeFlight measurable_prodMk_left)
  have hjumps := integral_mul_sum_jumps (s := 1) hε h h' hfm hsym ht
    (fun i => by
      rw [Subsingleton.elim i 0]
      exact hcoll)
    (ψ := fun r a => φ (freeFlight (t - r) a))
    (hφ.comp (Measurable.comp (g := fun p : ℝ × State 1 => freeFlight p.1 p.2)
      (f := fun p : ℝ × State 1 => (t - p.1, p.2)) measurable_freeFlight
      ((measurable_fst.const_sub t).prodMk measurable_snd))) (C := C) (fun _ _ => hC _)
    (fun _ => isCollisionInvariantTest_one ε _)
  rw [Fin.sum_univ_one] at hjumps
  have h1 : ∫ a, φ a * marginal ε h (density ε f₀ t) a
      = ∫ z, φ (firstStates h (trajectory ε t z)) * f₀ z ∂μ := by
    rw [integral_mul_marginal h (integrableOn_density hε t hf) hφ hC,
      integral_mul_density hε t (F := fun z => φ (firstStates h z))
        (hφ.comp (measurable_firstStates h)) hfm]
    refine integral_congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    refine (ae_flow_eq_trajectory (N := N) hε t).mono fun z hz hD => ?_
    rw [hz hD]
  have h2 : ∫ a, φ (freeFlight t a) * marginal ε h f₀ a
      = ∫ z, φ (firstStates h (freeFlight t z)) * f₀ z ∂μ :=
    integral_mul_marginal h hf hφt fun _ => hC _
  have hreg : ∀ᵐ z ∂μ, z ∈ regularSet ε N := by
    rw [hμ, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    exact ae_mem_regularSet hε
  have hm1 : Integrable (fun z => φ (firstStates h (trajectory ε t z)) * f₀ z) μ :=
    hf.bdd_mul (c := C) (hφ.comp ((measurable_firstStates h).comp (Measurable.comp
      (g := fun p : ℝ × State N => trajectory ε p.1 p.2) (f := fun z => (t, z))
      (measurable_trajectory ε) measurable_prodMk_left))).aestronglyMeasurable
      (Eventually.of_forall fun _ => hC _)
  have hm2 : Integrable (fun z => φ (firstStates h (freeFlight t z)) * f₀ z) μ :=
    hf.bdd_mul (c := C) (hφ.comp ((measurable_firstStates h).comp (Measurable.comp
      (g := fun p : ℝ × State N => freeFlight p.1 p.2) (f := fun z => (t, z))
      measurable_freeFlight measurable_prodMk_left))).aestronglyMeasurable
      (Eventually.of_forall fun _ => hC _)
  rw [h1, h2, ← integral_sub hm1 hm2, ← hjumps.2]
  refine integral_congr_ae (hreg.mono fun z hz => ?_)
  have h3 := sub_freeFlight_eq_sum hε hz (fun z => φ (firstStates h z)) ht
  dsimp only
  rw [← sub_mul, mul_comm, show φ (firstStates h (trajectory ε t z))
    - φ (firstStates h (freeFlight t z)) = _ from h3]
  rfl

end PhysicsMath.StatisticalMechanics.HardSpheres
