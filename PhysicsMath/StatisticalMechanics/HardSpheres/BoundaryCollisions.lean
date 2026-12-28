module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Mathematics.JumpFunction
public import PhysicsMath.Mathematics.ProductIntegral
public import PhysicsMath.StatisticalMechanics.HardSpheres.CollisionSums
public import PhysicsMath.StatisticalMechanics.HardSpheres.Marginals

/-!
# Collisions with a further sphere and the change of variables at the boundary

The preparation of the BBGKY hierarchy (`Hierarchy.lean`): the collisions that change a function of
the first `s` of `N` spheres are those with one of the other spheres, and the density of `s + 1`
spheres in contact is what enters when the collisions are counted with Santaló's formula.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`). The initial density of the spheres is symmetric
under their exchange.

## Main definitions
- `addSphere ε a i v ω`: the state with a further sphere in contact with the sphere `i`
- `boundaryMarginal ε h f₀ r`: the density of `s + 1` spheres at the time `r` in contact
- `collisionTerm ε i F φ`: the term of the collisions of the sphere `i` with a further sphere

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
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
theorem collisionSum_comp_perm (hε : 0 < ε) (σ : Equiv.Perm (Fin N))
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
def first (h : s + m = N) (i : Fin s) : Fin N := Fin.cast h (Fin.castAdd m i)

/-- The index of the sphere `j` among the others. -/
def rest (h : s + m = N) (j : Fin m) : Fin N := Fin.cast h (Fin.natAdd s j)

/-- The first `s` spheres are not among the others. -/
theorem first_ne_rest (h : s + m = N) (i : Fin s) (j : Fin m) : first h i ≠ rest h j := by
  intro e
  have := congrArg Fin.val e
  simp only [first, rest, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- Different spheres among the first `s` have different indices. -/
theorem first_injective (h : s + m = N) : Function.Injective (first h) := fun _ _ e =>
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
theorem sum_jumps (hε : 0 < ε) (h : s + m = N) (hz : z ∈ regularSet ε N)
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
theorem integral_contactMeasure_added (h : s + 1 + m = N) (i : Fin s)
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

end PhysicsMath.StatisticalMechanics.HardSpheres
