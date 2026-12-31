module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Mathematics.JumpFunction
public import PhysicsMath.Mathematics.ProductIntegral
public import PhysicsMath.StatisticalMechanics.HardSpheres.CollisionSums
public import PhysicsMath.StatisticalMechanics.HardSpheres.Marginals
public import PhysicsMath.StatisticalMechanics.HardSpheres.BoundaryCollisions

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
`(r, y) ↦ f₀ (backState ε r y)` is integrable with respect to `dr × contactMeasure`. By Santaló's
formula this says that the number of collisions, weighted with `|f₀|`, has a finite integral. By a
theorem of Burago, Ferleger and Kononenko the number of collisions of `N` spheres in the whole
space is bounded by a constant that depends only on `N`, so the integrability of `f₀` would be
enough; that theorem is not proved in this library, and the condition is therefore assumed.
It holds if `f₀` has Gaussian decay (`integrable_comp_backState_of_gaussian` in `Trace.lean`,
where it is also shown that the values on the boundary do not depend on the version of `f₀`).

## What is not covered
The hierarchy is in weak form, for test functions; no equation for boundary traces and no
iteration of the hierarchy (the Boltzmann–Grad limit) is derived.

The density of `s + 1` spheres in contact, `boundaryMarginal`, the term of the collisions,
`collisionTerm`, and the change of variables at the boundary are in `BoundaryCollisions.lean`.

## Main results
- `bbgky`: the hierarchy in weak form
- `bbgky_one`: its first equation
- `bbgky_one_duhamel`: Duhamel's formula for the first equation

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
- D. Burago, S. Ferleger, A. Kononenko, *Uniform estimates on the number of collisions in
  semi-dispersing billiards*, Ann. of Math. **147** (1998) 695
-/

@[expose] public section

open MeasureTheory Set Filter Matrix PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.KineticTheory
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N s m : ℕ} {ε t r : ℝ} {z : State N} {f₀ : State N → ℝ}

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

/-- The jump of a function of the first spheres if the sphere `c` collides with the sphere `i`. -/
private noncomputable def jumpAt (ε : ℝ) (h : s + (m + 1) = N) (ψ : ℝ → State s → ℝ) (c : Fin N)
    (i : Fin s) (p : ℝ × State N) : ℝ :=
  ψ p.1 (firstStates h (collidePair ε c (first h i) p.2)) - ψ p.1 (firstStates h p.2)

/-- The spheres are indistinguishable: in the mean, the collisions of the sphere `i` with each of
the other spheres give the same as those with the first of them. -/
private theorem integral_mul_collisionSum_rest (hε : 0 < ε) (h : s + (m + 1) = N)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) z, f₀ (z ∘ σ) = f₀ z) (ψ : ℝ → State s → ℝ) (i : Fin s)
    (j : Fin (m + 1))
    (h0 : Integrable (fun z => f₀ z * collisionSum ε t (rest h 0) (first h i)
      (jumpAt ε h ψ (rest h 0) i) z) (volume.restrict (phaseSpace ε N))) :
    Integrable (fun z => f₀ z * collisionSum ε t (rest h j) (first h i)
        (jumpAt ε h ψ (rest h j) i) z) (volume.restrict (phaseSpace ε N))
      ∧ ∫ z in phaseSpace ε N, f₀ z * collisionSum ε t (rest h j) (first h i)
          (jumpAt ε h ψ (rest h j) i) z
        = ∫ z in phaseSpace ε N, f₀ z * collisionSum ε t (rest h 0) (first h i)
          (jumpAt ε h ψ (rest h 0) i) z := by
  set μ := volume.restrict (phaseSpace ε N) with hμ
  set S : Fin (m + 1) → State N → ℝ := fun j z =>
    f₀ z * collisionSum ε t (rest h j) (first h i) (jumpAt ε h ψ (rest h j) i) z with hS
  change Integrable (S j) μ ∧ ∫ z, S j z ∂μ = ∫ z, S 0 z ∂μ
  replace h0 : Integrable (S 0) μ := h0
  set σ : Equiv.Perm (Fin N) := Equiv.swap (rest h 0) (rest h j) with hσ
  have hσ0 : σ (rest h 0) = rest h j := Equiv.swap_apply_left _ _
  have hσf : ∀ c, σ (first h c) = first h c := fun c =>
    Equiv.swap_apply_of_ne_of_ne (first_ne_rest h c 0) (first_ne_rest h c j)
  have hfirst : ∀ y : State N, firstStates h (y ∘ σ) = firstStates h y := fun y =>
    funext fun c => congrArg y (hσf c)
  have hgσ : ∀ (r : ℝ) (y : State N),
      jumpAt ε h ψ (rest h 0) i (r, y ∘ σ) = jumpAt ε h ψ (rest h j) i (r, y) := by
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
    simp only [jumpAt, e, hfirst]
  have hreg : ∀ᵐ z ∂μ, z ∈ regularSet ε N := by
    rw [hμ, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    exact ae_mem_regularSet hε
  have hregσ : ∀ᵐ z ∂μ, z ∘ σ ∈ regularSet ε N := by
    have h1 : ∀ᵐ z : State N, z ∘ σ ∈ phaseSpace ε N → z ∘ σ ∈ regularSet ε N :=
      (measurePreserving_comp_perm σ).quasiMeasurePreserving.ae (ae_mem_regularSet hε)
    rw [hμ, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    exact h1.mono fun z hz hD => hz ((comp_perm_mem_phaseSpace σ).2 hD)
  have hperm : S j =ᵐ[μ] fun z => S 0 (z ∘ σ) := by
    filter_upwards [hreg, hregσ] with z hz hzσ
    simp only [hS, hsym]
    rw [collisionSum_comp_perm hε σ hz hzσ t (rest h 0) (first h i)
      (jumpAt ε h ψ (rest h 0) i) (jumpAt ε h ψ (rest h j) i) hgσ, hσ0, hσf]
  have hmpσ : MeasurePreserving (fun z : State N => z ∘ σ) μ μ := by
    have h1 := (measurePreserving_comp_perm σ).restrict_preimage (measurableSet_phaseSpace ε N)
    have e : (fun z : State N => z ∘ σ) ⁻¹' phaseSpace ε N = phaseSpace ε N := by
      ext z
      exact comp_perm_mem_phaseSpace σ
    rwa [e] at h1
  have h1 : Integrable (fun z => S 0 (z ∘ σ)) μ := hmpσ.integrable_comp_of_integrable h0
  refine ⟨h1.congr hperm.symm, ?_⟩
  rw [integral_congr_ae hperm]
  conv_rhs => rw [← hmpσ.map_eq]
  rw [integral_map hmpσ.measurable.aemeasurable]
  rw [hmpσ.map_eq]
  exact h0.aestronglyMeasurable

/-- **The boundary term of one pair**: the jumps integrated over the contacts of the sphere `i`
with the sphere `s + 1` form the collision term. -/
private theorem integral_jump_contactMeasure (hε : 0 < ε) (h : s + (m + 1) = N)
    (h' : s + 1 + m = N) (hfm : Measurable f₀) (i : Fin s) {ψ : ℝ → State s → ℝ}
    (hψ : Measurable (ψ r))
    (hint : Integrable (fun y => jumpAt ε h ψ (Fin.cast h' (Fin.castAdd m (Fin.last s))) i (r, y)
        * f₀ (backState ε r y))
      (contactMeasure ε (Fin.cast h' (Fin.castAdd m (Fin.last s))) (first h i))) :
    ∫ y, jumpAt ε h ψ (Fin.cast h' (Fin.castAdd m (Fin.last s))) i (r, y)
        * f₀ (backState ε r y)
        ∂contactMeasure ε (Fin.cast h' (Fin.castAdd m (Fin.last s))) (first h i)
      = ε ^ 2 * collisionTerm ε i (boundaryMarginal ε h' f₀ r) (ψ r) := by
  set k : Fin N := Fin.cast h' (Fin.castAdd m (Fin.last s)) with hk
  have hk0 : rest h 0 = k := Fin.ext rfl
  have hGr : Measurable fun y => jumpAt ε h ψ k i (r, y) * f₀ (backState ε r y) := by
    have h1 : Measurable fun y => ψ r (firstStates h (collidePair ε k (first h i) y)) :=
      hψ.comp ((measurable_firstStates h).comp (measurable_collidePair ε k (first h i)))
    have h2 : Measurable fun y => ψ r (firstStates h y) := hψ.comp (measurable_firstStates h)
    have h3 : Measurable fun p : ℝ × State N => f₀ (backState ε p.1 p.2) :=
      hfm.comp (measurable_backState ε)
    have h4 := h3.comp (measurable_prodMk_left : Measurable (Prod.mk r : State N → ℝ × State N))
    exact (h1.sub h2).mul h4
  have hl : first h i = Fin.cast h' (Fin.castAdd m i.castSucc) := Fin.ext rfl
  rw [hl] at hint ⊢
  rw [hk, integral_contactMeasure_added h' i hGr (hk ▸ hint)]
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
  have hfy : firstStates h y = a := funext hyf
  have hfc : firstStates h (collidePair ε k (first h i) y) = afterAdded a i v n := by
    funext c
    have hck : first h c ≠ k := hk0 ▸ first_ne_rest h c 0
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
  rw [mul_assoc]
  simp only [jumpAt, hfc, hfy]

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
  -- the collisions
  set k : Fin N := Fin.cast h' (Fin.castAdd m (Fin.last s)) with hk
  have hk0 : rest h 0 = k := Fin.ext rfl
  have hgm : ∀ c i, Measurable (jumpAt ε h ψ c i) := fun c i => by
    have hΦm : Measurable fun p : ℝ × State N => ψ p.1 (firstStates h p.2) :=
      hψ.comp (measurable_fst.prodMk ((measurable_firstStates h).comp measurable_snd))
    exact (hΦm.comp (measurable_fst.prodMk
      ((measurable_collidePair ε c (first h i)).comp measurable_snd))).sub hΦm
  set G : Fin s → ℝ × State N → ℝ := fun i p =>
    jumpAt ε h ψ k i p * f₀ (backState ε p.1 p.2) with hG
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
    f₀ z * collisionSum ε t (rest h j) (first h i) (jumpAt ε h ψ (rest h j) i) z with hS
  have hS0 : ∀ i, S i 0 =ᵐ[μ] collisionSum ε t k (first h i) (G i) := by
    intro i
    refine hreg.mono fun z hz => ?_
    simp only [hS, hk0, collisionSum, hG, backState_incomingState hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hSint : ∀ i j, Integrable (S i j) μ ∧ ∫ z, S i j z ∂μ = ∫ z, S i 0 z ∂μ := fun i j =>
    integral_mul_collisionSum_rest hε h hsym ψ i j ((hsum i).1.congr (hS0 i).symm)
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
  exact integral_jump_contactMeasure hε h h' hfm i (hψ.comp measurable_prodMk_left) hr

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
