module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import PhysicsMath.StatisticalMechanics.HardSpheres.Collisions
public import PhysicsMath.StatisticalMechanics.HardSpheres.ContactMeasure

/-!
# The rate of collisions

The collisions of the spheres `i` and `j`, counted with their time and the configuration in which
they arrive, summed over the initial states, are distributed as

`dt × ε² ((v_i - v_j)·ω)₋ dω dv_i dv_j dx_j ∏_{k ≠ i, j} dx_k dv_k`

(Santaló's formula). So the average over the phase space of a sum over the collisions is an
integral over the times and the configurations in contact. With a density `f₀` of the initial
state, the integrand on the boundary is multiplied with `f₀` at the initial state of the motion
through the configuration (`backState`), which plays the role of the trace of the density on the
boundary.

The proof compares with the motion in separate pairs for a short time, in which the flux of free
flight is exact (`ContactMeasure.lean`). The states in which two pairs of spheres are close to
contact have a volume of the order of the square of the time step. An upper bound follows by
counting the collisions step by step, a lower bound from the first step and the invariance of the
volume.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `collisionEvents ε i j`: the times and incoming states of the collisions, over all initial states

## Main results
- `collisionEvents_eq_prod`: Santaló's formula
- `lintegral_sum_collisions`, `lintegral_mul_sum_collisions`: the same for sums over collisions,
  without and with a density

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ} {ε t δ L h : ℝ} {i j a b : Fin N} {z w : State N}
  {x v : ℝ → Fin N → Space3} {E : Set (State N)}

/-! ## Two pairs close to contact -/

/-- Changing the position of one sphere by that of another preserves the phase space volume. -/
private def shearState (a a' : Fin N) (z : State N) : State N :=
  Function.update z a (z a - ((z a').1, 0))

private theorem measurable_shearState (a a' : Fin N) : Measurable (shearState a a') := by
  refine (measurable_update' (a := a)).comp (measurable_id.prodMk ?_)
  exact (measurable_pi_apply a).sub
    ((measurable_fst.comp (measurable_pi_apply a')).prodMk measurable_const)

private theorem volume_preimage_shearState {a a' : Fin N} (ha : a' ≠ a) {S : Set (State N)}
    (hS : MeasurableSet S) : volume (shearState a a' ⁻¹' S) = volume S := by
  have : (volume : Measure Particle).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hj := measurePreserving_joinState (N := N) a
  set τ : Others a → Particle := fun q => ((q ⟨a', ha⟩).1, 0) with hτ
  have hτm : Measurable τ := (measurable_fst.comp (measurable_pi_apply
    (X := fun _ : {k : Fin N // k ≠ a} => Particle) ⟨a', ha⟩)).prodMk measurable_const
  have hshear : MeasurePreserving (fun p : Particle × Others a => (p.1 - τ p.2, p.2))
      volume volume := by
    have h1 : MeasurePreserving (fun p : Others a × Particle => (p.1, p.2 - τ p.1))
        (volume.prod volume) (volume.prod volume) := by
      refine (MeasurePreserving.id volume).skew_product (g := fun q p => p - τ q) ?_
        (Eventually.of_forall fun q => (measurePreserving_sub_right volume (τ q)).map_eq)
      exact measurable_snd.sub (hτm.comp measurable_fst)
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_swap.comp h1).comp Measure.measurePreserving_swap
  have he : (fun p : Particle × Others a => joinState a p.1 p.2) ⁻¹' (shearState a a' ⁻¹' S)
      = (fun p : Particle × Others a => (p.1 - τ p.2, p.2)) ⁻¹'
        ((fun p : Particle × Others a => joinState a p.1 p.2) ⁻¹' S) := by
    ext p
    have e : shearState a a' (joinState a p.1 p.2) = joinState a (p.1 - τ p.2) p.2 := by
      funext k
      by_cases hk : k = a
      · subst hk
        rw [shearState, Function.update_self, joinState_self, joinState_self,
          joinState_of_ne _ _ ha]
      · rw [shearState, Function.update_of_ne hk, joinState_of_ne _ _ hk,
          joinState_of_ne _ _ hk]
    simp only [mem_preimage, e]
  have hjS := hj.measurable hS
  rw [← hj.measure_preimage (measurable_shearState a a' hS).nullMeasurableSet, he,
    hshear.measure_preimage hjS.nullMeasurableSet, hj.measure_preimage hS.nullMeasurableSet]

/-- The states with coordinates at most `L` in which two different pairs of spheres have a
distance within `h` of the diameter `ε`. -/
def twoShells (ε L h : ℝ) : Set (State N) :=
  {z | (∀ k, radius (z k).1 ≤ L ∧ radius (z k).2 ≤ L) ∧ ∃ a a' b b' : Fin N,
    a ≠ a' ∧ b ≠ b' ∧ a ≠ b ∧ a ≠ b' ∧ b ≠ a'
      ∧ (z a).1 - (z a').1 ∈ shell (ε - h) (2 * h)
      ∧ (z b).1 - (z b').1 ∈ shell (ε - h) (2 * h)}

theorem measurableSet_twoShells (ε L h : ℝ) : MeasurableSet (twoShells (N := N) ε L h) := by
  have h1 : MeasurableSet {z : State N | ∀ k, radius (z k).1 ≤ L ∧ radius (z k).2 ≤ L} := by
    rw [ofPred_forall]
    refine .iInter fun k => ?_
    have hr1 : Measurable fun z : State N => radius (z k).1 :=
      continuous_radius.measurable.comp (measurable_fst.comp (measurable_pi_apply k))
    have hr2 : Measurable fun z : State N => radius (z k).2 :=
      continuous_radius.measurable.comp (measurable_snd.comp (measurable_pi_apply k))
    exact (measurableSet_le hr1 measurable_const).inter (measurableSet_le hr2 measurable_const)
  have hs : ∀ a b : Fin N,
      MeasurableSet {z : State N | (z a).1 - (z b).1 ∈ shell (ε - h) (2 * h)} := fun a b =>
    ((measurable_fst.comp (measurable_pi_apply a)).sub
      (measurable_fst.comp (measurable_pi_apply b))) (measurableSet_shell _ _)
  have h2 : MeasurableSet {z : State N | ∃ a a' b b' : Fin N,
      a ≠ a' ∧ b ≠ b' ∧ a ≠ b ∧ a ≠ b' ∧ b ≠ a'
        ∧ (z a).1 - (z a').1 ∈ shell (ε - h) (2 * h)
        ∧ (z b).1 - (z b').1 ∈ shell (ε - h) (2 * h)} := by
    simp only [ofPred_exists]
    refine .iUnion fun a => .iUnion fun a' => .iUnion fun b => .iUnion fun b' => ?_
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter ((hs a a').inter (hs b b'))))))
  exact h1.inter h2

/-- **Two pairs close to contact are rare**: their volume is of order `h²`. -/
theorem exists_volume_twoShells_le (hε : 0 < ε) (L : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ ε / 2 → h ≤ 1 / 2 →
      volume (twoShells (N := N) ε L h) ≤ C * ENNReal.ofReal h ^ 2 := by
  set ball : Set Space3 := {y | radius y ≤ L} with hball
  set box : Set Particle := ball ×ˢ ball with hbox
  have hballm : MeasurableSet ball :=
    measurableSet_le continuous_radius.measurable measurable_const
  have hballfin : volume ball ≠ ⊤ := by
    refine (measure_mono (t := Metric.closedBall 0 L) fun y hy => ?_).trans_lt
      (isCompact_closedBall _ _).measure_lt_top |>.ne
    rw [mem_closedBall_zero_iff]
    exact (norm_le_radius y).trans hy
  have hboxfin : volume box ≠ ⊤ := by
    rw [hbox, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hballfin hballfin
  set A : ℝ≥0∞ := sphereMeasure 3 univ * ENNReal.ofReal ((ε + 1) ^ 2) * 2 * volume ball with hA
  have hAfin : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (measure_ne_top _ _) ENNReal.ofReal_ne_top) ENNReal.ofNat_ne_top) hballfin
  set c : Fin N → Fin N → Fin N → ℝ≥0∞ := fun a b k => if k = a ∨ k = b then A else volume box
    with hc
  refine ⟨∑ a : Fin N, ∑ _a' : Fin N, ∑ b : Fin N, ∑ _b' : Fin N, ∏ k, c a b k, ?_,
    fun h h0 h1 h2 => ?_⟩
  · refine ENNReal.sum_ne_top.2 fun a _ => ENNReal.sum_ne_top.2 fun _ _ =>
      ENNReal.sum_ne_top.2 fun b _ => ENNReal.sum_ne_top.2 fun _ _ =>
        ENNReal.prod_ne_top fun k _ => ?_
    simp only [hc]
    split
    exacts [hAfin, hboxfin]
  set E : Fin N → Fin N → Fin N → Fin N → Set (State N) := fun a a' b b' =>
    {z | a ≠ a' ∧ b ≠ b' ∧ a ≠ b ∧ a ≠ b' ∧ b ≠ a' ∧ (∀ k, z k ∈ box ∨ k = a ∨ k = b)
      ∧ (z a).1 - (z a').1 ∈ shell (ε - h) (2 * h) ∧ (z a).2 ∈ ball
      ∧ (z b).1 - (z b').1 ∈ shell (ε - h) (2 * h) ∧ (z b).2 ∈ ball} with hE
  have hsub : twoShells ε L h ⊆ ⋃ a, ⋃ a', ⋃ b, ⋃ b', E a a' b b' := by
    rintro z ⟨hL, a, a', b, b', h1, h2, h3, h4, h5, h6, h7⟩
    simp only [mem_iUnion]
    exact ⟨a, a', b, b', h1, h2, h3, h4, h5, fun k => Or.inl ⟨(hL k).1, (hL k).2⟩, h6,
      (hL a).2, h7, (hL b).2⟩
  have hbound : ∀ a a' b b', volume (E a a' b b') ≤ (∏ k, c a b k) * ENNReal.ofReal h ^ 2 := by
    intro a a' b b'
    by_cases hne : a ≠ a' ∧ b ≠ b' ∧ a ≠ b ∧ a ≠ b' ∧ b ≠ a'
    swap
    · have : E a a' b b' = ∅ := eq_empty_of_forall_notMem fun z hz =>
        hne ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1⟩
      rw [this, measure_empty]
      exact zero_le
    obtain ⟨haa, hbb, hab, hab', hba⟩ := hne
    set S : Fin N → Set Particle := fun k =>
      if k = a ∨ k = b then shell (ε - h) (2 * h) ×ˢ ball else box with hS
    have hSm : ∀ k, MeasurableSet (S k) := fun k => by
      simp only [hS]
      split
      exacts [(measurableSet_shell _ _).prod hballm, hballm.prod hballm]
    have hpi : MeasurableSet (univ.pi S) := .univ_pi hSm
    have hsub' : E a a' b b' ⊆ shearState a a' ⁻¹' (shearState b b' ⁻¹' univ.pi S) := by
      intro z hz k _
      obtain ⟨-, -, -, -, -, hbx, h1, h2, h3, h4⟩ := hz
      have e1 : ∀ k, k ≠ a → shearState a a' z k = z k := fun k hk =>
        Function.update_of_ne hk _ _
      have ea : shearState a a' z a = z a - ((z a').1, 0) := Function.update_self _ _ _
      by_cases hkb : k = b
      · subst hkb
        have e : shearState k b' (shearState a a' z) k = z k - ((z b').1, 0) := by
          rw [shearState, Function.update_self, e1 k hab.symm, e1 b' hab'.symm]
        rw [e]
        simp only [hS, or_true, ite_true]
        exact ⟨h3, by simpa using h4⟩
      have e : shearState b b' (shearState a a' z) k = shearState a a' z k :=
        Function.update_of_ne hkb _ _
      rw [e]
      by_cases hka : k = a
      · subst hka
        rw [ea]
        simp only [hS, true_or, ite_true]
        exact ⟨h1, by simpa using h2⟩
      rw [e1 k hka]
      simp only [hS, hka, hkb, or_self, ite_false]
      exact (hbx k).resolve_right (not_or.2 ⟨hka, hkb⟩)
    have hvol : volume (E a a' b b') ≤ volume (univ.pi S) := by
      refine (measure_mono hsub').trans_eq ?_
      rw [volume_preimage_shearState haa.symm (measurable_shearState b b' hpi),
        volume_preimage_shearState hbb.symm hpi]
    have hshell : volume (shell (ε - h) (2 * h))
        ≤ sphereMeasure 3 univ * ENNReal.ofReal ((ε + 1) ^ 2) * 2 * ENNReal.ofReal h := by
      refine (volume_shell_le (by linarith) (by linarith) (by linarith)).trans ?_
      have e : ENNReal.ofReal (2 * h) = 2 * ENNReal.ofReal h := by
        rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
      have hle : ENNReal.ofReal ((ε - h + 1) ^ 2) ≤ ENNReal.ofReal ((ε + 1) ^ 2) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      rw [e, mul_assoc _ (2 : ℝ≥0∞)]
      exact mul_le_mul_left (mul_le_mul_right hle _) _
    have hS1 : ∀ k, volume (S k) ≤ c a b k * (if k = a ∨ k = b then ENNReal.ofReal h else 1) := by
      intro k
      by_cases hk : k = a ∨ k = b
      · simp only [hS, hc, hk, ite_true]
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        refine (mul_le_mul_left hshell _).trans_eq ?_
        rw [hA]
        ring
      · simp only [hS, hc, hk, ite_false, mul_one, le_refl]
    have htwo : ∏ k : Fin N, (if k = a ∨ k = b then ENNReal.ofReal h else 1)
        = ENNReal.ofReal h ^ 2 := by
      have : (Finset.univ.filter fun k : Fin N => k = a ∨ k = b) = {a, b} := by
        ext k
        simp
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, this,
        Finset.card_pair hab]
    refine hvol.trans ?_
    rw [volume_pi_pi, ← htwo, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun k _ => hS1 k
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => (measure_iUnion_fintype_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a' _ => (measure_iUnion_fintype_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => (measure_iUnion_fintype_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun b' _ => hbound a a' b b'

/-- Two different pairs have a sphere each that does not belong to the other pair. -/
private theorem exists_of_other_pair {P : Fin N → Fin N → Prop} (hP : ∀ p q, P p q → P q p)
    {i j a b : Fin N} (hij : i ≠ j) (hab : a ≠ b) (h1 : P i j) (h2 : P a b)
    (hne : ¬(a = i ∧ b = j ∨ a = j ∧ b = i)) :
    ∃ p p' q q' : Fin N, p ≠ p' ∧ q ≠ q' ∧ p ≠ q ∧ p ≠ q' ∧ q ≠ p' ∧ P p p' ∧ P q q' := by
  rw [not_or, not_and, not_and] at hne
  by_cases hai : a = i
  · subst hai
    have hbj : b ≠ j := hne.1 rfl
    exact ⟨j, a, b, a, hij.symm, hab.symm, hbj.symm, hij.symm, hab.symm, hP _ _ h1, hP _ _ h2⟩
  by_cases haj : a = j
  · subst haj
    have hbi : b ≠ i := hne.2 rfl
    exact ⟨i, a, b, a, hij, hab.symm, hbi.symm, hij, hab.symm, h1, hP _ _ h2⟩
  by_cases hbi : b = i
  · subst hbi
    exact ⟨j, b, a, b, hij.symm, hab, Ne.symm haj, hij.symm, hai, hP _ _ h1, h2⟩
  exact ⟨i, j, a, b, hij, hab, Ne.symm hai, Ne.symm hbi, haj, h1, h2⟩

/-! ## The motion near a single pair -/

/-- Until the spheres of a pair meet, they fly freely. -/
private theorem pairState_free {r : ℝ} {p q : Particle}
    (h : Hits ε (p.1 - q.1) (p.2 - q.2) → r ≤ hitTime ε (p.1 - q.1) (p.2 - q.2)) :
    (pairState ε r p q).1 = (drift r p).1 ∧ pairIn ε r p q = p.2 := by
  have h' : Hits ε (p - q).1 (p - q).2 → r ≤ hitTime ε (p - q).1 (p - q).2 := h
  have h1 : (billiard ε r (p - q)).1 = (p - q).1 + r • (p - q).2 := by
    rw [billiard_fst_eq]
    split
    · rename_i hh
      rw [max_eq_right (sub_nonpos.2 (h' hh)), zero_smul, add_zero]
    · rw [add_zero]
  have h2 : billiardIn ε r (p - q) = (p - q).2 := by
    unfold billiardIn
    exact ite_eq_right fun hh => (h' hh.1).not_gt hh.2
  constructor
  · have e : (pairState ε r p q).1
        = (1 / 2 : ℝ) • ((drift r (p + q)).1 + (billiard ε r (p - q)).1) := rfl
    rw [e, h1]
    simp only [drift, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    module
  · rw [pairIn, h2, Prod.snd_sub]
    module

/-- If only `i` and `j` are paired and they have not passed their contact, the matched motion is
free flight. -/
private theorem matched_free {G : Fin N → Fin N → Bool} (hG : IsMatching G)
    (honly : ∀ a b, G a b = true → a = i ∧ b = j ∨ a = j ∧ b = i) {r : ℝ}
    (hr : Hits ε ((w i).1 - (w j).1) ((w i).2 - (w j).2) →
      r ≤ hitTime ε ((w i).1 - (w j).1) ((w i).2 - (w j).2)) :
    stateOf (fun k => (matchedFlow ε G r w k).1) (matchedIn ε G r w) = freeFlight r w := by
  have hr' : Hits ε ((w j).1 - (w i).1) ((w j).2 - (w i).2) →
      r ≤ hitTime ε ((w j).1 - (w i).1) ((w j).2 - (w i).2) := by
    rw [← neg_sub (w i).1, ← neg_sub (w i).2, hits_neg, hitTime_neg]
    exact hr
  funext k
  rcases unpaired_or_mate G k with hk | hk
  · rw [stateOf, matchedFlow_of_unpaired hk, matchedIn_of_unpaired hk]
    rfl
  set l := mate G k with hl
  have h1 := (hG.matchedFlow_eq (ε := ε) (t := r) (z := w) hk).1
  have h2 := (hG.matchedIn_eq (ε := ε) (t := r) (z := w) hk).1
  have h3 := pairState_free (ε := ε) (r := r) (p := w k) (q := w l) (by
    rcases honly _ _ hk with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      exact hr
    · rw [e1, e2]
      exact hr')
  rw [stateOf, h1, h2, h3.1, h3.2]
  rfl

/-! ## Counting the collisions -/

/-- The number of collisions of `i` and `j` during `(0, t]` that arrive in a configuration of
`E`. -/
noncomputable def collisionCount (ε t : ℝ) (i j : Fin N) (E : Set (State N)) (z : State N) :
    ℝ≥0∞ :=
  ∑' s : ↥(contactTimes ε i j z ∩ Ioc 0 t), E.indicator 1 (incomingState ε s z)

theorem measurable_collisionCount (ε t : ℝ) (i j : Fin N) (hE : MeasurableSet E) :
    Measurable (collisionCount ε t i j E) := by
  refine measurable_tsum_contactTimes ε i j
    (F := fun p : State N × ℝ => E.indicator 1 (incomingState ε p.2 p.1)) ?_ 0 t
  exact (measurable_one.indicator hE).comp
    (Measurable.comp (g := fun p : ℝ × State N => incomingState ε p.1 p.2)
      (f := fun p : State N × ℝ => (p.2, p.1)) (measurable_incomingState ε)
      (measurable_snd.prodMk measurable_fst))

/-- A sum over the times of an interval splits at every point. -/
private theorem tsum_inter_Ioc_add (S : Set ℝ) (f : ℝ → ℝ≥0∞) {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) :
    ∑' s : ↥(S ∩ Ioc a c), f s
      = (∑' s : ↥(S ∩ Ioc a b), f s) + ∑' s : ↥(S ∩ Ioc b c), f s := by
  have e : S ∩ Ioc a c = (S ∩ Ioc a b) ∪ (S ∩ Ioc b c) := by
    rw [← inter_union_distrib_left, Ioc_union_Ioc_eq_Ioc hab hbc]
  have hd : Disjoint (S ∩ Ioc a b) (S ∩ Ioc b c) :=
    (Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_right inter_subset_right
  rw [tsum_congr_set_coe f e]
  exact tsum_union_of_disjoint hd

private theorem tsum_inter_Ioc_steps (S : Set ℝ) (f : ℝ → ℝ≥0∞) (hδ : 0 ≤ δ) (n : ℕ) :
    ∑' s : ↥(S ∩ Ioc 0 (n * δ)), f s
      = ∑ k ∈ Finset.range n, ∑' s : ↥(S ∩ Ioc (k * δ) ((k + 1 : ℕ) * δ)), f s := by
  induction n with
  | zero =>
    have : S ∩ Ioc 0 (((0 : ℕ) : ℝ) * δ) = ∅ := by
      rw [Nat.cast_zero, zero_mul, Ioc_self, inter_empty]
    rw [tsum_congr_set_coe f this, tsum_empty, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    refine tsum_inter_Ioc_add S f (mul_nonneg n.cast_nonneg hδ) ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 n.le_succ) hδ

/-- A sum over at most one time. -/
private theorem tsum_le_of_subsingleton {S : Set ℝ} {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (h1 : ∀ s ∈ S, f s ≤ c) (h2 : S.Subsingleton) : ∑' s : S, f s ≤ c := by
  rcases S.eq_empty_or_nonempty with h | ⟨s, hs⟩
  · rw [tsum_congr_set_coe f h, tsum_empty]
    exact zero_le
  · rw [tsum_congr_set_coe f (h2.eq_singleton_of_mem hs), tsum_singleton]
    exact h1 s hs

/-- The states in which `i` and `j` would only touch each other in passing. -/
private def grazingPair (ε : ℝ) (i j : Fin N) : Set (State N) :=
  {z | z i - z j ∈ grazing ε}

private theorem volume_grazingPair (hε : 0 < ε) (hij : j ≠ i) :
    volume (grazingPair (N := N) ε i j) = 0 := by
  have hm : MeasurableSet (grazingPair (N := N) ε i j) :=
    ((measurable_pi_apply i).sub (measurable_pi_apply j)) (measurableSet_grazing ε)
  have hjn := measurePreserving_joinState (N := N) i
  rw [← hjn.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hjn.measurable hm)]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun q => ?_)
  have e : (fun a : Particle => (a, q)) ⁻¹' ((fun p : Particle × Others i =>
      joinState i p.1 p.2) ⁻¹' grazingPair ε i j)
      = (fun a : Particle => a + -q ⟨j, hij⟩) ⁻¹' grazing ε := by
    ext a
    simp only [grazingPair, mem_preimage, mem_ofPred_eq, joinState_self,
      joinState_of_ne _ _ hij, sub_eq_add_neg]
  have : (volume : Measure Particle).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  change volume ((fun a : Particle => (a, q)) ⁻¹' ((fun p : Particle × Others i =>
    joinState i p.1 p.2) ⁻¹' grazingPair ε i j)) = 0
  rw [e, measure_preimage_add_right, volume_grazing hε]

/-- What bounds the number of collisions in one step. -/
private noncomputable def stepBound (ε δ L h : ℝ) (i j : Fin N) (E : Set (State N))
    (w : State N) : ℝ≥0∞ :=
  freeHit ε δ i j (E.indicator 1) w + (twoShells ε L h).indicator 1 w
    + (grazingPair ε i j).indicator 1 w

/-- The values at a time of contact. -/
private theorem state_at_contact (hε : 0 < ε) {m k : ℕ} (hδ : 0 < δ)
    (hz : z ∈ regularSet ε N) (hf : Follows ε z x v) (hgood : z ∈ goodSteps ε m δ (k + 1)) :
    (stepFlow ε m δ)^[k] z = stateOf (x (k * δ)) (v (k * δ))
      ∧ ∀ r ∈ Icc (0 : ℝ) δ, x (k * δ + r)
        = fun l => (matchedFlow ε (closePairs ε m δ ((stepFlow ε m δ)^[k] z)) r
            ((stepFlow ε m δ)^[k] z) l).1 := by
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hsep : z ∈ separated ε N := (exists_follows_of_mem hz).1
  obtain ⟨x', v', hmot, h0, hend, -⟩ := exists_motion_of_goodSteps hε hm0 hδ hsep
    (n := k) fun l hl => hgood l (hl.trans k.lt_succ_self)
  have hz0 : ∀ l, (x 0 l, v 0 l) = z l := fun l => congrFun hf.init l
  have hkδ : (0 : ℝ) ≤ k * δ := mul_nonneg k.cast_nonneg hδ.le
  have huniq := (hf.motion.isGlobalMotion (k * δ)).unique hmot hε (fun s _ => hf.binary s)
    (funext fun l => (congrArg Prod.fst (h0 l)).trans (congrArg Prod.fst (hz0 l)).symm)
    (funext fun l => (congrArg Prod.snd (h0 l)).trans (congrArg Prod.snd (hz0 l)).symm)
    ⟨hkδ, le_rfl⟩
  have hw : (stepFlow ε m δ)^[k] z = stateOf (x (k * δ)) (v (k * δ)) := by
    funext l
    rw [← hend l, huniq.1, huniq.2]
    rfl
  refine ⟨hw, fun r hr => ?_⟩
  set w := (stepFlow ε m δ)^[k] z with hwdef
  have hgw : w ∈ goodStep ε m δ := hgood k k.lt_succ_self
  obtain ⟨hm', hbin', -⟩ := isHardSphereMotion_step hε hm0 hgw.1
  have hw0 : matchedFlow ε (closePairs ε m δ w) 0 w = w :=
    matchedFlow_zero (admissible_of_separated hgw.1.1)
  have hshift := (hf.motion.shift (k * δ)).isGlobalMotion δ
  have h2 := hm'.unique hshift hε hbin'
    (funext fun l => by
      rw [hw0, add_zero]
      exact (congrArg Prod.fst (congrFun hw l)).symm)
    (funext fun l => by
      rw [hw0, add_zero]
      exact (congrArg Prod.snd (congrFun hw l)).symm) hr
  exact h2.1

/-- **The collisions of one step** are bounded by the flux of free flight and by the rare
states. -/
private theorem tsum_step_le (hε : 0 < ε) (hij : i ≠ j) {m k : ℕ} (hδ : 0 < δ)
    (hz : z ∈ regularSet ε N) (hgood : z ∈ goodSteps ε m δ (k + 1)) {L' h : ℝ}
    (hh : 2 * m * δ ≤ h) (hhε : h ≤ ε)
    (hbound : ∀ l, radius ((stepFlow ε m δ)^[k] z l).1 ≤ L'
      ∧ radius ((stepFlow ε m δ)^[k] z l).2 ≤ L') :
    ∑' s : ↥(contactTimes ε i j z ∩ Ioc (k * δ) ((k + 1 : ℕ) * δ)),
        E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)
      ≤ stepBound ε δ L' h i j E ((stepFlow ε m δ)^[k] z) := by
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
  obtain ⟨hw, hxr⟩ := state_at_contact hε hδ hz hf hgood
  set w := (stepFlow ε m δ)^[k] z with hwdef
  set G := closePairs ε m δ w with hGdef
  have hgw : w ∈ goodStep ε m δ := hgood k k.lt_succ_self
  have hsep : w ∈ separated ε N := hgw.1.1
  have hG : IsMatching G := hgw.1.2.2
  have hsucc : ((k + 1 : ℕ) : ℝ) * δ = k * δ + δ := by push_cast; ring
  -- what happens at a time of contact of the step
  have key : ∀ s ∈ contactTimes ε i j z ∩ Ioc (k * δ) ((k + 1 : ℕ) * δ),
      (s - k * δ = hitTime ε ((w i).1 - (w j).1) ((w i).2 - (w j).2))
        ∧ Hits ε ((w i).1 - (w j).1) ((w i).2 - (w j).2) ∧ G i j = true
        ∧ incomingState ε s z = stateOf (fun l => (matchedFlow ε G (s - k * δ) w l).1)
            (matchedIn ε G (s - k * δ) w) := by
    rintro s ⟨hs, hs1, hs2⟩
    set r := s - k * δ with hr
    have hr0 : 0 < r := sub_pos.2 hs1
    have hrδ : r ≤ δ := by
      rw [hsucc] at hs2
      linarith
    have hsr : s = k * δ + r := by rw [hr]; ring
    have hc := (mem_contactTimes_iff hz hf).1 hs
    rw [hsr, hxr r ⟨hr0.le, hrδ⟩] at hc
    have hGij : G i j = true := by
      by_contra hno
      exact (apart_of_not_close hε hm0 hgw.1 hij (Bool.eq_false_iff.2 hno)
        ⟨hr0.le, hrδ⟩).ne' hc.2
    have h1 := hG.matchedFlow_eq (ε := ε) (t := r) (z := w) hGij
    have h2 : (billiard ε r (w i - w j)).1 ⬝ᵥ (billiard ε r (w i - w j)).1 = ε ^ 2 := by
      rw [← pairState_fst_sub, ← radiusSq_eq_dotProduct_self, ← h1.1, ← h1.2]
      exact hc.2
    have h3 : ε ^ 2 < (w i - w j).1 ⬝ᵥ (w i - w j).1 := by
      rw [← radiusSq_eq_dotProduct_self]
      exact hsep i j hij
    obtain ⟨hhit, htime⟩ := billiard_contact hε h3 hr0.le h2
    refine ⟨htime, hhit, hGij, ?_⟩
    -- the velocities with which the spheres arrive
    have hin : IsIncomingVelocity x v s (matchedIn ε G r w) := by
      have hlt : Tendsto (fun q => q - k * δ) (𝓝[<] s) (𝓝[<] r) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (eventually_mem_nhdsWithin.mono fun q (hq : q < s) =>
            show q - k * δ < r by rw [hr]; linarith)
        have := (by fun_prop : Continuous fun q : ℝ => q - k * δ).tendsto s
        exact this.mono_left nhdsWithin_le_nhds
      have hpos : ∀ᶠ q in 𝓝[<] s, k * δ < q :=
        mem_of_superset (Ioo_mem_nhdsLT hs1) fun q hq => hq.1
      have hbefore : ∀ᶠ q in 𝓝[<] r, ∀ l, (matchedFlow ε G q w l).2 = matchedIn ε G r w l
          ∧ (matchedFlow ε G q w l).1
            = (matchedFlow ε G r w l).1 + (q - r) • matchedIn ε G r w l :=
        eventually_all.2 fun l => matchedFlow_before ε G r w l
      obtain ⟨u, hu⟩ := hf.motion.exists_incoming s
      have : u = matchedIn ε G r w := by
        obtain ⟨q, ⟨⟨hqu, hqm⟩, hqk⟩, hqs⟩ := (((hu.and (hlt.eventually hbefore)).and
          hpos).and (eventually_mem_nhdsWithin (s := Iio s))).exists
        have hqs' : q < s := hqs
        set q' := q - k * δ with hq'
        have hq0 : 0 < q' := sub_pos.2 hqk
        have hqr : q' < r := by rw [hq', hr]; linarith
        -- two times of free flight determine the velocity
        have hfree : ∀ᶠ p in 𝓝[≥] q, p < s :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hqs')
        have hqsum : q = k * δ + q' := by rw [hq']; ring
        have e1 : v q = fun l => (matchedFlow ε G q' w l).2 := by
          have hgw' := isHardSphereMotion_step hε hm0 hgw.1
          have hw0 : matchedFlow ε G 0 w = w :=
            matchedFlow_zero (admissible_of_separated hsep)
          have h2 := hgw'.1.unique ((hf.motion.shift (k * δ)).isGlobalMotion δ) hε hgw'.2.1
            (funext fun l => by
              rw [hw0, add_zero]
              exact (congrArg Prod.fst (congrFun hw l)).symm)
            (funext fun l => by
              rw [hw0, add_zero]
              exact (congrArg Prod.snd (congrFun hw l)).symm)
            (t := q') ⟨hq0.le, (hqr.trans_le hrδ).le⟩
          rw [hqsum]
          exact h2.2
        rw [← hqu.1, e1]
        exact funext fun l => (hqm l).1
      exact this ▸ hu
    rw [incomingState_eq hz hf hin]
    have : x s = fun l => (matchedFlow ε G r w l).1 := by
      rw [hsr]
      exact hxr r ⟨hr0.le, hrδ⟩
    rw [this]
  refine tsum_le_of_subsingleton (f := fun s => E.indicator (1 : State N → ℝ≥0∞)
    (incomingState ε s z)) (fun s hs => ?_) fun s hs s' hs' => ?_
  swap
  · have h1 := (key s hs).1
    have h2 := (key s' hs').1
    linarith
  obtain ⟨htime, hhit, hGij, hin⟩ := key s hs
  have hle1 : E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z) ≤ 1 :=
    indicator_le_self' (fun _ _ => zero_le) _
  unfold stepBound
  by_cases honly : ∀ a b, G a b = true → a = i ∧ b = j ∨ a = j ∧ b = i
  swap
  · -- another pair is close as well
    have hmem : w ∈ twoShells ε L' h := by
      simp only [not_forall] at honly
      obtain ⟨a, b, hab, hne⟩ := honly
      have hclose : ∀ p q, G p q = true →
          (w p).1 - (w q).1 ∈ shell (ε - h) (2 * h) ∧ p ≠ q := by
        intro p q hpq
        obtain ⟨hpq', hle⟩ := closePairs_eq_true.1 hpq
        refine ⟨⟨?_, hle.trans ?_⟩, hpq'⟩
        · exact (pow_le_pow_left₀ (sub_nonneg.2 hhε) (sub_le_self _ (le_trans
            (by positivity) hh)) 2).trans (hsep p q hpq').le
        · have e : ε - h + 2 * h = ε + h := by ring
          rw [e]
          have h0 : 0 ≤ ε + 2 * m * δ := by
            have h1 : 0 ≤ (2 : ℝ) * m * δ := by positivity
            linarith
          exact pow_le_pow_left₀ h0 (by linarith) 2
      have hsymm : ∀ p q : Fin N, (w p).1 - (w q).1 ∈ shell (ε - h) (2 * h) →
          (w q).1 - (w p).1 ∈ shell (ε - h) (2 * h) := by
        intro p q hpq
        have e : radiusSq ((w q).1 - (w p).1) = radiusSq ((w p).1 - (w q).1) := by
          rw [← neg_sub, radiusSq_eq_dotProduct_self, neg_dotProduct_neg,
            ← radiusSq_eq_dotProduct_self]
        exact ⟨e ▸ hpq.1, e ▸ hpq.2⟩
      exact ⟨hbound, exists_of_other_pair hsymm hij (hclose a b hab).2 (hclose i j hGij).1
        (hclose a b hab).1 hne⟩
    rw [indicator_of_mem hmem]
    exact hle1.trans (le_add_right (le_add_left le_rfl))
  by_cases hgraze : w ∈ grazingPair ε i j
  · rw [indicator_of_mem hgraze]
    exact hle1.trans (le_add_left le_rfl)
  -- the free flight leads to the same configuration
  refine le_add_right (le_add_right (le_of_eq ?_))
  have hfree := matched_free (ε := ε) (w := w) hG honly (r := s - k * δ) fun _ => htime.le
  have hmeets : MeetsFreely ε δ i j w := by
    refine ⟨⟨?_, hhit.1, lt_of_le_of_ne hhit.2 fun h => hgraze h⟩, ?_⟩
    · rw [← radiusSq_eq_dotProduct_self]
      exact hsep i j hij
    · rw [← htime]
      have := hs.2.2
      rw [hsucc] at this
      linarith
  rw [freeHit, ite_eq_left hmeets, ← htime, ← hfree, ← hin]

/-! ## The upper bound -/

/-- The configurations with positions and kinetic energy bounded by `L`. -/
def boundedStates (L : ℝ) : Set (State N) :=
  {y | (∀ k, radius (y k).1 ≤ L) ∧ ∑ k, radiusSq (y k).2 ≤ L ^ 2}

theorem measurableSet_boundedStates (L : ℝ) : MeasurableSet (boundedStates (N := N) L) := by
  have h1 : MeasurableSet {y : State N | ∀ k, radius (y k).1 ≤ L} := by
    rw [ofPred_forall]
    refine .iInter fun k => measurableSet_le ?_ measurable_const
    exact continuous_radius.measurable.comp (measurable_fst.comp (measurable_pi_apply k))
  have h2 : Measurable fun y : State N => ∑ k, radiusSq (y k).2 :=
    Finset.measurable_sum _ fun k _ =>
      continuous_radiusSq.measurable.comp (measurable_snd.comp (measurable_pi_apply k))
  exact h1.inter (measurableSet_le h2 measurable_const)

/-- A speed is bounded by the total kinetic energy. -/
private theorem radius_le_of_energy {u : Fin N → Space3} (hL : 0 ≤ L)
    (h : ∑ k, radiusSq (u k) ≤ L ^ 2) (k : Fin N) : radius (u k) ≤ L :=
  radius_le_of_sum hL h k

/-- Along a motion with the energy at most `L²/2` a sphere moves at most `L` per unit time. -/
private theorem radius_position_le (hf : IsEternalMotion ε x v) (hL : 0 ≤ L)
    (hE : ∑ k, radiusSq (v 0 k) ≤ L ^ 2) {s r : ℝ} (hsr : s ≤ r) (k : Fin N) :
    radius (x r k - x s k) ≤ L * (r - s) := by
  have hwin := hf.shift s
  have h := (hwin.isGlobalMotion (r - s)).radius_sub_le (i := k) (s := 0) (t := r - s) hL
    (fun q _ => by
      have h1 := hf.sum_radiusSq_velocity (s + q)
      exact (Finset.single_le_sum (f := fun k => radiusSq (v (s + q) k))
        (fun _ _ => radiusSq_nonneg _) (Finset.mem_univ k)).trans (h1.trans_le hE))
    le_rfl (sub_nonneg.2 hsr) le_rfl
  simpa only [add_sub_cancel, add_zero, sub_zero] using h

/-- A collision that is counted comes from a bounded initial state. -/
private theorem region_of_count_ne_zero (hL : 0 ≤ L) (hz : z ∈ regularSet ε N)
    (hE : E ⊆ boundedStates L) (h : collisionCount ε t i j E z ≠ 0) :
    z ∈ region ε (L * (1 + t)) := by
  obtain ⟨hsep, x, v, hf⟩ := exists_follows_of_mem hz
  have hex : ∃ s : ↥(contactTimes ε i j z ∩ Ioc 0 t), incomingState ε s z ∈ E := by
    by_contra hno
    refine h (tsum_eq_zero_iff.2 fun s => indicator_of_notMem (fun hs => hno ⟨s, hs⟩) _)
  obtain ⟨⟨s, hs, hs0, hst⟩, hmem⟩ := hex
  obtain ⟨u, hu⟩ := hf.motion.exists_incoming s
  rw [incomingState_eq hz hf hu] at hmem
  obtain ⟨hpos, hen⟩ := hE hmem
  -- the energy is that of the initial state
  have hen0 : ∑ k, radiusSq (v 0 k) ≤ L ^ 2 := by
    obtain ⟨q, hq⟩ := hu.exists
    rw [← hf.motion.sum_radiusSq_velocity q, hq.1]
    exact hen
  have hz0 : ∀ k, (x 0 k, v 0 k) = z k := fun k => congrFun hf.init k
  have ht0 : 0 ≤ t := hs0.le.trans hst
  have hL' : L ≤ L * (1 + t) := le_mul_of_one_le_right hL (le_add_of_nonneg_right ht0)
  refine ⟨hsep, fun k => ?_, ?_⟩
  · have h1 := radius_position_le hf.motion hL hen0 hs0.le k
    rw [sub_zero] at h1
    have h2 : radius (x 0 k) ≤ radius (x s k - x 0 k) + radius (x s k) := by
      have h3 := radius_add_le (-(x s k - x 0 k)) (x s k)
      rwa [radius_neg, neg_sub, sub_add_cancel] at h3
    have h4 : L * s ≤ L * t := mul_le_mul_of_nonneg_left hst hL
    have h5 : radius (x s k) ≤ L := hpos k
    rw [← congrArg Prod.fst (hz0 k)]
    linarith
  · have e : ∀ k, (z k).2 = v 0 k := fun k => (congrArg Prod.snd (hz0 k)).symm
    simp only [e]
    exact hen0.trans (pow_le_pow_left₀ hL hL' 2)

/-- Almost every bounded state can be followed by short enough steps. -/
private theorem ae_eventually_followable (hε : 0 < ε) (hL : 0 ≤ L) (ht : 0 < t) :
    ∀ᵐ z : State N, z ∈ region ε L → ∀ᶠ m in atTop, z ∈ followable ε t m := by
  obtain ⟨C, hC, hCle⟩ := exists_volume_nearTriples_le (N := N) hε (L * (1 + t))
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ 1 / 2 ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
  have hsmall : ∀ᶠ m : ℕ in atTop, 2 * m * (t / 2 ^ m) ≤ 1 ∧ L ≤ m := by
    have h3 := h1.const_mul (2 * t)
    rw [mul_zero] at h3
    refine ((h3.eventually_le_const one_pos).mono fun m hm => le_of_eq_of_le ?_ hm).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop L)
    rw [pow_one]
    ring
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hsmall
  set s : ℕ → Set (State N) := fun m => if m₀ ≤ m then region ε L \ followable ε t m else ∅
    with hs
  have hsum : Summable fun m : ℕ => 4 * t ^ 2 * ((m : ℝ) ^ 2 / 2 ^ m) := by
    refine Summable.mul_left _ ?_
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1 / 2)
      (by rw [Real.norm_eq_abs]; norm_num)
    refine h.congr fun m => ?_
    rw [one_div_pow, mul_one_div]
  have htsum : ∑' m, volume (s m) ≠ ∞ := by
    have hle : ∀ m, volume (s m)
        ≤ C * ENNReal.ofReal (4 * t ^ 2 * ((m : ℝ) ^ 2 / 2 ^ m)) := by
      intro m
      simp only [hs]
      split
      · rename_i hm
        exact volume_region_diff_le hε hL ht hCle m (hm₀ m hm).2 (hm₀ m hm).1
      · rw [measure_empty]
        exact zero_le
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]
    exact ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum] with z hz hr
  filter_upwards [hz, eventually_ge_atTop m₀] with m hm hm0
  simp only [hs, ite_eq_left hm0] at hm
  by_contra hno
  exact hm ⟨hr, hno⟩

/-- **The upper bound** for the number of collisions. -/
private theorem lintegral_count_le (hε : 0 < ε) (hij : i ≠ j) (hL : 0 ≤ L) (ht : 0 < t)
    (hEm : MeasurableSet E) (hE : E ⊆ boundedStates L) :
    ∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z
      ≤ ENNReal.ofReal t * contactMeasureAll ε i j E := by
  classical
  set L' : ℝ := L * (1 + t) with hL'
  have hL'0 : 0 ≤ L' := mul_nonneg hL (add_nonneg zero_le_one ht.le)
  set L'' : ℝ := L' * (1 + t) with hL''
  set δ : ℕ → ℝ := fun m => t / 2 ^ m with hδ
  have hδ0 : ∀ m, 0 < δ m := fun m => div_pos ht (pow_pos two_pos m)
  set h : ℕ → ℝ := fun m => 2 * m * δ m with hh
  set B : ℕ → State N → ℝ≥0∞ := fun m => stepBound ε (δ m) L'' (h m) i j E with hB
  have hg : Measurable (E.indicator (1 : State N → ℝ≥0∞)) := measurable_one.indicator hEm
  have hGm : MeasurableSet (grazingPair (N := N) ε i j) :=
    ((measurable_pi_apply i).sub (measurable_pi_apply j)) (measurableSet_grazing ε)
  have hBm : ∀ m, Measurable (B m) := fun m =>
    ((measurable_freeHit ε (δ m) i j hg).add
      (measurable_one.indicator (measurableSet_twoShells _ _ _))).add
      (measurable_one.indicator hGm)
  set F : ℕ → State N → ℝ≥0∞ := fun m z => ∑ k ∈ Finset.range (2 ^ m),
    (goodSteps ε m (δ m) k).indicator (fun z => B m ((stepFlow ε m (δ m))^[k] z)) z with hF
  have hFm : ∀ m, Measurable (F m) := fun m => Finset.measurable_sum _ fun k _ =>
    ((hBm m).comp ((measurable_stepFlow ε m (δ m)).iterate k)).indicator
      (measurableSet_goodSteps _ _ _ _)
  -- the count is bounded by the steps
  have hle : ∀ᵐ z ∂volume.restrict (phaseSpace ε N),
      collisionCount ε t i j E z ≤ liminf (fun m => F m z) atTop := by
    rw [ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    filter_upwards [ae_mem_regularSet (N := N) hε,
      ae_eventually_followable (N := N) hε hL'0 ht] with z hreg hfol hD
    have hz := hreg hD
    by_cases h0 : collisionCount ε t i j E z = 0
    · rw [h0]
      exact zero_le
    have hr := region_of_count_ne_zero hL hz hE h0
    refine le_liminf_of_le (h := ?_)
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ 1 / 2 ^ m) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
    have hsmall : ∀ᶠ m : ℕ in atTop, h m ≤ ε ∧ L' ≤ m := by
      have h3 := h1.const_mul (2 * t)
      rw [mul_zero] at h3
      refine ((h3.eventually_le_const hε).mono fun m hm => le_of_eq_of_le ?_ hm).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop L')
      simp only [hh, hδ]
      rw [pow_one]
      ring
    filter_upwards [hfol hr, hsmall] with m hm hsm
    have hsteps : ((2 ^ m : ℕ) : ℝ) * δ m = t := steps_time t m
    have e : collisionCount ε t i j E z = ∑ k ∈ Finset.range (2 ^ m),
        ∑' s : ↥(contactTimes ε i j z ∩ Ioc (k * δ m) ((k + 1 : ℕ) * δ m)),
          E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z) := by
      have := tsum_inter_Ioc_steps (contactTimes ε i j z)
        (fun s => E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)) (hδ0 m).le (2 ^ m)
      rwa [hsteps] at this
    rw [e]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hgood : z ∈ goodSteps ε m (δ m) (k + 1) := fun l hl => hm l (by omega)
    rw [indicator_of_mem (show z ∈ goodSteps ε m (δ m) k from
      fun l hl => hgood l (hl.trans k.lt_succ_self))]
    obtain ⟨-, x, v, hfz⟩ := exists_follows_of_mem hz
    obtain ⟨hw, -⟩ := state_at_contact hε (hδ0 m) hz hfz hgood
    refine tsum_step_le hε hij (hδ0 m) hz hgood le_rfl hsm.1 fun l => ?_
    -- the bounds for the state after `k` steps
    have hz0 : ∀ k, (x 0 k, v 0 k) = z k := fun k => congrFun hfz.init k
    have hen0 : ∑ k, radiusSq (v 0 k) ≤ L' ^ 2 := by
      have e : ∀ k, v 0 k = (z k).2 := fun k => congrArg Prod.snd (hz0 k)
      simp only [e]
      exact hr.2.2
    have hkδ : (0 : ℝ) ≤ k * δ m := mul_nonneg k.cast_nonneg (hδ0 m).le
    have hkt : (k : ℝ) * δ m ≤ t :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk.le) (hδ0 m).le).trans_eq hsteps
    have hL2 : L' ≤ L'' := le_mul_of_one_le_right hL'0 (le_add_of_nonneg_right ht.le)
    rw [hw]
    constructor
    · change radius (x (k * δ m) l) ≤ L''
      have h1 := radius_position_le hfz.motion hL'0 hen0 hkδ l
      rw [sub_zero] at h1
      have h2 : radius (x (k * δ m) l) ≤ radius (x (k * δ m) l - x 0 l) + radius (x 0 l) := by
        have h3 := radius_add_le (x (k * δ m) l - x 0 l) (x 0 l)
        rwa [sub_add_cancel] at h3
      have h4 : radius (x 0 l) ≤ L' := by
        have e : x 0 l = (z l).1 := congrArg Prod.fst (hz0 l)
        rw [e]
        exact hr.2.1 l
      have h5 := mul_le_mul_of_nonneg_left hkt hL'0
      linarith
    · change radius (v (k * δ m) l) ≤ L''
      refine le_trans (radius_le_of_energy hL'0 ?_ l) hL2
      rw [hfz.motion.sum_radiusSq_velocity]
      exact hen0
  obtain ⟨C, hC, hCle⟩ := exists_volume_twoShells_le (N := N) hε L''
  -- the integral of the bound of the steps
  set μ := contactMeasureAll ε i j E with hμ
  have hint : ∀ᶠ m : ℕ in atTop, ∫⁻ z in phaseSpace ε N, F m z
      ≤ ENNReal.ofReal t * μ + C * ENNReal.ofReal (4 * t ^ 2 * ((m : ℝ) ^ 2 / 2 ^ m)) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ 1 / 2 ^ m) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
    have h3 := h1.const_mul (2 * t)
    rw [mul_zero] at h3
    have hsmall : ∀ᶠ m : ℕ in atTop, h m ≤ min (ε / 2) (1 / 2) := by
      refine (h3.eventually_le_const (lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2))).mono
        fun m hm => le_of_eq_of_le ?_ hm
      simp only [hh, hδ]
      rw [pow_one]
      ring
    filter_upwards [hsmall] with m hm
    have hh0 : 0 ≤ h m := by
      have := (hδ0 m).le
      simp only [hh]
      positivity
    have hB1 : ∫⁻ w, B m w ≤ ENNReal.ofReal (δ m) * μ + C * ENNReal.ofReal (h m) ^ 2 := by
      have h1 : ∫⁻ w, freeHit ε (δ m) i j (E.indicator 1) w = ENNReal.ofReal (δ m) * μ := by
        rw [lintegral_freeHit hε hij.symm hg, lintegral_indicator_one hEm]
      simp only [hB, stepBound]
      rw [lintegral_add_right _ (measurable_one.indicator hGm), lintegral_add_left
        (measurable_freeHit ε (δ m) i j hg), lintegral_indicator_one hGm,
        lintegral_indicator_one (measurableSet_twoShells _ _ _), h1,
        volume_grazingPair hε hij.symm, add_zero]
      exact add_le_add_right
        (hCle _ hh0 (hm.trans (min_le_left _ _)) (hm.trans (min_le_right _ _))) _
    have hstep : ∀ k, ∫⁻ z in phaseSpace ε N, (goodSteps ε m (δ m) k).indicator
        (fun z => B m ((stepFlow ε m (δ m))^[k] z)) z ≤ ∫⁻ w, B m w := by
      intro k
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_indicator (measurableSet_goodSteps _ _ _ _),
        ← lintegral_map (hBm m) ((measurable_stepFlow ε m (δ m)).iterate k)]
      refine lintegral_mono' (Measure.le_iff.2 fun S hS => ?_) le_rfl
      rw [Measure.map_apply ((measurable_stepFlow ε m (δ m)).iterate k) hS,
        Measure.restrict_apply ((measurable_stepFlow ε m (δ m)).iterate k hS), inter_comm]
      exact volume_goodSteps_inter_preimage_le hε m.cast_nonneg (hδ0 m) k hS
    rw [hF, lintegral_finsetSum _ fun k _ => ?_]
    swap
    · exact ((hBm m).comp ((measurable_stepFlow ε m (δ m)).iterate k)).indicator
        (measurableSet_goodSteps _ _ _ _)
    refine (Finset.sum_le_sum fun k _ => (hstep k).trans hB1).trans_eq ?_
    have hsteps : ((2 ^ m : ℕ) : ℝ) * δ m = t := steps_time t m
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
    congr 1
    · rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hsteps]
    · rw [← ENNReal.ofReal_pow hh0, mul_left_comm, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 2
      simp only [hh, hδ]
      push_cast
      field_simp
      ring
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal t * μ
      + C * ENNReal.ofReal (4 * t ^ 2 * ((m : ℝ) ^ 2 / 2 ^ m))) atTop
      (𝓝 (ENNReal.ofReal t * μ)) := by
    have h2 : Tendsto (fun m : ℕ => (m : ℝ) ^ 2 / 2 ^ m) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two
    have h3 := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal (h2.const_mul (4 * t ^ 2))) (Or.inr hC)
    rw [mul_zero, ENNReal.ofReal_zero, mul_zero] at h3
    have h4 := h3.const_add (ENNReal.ofReal t * μ)
    rwa [add_zero] at h4
  refine (lintegral_mono_ae hle).trans ((lintegral_liminf_le hFm).trans ?_)
  exact (liminf_le_liminf hint).trans_eq hlim.liminf_eq

/-! ## The lower bound -/

/-- A collision that the flux of free flight counts happens. -/
private theorem freeHit_le_count (hε : 0 < ε) (hij : i ≠ j) (hL : 0 ≤ L)
    (hE : E ⊆ boundedStates L ∩ phaseSpace ε N) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hh : 2 * L * δ ≤ ε) (hz : z ∈ phaseSpace ε N → z ∈ regularSet ε N) :
    freeHit ε δ i j (E.indicator 1) z
      ≤ (phaseSpace ε N).indicator (collisionCount ε δ i j E) z
        + (twoShells ε (2 * L) (2 * L * δ)).indicator 1 z := by
  classical
  unfold freeHit
  split
  swap
  · exact zero_le
  rename_i hmeet
  set τ := hitTime ε ((z i).1 - (z j).1) ((z i).2 - (z j).2) with hτ
  set y := freeFlight τ z with hy
  by_cases hmem : y ∈ E
  swap
  · rw [indicator_of_notMem hmem]
    exact zero_le
  rw [indicator_of_mem hmem, Pi.one_apply]
  obtain ⟨⟨hpos, hen⟩, hyps⟩ := hE hmem
  obtain ⟨hshadow, hτδ⟩ := hmeet
  have hτδ' : τ ≤ δ := hτδ
  have hhit : Hits ε ((z i).1 - (z j).1) ((z i).2 - (z j).2) :=
    ⟨hshadow.2.1, hshadow.2.2.le⟩
  have hτ0 : 0 < τ := by
    refine hhit.hitTime_pos (admissible_of_lt ?_)
    exact hshadow.1
  have hen' : ∑ k, radiusSq (z k).2 ≤ L ^ 2 := hen
  have hspeed : ∀ k, radius (z k).2 ≤ L := radius_le_of_energy hL hen'
  -- positions
  have hmove : ∀ k, radius ((y k).1 - (z k).1) ≤ L * δ := by
    intro k
    have e : (y k).1 - (z k).1 = τ • (z k).2 := by
      simp only [hy, freeFlight, drift, add_sub_cancel_left]
    rw [e, radius_smul, abs_of_pos hτ0, mul_comm]
    exact mul_le_mul (hspeed k) hτδ' hτ0.le hL
  have hposz : ∀ k, radius (z k).1 ≤ 2 * L := by
    intro k
    have h1 := radius_add_le (-((y k).1 - (z k).1)) (y k).1
    rw [radius_neg, neg_sub, sub_add_cancel] at h1
    have h2 := hmove k
    have h3 := hpos k
    have h4 : L * δ ≤ L := mul_le_of_le_one_right hL hδ1
    linarith
  -- distances change by at most `2 L δ`
  have hdist : ∀ p q, p ≠ q → ε - 2 * L * δ ≤ radius ((z p).1 - (z q).1) := by
    intro p q hpq
    have h1 : ε ≤ radius ((y p).1 - (y q).1) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (radius_nonneg _) ?_
      rw [radius_sq]
      exact hyps p q hpq
    have e : (y p).1 - (y q).1
        = ((z p).1 - (z q).1) + ((y p).1 - (z p).1) + -((y q).1 - (z q).1) := by abel
    have h2 : radius ((y p).1 - (y q).1) ≤ radius ((z p).1 - (z q).1)
        + radius ((y p).1 - (z p).1) + radius ((y q).1 - (z q).1) := by
      rw [e]
      refine (radius_add_le _ _).trans ?_
      rw [radius_neg]
      exact add_le_add_left (radius_add_le _ _) _
    have h3 := hmove p
    have h4 := hmove q
    linarith
  have hshell : ∀ p q, p ≠ q → radius ((z p).1 - (z q).1) ≤ ε + 2 * L * δ →
      (z p).1 - (z q).1 ∈ shell (ε - 2 * L * δ) (2 * (2 * L * δ)) := by
    intro p q hpq hle
    refine ⟨?_, ?_⟩
    · rw [← radius_sq]
      exact pow_le_pow_left₀ (sub_nonneg.2 hh) (hdist p q hpq) 2
    · have e : ε - 2 * L * δ + 2 * (2 * L * δ) = ε + 2 * L * δ := by ring
      rw [e, ← radius_sq]
      exact pow_le_pow_left₀ (radius_nonneg _) hle 2
  -- the spheres `i` and `j` are close
  have hnear : radius ((z i).1 - (z j).1) ≤ ε + 2 * L * δ := by
    have e : (z i).1 - (z j).1
        = ((y i).1 - (y j).1) + -((y i).1 - (z i).1) + ((y j).1 - (z j).1) := by abel
    have hc : radius ((y i).1 - (y j).1) = ε := by
      have e1 : (y i).1 - (y j).1
          = (z i).1 - (z j).1 + τ • ((z i).2 - (z j).2) := by
        simp only [hy, freeFlight, drift]
        module
      rw [radius, radiusSq_eq_dotProduct_self, e1, hhit.dotProduct_self_hitTime,
        Real.sqrt_sq hε.le]
    have h1 : radius ((z i).1 - (z j).1) ≤ radius ((y i).1 - (y j).1)
        + radius ((y i).1 - (z i).1) + radius ((y j).1 - (z j).1) := by
      rw [e]
      refine (radius_add_le _ _).trans (add_le_add_left ?_ _)
      exact (radius_add_le _ _).trans_eq (by rw [radius_neg])
    have h2 := hmove i
    have h3 := hmove j
    linarith
  have hsepij : ε ^ 2 < radiusSq ((z i).1 - (z j).1) := by
    rw [radiusSq_eq_dotProduct_self]
    exact hshadow.1
  have hsym : ∀ p q : Fin N, radiusSq ((z q).1 - (z p).1) = radiusSq ((z p).1 - (z q).1) :=
    fun p q => by
      rw [← neg_sub, radiusSq_eq_dotProduct_self, neg_dotProduct_neg,
        ← radiusSq_eq_dotProduct_self]
  have hsymr : ∀ p q : Fin N, radius ((z q).1 - (z p).1) = radius ((z p).1 - (z q).1) :=
    fun p q => by rw [radius, radius, hsym]
  by_cases hbad : ∃ a b, a ≠ b ∧ ¬(a = i ∧ b = j ∨ a = j ∧ b = i)
      ∧ radius ((z a).1 - (z b).1) ≤ ε + 2 * L * δ
  · obtain ⟨a, b, hab, hne, hle⟩ := hbad
    have hmem' : z ∈ twoShells ε (2 * L) (2 * L * δ) := by
      refine ⟨fun k => ⟨hposz k, (hspeed k).trans (by linarith)⟩, ?_⟩
      refine exists_of_other_pair (P := fun p q =>
        (z p).1 - (z q).1 ∈ shell (ε - 2 * L * δ) (2 * (2 * L * δ))) (fun p q h => ?_) hij hab
        (hshell i j hij hnear) (hshell a b hab hle) hne
      exact ⟨(hsym p q).symm ▸ h.1, (hsym p q).symm ▸ h.2⟩
    rw [indicator_of_mem hmem']
    exact le_add_left le_rfl
  -- otherwise the motion follows the step, and the collision happens
  have hfar : ∀ a b, a ≠ b → ¬(a = i ∧ b = j ∨ a = j ∧ b = i) →
      ε + 2 * L * δ < radius ((z a).1 - (z b).1) := fun a b hab hne =>
    not_le.1 fun hle => hbad ⟨a, b, hab, hne, hle⟩
  have h2Lδ : 0 ≤ 2 * L * δ := by positivity
  have hsep : z ∈ separated ε N := by
    intro a b hab
    by_cases hp : a = i ∧ b = j ∨ a = j ∧ b = i
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsepij
      · rwa [hsym]
    · rw [← radius_sq]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_add_of_nonneg_right h2Lδ) (hfar a b hab hp))
        hε.le two_ne_zero
  have hclose : ∀ a b, closePairs ε L δ z a b = true ↔ a = i ∧ b = j ∨ a = j ∧ b = i := by
    intro a b
    have hij' : closePairs ε L δ z i j = true := by
      refine closePairs_eq_true.2 ⟨hij, ?_⟩
      rw [← radius_sq]
      exact pow_le_pow_left₀ (radius_nonneg _) hnear 2
    have hji' : closePairs ε L δ z j i = true := by
      refine closePairs_eq_true.2 ⟨hij.symm, ?_⟩
      rw [hsym, ← radius_sq]
      exact pow_le_pow_left₀ (radius_nonneg _) hnear 2
    constructor
    · intro h
      obtain ⟨hab, hle⟩ := closePairs_eq_true.1 h
      by_contra hp
      refine (hfar a b hab hp).not_ge (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_)
      rwa [radius_sq]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [hij', hji']
  have hG : IsMatching (closePairs ε L δ z) := by
    refine ⟨fun a b h => ?_, fun a => ?_, fun a b c h h' => ?_⟩
    · rw [hclose] at h ⊢
      exact h.symm.imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩
    · refine Bool.eq_false_iff.2 fun h => ?_
      exact (closePairs_eq_true.1 h).1 rfl
    · rw [hclose] at h h'
      rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h' with ⟨e3, e4⟩ | ⟨e3, e4⟩
      · rw [e2, e4]
      · exact absurd (e1.symm.trans e3) hij
      · exact absurd (e3.symm.trans e1) hij
      · rw [e2, e4]
  have hpre : z ∈ preStep ε L δ := ⟨hsep, hen', hG⟩
  have hD : z ∈ phaseSpace ε N := separated_subset_phaseSpace hsep
  have hreg := hz hD
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hreg
  obtain ⟨hm', hbin', -⟩ := isHardSphereMotion_step hε hL hpre
  set G := closePairs ε L δ z with hGdef
  have hz0 : ∀ k, (x 0 k, v 0 k) = z k := fun k => congrFun hf.init k
  have hw0 : matchedFlow ε G 0 z = z := matchedFlow_zero (admissible_of_separated hsep)
  have huniq : ∀ r ∈ Icc (0 : ℝ) δ, x r = (fun l => (matchedFlow ε G r z l).1)
      ∧ v r = fun l => (matchedFlow ε G r z l).2 := by
    intro r hr
    exact hm'.unique (hf.motion.isGlobalMotion δ) hε hbin'
      (funext fun l => by
        rw [hw0]
        exact congrArg Prod.fst (hz0 l))
      (funext fun l => by
        rw [hw0]
        exact congrArg Prod.snd (hz0 l)) hr
  have hfree := matched_free (ε := ε) (i := i) (j := j) (w := z) hG
    (fun a b h => (hclose a b).1 h) (r := τ) fun _ => le_rfl
  have hxτ : x τ = fun l => (matchedFlow ε G τ z l).1 := (huniq τ ⟨hτ0.le, hτδ'⟩).1
  have hin : IsIncomingVelocity x v τ (matchedIn ε G τ z) := by
    have hbefore : ∀ᶠ q in 𝓝[<] τ, ∀ l, (matchedFlow ε G q z l).2 = matchedIn ε G τ z l
        ∧ (matchedFlow ε G q z l).1
          = (matchedFlow ε G τ z l).1 + (q - τ) • matchedIn ε G τ z l :=
      eventually_all.2 fun l => matchedFlow_before ε G τ z l
    refine (hbefore.and (Ioo_mem_nhdsLT hτ0)).mono fun q hq => ?_
    have hqm := huniq q ⟨hq.2.1.le, hq.2.2.le.trans hτδ'⟩
    rw [hqm.1, hqm.2, hxτ]
    exact ⟨funext fun l => (hq.1 l).1, funext fun l => (hq.1 l).2⟩
  have hstate : incomingState ε τ z = y := by
    rw [incomingState_eq hreg hf hin, hxτ, hfree]
  have htime : τ ∈ contactTimes ε i j z ∩ Ioc 0 δ := by
    refine ⟨(mem_contactTimes_iff hreg hf).2 ⟨hij, ?_⟩, hτ0, hτδ'⟩
    have e : x τ i - x τ j = (z i).1 - (z j).1 + τ • ((z i).2 - (z j).2) := by
      have h1 := congrArg (fun S : State N => (S i).1 - (S j).1) hfree
      simp only [stateOf, freeFlight, drift] at h1
      rw [hxτ]
      refine h1.trans ?_
      module
    rw [e, radiusSq_eq_dotProduct_self, hhit.dotProduct_self_hitTime]
  refine le_add_right ?_
  rw [indicator_of_mem hD]
  have hle := le_tsum (fun s : ↥(contactTimes ε i j z ∩ Ioc 0 δ) =>
    E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)) ⟨τ, htime⟩
  rw [collisionCount]
  refine le_trans (le_of_eq ?_) hle
  change 1 = E.indicator 1 (incomingState ε τ z)
  rw [hstate, indicator_of_mem hmem, Pi.one_apply]

/-! ## Additivity in time -/

/-- The collisions after the time `a` are those of the state at that time. -/
private theorem tsum_shift (hε : 0 < ε) (hz : z ∈ regularSet ε N) {a b : ℝ}
    (hz' : trajectory ε a z ∈ regularSet ε N) :
    ∑' s : ↥(contactTimes ε i j z ∩ Ioc a (a + b)),
        E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)
      = collisionCount ε b i j E (trajectory ε a z) := by
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
  obtain ⟨hsep', x', v', hf'⟩ := exists_follows_of_mem hz'
  have h0 : ∀ i j, ¬InContact ε (x' 0) i j := by
    intro i j hc
    have e : ∀ k, x' 0 k = (trajectory ε a z k).1 := fun k =>
      congrArg Prod.fst (congrFun hf'.init k)
    refine (hsep' i j hc.1).ne' ?_
    rw [← e, ← e]
    exact hc.2
  have hinit : ∀ k, (x' 0 k, v' 0 k) = (x a k, v a k) := fun k => by
    have h1 := congrFun hf'.init k
    rw [trajectory_eq hz hf] at h1
    exact h1
  have huniq := hf'.motion.unique (hf.motion.shift a) hε hf'.binary h0
    (funext fun k => by
      rw [add_zero]
      exact (congrArg Prod.fst (hinit k)).symm)
    (funext fun k => by
      rw [add_zero]
      exact (congrArg Prod.snd (hinit k)).symm)
  have hx : ∀ r, x' r = x (a + r) := fun r => (congrFun huniq.1 r).symm
  have hv : ∀ r, v' r = v (a + r) := fun r => (congrFun huniq.2 r).symm
  have htimes : ∀ r, r ∈ contactTimes ε i j (trajectory ε a z) ∩ Ioc 0 b
      ↔ a + r ∈ contactTimes ε i j z ∩ Ioc a (a + b) := by
    intro r
    refine and_congr ?_ (and_congr (lt_add_iff_pos_right a).symm (add_le_add_iff_left a).symm)
    rw [mem_contactTimes_iff hz' hf', mem_contactTimes_iff hz hf, hx]
  have hstate : ∀ r, incomingState ε r (trajectory ε a z) = incomingState ε (a + r) z := by
    intro r
    obtain ⟨u, hu⟩ := hf'.motion.exists_incoming r
    have hu' : IsIncomingVelocity x v (a + r) u := by
      have hlt : Tendsto (fun q => q - a) (𝓝[<] (a + r)) (𝓝[<] r) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (eventually_mem_nhdsWithin.mono fun q (hq : q < a + r) =>
            show q - a < r by linarith)
        have := (by fun_prop : Continuous fun q : ℝ => q - a).tendsto (a + r)
        rw [add_sub_cancel_left] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine (hlt.eventually hu).mono fun q hq => ?_
      rw [hv, hx, hx, add_sub_cancel] at hq
      refine ⟨hq.1, hq.2.trans ?_⟩
      congr 2
      ring
    rw [incomingState_eq hz' hf' hu, incomingState_eq hz hf hu', hx]
  set e : ↥(contactTimes ε i j (trajectory ε a z) ∩ Ioc 0 b)
      ≃ ↥(contactTimes ε i j z ∩ Ioc a (a + b)) :=
    (Equiv.addLeft a).subtypeEquiv fun r => htimes r with he
  rw [collisionCount, ← e.tsum_eq]
  refine tsum_congr fun r => ?_
  rw [hstate]
  rfl

/-- **The mean number of collisions is additive** in time, by the invariance of the volume. -/
private theorem lintegral_count_add (hε : 0 < ε) (hEm : MeasurableSet E) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    ∫⁻ z in phaseSpace ε N, collisionCount ε (a + b) i j E z
      = (∫⁻ z in phaseSpace ε N, collisionCount ε a i j E z)
        + ∫⁻ z in phaseSpace ε N, collisionCount ε b i j E z := by
  have hm := measurable_collisionCount ε b i j hEm
  have hmp := measurePreserving_flow (N := N) hε a
  have h : ∀ᵐ z ∂volume.restrict (phaseSpace ε N), collisionCount ε (a + b) i j E z
      = collisionCount ε a i j E z + collisionCount ε b i j E (flow ε a z) := by
    rw [ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    filter_upwards [ae_mem_regularSet (N := N) hε,
      ae_comp_flow hε a (ae_mem_regularSet (N := N) hε), ae_flow_eq_motion (N := N) hε a]
      with z h1 h2 h3 hD
    have hz := h1 hD
    obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
    have htr : flow ε a z = trajectory ε a z := by
      rw [trajectory_eq hz hf]
      exact funext (h3 hD x v hf.motion fun k => congrFun hf.init k).1
    have hz' : trajectory ε a z ∈ regularSet ε N := htr ▸ h2 hD
    rw [htr, ← tsum_shift hε hz hz']
    exact tsum_inter_Ioc_add _ (fun s => E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z))
      ha (le_add_of_nonneg_right hb)
  rw [lintegral_congr_ae h, lintegral_add_left (measurable_collisionCount ε a i j hEm),
    hmp.lintegral_comp hm]

private theorem lintegral_count_mul (hε : 0 < ε) (hEm : MeasurableSet E) {a : ℝ} (ha : 0 ≤ a)
    (n : ℕ) :
    ∫⁻ z in phaseSpace ε N, collisionCount ε (n * a) i j E z
      = n * ∫⁻ z in phaseSpace ε N, collisionCount ε a i j E z := by
  induction n with
  | zero =>
    have h0 : ∀ z : State N, collisionCount ε (((0 : ℕ) : ℝ) * a) i j E z = 0 := by
      intro z
      have : contactTimes ε i j z ∩ Ioc 0 (((0 : ℕ) : ℝ) * a) = ∅ := by
        rw [Nat.cast_zero, zero_mul, Ioc_self, inter_empty]
      rw [collisionCount, tsum_congr_set_coe
        (fun s => E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)) this, tsum_empty]
    rw [lintegral_congr h0, lintegral_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * a = n * a + a := by push_cast; ring
    rw [e, lintegral_count_add hε hEm (mul_nonneg n.cast_nonneg ha) ha, ih]
    push_cast
    ring

/-! ## The rate -/

/-- Bounded configurations have a finite flux. -/
private theorem contactMeasureAll_ne_top (hε : 0 < ε) (hij : i ≠ j) (hL : 0 ≤ L)
    (hEm : MeasurableSet E) (hE : E ⊆ boundedStates L) : contactMeasureAll ε i j E ≠ ⊤ := by
  have h := lintegral_freeHit (δ := 1) hε hij.symm (g := E.indicator (1 : State N → ℝ≥0∞))
    (measurable_one.indicator hEm)
  rw [ENNReal.ofReal_one, one_mul, lintegral_indicator_one hEm] at h
  rw [← h]
  set box : Set Particle := {y | radius y ≤ 2 * L} ×ˢ {y | radius y ≤ 2 * L} with hbox
  have hball : MeasurableSet {y : Space3 | radius y ≤ 2 * L} :=
    measurableSet_le continuous_radius.measurable measurable_const
  have hfin : volume {y : Space3 | radius y ≤ 2 * L} ≠ ⊤ := by
    refine (measure_mono (t := Metric.closedBall 0 (2 * L)) fun y hy => ?_).trans_lt
      (isCompact_closedBall _ _).measure_lt_top |>.ne
    rw [mem_closedBall_zero_iff]
    exact (norm_le_radius y).trans hy
  have hpi : MeasurableSet (univ.pi fun _ : Fin N => box) :=
    .univ_pi fun _ => hball.prod hball
  refine ne_top_of_le_ne_top (b := volume (univ.pi fun _ : Fin N => box)) ?_ ?_
  · rw [volume_pi_pi]
    refine ENNReal.prod_ne_top fun _ _ => ?_
    rw [hbox, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hfin hfin
  rw [← lintegral_indicator_one hpi]
  refine lintegral_mono fun z => ?_
  classical
  unfold freeHit
  split
  swap
  · exact zero_le
  rename_i hmeet
  set τ := hitTime ε ((z i).1 - (z j).1) ((z i).2 - (z j).2) with hτ
  by_cases hmem : freeFlight τ z ∈ E
  swap
  · rw [indicator_of_notMem hmem]
    exact zero_le
  obtain ⟨hpos, hen⟩ := hE hmem
  have hτ0 : 0 < τ := by
    have hhit : Hits ε ((z i).1 - (z j).1) ((z i).2 - (z j).2) :=
      ⟨hmeet.1.2.1, hmeet.1.2.2.le⟩
    exact hhit.hitTime_pos (admissible_of_lt hmeet.1.1)
  have hτ1 : τ ≤ 1 := hmeet.2
  have hspeed : ∀ k, radius (z k).2 ≤ L := radius_le_of_energy hL hen
  have hz : z ∈ univ.pi fun _ : Fin N => box := by
    intro k _
    refine ⟨?_, (hspeed k).trans (by linarith : L ≤ 2 * L)⟩
    have h1 := radius_add_le (freeFlight τ z k).1 (-(τ • (z k).2))
    have e : (freeFlight τ z k).1 + -(τ • (z k).2) = (z k).1 := by
      simp only [freeFlight, drift, add_neg_cancel_right]
    rw [e, radius_neg, radius_smul, abs_of_pos hτ0] at h1
    have h2 := hpos k
    have h3 : τ * radius (z k).2 ≤ 1 * L :=
      mul_le_mul hτ1 (hspeed k) (radius_nonneg _) zero_le_one
    change radius (z k).1 ≤ 2 * L
    linarith
  rw [indicator_of_mem hz]
  exact indicator_le_self' (fun _ _ => zero_le) _

/-- The rate of collisions for bounded sets of configurations. -/
private theorem lintegral_count_of_bounded (hε : 0 < ε) (hij : i ≠ j) (hL : 0 ≤ L) (ht : 0 < t)
    (hEm : MeasurableSet E) (hE : E ⊆ boundedStates L ∩ phaseSpace ε N) :
    ∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z
      = ENNReal.ofReal t * contactMeasureAll ε i j E := by
  refine le_antisymm (lintegral_count_le hε hij hL ht hEm (hE.trans inter_subset_left)) ?_
  set μ := contactMeasureAll ε i j E with hμ
  obtain ⟨C, hC, hCle⟩ := exists_volume_twoShells_le (N := N) hε (2 * L)
  set δ : ℕ → ℝ := fun n => t / n with hδ
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ δ n ≤ 1 ∧ 2 * L * δ n ≤ min (ε / 2) (1 / 2) := by
    have h1 := hδlim.const_mul (2 * L)
    rw [mul_zero] at h1
    exact (eventually_ge_atTop 1).and ((hδlim.eventually_le_const one_pos).and
      (h1.eventually_le_const (lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2))))
  -- the bound from one step, added up
  have hbound : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal t * μ
      ≤ (∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z)
        + C * ENNReal.ofReal ((2 * L * t) ^ 2 / n) := by
    filter_upwards [hsmall] with n hn
    obtain ⟨hn1, hn2, hn3⟩ := hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hδ0 : 0 < δ n := div_pos ht hn0
    have hnδ : (n : ℝ) * δ n = t := by
      simp only [hδ]
      rw [mul_div_cancel₀ _ hn0.ne']
    have hstep : ENNReal.ofReal (δ n) * μ
        ≤ (∫⁻ z in phaseSpace ε N, collisionCount ε (δ n) i j E z)
          + C * ENNReal.ofReal (2 * L * δ n) ^ 2 := by
      have hg : Measurable (E.indicator (1 : State N → ℝ≥0∞)) := measurable_one.indicator hEm
      have h1 : ∫⁻ z, freeHit ε (δ n) i j (E.indicator 1) z = ENNReal.ofReal (δ n) * μ := by
        rw [lintegral_freeHit hε hij.symm hg, lintegral_indicator_one hEm]
      have h2 : ∀ᵐ z : State N, freeHit ε (δ n) i j (E.indicator 1) z
          ≤ (phaseSpace ε N).indicator (collisionCount ε (δ n) i j E) z
            + (twoShells ε (2 * L) (2 * L * δ n)).indicator 1 z := by
        filter_upwards [ae_mem_regularSet (N := N) hε] with z hz
        exact freeHit_le_count hε hij hL hE hδ0 hn2
          (hn3.trans ((min_le_left _ _).trans (half_le_self hε.le))) hz
      rw [← h1]
      refine (lintegral_mono_ae h2).trans ?_
      rw [lintegral_add_left ((measurable_collisionCount ε (δ n) i j hEm).indicator
          (measurableSet_phaseSpace ε N)),
        lintegral_indicator (measurableSet_phaseSpace ε N),
        lintegral_indicator_one (measurableSet_twoShells _ _ _)]
      exact add_le_add_right (hCle _ (by positivity) (hn3.trans (min_le_left _ _))
        (hn3.trans (min_le_right _ _))) _
    have h3 := mul_le_mul_right hstep (n : ℝ≥0∞)
    rw [mul_add, ← mul_assoc, ← lintegral_count_mul hε hEm hδ0.le, hnδ,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hnδ] at h3
    refine h3.trans_eq ?_
    congr 1
    rw [← ENNReal.ofReal_pow (by positivity), mul_left_comm,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 2
    simp only [hδ]
    field_simp
  have hlim : Tendsto (fun n : ℕ => (∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z)
      + C * ENNReal.ofReal ((2 * L * t) ^ 2 / n)) atTop
      (𝓝 (∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z)) := by
    have h1 : Tendsto (fun n : ℕ => (2 * L * t) ^ 2 / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1) (Or.inr hC)
    rw [ENNReal.ofReal_zero, mul_zero] at h2
    have h3 := h2.const_add (∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z)
    rwa [add_zero] at h3
  exact ge_of_tendsto hlim hbound

/-! ## Santaló's formula -/

/-- The times after `0` and the incoming states of the collisions of `i` and `j`, over all initial
states. -/
noncomputable def collisionEvents (ε : ℝ) (i j : Fin N) : Measure (ℝ × State N) :=
  (volume.restrict (phaseSpace ε N)).bind fun z =>
    Measure.sum fun s : ↥(contactTimes ε i j z ∩ Ioi 0) =>
      Measure.dirac ((s : ℝ), incomingState ε s z)

/-- A sum over all positive times is a sum over unit intervals. -/
private theorem tsum_inter_Ioi (S : Set ℝ) (f : ℝ → ℝ≥0∞) :
    ∑' s : ↥(S ∩ Ioi 0), f s = ∑' m : ℕ, ∑' s : ↥(S ∩ Ioc (m : ℝ) (m + 1)), f s := by
  have e : S ∩ Ioi 0 = ⋃ m : ℕ, S ∩ Ioc (m : ℝ) (m + 1) := by
    rw [← inter_iUnion]
    congr 1
    ext s
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hs
      have h1 : 0 < ⌈s⌉₊ := Nat.ceil_pos.2 hs
      refine ⟨⌈s⌉₊ - 1, ?_, ?_⟩
      · exact Nat.lt_ceil.1 (by omega)
      · have e : ((⌈s⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈s⌉₊ : ℝ) := by
          rw [Nat.cast_sub h1]
          push_cast
          ring
        rw [e]
        exact Nat.le_ceil s
    · rintro ⟨m, h1, -⟩
      exact lt_of_le_of_lt m.cast_nonneg h1
  have hd : Pairwise (Function.onFun Disjoint fun m : ℕ => S ∩ Ioc (m : ℝ) (m + 1)) := by
    intro m n h
    have key : ∀ m n : ℕ, m < n → Disjoint (Ioc (m : ℝ) (m + 1)) (Ioc (n : ℝ) (n + 1)) :=
      fun m n h => Ioc_disjoint_Ioc_of_le (by exact_mod_cast Nat.succ_le_of_lt h)
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    exact h.lt_or_gt.elim (key m n) fun h => (key n m h).symm
  rw [tsum_congr_set_coe f e]
  exact tsum_iUnion_eq_tsum f (fun m : ℕ => S ∩ Ioc (m : ℝ) (m + 1)) hd

private theorem measurable_events (ε : ℝ) (i j : Fin N) :
    Measurable fun z : State N => Measure.sum fun s : ↥(contactTimes ε i j z ∩ Ioi 0) =>
      Measure.dirac ((s : ℝ), incomingState ε s z) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hg : Measurable (A.indicator (1 : ℝ × State N → ℝ≥0∞)) := measurable_one.indicator hA
  have e : ∀ z : State N, (Measure.sum fun s : ↥(contactTimes ε i j z ∩ Ioi 0) =>
      Measure.dirac ((s : ℝ), incomingState ε s z)) A
      = ∑' m : ℕ, ∑' s : ↥(contactTimes ε i j z ∩ Ioc (m : ℝ) (m + 1)),
        A.indicator 1 ((s : ℝ), incomingState ε s z) := by
    intro z
    rw [Measure.sum_apply _ hA, ← tsum_inter_Ioi (contactTimes ε i j z)
      (fun s => A.indicator 1 (s, incomingState ε s z))]
    exact tsum_congr fun s => Measure.dirac_apply' _ hA
  simp only [e]
  refine Measurable.tsum fun m => measurable_tsum_contactTimes ε i j
    (F := fun p : State N × ℝ => A.indicator 1 (p.2, incomingState ε p.2 p.1)) ?_ _ _
  exact hg.comp (measurable_snd.prodMk
    (Measurable.comp (g := fun p : ℝ × State N => incomingState ε p.1 p.2)
      (f := fun p : State N × ℝ => (p.2, p.1)) (measurable_incomingState ε)
      (measurable_snd.prodMk measurable_fst)))

/-- An integral over the collisions is the mean of the sum over the collisions. -/
theorem lintegral_collisionEvents (ε : ℝ) (i j : Fin N) {g : ℝ × State N → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ p, g p ∂collisionEvents ε i j
      = ∫⁻ z in phaseSpace ε N, ∑' s : ↥(contactTimes ε i j z ∩ Ioi 0),
          g (s, incomingState ε s z) := by
  rw [collisionEvents, Measure.lintegral_bind (measurable_events ε i j).aemeasurable
    hg.aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [lintegral_sum_measure]
  exact tsum_congr fun s => lintegral_dirac' _ hg

private theorem collisionEvents_prod (ε t : ℝ) (i j : Fin N) (hEm : MeasurableSet E) :
    collisionEvents ε i j (Ioc 0 t ×ˢ E)
      = ∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z := by
  have hm : MeasurableSet (Ioc (0 : ℝ) t ×ˢ E) := measurableSet_Ioc.prod hEm
  rw [← lintegral_indicator_one hm, lintegral_collisionEvents ε i j
    (measurable_one.indicator hm)]
  refine lintegral_congr fun z => ?_
  have e : contactTimes ε i j z ∩ Ioc 0 t = (contactTimes ε i j z ∩ Ioi 0) ∩ Iic t := by
    rw [inter_assoc, Ioi_inter_Iic]
  rw [collisionCount, tsum_congr_set_coe
    (fun s => E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)) e,
    tsum_subtype (contactTimes ε i j z ∩ Ioi 0 ∩ Iic t)
      (fun s => E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)),
    tsum_subtype (contactTimes ε i j z ∩ Ioi 0)
      (fun s => (Ioc (0 : ℝ) t ×ˢ E).indicator (1 : ℝ × State N → ℝ≥0∞)
        (s, incomingState ε s z))]
  refine tsum_congr fun s => ?_
  classical
  simp only [indicator_apply, mem_inter_iff, mem_prod, mem_Ioc, mem_Ioi, mem_Iic, Pi.one_apply]
  by_cases h1 : s ∈ contactTimes ε i j z <;> by_cases h2 : 0 < s <;> by_cases h3 : s ≤ t <;>
    simp [h1, h2, h3]

/-- The incoming states are in the phase space. -/
private theorem incomingState_mem_phaseSpace (hz : z ∈ regularSet ε N) (s : ℝ) :
    incomingState ε s z ∈ phaseSpace ε N := by
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
  obtain ⟨u, hu⟩ := hf.motion.exists_incoming s
  rw [incomingState_eq hz hf hu]
  exact fun a b hab => hf.motion.outside s hab

private theorem collisionEvents_inter_phaseSpace (A : Set ℝ)
    (hA : MeasurableSet A) (hEm : MeasurableSet E) :
    collisionEvents ε i j (A ×ˢ E) = collisionEvents ε i j (A ×ˢ (E ∩ phaseSpace ε N)) := by
  have h1 : MeasurableSet (A ×ˢ E) := hA.prod hEm
  have h2 : MeasurableSet (A ×ˢ (E ∩ phaseSpace ε N)) :=
    hA.prod (hEm.inter (measurableSet_phaseSpace ε N))
  rw [← lintegral_indicator_one h1, ← lintegral_indicator_one h2,
    lintegral_collisionEvents ε i j (measurable_one.indicator h1),
    lintegral_collisionEvents ε i j (measurable_one.indicator h2)]
  refine lintegral_congr fun z => tsum_congr fun s => ?_
  have hz : z ∈ regularSet ε N := s.2.1.1
  have hmem := incomingState_mem_phaseSpace hz (s : ℝ)
  classical
  simp only [indicator_apply, mem_prod, mem_inter_iff, hmem, and_true]

/-- **Santaló's formula**: the collisions of the spheres `i` and `j`, with their times and the
configurations in which they arrive, summed over the initial states, have the distribution
`dt × ε² ((v_i - v_j)·ω)₋ dω dv_i dv_j dx_j ∏_{k ≠ i, j} dx_k dv_k`. -/
theorem collisionEvents_eq_prod (hε : 0 < ε) (hij : i ≠ j) :
    collisionEvents (N := N) ε i j = (volume.restrict (Ioi 0)).prod (contactMeasure ε i j) := by
  classical
  set μ := contactMeasure (N := N) ε i j with hμ
  -- the bounded configurations
  set B : ℕ → Set (State N) := fun n => boundedStates n ∩ phaseSpace ε N with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    (measurableSet_boundedStates _).inter (measurableSet_phaseSpace ε N)
  have hBmono : Monotone B := by
    intro m n hmn y hy
    have h : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    exact ⟨⟨fun k => (hy.1.1 k).trans h,
      hy.1.2.trans (pow_le_pow_left₀ m.cast_nonneg h 2)⟩, hy.2⟩
  have hBU : ⋃ n, B n = phaseSpace ε N := by
    refine Subset.antisymm (iUnion_subset fun n => inter_subset_right) fun y hy => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ((∑ k, radius (y k).1) + (∑ k, radiusSq (y k).2) + 1)
    have h1 : 0 ≤ ∑ k, radius (y k).1 := Finset.sum_nonneg fun _ _ => radius_nonneg _
    have h2 : 0 ≤ ∑ k, radiusSq (y k).2 := Finset.sum_nonneg fun _ _ => radiusSq_nonneg _
    refine mem_iUnion.2 ⟨n, ⟨fun k => ?_, ?_⟩, hy⟩
    · have := Finset.single_le_sum (f := fun k => radius (y k).1) (fun _ _ => radius_nonneg _)
        (Finset.mem_univ k)
      linarith
    · have h3 : (1 : ℝ) ≤ n := by linarith
      have h4 : (n : ℝ) ≤ n ^ 2 := le_self_pow₀ h3 two_ne_zero
      linarith
  have hμE : ∀ E : Set (State N), MeasurableSet E → E ⊆ phaseSpace ε N →
      μ E = contactMeasureAll ε i j E := by
    intro E hE hsub
    rw [hμ, contactMeasure, Measure.restrict_apply hE, inter_eq_left.2 hsub]
  have hμB : ∀ n, μ (B n) ≠ ⊤ := fun n => by
    rw [hμE _ (hBm n) inter_subset_right]
    exact contactMeasureAll_ne_top hε hij n.cast_nonneg (hBm n) inter_subset_left
  have : SigmaFinite μ := by
    refine Measure.sigmaFinite_of_countable
      (S := range (fun n => B n ∪ (phaseSpace ε N)ᶜ)) (countable_range _) ?_ ?_
    · rintro s ⟨n, rfl⟩
      refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨(hμB n).lt_top, ?_⟩)
      rw [hμ, contactMeasure, Measure.restrict_apply (measurableSet_phaseSpace ε N).compl,
        compl_inter_self, measure_empty]
      exact ENNReal.zero_lt_top
    · rw [sUnion_range, ← iUnion_union, hBU, union_compl_self]
  refine (Measure.prod_eq fun A E hA hE => ?_).symm
  -- first for bounded configurations
  have key : ∀ (n : ℕ) (E : Set (State N)), MeasurableSet E → E ⊆ B n →
      collisionEvents ε i j (A ×ˢ E) = volume.restrict (Ioi 0) A * μ E := by
    intro n E hE hsub
    have hsub' : E ⊆ phaseSpace ε N := hsub.trans inter_subset_right
    have hfin : μ E ≠ ⊤ := ne_top_of_le_ne_top (hμB n) (measure_mono hsub)
    have hcount : ∀ t : ℝ, 0 ≤ t → collisionEvents ε i j (Ioc 0 t ×ˢ E)
        = ENNReal.ofReal t * μ E := by
      intro t ht
      rcases ht.eq_or_lt with rfl | ht
      · rw [Ioc_self, empty_prod, measure_empty, ENNReal.ofReal_zero, zero_mul]
      rw [collisionEvents_prod ε t i j hE, hμE E hE hsub']
      exact lintegral_count_of_bounded hε hij n.cast_nonneg ht hE hsub
    -- as measures of the sets of times
    set ν : Measure ℝ := ((collisionEvents ε i j).restrict (univ ×ˢ E)).map Prod.fst with hν
    have hνA : ∀ A : Set ℝ, MeasurableSet A → ν A = collisionEvents ε i j (A ×ˢ E) := by
      intro A hA
      rw [hν, Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
      congr 1
      ext p
      simp [mem_prod]
    have hpos : ∀ A : Set ℝ, MeasurableSet A → ν A = ν (A ∩ Ioi 0) := by
      intro A hA
      rw [hνA A hA, hνA _ (hA.inter measurableSet_Ioi)]
      have h1 : MeasurableSet (A ×ˢ E) := hA.prod hE
      have h2 : MeasurableSet ((A ∩ Ioi 0) ×ˢ E) := (hA.inter measurableSet_Ioi).prod hE
      rw [← lintegral_indicator_one h1, ← lintegral_indicator_one h2,
        lintegral_collisionEvents ε i j (measurable_one.indicator h1),
        lintegral_collisionEvents ε i j (measurable_one.indicator h2)]
      refine lintegral_congr fun z => tsum_congr fun s => ?_
      have hs : (s : ℝ) ∈ Ioi (0 : ℝ) := s.2.2
      simp only [indicator_apply, mem_prod, mem_inter_iff, hs, and_true]
    have hIoc : ∀ a b : ℝ, a < b → ν (Ioc a b) = (μ E • volume.restrict (Ioi 0)) (Ioc a b) := by
      intro a b _
      have e : Ioc a b ∩ Ioi 0 = Ioc (max a 0) b := by
        ext s
        simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff]
        tauto
      rw [hpos _ measurableSet_Ioc, smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Ioc, e, Real.volume_Ioc]
      set c := max a 0 with hc
      have hc0 : 0 ≤ c := le_max_right _ _
      rcases le_or_gt b c with h | h
      · rw [Ioc_eq_empty h.not_gt, measure_empty, ENNReal.ofReal_of_nonpos (sub_nonpos.2 h),
          mul_zero]
      have hsplit : ν (Ioc 0 c) + ν (Ioc c b) = ν (Ioc 0 b) := by
        rw [← measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
          Ioc_union_Ioc_eq_Ioc hc0 h.le]
      rw [hνA _ measurableSet_Ioc, hνA _ measurableSet_Ioc, hνA _ measurableSet_Ioc,
        hcount c hc0, hcount b (hc0.trans h.le)] at hsplit
      rw [hνA _ measurableSet_Ioc]
      have e2 : ENNReal.ofReal b = ENNReal.ofReal c + ENNReal.ofReal (b - c) := by
        rw [← ENNReal.ofReal_add hc0 (sub_nonneg.2 h.le), add_sub_cancel]
      rw [e2, add_mul] at hsplit
      have h' := (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).1 hsplit
      rw [h', mul_comm]
    have : IsLocallyFiniteMeasure ν := by
      refine ⟨fun s => ⟨Ioc (s - 1) (s + 1), Ioc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
      rw [hIoc _ _ (by linarith), smul_apply, smul_eq_mul]
      refine ENNReal.mul_lt_top hfin.lt_top ?_
      refine (Measure.restrict_le_self _).trans_lt ?_
      exact measure_Ioc_lt_top
    have h := Measure.ext_of_Ioc ν (μ E • volume.restrict (Ioi 0)) hIoc
    rw [← hνA A hA, h, smul_apply, smul_eq_mul, mul_comm]
  rw [collisionEvents_inter_phaseSpace A hA hE]
  have hμE' : μ E = μ (E ∩ phaseSpace ε N) := by
    rw [hμ, contactMeasure, Measure.restrict_apply hE,
      Measure.restrict_apply (hE.inter (measurableSet_phaseSpace ε N)), inter_assoc, inter_self]
  rw [hμE', ← hBU, inter_iUnion, prod_iUnion]
  have hm1 : Monotone fun n => A ×ˢ (E ∩ B n) := fun m n h =>
    prod_mono Subset.rfl (inter_subset_inter_right _ (hBmono h))
  have hm2 : Monotone fun n => E ∩ B n := fun m n h => inter_subset_inter_right _ (hBmono h)
  rw [hm1.measure_iUnion, hm2.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_congr fun n => key n _ (hE.inter (hBm n)) inter_subset_right

/-- **The sum over the collisions**, averaged over the phase space, is the integral over the times
and the configurations in contact. -/
theorem lintegral_sum_collisions (hε : 0 < ε) (hij : i ≠ j) {g : ℝ × State N → ℝ≥0∞}
    (hg : Measurable g) (t : ℝ) :
    ∫⁻ z in phaseSpace ε N, ∑' s : ↥(contactTimes ε i j z ∩ Ioc 0 t),
        g (s, incomingState ε s z)
      = ∫⁻ s in Ioc 0 t, ∫⁻ y, g (s, y) ∂contactMeasure ε i j := by
  set g' := (Ioc (0 : ℝ) t ×ˢ univ).indicator g with hg'
  have hg'm : Measurable g' := hg.indicator (measurableSet_Ioc.prod .univ)
  have h1 : ∫⁻ z in phaseSpace ε N, ∑' s : ↥(contactTimes ε i j z ∩ Ioc 0 t),
        g (s, incomingState ε s z)
      = ∫⁻ p, g' p ∂collisionEvents ε i j := by
    rw [lintegral_collisionEvents ε i j hg'm]
    refine lintegral_congr fun z => ?_
    have e : contactTimes ε i j z ∩ Ioc 0 t = (contactTimes ε i j z ∩ Ioi 0) ∩ Iic t := by
      rw [inter_assoc, Ioi_inter_Iic]
    rw [tsum_congr_set_coe (fun s => g (s, incomingState ε s z)) e,
      tsum_subtype (contactTimes ε i j z ∩ Ioi 0 ∩ Iic t)
        (fun s => g (s, incomingState ε s z)),
      tsum_subtype (contactTimes ε i j z ∩ Ioi 0) (fun s => g' (s, incomingState ε s z))]
    refine tsum_congr fun s => ?_
    classical
    simp only [hg', indicator_apply, mem_inter_iff, mem_prod, mem_Ioc, mem_Ioi, mem_Iic,
      mem_univ, and_true]
    by_cases h1 : s ∈ contactTimes ε i j z <;> by_cases h2 : 0 < s <;>
      by_cases h3 : s ≤ t <;> simp [h1, h2, h3]
  rw [h1, collisionEvents_eq_prod hε hij, lintegral_prod _ hg'm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_indicator (measurableSet_Ioi (a := (0 : ℝ)))]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioc 0 t
  · rw [indicator_of_mem hs, indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs.1)]
    refine lintegral_congr fun y => ?_
    exact indicator_of_mem (show (s, y) ∈ Ioc (0 : ℝ) t ×ˢ univ from ⟨hs, mem_univ _⟩) g
  rw [indicator_of_notMem hs]
  have h0 : ∀ y : State N, g' (s, y) = 0 := fun y =>
    indicator_of_notMem (show (s, y) ∉ Ioc (0 : ℝ) t ×ˢ (univ : Set (State N)) from fun h => hs h.1) g
  by_cases h : s ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem h]
    simp only [h0, lintegral_zero]
  · rw [indicator_of_notMem h]

/-- **The sum over the collisions with a density** `f₀` of the initial state: the integrand on the
boundary is multiplied with `f₀` at the initial state of the motion through the configuration. -/
theorem lintegral_mul_sum_collisions (hε : 0 < ε) (hij : i ≠ j) {g : ℝ × State N → ℝ≥0∞}
    (hg : Measurable g) {f₀ : State N → ℝ≥0∞} (hf : Measurable f₀) (t : ℝ) :
    ∫⁻ z in phaseSpace ε N, f₀ z * ∑' s : ↥(contactTimes ε i j z ∩ Ioc 0 t),
        g (s, incomingState ε s z)
      = ∫⁻ s in Ioc 0 t, ∫⁻ y, g (s, y) * f₀ (backState ε s y) ∂contactMeasure ε i j := by
  have hm : Measurable fun p : ℝ × State N => g p * f₀ (backState ε p.1 p.2) :=
    hg.mul (hf.comp (measurable_backState ε))
  rw [← lintegral_sum_collisions hε hij hm t]
  refine lintegral_congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
  refine (ae_mem_regularSet (N := N) hε).mono fun z h hD => ?_
  simp only [backState_incomingState (h hD), ENNReal.tsum_mul_right]
  rw [mul_comm]

end PhysicsMath.StatisticalMechanics.HardSpheres
