module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import PhysicsMath.StatisticalMechanics.HardSpheres.Collisions
public import PhysicsMath.StatisticalMechanics.HardSpheres.ContactMeasure

/-!
# States with two pairs of spheres close to contact

A time step in which two pairs of spheres collide is rare: the states in which two pairs are within
a distance of the order of the time step `h` from contact have a volume of the order of `h²`. This
is what makes the collisions of different pairs independent in the computation of the rate of
collisions (`CollisionRate.lean`). No physical assumption is used beyond the description of the
states.

## Main definitions
- `twoShells ε L h`: two different pairs are close to contact

## Main results
- `exists_volume_twoShells_le`: their volume is at most a constant times `h²`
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

end PhysicsMath.StatisticalMechanics.HardSpheres
