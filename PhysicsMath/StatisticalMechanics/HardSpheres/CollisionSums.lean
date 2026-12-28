module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Marginal
public import PhysicsMath.StatisticalMechanics.HardSpheres.CollisionRate

/-!
# Sums over collisions

Two consequences of Santaló's formula. First, two pairs of spheres do not collide at the same
time, except for a null set of initial states: every collision is that of exactly one pair, and
changes the velocities of that pair by `collide`. Second, the formula for signed functions: the
mean of the sum over the collisions of a pair is an integral over the times and the configurations
in contact, where the density of the initial state is evaluated at `backState`.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `collidePair ε i j y`: the state after the collision of the spheres `i` and `j`

## Main results
- `ae_contact_only`: almost surely only one pair touches at a time
- `trajectory_eq_collidePair`: the change of the state at a collision
- `integral_sum_collisions`: Santaló's formula for signed functions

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

variable {N : ℕ} {ε t s : ℝ} {i j a b c : Fin N} {z y : State N}

/-! ## One pair at a time -/

/-- A sphere in the space has no volume. -/
private theorem volume_sphere_eq_zero (hε : 0 < ε) (w : Space3) :
    volume {y : Space3 | radiusSq (y - w) = ε ^ 2} = 0 := by
  have h : volume (shell ε 0) = 0 := by
    have h := volume_shell_le hε le_rfl zero_le_one
    rw [ENNReal.ofReal_zero, mul_zero] at h
    exact le_antisymm h zero_le
  have e : {y : Space3 | radiusSq (y - w) = ε ^ 2} = (fun y => y + -w) ⁻¹' shell ε 0 := by
    ext y
    simp only [shell, mem_ofPred_eq, mem_preimage, ← sub_eq_add_neg, add_zero]
    exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
  rw [e, measure_preimage_add_right, h]

/-- The states in which a pair other than `i`, `j` touches. -/
private def otherContact (ε : ℝ) (i j : Fin N) : Set (State N) :=
  {y | ∃ a b : Fin N, ¬(a = i ∧ b = j ∨ a = j ∧ b = i) ∧ InContact ε (fun k => (y k).1) a b}

private theorem measurableSet_inContact (ε : ℝ) (a b : Fin N) :
    MeasurableSet {y : State N | InContact ε (fun k => (y k).1) a b} := by
  have h : Measurable fun y : State N => radiusSq ((y a).1 - (y b).1) :=
    continuous_radiusSq.measurable.comp ((measurable_fst.comp (measurable_pi_apply a)).sub
      (measurable_fst.comp (measurable_pi_apply b)))
  exact (MeasurableSet.const (a ≠ b)).inter (measurableSet_eq_fun h measurable_const)

private theorem measurableSet_otherContact (ε : ℝ) (i j : Fin N) :
    MeasurableSet (otherContact ε i j) := by
  simp only [otherContact, ofPred_exists]
  exact .iUnion fun a => .iUnion fun b =>
    (MeasurableSet.const _).inter (measurableSet_inContact ε a b)

/-- With the sphere `i` at distance `ε n` from `j`, another given pair touches only for a null
set of states of the other spheres. -/
private theorem volume_contactState_inContact (hε : 0 < ε) (hij : j ≠ i)
    (hci : c ≠ i) (hcj : c ≠ j) (hcb : c ≠ b) (u n : Space3) :
    volume {q : Others i |
      radiusSq ((contactState ε i j hij q u n c).1 - (contactState ε i j hij q u n b).1)
        = ε ^ 2} = 0 := by
  set S : Set (Others i) := {q |
    radiusSq ((contactState ε i j hij q u n c).1 - (contactState ε i j hij q u n b).1)
      = ε ^ 2} with hS
  have hSm : MeasurableSet S := by
    have hc : ∀ k, Measurable fun q : Others i => (contactState ε i j hij q u n k).1 := by
      intro k
      refine measurable_fst.comp ((measurable_pi_apply k).comp ?_)
      exact (measurable_contactState ε i j hij).comp
        (Measurable.prodMk (β := Others i × Space3) (measurable_id.prodMk measurable_const)
          measurable_const)
    exact measurableSet_eq_fun (continuous_radiusSq.measurable.comp ((hc c).sub (hc b)))
      measurable_const
  set c' : {k : Fin N // k ≠ i} := ⟨c, hci⟩ with hc'
  have h0 : ∫⁻ q : Others i, S.indicator 1 q = ∫⁻ _ : Others i, 0 := by
    rw [volume_pi]
    refine lintegral_eq_of_lmarginal_eq {c'} (measurable_one.indicator hSm) measurable_const ?_
    funext q
    rw [lmarginal_singleton, lmarginal_singleton, lintegral_zero]
    set w : Space3 := (contactState ε i j hij q u n b).1 with hw
    have hnull : volume {p : Particle | radiusSq (p.1 - w) = ε ^ 2} = 0 := by
      have e : {p : Particle | radiusSq (p.1 - w) = ε ^ 2}
          = {y : Space3 | radiusSq (y - w) = ε ^ 2} ×ˢ univ := by
        ext p
        simp
      rw [e, Measure.volume_eq_prod, Measure.prod_prod, volume_sphere_eq_zero hε, zero_mul]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    refine (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun p hp => ?_
    refine indicator_of_notMem (fun h => hp ?_) _
    have e1 : contactState ε i j hij (Function.update q c' p) u n c = p := by
      rw [contactState, joinState_of_ne _ _ hci, ← hc', Function.update_self]
    have e2 : (contactState ε i j hij (Function.update q c' p) u n b).1 = w := by
      have hj : (⟨j, hij⟩ : {k : Fin N // k ≠ i}) ≠ c' := fun h => hcj (congrArg Subtype.val h).symm
      by_cases hbi : b = i
      · subst hbi
        simp only [hw, contactState, joinState_self, Function.update_of_ne hj]
      · have hb : (⟨b, hbi⟩ : {k : Fin N // k ≠ i}) ≠ c' := fun h =>
          hcb (congrArg Subtype.val h).symm
        simp only [hw, contactState, joinState_of_ne _ _ hbi, Function.update_of_ne hb]
    have h' : radiusSq ((contactState ε i j hij (Function.update q c' p) u n c).1
        - (contactState ε i j hij (Function.update q c' p) u n b).1) = ε ^ 2 := h
    rwa [e1, e2] at h'
  rw [lintegral_indicator_one hSm, lintegral_zero] at h0
  exact h0

/-- The flux does not see a contact of another pair. -/
private theorem contactMeasureAll_otherContact (hε : 0 < ε) (i j : Fin N) :
    contactMeasureAll ε i j (otherContact ε i j) = 0 := by
  by_cases hij : j ≠ i
  swap
  · rw [contactMeasureAll, dite_eq_right_of_eq_false (eq_false hij)]
    rfl
  have key : ∀ a b : Fin N, ¬(a = i ∧ b = j ∨ a = j ∧ b = i) →
      contactMeasureAll ε i j {y | InContact ε (fun k => (y k).1) a b} = 0 := by
    intro a b hne
    by_cases hab : a = b
    · have e : {y : State N | InContact ε (fun k => (y k).1) a b} = ∅ :=
        eq_empty_of_forall_notMem fun y hy => hy.1 hab
      rw [e, measure_empty]
    -- one of the two spheres is neither `i` nor `j`
    obtain ⟨c, d, hci, hcj, hcd, hsub⟩ : ∃ c d : Fin N, c ≠ i ∧ c ≠ j ∧ c ≠ d ∧
        ∀ y : State N, InContact ε (fun k => (y k).1) a b →
          radiusSq ((y c).1 - (y d).1) = ε ^ 2 := by
      have hsym : ∀ y : State N, InContact ε (fun k => (y k).1) a b →
          radiusSq ((y b).1 - (y a).1) = ε ^ 2 := fun y hy => by
        rw [← neg_sub, radiusSq_eq_dotProduct_self, neg_dotProduct_neg,
          ← radiusSq_eq_dotProduct_self]
        exact hy.2
      by_cases ha : a ≠ i ∧ a ≠ j
      · exact ⟨a, b, ha.1, ha.2, hab, fun y hy => hy.2⟩
      have hb : b ≠ i ∧ b ≠ j := by
        rw [not_and_or, not_not, not_not] at ha
        rw [not_or, not_and, not_and] at hne
        rcases ha with rfl | rfl
        · exact ⟨Ne.symm hab, hne.1 rfl⟩
        · exact ⟨hne.2 rfl, Ne.symm hab⟩
      exact ⟨b, a, hb.1, hb.2, Ne.symm hab, hsym⟩
    have hm : MeasurableSet {y : State N | radiusSq ((y c).1 - (y d).1) = ε ^ 2} := by
      refine measurableSet_eq_fun (continuous_radiusSq.measurable.comp ?_) measurable_const
      exact (measurable_fst.comp (measurable_pi_apply c)).sub
        (measurable_fst.comp (measurable_pi_apply d))
    refine measure_mono_null (t := {y : State N | radiusSq ((y c).1 - (y d).1) = ε ^ 2}) hsub ?_
    rw [← lintegral_indicator_one hm,
      lintegral_contactMeasureAll hij (measurable_one.indicator hm), paramMeasure]
    have hF : Measurable fun p : ContactParam i => contactWeight ε i j hij p
        * {y : State N | radiusSq ((y c).1 - (y d).1) = ε ^ 2}.indicator 1
          (contactState ε i j hij p.1.1 p.1.2 p.2) :=
      (measurable_contactWeight ε i j hij).mul
        ((measurable_one.indicator hm).comp (measurable_contactState ε i j hij))
    have hsf : SFinite ((volume : Measure (Others i)).prod (volume : Measure Space3)) := by
      apply Measure.prod.instSFinite
    rw [lintegral_prod_symm _ hF.aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun n => ?_)
    have hF' : Measurable fun p : Others i × Space3 => contactWeight ε i j hij (p, n)
        * {y : State N | radiusSq ((y c).1 - (y d).1) = ε ^ 2}.indicator 1
          (contactState ε i j hij p.1 p.2 n) :=
      hF.comp measurable_prodMk_right
    dsimp only
    rw [Pi.zero_apply, lintegral_prod_symm _ hF'.aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun u => ?_)
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    refine (measure_eq_zero_iff_ae_notMem.1
      (volume_contactState_inContact hε hij hci hcj hcd u n)).mono fun q hq => ?_
    have h0 : {y : State N | radiusSq ((y c).1 - (y d).1) = ε ^ 2}.indicator (1 : State N → ℝ≥0∞)
        (contactState ε i j hij q u n) = 0 :=
      indicator_of_notMem (show contactState ε i j hij q u n
        ∉ {y : State N | radiusSq ((y c).1 - (y d).1) = ε ^ 2} from hq) _
    change _ * _ = 0
    rw [h0, mul_zero]
  have e : otherContact ε i j ⊆ ⋃ a, ⋃ b, ⋃ (_ : ¬(a = i ∧ b = j ∨ a = j ∧ b = i)),
      {y | InContact ε (fun k => (y k).1) a b} := by
    rintro y ⟨a, b, h1, h2⟩
    simp only [mem_iUnion]
    exact ⟨a, b, h1, h2⟩
  exact measure_mono_null e (measure_iUnion_null fun a => measure_iUnion_null fun b =>
    measure_iUnion_null fun h => key a b h)

/-- The positions of an incoming state are those at that time. -/
theorem incomingState_fst (hz : z ∈ regularSet ε N) (s : ℝ) (k : Fin N) :
    (incomingState ε s z k).1 = (trajectory ε s z k).1 := by
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
  obtain ⟨u, hu⟩ := hf.motion.exists_incoming s
  rw [incomingState_eq hz hf hu, trajectory_eq hz hf]
  rfl

/-- **Only one pair touches at a time**, for almost every initial state. -/
theorem ae_contact_only (hε : 0 < ε) :
    ∀ᵐ z : State N, z ∈ regularSet ε N → ∀ i j : Fin N, ∀ s ∈ contactTimes ε i j z ∩ Ioi 0,
      ∀ a b : Fin N, InContact ε (fun k => (trajectory ε s z k).1) a b →
        a = i ∧ b = j ∨ a = j ∧ b = i := by
  have key : ∀ i j : Fin N, i ≠ j → ∀ n : ℕ, ∀ᵐ z : State N, z ∈ phaseSpace ε N →
      ∑' s : ↥(contactTimes ε i j z ∩ Ioc 0 (n : ℝ)),
        (otherContact ε i j).indicator (1 : State N → ℝ≥0∞) (incomingState ε s z) = 0 := by
    intro i j hij n
    have hg : Measurable fun p : ℝ × State N =>
        (otherContact ε i j).indicator (1 : State N → ℝ≥0∞) p.2 :=
      (measurable_one.indicator (measurableSet_otherContact ε i j)).comp measurable_snd
    have h := lintegral_sum_collisions hε hij hg n
    have h0 : ∫⁻ y, (otherContact ε i j).indicator 1 y ∂contactMeasure ε i j = 0 := by
      rw [lintegral_indicator_one (measurableSet_otherContact ε i j)]
      exact le_antisymm ((Measure.restrict_le_self _).trans
        (contactMeasureAll_otherContact hε i j).le) zero_le
    simp only [h0, lintegral_zero] at h
    rw [← ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    refine (lintegral_eq_zero_iff ?_).1 h
    refine measurable_tsum_contactTimes ε i j (F := fun p : State N × ℝ =>
      (otherContact ε i j).indicator 1 (incomingState ε p.2 p.1)) ?_ 0 n
    exact (measurable_one.indicator (measurableSet_otherContact ε i j)).comp
      (Measurable.comp (g := fun p : ℝ × State N => incomingState ε p.1 p.2)
        (f := fun p : State N × ℝ => (p.2, p.1)) (measurable_incomingState ε)
        (measurable_snd.prodMk measurable_fst))
  have h : ∀ᵐ z : State N, ∀ i j : Fin N, i ≠ j → ∀ n : ℕ, z ∈ phaseSpace ε N →
      ∑' s : ↥(contactTimes ε i j z ∩ Ioc 0 (n : ℝ)),
        (otherContact ε i j).indicator (1 : State N → ℝ≥0∞) (incomingState ε s z) = 0 := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun z h => absurd hij h
    exact (ae_all_iff.2 fun n => key i j hij n).mono fun z h _ => h
  refine h.mono fun z hz hreg i j s hs a b hab => ?_
  have hij : i ≠ j := hs.1.2.1
  obtain ⟨n, hn⟩ := exists_nat_ge s
  have h0 := tsum_eq_zero_iff.1 (hz i j hij n (regularSet_subset_phaseSpace hreg))
    ⟨s, hs.1, hs.2, hn⟩
  by_contra hno
  have hmem : incomingState ε s z ∈ otherContact ε i j := by
    refine ⟨a, b, hno, hab.1, ?_⟩
    simp only [incomingState_fst hreg]
    exact hab.2
  rw [indicator_of_mem hmem] at h0
  exact one_ne_zero h0

/-! ## The change at a collision -/

/-- The state after the collision of the spheres `i` and `j` of the state `y`. -/
noncomputable def collidePair (ε : ℝ) (i j : Fin N) (y : State N) : State N := fun k =>
  ((y k).1, if k = i then (collide (ε⁻¹ • ((y i).1 - (y j).1)) (y i).2 (y j).2).1
    else if k = j then (collide (ε⁻¹ • ((y i).1 - (y j).1)) (y i).2 (y j).2).2 else (y k).2)

theorem measurable_collidePair (ε : ℝ) (i j : Fin N) : Measurable (collidePair (N := N) ε i j) := by
  have hc : Continuous (collidePair (N := N) ε i j) := by
    refine continuous_pi fun k => ?_
    have hp : ∀ k, Continuous fun y : State N => (y k).1 := fun k =>
      continuous_fst.comp (continuous_apply k)
    have hv : ∀ k, Continuous fun y : State N => (y k).2 := fun k =>
      continuous_snd.comp (continuous_apply k)
    have hn : Continuous fun y : State N => ε⁻¹ • ((y i).1 - (y j).1) :=
      ((hp i).sub (hp j)).const_smul ε⁻¹
    have hd : Continuous fun y : State N =>
        ((y i).2 - (y j).2) ⬝ᵥ (ε⁻¹ • ((y i).1 - (y j).1)) :=
      ((hv i).sub (hv j)).dotProduct hn
    refine (hp k).prodMk ?_
    unfold collide
    split
    · exact (hv i).sub (hd.smul hn)
    split
    · exact (hv j).add (hd.smul hn)
    · exact hv k
  exact hc.measurable

/-- **The change at a collision**: when only `i` and `j` touch, the state after the collision is
`collidePair` of the incoming state. -/
theorem trajectory_eq_collidePair (hε : 0 < ε) (hz : z ∈ regularSet ε N)
    (hc : t ∈ contactTimes ε i j z)
    (honly : ∀ a b : Fin N, InContact ε (fun k => (trajectory ε t z k).1) a b →
      a = i ∧ b = j ∨ a = j ∧ b = i) :
    trajectory ε t z = collidePair ε i j (incomingState ε t z) := by
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
  obtain ⟨u, hu⟩ := hf.motion.exists_incoming t
  have hx : (fun k => (trajectory ε t z k).1) = x t := by
    rw [trajectory_eq hz hf]
    rfl
  rw [hx] at honly
  have hb : HasBinaryContacts ε (x t) := hf.binary t
  have hij : InContact ε (x t) i j := (mem_contactTimes_iff hz hf).1 hc
  have hji : InContact ε (x t) j i := by
    refine ⟨hij.1.symm, ?_⟩
    rw [← neg_sub, radiusSq_eq_dotProduct_self, neg_dotProduct_neg, ← radiusSq_eq_dotProduct_self]
    exact hij.2
  have hv := hf.motion.velocity_eq_afterCollisions hε hu hb
  rw [trajectory_eq hz hf, incomingState_eq hz hf hu]
  funext k
  refine Prod.ext rfl ?_
  simp only [stateOf, collidePair, hv]
  unfold afterCollisions
  by_cases hki : k = i
  · subst hki
    rw [ite_eq_left (show ∃ l, InContact ε (x t) k l from ⟨j, hij⟩), ite_eq_left rfl,
      hb.partner_eq hij]
  rw [ite_eq_right hki]
  by_cases hkj : k = j
  · subst hkj
    rw [ite_eq_left (show ∃ l, InContact ε (x t) k l from ⟨i, hji⟩), ite_eq_left rfl,
      hb.partner_eq hji]
    have e : ε⁻¹ • (x t k - x t i) = -(ε⁻¹ • (x t i - x t k)) := by
      rw [← smul_neg, neg_sub]
    rw [e]
    simp only [collide, dotProduct_neg, smul_neg, neg_smul, neg_neg]
    have e2 : (u k - u i) ⬝ᵥ (ε⁻¹ • (x t i - x t k))
        = -((u i - u k) ⬝ᵥ (ε⁻¹ • (x t i - x t k))) := by
      rw [← neg_dotProduct, neg_sub]
    rw [e2, neg_smul, sub_neg_eq_add]
  · rw [ite_eq_right hkj, ite_eq_right]
    rintro ⟨l, hl⟩
    rcases honly k l hl with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hki h, hkj h]

/-! ## Santaló's formula for signed functions -/

/-- The sum of `g` over the collisions of `i` and `j` during `(0, t]`, at the time and the incoming
state of each. -/
noncomputable def collisionSum (ε t : ℝ) (i j : Fin N) (g : ℝ × State N → ℝ) (z : State N) : ℝ :=
  ∑ s ∈ (finite_contactTimes ε i j z 0 t).toFinset, g (s, incomingState ε s z)

private theorem ofReal_collisionSum {g : ℝ × State N → ℝ} (hg : ∀ p, 0 ≤ g p) (z : State N) :
    ENNReal.ofReal (collisionSum ε t i j g z)
      = ∑' s : ↥(contactTimes ε i j z ∩ Ioc 0 t), ENNReal.ofReal (g (s, incomingState ε s z)) := by
  rw [collisionSum, ENNReal.ofReal_sum_of_nonneg fun _ _ => hg _,
    ← Finset.tsum_subtype (finite_contactTimes ε i j z 0 t).toFinset
      (fun s => ENNReal.ofReal (g (s, incomingState ε s z)))]
  exact tsum_congr_set_coe (fun s => ENNReal.ofReal (g (s, incomingState ε s z)))
    (finite_contactTimes ε i j z 0 t).coe_toFinset

private theorem measurable_collisionSum {g : ℝ × State N → ℝ} (hg : Measurable g)
    (h0 : ∀ p, 0 ≤ g p) : Measurable (collisionSum ε t i j g) := by
  have e : collisionSum ε t i j g = fun z => (∑' s : ↥(contactTimes ε i j z ∩ Ioc 0 t),
      ENNReal.ofReal (g (s, incomingState ε s z))).toReal := by
    funext z
    rw [← ofReal_collisionSum h0, ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun _ _ => h0 _
  rw [e]
  refine (measurable_tsum_contactTimes ε i j (F := fun p : State N × ℝ =>
    ENNReal.ofReal (g (p.2, incomingState ε p.2 p.1))) ?_ 0 t).ennreal_toReal
  exact (hg.comp (measurable_snd.prodMk
    (Measurable.comp (g := fun p : ℝ × State N => incomingState ε p.1 p.2)
      (f := fun p : State N × ℝ => (p.2, p.1)) (measurable_incomingState ε)
      (measurable_snd.prodMk measurable_fst)))).ennreal_ofReal

private theorem integral_sum_collisions_of_nonneg (hε : 0 < ε) (hij : i ≠ j)
    {g : ℝ × State N → ℝ} (hg : Measurable g) (h0 : ∀ p, 0 ≤ g p)
    (hint : Integrable g ((volume.restrict (Ioc 0 t)).prod (contactMeasure ε i j))) :
    IntegrableOn (collisionSum ε t i j g) (phaseSpace ε N)
      ∧ ∫ z in phaseSpace ε N, collisionSum ε t i j g z
        = ∫ p, g p ∂(volume.restrict (Ioc 0 t)).prod (contactMeasure ε i j) := by
  have hm := measurable_collisionSum (ε := ε) (t := t) (i := i) (j := j) hg h0
  have h0' : ∀ z : State N, 0 ≤ collisionSum ε t i j g z := fun z =>
    Finset.sum_nonneg fun _ _ => h0 _
  have key : ∫⁻ z in phaseSpace ε N, ENNReal.ofReal (collisionSum ε t i j g z)
      = ∫⁻ p, ENNReal.ofReal (g p) ∂(volume.restrict (Ioc 0 t)).prod (contactMeasure ε i j) := by
    simp only [ofReal_collisionSum h0]
    rw [lintegral_prod _ hg.ennreal_ofReal.aemeasurable]
    exact lintegral_sum_collisions hε hij hg.ennreal_ofReal t
  have hfin : ∫⁻ p, ENNReal.ofReal (g p)
      ∂(volume.restrict (Ioc 0 t)).prod (contactMeasure ε i j) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).1 hint.hasFiniteIntegral).ne
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0'), key]
    exact hfin.lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0') hm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hg.aestronglyMeasurable, key]

/-- **Santaló's formula** for signed functions: the mean over the phase space of the sum over the
collisions is the integral over the times and the configurations in contact. -/
theorem integral_sum_collisions (hε : 0 < ε) (hij : i ≠ j) {g : ℝ × State N → ℝ}
    (hg : Measurable g)
    (hint : Integrable g ((volume.restrict (Ioc 0 t)).prod (contactMeasure ε i j))) :
    IntegrableOn (collisionSum ε t i j g) (phaseSpace ε N)
      ∧ ∫ z in phaseSpace ε N, collisionSum ε t i j g z
        = ∫ p, g p ∂(volume.restrict (Ioc 0 t)).prod (contactMeasure ε i j) := by
  set gp : ℝ × State N → ℝ := fun p => max (g p) 0 with hgp
  set gm : ℝ × State N → ℝ := fun p => max (-g p) 0 with hgm
  have h1 := integral_sum_collisions_of_nonneg (t := t) hε hij (g := gp)
    (hg.max measurable_const) (fun _ => le_max_right _ _) hint.pos_part
  have h2 := integral_sum_collisions_of_nonneg (t := t) hε hij (g := gm)
    (hg.neg.max measurable_const) (fun _ => le_max_right _ _) hint.neg_part
  have e : ∀ p, g p = gp p - gm p := fun p => by
    simp only [hgp, hgm]
    rw [max_zero_sub_max_neg_zero_eq_self]
  have es : collisionSum ε t i j g
      = fun z => collisionSum ε t i j gp z - collisionSum ε t i j gm z := by
    funext z
    rw [collisionSum, collisionSum, collisionSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => e _
  refine ⟨es ▸ h1.1.sub h2.1, ?_⟩
  rw [es, integral_sub h1.1 h2.1, h1.2, h2.2,
    ← integral_sub (μ := (volume.restrict (Ioc 0 t)).prod (contactMeasure ε i j))
      hint.pos_part hint.neg_part]
  exact integral_congr_ae (Eventually.of_forall fun p => (e p).symm)

end PhysicsMath.StatisticalMechanics.HardSpheres
