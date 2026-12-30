module

public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.StatisticalMechanics.HardSpheres.Followable
public import PhysicsMath.StatisticalMechanics.HardSpheres.ShortTime

/-!
# Alexander's theorem

For Lebesgue-almost every initial state the motion of `N` hard spheres is defined for all times,
it is unique, all its collisions are between two spheres, and there are finitely many of them in
every bounded time interval. The motion is not defined for all states: three spheres can meet at
once, and the postulates then do not determine what happens.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `IsGlobalMotion`, `IsEternalMotion` (from `Followable.lean`)
- `reversed z`: the state with the velocities reversed

## Main results
- `ae_exists_followable` (`Followable.lean`): almost every state can be followed by short steps
- `ae_exists_isGlobalMotion`: **Alexander's theorem** for `t ≥ 0`
- `ae_exists_isEternalMotion`: the same for all `t ∈ ℝ`

## References
- R. K. Alexander, *Time evolution for infinitely many hard spheres*, Commun. Math. Phys. **49**
  (1976) 217
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N n m : ℕ} {ε T t : ℝ} {z : State N} {x v x' v' : ℝ → Fin N → Space3}

/-! ## Motions for all times -/

/-- A state that can be followed for every time has a motion for all `t ≥ 0`, with contacts
between two spheres only and finitely many times of contact in bounded intervals. -/
theorem exists_isGlobalMotion (hε : 0 < ε) (hz : z ∈ separated ε N)
    (h : ∀ n : ℕ, ∃ m, z ∈ followable ε (n + 1) m) :
    ∃ x v : ℝ → Fin N → Space3, IsGlobalMotion ε x v ∧ (∀ i, (x 0 i, v 0 i) = z i)
      ∧ (∀ t, 0 ≤ t → HasBinaryContacts ε (x t))
      ∧ ∀ T, {t ∈ Icc (0 : ℝ) T | ∃ i j, InContact ε (x t) i j}.Finite := by
  have hex : ∀ n : ℕ, ∃ x v : ℝ → Fin N → Space3, IsHardSphereMotion ε (n + 1) x v
      ∧ (∀ i, (x 0 i, v 0 i) = z i)
      ∧ (∀ t ∈ Icc (0 : ℝ) (n + 1), HasBinaryContacts ε (x t))
      ∧ {t ∈ Icc (0 : ℝ) (n + 1) | ∃ i j, InContact ε (x t) i j}.Finite := by
    intro n
    obtain ⟨m, hm⟩ := h n
    obtain ⟨x, v, h1, h2, -, -, h3, h4⟩ :=
      exists_motion_of_followable hε n.cast_add_one_pos hz hm
    exact ⟨x, v, h1, h2, h3, h4⟩
  choose X V hmot h0 hbin hfin using hex
  -- the motions for longer times extend those for shorter times
  have hagree : ∀ a b : ℕ, a ≤ b → ∀ t ∈ Icc (0 : ℝ) (a + 1),
      X b t = X a t ∧ V b t = V a t := by
    intro a b hab t ht
    have hab' : (a : ℝ) + 1 ≤ b + 1 := by exact_mod_cast Nat.succ_le_succ hab
    have hb : IsHardSphereMotion ε (a + 1) (X b) (V b) := by
      have := (hmot b).shift (s := 0) (S := a + 1) le_rfl (by rwa [zero_add])
      simpa only [zero_add] using this
    refine (hmot a).unique hb hε (hbin a) (funext fun i => ?_) (funext fun i => ?_) ht
    · exact congrArg Prod.fst ((h0 b i).trans (h0 a i).symm)
    · exact congrArg Prod.snd ((h0 b i).trans (h0 a i).symm)
  set x : ℝ → Fin N → Space3 := fun t => X ⌈t⌉₊ t with hx
  set v : ℝ → Fin N → Space3 := fun t => V ⌈t⌉₊ t with hv
  have heq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n + 1), x t = X n t ∧ v t = V n t := by
    intro n t ht
    have hc : t ∈ Icc (0 : ℝ) (⌈t⌉₊ + 1) :=
      ⟨ht.1, (Nat.le_ceil t).trans (le_add_of_nonneg_right zero_le_one)⟩
    rcases le_total n ⌈t⌉₊ with h | h
    · exact hagree n _ h t ht
    · have := hagree _ n h t hc
      exact ⟨this.1.symm, this.2.symm⟩
  have hsub : ∀ T : ℝ, Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) (⌈T⌉₊ + 1) := fun T =>
    Icc_subset_Icc_right ((Nat.le_ceil T).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨x, v, fun T => ?_, fun i => ?_, fun t ht => ?_, fun T => ?_⟩
  · have hT : T ≤ (⌈T⌉₊ : ℝ) + 1 :=
      (Nat.le_ceil T).trans (le_add_of_nonneg_right zero_le_one)
    have h1 : IsHardSphereMotion ε T (X ⌈T⌉₊) (V ⌈T⌉₊) := by
      have := (hmot ⌈T⌉₊).shift (s := 0) (S := T) le_rfl (by rwa [zero_add])
      simpa only [zero_add] using this
    exact h1.congr (fun t ht => (heq _ t (hsub T ht)).1) (fun t ht => (heq _ t (hsub T ht)).2)
  · have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) ((0 : ℕ) + 1) := by simp
    rw [(heq 0 0 h00).1, (heq 0 0 h00).2]
    exact h0 0 i
  · have h' : t ∈ Icc (0 : ℝ) (⌈t⌉₊ + 1) := hsub t ⟨ht, le_rfl⟩
    exact hbin _ t h'
  · refine (hfin ⌈T⌉₊).subset fun t ht => ?_
    have h' := hsub T ht.1
    refine ⟨h', ?_⟩
    rw [← (heq _ t h').1]
    exact ht.2

/-- A motion with contacts between two spheres only is the only motion for all `t ≥ 0` with its
initial state. -/
theorem IsGlobalMotion.unique (h : IsGlobalMotion ε x v) (h' : IsGlobalMotion ε x' v')
    (hε : 0 < ε) (hb : ∀ t, 0 ≤ t → HasBinaryContacts ε (x t)) (hx : x' 0 = x 0)
    (hv : v' 0 = v 0) (ht : 0 ≤ t) : x' t = x t ∧ v' t = v t :=
  (h t).unique (h' t) hε (fun s hs => hb s hs.1) hx hv ⟨ht, le_rfl⟩

/-- **Alexander's theorem**, for times `t ≥ 0`: for almost every state without overlap there is
exactly one motion of the hard spheres starting in it, all its contacts are between two spheres,
and there are finitely many times of contact in every bounded interval. -/
theorem ae_exists_isGlobalMotion (hε : 0 < ε) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N →
      ∃ x v : ℝ → Fin N → Space3, IsGlobalMotion ε x v ∧ (∀ i, (x 0 i, v 0 i) = z i)
        ∧ (∀ t, 0 ≤ t → HasBinaryContacts ε (x t))
        ∧ (∀ T, {t ∈ Icc (0 : ℝ) T | ∃ i j, InContact ε (x t) i j}.Finite)
        ∧ ∀ x' v' : ℝ → Fin N → Space3, IsGlobalMotion ε x' v' → (∀ i, (x' 0 i, v' 0 i) = z i) →
          ∀ t, 0 ≤ t → x' t = x t ∧ v' t = v t := by
  have h1 : ∀ᵐ z : State N, z ∉ phaseSpace ε N \ separated ε N :=
    measure_eq_zero_iff_ae_notMem.1 (volume_phaseSpace_diff_separated hε)
  filter_upwards [h1, ae_forall_followable (N := N) hε] with z hz hf hD
  have hsep : z ∈ separated ε N := by
    by_contra h
    exact hz ⟨hD, h⟩
  obtain ⟨x, v, hm, h0, hb, hfin⟩ := exists_isGlobalMotion hε hsep (hf hsep)
  refine ⟨x, v, hm, h0, hb, hfin, fun x' v' hm' h0' t ht => ?_⟩
  refine hm.unique hm' hε hb (funext fun i => ?_) (funext fun i => ?_) ht
  · exact congrArg Prod.fst ((h0' i).trans (h0 i).symm)
  · exact congrArg Prod.snd ((h0' i).trans (h0 i).symm)

/-! ## All times -/

/-- The state with the velocities reversed. -/
def reversed (z : State N) : State N := fun i => ((z i).1, -(z i).2)

@[simp]
theorem reversed_reversed (z : State N) : reversed (reversed z) = z := by
  funext i
  simp [reversed]

theorem reversed_mem_separated : reversed z ∈ separated ε N ↔ z ∈ separated ε N :=
  Iff.rfl

theorem reversed_mem_phaseSpace : reversed z ∈ phaseSpace ε N ↔ z ∈ phaseSpace ε N :=
  Iff.rfl

theorem measurePreserving_reversed :
    MeasurePreserving (reversed (N := N)) volume volume := by
  have h : MeasurePreserving (fun a : Particle => (a.1, -a.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  rw [volume_pi]
  exact measurePreserving_pi (fun _ => (volume : Measure Particle))
    (fun _ => (volume : Measure Particle)) fun _ => h

/-- Two motions for `t ≥ 0` from a state and from the reversed state give a motion for all
times. -/
theorem isEternalMotion_join {x₁ v₁ x₂ v₂ : ℝ → Fin N → Space3} (hz : z ∈ separated ε N)
    (h₁ : IsGlobalMotion ε x₁ v₁) (h01 : ∀ i, (x₁ 0 i, v₁ 0 i) = z i)
    (h₂ : IsGlobalMotion ε x₂ v₂) (h02 : ∀ i, (x₂ 0 i, v₂ 0 i) = reversed z i) :
    IsEternalMotion ε (fun t => if 0 ≤ t then x₁ t else x₂ (-t))
      (fun t => if 0 ≤ t then v₁ t else -incomingVelocity x₂ v₂ (-t)) := by
  set x : ℝ → Fin N → Space3 := fun t => if 0 ≤ t then x₁ t else x₂ (-t) with hx
  set v : ℝ → Fin N → Space3 := fun t => if 0 ≤ t then v₁ t else -incomingVelocity x₂ v₂ (-t)
    with hv
  have hx1 : ∀ i, x₁ 0 i = (z i).1 := fun i => congrArg Prod.fst (h01 i)
  have hv1 : ∀ i, v₁ 0 i = (z i).2 := fun i => congrArg Prod.snd (h01 i)
  have hx2 : ∀ i, x₂ 0 i = (z i).1 := fun i => congrArg Prod.fst (h02 i)
  have hv2 : ∀ i, v₂ 0 i = -(z i).2 := fun i => congrArg Prod.snd (h02 i)
  intro a T
  obtain ⟨p, hp⟩ := exists_nat_ge (-a)
  obtain ⟨q, hq⟩ := exists_nat_ge (a + T)
  have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
  have hq0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have hno : ∀ i j, ¬InContact ε (x₂ 0) i j := fun i j h => by
    refine (hz i j h.1).ne' ?_
    rw [← hx2, ← hx2]
    exact h.2
  have hr := (h₂ p).reverse (S := p) le_rfl (Or.inr hno)
  have hg := hr.glue (h₁ q) (funext fun i => by
      simp only [sub_self, hx2, hx1]) (funext fun i => by
      simp only [sub_self, incomingVelocity_zero, Pi.neg_apply, hv2, neg_neg, hv1])
  have hwin : IsHardSphereMotion ε (p + q) (fun t => x (-p + t)) (fun t => v (-p + t)) := by
    refine hg.congr (fun t _ => ?_) (fun t _ => ?_)
    all_goals
      rcases lt_trichotomy t p with h | rfl | h
    · have h' : ¬0 ≤ -(p : ℝ) + t := by linarith
      simp only [hx, ite_eq_right h', ite_eq_left h.le, neg_add_rev, neg_neg]
      congr 1
      ring
    · simp only [hx, neg_add_cancel, le_refl, ite_true, sub_self]
      funext i
      rw [hx1, hx2]
    · simp only [hx, ite_eq_right (not_le.2 h), neg_add_eq_sub]
      exact ite_eq_left (sub_nonneg.2 h.le)
    · have h' : ¬0 ≤ -(p : ℝ) + t := by linarith
      simp only [hv, ite_eq_right h', ite_eq_left h.le, neg_add_rev, neg_neg]
      congr 2
      ring
    · simp only [hv, neg_add_cancel, le_refl, ite_true, sub_self, incomingVelocity_zero]
      funext i
      rw [Pi.neg_apply, hv1, hv2, neg_neg]
    · simp only [hv, ite_eq_right (not_le.2 h), neg_add_eq_sub]
      exact ite_eq_left (sub_nonneg.2 h.le)
  have hs := hwin.shift (s := a + p) (S := T) (by linarith) (by linarith)
  have e : ∀ t : ℝ, -(p : ℝ) + (a + p + t) = a + t := fun t => by ring
  simpa only [e] using hs

/-- A motion for all times with contacts between two spheres only is the only one with its state
at the time `0`. -/
theorem IsEternalMotion.unique (h : IsEternalMotion ε x v) (h' : IsEternalMotion ε x' v')
    (hε : 0 < ε) (hb : ∀ t, HasBinaryContacts ε (x t)) (hsep : ∀ i j, ¬InContact ε (x 0) i j)
    (hx : x' 0 = x 0) (hv : v' 0 = v 0) : x' = x ∧ v' = v := by
  -- forwards
  have hfwd : ∀ t, 0 ≤ t → x' t = x t ∧ v' t = v t := fun t ht =>
    h.isGlobalMotion.unique h'.isGlobalMotion hε (fun s _ => hb s) hx hv ht
  -- backwards
  have hback : ∀ t, 0 < t → x' (-t) = x (-t) ∧ v' (-t) = v (-t) := by
    intro t ht
    obtain ⟨p, hp⟩ := exists_nat_ge t
    have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
    have hT : (p : ℝ) < p + 1 := lt_add_one _
    have e0 : ∀ s : ℝ, -((p : ℝ) + 1) + (p + 1 - s) = -s := fun s => by ring
    set y₁ := fun s => x (-((p : ℝ) + 1) + s) with hy₁
    set u₁ := fun s => v (-((p : ℝ) + 1) + s) with hu₁
    set y₂ := fun s => x' (-((p : ℝ) + 1) + s) with hy₂
    set u₂ := fun s => v' (-((p : ℝ) + 1) + s) with hu₂
    have h1 : IsHardSphereMotion ε (p + 1) y₁ u₁ := h _ _
    have h2 : IsHardSphereMotion ε (p + 1) y₂ u₂ := h' _ _
    have hr1 := h1.reverse (S := p) hT.le (Or.inl hT)
    have hr2 := h2.reverse (S := p) hT.le (Or.inl hT)
    have hp1 : (0 : ℝ) < p + 1 := hp0.trans_lt hT
    have hend : ∀ (y u : ℝ → Fin N → Space3), IsHardSphereMotion ε (p + 1) y u →
        y (p + 1) = x 0 → u (p + 1) = v 0 → incomingVelocity y u (p + 1) = v 0 := by
      intro y u hm hy hu
      have hmem : (p : ℝ) + 1 ∈ Ioc 0 ((p : ℝ) + 1) := ⟨hp1, le_rfl⟩
      obtain ⟨w, hw⟩ := hm.free_before _ hmem
      rw [incomingVelocity_eq hp1 hw, ← hu]
      refine funext fun i => (hm.velocity_of_no_contact _ hmem w hw i fun j => ?_).symm
      rw [hy]
      exact hsep i j
    have ey1 : y₁ (p + 1) = x 0 := by simp only [hy₁, neg_add_cancel]
    have eu1 : u₁ (p + 1) = v 0 := by simp only [hu₁, neg_add_cancel]
    have ey2 : y₂ (p + 1) = x 0 := by simp only [hy₂, neg_add_cancel, hx]
    have eu2 : u₂ (p + 1) = v 0 := by simp only [hu₂, neg_add_cancel, hv]
    have hrev : ∀ s ∈ Icc (0 : ℝ) p, y₂ (p + 1 - s) = y₁ (p + 1 - s)
        ∧ -incomingVelocity y₂ u₂ (p + 1 - s) = -incomingVelocity y₁ u₁ (p + 1 - s) := by
      intro s hs
      refine hr1.unique hr2 hε (fun r _ => ?_) ?_ ?_ hs
      · simp only [hy₁, e0]
        exact hb _
      · simp only [sub_zero, ey1, ey2]
      · simp only [sub_zero, hend y₁ u₁ h1 ey1 eu1, hend y₂ u₂ h2 ey2 (by rw [eu2])]
    have hin : ∀ s ∈ Icc (0 : ℝ) p,
        incomingVelocity y₂ u₂ (p + 1 - s) = incomingVelocity y₁ u₁ (p + 1 - s) :=
      fun s hs => neg_injective (hrev s hs).2
    refine ⟨?_, ?_⟩
    · have := (hrev t ⟨ht.le, hp⟩).1
      simpa only [hy₁, hy₂, e0] using this
    -- the velocities after `-t` are those with which the motion arrives just before
    have hmem : (p : ℝ) + 1 - t ∈ Ico 0 ((p : ℝ) + 1) :=
      ⟨by linarith, by linarith⟩
    have hlt : ∀ᶠ r in 𝓝[>] ((p : ℝ) + 1 - t), r ∈ Ioo ((p : ℝ) + 1 - t) (p + 1) :=
      Ioo_mem_nhdsGT (by linarith)
    obtain ⟨r, ⟨ha1, ha2⟩, hr⟩ := (((h1.eventually_incomingVelocity_after hmem).and
      (h2.eventually_incomingVelocity_after hmem)).and hlt).exists
    have hs : (p : ℝ) + 1 - r ∈ Icc (0 : ℝ) p := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h3 := hin _ hs
    rw [sub_sub_cancel] at h3
    have h4 : u₂ (p + 1 - t) = u₁ (p + 1 - t) := by rw [← ha1.1, ← ha2.1, h3]
    simpa only [hu₁, hu₂, e0] using h4
  have hall : ∀ t : ℝ, x' t = x t ∧ v' t = v t := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · exact hfwd t ht
    · simpa only [neg_neg] using hback (-t) (neg_pos.2 ht)
  exact ⟨funext fun t => (hall t).1, funext fun t => (hall t).2⟩

/-- A state from which and from whose reversal the spheres can be followed for every time has a
motion for all times. -/
theorem exists_isEternalMotion (hε : 0 < ε) (hz : z ∈ separated ε N)
    (h : ∀ n : ℕ, ∃ m, z ∈ followable ε (n + 1) m)
    (h' : ∀ n : ℕ, ∃ m, reversed z ∈ followable ε (n + 1) m) :
    ∃ x v : ℝ → Fin N → Space3, IsEternalMotion ε x v ∧ (∀ i, (x 0 i, v 0 i) = z i)
      ∧ (∀ t, HasBinaryContacts ε (x t))
      ∧ ∀ T, {t ∈ Icc (-T) T | ∃ i j, InContact ε (x t) i j}.Finite := by
  obtain ⟨x₁, v₁, h₁, h01, hb1, hf1⟩ := exists_isGlobalMotion hε hz h
  obtain ⟨x₂, v₂, h₂, h02, hb2, hf2⟩ :=
    exists_isGlobalMotion hε (reversed_mem_separated.2 hz) h'
  refine ⟨_, _, isEternalMotion_join hz h₁ h01 h₂ h02, fun i => ?_, fun t => ?_, fun T => ?_⟩
  · simp only [le_refl, ite_true]
    exact h01 i
  · by_cases ht : 0 ≤ t
    · simp only [ite_eq_left ht]
      exact hb1 t ht
    · simp only [ite_eq_right ht]
      exact hb2 _ (neg_nonneg.2 (not_le.1 ht).le)
  · refine ((hf1 T).union ((hf2 T).image fun t => -t)).subset fun t ht => ?_
    obtain ⟨ht, hc⟩ := ht
    by_cases h0 : 0 ≤ t
    · simp only [ite_eq_left h0] at hc
      exact Or.inl ⟨⟨h0, ht.2⟩, hc⟩
    · simp only [ite_eq_right h0] at hc
      have h1 := (not_le.1 h0).le
      exact Or.inr ⟨-t, ⟨⟨neg_nonneg.2 h1, neg_le.1 ht.1⟩, hc⟩, neg_neg t⟩

/-- **Alexander's theorem** for all times: for almost every state without overlap there is exactly
one motion of the hard spheres for `t ∈ ℝ` with that state at `t = 0`. -/
theorem ae_exists_isEternalMotion (hε : 0 < ε) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N →
      ∃ x v : ℝ → Fin N → Space3, IsEternalMotion ε x v ∧ (∀ i, (x 0 i, v 0 i) = z i)
        ∧ (∀ t, HasBinaryContacts ε (x t))
        ∧ (∀ T, {t ∈ Icc (-T) T | ∃ i j, InContact ε (x t) i j}.Finite)
        ∧ ∀ x' v' : ℝ → Fin N → Space3, IsEternalMotion ε x' v' → (∀ i, (x' 0 i, v' 0 i) = z i) →
          x' = x ∧ v' = v := by
  have h1 : ∀ᵐ z : State N, z ∉ phaseSpace ε N \ separated ε N :=
    measure_eq_zero_iff_ae_notMem.1 (volume_phaseSpace_diff_separated hε)
  have h2 := measurePreserving_reversed.quasiMeasurePreserving.ae
    (ae_forall_followable (N := N) hε)
  filter_upwards [h1, ae_forall_followable (N := N) hε, h2] with z hz hf hr hD
  have hsep : z ∈ separated ε N := by
    by_contra h
    exact hz ⟨hD, h⟩
  obtain ⟨x, v, hm, h0, hb, hfin⟩ := exists_isEternalMotion hε hsep (hf hsep)
    (hr (reversed_mem_separated.2 hsep))
  refine ⟨x, v, hm, h0, hb, hfin, fun x' v' hm' h0' => ?_⟩
  refine hm.unique hm' hε hb (fun i j h => ?_) (funext fun i => ?_) (funext fun i => ?_)
  · refine (hsep i j h.1).ne' ?_
    rw [← congrArg Prod.fst (h0 i), ← congrArg Prod.fst (h0 j)]
    exact h.2
  · exact congrArg Prod.fst ((h0' i).trans (h0 i).symm)
  · exact congrArg Prod.snd ((h0' i).trans (h0 i).symm)

end PhysicsMath.StatisticalMechanics.HardSpheres
