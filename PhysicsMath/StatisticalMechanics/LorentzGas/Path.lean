module

public import Mathlib.Data.Fin.Tuple.Basic
public import PhysicsMath.StatisticalMechanics.LorentzGas.Motion

/-!
# The path of a particle with given collisions

A sequence of `n` collisions is described by the durations `s` of the free flights and the unit
normals `m` at the collisions: `p : Fin n → ℝ × Space3`. The path and the centres of the spheres
that produce these collisions follow from it (`pathState`, `centres`). The path does not depend on
the radius `ε`; the centres do.

## Physical assumptions
Those of `Postulates.lean`: a particle among fixed hard spheres (`IsBilliardMotion`).

## Main definitions
- `pathState`, `centres`, `IsClearPath`: a path on which the listed spheres are hit once each, in
  this order, and no other sphere of `C` is touched

## Main results
- `IsClearPath.isBilliardMotion`: **existence** of the motion
- `IsClearPath.eq_pathState`: **uniqueness** of the motion

## References
- G. Gallavotti, *Divergences and the approach to equilibrium in the Lorentz and the wind-tree
  models*, Phys. Rev. **185** (1969) 308
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.LorentzGas

/-- The durations of the free flights and the normals of `n` collisions. -/
abbrev Collisions (n : ℕ) := Fin n → ℝ × Space3

/-- The position and velocity at the time `t` of a particle that starts at `y` with the velocity
`w` and has the collisions `p`. At a collision the velocity is the one after it. -/
noncomputable def pathState : (n : ℕ) → Collisions n → Space3 → Space3 → ℝ → Space3 × Space3
  | 0, _, y, w, t => (y + t • w, w)
  | n + 1, p, y, w, t =>
    if t < (p 0).1 then (y + t • w, w)
    else pathState n (Fin.tail p) (y + (p 0).1 • w) (reflect (p 0).2 w) (t - (p 0).1)

/-- The centres of the spheres of radius `ε` that produce the collisions `p`. -/
noncomputable def centres (ε : ℝ) : (n : ℕ) → Collisions n → Space3 → Space3 → Fin n → Space3
  | 0, _, _, _ => Fin.elim0
  | n + 1, p, y, w => Fin.cons (y + (p 0).1 • w - ε • (p 0).2)
      (centres ε n (Fin.tail p) (y + (p 0).1 • w) (reflect (p 0).2 w))

/-- The particle has the collisions `p` before the time `T` with spheres of `C` and touches no
sphere of `C` otherwise, at the times `0 < t ≤ T`. The particle cannot be receding from a sphere
when it hits it, `w·m ≤ 0`, so this is not asked; a grazing contact, `w·m = 0`, counts as a
collision that leaves the velocity unchanged. -/
def IsClearPath (ε : ℝ) (C : Set Space3) :
    (n : ℕ) → Collisions n → Space3 → Space3 → ℝ → Prop
  | 0, _, y, w, T => ∀ t ∈ Ioc 0 T, ∀ c ∈ C, ε ^ 2 < radiusSq (y + t • w - c)
  | n + 1, p, y, w, T =>
    0 < (p 0).1 ∧ (p 0).1 < T ∧ (p 0).2 ⬝ᵥ (p 0).2 = 1 ∧
    y + (p 0).1 • w - ε • (p 0).2 ∈ C ∧
    (∀ t ∈ Ioo 0 (p 0).1, ∀ c ∈ C, ε ^ 2 < radiusSq (y + t • w - c)) ∧
    (∀ c ∈ C, c ≠ y + (p 0).1 • w - ε • (p 0).2 →
      ε ^ 2 < radiusSq (y + (p 0).1 • w - c)) ∧
    IsClearPath ε C n (Fin.tail p) (y + (p 0).1 • w) (reflect (p 0).2 w) (T - (p 0).1)

variable {ε T : ℝ} {C : Set Space3} {n : ℕ} {p : Collisions n} {y w : Space3}

theorem pathState_zero_time (h : IsClearPath ε C n p y w T) : pathState n p y w 0 = (y, w) := by
  cases n with
  | zero => simp [pathState]
  | succ n => simp [pathState, h.1]

theorem radiusSq_smul_normal (ε : ℝ) {m : Space3} (hm : m ⬝ᵥ m = 1) :
    radiusSq (ε • m) = ε ^ 2 := by
  simp only [radiusSq_eq_dotProduct_self, smul_dotProduct, dotProduct_smul, hm, smul_eq_mul]
  ring

private theorem eventually_free_after (y w : Space3) (t : ℝ) {S : Set ℝ} (hS : S ∈ 𝓝[≥] t)
    {X V : ℝ → Space3} (h : ∀ s ∈ insert t S, X s = y + s • w ∧ V s = w) :
    ∀ᶠ s in 𝓝[≥] t, V s = V t ∧ X s = X t + (s - t) • V t := by
  refine mem_of_superset hS fun s hs => ?_
  obtain ⟨h1, h2⟩ := h s (mem_insert_of_mem _ hs)
  obtain ⟨h3, h4⟩ := h t (mem_insert _ _)
  refine ⟨h2.trans h4.symm, ?_⟩
  rw [h1, h3, h4, add_assoc, ← add_smul, add_sub_cancel]

/-! #### A flight and a collision put in front of a motion -/

section Prepend

variable {s : ℝ} {X V X' V' : ℝ → Space3}

/-- Up to the time `s` the particle arrives with the velocity of the straight flight. -/
private theorem isIncomingVelocity_of_straight (hlt : ∀ t < s, X t = y + t • w ∧ V t = w)
    (hXs : X s = y + s • w) {t : ℝ} (ht : t ≤ s) : IsIncomingVelocity X V t w := by
  refine eventually_mem_nhdsWithin.mono fun r (hr : r < t) => ?_
  have hXt : X t = y + t • w := by
    rcases ht.eq_or_lt with rfl | h
    exacts [hXs, (hlt t h).1]
  refine ⟨(hlt r (hr.trans_le ht)).2, ?_⟩
  rw [(hlt r (hr.trans_le ht)).1, hXt, add_assoc, ← add_smul, add_sub_cancel]

/-- After the time `s` the particle arrives as in the motion that starts at `s`. -/
private theorem isIncomingVelocity_of_shifted
    (hge : ∀ t, s ≤ t → X t = X' (t - s) ∧ V t = V' (t - s)) {t : ℝ} (ht : s < t) {u : Space3}
    (hu : IsIncomingVelocity X' V' (t - s) u) : IsIncomingVelocity X V t u := by
  have hshift : Tendsto (fun r => r - s) (𝓝[<] t) (𝓝[<] (t - s)) :=
    (continuous_sub_right s).continuousWithinAt.tendsto_nhdsWithin
      fun r (hr : r < t) => sub_lt_sub_right hr s
  have h1 : ∀ᶠ r in 𝓝[<] t, s < r := mem_of_superset (Ioo_mem_nhdsLT ht) fun r hr => hr.1
  filter_upwards [hshift.eventually hu, h1] with r hr hsr
  rw [(hge r hsr.le).2, (hge r hsr.le).1, (hge t ht.le).1]
  refine ⟨hr.1, hr.2.trans ?_⟩
  congr 2
  ring

/-- A straight flight of duration `s` that ends in a collision with one sphere, followed by a
motion from the point of the collision with the reflected velocity, is a motion. -/
private theorem isBilliardMotion_prepend {m : Space3} (hε : 0 < ε) (hs : 0 < s) (hsT : s < T)
    (hm : m ⬝ᵥ m = 1) (hc₁ : y + s • w - ε • m ∈ C)
    (hy : ∀ c ∈ C, ε ^ 2 ≤ radiusSq (y - c))
    (hbefore : ∀ t ∈ Ioo 0 s, ∀ c ∈ C, ε ^ 2 < radiusSq (y + t • w - c))
    (hat : ∀ c ∈ C, c ≠ y + s • w - ε • m → ε ^ 2 < radiusSq (y + s • w - c))
    (hrec : IsBilliardMotion ε C (T - s) X' V') (hX0 : X' 0 = y + s • w)
    (hV0 : V' 0 = reflect m w) (hlt : ∀ t < s, X t = y + t • w ∧ V t = w)
    (hge : ∀ t, s ≤ t → X t = X' (t - s) ∧ V t = V' (t - s)) : IsBilliardMotion ε C T X V := by
  set c₁ := y + s • w - ε • m with hc₁def
  have hPc : y + s • w - c₁ = ε • m := by rw [hc₁def, sub_sub_cancel]
  have hPc2 : radiusSq (y + s • w - c₁) = ε ^ 2 := by rw [hPc, radiusSq_smul_normal ε hm]
  have hXs : X s = y + s • w := by rw [(hge s le_rfl).1, sub_self, hX0]
  have hVs : V s = reflect m w := by rw [(hge s le_rfl).2, sub_self, hV0]
  have hin1 : ∀ t ≤ s, IsIncomingVelocity X V t w := fun t ht =>
    isIncomingVelocity_of_straight hlt hXs ht
  have hex : ∀ t ∈ Ioc 0 T, s < t → ∃ u, IsIncomingVelocity X' V' (t - s) u ∧
      IsIncomingVelocity X V t u := by
    intro t ht hst
    obtain ⟨u, hu⟩ := hrec.free_before (t - s) ⟨by linarith, by linarith [ht.2]⟩
    exact ⟨u, hu, isIncomingVelocity_of_shifted hge hst hu⟩
  have hmemT : ∀ t ∈ Ioc 0 T, s < t → t - s ∈ Ioc 0 (T - s) := fun t ht hst =>
    ⟨by linarith, by linarith [ht.2]⟩
  have hfreeflight : ∀ t ∈ Ioo 0 s, ∀ c ∈ C, radiusSq (X t - c) ≠ ε ^ 2 := fun t ht c hc => by
    rw [(hlt t ht.2).1]
    exact (hbefore t ht c hc).ne'
  have honly : ∀ c ∈ C, radiusSq (X s - c) = ε ^ 2 → c = c₁ := fun c hc h => by
    by_contra hne
    rw [hXs] at h
    exact (hat c hc hne).ne' h
  refine ⟨fun t ht c hc => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht u hu hfree => ?_, fun t ht u hu c hc hct hone => ?_, fun t ht u hu => ?_,
    fun hT c hc hct => ?_⟩
  · rcases lt_or_ge t s with hts | hts
    · rw [(hlt t hts).1]
      rcases ht.1.eq_or_lt with h0' | h0'
      · rw [← h0', zero_smul, add_zero]
        exact hy c hc
      · exact (hbefore t ⟨h0', hts⟩ c hc).le
    · rw [(hge t hts).1]
      exact hrec.outside _ ⟨by linarith, by linarith [ht.2]⟩ c hc
  · rcases lt_or_ge t s with hts | hts
    · refine eventually_free_after y w t (S := Ico t s) (Ico_mem_nhdsGE hts) fun r hr => ?_
      refine hlt r ?_
      rcases hr with rfl | hr
      exacts [hts, hr.2]
    · have ht' : t - s ∈ Ico 0 (T - s) := ⟨by linarith, by linarith [ht.2]⟩
      have hshift : Tendsto (fun r => r - s) (𝓝[≥] t) (𝓝[≥] (t - s)) :=
        (continuous_sub_right s).continuousWithinAt.tendsto_nhdsWithin
          fun r (hr : t ≤ r) => sub_le_sub_right hr s
      have h1 : ∀ᶠ r in 𝓝[≥] t, s ≤ r :=
        eventually_mem_nhdsWithin.mono fun r (hr : t ≤ r) => hts.trans hr
      filter_upwards [hshift.eventually (hrec.free_after _ ht'), h1] with r hr hsr
      rw [(hge r hsr).2, (hge r hsr).1, (hge t hts).1, (hge t hts).2]
      refine ⟨hr.1, hr.2.trans ?_⟩
      congr 2
      ring
  · rcases le_or_gt t s with hts | hts
    · exact ⟨w, hin1 t hts⟩
    · obtain ⟨u, -, hu⟩ := hex t ht hts
      exact ⟨u, hu⟩
  · rcases lt_trichotomy t s with hts | rfl | hts
    · rw [hu.unique (hin1 t hts.le)]
      exact (hlt t hts).2
    · exact absurd (hXs ▸ hPc2) (hfree c₁ hc₁)
    · obtain ⟨u', hu', hu''⟩ := hex t ht hts
      obtain rfl := hu.unique hu''
      rw [(hge t hts.le).2]
      refine hrec.velocity_of_no_contact _ (hmemT t ht hts) _ hu' fun c hc => ?_
      rw [← (hge t hts.le).1]
      exact hfree c hc
  · rcases lt_trichotomy t s with hts | rfl | hts
    · exact absurd hct (hfreeflight t ⟨ht.1, hts⟩ c hc)
    · obtain rfl := honly c hc hct
      rw [hu.unique (hin1 t le_rfl), hVs, hXs, hPc]
      refine ⟨-(2 * (w ⬝ᵥ m)) / ε, ?_⟩
      rw [reflect, smul_smul, div_mul_cancel₀ _ hε.ne', neg_smul, sub_sub_cancel_left]
    · obtain ⟨u', hu', hu''⟩ := hex t ht hts
      obtain rfl := hu.unique hu''
      rw [(hge t hts.le).1] at hct
      have hone' : ∀ c' ∈ C, radiusSq (X' (t - s) - c') = ε ^ 2 → c' = c := fun c' hc' h' =>
        hone c' hc' (by rwa [(hge t hts.le).1])
      rw [(hge t hts.le).2, (hge t hts.le).1]
      exact hrec.momentum_transfer _ (hmemT t ht hts) _ hu' c hc hct hone'
  · rcases lt_trichotomy t s with hts | rfl | hts
    · rw [hu.unique (hin1 t hts.le), (hlt t hts).2]
    · rw [hu.unique (hin1 t le_rfl), hVs, radiusSq_reflect hm]
    · obtain ⟨u', hu', hu''⟩ := hex t ht hts
      obtain rfl := hu.unique hu''
      rw [(hge t hts.le).2]
      exact hrec.energy _ (hmemT t ht hts) _ hu'
  · have ht : T ∈ Ioc 0 T := ⟨hs.trans hsT, le_rfl⟩
    rw [(hge T hsT.le).1] at hct ⊢
    rw [(hge T hsT.le).2]
    exact hrec.leaves _ (hmemT T ht hsT) c hc hct

end Prepend

/-- **Existence**: the path with clear collisions is a motion among the spheres. -/
theorem IsClearPath.isBilliardMotion (hε : 0 < ε) (hT : 0 ≤ T)
    (h : IsClearPath ε C n p y w T) (hy : ∀ c ∈ C, ε ^ 2 ≤ radiusSq (y - c)) :
    IsBilliardMotion ε C T (fun t => (pathState n p y w t).1)
      (fun t => (pathState n p y w t).2) := by
  induction n generalizing y w T with
  | zero =>
    have hline : ∀ t : ℝ, IsIncomingVelocity (fun t => (pathState 0 p y w t).1)
        (fun t => (pathState 0 p y w t).2) t w := by
      refine fun t => Eventually.of_forall fun s => ⟨rfl, ?_⟩
      simp only [pathState]
      rw [add_assoc, ← add_smul, add_sub_cancel]
    have hstrict : ∀ t ∈ Ioc 0 T, ∀ c ∈ C, radiusSq (y + t • w - c) ≠ ε ^ 2 :=
      fun t ht c hc => (h t ht c hc).ne'
    refine ⟨fun t ht c hc => ?_, fun t _ => ?_, fun t _ => ⟨w, hline t⟩,
      fun t _ w' hw' _ => ?_, fun t ht w' _ c hc hct => ?_, fun t _ w' hw' => ?_,
      fun hT c hc hct => ?_⟩
    · rcases ht.1.eq_or_lt with h0 | h0
      · simpa [pathState, ← h0] using hy c hc
      · exact (h t ⟨h0, ht.2⟩ c hc).le
    · refine Eventually.of_forall fun s => ⟨rfl, ?_⟩
      simp only [pathState]
      rw [add_assoc, ← add_smul, add_sub_cancel]
    · exact hw'.unique (hline t) ▸ rfl
    · exact absurd hct (hstrict t ht c hc)
    · rw [hw'.unique (hline t)]
      rfl
    · exact absurd hct (hstrict T ⟨hT, le_rfl⟩ c hc)
  | succ n ih =>
    obtain ⟨hs, hsT, hm, hc₁, hbefore, hat, htail⟩ := h
    have hPall : ∀ c ∈ C, ε ^ 2 ≤ radiusSq (y + (p 0).1 • w - c) := fun c hc => by
      by_cases h : c = y + (p 0).1 • w - ε • (p 0).2
      · rw [h, sub_sub_cancel, radiusSq_smul_normal ε hm]
      · exact (hat c hc h).le
    have h0 := pathState_zero_time htail
    refine isBilliardMotion_prepend hε hs hsT hm hc₁ hy hbefore hat
      (ih (T := T - (p 0).1) (sub_nonneg.2 hsT.le) htail hPall) (congrArg Prod.fst h0)
      (congrArg Prod.snd h0) (fun t ht => ?_) fun t ht => ?_
    · simp only [pathState, ite_eq_left ht, and_self]
    · simp only [pathState, ite_eq_right (not_lt.2 ht), and_self]

/-- Before the first contact the particle moves on a straight line. -/
theorem IsBilliardMotion.free_flight {x v : ℝ → Space3} (h : IsBilliardMotion ε C T x v)
    (hx : x 0 = y) (hv : v 0 = w) {a : ℝ} (haT : a ≤ T)
    (hclear : ∀ t ∈ Ioo 0 a, ∀ c ∈ C, radiusSq (y + t • w - c) ≠ ε ^ 2) :
    (∀ t ∈ Ico 0 a, x t = y + t • w ∧ v t = w) ∧
      (0 < a → IsIncomingVelocity x v a w ∧ x a = y + a • w) := by
  -- the velocity and position at the end of a piece of the line
  have hend : ∀ b, 0 < b → b ≤ T → (∀ t ∈ Ico 0 b, x t = y + t • w ∧ v t = w) →
      IsIncomingVelocity x v b w ∧ x b = y + b • w := by
    intro b hb hbT hline
    obtain ⟨u, hu⟩ := h.free_before b ⟨hb, hbT⟩
    obtain ⟨r, hr, hr'⟩ := (hu.and (Ioo_mem_nhdsLT hb)).exists
    have h1 := hline r ⟨hr'.1.le, hr'.2⟩
    have huw : u = w := hr.1.symm.trans h1.2
    subst huw
    refine ⟨hu, ?_⟩
    have h2 := hr.2.symm.trans h1.1
    have h3 : x b = y + r • u - (r - b) • u := eq_sub_of_add_eq h2
    rw [h3, add_sub_assoc, ← sub_smul]
    congr 2
    ring
  have hmain : ∀ t ∈ Ico 0 a, x t = y + t • w ∧ v t = w := by
    by_contra hbad
    push Not at hbad
    set B := {t | t ∈ Ico 0 a ∧ ¬(x t = y + t • w ∧ v t = w)} with hB
    have hne : B.Nonempty := by
      obtain ⟨t, ht, h'⟩ := hbad
      exact ⟨t, ht, fun hc => h' hc.1 hc.2⟩
    have hbdd : BddBelow B := ⟨0, fun r hr => hr.1.1⟩
    set b := sInf B with hb
    have hb0 : 0 ≤ b := le_csInf hne fun r hr => hr.1.1
    have hba : b < a := by
      obtain ⟨r, hr⟩ := hne
      exact (csInf_le hbdd hr).trans_lt hr.1.2
    have hbefore : ∀ t ∈ Ico 0 b, x t = y + t • w ∧ v t = w := by
      intro t ht
      by_contra h'
      exact absurd (csInf_le hbdd ⟨⟨ht.1, ht.2.trans hba⟩, h'⟩) (not_le.2 ht.2)
    have hbline : x b = y + b • w ∧ v b = w := by
      rcases hb0.eq_or_lt with h0 | h0
      · rw [← h0, zero_smul, add_zero]
        exact ⟨hx, hv⟩
      · have hbT : b ≤ T := hba.le.trans haT
        obtain ⟨hin, hxb⟩ := hend b h0 hbT hbefore
        refine ⟨hxb, h.velocity_of_no_contact b ⟨h0, hbT⟩ w hin fun c hc => ?_⟩
        rw [hxb]
        exact hclear b ⟨h0, hba⟩ c hc
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      (h.free_after b ⟨hb0, hba.trans_le haT⟩)
    obtain ⟨r, hr, hru⟩ := exists_lt_of_csInf_lt hne (show sInf B < u from hu)
    have hbr : b ≤ r := csInf_le hbdd hr
    have h1 := hsub ⟨hbr, hru⟩
    refine hr.2 ⟨?_, h1.1.trans hbline.2⟩
    rw [h1.2, hbline.1, hbline.2, add_assoc, ← add_smul, add_sub_cancel]
  exact ⟨hmain, fun ha => hend a ha haT hmain⟩

/-- **Uniqueness**: a motion whose initial line of flight leads to clear collisions follows the
path with these collisions. -/
theorem IsClearPath.eq_pathState (hε : 0 < ε) (hcl : IsClearPath ε C n p y w T)
    {x v : ℝ → Space3} (h : IsBilliardMotion ε C T x v) (hx : x 0 = y) (hv : v 0 = w) :
    ∀ t ∈ Icc 0 T, (x t, v t) = pathState n p y w t := by
  induction n generalizing y w T x v with
  | zero =>
    intro t ht
    have hclear : ∀ r ∈ Ioo 0 T, ∀ c ∈ C, radiusSq (y + r • w - c) ≠ ε ^ 2 :=
      fun r hr c hc => (hcl r ⟨hr.1, hr.2.le⟩ c hc).ne'
    obtain ⟨h1, h2⟩ := h.free_flight hx hv le_rfl hclear
    simp only [pathState]
    rcases ht.2.lt_or_eq with htT | rfl
    · exact Prod.ext (h1 t ⟨ht.1, htT⟩).1 (h1 t ⟨ht.1, htT⟩).2
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_smul, add_zero, hx, hv]
    obtain ⟨hin, hxt⟩ := h2 h0
    refine Prod.ext hxt (h.velocity_of_no_contact t ⟨h0, le_rfl⟩ w hin fun c hc => ?_)
    rw [hxt]
    exact (hcl t ⟨h0, le_rfl⟩ c hc).ne'
  | succ n ih =>
    obtain ⟨hs, hsT, hm, hc₁, hbefore, hat, htail⟩ := hcl
    intro t ht
    set s := (p 0).1 with hsdef
    set m := (p 0).2 with hmdef
    set P := y + s • w with hP
    set c₁ := P - ε • m with hc₁def
    have hPc : P - c₁ = ε • m := by rw [hc₁def, sub_sub_cancel]
    have hPc2 : radiusSq (P - c₁) = ε ^ 2 := by rw [hPc, radiusSq_smul_normal ε hm]
    obtain ⟨h1, h2⟩ := h.free_flight hx hv hsT.le
      fun r hr c hc => (hbefore r hr c hc).ne'
    obtain ⟨hin, hxs⟩ := h2 hs
    have hvs : v s = reflect m w := by
      have hct : radiusSq (x s - c₁) = ε ^ 2 := by rw [hxs, ← hP, hPc2]
      have := h.reflection hε ⟨hs, hsT.le⟩ hin hc₁ hct fun c hc h' => by
        by_contra hne
        rw [hxs] at h'
        exact (hat c hc hne).ne' h'
      rwa [hxs, ← hP, hPc, inv_smul_smul₀ hε.ne'] at this
    rcases lt_or_ge t s with hts | hts
    · simp only [pathState, ← hsdef, ite_eq_left hts]
      exact Prod.ext (h1 t ⟨ht.1, hts⟩).1 (h1 t ⟨ht.1, hts⟩).2
    · simp only [pathState, ← hsdef, ← hmdef, ite_eq_right (not_lt.2 hts), ← hP]
      have := ih (x := fun r => x (s + r)) (v := fun r => v (s + r)) htail (h.shift hs.le)
        (by simpa using hxs) (by simpa using hvs) (t - s) ⟨by linarith, by linarith [ht.2]⟩
      simpa using this

end PhysicsMath.StatisticalMechanics.LorentzGas
