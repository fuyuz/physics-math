module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Order.Compact
public import PhysicsMath.StatisticalMechanics.LorentzGas.RandomFlight

/-!
# Collision sequences without interference

Gallavotti's argument follows the collision sequences in which every sphere is hit once and does
not otherwise get in the way (`IsGoodPath`). This file shows that such a sequence gives the motion
among any spheres that also stay away from the path, that almost every collision sequence of the
random flight is of this kind once the radius is small, and it computes the change of variables
from the centres of the spheres to the collision times and normals.

## Physical assumptions
Those of `Postulates.lean`: a particle among fixed hard spheres (`IsBilliardMotion`).

## Main definitions
- `SegmentClear`, `AvoidsPath`, `IsAdmissible`, `IsGoodPath`

## Main results
- `IsGoodPath.isClearPath`: a good sequence is realized by the spheres
- `isClearPath_unique`: the collisions are determined by the spheres
- `volume_not_avoidsPath_le`: the volume of the tube around a path
- `lintegral_centres_ge`: the change of variables from centres to collision sequences
- `injOn_centres`: it is injective

## References
- G. Gallavotti, *Divergences and the approach to equilibrium in the Lorentz and the wind-tree
  models*, Phys. Rev. **185** (1969) 308
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped ENNReal Topology

namespace PhysicsMath.StatisticalMechanics.LorentzGas

variable {lam ε T t : ℝ} {y w c : Space3} {n : ℕ}

/-! ## Segments -/

/-- The points `a + τ b`, `0 ≤ τ ≤ 1`, all have a distance larger than `ε` from `c`. -/
def SegmentClear (ε : ℝ) (a b c : Space3) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) 1, ε ^ 2 < radiusSq (a + τ • b - c)

theorem isOpen_segmentClear :
    IsOpen {q : ℝ × Space3 × Space3 × Space3 | SegmentClear q.1 q.2.1 q.2.2.1 q.2.2.2} := by
  have hcl : IsClosed {p : (ℝ × Space3 × Space3 × Space3) × Icc (0 : ℝ) 1 |
      radiusSq (p.1.2.1 + (p.2 : ℝ) • p.1.2.2.1 - p.1.2.2.2) ≤ p.1.1 ^ 2} := by
    refine isClosed_le ?_ (by fun_prop)
    unfold radiusSq
    fun_prop
  have h := isClosedMap_fst_of_compactSpace _ hcl
  rw [← isClosed_compl_iff]
  convert h using 1
  ext q
  simp only [SegmentClear, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt, mem_image,
    Prod.exists, Subtype.exists, exists_and_right, exists_eq_right]

theorem measurableSet_segmentClear {α : Type*} [MeasurableSpace α] (ε : ℝ) {a b c : α → Space3}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    MeasurableSet {x | SegmentClear ε (a x) (b x) (c x)} :=
  isOpen_segmentClear.measurableSet.preimage
    ((measurable_const (a := ε)).prodMk (ha.prodMk (hb.prodMk hc)))

theorem SegmentClear.lt_of_mem {a c : Space3} {s : ℝ} (h : SegmentClear ε a (s • w) c)
    (ht : t ∈ Icc 0 s) (hs : 0 < s) : ε ^ 2 < radiusSq (a + t • w - c) := by
  have := h (t / s) ⟨div_nonneg ht.1 hs.le, (div_le_one hs).2 ht.2⟩
  rwa [smul_smul, div_mul_cancel₀ _ hs.ne'] at this

theorem radiusSq_add_smul (a b : Space3) (τ : ℝ) :
    radiusSq (a + τ • b) = radiusSq a + 2 * τ * (a ⬝ᵥ b) + τ ^ 2 * radiusSq b := by
  simp only [radiusSq_eq_dotProduct_self, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm b a]
  ring

/-- Leaving a sphere, or arriving at it, the particle is outside. -/
theorem lt_radiusSq_tangent (hε : 0 < ε) {m u : Space3} (hm : m ⬝ᵥ m = 1) {τ : ℝ}
    (h : 0 < τ * (u ⬝ᵥ m)) : ε ^ 2 < radiusSq (ε • m + τ • u) := by
  rw [radiusSq_add_smul, radiusSq_smul_normal ε hm, smul_dotProduct, smul_eq_mul,
    dotProduct_comm m u]
  have h1 : 0 < 2 * τ * (ε * (u ⬝ᵥ m)) := by
    have := mul_pos hε h
    linear_combination 2 * this
  have h2 : 0 ≤ τ ^ 2 * radiusSq u := mul_nonneg (sq_nonneg _) (radiusSq_nonneg _)
  linarith

/-! ## Predicates on collision sequences -/

/-- The whole path keeps a distance larger than `ε` from `c`. -/
def AvoidsPath (ε : ℝ) : (n : ℕ) → Collisions n → Space3 → Space3 → ℝ → Space3 → Prop
  | 0, _, y, w, T, c => SegmentClear ε y (T • w) c
  | n + 1, p, y, w, T, c => SegmentClear ε y ((p 0).1 • w) c ∧
      AvoidsPath ε n (Fin.tail p) (y + (p 0).1 • w) (reflect (p 0).2 w) (T - (p 0).1) c

/-- The path after its first free flight keeps a distance larger than `ε` from `c`. -/
def AvoidsLater (ε : ℝ) : (n : ℕ) → Collisions n → Space3 → Space3 → ℝ → Space3 → Prop
  | 0, _, _, _, _, _ => True
  | n + 1, p, y, w, T, c =>
      AvoidsPath ε n (Fin.tail p) (y + (p 0).1 • w) (reflect (p 0).2 w) (T - (p 0).1) c

/-- The durations are positive with a sum below `T`, the normals are unit vectors, and at every
collision the particle arrives from outside. -/
def IsAdmissible : (n : ℕ) → Collisions n → Space3 → ℝ → Prop
  | 0, _, _, _ => True
  | n + 1, p, w, T => (p 0).1 ∈ Ioo 0 T ∧ (p 0).2 ⬝ᵥ (p 0).2 = 1 ∧ w ⬝ᵥ (p 0).2 < 0 ∧
      IsAdmissible n (Fin.tail p) (reflect (p 0).2 w) (T - (p 0).1)

/-- Every sphere of the sequence is hit once and does not otherwise get in the way. For `ε = 0`
the spheres are the collision points. -/
def IsGoodPath (ε : ℝ) : (n : ℕ) → Collisions n → Space3 → Space3 → ℝ → Prop
  | 0, _, _, _, _ => True
  | n + 1, p, y, w, T =>
    (∀ i, SegmentClear ε y ((p 0).1 • w)
      (centres ε n (Fin.tail p) (y + (p 0).1 • w) (reflect (p 0).2 w) i)) ∧
    AvoidsLater ε n (Fin.tail p) (y + (p 0).1 • w) (reflect (p 0).2 w) (T - (p 0).1)
      (y + (p 0).1 • w - ε • (p 0).2) ∧
    IsGoodPath ε n (Fin.tail p) (y + (p 0).1 • w) (reflect (p 0).2 w) (T - (p 0).1)

/-! ## Measurability -/

theorem measurableSet_avoidsPath {α : Type*} [MeasurableSpace α] (ε : ℝ) (n : ℕ)
    {p : α → Collisions n} {y w c : α → Space3} {T : α → ℝ} (hp : Measurable p)
    (hy : Measurable y) (hw : Measurable w) (hT : Measurable T) (hc : Measurable c) :
    MeasurableSet {x | AvoidsPath ε n (p x) (y x) (w x) (T x) (c x)} := by
  induction n generalizing y w T with
  | zero => exact measurableSet_segmentClear ε hy (hT.smul hw) hc
  | succ n ih =>
    have h0 : Measurable fun x => p x 0 := (measurable_pi_apply 0).comp hp
    have htail : Measurable fun x => Fin.tail (p x) := measurable_fin_tail.comp hp
    exact (measurableSet_segmentClear ε hy (h0.fst.smul hw) hc).inter
      (ih htail (hy.add (h0.fst.smul hw)) (measurable_reflect_comp h0.snd hw) (hT.sub h0.fst))

theorem measurableSet_avoidsLater {α : Type*} [MeasurableSpace α] (ε : ℝ) (n : ℕ)
    {p : α → Collisions n} {y w c : α → Space3} {T : α → ℝ} (hp : Measurable p)
    (hy : Measurable y) (hw : Measurable w) (hT : Measurable T) (hc : Measurable c) :
    MeasurableSet {x | AvoidsLater ε n (p x) (y x) (w x) (T x) (c x)} := by
  cases n with
  | zero => exact MeasurableSet.univ
  | succ n =>
    have h0 : Measurable fun x => p x 0 := (measurable_pi_apply 0).comp hp
    have htail : Measurable fun x => Fin.tail (p x) := measurable_fin_tail.comp hp
    exact measurableSet_avoidsPath ε n htail (hy.add (h0.fst.smul hw))
      (measurable_reflect_comp h0.snd hw) (hT.sub h0.fst) hc

theorem measurable_centres {α : Type*} [MeasurableSpace α] (ε : ℝ) (n : ℕ)
    {p : α → Collisions n} {y w : α → Space3} (hp : Measurable p) (hy : Measurable y)
    (hw : Measurable w) : Measurable fun x => centres ε n (p x) (y x) (w x) := by
  induction n generalizing y w with
  | zero => exact measurable_pi_iff.2 fun i => i.elim0
  | succ n ih =>
    have h0 : Measurable fun x => p x 0 := (measurable_pi_apply 0).comp hp
    have htail : Measurable fun x => Fin.tail (p x) := measurable_fin_tail.comp hp
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [centres, Fin.cons_zero]
      exact (hy.add (h0.fst.smul hw)).sub (h0.snd.const_smul ε)
    · simp only [centres, Fin.cons_succ]
      exact (measurable_pi_apply j).comp (ih htail (hy.add (h0.fst.smul hw))
        (measurable_reflect_comp h0.snd hw))

theorem measurableSet_isAdmissible {α : Type*} [MeasurableSpace α] (n : ℕ)
    {p : α → Collisions n} {w : α → Space3} {T : α → ℝ} (hp : Measurable p)
    (hw : Measurable w) (hT : Measurable T) :
    MeasurableSet {x | IsAdmissible n (p x) (w x) (T x)} := by
  induction n generalizing w T with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    have h0 : Measurable fun x => p x 0 := (measurable_pi_apply 0).comp hp
    have htail : Measurable fun x => Fin.tail (p x) := measurable_fin_tail.comp hp
    exact ((measurableSet_lt measurable_const h0.fst).inter
      (measurableSet_lt h0.fst hT)).inter
      ((measurableSet_eq_fun (measurable_dotProduct_space3 h0.snd h0.snd) measurable_const).inter
      ((measurableSet_lt (measurable_dotProduct_space3 hw h0.snd) measurable_const).inter
      (ih htail (measurable_reflect_comp h0.snd hw) (hT.sub h0.fst))))

theorem measurableSet_isGoodPath {α : Type*} [MeasurableSpace α] (ε : ℝ) (n : ℕ)
    {p : α → Collisions n} {y w : α → Space3} {T : α → ℝ} (hp : Measurable p)
    (hy : Measurable y) (hw : Measurable w) (hT : Measurable T) :
    MeasurableSet {x | IsGoodPath ε n (p x) (y x) (w x) (T x)} := by
  induction n generalizing y w T with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    have h0 : Measurable fun x => p x 0 := (measurable_pi_apply 0).comp hp
    have htail : Measurable fun x => Fin.tail (p x) := measurable_fin_tail.comp hp
    have hP : Measurable fun x => y x + (p x 0).1 • w x := hy.add (h0.fst.smul hw)
    have hw' : Measurable fun x => reflect (p x 0).2 (w x) := measurable_reflect_comp h0.snd hw
    have h1 : MeasurableSet {x | ∀ i, SegmentClear ε (y x) ((p x 0).1 • w x)
        (centres ε n (Fin.tail (p x)) (y x + (p x 0).1 • w x) (reflect (p x 0).2 (w x)) i)} := by
      have : {x | ∀ i, SegmentClear ε (y x) ((p x 0).1 • w x)
            (centres ε n (Fin.tail (p x)) (y x + (p x 0).1 • w x) (reflect (p x 0).2 (w x)) i)}
          = ⋂ i, {x | SegmentClear ε (y x) ((p x 0).1 • w x)
            (centres ε n (Fin.tail (p x)) (y x + (p x 0).1 • w x)
              (reflect (p x 0).2 (w x)) i)} := by
        ext x
        simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_segmentClear ε hy (h0.fst.smul hw)
        ((measurable_pi_apply i).comp (measurable_centres ε n htail hP hw'))
    exact h1.inter ((measurableSet_avoidsLater ε n htail hP hw' (hT.sub h0.fst)
      (hP.sub (h0.snd.const_smul ε))).inter (ih htail hP hw' (hT.sub h0.fst)))

/-! ## Good sequences are realized by the spheres -/

/-- The path keeps away from `c`, except that it may start on the sphere around `c`. -/
def DepartsFrom (ε : ℝ) : (n : ℕ) → Collisions n → Space3 → Space3 → ℝ → Space3 → Prop
  | 0, _, y, w, T, c => ∀ t ∈ Ioc 0 T, ε ^ 2 < radiusSq (y + t • w - c)
  | n + 1, p, y, w, T, c => (∀ t ∈ Ioc 0 (p 0).1, ε ^ 2 < radiusSq (y + t • w - c)) ∧
      AvoidsPath ε n (Fin.tail p) (y + (p 0).1 • w) (reflect (p 0).2 w) (T - (p 0).1) c

theorem AvoidsPath.departsFrom {p : Collisions n} (h : AvoidsPath ε n p y w T c)
    (ha : IsAdmissible n p w T) : DepartsFrom ε n p y w T c := by
  cases n with
  | zero =>
    exact fun t ht => SegmentClear.lt_of_mem h ⟨ht.1.le, ht.2⟩ (ht.1.trans_le ht.2)
  | succ n =>
    exact ⟨fun t ht => h.1.lt_of_mem ⟨ht.1.le, ht.2⟩ ha.1.1, h.2⟩

theorem IsGoodPath.isClearPath_of_departs (hε : 0 < ε) {p : Collisions n}
    (ha : IsAdmissible n p w T) (hg : IsGoodPath ε n p y w T) {C : Set Space3}
    (hsub : range (centres ε n p y w) ⊆ C)
    (hC : ∀ c ∈ C, c ∈ range (centres ε n p y w) ∨ DepartsFrom ε n p y w T c) :
    IsClearPath ε C n p y w T := by
  induction n generalizing y w T with
  | zero =>
    intro t ht c hc
    rcases hC c hc with ⟨i, -⟩ | h
    exacts [i.elim0, h t ht]
  | succ n ih =>
    obtain ⟨hs, hm, hwm, ha'⟩ := ha
    obtain ⟨hseg, hlater, hg'⟩ := hg
    set s := (p 0).1 with hsdef
    set m := (p 0).2 with hmdef
    set P := y + s • w with hP
    set w' := reflect m w with hw'
    set c₁ := P - ε • m with hc₁def
    have hcentres : centres ε (n + 1) p y w
        = Fin.cons c₁ (centres ε n (Fin.tail p) P w') := rfl
    have hwm' : 0 < w' ⬝ᵥ m := by
      rw [hw', reflect_dotProduct hm]
      linarith
    have hc₁ : c₁ ∈ C := hsub (by
      rw [hcentres]
      exact ⟨0, by simp⟩)
    have hsub' : range (centres ε n (Fin.tail p) P w') ⊆ C := by
      refine Subset.trans ?_ hsub
      rintro c ⟨i, rfl⟩
      rw [hcentres]
      exact ⟨i.succ, by simp⟩
    -- the position relative to the first centre
    have hrel : ∀ t : ℝ, y + t • w - c₁ = ε • m + (t - s) • w := by
      intro t
      rw [hc₁def, hP, sub_smul]
      abel
    have hbefore : ∀ t ∈ Ioo 0 s, ε ^ 2 < radiusSq (y + t • w - c₁) := by
      intro t ht
      rw [hrel]
      exact lt_radiusSq_tangent hε hm (mul_pos_of_neg_of_neg (by linarith [ht.2]) hwm)
    -- the other centres of `C`
    have hother : ∀ c ∈ C, c ≠ c₁ → (∀ t ∈ Ioc 0 s, ε ^ 2 < radiusSq (y + t • w - c)) ∧
        (c ∈ range (centres ε n (Fin.tail p) P w') ∨
          DepartsFrom ε n (Fin.tail p) P w' (T - s) c) := by
      intro c hc hne
      rcases hC c hc with ⟨i, hi⟩ | h
      · rw [hcentres] at hi
        induction i using Fin.cases with
        | zero => exact absurd (by simpa using hi.symm) hne
        | succ j =>
          rw [Fin.cons_succ] at hi
          refine ⟨fun t ht => ?_, Or.inl ⟨j, hi⟩⟩
          rw [← hi]
          exact (hseg j).lt_of_mem ⟨ht.1.le, ht.2⟩ hs.1
      · exact ⟨h.1, Or.inr (h.2.departsFrom ha')⟩
    have hfirst : DepartsFrom ε n (Fin.tail p) P w' (T - s) c₁ := by
      have hline : ∀ t : ℝ, 0 < t → ε ^ 2 < radiusSq (P + t • w' - c₁) := by
        intro t ht
        rw [show P + t • w' - c₁ = ε • m + t • w' by rw [hc₁def]; abel]
        exact lt_radiusSq_tangent hε hm (mul_pos ht hwm')
      cases n with
      | zero => exact fun t ht => hline t ht.1
      | succ k => exact ⟨fun t ht => hline t ht.1, hlater⟩
    refine ⟨hs.1, hs.2, hm, hwm, hc₁, fun t ht c hc => ?_, fun c hc hne => ?_, ?_⟩
    · by_cases h : c = c₁
      · rw [h]
        exact hbefore t ht
      · exact (hother c hc h).1 t ⟨ht.1, ht.2.le⟩
    · exact (hother c hc hne).1 s ⟨hs.1, le_rfl⟩
    · refine ih ha' hg' hsub' fun c hc => ?_
      by_cases h : c = c₁
      · exact Or.inr (h ▸ hfirst)
      · exact (hother c hc h).2

/-- **A good sequence is realized by the spheres**: if the other spheres of `C` keep away from the
path, the particle has exactly these collisions. -/
theorem IsGoodPath.isClearPath (hε : 0 < ε) {p : Collisions n} (ha : IsAdmissible n p w T)
    (hg : IsGoodPath ε n p y w T) {C : Set Space3} (hsub : range (centres ε n p y w) ⊆ C)
    (hC : ∀ c ∈ C, c ∈ range (centres ε n p y w) ∨ AvoidsPath ε n p y w T c) :
    IsClearPath ε C n p y w T :=
  hg.isClearPath_of_departs hε ha hsub fun c hc => (hC c hc).imp_right fun h => h.departsFrom ha

/-- The initial point is outside the spheres of the path. -/
theorem IsGoodPath.lt_radiusSq_sub_centres (hε : 0 < ε) {p : Collisions n}
    (ha : IsAdmissible n p w T) (hg : IsGoodPath ε n p y w T) (i : Fin n) :
    ε ^ 2 < radiusSq (y - centres ε n p y w i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨hs, hm, hwm, -⟩ := ha
    induction i using Fin.cases with
    | zero =>
      have : y - centres ε (n + 1) p y w 0 = ε • (p 0).2 + (-(p 0).1) • w := by
        simp only [centres, Fin.cons_zero, neg_smul]
        abel
      rw [this]
      exact lt_radiusSq_tangent hε hm (mul_pos_of_neg_of_neg (neg_lt_zero.2 hs.1) hwm)
    | succ j =>
      have := (hg.1 j).lt_of_mem (t := 0) ⟨le_rfl, hs.1.le⟩ hs.1
      rwa [zero_smul, add_zero] at this

/-- A sphere of the path does not avoid it. -/
theorem not_avoidsPath_centres {p : Collisions n} (ha : IsAdmissible n p w T)
    (i : Fin n) : ¬AvoidsPath ε n p y w T (centres ε n p y w i) := by
  induction n generalizing y w T with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨hs, hm, -, ha'⟩ := ha
    intro h
    induction i using Fin.cases with
    | zero =>
      have h1 := h.1 1 ⟨zero_le_one, le_rfl⟩
      have : y + (1 : ℝ) • (p 0).1 • w - centres ε (n + 1) p y w 0 = ε • (p 0).2 := by
        simp only [one_smul, centres, Fin.cons_zero, sub_sub_cancel]
      rw [this, radiusSq_smul_normal ε hm] at h1
      exact lt_irrefl _ h1
    | succ j =>
      exact ih ha' j h.2

theorem injective_centres {p : Collisions n} (ha : IsAdmissible n p w T)
    (hg : IsGoodPath ε n p y w T) : Function.Injective (centres ε n p y w) := by
  induction n generalizing y w T with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    obtain ⟨hs, hm, -, ha'⟩ := ha
    have h0 : ∀ j : Fin n, centres ε (n + 1) p y w 0 ≠ centres ε (n + 1) p y w j.succ := by
      intro j h
      have h1 := hg.1 j 1 ⟨zero_le_one, le_rfl⟩
      have h2 : centres ε n (Fin.tail p) (y + (p 0).1 • w) (reflect (p 0).2 w) j
          = y + (p 0).1 • w - ε • (p 0).2 := by
        simpa [centres] using h.symm
      rw [h2, one_smul, sub_sub_cancel, radiusSq_smul_normal ε hm] at h1
      exact lt_irrefl _ h1
    intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact absurd h (h0 j)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h.symm (h0 i)
      | succ j =>
        refine congrArg Fin.succ (ih ha' hg.2.2 ?_)
        simpa [centres] using h

/-! ## The collisions are determined by the spheres -/

theorem isClearPath_unique (hε : 0 < ε) {C : Set Space3} {n' : ℕ} {p : Collisions n}
    {p' : Collisions n'} (h : IsClearPath ε C n p y w T) (h' : IsClearPath ε C n' p' y w T) :
    (⟨n, p⟩ : Σ n, Collisions n) = ⟨n', p'⟩ := by
  induction n generalizing n' y w T with
  | zero =>
    cases n' with
    | zero => exact congrArg _ (Subsingleton.elim _ _)
    | succ n' =>
      obtain ⟨hs, hsT, hm, -, hc, -⟩ := h'
      have := h _ ⟨hs, hsT.le⟩ _ hc
      rw [sub_sub_cancel, radiusSq_smul_normal ε hm] at this
      exact absurd this (lt_irrefl _)
  | succ n ih =>
    cases n' with
    | zero =>
      obtain ⟨hs, hsT, hm, -, hc, -⟩ := h
      have := h' _ ⟨hs, hsT.le⟩ _ hc
      rw [sub_sub_cancel, radiusSq_smul_normal ε hm] at this
      exact absurd this (lt_irrefl _)
    | succ n' =>
      obtain ⟨hs, hsT, hm, -, hc, hb, hat, htail⟩ := h
      obtain ⟨hs', hsT', hm', -, hc', hb', hat', htail'⟩ := h'
      have hstop : (p 0).1 = (p' 0).1 := by
        rcases lt_trichotomy (p 0).1 (p' 0).1 with hlt | heq | hlt
        · have := hb' _ ⟨hs, hlt⟩ _ hc
          rw [sub_sub_cancel, radiusSq_smul_normal ε hm] at this
          exact absurd this (lt_irrefl _)
        · exact heq
        · have := hb _ ⟨hs', hlt⟩ _ hc'
          rw [sub_sub_cancel, radiusSq_smul_normal ε hm'] at this
          exact absurd this (lt_irrefl _)
      have hmm : (p 0).2 = (p' 0).2 := by
        have hcc : y + (p 0).1 • w - ε • (p 0).2 = y + (p' 0).1 • w - ε • (p' 0).2 := by
          by_contra hne
          have := hat' _ hc hne
          rw [← hstop, sub_sub_cancel, radiusSq_smul_normal ε hm] at this
          exact lt_irrefl _ this
        rw [hstop] at hcc
        exact smul_right_injective Space3 hε.ne' (sub_right_inj.1 hcc)
      have hp0 : p 0 = p' 0 := Prod.ext hstop hmm
      rw [← hp0] at htail'
      have := ih htail htail'
      obtain ⟨hn, hq⟩ := Sigma.mk.inj_iff.1 this
      subst hn
      refine congrArg _ ?_
      rw [← Fin.cons_self_tail p, ← Fin.cons_self_tail p', hp0, eq_of_heq hq]

/-! ## The centres determine the collisions -/

theorem injOn_centres (hε : 0 < ε) (n : ℕ) (y w : Space3) (T : ℝ) :
    InjOn (fun p => centres ε n p y w) {p | IsAdmissible n p w T} := by
  induction n generalizing y w T with
  | zero => exact fun p _ q _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro p hp q hq h
    obtain ⟨hs, hm, hwm, ha⟩ := hp
    obtain ⟨hs', hm', hwm', ha'⟩ := hq
    have h0 : y + (p 0).1 • w - ε • (p 0).2 = y + (q 0).1 • w - ε • (q 0).2 := by
      simpa [centres] using congrFun h 0
    set d := (p 0).1 - (q 0).1 with hd
    have hdw : d • w = ε • (p 0).2 - ε • (q 0).2 := by
      rw [hd, sub_smul]
      have h1 : y + (p 0).1 • w - ε • (p 0).2 - (y + (q 0).1 • w - ε • (q 0).2) = 0 :=
        sub_eq_zero.2 h0
      rw [← sub_eq_zero, ← h1]
      abel
    have h1 := congrArg (fun v => v ⬝ᵥ (p 0).2) hdw
    have h2 := congrArg (fun v => v ⬝ᵥ (q 0).2) hdw
    simp only [smul_dotProduct, sub_dotProduct, smul_eq_mul, hm, hm',
      dotProduct_comm (q 0).2 (p 0).2] at h1 h2
    have h3 : d * (w ⬝ᵥ (p 0).2 + w ⬝ᵥ (q 0).2) = 0 := by linear_combination h1 + h2
    have hd0 : d = 0 := (mul_eq_zero.1 h3).resolve_right (by linarith)
    have hstop : (p 0).1 = (q 0).1 := sub_eq_zero.1 hd0
    have hmm : (p 0).2 = (q 0).2 := by
      rw [hd0, zero_smul] at hdw
      exact smul_right_injective Space3 hε.ne' (sub_eq_zero.1 hdw.symm)
    have hp0 : p 0 = q 0 := Prod.ext hstop hmm
    have htail : Fin.tail p = Fin.tail q := by
      rw [← hp0] at ha'
      refine ih (y + (p 0).1 • w) (reflect (p 0).2 w) (T - (p 0).1) ha ha' (funext fun j => ?_)
      have := congrFun h j.succ
      simp only [centres, Fin.cons_succ] at this
      rw [← hp0] at this
      exact this
    rw [← Fin.cons_self_tail p, ← Fin.cons_self_tail q, hp0, htail]

/-! ## The tube around a path -/

theorem not_segmentClear_subset_capsule {s : ℝ} (hs : 0 ≤ s) :
    {x | ¬SegmentClear ε y (s • w) x} ⊆ capsule ε s y w := by
  intro x hx
  simp only [mem_ofPred_eq, SegmentClear, not_forall, not_lt] at hx
  obtain ⟨τ, hτ, h⟩ := hx
  refine ⟨τ * s, ⟨mul_nonneg hτ.1 hs, mul_le_of_le_one_left hs hτ.2⟩, ?_⟩
  rw [← smul_smul, show x - (y + τ • s • w) = -(y + τ • s • w - x) by abel]
  rwa [radiusSq_eq_dotProduct_self, neg_dotProduct_neg, ← radiusSq_eq_dotProduct_self]

theorem volume_not_avoidsPath_le (hε : 0 ≤ ε) {p : Collisions n} (ha : IsAdmissible n p w T)
    (hT : 0 ≤ T) :
    volume {x | ¬AvoidsPath ε n p y w T x}
      ≤ ENNReal.ofReal (π * ε ^ 2 * (radius w * T + 2 * (n + 1) * ε)) := by
  induction n generalizing y w T with
  | zero =>
    refine (measure_mono (not_segmentClear_subset_capsule hT)).trans
      ((volume_capsule_le hε y w).trans_eq ?_)
    simp
  | succ n ih =>
    obtain ⟨hs, hm, -, ha'⟩ := ha
    have hsub : {x | ¬AvoidsPath ε (n + 1) p y w T x}
        ⊆ capsule ε (p 0).1 y w ∪ {x | ¬AvoidsPath ε n (Fin.tail p) (y + (p 0).1 • w)
          (reflect (p 0).2 w) (T - (p 0).1) x} := by
      intro x hx
      by_cases h : SegmentClear ε y ((p 0).1 • w) x
      · exact Or.inr fun h' => hx ⟨h, h'⟩
      · exact Or.inl (not_segmentClear_subset_capsule hs.1.le h)
    have hsT : 0 ≤ T - (p 0).1 := by linarith [hs.2]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add (volume_capsule_le hε y w) (ih ha' hsT)).trans_eq ?_
    have h1 : 0 ≤ π * ε ^ 2 := mul_nonneg pi_pos.le (sq_nonneg _)
    have hr := radius_nonneg w
    rw [radius_reflect hm, ← ENNReal.ofReal_add
      (mul_nonneg h1 (add_nonneg (mul_nonneg hr hs.1.le) (by linarith)))
      (mul_nonneg h1 (add_nonneg (mul_nonneg hr hsT)
        (mul_nonneg (mul_nonneg zero_le_two (by positivity)) hε)))]
    congr 1
    push_cast
    ring

/-! ## The change of variables -/

/-- The product of `k (w·m)₋` over the collisions, for durations within `T`. -/
noncomputable def collisionDensity (k : ℝ) : (n : ℕ) → Collisions n → Space3 → ℝ → ℝ≥0∞
  | 0, _, _, _ => 1
  | n + 1, p, w, T => (Ioo 0 T).indicator (fun s => ENNReal.ofReal (k * -(w ⬝ᵥ (p 0).2))
      * collisionDensity k n (Fin.tail p) (reflect (p 0).2 w) (T - s)) (p 0).1

theorem measurable_collisionDensity (k : ℝ) (n : ℕ) :
    Measurable fun q : Collisions n × Space3 × ℝ => collisionDensity k n q.1 q.2.1 q.2.2 := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [collisionDensity, indicator_apply]
    have h0 : Measurable fun q : Collisions (n + 1) × Space3 × ℝ => q.1 0 :=
      (measurable_pi_apply 0).comp measurable_fst
    have hw : Measurable fun q : Collisions (n + 1) × Space3 × ℝ => q.2.1 := by fun_prop
    have ht : Measurable fun q : Collisions (n + 1) × Space3 × ℝ => q.2.2 := by fun_prop
    refine Measurable.ite ((measurableSet_lt measurable_const h0.fst).inter
      (measurableSet_lt h0.fst ht)) (Measurable.fun_mul ?_ ?_) measurable_const
    · exact ((measurable_dotProduct_space3 hw h0.snd).neg.const_mul k).ennreal_ofReal
    · exact ih.comp ((measurable_fin_tail.comp measurable_fst).prodMk
        ((measurable_reflect_comp h0.snd hw).prodMk (ht.sub h0.fst)))

/-- **The change of variables** from the centres of the spheres to the collision sequences: the
Jacobian is the product of `ε² (w·m)₋`. -/
theorem lintegral_centres_ge (hε : 0 < ε) (n : ℕ) {w : Space3} (hw : w ≠ 0) (y : Space3) (T : ℝ)
    {g : (Fin n → Space3) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, collisionDensity (ε ^ 2) n p w T * g (centres ε n p y w) ∂collisionMeasure n
      ≤ ∫⁻ c, g c := by
  induction n generalizing y w T with
  | zero =>
    have : ∀ c : Fin 0 → Space3, g c = g Fin.elim0 := fun c =>
      congrArg g (Subsingleton.elim _ _)
    simp only [collisionDensity, one_mul]
    rw [lintegral_congr fun p => this _, lintegral_congr this, lintegral_const, lintegral_const,
      collisionMeasure, volume_pi, Measure.pi_univ, Measure.pi_univ]
    simp
  | succ n ih =>
    -- split off the first centre
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Space3) 0).symm
    have hg' : Measurable fun z : Space3 × (Fin n → Space3) => g (Fin.cons z.1 z.2) := by
      refine hg.comp (measurable_pi_iff.2 fun i => ?_)
      induction i using Fin.cases with
      | zero => simpa using measurable_fst
      | succ j =>
        simp only [Fin.cons_succ]
        exact (measurable_pi_apply j).comp measurable_snd
    have hsplit : ∫⁻ c, g c = ∫⁻ c₁, ∫⁻ r, g (Fin.cons c₁ r) := by
      rw [← hmp.lintegral_comp hg, show (volume : Measure (Space3 × (Fin n → Space3)))
        = (volume : Measure Space3).prod volume from rfl]
      have hgm : AEMeasurable (fun z : Space3 × (Fin n → Space3) =>
          g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Space3) 0).symm z))
          ((volume : Measure Space3).prod volume) :=
        (hg.comp (MeasurableEquiv.measurable _)).aemeasurable
      refine (lintegral_prod _ hgm).trans ?_
      refine lintegral_congr fun c₁ => lintegral_congr fun r => congrArg g ?_
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.insertNth_zero']
    set G : Space3 → ℝ≥0∞ := fun c₁ => ∫⁻ r, g (Fin.cons c₁ r) with hG
    have hGm : Measurable G := hg'.lintegral_prod_right'
    rw [hsplit]
    refine le_trans ?_ (lintegral_sweep_le hw hε y hGm)
    have hm : Measurable fun p : Collisions (n + 1) =>
        collisionDensity (ε ^ 2) (n + 1) p w T * g (centres ε (n + 1) p y w) :=
      ((measurable_collisionDensity _ (n + 1)).comp (by fun_prop : Measurable
        fun p : Collisions (n + 1) => (p, w, T))).fun_mul (hg.comp
          (measurable_centres ε _ measurable_id measurable_const measurable_const))
    rw [lintegral_collisionMeasure_succ hm, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ Ioo 0 T
    · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs.1)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hmm
      have hw' : reflect m w ≠ 0 := reflect_ne_zero hmm hw
      have hgc : Measurable fun r : Fin n → Space3 => g (Fin.cons (y + s • w - ε • m) r) :=
        hg'.comp measurable_prodMk_left
      have hrec := ih hw' (y + s • w) (T - s) hgc
      have hd : ∀ q : Collisions n, collisionDensity (ε ^ 2) (n + 1) (Fin.cons (s, m) q) w T
          * g (centres ε (n + 1) (Fin.cons (s, m) q) y w)
          = ENNReal.ofReal (ε ^ 2 * -(w ⬝ᵥ m))
            * (collisionDensity (ε ^ 2) n q (reflect m w) (T - s)
              * g (Fin.cons (y + s • w - ε • m) (centres ε n q (y + s • w) (reflect m w)))) := by
        intro q
        simp only [collisionDensity, centres, Fin.cons_zero, Fin.tail_cons, indicator_of_mem hs,
          mul_assoc]
      rw [lintegral_congr hd, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right hrec _
    · have h0 : ∀ m : Space3, ∫⁻ q, collisionDensity (ε ^ 2) (n + 1) (Fin.cons (s, m) q) w T
          * g (centres ε (n + 1) (Fin.cons (s, m) q) y w) ∂collisionMeasure n = 0 := by
        intro m
        rw [← lintegral_zero (μ := collisionMeasure n)]
        refine lintegral_congr fun q => ?_
        simp only [collisionDensity, Fin.cons_zero, indicator_of_notMem hs, zero_mul]
      rw [lintegral_congr h0, lintegral_zero]
      exact zero_le

end PhysicsMath.StatisticalMechanics.LorentzGas
