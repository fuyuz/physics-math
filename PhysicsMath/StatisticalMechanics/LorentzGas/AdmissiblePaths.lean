module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Order.Compact
public import PhysicsMath.StatisticalMechanics.LorentzGas.RandomFlight

/-!
# Predicates on collision sequences

A segment of a path that stays clear of a sphere, and the conditions on the collision times and
normals of the random flight under which no sphere gets in the way (`IsGoodPath`), with their
measurability. What these conditions give is in `GoodPaths.lean`.

## Physical assumptions
Those of `Postulates.lean`: a particle among fixed hard spheres.

## Main definitions
- `SegmentClear`, `AvoidsPath`, `AvoidsLater`, `IsAdmissible`, `IsGoodPath`

## Main results
- `isOpen_segmentClear`, `measurableSet_isAdmissible`, `measurableSet_isGoodPath`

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

end PhysicsMath.StatisticalMechanics.LorentzGas
