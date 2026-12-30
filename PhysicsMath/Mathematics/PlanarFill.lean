module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Ring
public import PhysicsMath.Mathematics.PlanarContours

/-!
# The contour around a connected set with its holes filled

Let `K` be a finite connected set of points of `ℤ²` that contains the origin, and `S` the set `K`
together with its holes. The bonds that leave `S` form one contour around the origin, those of
them along which one leaves `S` in a positive coordinate direction start in `K`, and they are
exactly half of the contour. This is what is needed for a contour argument for directed
percolation. Pure combinatorics; no physical assumption is used.

## Main results
- `exists_contour_around`

## References
- R. Durrett, *Oriented Percolation in Two Dimensions*, Ann. Probab. **12**, 999 (1984)
-/

@[expose] public section

open Finset Relation

namespace PhysicsMath.Mathematics.PlanarContours

/-- A step to a neighbouring point inside `A`. -/
def StepIn (A : Set Point) (x y : Point) : Prop :=
  x ∈ A ∧ y ∈ A ∧ ∃ i, y = x + e i ∨ x = y + e i

private theorem StepIn.symm {A : Set Point} {x y : Point} (h : StepIn A x y) : StepIn A y x :=
  ⟨h.2.1, h.1, h.2.2.imp fun _ => Or.symm⟩

private theorem reflTransGen_symm {A : Set Point} {x y : Point}
    (h : ReflTransGen (StepIn A) x y) : ReflTransGen (StepIn A) y x := by
  have : Std.Symm (StepIn A) := ⟨fun _ _ => StepIn.symm⟩
  exact Std.Symm.symm _ _ h

private theorem reflTransGen_mono {A B : Set Point} (hAB : A ⊆ B) {x y : Point}
    (h : ReflTransGen (StepIn A) x y) : ReflTransGen (StepIn B) x y :=
  ReflTransGen.mono (fun _ _ h => ⟨hAB h.1, hAB h.2.1, h.2.2⟩) _ _ h

/-- One can walk along a coordinate line that lies in `A`. -/
private theorem reflTransGen_line {A : Set Point} (x : Point) (i : Fin 2)
    (h : ∀ t : ℤ, x + t • e i ∈ A) (n : ℤ) : ReflTransGen (StepIn A) x (x + n • e i) := by
  have step : ∀ t : ℤ, StepIn A (x + t • e i) (x + (t + 1) • e i) := fun t =>
    ⟨h t, h (t + 1), i, Or.inl (by rw [add_smul, one_smul, add_assoc])⟩
  induction n using Int.induction_on with
  | zero => rw [zero_smul, add_zero]
  | succ n ih => exact ih.tail (step n)
  | pred n ih =>
    refine ih.tail (StepIn.symm ?_)
    have := step (-(n : ℤ) - 1)
    rwa [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at this

private theorem point_add_smul (x : Point) (i : Fin 2) (t : ℤ) :
    x + t • e i = Function.update x i (x i + t) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [e]
  · simp [e, h]

/-- One can move one coordinate to any value if the other one keeps the line in `A`. -/
private theorem reflTransGen_update {A : Set Point} (x : Point) (i : Fin 2)
    (h : ∀ y : Point, (∀ j ≠ i, y j = x j) → y ∈ A) (v : ℤ) :
    ReflTransGen (StepIn A) x (Function.update x i v) := by
  have := reflTransGen_line (A := A) x i (fun t => h _ fun j hj => by
    rw [point_add_smul, Function.update_of_ne hj]) (v - x i)
  rwa [point_add_smul, add_sub_cancel] at this

/-- Finitely many points lie in a box. -/
private theorem exists_box (K : Finset Point) : ∃ M : ℕ, ∀ y ∈ K, ∀ i, |y i| ≤ (M : ℤ) := by
  refine ⟨K.sup fun x => univ.sup fun i => (x i).natAbs, fun y hy i => ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (le_sup (f := fun j => (y j).natAbs) (mem_univ i)).trans
    (le_sup (f := fun x : Point => univ.sup fun j => (x j).natAbs) hy)

/-- All points outside a box that contains `K` are connected in the complement of `K`. -/
private theorem reflTransGen_far {K : Finset Point} {M : ℤ} (hM : ∀ y ∈ K, ∀ i, |y i| ≤ M)
    (hM0 : 0 ≤ M) {x : Point} (hx : ¬∀ i, |x i| ≤ M) :
    ReflTransGen (StepIn (↑K)ᶜ) x ![M + 1, 0] := by
  have out : ∀ (y : Point) (j : Fin 2), M < |y j| → y ∈ ((↑K : Set Point))ᶜ := fun y j h hy =>
    (hM y hy j).not_gt h
  have big : M < |M + 1| := by
    rw [abs_of_nonneg (by omega)]
    omega
  -- move coordinate `i` while the other one, `j`, is large
  have move : ∀ (y : Point) (i j : Fin 2), j ≠ i → M < |y j| → ∀ v,
      ReflTransGen (StepIn (↑K)ᶜ) y (Function.update y i v) := fun y i j hj h v =>
    reflTransGen_update y i (fun z hz => out z j (by rwa [hz j hj])) v
  have finish : ∀ y : Point, M < |y 1| → ReflTransGen (StepIn (↑K)ᶜ) y ![M + 1, 0] := by
    intro y hy
    refine (move y 0 1 (by decide) hy (M + 1)).trans ?_
    have h0 : M < |Function.update y 0 (M + 1) 0| := by simpa using big
    have e1 : Function.update (Function.update y 0 (M + 1)) 1 0 = ![M + 1, 0] := by
      funext k
      fin_cases k <;> simp
    exact e1 ▸ move _ 1 0 (by decide) h0 0
  by_cases h1 : M < |x 1|
  · exact finish x h1
  have h0 : M < |x 0| := by
    refine not_le.1 fun h0 => hx fun i => ?_
    fin_cases i
    exacts [h0, not_lt.1 h1]
  exact (move x 1 0 (by decide) h0 (M + 1)).trans (finish _ (by simpa using big))

/-- **A finite set with its holes filled**: `S ⊇ K` such that `S` and its complement are
connected, and one leaves `S` in a positive direction only from points of `K`. -/
private theorem exists_filled {K : Finset Point} (h0 : (0 : Point) ∈ K)
    (hK : ∀ x ∈ K, ReflTransGen (StepIn ↑K) 0 x) :
    ∃ (S : Finset Point) (z : Point), (0 : Point) ∈ S ∧ z ∉ S
      ∧ (∀ x ∈ S, ReflTransGen (StepIn ↑S) 0 x)
      ∧ (∀ x ∉ S, ReflTransGen (StepIn (↑S)ᶜ) z x)
      ∧ ∀ x ∈ S, ∀ i, x + e i ∉ S → x ∈ K ∧ x + e i ∉ K := by
  obtain ⟨M, hM⟩ := exists_box K
  set z : Point := ![(M : ℤ) + 1, 0] with hz
  set U : Set Point := {x | ReflTransGen (StepIn (↑K)ᶜ) z x} with hU
  have hzK : z ∉ K := fun h => by
    have := (le_abs_self _).trans (hM z h 0)
    simp [hz] at this
  have hUK : ∀ x ∈ U, x ∉ K := fun x hx => by
    induction hx with
    | refl => exact hzK
    | tail _ h _ => exact h.2.1
  have hfin : (Uᶜ).Finite := by
    refine (Set.Finite.pi' (t := fun _ : Fin 2 => Set.Icc (-(M : ℤ)) M)
      fun _ => Set.finite_Icc _ _).subset fun x hx i => ?_
    refine abs_le.1 (by_contra fun hc => hx ?_)
    exact reflTransGen_symm (reflTransGen_far hM (Int.natCast_nonneg M) fun h => hc (h i))
  set S : Finset Point := hfin.toFinset with hS
  have hmem : ∀ x, x ∈ S ↔ x ∉ U := fun x => hfin.mem_toFinset
  have hKS : (↑K : Set Point) ⊆ ↑S := fun x hx => (hmem x).2 fun h => hUK x h hx
  have hcompl : ((↑S : Set Point))ᶜ = U := by
    ext x
    rw [Set.mem_compl_iff, mem_coe, hmem, not_not]
  have hleave : ∀ x ∈ S, ∀ y ∈ U, (∃ i, y = x + e i ∨ x = y + e i) → x ∈ K :=
    fun x hx y hy hadj => by_contra fun hxK => (hmem x).1 hx
      (ReflTransGen.tail hy ⟨hUK y hy, hxK, (StepIn.symm (A := Set.univ)
        ⟨trivial, trivial, hadj⟩).2.2⟩)
  refine ⟨S, z, hKS h0, fun h => (hmem z).1 h ReflTransGen.refl, fun x hx => ?_,
    fun x hx => ?_, fun x hx i hi => ?_⟩
  · have path : ReflTransGen (StepIn Set.univ) x 0 := by
      have a := reflTransGen_update (A := Set.univ) x 0 (fun _ _ => trivial) 0
      have b := reflTransGen_update (A := Set.univ) (Function.update x 0 0) 1
        (fun _ _ => trivial) 0
      have e0 : Function.update (Function.update x 0 0) 1 0 = (0 : Point) := by
        funext k
        fin_cases k <;> simp
      exact a.trans (e0 ▸ b)
    refine reflTransGen_symm ?_
    induction path using ReflTransGen.head_induction_on with
    | refl => exact ReflTransGen.refl
    | @head a c hac _ ih =>
      by_cases haK : a ∈ K
      · exact reflTransGen_symm (reflTransGen_mono hKS (hK a haK))
      have hcS : c ∈ S := (hmem c).2 fun hc => haK (hleave a hx c hc hac.2.2)
      exact ReflTransGen.head ⟨hx, hcS, hac.2.2⟩ (ih hcS)
  · have hxU : x ∈ U := by_contra fun h => hx ((hmem x).2 h)
    rw [hcompl]
    have key : ∀ y, ReflTransGen (StepIn (↑K)ᶜ) z y → ReflTransGen (StepIn U) z y := by
      intro y hy
      induction hy with
      | refl => exact ReflTransGen.refl
      | tail h1 h2 ih => exact ih.tail ⟨h1, h1.tail h2, h2.2.2⟩
    exact key x hxU
  · have hiU : x + e i ∈ U := by_contra fun h => hi ((hmem _).2 h)
    exact ⟨hleave x hx _ hiU ⟨i, Or.inl rfl⟩, hUK _ hiU⟩

/-- The bonds with exactly one end in `S`. -/
private def boundary (S : Finset Point) : Finset Edge :=
  (univ.biUnion fun i => S.image (fun x => (x, i)) ∪ S.image (fun x => (x - e i, i))).filter
    fun b => ¬(b.1 ∈ S ↔ b.1 + e b.2 ∈ S)

private theorem mem_boundary {S : Finset Point} {b : Edge} :
    b ∈ boundary S ↔ ¬(b.1 ∈ S ↔ b.1 + e b.2 ∈ S) := by
  rw [boundary, mem_filter, and_iff_right_iff_imp]
  intro h
  refine mem_biUnion.2 ⟨b.2, mem_univ _, mem_union.2 ?_⟩
  by_cases h1 : b.1 ∈ S
  · exact Or.inl (mem_image.2 ⟨b.1, h1, rfl⟩)
  have h2 : b.1 + e b.2 ∈ S := by_contra fun h2 => h (iff_of_false h1 h2)
  exact Or.inr (mem_image.2 ⟨_, h2, by simp⟩)

/-- The sign that is `-1` on `S`. -/
private def setSign (S : Finset Point) (x : Point) : ℤˣ := if x ∈ S then -1 else 1

private theorem bondSign_boundary (S : Finset Point) (b : Edge) :
    bondSign (boundary S) b = setSign S b.1 * setSign S (b.1 + e b.2) := by
  unfold bondSign setSign
  simp only [mem_boundary]
  by_cases h1 : b.1 ∈ S <;> by_cases h2 : b.1 + e b.2 ∈ S <;> simp [h1, h2]

private theorem isEvenBondSet_boundary (S : Finset Point) :
    IsEvenBondSet (boundary S) := fun q => by
  have h1 : q ≠ q + e 1 := fun h => by simpa using congrFun h 1
  have h0 : q ≠ q + e 0 := fun h => by simpa using congrFun h 0
  have hcomm : q + e 0 + e 1 = q + e 1 + e 0 := add_right_comm _ _ _
  rw [plaquette, prod_insert (by simp [h1]), prod_insert (by simp), prod_insert (by simp [h0]),
    Finset.prod_singleton]
  simp only [bondSign_boundary, hcomm]
  generalize setSign S q = a
  generalize setSign S (q + e 0) = b
  generalize setSign S (q + e 1) = c
  generalize setSign S (q + e 1 + e 0) = f
  rcases Int.units_eq_one_or a with rfl | rfl <;>
  rcases Int.units_eq_one_or b with rfl | rfl <;>
  rcases Int.units_eq_one_or c with rfl | rfl <;>
  rcases Int.units_eq_one_or f with rfl | rfl <;> decide

/-- A function that does not change along the bonds inside `A` is constant on connected parts. -/
private theorem eq_of_reflTransGen {A : Set Point} {f : Point → ℤˣ}
    (hf : ∀ x i, x ∈ A → x + e i ∈ A → f (x + e i) = f x) {x y : Point}
    (h : ReflTransGen (StepIn A) x y) : f y = f x := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hc, i, rfl | rfl⟩ := hbc
    · rw [hf b i hb hc, ih]
    · rw [← hf c i hc hb, ih]

/-- The function that changes sign across the boundary of `S` is the sign of `S`. -/
private theorem insideSign_boundary (S : Finset Point) (x : Point) :
    insideSign (boundary S) x = setSign S x := by
  have heven := isEvenBondSet_boundary S
  set f : Point → ℤˣ := fun y => insideSign (boundary S) y * setSign S y with hf
  have hstep : ∀ y i, f (y + e i) = f y := fun y i => by
    have h := insideSign_mul_insideSign heven (y, i)
    rw [bondSign_boundary] at h
    simp only [hf]
    revert h
    generalize insideSign (boundary S) y = a
    generalize insideSign (boundary S) (y + e i) = b
    generalize setSign S y = c
    generalize setSign S (y + e i) = d
    rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;>
    rcases Int.units_eq_one_or d with rfl | rfl <;> decide
  -- far away both signs are `1`
  obtain ⟨M, hM⟩ := exists_box ((boundary S).image (fun b => b.1) ∪ S)
  set z : Point := ![(M : ℤ) + 1, 0] with hz
  have hfar : ¬∀ i, |z i| ≤ (M : ℤ) := fun h => by
    have := (le_abs_self _).trans (h 0)
    simp [hz] at this
  have hfz : f z = 1 := by
    have h1 : insideSign (boundary S) z = 1 := insideSign_eq_one_of_outside heven (N := M)
      (fun b hb => Or.inl (hM _ (mem_union_left _ (mem_image_of_mem _ hb)))) hfar
    have h2 : setSign S z = 1 := ite_eq_right fun h => hfar (hM _ (mem_union_right _ h))
    simp only [hf, h1, h2, mul_one]
  have hfx : f x = f z := by
    have a := reflTransGen_update (A := Set.univ) z 0 (fun _ _ => trivial) (x 0)
    have b := reflTransGen_update (A := Set.univ) (Function.update z 0 (x 0)) 1
      (fun _ _ => trivial) (x 1)
    have e0 : Function.update (Function.update z 0 (x 0)) 1 (x 1) = x := by
      funext k
      fin_cases k <;> simp
    exact eq_of_reflTransGen (fun y i _ _ => hstep y i) (a.trans (e0 ▸ b))
  have h := hfx.trans hfz
  simp only [hf] at h
  exact (mul_eq_one_iff_eq_inv.1 h).trans (Int.units_inv_eq_self _)

/-- One leaves a finite set as often as one enters it: exactly half of the boundary bonds have
their lower end inside. -/
private theorem two_mul_card_boundary_filter (S : Finset Point) :
    2 * #((boundary S).filter fun b => b.1 ∈ S) = #(boundary S) := by
  have key : #((boundary S).filter fun b => b.1 ∈ S)
      = #((boundary S).filter fun b => b.1 ∉ S) := by
    have split : ∀ p : Edge → Prop, ∀ [DecidablePred p], #((boundary S).filter p)
        = ∑ i, #(((boundary S).filter p).filter fun b => b.2 = i) := fun p _ =>
      card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    rw [split, split]
    refine sum_congr rfl fun i _ => ?_
    have hout : #(((boundary S).filter fun b => b.1 ∈ S).filter fun b => b.2 = i)
        = #(S.filter fun x => x + e i ∉ S) := by
      refine card_nbij' (fun b => b.1) (fun x => (x, i)) (fun b hb => ?_) (fun x hx => ?_)
        (fun b hb => ?_) fun x _ => rfl
      · simp only [coe_filter, mem_filter, mem_boundary, Set.mem_ofPred_eq] at hb ⊢
        obtain ⟨⟨h, h1⟩, rfl⟩ := hb
        exact ⟨h1, fun h2 => h (iff_of_true h1 h2)⟩
      · simp only [coe_filter, mem_filter, mem_boundary, Set.mem_ofPred_eq] at hx ⊢
        exact ⟨⟨fun h => hx.2 (h.1 hx.1), hx.1⟩, trivial⟩
      · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hb
        rw [← hb.2]
    have hin : #(((boundary S).filter fun b => b.1 ∉ S).filter fun b => b.2 = i)
        = #(S.filter fun x => x - e i ∉ S) := by
      refine card_nbij' (fun b => b.1 + e i) (fun x => (x - e i, i)) (fun b hb => ?_)
        (fun x hx => ?_) (fun b hb => ?_) fun x _ => sub_add_cancel _ _
      · simp only [coe_filter, mem_filter, mem_boundary, Set.mem_ofPred_eq] at hb ⊢
        obtain ⟨⟨h, h1⟩, rfl⟩ := hb
        refine ⟨by_contra fun h2 => h (iff_of_false h1 h2), ?_⟩
        rwa [add_sub_cancel_right]
      · simp only [coe_filter, mem_filter, mem_boundary, Set.mem_ofPred_eq,
          sub_add_cancel] at hx ⊢
        exact ⟨⟨fun h => hx.2 (h.2 hx.1), hx.2⟩, trivial⟩
      · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hb
        obtain ⟨y, j⟩ := b
        obtain rfl : j = i := hb.2
        simp
    -- both count the points of `S` minus those with their neighbour in `S`
    rw [hout, hin]
    have shift : #(S.filter fun x => x + e i ∈ S) = #(S.filter fun x => x - e i ∈ S) := by
      refine card_nbij' (· + e i) (· - e i) (fun x hx => ?_) (fun x hx => ?_)
        (fun x _ => add_sub_cancel_right _ _) fun x _ => sub_add_cancel _ _
      · simp only [coe_filter, Set.mem_ofPred_eq, add_sub_cancel_right] at hx ⊢
        exact ⟨hx.2, hx.1⟩
      · simp only [coe_filter, Set.mem_ofPred_eq, sub_add_cancel] at hx ⊢
        exact ⟨hx.2, hx.1⟩
    have h1 := card_filter_add_card_filter_not (s := S) fun x => x + e i ∈ S
    have h2 := card_filter_add_card_filter_not (s := S) fun x => x - e i ∈ S
    omega
  have := card_filter_add_card_filter_not (s := boundary S) fun b => b.1 ∈ S
  omega

/-- **The contour around a finite connected set.** There is a contour of which exactly half of the
bonds point out of its inside in a positive coordinate direction, and these lead from a point of
`K` to a point outside `K`. -/
theorem exists_contour_around {K : Finset Point} (h0 : (0 : Point) ∈ K)
    (hK : ∀ x ∈ K, ReflTransGen (StepIn ↑K) 0 x) :
    ∃ C : Finset Edge, C ∈ contours #C
      ∧ 2 * #(C.filter fun b => insideSign C b.1 = -1) = #C
      ∧ ∀ b ∈ C.filter (fun b => insideSign C b.1 = -1), b.1 ∈ K ∧ b.1 + e b.2 ∉ K := by
  obtain ⟨S, z, h0S, hzS, hS, hSc, hexit⟩ := exists_filled h0 hK
  have hin : insideSign (boundary S) 0 = -1 := by
    rw [insideSign_boundary, setSign, ite_eq_left h0S]
  obtain ⟨C, hCB, hC, hC0, hcont⟩ := exists_contour (isEvenBondSet_boundary S) hin
  -- a contour inside the boundary is the whole boundary
  have hconst : ∀ x i, (x ∈ S ↔ x + e i ∈ S) → insideSign C (x + e i) = insideSign C x := by
    intro x i h
    have hb : (x, i) ∉ C := fun hb => mem_boundary.1 (hCB hb) h
    have := insideSign_mul_insideSign hC (x, i)
    rw [bondSign, ite_eq_right hb, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at this
    exact this.symm
  have hsign : ∀ x, insideSign C x = setSign S x := by
    intro x
    unfold setSign
    split_ifs with hx
    · rw [eq_of_reflTransGen (A := ↑S) (fun y i h1 h2 => hconst y i (iff_of_true h1 h2))
        (hS x hx), hC0]
    · have hA : ∀ y i, y ∈ (↑S : Set Point)ᶜ → y + e i ∈ (↑S : Set Point)ᶜ →
          insideSign C (y + e i) = insideSign C y := fun y i h1 h2 =>
        hconst y i (iff_of_false h1 h2)
      obtain ⟨M, hM⟩ := exists_box (C.image (fun b => b.1) ∪ S)
      set w : Point := ![(M : ℤ) + 1, 0] with hw
      have hfar : ¬∀ i, |w i| ≤ (M : ℤ) := fun h => by
        have h' := (le_abs_self _).trans (h 0)
        simp [hw] at h'
      have h1 : insideSign C w = 1 := insideSign_eq_one_of_outside hC (N := M)
        (fun b hb => Or.inl (hM _ (mem_union_left _ (mem_image_of_mem _ hb)))) hfar
      have hwS : w ∉ S := fun h => hfar (hM _ (mem_union_right _ h))
      rw [eq_of_reflTransGen hA (hSc x hx), ← eq_of_reflTransGen hA (hSc w hwS), h1]
  have hCeq : C = boundary S := by
    refine hCB.antisymm fun b hb => by_contra fun hbC => mem_boundary.1 hb ?_
    have := insideSign_mul_insideSign hC b
    rw [bondSign, ite_eq_right hbC, hsign, hsign] at this
    unfold setSign at this
    split_ifs at this with h1 h2 h2
    exacts [iff_of_true h1 h2, absurd this (by decide), absurd this (by decide),
      iff_of_false h1 h2]
  have hfilter : C.filter (fun b => insideSign C b.1 = -1)
      = (boundary S).filter fun b => b.1 ∈ S := by
    rw [filter_congr fun b _ => show insideSign C b.1 = -1 ↔ b.1 ∈ S by
      rw [hsign, setSign]
      split_ifs with h
      · simp [h]
      · simp [h], hCeq]
  refine ⟨C, hcont, ?_, fun b hb => ?_⟩
  · rw [hfilter, hCeq, two_mul_card_boundary_filter]
  · rw [hfilter, mem_filter, mem_boundary] at hb
    exact hexit _ hb.2 _ fun h => hb.1 (iff_of_true hb.2 h)

end PhysicsMath.Mathematics.PlanarContours
