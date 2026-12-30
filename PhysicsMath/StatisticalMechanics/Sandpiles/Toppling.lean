module

public import PhysicsMath.Mathematics.ChainedDominantMatrix

/-!
# Sandpiles: the rule of toppling

Grains lie on a finite set of sites. A site with too many grains topples: it loses `Δ x x` grains
and every other site `y` receives `-Δ x y` of them. The matrix `Δ` is the toppling matrix of the
abelian sandpile model of Bak, Tang and Wiesenfeld in the general form of Dhar. It need not be
symmetric.

## Physical assumptions
The rule of toppling is an input that describes a model, not a law of nature: no toppling creates
grains (`rowSum_nonneg`), and from every site grains can find their way out of the system
(`chain`). A configuration is a number of grains on every site. That real piles of sand,
earthquakes or other systems behave like this model is not claimed.

## Main definitions
- `IsTopplingMatrix Δ`, `IsStable Δ η`, `topple Δ η v`, `IsLegal Δ η l`
- `green Δ = Δ⁻¹` and `meanSize Δ = green Δ *ᵥ 1`

## Main results
- `IsTopplingMatrix.det_pos`, `IsTopplingMatrix.green_nonneg`, `IsTopplingMatrix.meanSize_pos`
- `IsLegal.length_le`: every legal sequence of topplings has at most `∑ η x * meanSize Δ x`
  entries
- `IsLegal.exists_le_topple`: among the sites that have toppled, one has at least as many grains
  as it has received from the others
- `exists_isLegal_of_burns`: a set of sites that can be burnt can be toppled, each site once

## References
- P. Bak, C. Tang, K. Wiesenfeld, *Self-organized criticality: An explanation of the 1/f noise*,
  Phys. Rev. Lett. **59**, 381 (1987)
- P. Bak, C. Tang, K. Wiesenfeld, *Self-organized criticality*, Phys. Rev. A **38**, 364 (1988)
- D. Dhar, *Self-organized critical state of sandpile automaton models*, Phys. Rev. Lett. **64**,
  1613 (1990)
- A. Björner, L. Lovász, P. W. Shor, *Chip-firing Games on Graphs*, Eur. J. Comb. **12**, 283 (1991)
-/

@[expose] public section

open Finset Matrix
open PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.Sandpiles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A **toppling matrix**: `Δ x x` grains leave the site `x` when it topples, and `-Δ x y` of them
arrive at the site `y`. -/
structure IsTopplingMatrix (Δ : Matrix V V ℤ) : Prop where
  /-- A toppling takes no grain from another site. -/
  offDiag_nonpos : ∀ x y, x ≠ y → Δ x y ≤ 0
  /-- A toppling creates no grain; the row sum is the number of grains that leave the system. -/
  rowSum_nonneg : ∀ x, 0 ≤ ∑ y, Δ x y
  /-- Dissipation: from every site a chain of sites leads to a site that loses grains. -/
  chain : ∀ x, ∃ y, Relation.ReflTransGen (fun a b => Δ a b < 0) x y ∧ 0 < ∑ z, Δ y z

/-- The toppling matrix as a real matrix. -/
def realMatrix (Δ : Matrix V V ℤ) : Matrix V V ℝ := Δ.map (Int.cast : ℤ → ℝ)

/-- The **Green function** `Δ⁻¹`. -/
noncomputable def green (Δ : Matrix V V ℤ) : Matrix V V ℝ := (realMatrix Δ)⁻¹

/-- The row sums of the Green function. It is the mean size of the avalanches that start at a site
(`sum_mul_sum_odometer`). -/
noncomputable def meanSize (Δ : Matrix V V ℤ) : V → ℝ := green Δ *ᵥ 1

/-- A configuration is **stable** if no site can topple. -/
def IsStable (Δ : Matrix V V ℤ) (η : V → ℤ) : Prop := ∀ x, η x < Δ x x

/-- The configuration after `v x` topplings at every site `x`. -/
def topple (Δ : Matrix V V ℤ) (η v : V → ℤ) : V → ℤ := η - v ᵥ* Δ

/-- A **legal** sequence of topplings: every site in the list has enough grains when its turn
comes. -/
def IsLegal (Δ : Matrix V V ℤ) : (V → ℤ) → List V → Prop
  | _, [] => True
  | η, x :: l => Δ x x ≤ η x ∧ IsLegal Δ (η - Δ x) l

/-- How often each site occurs in a sequence of topplings. -/
def counts (l : List V) : V → ℤ := fun x => l.count x

variable {Δ : Matrix V V ℤ} {η ξ v : V → ℤ} {l l' : List V}

/-! ### The matrix -/

omit [Fintype V] [DecidableEq V] in
theorem realMatrix_apply (x y : V) : realMatrix Δ x y = (Δ x y : ℝ) := rfl

omit [DecidableEq V] in
theorem IsTopplingMatrix.isChainedDominant (hΔ : IsTopplingMatrix Δ) :
    IsChainedDominant (realMatrix Δ) := by
  have hsum : ∀ x, ∑ y, realMatrix Δ x y = ((∑ y, Δ x y : ℤ) : ℝ) := fun x => by
    simp [realMatrix_apply]
  refine ⟨fun x y h => ?_, fun x => ?_, fun x => ?_⟩
  · rw [realMatrix_apply]
    exact_mod_cast hΔ.offDiag_nonpos x y h
  · rw [hsum]
    exact_mod_cast hΔ.rowSum_nonneg x
  · obtain ⟨y, hxy, hy⟩ := hΔ.chain x
    refine ⟨y, Relation.ReflTransGen.mono (fun a b (h : Δ a b < 0) => ?_) x y hxy, ?_⟩
    · rw [realMatrix_apply]
      exact_mod_cast h
    · rw [hsum]
      exact_mod_cast hy

theorem det_realMatrix : (realMatrix Δ).det = (Δ.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det Δ).symm

/-- **The determinant of a toppling matrix is positive.** -/
theorem IsTopplingMatrix.det_pos (hΔ : IsTopplingMatrix Δ) : 0 < Δ.det := by
  have h := hΔ.isChainedDominant.det_pos
  rw [det_realMatrix] at h
  exact_mod_cast h

theorem IsTopplingMatrix.diag_pos (hΔ : IsTopplingMatrix Δ) (x : V) : 0 < Δ x x := by
  have h := hΔ.isChainedDominant.diag_pos x
  rw [realMatrix_apply] at h
  exact_mod_cast h

theorem IsTopplingMatrix.realMatrix_mul_green (hΔ : IsTopplingMatrix Δ) :
    realMatrix Δ * green Δ = 1 :=
  mul_nonsing_inv _ hΔ.isChainedDominant.isUnit_det

theorem IsTopplingMatrix.green_mul_realMatrix (hΔ : IsTopplingMatrix Δ) :
    green Δ * realMatrix Δ = 1 :=
  nonsing_inv_mul _ hΔ.isChainedDominant.isUnit_det

/-- **The Green function is nonnegative.** -/
theorem IsTopplingMatrix.green_nonneg (hΔ : IsTopplingMatrix Δ) (x y : V) : 0 ≤ green Δ x y :=
  hΔ.isChainedDominant.inv_nonneg x y

/-- The mean sizes solve `Δ s = 1`. -/
theorem IsTopplingMatrix.realMatrix_mulVec_meanSize (hΔ : IsTopplingMatrix Δ) :
    realMatrix Δ *ᵥ meanSize Δ = 1 := by
  rw [meanSize, mulVec_mulVec, hΔ.realMatrix_mul_green, one_mulVec]

theorem IsTopplingMatrix.meanSize_nonneg (hΔ : IsTopplingMatrix Δ) (x : V) : 0 ≤ meanSize Δ x :=
  sum_nonneg fun y _ => mul_nonneg (hΔ.green_nonneg x y) zero_le_one

/-- The mean size at `x` is at least `1 / Δ x x`. -/
theorem IsTopplingMatrix.one_le_diag_mul_meanSize (hΔ : IsTopplingMatrix Δ) (x : V) :
    1 ≤ (Δ x x : ℝ) * meanSize Δ x := by
  have h := congrFun hΔ.realMatrix_mulVec_meanSize x
  rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ x), Pi.one_apply] at h
  have h2 : ∑ y ∈ univ.erase x, realMatrix Δ x y * meanSize Δ y ≤ 0 := sum_nonpos fun y hy =>
    mul_nonpos_of_nonpos_of_nonneg
      (hΔ.isChainedDominant.offDiag_nonpos x y (ne_of_mem_erase hy).symm) (hΔ.meanSize_nonneg y)
  rw [← realMatrix_apply]
  linarith

theorem IsTopplingMatrix.meanSize_pos (hΔ : IsTopplingMatrix Δ) (x : V) : 0 < meanSize Δ x :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (hΔ.one_le_diag_mul_meanSize x))
    (by exact_mod_cast (hΔ.diag_pos x).le)

/-! ### Sequences of topplings -/

omit [Fintype V] in
theorem counts_nil : counts ([] : List V) = 0 := by
  funext x
  simp [counts]

omit [Fintype V] in
theorem counts_cons (x : V) (l : List V) : counts (x :: l) = Pi.single x 1 + counts l := by
  funext y
  rcases eq_or_ne y x with rfl | h
  · simp [counts, add_comm]
  · simp [counts, h, h.symm]

omit [Fintype V] in
theorem counts_append (l l' : List V) : counts (l ++ l') = counts l + counts l' := by
  funext x
  simp [counts, List.count_append]

omit [Fintype V] in
theorem counts_nonneg (l : List V) (x : V) : 0 ≤ counts l x := Int.natCast_nonneg _

omit [DecidableEq V] in
@[simp]
theorem topple_zero (η : V → ℤ) : topple Δ η 0 = η := by simp [topple]

omit [DecidableEq V] in
theorem topple_topple (η v w : V → ℤ) : topple Δ (topple Δ η v) w = topple Δ η (v + w) := by
  simp [topple, add_vecMul, sub_sub]

theorem topple_single (η : V → ℤ) (x : V) : topple Δ η (Pi.single x 1) = η - Δ x := by
  rw [topple, single_one_vecMul]
  rfl

theorem topple_counts_cons (η : V → ℤ) (x : V) (l : List V) :
    topple Δ η (counts (x :: l)) = topple Δ (η - Δ x) (counts l) := by
  rw [counts_cons, ← topple_topple, topple_single]

theorem isLegal_append :
    IsLegal Δ η (l ++ l') ↔ IsLegal Δ η l ∧ IsLegal Δ (topple Δ η (counts l)) l' := by
  induction l generalizing η with
  | nil => simp [IsLegal, counts_nil]
  | cons x l ih => simp only [List.cons_append, IsLegal, ih, topple_counts_cons, and_assoc]

omit [Fintype V] [DecidableEq V] in
/-- A legal sequence stays legal if grains are added. -/
theorem IsLegal.mono (h : IsLegal Δ η l) (hle : η ≤ ξ) : IsLegal Δ ξ l := by
  induction l generalizing η ξ with
  | nil => trivial
  | cons x l ih => exact ⟨h.1.trans (hle x), ih h.2 (sub_le_sub_right hle _)⟩

omit [Fintype V] [DecidableEq V] in
/-- A toppling keeps the numbers of grains nonnegative. -/
theorem sub_row_nonneg (hΔ : ∀ x y, x ≠ y → Δ x y ≤ 0) {x : V} (hη : 0 ≤ η)
    (hx : Δ x x ≤ η x) : 0 ≤ η - Δ x := fun y => by
  rcases eq_or_ne x y with rfl | h
  · simpa using hx
  · exact sub_nonneg.2 ((hΔ x y h).trans (hη y))

theorem IsLegal.nonneg (h : IsLegal Δ η l) (hΔ : ∀ x y, x ≠ y → Δ x y ≤ 0) (hη : 0 ≤ η) :
    0 ≤ topple Δ η (counts l) := by
  induction l generalizing η with
  | nil => simpa [counts_nil] using hη
  | cons x l ih =>
    rw [topple_counts_cons]
    exact ih h.2 (sub_row_nonneg hΔ hη h.1)

/-- **Every legal sequence of topplings is finite**, with a bound in terms of the grains. -/
theorem IsLegal.length_le (hΔ : IsTopplingMatrix Δ) (hη : 0 ≤ η) (h : IsLegal Δ η l) :
    (l.length : ℝ) ≤ ∑ x, (η x : ℝ) * meanSize Δ x := by
  induction l generalizing η with
  | nil =>
    rw [List.length_nil, Nat.cast_zero]
    exact sum_nonneg fun x _ => mul_nonneg (Int.cast_nonneg (hη x)) (hΔ.meanSize_nonneg x)
  | cons x l ih =>
    have h1 := ih (sub_row_nonneg hΔ.offDiag_nonpos hη h.1) h.2
    have h2 : ∑ y, (Δ x y : ℝ) * meanSize Δ y = 1 := by
      simpa only [mulVec, dotProduct, realMatrix_apply, Pi.one_apply]
        using congrFun hΔ.realMatrix_mulVec_meanSize x
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib, h2] at h1
    rw [List.length_cons, Nat.cast_add_one]
    linarith

/-! ### Which sets of sites can topple -/

/-- **Among the sites that have toppled, one has at least as many grains as the others of the set
send to it when each of them topples once**: the one whose last toppling came first. -/
theorem IsLegal.exists_le_topple (hΔ : ∀ x y, x ≠ y → Δ x y ≤ 0) (h : IsLegal Δ η l)
    {F : Finset V} (hF : F.Nonempty) (hFl : ∀ x ∈ F, x ∈ l) :
    ∃ x ∈ F, ∑ y ∈ F.erase x, -Δ y x ≤ topple Δ η (counts l) x := by
  induction l generalizing η with
  | nil =>
    obtain ⟨x, hx⟩ := hF
    simpa using hFl x hx
  | cons a l ih =>
    rw [topple_counts_cons]
    by_cases hl : ∀ x ∈ F, x ∈ l
    · exact ih h.2 hl
    push Not at hl
    obtain ⟨x, hxF, hxl⟩ := hl
    obtain rfl : x = a := (List.mem_cons.1 (hFl x hxF)).resolve_right hxl
    refine ⟨x, hxF, ?_⟩
    have h0 : counts l x = 0 := by simp [counts, List.count_eq_zero_of_not_mem hxl]
    have h1 : ∀ y ∈ univ, 0 ≤ counts l y * -Δ y x := fun y _ => by
      rcases eq_or_ne y x with rfl | hy
      · simp [h0]
      · exact mul_nonneg (counts_nonneg l y) (neg_nonneg.2 (hΔ y x hy))
    have h2 : ∑ y ∈ F.erase x, -Δ y x ≤ ∑ y, counts l y * -Δ y x := by
      refine (sum_le_sum fun y hy => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => h1 y (mem_univ y))
      have hyl : y ∈ l := (List.mem_cons.1 (hFl y (mem_of_mem_erase hy))).resolve_left
        (ne_of_mem_erase hy)
      have : 1 ≤ counts l y := by
        simp only [counts]
        exact_mod_cast List.count_pos_iff.2 hyl
      exact le_mul_of_one_le_left (neg_nonneg.2 (hΔ y x (ne_of_mem_erase hy))) this
    have h3 : topple Δ (η - Δ x) (counts l) x = (η x - Δ x x) + ∑ y, counts l y * -Δ y x := by
      simp only [topple, Pi.sub_apply, vecMul, dotProduct, mul_neg, sum_neg_distrib,
        ← sub_eq_add_neg]
    have := h.1
    omega

/-- **Burning**: if every nonempty part `G` of `F` has a site that may topple once the sites of
`F` outside `G` have toppled, then the sites of `F` can be toppled, each of them once. -/
theorem exists_isLegal_of_burns {F : Finset V}
    (h : ∀ G ⊆ F, G.Nonempty → ∃ z ∈ G, Δ z z ≤ η z + ∑ y ∈ F \ G, -Δ y z) :
    ∃ l, IsLegal Δ η l ∧ counts l = fun x => if x ∈ F then 1 else 0 := by
  induction F using Finset.strongInduction generalizing η with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | hF
    · exact ⟨[], trivial, by simp [counts_nil, Pi.zero_def]⟩
    obtain ⟨z, hz, hz'⟩ := h F subset_rfl hF
    rw [sdiff_self, bot_eq_empty, sum_empty, add_zero] at hz'
    obtain ⟨l, hl, hc⟩ := ih (F.erase z) (erase_ssubset hz) (η := η - Δ z) fun G hG hne => by
      obtain ⟨w, hw, hw'⟩ := h G (hG.trans (erase_subset _ _)) hne
      have hzG : z ∉ G := fun hzG => notMem_erase z F (hG hzG)
      have he : F \ G = insert z (F.erase z \ G) := by
        ext a
        by_cases ha : a = z
        · simp [ha, hz, hzG]
        · simp [ha]
      rw [he, sum_insert (by simp)] at hw'
      refine ⟨w, hw, ?_⟩
      rw [Pi.sub_apply]
      omega
    refine ⟨z :: l, ⟨hz', hl⟩, ?_⟩
    rw [counts_cons, hc]
    funext x
    by_cases hx : x = z
    · simp [hx, hz]
    · simp [hx]

end PhysicsMath.StatisticalMechanics.Sandpiles
