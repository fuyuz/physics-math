module

public import Mathlib.Order.Interval.Finset.Nat
public import PhysicsMath.Mathematics.BlockVariance

/-!
# East chains on intervals: the Dirichlet form and one step of the bisection

The interval `(z, z + n]` to the right of an empty site `z`, its Dirichlet form and Poincaré's
inequality for it. The interval is cut into two halves; the right one is refreshed only if the last
`t` sites of the left one contain an empty site. This block dynamics has the gap
`1 - √((1-q)^t)` (`Mathematics/BlockVariance.lean`), and in the right half one applies the
inequality of a shorter chain to the right of the leftmost such empty site. Also a crude step that
adds one site. The induction over the length is in `EastBisection.lean`.

## Physical assumptions (inputs that describe the system)
The constraint and the equilibrium of the East model (`East.lean`), a model of a glass former.

## Main definitions
- `eastTerm`, `eastEnergy`: the Dirichlet form of a set of sites
- `EastPoincare q n C`

## Main results
- `eastPoincare_succ`, `eastVariance_le_cut`
- `blockAverage_window_blockVariance_le`: a block that is refreshed only next to an empty site

## References
- N. Cancrini, F. Martinelli, C. Roberto, C. Toninelli, *Kinetically constrained spin models*,
  Probab. Theory Relat. Fields **140**, 459 (2008)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics

variable {q C : ℝ} {z n m t x : ℕ} {S U : Finset ℕ} {f : Finset ℕ → ℝ}

/-- The part of the Dirichlet form that belongs to the site `x`: the variance over its state, if the
site to its left is empty. -/
def eastTerm (q : ℝ) (x : ℕ) (f : Finset ℕ → ℝ) (U : Finset ℕ) : ℝ :=
  if x - 1 ∈ U then blockVariance q {x} f U else 0

/-- The Dirichlet form of the sites in `I`. -/
def eastEnergy (q : ℝ) (I : Finset ℕ) (f : Finset ℕ → ℝ) (U : Finset ℕ) : ℝ :=
  ∑ x ∈ I, eastTerm q x f U

theorem eastTerm_nonneg (hq : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ eastTerm q x f U := by
  unfold eastTerm
  split_ifs
  exacts [blockVariance_nonneg hq hq1, le_rfl]

/-- The Dirichlet form is nonnegative. -/
theorem eastEnergy_nonneg (hq : 0 ≤ q) (hq1 : q ≤ 1) (I : Finset ℕ) :
    0 ≤ eastEnergy q I f U :=
  sum_nonneg fun _ _ => eastTerm_nonneg hq hq1

/-- Poincaré's inequality with the constant `C` for the chain on `(z, z + n]` with the site `z`
empty. -/
def EastPoincare (q : ℝ) (n : ℕ) (C : ℝ) : Prop :=
  ∀ z : ℕ, ∀ f S, z ∈ S → blockVariance q (Ioc z (z + n)) f S
    ≤ C * blockAverage q (Ioc z (z + n)) (eastEnergy q (Ioc z (z + n)) f) S

/-- A larger constant also serves. -/
theorem EastPoincare.mono_const (h : EastPoincare q n C) {C' : ℝ} (hC : C ≤ C')
    (hq : 0 ≤ q) (hq1 : q ≤ 1) : EastPoincare q n C' := fun z f S hz => by
  refine (h z f S hz).trans (mul_le_mul_of_nonneg_right hC ?_)
  rw [← blockAverage_const (q := q) (Λ := Ioc z (z + n)) (S := S) 0]
  exact blockAverage_mono hq hq1 fun _ _ => eastEnergy_nonneg hq hq1 _

private theorem mem_of_notMem_block {Λ T : Finset ℕ} {y : ℕ} (hy : y ∈ S) (hyΛ : y ∉ Λ) :
    y ∈ S \ Λ ∪ T :=
  mem_union_left _ (mem_sdiff.2 ⟨hy, hyΛ⟩)

/-- The empty interval. -/
theorem eastPoincare_zero (q : ℝ) : EastPoincare q 0 C := fun z f S _ => by
  simp [blockVariance, blockAverage, blockWeight, eastEnergy]

/-- One site next to an empty one. -/
theorem eastPoincare_one (q : ℝ) : EastPoincare q 1 1 := fun z f S hz => by
  have e : Ioc z (z + 1) = {z + 1} := by
    ext a
    rw [mem_Ioc, mem_singleton]
    omega
  rw [e, one_mul]
  refine le_of_eq ?_
  refine (blockAverage_const (q := q) (Λ := {z + 1}) (S := S)
    (blockVariance q {z + 1} f S)).symm.trans (blockAverage_congr fun T _ => ?_)
  have hmem : z ∈ S \ {z + 1} ∪ T := mem_of_notMem_block hz (by simp)
  have hT : T ⊆ {z + 1} := by assumption
  rw [eastEnergy, sum_singleton, eastTerm, Nat.add_sub_cancel, ite_eq_left hmem, blockVariance,
    blockVariance, blockAverage_sdiff_union hT, blockAverage_sdiff_union hT]

/-- The probability that the window contains no empty site. -/
private theorem blockAverage_window {Λ W : Finset ℕ} (h : W ⊆ Λ) (q : ℝ) (S : Finset ℕ) :
    blockAverage q Λ (fun U => if ∃ y ∈ W, y ∈ U then 1 else 0) S = 1 - (1 - q) ^ #W := by
  have key : blockAverage q W (fun U => if ∃ y ∈ W, y ∈ U then (0 : ℝ) else 1) S
      = (1 - q) ^ #W := by
    rw [blockAverage, sum_eq_single ∅]
    · have h0 : ¬∃ y ∈ W, y ∈ S \ W ∪ ∅ := by
        rintro ⟨y, hy, hyS⟩
        rw [union_empty, mem_sdiff] at hyS
        exact hyS.2 hy
      rw [ite_eq_right h0, mul_one, blockWeight, card_empty, pow_zero, one_mul, Nat.sub_zero]
    · intro T hT hne
      obtain ⟨y, hy⟩ := ne_empty_iff_nonempty.1 hne
      rw [ite_eq_left ⟨y, mem_powerset.1 hT hy, mem_union_right _ hy⟩, mul_zero]
    · exact fun h => absurd (empty_mem_powerset W) h
  have e : (fun U : Finset ℕ => if ∃ y ∈ W, y ∈ U then (1 : ℝ) else 0)
      = fun U => 1 + (-1) * if ∃ y ∈ W, y ∈ U then (0 : ℝ) else 1 := by
    funext U
    split_ifs <;> ring
  have h2 : blockAverage q Λ (fun U => if ∃ y ∈ W, y ∈ U then (0 : ℝ) else 1) S
      = (1 - q) ^ #W := by
    rw [← sdiff_union_of_subset h, blockAverage_union sdiff_disjoint]
    refine (blockAverage_congr fun T _ => ?_).trans (blockAverage_const _)
    rw [blockAverage, sum_eq_single ∅]
    · have h0 : ¬∃ y ∈ W, y ∈ (S \ (Λ \ W) ∪ T) \ W ∪ ∅ := by
        rintro ⟨y, hy, hyS⟩
        rw [union_empty, mem_sdiff] at hyS
        exact hyS.2 hy
      rw [ite_eq_right h0, mul_one, blockWeight, card_empty, pow_zero, one_mul, Nat.sub_zero]
    · intro T' hT' hne
      obtain ⟨y, hy⟩ := ne_empty_iff_nonempty.1 hne
      rw [ite_eq_left ⟨y, mem_powerset.1 hT' hy, mem_union_right _ hy⟩, mul_zero]
    · exact fun h => absurd (empty_mem_powerset W) h
  rw [e, blockAverage_add, blockAverage_const, blockAverage_const_mul, h2]
  ring

/-- **The crude step**: one more site, refreshed if its neighbour is empty. -/
theorem eastPoincare_succ (hq : 0 < q) (hq1 : q < 1) (hn : 1 ≤ n) (hC : 1 ≤ C)
    (h : EastPoincare q n C) : EastPoincare q (n + 1) (C / (1 - √(1 - q))) := by
  intro z f S hz
  set A := Ioc z (z + n) with hA
  set B : Finset ℕ := {z + n + 1} with hB
  have hAB : Disjoint A B := by
    rw [hB, disjoint_singleton_right, hA, mem_Ioc]
    omega
  have hΛ : Ioc z (z + (n + 1)) = A ∪ B := by
    ext a
    rw [hA, hB, mem_union, mem_Ioc, mem_Ioc, mem_singleton]
    omega
  have hzn : z + n ∈ A := by
    rw [hA, mem_Ioc]
    omega
  have hG : ∀ T₁ ⊆ A, ∀ T₂ ⊆ B, (z + n ∈ S \ (A ∪ B) ∪ (T₁ ∪ T₂) ↔ z + n ∈ S \ A ∪ T₁) := by
    intro T₁ _ T₂ hT₂
    have h2 : z + n ∉ T₂ := fun h => by
      have := mem_singleton.1 (hT₂ h)
      omega
    simp [hzn, h2]
  have hp : blockAverage q A (fun U => if z + n ∈ U then 1 else 0) S = q := by
    have h := blockAverage_window (singleton_subset_iff.2 hzn) q S
    simpa using h
  have key := blockVariance_le_two_block hq.le hq1.le hAB (fun U => z + n ∈ U) hG hp hq hq1 f
  have hσ : 0 < 1 - √(1 - q) := by
    have : √(1 - q) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      linarith
    linarith
  have h1 : blockAverage q (A ∪ B) (blockVariance q A f) S
      ≤ C * blockAverage q (A ∪ B) (eastEnergy q A f) S := by
    rw [← blockAverage_blockAverage_of_subset (subset_union_left : A ⊆ A ∪ B) (eastEnergy q A f),
      ← blockAverage_const_mul]
    refine blockAverage_mono hq.le hq1.le fun T _ => h z f _ (mem_of_notMem_block hz ?_)
    rw [← hΛ, mem_Ioc]
    omega
  have h2 : (fun U => if z + n ∈ U then blockVariance q B f U else 0)
      = eastTerm q (z + n + 1) f := by
    funext U
    rw [eastTerm, Nat.add_sub_cancel]
  have h3 : eastEnergy q (A ∪ B) f = fun U => eastEnergy q A f U + eastTerm q (z + n + 1) f U := by
    funext U
    rw [eastEnergy, sum_union hAB, hB, sum_singleton, eastEnergy]
  have h4 : 0 ≤ blockAverage q (A ∪ B) (eastTerm q (z + n + 1) f) S := by
    rw [← blockAverage_const (q := q) (Λ := A ∪ B) (S := S) 0]
    exact blockAverage_mono hq.le hq1.le fun _ _ => eastTerm_nonneg hq.le hq1.le
  rw [hΛ, div_mul_eq_mul_div, le_div_iff₀ hσ, mul_comm, h3, blockAverage_add]
  rw [h2] at key
  refine key.trans ?_
  rw [mul_add]
  exact add_le_add h1 (le_mul_of_one_le_left h4 hC)

/-- Exactly one site of a window that contains an element of `U` is the leftmost such site. -/
private theorem sum_ite_leftmost (a b : ℕ) (U : Finset ℕ) (c : ℝ) :
    (∑ y ∈ Ioc a b, if y ∈ U ∧ ∀ y' ∈ Ioo a y, y' ∉ U then c else 0)
      = if ∃ y ∈ Ioc a b, y ∈ U then c else 0 := by
  by_cases hU : ∃ y ∈ Ioc a b, y ∈ U
  · rw [ite_eq_left hU]
    have hne : {y ∈ Ioc a b | y ∈ U}.Nonempty := by
      obtain ⟨y, hy, hyU⟩ := hU
      exact ⟨y, mem_filter.2 ⟨hy, hyU⟩⟩
    set y₀ := {y ∈ Ioc a b | y ∈ U}.min' hne with hy₀
    have hmem := mem_filter.1 (min'_mem _ hne)
    rw [← hy₀] at hmem
    have hfy : y₀ ∈ U ∧ ∀ y' ∈ Ioo a y₀, y' ∉ U := by
      refine ⟨hmem.2, fun y' hy' hy'U => ?_⟩
      rw [mem_Ioo] at hy'
      have h1 := mem_Ioc.1 hmem.1
      have hy'W : y' ∈ Ioc a b := mem_Ioc.2 ⟨hy'.1, hy'.2.le.trans h1.2⟩
      exact absurd (min'_le _ y' (mem_filter.2 ⟨hy'W, hy'U⟩)) (not_le.2 hy'.2)
    rw [sum_eq_single y₀]
    · rw [ite_eq_left hfy]
    · intro y hy hne'
      refine ite_eq_right fun h => hne' ?_
      refine le_antisymm (not_lt.1 fun hlt => ?_) (min'_le _ y (mem_filter.2 ⟨hy, h.1⟩))
      exact h.2 y₀ (mem_Ioo.2 ⟨(mem_Ioc.1 hmem.1).1, hlt⟩) hfy.1
    · exact fun h => absurd hmem.1 h
  · rw [ite_eq_right hU]
    exact sum_eq_zero fun y hy => ite_eq_right fun h => hU ⟨y, hy, h.1⟩

/-- **The block to the right of a window**: the block `(b, e]`, refreshed only if the window
`(a, b]` contains an empty site, is controlled by the Dirichlet form of `(a, e]`, with the constant
for the chains of length at most `e - a`. -/
theorem blockAverage_window_blockVariance_le (hq : 0 ≤ q) (hq1 : q ≤ 1) {Λ : Finset ℕ}
    {a b e M : ℕ} (hbe : b ≤ e) (hΛ : Ioc a e ⊆ Λ) (hM : e - a ≤ M) (hC : 0 ≤ C)
    (h : ∀ m ≤ M, EastPoincare q m C) :
    blockAverage q Λ
        (fun U => if ∃ y ∈ Ioc a b, y ∈ U then blockVariance q (Ioc b e) f U else 0) S
      ≤ C * blockAverage q Λ (eastEnergy q (Ioc a e) f) S := by
  set B := Ioc b e with hB
  -- split according to the leftmost empty site in the window
  set first : ℕ → Finset ℕ → Prop := fun y U => y ∈ U ∧ ∀ y' ∈ Ioo a y, y' ∉ U with hfirst
  have hsum : ∀ (U : Finset ℕ) (c : ℝ),
      (∑ y ∈ Ioc a b, if first y U then c else 0) = if ∃ y ∈ Ioc a b, y ∈ U then c else 0 :=
    sum_ite_leftmost a b
  have hright : ∀ y ∈ Ioc a b, blockAverage q Λ
        (fun U => if first y U then blockVariance q B f U else 0) S
      ≤ C * blockAverage q Λ
        (fun U => if first y U then eastEnergy q (Ioc a e) f U else 0) S := by
    intro y hy
    have hy' := mem_Ioc.1 hy
    set E := Ioc y b with hE
    set B' := Ioc y e with hB'
    have hEB : E ∪ B = B' := Ioc_union_Ioc_eq_Ioc hy'.2 hbe
    have hEBd : Disjoint E B := Ioc_disjoint_Ioc_of_le le_rfl
    have hB'Λ : B' ⊆ Λ := (Ioc_subset_Ioc_left hy'.1.le).trans hΛ
    have hEΛ : E ⊆ Λ := (Ioc_subset_Ioc_right hbe).trans hB'Λ
    -- the event depends only on the sites up to `y`
    have hfirstE : ∀ (Δ : Finset ℕ), (∀ x ∈ Δ, y < x) → ∀ U T : Finset ℕ, T ⊆ Δ →
        (first y (U \ Δ ∪ T) ↔ first y U) := by
      intro Δ hΔ U T hT
      have key : ∀ x ≤ y, (x ∈ U \ Δ ∪ T ↔ x ∈ U) := fun x hx => by
        have h1 : x ∉ Δ := fun h => by
          have := hΔ x h
          omega
        have h2 : x ∉ T := fun h => h1 (hT h)
        simp [h1, h2]
      refine and_congr (key y le_rfl) (forall₂_congr fun x hx => not_congr (key x ?_))
      exact (mem_Ioo.1 hx).2.le
    have hEgt : ∀ x ∈ E, y < x := fun x hx => (mem_Ioc.1 hx).1
    have hB'gt : ∀ x ∈ B', y < x := fun x hx => (mem_Ioc.1 hx).1
    have hstep : ∀ U, blockAverage q E
          (fun U => if first y U then blockVariance q B f U else 0) U
        ≤ C * blockAverage q B'
          (fun U => if first y U then eastEnergy q B' f U else 0) U := by
      intro U
      have hind : ∀ (Δ : Finset ℕ), (∀ x ∈ Δ, y < x) → ∀ g : Finset ℕ → ℝ,
          blockAverage q Δ (fun V => if first y V then g V else 0) U
            = if first y U then blockAverage q Δ g U else 0 := by
        intro Δ hΔ g
        split_ifs with hU
        · exact blockAverage_congr fun T hT => ite_eq_left ((hfirstE Δ hΔ U T hT).2 hU)
        · refine (blockAverage_congr (g := fun _ => 0) fun T hT => ite_eq_right
            fun h => hU ((hfirstE Δ hΔ U T hT).1 h)).trans (blockAverage_const 0)
      rw [hind E hEgt, hind B' hB'gt]
      split_ifs with hU
      · refine (blockAverage_blockVariance_le hq hq1 hEBd).trans ?_
        rw [hEB]
        have hlen : y + (e - y) = e := by omega
        have := h (e - y) (by omega) y f U hU.1
        rwa [hlen] at this
      · rw [mul_zero]
    calc blockAverage q Λ (fun U => if first y U then blockVariance q B f U else 0) S
        = blockAverage q Λ (blockAverage q E
            (fun U => if first y U then blockVariance q B f U else 0)) S :=
          (blockAverage_blockAverage_of_subset hEΛ _ S).symm
      _ ≤ blockAverage q Λ (fun U => C * blockAverage q B'
            (fun U => if first y U then eastEnergy q B' f U else 0) U) S :=
          blockAverage_mono hq hq1 fun T _ => hstep _
      _ = C * blockAverage q Λ (fun U => if first y U then eastEnergy q B' f U else 0) S := by
          rw [blockAverage_const_mul, blockAverage_blockAverage_of_subset hB'Λ]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (blockAverage_mono hq hq1 fun T _ => ?_) hC
          split_ifs
          · exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left hy'.1.le)
              fun _ _ _ => eastTerm_nonneg hq hq1
          · exact le_rfl
  have e' : (fun U => if ∃ y ∈ Ioc a b, y ∈ U then blockVariance q B f U else 0)
      = fun U => ∑ y ∈ Ioc a b, if first y U then blockVariance q B f U else 0 := by
    funext U
    rw [hsum]
  rw [e', blockAverage_sum]
  refine (sum_le_sum hright).trans ?_
  rw [← mul_sum, ← blockAverage_sum]
  refine mul_le_mul_of_nonneg_left (blockAverage_mono hq hq1 fun T _ => ?_) hC
  rw [hsum]
  split_ifs
  exacts [le_rfl, eastEnergy_nonneg hq hq1 _]

/-- **The bisection for one position of the cut**: `(z, z + k]` and `(z + k, z + n]`, the second
refreshed only if the last `t` sites of the first contain an empty one. -/
theorem eastVariance_le_cut (hq : 0 < q) (hq1 : q < 1) {k M : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hkn : k < n) (hkM : k ≤ M) (hnM : n - k + t ≤ M) (hC : 0 ≤ C)
    (h : ∀ m ≤ M, EastPoincare q m C) (hz : z ∈ S) :
    blockVariance q (Ioc z (z + n)) f S ≤ C / (1 - √((1 - q) ^ t))
      * (blockAverage q (Ioc z (z + n)) (eastEnergy q (Ioc z (z + n)) f) S
        + blockAverage q (Ioc z (z + n)) (eastEnergy q (Ioc (z + k - t) (z + k)) f) S) := by
  set Λ := Ioc z (z + n) with hΛ
  set A := Ioc z (z + k) with hA
  set B := Ioc (z + k) (z + n) with hB
  set W := Ioc (z + k - t) (z + k) with hW
  have hAB : Disjoint A B := Ioc_disjoint_Ioc_of_le le_rfl
  have hABΛ : A ∪ B = Λ := Ioc_union_Ioc_eq_Ioc (by omega) (by omega)
  have hWA : W ⊆ A := Ioc_subset_Ioc_left (by omega)
  have hAΛ : A ⊆ Λ := hABΛ ▸ subset_union_left
  have hzΛ : z ∉ Λ := by simp [hΛ]
  have hWcard : #W = t := by
    rw [hW, Nat.card_Ioc]
    omega
  set G : Finset ℕ → Prop := fun U => ∃ y ∈ W, y ∈ U with hGdef
  have hG : ∀ T₁ ⊆ A, ∀ T₂ ⊆ B, (G (S \ (A ∪ B) ∪ (T₁ ∪ T₂)) ↔ G (S \ A ∪ T₁)) := by
    intro T₁ _ T₂ hT₂
    refine exists_congr fun y => and_congr_right fun hy => ?_
    have h2 : y ∉ T₂ := fun h => disjoint_left.1 hAB (hWA hy) (hT₂ h)
    simp [hWA hy, h2]
  have hp : blockAverage q A (fun U => if G U then 1 else 0) S = 1 - (1 - q) ^ t := by
    rw [← hWcard]
    exact blockAverage_window hWA q S
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hpow0 : 0 < (1 - q) ^ t := pow_pos h1q t
  have hpow1 : (1 - q) ^ t < 1 := pow_lt_one₀ h1q.le (by linarith) (by omega)
  have key := blockVariance_le_two_block hq.le hq1.le hAB G hG hp (sub_pos.2 hpow1)
    (by linarith) f
  rw [hABΛ, sub_sub_cancel] at key
  have hσ : 0 < 1 - √((1 - q) ^ t) := by
    have : √((1 - q) ^ t) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
      exact hpow1
    linarith
  -- the left block
  have hleft : blockAverage q Λ (blockVariance q A f) S
      ≤ C * blockAverage q Λ (eastEnergy q A f) S := by
    rw [← blockAverage_blockAverage_of_subset hAΛ (eastEnergy q A f), ← blockAverage_const_mul]
    exact blockAverage_mono hq.le hq1.le fun T _ =>
      h k hkM z f _ (mem_of_notMem_block hz hzΛ)
  have hR : blockAverage q Λ (fun U => if G U then blockVariance q B f U else 0) S
      ≤ C * blockAverage q Λ (eastEnergy q (Ioc (z + k - t) (z + n)) f) S :=
    blockAverage_window_blockVariance_le hq.le hq1.le (by omega)
      (Ioc_subset_Ioc_left (by omega)) (by omega) hC h
  -- the sites of the window are counted twice
  have hsplit : ∀ U, eastEnergy q A f U + eastEnergy q (Ioc (z + k - t) (z + n)) f U
      = eastEnergy q Λ f U + eastEnergy q W f U := fun U => by
    have h1 : Ioc (z + k - t) (z + n) = W ∪ B :=
      (Ioc_union_Ioc_eq_Ioc (by omega) (by omega)).symm
    have h2 : Disjoint W B := Ioc_disjoint_Ioc_of_le le_rfl
    simp only [eastEnergy]
    rw [h1, sum_union h2, ← hABΛ, sum_union hAB]
    ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hσ, mul_comm, ← blockAverage_add]
  simp only [← hsplit]
  rw [blockAverage_add, mul_add]
  exact key.trans (add_le_add hleft hR)

end PhysicsMath.StatisticalMechanics.GlassyDynamics
