module

public import Mathlib.Order.Interval.Finset.Nat
public import PhysicsMath.Mathematics.BlockVariance
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.KineticConstraints.EastSlow

/-!
# The East model has no transition at a positive temperature

For every `q` in `(0, 1)` the spectral gap of the East chain is bounded below by a positive constant
that **does not depend on the length** (Aldous and Diaconis; the proof here is the bisection of
Cancrini, Martinelli, Roberto and Toninelli). Together with `EastSlow.lean`: the relaxation time is
finite for every temperature `T > 0` and grows faster than by Arrhenius' law for `T → 0`. The
slowing down is not a transition.

The interval `(z, z + n]` to the right of an empty site `z` is cut into two halves. The right half
is refreshed only if the last `t` sites of the left one contain an empty site; this block dynamics
has the gap `1 - √((1-q)^t)`. In the right half one applies the inequality of the shorter chain to
the right of the leftmost such empty site. Averaging over about `t` positions of the cut costs a
factor `1 + 1/t`, and with `t ∝ n^{1/3}` the product over all scales converges.

## Physical assumptions (inputs that describe the system)
The East model (`East.lean`).

## Main results
- `exists_le_spectralGap_eastRates`: the gap is bounded below uniformly in the length
- `exists_weightedVariance_le_exp_eastRates`: correlations decay exponentially, uniformly

## References
- D. Aldous, P. Diaconis, J. Stat. Phys. **107**, 945 (2002)
- N. Cancrini, F. Martinelli, C. Roberto, C. Toninelli, *Kinetically constrained spin models*,
  Probab. Theory Relat. Fields **140**, 459 (2008)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics StochasticThermodynamics

variable {q C : ℝ} {z n m t x L : ℕ} {S U : Finset ℕ} {f : Finset ℕ → ℝ}

/-- The part of the Dirichlet form that belongs to the site `x`: the variance over its state, if the
site to its left is empty. -/
private def eastTerm (q : ℝ) (x : ℕ) (f : Finset ℕ → ℝ) (U : Finset ℕ) : ℝ :=
  if x - 1 ∈ U then blockVariance q {x} f U else 0

/-- The Dirichlet form of the sites in `I`. -/
private def eastEnergy (q : ℝ) (I : Finset ℕ) (f : Finset ℕ → ℝ) (U : Finset ℕ) : ℝ :=
  ∑ x ∈ I, eastTerm q x f U

private theorem eastEnergy_nonneg (hq : 0 ≤ q) (hq1 : q ≤ 1) (I : Finset ℕ) :
    0 ≤ eastEnergy q I f U := by
  refine sum_nonneg fun x _ => ?_
  unfold eastTerm
  split_ifs
  exacts [blockVariance_nonneg hq hq1, le_rfl]

/-- Poincaré's inequality with the constant `C` for the chain on `(z, z + n]` with the site `z`
empty. -/
private def EastPoincare (q : ℝ) (n : ℕ) (C : ℝ) : Prop :=
  ∀ z : ℕ, ∀ f S, z ∈ S → blockVariance q (Ioc z (z + n)) f S
    ≤ C * blockAverage q (Ioc z (z + n)) (eastEnergy q (Ioc z (z + n)) f) S

private theorem EastPoincare.mono_const (h : EastPoincare q n C) {C' : ℝ} (hC : C ≤ C')
    (hq : 0 ≤ q) (hq1 : q ≤ 1) : EastPoincare q n C' := fun z f S hz => by
  refine (h z f S hz).trans (mul_le_mul_of_nonneg_right hC ?_)
  rw [← blockAverage_const (q := q) (Λ := Ioc z (z + n)) (S := S) 0]
  exact blockAverage_mono hq hq1 fun _ _ => eastEnergy_nonneg hq hq1 _

private theorem mem_of_notMem_block {Λ T : Finset ℕ} {y : ℕ} (hy : y ∈ S) (hyΛ : y ∉ Λ) :
    y ∈ S \ Λ ∪ T :=
  mem_union_left _ (mem_sdiff.2 ⟨hy, hyΛ⟩)

private theorem poincare_zero (q : ℝ) : EastPoincare q 0 C := fun z f S _ => by
  simp [blockVariance, blockAverage, blockWeight, eastEnergy]

/-- One site next to an empty one. -/
private theorem poincare_one (q : ℝ) : EastPoincare q 1 1 := fun z f S hz => by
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
private theorem poincare_succ (hq : 0 < q) (hq1 : q < 1) (hn : 1 ≤ n) (hC : 1 ≤ C)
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
    refine blockAverage_mono hq.le hq1.le fun _ _ => ?_
    unfold eastTerm
    split_ifs
    exacts [blockVariance_nonneg hq.le hq1.le, le_rfl]
  rw [hΛ, div_mul_eq_mul_div, le_div_iff₀ hσ, mul_comm, h3, blockAverage_add]
  rw [h2] at key
  refine key.trans ?_
  rw [mul_add]
  exact add_le_add h1 (le_mul_of_one_le_left h4 hC)

/-- **The bisection for one position of the cut**: `(z, z + k]` and `(z + k, z + n]`, the second
refreshed only if the last `t` sites of the first contain an empty one. -/
private theorem variance_le_cut (hq : 0 < q) (hq1 : q < 1) {k M : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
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
  -- the right block: split according to the leftmost empty site in the window
  set first : ℕ → Finset ℕ → Prop := fun y U => y ∈ U ∧ ∀ y' ∈ Ioo (z + k - t) y, y' ∉ U
    with hfirst
  have hsum : ∀ (U : Finset ℕ) (c : ℝ),
      (∑ y ∈ W, if first y U then c else 0) = if G U then c else 0 := by
    intro U c
    by_cases hU : G U
    · rw [ite_eq_left hU]
      have hne : {y ∈ W | y ∈ U}.Nonempty := by
        obtain ⟨y, hy, hyU⟩ := hU
        exact ⟨y, mem_filter.2 ⟨hy, hyU⟩⟩
      set y₀ := {y ∈ W | y ∈ U}.min' hne with hy₀
      have hmem := mem_filter.1 (min'_mem _ hne)
      rw [← hy₀] at hmem
      have hfy : first y₀ U := by
        refine ⟨hmem.2, fun y' hy' hy'U => ?_⟩
        rw [mem_Ioo] at hy'
        have h1 := mem_Ioc.1 hmem.1
        have hy'W : y' ∈ W := mem_Ioc.2 ⟨hy'.1, hy'.2.le.trans h1.2⟩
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
  have hright : ∀ y ∈ W, blockAverage q Λ
        (fun U => if first y U then blockVariance q B f U else 0) S
      ≤ C * blockAverage q Λ
        (fun U => if first y U then eastEnergy q (Ioc (z + k - t) (z + n)) f U else 0) S := by
    intro y hy
    have hy' := mem_Ioc.1 hy
    set E := Ioc y (z + k) with hE
    set B' := Ioc y (z + n) with hB'
    have hEB : E ∪ B = B' := Ioc_union_Ioc_eq_Ioc hy'.2 (by omega)
    have hEBd : Disjoint E B := Ioc_disjoint_Ioc_of_le le_rfl
    have hEΛ : E ⊆ Λ := Ioc_subset_Ioc (by omega) (by omega)
    have hB'Λ : B' ⊆ Λ := Ioc_subset_Ioc_left (by omega)
    -- the event depends only on the sites up to `y`
    have hfirstE : ∀ (Δ : Finset ℕ), (∀ a ∈ Δ, y < a) → ∀ U T : Finset ℕ, T ⊆ Δ →
        (first y (U \ Δ ∪ T) ↔ first y U) := by
      intro Δ hΔ U T hT
      have key : ∀ a ≤ y, (a ∈ U \ Δ ∪ T ↔ a ∈ U) := fun a ha => by
        have h1 : a ∉ Δ := fun h => by
          have := hΔ a h
          omega
        have h2 : a ∉ T := fun h => h1 (hT h)
        simp [h1, h2]
      refine and_congr (key y le_rfl) (forall₂_congr fun a ha => not_congr (key a ?_))
      exact (mem_Ioo.1 ha).2.le
    have hEgt : ∀ a ∈ E, y < a := fun a ha => (mem_Ioc.1 ha).1
    have hB'gt : ∀ a ∈ B', y < a := fun a ha => (mem_Ioc.1 ha).1
    have hstep : ∀ U, blockAverage q E
          (fun U => if first y U then blockVariance q B f U else 0) U
        ≤ C * blockAverage q B'
          (fun U => if first y U then eastEnergy q B' f U else 0) U := by
      intro U
      have hind : ∀ (Δ : Finset ℕ), (∀ a ∈ Δ, y < a) → ∀ g : Finset ℕ → ℝ,
          blockAverage q Δ (fun V => if first y V then g V else 0) U
            = if first y U then blockAverage q Δ g U else 0 := by
        intro Δ hΔ g
        split_ifs with hU
        · exact blockAverage_congr fun T hT => ite_eq_left ((hfirstE Δ hΔ U T hT).2 hU)
        · refine (blockAverage_congr (g := fun _ => 0) fun T hT => ite_eq_right
            fun h => hU ((hfirstE Δ hΔ U T hT).1 h)).trans (blockAverage_const 0)
      rw [hind E hEgt, hind B' hB'gt]
      split_ifs with hU
      · refine (blockAverage_blockVariance_le hq.le hq1.le hEBd).trans ?_
        rw [hEB]
        have hlen : y + (z + n - y) = z + n := by omega
        have := h (z + n - y) (by omega) y f U hU.1
        rwa [hlen] at this
      · rw [mul_zero]
    calc blockAverage q Λ (fun U => if first y U then blockVariance q B f U else 0) S
        = blockAverage q Λ (blockAverage q E
            (fun U => if first y U then blockVariance q B f U else 0)) S :=
          (blockAverage_blockAverage_of_subset hEΛ _ S).symm
      _ ≤ blockAverage q Λ (fun U => C * blockAverage q B'
            (fun U => if first y U then eastEnergy q B' f U else 0) U) S :=
          blockAverage_mono hq.le hq1.le fun T _ => hstep _
      _ = C * blockAverage q Λ (fun U => if first y U then eastEnergy q B' f U else 0) S := by
          rw [blockAverage_const_mul, blockAverage_blockAverage_of_subset hB'Λ]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (blockAverage_mono hq.le hq1.le fun T _ => ?_) hC
          split_ifs
          · exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (by omega)) fun x _ _ => by
              unfold eastTerm
              split_ifs
              exacts [blockVariance_nonneg hq.le hq1.le, le_rfl]
          · exact le_rfl
  have hR : blockAverage q Λ (fun U => if G U then blockVariance q B f U else 0) S
      ≤ C * blockAverage q Λ (eastEnergy q (Ioc (z + k - t) (z + n)) f) S := by
    have e : (fun U => if G U then blockVariance q B f U else 0)
        = fun U => ∑ y ∈ W, if first y U then blockVariance q B f U else 0 := by
      funext U
      rw [hsum]
    rw [e, blockAverage_sum]
    refine (sum_le_sum hright).trans ?_
    rw [← mul_sum, ← blockAverage_sum]
    refine mul_le_mul_of_nonneg_left (blockAverage_mono hq.le hq1.le fun T _ => ?_) hC
    rw [hsum]
    split_ifs
    exacts [le_rfl, eastEnergy_nonneg hq.le hq1.le _]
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

/-- **The bisection**, averaged over `t` disjoint positions of the window. -/
private theorem poincare_bisect (hq : 0 < q) (hq1 : q < 1) {M : ℕ} (ht : 3 ≤ t) (htM : t ^ 3 ≤ M)
    (hMn : M < n) (hnM : n ≤ M + M / 3) (hC : 0 ≤ C) (h : ∀ m ≤ M, EastPoincare q m C) :
    EastPoincare q n (C / (1 - √((1 - q) ^ t)) * (1 + 1 / t)) := by
  intro z f S hz
  set Λ := Ioc z (z + n) with hΛ
  set K := C / (1 - √((1 - q) ^ t)) with hK
  set D := blockAverage q Λ (eastEnergy q Λ f) S with hD
  have hsq : t ^ 2 * 3 ≤ M := by
    refine le_trans ?_ htM
    rw [pow_succ t 2]
    exact Nat.mul_le_mul_left _ ht
  have h3t : 3 * t ≤ t ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ ht
  have hσ : 0 < 1 - √((1 - q) ^ t) := by
    have : √((1 - q) ^ t) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
      exact pow_lt_one₀ (sub_pos.2 hq1).le (by linarith) (by omega)
    linarith
  have hK0 : 0 ≤ K := div_nonneg hC hσ.le
  -- the positions of the cut
  set cut : ℕ → ℕ := fun j => n / 2 + (j + 1) * t with hcut
  set W : ℕ → Finset ℕ := fun j => Ioc (z + cut j - t) (z + cut j) with hW
  have hcutj : ∀ j < t, t ≤ cut j ∧ cut j ≤ n / 2 + t ^ 2 := by
    intro j hj
    have h1 : 1 * t ≤ (j + 1) * t := Nat.mul_le_mul_right _ (by omega)
    have h2 : (j + 1) * t ≤ t * t := Nat.mul_le_mul_right _ (by omega)
    rw [sq]
    simp only [hcut]
    omega
  have hcuts : ∀ j ∈ range t, blockVariance q Λ f S
      ≤ K * (D + blockAverage q Λ (eastEnergy q (W j) f) S) := by
    intro j hj
    rw [mem_range] at hj
    obtain ⟨h1, h2⟩ := hcutj j hj
    have h3 : n / 2 ≤ cut j := Nat.le_add_right _ _
    exact variance_le_cut hq hq1 (by omega) h1 (by omega) (by omega) (by omega) hC h hz
  have hdisj : (range t : Set ℕ).PairwiseDisjoint W := by
    intro i hi j hj hij
    have key : ∀ i j : ℕ, i < j → Disjoint (W i) (W j) := by
      intro i j hij
      refine Ioc_disjoint_Ioc_of_le ?_
      have h1 : (i + 1 + 1) * t ≤ (j + 1) * t := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_one_mul] at h1
      simp only [hcut]
      omega
    rcases Nat.lt_or_gt_of_ne hij with h | h
    exacts [key i j h, (key j i h).symm]
  have hsumW : ∑ j ∈ range t, blockAverage q Λ (eastEnergy q (W j) f) S ≤ D := by
    rw [← blockAverage_sum]
    refine blockAverage_mono hq.le hq1.le fun T _ => ?_
    unfold eastEnergy
    rw [← sum_biUnion hdisj]
    refine sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 fun j hj => ?_) fun x _ _ => by
      unfold eastTerm
      split_ifs
      exacts [blockVariance_nonneg hq.le hq1.le, le_rfl]
    rw [mem_range] at hj
    obtain ⟨h1, h2⟩ := hcutj j hj
    exact Ioc_subset_Ioc (by omega) (by omega)
  have htot := sum_le_sum hcuts
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul] at htot
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
  refine le_of_mul_le_mul_left (htot.trans ?_) ht0
  have e : (t : ℝ) * (K * (1 + 1 / t) * D) = K * (t * D + D) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsumW) hK0

/-- **Poincaré's inequality with a constant that does not depend on the length.** -/
private theorem exists_eastPoincare (hq : 0 < q) (hq1 : q < 1) :
    ∃ C > 0, ∀ n, EastPoincare q n C := by
  set σ := √(1 - q) with hσ
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hσ0 : 0 < σ := Real.sqrt_pos.2 h1q
  have hσ1 : σ < 1 := by
    rw [hσ, Real.sqrt_lt' one_pos]
    linarith
  -- short chains, by the crude step
  set K : ℝ := (1 - σ)⁻¹ with hK
  have hK1 : 1 ≤ K := one_le_inv_iff₀.2 ⟨sub_pos.2 hσ1, by linarith⟩
  have hshort : ∀ n, EastPoincare q n (K ^ n) := by
    intro n
    induction n with
    | zero => exact poincare_zero q
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact (poincare_one q).mono_const (by simpa using hK1) hq.le hq1.le
      · have h := poincare_succ hq hq1 hn (one_le_pow₀ hK1) ih
        rwa [← hσ, div_eq_mul_inv, ← hK, ← pow_succ] at h
  -- the scales `M i` and the widths `t i` of the window
  set M : ℕ → ℕ := fun i => Nat.rec 1000 (fun _ a => a + a / 3) i with hM
  have hM0 : M 0 = 1000 := rfl
  have hMs : ∀ i, M (i + 1) = M i + M i / 3 := fun _ => rfl
  have hMlow : ∀ i, 1000 * (5 / 4 : ℝ) ^ i ≤ M i ∧ 1000 ≤ M i := by
    intro i
    induction i with
    | zero => simp [hM0]
    | succ i ih =>
      have h1 : 5 * M i ≤ 4 * M (i + 1) := by
        rw [hMs]
        omega
      have h2 : (5 : ℝ) * M i ≤ 4 * M (i + 1) := by exact_mod_cast h1
      refine ⟨?_, ih.2.trans (hMs i ▸ Nat.le_add_right _ _)⟩
      rw [pow_succ]
      linarith [ih.1]
  set t : ℕ → ℕ := fun i => ⌊10 * (16 / 15 : ℝ) ^ i⌋₊ with htdef
  have ht10 : ∀ i, 10 ≤ t i := fun i => by
    refine Nat.le_floor ?_
    have : (1 : ℝ) ≤ (16 / 15) ^ i := one_le_pow₀ (by norm_num)
    push_cast
    linarith
  have htlow : ∀ i, 9 * (16 / 15 : ℝ) ^ i ≤ t i := fun i => by
    have h1 : (1 : ℝ) ≤ (16 / 15) ^ i := one_le_pow₀ (by norm_num)
    have h2 := Nat.lt_floor_add_one (10 * (16 / 15 : ℝ) ^ i)
    simp only [htdef]
    linarith
  have htM : ∀ i, t i ^ 3 ≤ M i := fun i => by
    have h1 : (t i : ℝ) ≤ 10 * (16 / 15) ^ i := Nat.floor_le (by positivity)
    have h2 : (t i : ℝ) ^ 3 ≤ 1000 * (5 / 4) ^ i := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3).trans ?_
      rw [mul_pow, ← pow_mul, mul_comm i 3, pow_mul]
      refine mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) i)
        (by positivity) (by positivity)
    exact_mod_cast h2.trans (hMlow i).1
  -- the factors of the scales have a convergent product
  set s : ℕ → ℝ := fun i => √((1 - q) ^ t i) with hs
  set e : ℕ → ℝ := fun i => s i / (1 - σ) + 1 / t i with he
  have hsσ : ∀ i, s i ≤ σ := fun i => by
    refine Real.sqrt_le_sqrt ?_
    have h10 := ht10 i
    calc (1 - q) ^ t i ≤ (1 - q) ^ 1 :=
          pow_le_pow_of_le_one h1q.le (by linarith) (by omega)
      _ = 1 - q := pow_one _
  have hfactor : ∀ i, (1 - s i)⁻¹ * (1 + 1 / t i) ≤ Real.exp (e i) := by
    intro i
    have h1 : 0 < 1 - s i := by linarith [hsσ i]
    have h2 : (1 - s i)⁻¹ ≤ Real.exp (s i / (1 - σ)) := by
      have h3 : (1 - s i)⁻¹ = s i / (1 - s i) + 1 := by
        field_simp
        ring
      have h4 : s i / (1 - s i) ≤ s i / (1 - σ) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (sub_pos.2 hσ1) (by linarith [hsσ i])
      rw [h3]
      exact (add_le_add h4 le_rfl).trans (Real.add_one_le_exp _)
    have h5 : 1 + 1 / (t i : ℝ) ≤ Real.exp (1 / t i) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    rw [he, Real.exp_add]
    exact mul_le_mul h2 h5 (add_nonneg zero_le_one (by positivity)) (Real.exp_pos _).le
  have hsum : Summable e := by
    refine Summable.add (Summable.div_const ?_ _) ?_
    · set r := Real.exp (-(q * 9 / 2 / 15)) with hr
      have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
      refine Summable.of_nonneg_of_le (fun i => Real.sqrt_nonneg _) (fun i => ?_)
        (summable_geometric_of_lt_one (Real.exp_pos _).le hr1)
      have h1 : s i ≤ Real.exp (-(q * t i / 2)) := by
        have h2 : (1 - q) ^ t i ≤ Real.exp (-(q * t i)) := by
          have h3 := pow_le_pow_left₀ h1q.le
            (show 1 - q ≤ Real.exp (-q) by linarith [Real.add_one_le_exp (-q)]) (t i)
          rwa [← Real.exp_natCast_mul, mul_neg, mul_comm] at h3
        refine (Real.sqrt_le_sqrt h2).trans_eq ?_
        rw [← Real.exp_half, neg_div]
      refine h1.trans ?_
      rw [← Real.exp_natCast_mul, Real.exp_le_exp]
      have h4 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 15 by norm_num) i
      rw [show (1 : ℝ) + 1 / 15 = 16 / 15 by norm_num] at h4
      have h5 : 9 * ((i : ℝ) / 15) ≤ t i := by
        refine le_trans ?_ (htlow i)
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hq.le
      linarith
    · refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
        (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 15 / 16 by norm_num) (by norm_num))
      have h1 : (16 / 15 : ℝ) ^ i ≤ t i := by
        refine le_trans (le_mul_of_one_le_left (by positivity) (by norm_num)) (htlow i)
      have h2 := one_div_le_one_div_of_le (by positivity) h1
      rwa [← one_div_pow, one_div_div] at h2
  have he0 : ∀ i, 0 ≤ e i := fun i =>
    add_nonneg (div_nonneg (Real.sqrt_nonneg _) (sub_pos.2 hσ1).le) (by positivity)
  -- induction over the scales
  have hK0 : 0 < K ^ 1000 := pow_pos (zero_lt_one.trans_le hK1) _
  have hscale : ∀ i, ∀ m ≤ M i,
      EastPoincare q m (K ^ 1000 * Real.exp (∑ j ∈ range i, e j)) := by
    intro i
    induction i with
    | zero =>
      intro m hm
      rw [range_zero, sum_empty, Real.exp_zero, mul_one]
      exact (hshort m).mono_const (pow_le_pow_right₀ hK1 (hM0 ▸ hm)) hq.le hq1.le
    | succ i ih =>
      intro m hm
      have hCi : 0 ≤ K ^ 1000 * Real.exp (∑ j ∈ range i, e j) :=
        mul_nonneg hK0.le (Real.exp_pos _).le
      have hmono : K ^ 1000 * Real.exp (∑ j ∈ range i, e j)
          ≤ K ^ 1000 * Real.exp (∑ j ∈ range (i + 1), e j) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le
        rw [sum_range_succ]
        exact le_add_of_nonneg_right (he0 i)
      rcases le_or_gt m (M i) with h | h
      · exact (ih m h).mono_const hmono hq.le hq1.le
      have h10 := ht10 i
      refine (poincare_bisect hq hq1 (by omega) (htM i) h (hMs i ▸ hm) hCi ih).mono_const ?_
        hq.le hq1.le
      rw [sum_range_succ, Real.exp_add, ← mul_assoc, div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hfactor i) hCi
  refine ⟨K ^ 1000 * Real.exp (∑' j, e j), mul_pos hK0 (Real.exp_pos _), fun n => ?_⟩
  have hn : n ≤ M n := by
    have h : ∀ i, i ≤ M i := by
      intro i
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have := (hMlow i).2
        rw [hMs]
        omega
    exact h n
  refine (hscale n n hn).mono_const ?_ hq.le hq1.le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le
  exact hsum.sum_le_tsum _ fun i _ => he0 i

/-! ### The chain of length `L` -/

/-- A sum over all configurations with the rates, symmetrized by detailed balance. -/
private theorem chainDirichletForm_eastRates (q : ℝ) (f : Finset (Fin L) → ℝ) :
    chainDirichletForm (eastRates q L) (productWeight q) f
      = ∑ x, ∑ A, if IsFree A x then
          productWeight q A * (q * (1 - q) * (f (flipSite A x) - f A) ^ 2) else 0 := by
  have h1 : ∀ A : Finset (Fin L), ∑ A', productWeight q A * eastRates q L A A'
        * (f A' - f A) ^ 2
      = ∑ x, if IsFree A x then productWeight q A * (if x ∈ A then 1 - q else q)
          * (f (flipSite A x) - f A) ^ 2 else 0 := fun A => by
    simp only [mul_assoc, ← mul_sum]
    rw [sum_eastRates_mul q A fun A' => (f A' - f A) ^ 2, mul_sum]
    exact sum_congr rfl fun x _ => by rw [mul_ite, mul_zero]
  rw [chainDirichletForm, sum_congr rfl fun A _ => h1 A, sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  -- add the sum to the one over the flipped configurations
  set g : Finset (Fin L) → ℝ := fun A => if IsFree A x then
    productWeight q A * (if x ∈ A then 1 - q else q) * (f (flipSite A x) - f A) ^ 2 else 0 with hg
  have hflip : ∑ A, g (flipSite A x) = ∑ A, g A :=
    Equiv.sum_comp (Function.Involutive.toPerm (fun A => flipSite A x)
      fun _ => flipSite_flipSite) g
  set d : Finset (Fin L) → ℝ := fun A => if IsFree A x then
    productWeight q A * (q * (1 - q) * (f (flipSite A x) - f A) ^ 2) else 0 with hd
  have hflipd : ∑ A, d (flipSite A x) = ∑ A, d A :=
    Equiv.sum_comp (Function.Involutive.toPerm (fun A => flipSite A x)
      fun _ => flipSite_flipSite) d
  have hpair : ∀ A, g A + g (flipSite A x) = 2 * (d A + d (flipSite A x)) := by
    intro A
    by_cases hf : IsFree A x
    swap
    · simp only [hg, hd, isFree_flipSite, ite_eq_right hf, add_zero, mul_zero]
    simp only [hg, hd, isFree_flipSite, ite_eq_left hf, flipSite_flipSite]
    have key : ∀ B : Finset (Fin L), x ∉ B →
        productWeight q (insert x B) * (1 - q) = productWeight q B * q := by
      intro B hx
      have h : #(insert x B) ≤ L := by simpa using card_le_univ (insert x B)
      rw [card_insert_of_notMem hx] at h
      rw [productWeight, productWeight, card_insert_of_notMem hx,
        show L - #B = L - (#B + 1) + 1 by omega, pow_succ, pow_succ]
      ring
    by_cases hx : x ∈ A
    · have h := key _ (notMem_erase x A)
      rw [insert_erase hx] at h
      rw [flipSite_of_mem hx, ite_eq_left hx, ite_eq_right (notMem_erase x A)]
      linear_combination ((f (A.erase x) - f A) ^ 2 * (1 - 2 * q)) * h
    · have h := key A hx
      rw [flipSite_of_notMem hx, ite_eq_right hx, ite_eq_left (mem_insert_self x A)]
      linear_combination ((f (insert x A) - f A) ^ 2 * (1 - 2 * q)) * h
  have h := sum_congr (s₁ := univ) rfl fun A _ => hpair A
  rw [sum_add_distrib, hflip, ← mul_sum, sum_add_distrib, hflipd] at h
  change (∑ A, g A) / 2 = ∑ A, d A
  linarith

/-- **The East model has no transition at a positive temperature**: for `0 < q < 1` the spectral
gap is at least a positive constant that does not depend on the length. -/
theorem exists_le_spectralGap_eastRates (hq : 0 < q) (hq1 : q < 1) :
    ∃ γ > 0, ∀ L, 1 ≤ L → γ ≤ spectralGap (eastRates q L) (productWeight q) := by
  obtain ⟨C, hC, h⟩ := exists_eastPoincare hq hq1
  refine ⟨C⁻¹, inv_pos.2 hC, fun L hL => ?_⟩
  refine le_spectralGap (fun f => ?_) ?_
  swap
  · refine ⟨fun A => if A ∈ ({∅} : Finset (Finset (Fin L))) then 1 else 0, ?_⟩
    rw [weightedVariance_indicator (sum_productWeight q L), sum_singleton]
    have hw : productWeight q (∅ : Finset (Fin L)) = (1 - q) ^ L := by
      simp [productWeight]
    rw [hw]
    have h1 : (1 - q) ^ L < 1 := pow_lt_one₀ (sub_pos.2 hq1).le (by linarith) (by omega)
    exact mul_pos (pow_pos (sub_pos.2 hq1) _) (sub_pos.2 h1)
  rw [inv_mul_le_iff₀ hC]
  -- the chain as the block `(0, L]` to the right of the empty site `0`
  set num : Fin L → ℕ := fun x => x.val + 1 with hnum
  have hinj : Function.Injective num := fun a b h => Fin.ext (Nat.add_right_cancel h)
  set Λ := Ioc 0 (0 + L) with hΛ
  set F : Finset ℕ → ℝ := fun U => f (univ.filter fun x => num x ∈ U) with hF
  set conf : Finset (Fin L) → Finset ℕ := fun A => insert 0 (A.image num) with hconf
  have himage : ∀ (A : Finset (Fin L)) x, num x ∈ conf A ↔ x ∈ A := fun A x => by
    simp [hconf, hnum, Fin.val_inj]
  have hFconf : ∀ A, F (conf A) = f A := fun A => by
    refine congrArg f ?_
    ext x
    rw [mem_filter, himage]
    simp
  have hsub : ∀ A : Finset (Fin L), A.image num ⊆ Λ := fun A a ha => by
    obtain ⟨x, _, rfl⟩ := mem_image.1 ha
    rw [hΛ, mem_Ioc]
    have := x.isLt
    simp only [hnum]
    omega
  have h0 : ({0} : Finset ℕ) \ Λ = {0} :=
    sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 (by simp [hΛ]))
  have havg : ∀ G : Finset ℕ → ℝ, blockAverage q Λ G {0}
      = ∑ A : Finset (Fin L), productWeight q A * G (conf A) := by
    intro G
    rw [blockAverage, h0]
    symm
    refine sum_bij' (fun A _ => A.image num) (fun T _ => univ.filter fun x => num x ∈ T) (fun A _ => ?_)
      (fun _ _ => mem_univ _) (fun A _ => ?_) (fun T hT => ?_) (fun A _ => ?_)
    · exact mem_powerset.2 (hsub A)
    · ext x
      simp [hinj.eq_iff]
    · rw [mem_powerset] at hT
      ext a
      simp only [mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun ha => ?_⟩
      have := mem_Ioc.1 (hΛ ▸ hT ha)
      have e : num ⟨a - 1, by omega⟩ = a := by
        simp only [hnum]
        omega
      exact ⟨⟨a - 1, by omega⟩, by rwa [e], e⟩
    · have hcard : #(A.image num) = #A := card_image_of_injective _ hinj
      have hΛcard : #Λ = L := by simp [hΛ]
      rw [productWeight, blockWeight, hcard, hΛcard, ← insert_eq]
  have hflip : ∀ (A : Finset (Fin L)) x,
      blockVariance q {num x} F (conf A) = q * (1 - q) * (f (flipSite A x) - f A) ^ 2 := by
    intro A x
    have hins : conf (insert x A) = insert (num x) (conf A) := by
      simp only [hconf, image_insert]
      exact Finset.insert_comm _ _ _
    have her : conf (A.erase x) = (conf A).erase (num x) := by
      simp only [hconf]
      rw [image_erase hinj, erase_insert_of_ne]
      simp [hnum]
    have hps : ({num x} : Finset ℕ).powerset = {∅, {num x}} := by
      rw [← insert_empty_eq, powerset_insert, powerset_empty]
      rfl
    have hne : (∅ : Finset ℕ) ≠ {num x} := (singleton_nonempty _).ne_empty.symm
    have havg1 : ∀ G : Finset ℕ → ℝ, blockAverage q {num x} G (conf A)
        = (1 - q) * G (conf (A.erase x)) + q * G (conf (insert x A)) := fun G => by
      rw [blockAverage, hps, sum_pair hne, union_empty, sdiff_singleton_eq_erase, ← her,
        union_comm, ← insert_eq]
      have e : insert (num x) (conf (A.erase x)) = conf (insert x A) := by
        rw [her, hins]
        ext a
        simp only [mem_insert, mem_erase]
        tauto
      rw [e]
      simp [blockWeight]
    rw [blockVariance, havg1, havg1, hFconf, hFconf]
    by_cases hx : x ∈ A
    · rw [flipSite_of_mem hx, insert_eq_of_mem hx]
      ring
    · rw [flipSite_of_notMem hx, erase_eq_of_notMem hx]
      ring
  have hfree : ∀ (A : Finset (Fin L)) x, (num x - 1 ∈ conf A ↔ IsFree A x) := by
    intro A x
    simp only [hconf, hnum, Nat.add_sub_cancel, mem_insert, mem_image, IsFree]
  have hV : weightedVariance (productWeight q) f = blockVariance q Λ F {0} := by
    have hm : blockAverage q Λ F {0} = weightedMean (productWeight q) f := by
      rw [havg, weightedMean]
      exact sum_congr rfl fun A _ => by rw [hFconf]
    rw [blockVariance, hm, havg, weightedVariance]
    exact sum_congr rfl fun A _ => by rw [hFconf]
  have hD : blockAverage q Λ (eastEnergy q Λ F) {0}
      = chainDirichletForm (eastRates q L) (productWeight q) f := by
    have hΛim : Λ = univ.image num := by
      ext a
      simp only [mem_image, mem_univ, true_and, hΛ, mem_Ioc, hnum]
      refine ⟨fun h => ⟨⟨a - 1, by omega⟩, by simp; omega⟩, fun ⟨x, hx⟩ => ?_⟩
      have := x.isLt
      omega
    rw [havg, chainDirichletForm_eastRates, sum_comm]
    refine sum_congr rfl fun A _ => ?_
    rw [eastEnergy, hΛim, sum_image hinj.injOn, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [eastTerm, hflip]
    simp only [hfree, mul_ite, mul_zero]
  rw [hV, ← hD]
  exact h L 0 F {0} (mem_singleton_self 0)

/-- **Correlations decay exponentially, uniformly in the length**: along the solutions of
`u' = L u` the variance decays at least like `e^{-2γt}` with a `γ > 0` that does not depend on
`L`. -/
theorem exists_weightedVariance_le_exp_eastRates (hq : 0 < q) (hq1 : q < 1) :
    ∃ γ > 0, ∀ L, 1 ≤ L → ∀ u : ℝ → Finset (Fin L) → ℝ,
      (∀ t, 0 ≤ t → ∀ S, HasDerivWithinAt (fun s => u s S)
        (chainGenerator (eastRates q L) (u t) S) (Set.Ici 0) t) →
      ∀ t, 0 ≤ t → weightedVariance (productWeight q) (u t)
        ≤ Real.exp (-2 * γ * t) * weightedVariance (productWeight q) (u 0) := by
  obtain ⟨γ, hγ, h⟩ := exists_le_spectralGap_eastRates hq hq1
  refine ⟨γ, hγ, fun L hL u hu t ht => ?_⟩
  have hπ : ∀ S : Finset (Fin L), 0 ≤ productWeight q S := fun S =>
    (productWeight_pos hq hq1 S).le
  refine weightedVariance_le_exp (eastRates_reversible q) hu (sum_productWeight q L)
    (fun f => ?_) ht
  exact (mul_le_mul_of_nonneg_right (h L hL) (weightedVariance_nonneg hπ f)).trans
    (spectralGap_mul_variance_le hπ (fun S S' _ => eastRates_nonneg hq.le hq1.le S S') f)

end PhysicsMath.StatisticalMechanics.GlassyDynamics
