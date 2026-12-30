module

public import Mathlib.LinearAlgebra.Matrix.Block
public import PhysicsMath.StatisticalMechanics.Sandpiles.Counting

/-!
# The directed sandpile and its avalanches

The sites `(t, k)` with `0 ≤ k ≤ t < L` form a triangle. A site topples with two grains and gives
one to `(t + 1, k)` and one to `(t + 1, k + 1)`; the grains of the last row leave. Every stable
configuration is recurrent, so in the stationary state the heights are independent fair coins. An
avalanche that starts at the top runs row by row: in every row the sites that topple form an
interval, and each of them topples once.

## Physical assumptions
The rule of toppling of `Toppling.lean`, the random addition of grains of `Stationary.lean` and the
assumption that an avalanche is over before the next grain is added. These are inputs that describe
a model.

## Main definitions
- `directedMatrix L`: the toppling matrix
- `fires b t k`, `rowCount b t`: which sites of the row `t` topple, and how many, when a grain is
  added at the top of the configuration with the heights `b`

## Main results
- `det_directedMatrix`: `det Δ = 2 ^ (L (L + 1) / 2)`
- `recurrentConfigs_directed`, `uniformRecurrent_directed`: all stable configurations are
  recurrent
- `odometer_directed`: the avalanche of a grain added at the top
- `exists_fires_eq_ite`, `fires_succ_of_interval`: **the toppling sites of a row form an
  interval**, and if `n ≥ 1` sites topple in the row `t`, then `n - 1` plus the heights of the two
  end sites of the receivers topple in the row `t + 1`

## References
- D. Dhar, R. Ramaswamy, *Exactly solved model of self-organized critical phenomena*, Phys. Rev.
  Lett. **63**, 1659 (1989)
-/

@[expose] public section

open Finset Matrix

namespace PhysicsMath.StatisticalMechanics.Sandpiles

variable {L : ℕ}

/-- The sites `(t, k)` of the triangle, with `k ≤ t < L`. -/
abbrev TriangleSite (L : ℕ) := Σ t : Fin L, Fin (t.val + 1)

/-- The site `y` receives a grain when `x` topples. -/
def IsBelow (x y : TriangleSite L) : Prop :=
  (y.1 : ℕ) = x.1 + 1 ∧ ((y.2 : ℕ) = x.2 ∨ (y.2 : ℕ) = x.2 + 1)

instance (x y : TriangleSite L) : Decidable (IsBelow x y) := inferInstanceAs (Decidable (_ ∧ _))

/-- The toppling matrix of the directed sandpile. -/
def directedMatrix (L : ℕ) : Matrix (TriangleSite L) (TriangleSite L) ℤ := fun x y =>
  (if x = y then 2 else 0) - (if IsBelow x y then 1 else 0)

theorem directedMatrix_self (x : TriangleSite L) : directedMatrix L x x = 2 := by
  rw [directedMatrix, ite_eq_left rfl, ite_eq_right fun h : IsBelow x x => by
    have := h.1
    omega, sub_zero]

theorem card_triangleSite (L : ℕ) : Fintype.card (TriangleSite L) = L * (L + 1) / 2 := by
  have h : ∑ t ∈ range L, (t + 1) = ∑ t ∈ range (L + 1), t := by
    rw [sum_range_succ', add_zero]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun t => t + 1) L, h, sum_range_id, Nat.add_sub_cancel, mul_comm]

/-- **The directed sandpile is a sandpile.** -/
theorem isTopplingMatrix_directed (L : ℕ) : IsTopplingMatrix (directedMatrix L) := by
  have hsum : ∀ x : TriangleSite L,
      ∑ y, directedMatrix L x y = 2 - ((univ.filter (IsBelow x)).card : ℤ) := fun x => by
    simp only [directedMatrix, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_boole]
  have htwo : ∀ x : TriangleSite L, (univ.filter (IsBelow x)).card ≤ 2 := fun x => by
    refine (card_le_card_of_injOn (fun y => (y.2 : ℕ)) (t := {(x.2 : ℕ), (x.2 : ℕ) + 1})
      (fun y hy => ?_) fun y hy z hz h => ?_).trans card_le_two
    · simpa using (mem_filter.1 hy).2.2
    · rw [mem_coe, mem_filter] at hy hz
      obtain ⟨⟨t, ht⟩, ⟨k, hk⟩⟩ := y
      obtain ⟨⟨t', ht'⟩, ⟨k', hk'⟩⟩ := z
      have h1 := hy.2.1
      have h2 := hz.2.1
      simp only at h h1 h2
      obtain rfl : t = t' := by omega
      subst h
      rfl
  refine ⟨fun x y h => ?_, fun x => ?_, fun x => ?_⟩
  · rw [directedMatrix, ite_eq_right h, zero_sub]
    split_ifs <;> norm_num
  · have := htwo x
    rw [hsum]
    omega
  induction hn : L - 1 - (x.1 : ℕ) generalizing x with
  | zero =>
    refine ⟨x, .refl, ?_⟩
    have h : univ.filter (IsBelow x) = ∅ := filter_eq_empty_iff.2 fun y _ h => by
      have := y.1.isLt
      have := h.1
      omega
    rw [hsum, h]
    norm_num
  | succ n ih =>
    have ht : (x.1 : ℕ) + 1 < L := by omega
    set z : TriangleSite L := ⟨⟨x.1 + 1, ht⟩, ⟨x.2, by
      have := x.2.isLt
      change (x.2 : ℕ) < x.1 + 1 + 1
      omega⟩⟩ with hz
    have hbelow : IsBelow x z := ⟨rfl, .inl rfl⟩
    have hlt : directedMatrix L x z < 0 := by
      have hne : x ≠ z := fun e => by
        have := congrArg (fun w : TriangleSite L => (w.1 : ℕ)) e
        simp only [hz] at this
        omega
      rw [directedMatrix, ite_eq_right hne, ite_eq_left hbelow]
      norm_num
    obtain ⟨y, hxy, hy⟩ := ih z (by simp only [hz]; omega)
    exact ⟨y, .head hlt hxy, hy⟩

/-! ### The stationary state: independent fair coins -/

/-- **The determinant of the toppling matrix** is `2 ^ (number of sites)`. -/
theorem det_directedMatrix (L : ℕ) :
    (directedMatrix L).det = 2 ^ Fintype.card (TriangleSite L) := by
  set b : TriangleSite L → ℕ := fun x => x.1 with hb
  have htri : (directedMatrix L).BlockTriangular b := fun x y h => by
    simp only [hb] at h
    rw [directedMatrix, ite_eq_right fun e : x = y => by
      rw [e] at h
      exact lt_irrefl _ h, ite_eq_right fun e : IsBelow x y => by
        have := e.1
        omega, sub_zero]
  have hblock : ∀ a, ((directedMatrix L).toSquareBlock b a).det
      = 2 ^ (univ.filter fun x => b x = a).card := fun a => by
    have e : (directedMatrix L).toSquareBlock b a = diagonal fun _ => 2 := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      have h : ¬IsBelow x y := fun h => by
        have := h.1
        simp only [hb] at hx hy
        omega
      simp [directedMatrix, h, diagonal_apply, Subtype.ext_iff]
    rw [e, det_diagonal, prod_const, card_univ, Fintype.card_subtype]
  rw [htri.det, prod_congr rfl fun a _ => hblock a, prod_pow_eq_pow_sum, ← card_univ,
    card_eq_sum_card_image b univ]

/-- The stable configuration with the heights `b`: every site has `0` or `1` grain. -/
def coinConfig (b : TriangleSite L → Bool) : StableConfig (directedMatrix L) :=
  ⟨fun x => (b x).toNat, mem_stableConfigs.2
    ⟨fun _ => Int.natCast_nonneg _, fun x => by
      rw [directedMatrix_self]
      change ((b x).toNat : ℤ) < 2
      exact_mod_cast (Bool.toNat_le (b x)).trans_lt one_lt_two⟩⟩

theorem coinConfig_bijective : Function.Bijective (coinConfig (L := L)) := by
  refine ⟨fun b b' h => funext fun x => ?_, fun η => ⟨fun x => (η : _ → ℤ) x == 1, ?_⟩⟩
  · have := congrFun (congrArg Subtype.val h) x
    simp only [coinConfig, Nat.cast_inj] at this
    revert this
    cases b x <;> cases b' x <;> simp
  · refine Subtype.ext <| funext fun x => ?_
    have h1 := η.nonneg x
    have h2 := η.isStable x
    rw [directedMatrix_self] at h2
    simp only [Pi.zero_apply] at h1
    change (((η : _ → ℤ) x == 1).toNat : ℤ) = _
    obtain h | h : (η : _ → ℤ) x = 0 ∨ (η : _ → ℤ) x = 1 := by omega
    all_goals simp [h]

theorem card_stableConfig_directed (L : ℕ) :
    Fintype.card (StableConfig (directedMatrix L)) = 2 ^ Fintype.card (TriangleSite L) := by
  rw [← Fintype.card_of_bijective (coinConfig_bijective (L := L)), Fintype.card_fun,
    Fintype.card_bool]

/-- **All stable configurations of the directed sandpile are recurrent.** -/
theorem recurrentConfigs_directed (L : ℕ) :
    recurrentConfigs (isTopplingMatrix_directed L) = univ := by
  refine eq_univ_of_card _ ?_
  have h := card_recurrentConfigs (isTopplingMatrix_directed L)
  rw [det_directedMatrix] at h
  rw [card_stableConfig_directed]
  exact_mod_cast h

/-- **In the stationary state the heights are independent fair coins**: every stable
configuration has the same probability. -/
theorem uniformRecurrent_directed (η : StableConfig (directedMatrix L)) :
    uniformRecurrent (isTopplingMatrix_directed L) η
      = ((2 : ℝ) ^ Fintype.card (TriangleSite L))⁻¹ := by
  rw [uniformRecurrent_of_mem (by rw [recurrentConfigs_directed]; exact mem_univ _),
    recurrentConfigs_directed, card_univ, card_stableConfig_directed, Nat.cast_pow,
    Nat.cast_two]

/-! ### The avalanche of a grain added at the top -/

/-- The number of grains at `(t, k)`, and `0` outside of the triangle. -/
def height (b : TriangleSite L → Bool) (t k : ℕ) : ℕ :=
  if h : t < L ∧ k < t + 1 then (b ⟨⟨t, h.1⟩, ⟨k, h.2⟩⟩).toNat else 0

theorem height_le_one (b : TriangleSite L → Bool) (t k : ℕ) : height b t k ≤ 1 := by
  unfold height
  split_ifs
  exacts [Bool.toNat_le _, Nat.zero_le _]

/-- How often the site `(t, k)` topples after a grain has been added at the top: the top topples
if it was occupied, and another site if its grain and those from above make two. -/
def fires (b : TriangleSite L → Bool) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then height b 0 0 else 0
  | t + 1, k =>
    if 2 ≤ height b (t + 1) k + (fires b t k + if k = 0 then 0 else fires b t (k - 1)) then 1
    else 0

/-- The number of sites of the row `t` that topple. -/
def rowCount (b : TriangleSite L → Bool) (t : ℕ) : ℕ := ∑ k ∈ range (t + 1), fires b t k

theorem fires_le_one (b : TriangleSite L → Bool) (t k : ℕ) : fires b t k ≤ 1 := by
  cases t with
  | zero =>
    rw [fires]
    split_ifs
    exacts [height_le_one _ _ _, Nat.zero_le _]
  | succ t =>
    rw [fires]
    split_ifs <;> omega

theorem fires_eq_zero_of_lt (b : TriangleSite L → Bool) {t k : ℕ} (h : t < k) :
    fires b t k = 0 := by
  induction t generalizing k with
  | zero => rw [fires, ite_eq_right h.ne']
  | succ t ih =>
    have h0 : height b (t + 1) k = 0 := dite_eq_right (by omega)
    rw [fires, h0, ih (by omega), ite_eq_right (show ¬k = 0 by omega), ih (by omega)]
    rfl

private theorem sum_range_interval {lo n N : ℕ} (h : lo + n ≤ N) :
    ∑ k ∈ range N, (if lo ≤ k ∧ k < lo + n then 1 else 0) = n := by
  have e : (range N).filter (fun k => lo ≤ k ∧ k < lo + n) = Ico lo (lo + n) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [sum_boole, e, Nat.card_Ico, Nat.cast_id, Nat.add_sub_cancel_left]

/-- **From one row to the next**: if the sites `lo ≤ k < lo + n` of the row `t` topple, `n ≥ 1`,
then in the row `t + 1` the `n - 1` inner receivers topple, and each of the two outer ones if it
was occupied. -/
theorem fires_succ_of_interval (b : TriangleSite L → Bool) {t lo n : ℕ} (hn : 0 < n)
    (h : ∀ k, fires b t k = if lo ≤ k ∧ k < lo + n then 1 else 0) (k : ℕ) :
    fires b (t + 1) k
      = if lo + 1 - height b (t + 1) lo ≤ k ∧
          k < lo + 1 - height b (t + 1) lo
            + (n - 1 + height b (t + 1) lo + height b (t + 1) (lo + n))
        then 1 else 0 := by
  have h1 := height_le_one b (t + 1) lo
  have h2 := height_le_one b (t + 1) (lo + n)
  have h3 := height_le_one b (t + 1) k
  have e1 : k = lo → height b (t + 1) k = height b (t + 1) lo := fun e => by rw [e]
  have e2 : k = lo + n → height b (t + 1) k = height b (t + 1) (lo + n) := fun e => by rw [e]
  rw [fires, h, h]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  split_ifs <;> omega

/-- **In every row the toppling sites form an interval.** -/
theorem exists_fires_eq_ite (b : TriangleSite L → Bool) (t : ℕ) :
    ∃ lo, ∀ k, fires b t k = if lo ≤ k ∧ k < lo + rowCount b t then 1 else 0 := by
  induction t with
  | zero =>
    refine ⟨0, fun k => ?_⟩
    have h1 := height_le_one b 0 0
    have h0 : rowCount b 0 = height b 0 0 := by
      rw [rowCount, sum_range_one, fires, ite_eq_left rfl]
    rw [h0, fires]
    split_ifs <;> omega
  | succ t ih =>
    obtain ⟨lo, h⟩ := ih
    rcases Nat.eq_zero_or_pos (rowCount b t) with h0 | hn
    · have hzero : ∀ k, fires b t k = 0 := fun k => by
        rw [h, h0, ite_eq_right (by omega)]
      have hnext : ∀ k, fires b (t + 1) k = 0 := fun k => by
        have := height_le_one b (t + 1) k
        rw [fires, hzero, hzero, ite_eq_right (by split_ifs <;> omega)]
      refine ⟨0, fun k => ?_⟩
      have hc : rowCount b (t + 1) = 0 := sum_eq_zero fun k _ => hnext k
      rw [hnext, hc, ite_eq_right (by omega)]
    have hstep := fires_succ_of_interval b hn h
    -- the interval stays inside the row
    have hlo : lo + rowCount b t ≤ t + 1 := by
      by_contra hc
      have h1 := h (lo + rowCount b t - 1)
      rw [ite_eq_left (by omega), fires_eq_zero_of_lt b (by omega)] at h1
      exact zero_ne_one h1
    have h1 := height_le_one b (t + 1) lo
    have h2 := height_le_one b (t + 1) (lo + rowCount b t)
    refine ⟨lo + 1 - height b (t + 1) lo, fun k => ?_⟩
    have hc : rowCount b (t + 1) = rowCount b t - 1 + height b (t + 1) lo
        + height b (t + 1) (lo + rowCount b t) := by
      rw [rowCount, sum_congr rfl fun k _ => hstep k, sum_range_interval (by omega)]
    rw [hc]
    exact hstep k

/-- The number of toppling sites of the next row. -/
theorem rowCount_succ {b : TriangleSite L → Bool} {t lo : ℕ} (hn : 0 < rowCount b t)
    (h : ∀ k, fires b t k = if lo ≤ k ∧ k < lo + rowCount b t then 1 else 0) :
    rowCount b (t + 1) = rowCount b t - 1 + height b (t + 1) lo
      + height b (t + 1) (lo + rowCount b t) := by
  have hlo : lo + rowCount b t ≤ t + 1 := by
    by_contra hc
    have h1 := h (lo + rowCount b t - 1)
    rw [ite_eq_left (by omega), fires_eq_zero_of_lt b (by omega)] at h1
    exact zero_ne_one h1
  have h1 := height_le_one b (t + 1) lo
  have h2 := height_le_one b (t + 1) (lo + rowCount b t)
  conv_lhs => rw [rowCount]
  rw [sum_congr rfl fun k _ => fires_succ_of_interval b hn h k, sum_range_interval (by omega)]

/-- The top site. -/
def topSite (hL : 0 < L) : TriangleSite L := ⟨⟨0, hL⟩, ⟨0, Nat.zero_lt_one⟩⟩

private theorem sum_ite_site (c : ℤ) (t j : ℕ) (ht : t < L) :
    ∑ x : TriangleSite L, (if (x.1 : ℕ) = t ∧ (x.2 : ℕ) = j then c else 0)
      = if j ≤ t then c else 0 := by
  split_ifs with h
  · rw [sum_eq_single_of_mem (⟨⟨t, ht⟩, ⟨j, Nat.lt_succ_of_le h⟩⟩ : TriangleSite L) (mem_univ _),
      ite_eq_left ⟨rfl, rfl⟩]
    rintro ⟨⟨t', ht'⟩, ⟨j', hj'⟩⟩ - hne
    refine ite_eq_right fun e => hne ?_
    obtain ⟨rfl, rfl⟩ : t' = t ∧ j' = j := e
    rfl
  · refine sum_eq_zero fun x _ => ite_eq_right fun e => h ?_
    have := x.2.isLt
    omega

/-- **The avalanche of a grain added at the top**: every site topples at most once, as `fires`
says. -/
theorem odometer_directed (hL : 0 < L) (b : TriangleSite L → Bool) (x : TriangleSite L) :
    odometer (directedMatrix L) (coinConfig b + grains (Pi.single (topSite hL) 1)) x
      = fires b x.1 x.2 := by
  have hΔ := isTopplingMatrix_directed L
  set e : TriangleSite L → ℤ := coinConfig b + grains (Pi.single (topSite hL) 1) with he
  have he0 : 0 ≤ e := add_nonneg (coinConfig b).nonneg (grains_nonneg _)
  set u := odometer (directedMatrix L) e with hu
  have hu0 : 0 ≤ u := odometer_nonneg hΔ he0
  -- the balance of one site
  have hbal : ∀ y : TriangleSite L,
      0 ≤ e y - (2 * u y - ∑ x, if IsBelow x y then u x else 0) ∧
        e y - (2 * u y - ∑ x, if IsBelow x y then u x else 0) < 2 := fun y => by
    have h : stabilize (directedMatrix L) e y
        = e y - (2 * u y - ∑ x, if IsBelow x y then u x else 0) := by
      rw [stabilize, topple, Pi.sub_apply, ← hu]
      congr 1
      have h : ∀ x, u x * directedMatrix L x y
          = (if x = y then 2 * u x else 0) - if IsBelow x y then u x else 0 := fun x => by
        rw [directedMatrix]
        split_ifs <;> ring
      simp only [vecMul, dotProduct, h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [← h]
    exact ⟨stabilize_nonneg hΔ he0 y, by
      simpa only [directedMatrix_self] using isStable_stabilize hΔ he0 y⟩
  have hey : ∀ y : TriangleSite L, e y = height b y.1 y.2 + if y = topSite hL then 1 else 0 :=
    fun y => by
      have h1 : height b y.1 y.2 = (b y).toNat := by
        rw [height, dite_eq_left ⟨y.1.isLt, y.2.isLt⟩]
      rw [h1]
      simp only [he, Pi.add_apply, coinConfig, grains, Pi.single_apply]
      split_ifs <;> simp
  obtain ⟨⟨t, ht⟩, ⟨k, hk⟩⟩ := x
  change u _ = (fires b t k : ℤ)
  induction t generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
    have h := hbal (topSite hL)
    have hz : ∑ x, (if IsBelow x (topSite hL) then u x else 0) = 0 :=
      sum_eq_zero fun x _ => ite_eq_right fun h => by
        have := h.1
        simp [topSite] at this
    have hh := height_le_one b 0 0
    rw [hz, sub_zero, hey, ite_eq_left rfl] at h
    have h0 := hu0 (topSite hL)
    simp only [Pi.zero_apply] at h0
    change u (topSite hL) = _
    rw [fires, ite_eq_left rfl]
    simp only [topSite] at h h0 ⊢
    omega
  | succ t ih =>
    have hk' : k < t + 1 + 1 := hk
    set y : TriangleSite L := ⟨⟨t + 1, ht⟩, ⟨k, hk⟩⟩ with hy
    have htL : t < L := by omega
    have hz : ∑ x, (if IsBelow x y then u x else 0)
        = (fires b t k : ℤ) + if k = 0 then 0 else (fires b t (k - 1) : ℤ) := by
      have hsplit : ∀ x : TriangleSite L, (if IsBelow x y then u x else 0)
          = (if (x.1 : ℕ) = t ∧ (x.2 : ℕ) = k then (fires b t k : ℤ) else 0)
            + if (x.1 : ℕ) = t ∧ (x.2 : ℕ) = k - 1 then
              (if k = 0 then 0 else (fires b t (k - 1) : ℤ)) else 0 := fun x => by
        have hb : IsBelow x y ↔ (x.1 : ℕ) = t ∧ ((x.2 : ℕ) = k ∨ (x.2 : ℕ) + 1 = k) := by
          change (t + 1 = (x.1 : ℕ) + 1 ∧ (k = x.2 ∨ k = x.2 + 1)) ↔ _
          omega
        obtain ⟨⟨t', ht'⟩, ⟨j, hj⟩⟩ := x
        by_cases htt : t' = t
        swap
        · rw [ite_eq_right fun h => htt (hb.1 h).1, ite_eq_right fun h => htt h.1,
            ite_eq_right fun h => htt h.1, add_zero]
        subst htt
        have hux := ih ht' j hj
        simp only [hb, hux, true_and]
        by_cases h1 : j = k
        · subst h1
          rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl]
          split_ifs <;> omega
        by_cases h2 : j + 1 = k
        · obtain rfl : j = k - 1 := by omega
          rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left rfl,
            ite_eq_right (by omega), zero_add]
        · rw [ite_eq_right (by omega), ite_eq_right h1, zero_add]
          split_ifs <;> omega
      rw [sum_congr rfl fun x _ => hsplit x, sum_add_distrib, sum_ite_site _ t k htL,
        sum_ite_site _ t (k - 1) htL, ite_eq_left (show k - 1 ≤ t by omega)]
      congr 1
      split_ifs with h1
      · rfl
      · rw [fires_eq_zero_of_lt b (by omega), Nat.cast_zero]
    have h := hbal y
    have hne : y ≠ topSite hL := fun e => by
      have := congrArg (fun w : TriangleSite L => (w.1 : ℕ)) e
      simp [hy, topSite] at this
    rw [hz, hey, ite_eq_right hne, add_zero] at h
    have h0 := hu0 y
    simp only [Pi.zero_apply] at h0
    have hh := height_le_one b (t + 1) k
    have hf1 := fires_le_one b t k
    have hf2 := fires_le_one b t (k - 1)
    change u y = (fires b (t + 1) k : ℤ)
    set r : ℤ := (fires b t k : ℤ) + if k = 0 then 0 else (fires b t (k - 1) : ℤ) with hr
    change 0 ≤ (height b (t + 1) k : ℤ) - (2 * u y - r) ∧
      (height b (t + 1) k : ℤ) - (2 * u y - r) < 2 at h
    have hr' : r = ((fires b t k + if k = 0 then 0 else fires b t (k - 1) : ℕ) : ℤ) := by
      rw [hr]
      split_ifs <;> simp
    rw [fires]
    split_ifs at h ⊢ <;> omega

end PhysicsMath.StatisticalMechanics.Sandpiles
