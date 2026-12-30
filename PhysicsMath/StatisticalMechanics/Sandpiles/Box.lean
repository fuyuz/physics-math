module

public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.StatisticalMechanics.Sandpiles.Avalanches

/-!
# The box: avalanches without a characteristic size, and why conservation matters

The sites are those of the box `{1, …, L} ^ d`. A site topples with `2 d + m` grains and gives one
to each neighbour; grains leave at the boundary, and `m` of them are lost at every toppling.

Without loss (`m = 0`) the mean size of the avalanches that start near the centre grows like `L²`:
a large system has no characteristic size. Here "no characteristic size" means this statement
about mean sizes. With a loss `m > 0` the mean size is at most `1 / m` however large the box is,
and the influence of a grain decays exponentially with the distance.

## Physical assumptions
The rule of toppling of `Toppling.lean`, the random addition of grains of `Stationary.lean` and the
assumption that an avalanche is over before the next grain is added. These are inputs that describe
a model; that real piles behave like it is not claimed.

## Main definitions
- `boxMatrix d L m`: the toppling matrix of the box

## Main results
- `isTopplingMatrix_box`
- `le_meanSize_box`, `meanSize_box_le`:
  `((L + 1)² / 4 - |x - c|²) / (2 d) ≤ s x ≤ x i (L + 1 - x i) / 2`
- `tendsto_meanSize_centre`: next to the centre `s` tends to infinity
- `meanSize_box_le_inv`, `green_box_le`: with a loss, `s ≤ 1 / m` and
  `G x y ≤ (2 d / (2 d + m)) ^ |x - y| / m`

## Not covered
The exponents of the distribution of avalanche sizes in two and more dimensions, height
probabilities (Majumdar and Dhar, Priezzhev), the relation to the Potts model, waves of
topplings, sandpiles with a critical slope that are not abelian, infinite systems.

## References
- P. Bak, C. Tang, K. Wiesenfeld, *Self-organized criticality*, Phys. Rev. A **38**, 364 (1988)
- D. Dhar, *Self-organized critical state of sandpile automaton models*, Phys. Rev. Lett. **64**,
  1613 (1990)
- D. Dhar, *Theoretical studies of self-organized criticality*, Physica A **369**, 29 (2006)
-/

@[expose] public section

open Finset Matrix Filter

namespace PhysicsMath.StatisticalMechanics.Sandpiles

variable {d L m : ℕ}

/-- The coordinates `1, …, L` of a site of the box. -/
def boxPos (x : Fin d → Fin L) : Fin d → ℤ := fun i => (x i : ℤ) + 1

/-- The `2 d` unit vectors. -/
def boxStep (q : Fin d × Bool) : Fin d → ℤ := Pi.single q.1 (if q.2 then 1 else -1)

/-- A point of the lattice lies in the box. -/
def InBox (L : ℕ) (a : Fin d → ℤ) : Prop := ∀ i, 1 ≤ a i ∧ a i ≤ (L : ℤ)

instance (a : Fin d → ℤ) : Decidable (InBox L a) := Fintype.decidableForallFintype

/-- The toppling matrix of the box `{1, …, L} ^ d`: a site topples with `2 d + m` grains and
gives one to each of its neighbours. -/
def boxMatrix (d L m : ℕ) : Matrix (Fin d → Fin L) (Fin d → Fin L) ℤ := fun x y =>
  (if x = y then 2 * (d : ℤ) + m else 0) - ∑ q, if boxPos y = boxPos x + boxStep q then 1 else 0

theorem inBox_boxPos (x : Fin d → Fin L) : InBox L (boxPos x) := fun i => by
  have := (x i).isLt
  simp only [boxPos]
  omega

theorem boxPos_injective : Function.Injective (boxPos : (Fin d → Fin L) → Fin d → ℤ) :=
  fun x y h => funext fun i => Fin.ext (by
    have := congrFun h i
    simp only [boxPos] at this
    omega)

theorem exists_boxPos_eq {a : Fin d → ℤ} (h : InBox L a) : ∃ y : Fin d → Fin L, boxPos y = a := by
  refine ⟨fun i => ⟨(a i - 1).toNat, by have := h i; omega⟩, funext fun i => ?_⟩
  have := h i
  simp only [boxPos]
  omega

/-- A sum over the sites of the box that only sees the point `a`. -/
private theorem sum_ite_boxPos (g : (Fin d → ℤ) → ℝ) (a : Fin d → ℤ) :
    ∑ y : Fin d → Fin L, (if boxPos y = a then g (boxPos y) else 0)
      = if InBox L a then g a else 0 := by
  split_ifs with h
  · obtain ⟨y₀, rfl⟩ := exists_boxPos_eq h
    rw [sum_eq_single_of_mem y₀ (mem_univ _)
      fun y _ hy => ite_eq_right fun e => hy (boxPos_injective e), ite_eq_left rfl]
  · exact sum_eq_zero fun y _ => ite_eq_right fun e => h (by rw [← e]; exact inBox_boxPos y)

/-- The action of the toppling matrix on a function of the coordinates: the values at the
neighbours outside of the box are missing. -/
theorem realMatrix_box_mulVec (g : (Fin d → ℤ) → ℝ) (x : Fin d → Fin L) :
    (realMatrix (boxMatrix d L m) *ᵥ fun y => g (boxPos y)) x
      = (2 * d + m) * g (boxPos x)
        - ∑ q, if InBox L (boxPos x + boxStep q) then g (boxPos x + boxStep q) else 0 := by
  have h : ∀ y, realMatrix (boxMatrix d L m) x y * g (boxPos y)
      = (if x = y then (2 * d + m) * g (boxPos y) else 0)
        - ∑ q, if boxPos y = boxPos x + boxStep q then g (boxPos y) else 0 := fun y => by
    simp only [realMatrix_apply, boxMatrix, Int.cast_sub, Int.cast_sum, sub_mul, sum_mul]
    congr 1
    · split_ifs <;> simp
    · exact sum_congr rfl fun q _ => by split_ifs <;> simp
  simp only [mulVec, dotProduct, h, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_ite_boxPos g _

/-- The number of grains that leave the system when `x` topples. -/
theorem sum_boxMatrix (x : Fin d → Fin L) :
    ∑ y, (boxMatrix d L m x y : ℝ)
      = m + ∑ q, if InBox L (boxPos x + boxStep q) then 0 else 1 := by
  have h := realMatrix_box_mulVec (m := m) (fun _ => 1) x
  simp only [mulVec, dotProduct, mul_one, realMatrix_apply] at h
  have h2 : ∑ q : Fin d × Bool, (if InBox L (boxPos x + boxStep q) then (0 : ℝ) else 1)
      = 2 * d - ∑ q, if InBox L (boxPos x + boxStep q) then (1 : ℝ) else 0 := by
    have e : ∀ q : Fin d × Bool, (if InBox L (boxPos x + boxStep q) then (0 : ℝ) else 1)
        = 1 - if InBox L (boxPos x + boxStep q) then (1 : ℝ) else 0 := fun q => by
      split_ifs <;> ring
    rw [sum_congr rfl fun q _ => e q, sum_sub_distrib]
    simp [mul_comm]
  rw [h, h2]
  ring

theorem le_sum_boxMatrix (x : Fin d → Fin L) : (m : ℝ) ≤ ∑ y, (boxMatrix d L m x y : ℝ) := by
  rw [sum_boxMatrix]
  exact le_add_of_nonneg_right (sum_nonneg fun q _ => by split_ifs <;> norm_num)

/-- **The box is a sandpile** if it has a boundary (`d > 0`) or a loss (`m > 0`). -/
theorem isTopplingMatrix_box (h : 0 < d ∨ 0 < m) : IsTopplingMatrix (boxMatrix d L m) := by
  have hrow : ∀ x : Fin d → Fin L, (m : ℤ) ≤ ∑ y, boxMatrix d L m x y := fun x => by
    have := le_sum_boxMatrix (m := m) x
    exact_mod_cast this
  refine ⟨fun x y hxy => ?_, fun x => (Int.natCast_nonneg m).trans (hrow x), fun x => ?_⟩
  · rw [boxMatrix, ite_eq_right hxy, zero_sub, neg_nonpos]
    exact sum_nonneg fun q _ => by split_ifs <;> norm_num
  rcases Nat.eq_zero_or_pos m with hm | hm
  swap
  · exact ⟨x, .refl, lt_of_lt_of_le (by exact_mod_cast hm) (hrow x)⟩
  have hd : 0 < d := h.resolve_right (by omega)
  set i : Fin d := ⟨0, hd⟩
  induction hk : (x i : ℕ) generalizing x with
  | zero =>
    refine ⟨x, .refl, ?_⟩
    have hout : ¬InBox L (boxPos x + boxStep (i, false)) := fun hin => by
      have := (hin i).1
      simp [boxPos, boxStep, hk] at this
    have h1 := single_le_sum (s := univ)
      (f := fun q => if InBox L (boxPos x + boxStep q) then (0 : ℝ) else 1)
      (fun q _ => by split_ifs <;> norm_num) (mem_univ (i, false))
    rw [ite_eq_right hout] at h1
    have h2 : (0 : ℝ) < ∑ y, (boxMatrix d L m x y : ℝ) := by
      rw [sum_boxMatrix]
      exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) (zero_lt_one.trans_le h1)
    exact_mod_cast h2
  | succ k ih =>
    have hkL : k < L := by
      have := (x i).isLt
      omega
    set x' : Fin d → Fin L := Function.update x i ⟨k, hkL⟩ with hx'
    have hpos : boxPos x' = boxPos x + boxStep (i, false) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [boxPos, boxStep, hx', hk]
      · simp [boxPos, boxStep, hx', hj]
    have hlt : boxMatrix d L m x x' < 0 := by
      have hne : x ≠ x' := fun e => by
        have h0 := congrArg (fun z : Fin d → Fin L => (z i : ℕ)) e
        simp only [hx', Function.update_self] at h0
        omega
      rw [boxMatrix, ite_eq_right hne, zero_sub, neg_lt_zero]
      refine zero_lt_one.trans_le (le_trans
        (show (1 : ℤ) ≤ if boxPos x' = boxPos x + boxStep (i, false) then 1 else 0 from
        (ite_eq_left hpos).ge)
        (single_le_sum (f := fun q => if boxPos x' = boxPos x + boxStep q then (1 : ℤ) else 0)
          (fun q _ => by split_ifs <;> norm_num) (mem_univ (i, false))))
    obtain ⟨y, hxy, hy⟩ := ih x' (by simp [hx'])
    exact ⟨y, .head hlt hxy, hy⟩

/-! ### Barriers: the mean size of the avalanches -/

/-- A sum over the unit vectors. -/
private theorem sum_boxStep (g : (Fin d → ℤ) → ℝ) (a : Fin d → ℤ) :
    ∑ q, g (a + boxStep q)
      = ∑ i, (g (a + Pi.single i 1) + g (a + Pi.single i (-1))) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by rw [Fintype.sum_bool]; rfl

/-- One step changes only one coordinate, and by one. -/
private theorem boxStep_apply (q : Fin d × Bool) (i : Fin d) :
    boxStep q i = if i = q.1 then (if q.2 then 1 else -1) else 0 := by
  rw [boxStep, Pi.single_apply]

/-- The barrier `x_j (L + 1 - x_j) / 2`. -/
private theorem one_le_mulVec_upper (j : Fin d) (x : Fin d → Fin L) :
    1 ≤ (realMatrix (boxMatrix d L 0) *ᵥ
      fun y => (boxPos y j : ℝ) * (L + 1 - boxPos y j) / 2) x := by
  set g : (Fin d → ℤ) → ℝ := fun a => (a j : ℝ) * (L + 1 - a j) / 2 with hg
  have h := realMatrix_box_mulVec (m := 0) g x
  refine le_of_le_of_eq ?_ h.symm
  set a := boxPos x with ha
  have hlap : (2 * d) * g a - ∑ q, g (a + boxStep q) = 1 := by
    have hpair : ∀ i, g (a + Pi.single i 1) + g (a + Pi.single i (-1))
        = 2 * g a - if i = j then 1 else 0 := fun i => by
      rcases eq_or_ne i j with rfl | hij
      · simp only [hg, Pi.add_apply, Pi.single_eq_same, ite_true]
        push_cast
        ring
      · simp only [hg, Pi.add_apply, Pi.single_eq_of_ne hij.symm, add_zero, hij, ite_false]
        ring
    rw [sum_boxStep, sum_congr rfl fun i _ => hpair i, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, sum_ite_eq', ite_eq_left (mem_univ _), nsmul_eq_mul]
    ring
  have hin := inBox_boxPos x
  have hout : ∑ q, (if InBox L (a + boxStep q) then g (a + boxStep q) else 0)
      ≤ ∑ q, g (a + boxStep q) := by
    refine sum_le_sum fun q _ => ?_
    split_ifs with hq
    · exact le_rfl
    have hbound : 0 ≤ (a + boxStep q) j ∧ (a + boxStep q) j ≤ L + 1 := by
      have := hin j
      rw [← ha] at this
      rw [Pi.add_apply, boxStep_apply]
      split_ifs <;> omega
    have h1 : (0 : ℝ) ≤ ((a + boxStep q) j : ℝ) := by exact_mod_cast hbound.1
    have h2 : ((a + boxStep q) j : ℝ) ≤ L + 1 := by exact_mod_cast hbound.2
    exact div_nonneg (mul_nonneg h1 (sub_nonneg.2 h2)) zero_le_two
  rw [Nat.cast_zero, add_zero]
  linarith

/-- **The mean size is at most `x_i (L + 1 - x_i) / 2`** for every direction `i`. -/
theorem meanSize_box_le (i : Fin d) (x : Fin d → Fin L) :
    meanSize (boxMatrix d L 0) x ≤ (boxPos x i : ℝ) * (L + 1 - boxPos x i) / 2 :=
  (isTopplingMatrix_box (Or.inl i.pos)).meanSize_le (fun y => one_le_mulVec_upper i y) x

/-- **The mean size is at most `(L + 1)² / 8`** everywhere. -/
theorem meanSize_box_le_sq (hd : 0 < d) (x : Fin d → Fin L) :
    meanSize (boxMatrix d L 0) x ≤ (L + 1) ^ 2 / 8 := by
  refine (meanSize_box_le ⟨0, hd⟩ x).trans ?_
  nlinarith [sq_nonneg ((boxPos x ⟨0, hd⟩ : ℝ) - (L + 1) / 2)]

/-- **The mean size is at least `((L + 1)² / 4 - |x - c|²) / (2 d)`**, with `c` the centre. -/
theorem le_meanSize_box (hd : 0 < d) (x : Fin d → Fin L) :
    (((L + 1 : ℝ) / 2) ^ 2 - ∑ i, ((boxPos x i : ℝ) - (L + 1) / 2) ^ 2) / (2 * d)
      ≤ meanSize (boxMatrix d L 0) x := by
  set c : ℝ := (L + 1) / 2 with hc
  set g : (Fin d → ℤ) → ℝ := fun a => (c ^ 2 - ∑ i, ((a i : ℝ) - c) ^ 2) / (2 * d) with hg
  refine (isTopplingMatrix_box (Or.inl hd)).le_meanSize (f := fun y => g (boxPos y))
    (fun y => ?_) x
  rw [realMatrix_box_mulVec, Pi.one_apply, Nat.cast_zero, add_zero]
  set a := boxPos y with ha
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hshift : ∀ (i : Fin d) (s : ℤ), g (a + Pi.single i s)
      = g a - (2 * s * (a i - c) + s ^ 2) / (2 * d) := fun i s => by
    have h : ∑ k, (((a + Pi.single i s : Fin d → ℤ) k : ℝ) - c) ^ 2
        = ∑ k, ((a k : ℝ) - c) ^ 2 + (2 * s * (a i - c) + s ^ 2) := by
      have e : ∀ k, (((a + Pi.single i s : Fin d → ℤ) k : ℝ) - c) ^ 2
          = ((a k : ℝ) - c) ^ 2 + if k = i then 2 * s * ((a i : ℝ) - c) + s ^ 2 else 0 :=
        fun k => by
          rcases eq_or_ne k i with rfl | hk
          · simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
            push_cast
            ring
          · simp only [Pi.add_apply, Pi.single_eq_of_ne hk, add_zero, hk, ite_false]
      rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
    simp only [hg, h]
    ring
  have hlap : (2 * d) * g a - ∑ q, g (a + boxStep q) = 1 := by
    have hpair : ∀ i, g (a + Pi.single i 1) + g (a + Pi.single i (-1)) = 2 * g a - 1 / d :=
      fun i => by
        rw [hshift, hshift]
        push_cast
        ring
    rw [sum_boxStep, sum_congr rfl fun i _ => hpair i, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, mul_one_div_cancel hd0]
    ring
  have hout : ∑ q, g (a + boxStep q)
      ≤ ∑ q, if InBox L (a + boxStep q) then g (a + boxStep q) else 0 := by
    refine sum_le_sum fun q _ => ?_
    split_ifs with hq
    · exact le_rfl
    have hin := inBox_boxPos y
    rw [← ha] at hin
    -- the only coordinate that left the box is `q.1`, and it is `0` or `L + 1`
    have h1 : (((a + boxStep q) q.1 : ℝ) - c) ^ 2 = c ^ 2 := by
      have h2 : (a + boxStep q) q.1 = 0 ∨ (a + boxStep q) q.1 = L + 1 := by
        obtain ⟨k, hk⟩ := not_forall.1 hq
        rcases eq_or_ne k q.1 with rfl | hne
        · have := hin q.1
          rw [Pi.add_apply, boxStep_apply, ite_eq_left rfl] at hk ⊢
          split_ifs at hk ⊢ <;> omega
        · rw [Pi.add_apply, boxStep_apply, ite_eq_right hne, add_zero] at hk
          exact absurd (hin k) hk
      rcases h2 with h2 | h2
      · rw [h2, Int.cast_zero]
        ring
      · rw [h2, hc]
        push_cast
        ring
    have h3 := single_le_sum (s := univ) (f := fun k => (((a + boxStep q) k : ℝ) - c) ^ 2)
      (fun k _ => sq_nonneg _) (mem_univ q.1)
    rw [h1] at h3
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h3) (by positivity)
  linarith

/-- A site next to the centre of the box of side `L + 1`. -/
def centreSite (d L : ℕ) : Fin d → Fin (L + 1) := fun _ => ⟨L / 2, by omega⟩

/-- **No characteristic size**: the mean size of the avalanches that start next to the centre
grows without bound with the size of the box. -/
theorem tendsto_meanSize_centre (hd : 0 < d) :
    Tendsto (fun L => meanSize (boxMatrix d (L + 1) 0) (centreSite d L)) atTop atTop := by
  have hlow : ∀ L : ℕ, (((L : ℝ) + 2) ^ 2 - d) / (8 * d)
      ≤ meanSize (boxMatrix d (L + 1) 0) (centreSite d L) := fun L => by
    refine le_trans ?_ (le_meanSize_box hd _)
    have hsq : ∀ i : Fin d,
        ((boxPos (centreSite d L) i : ℝ) - (((L + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 ≤ 1 / 4 := fun i => by
      have h1 : (L : ℤ) ≤ 2 * (L / 2 : ℕ) + 1 := by omega
      have h2 : 2 * ((L / 2 : ℕ) : ℤ) ≤ L := by omega
      have h1' : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      have h2' : 2 * ((L / 2 : ℕ) : ℝ) ≤ L := by exact_mod_cast h2
      have e : (boxPos (centreSite d L) i : ℝ) = ((L / 2 : ℕ) : ℝ) + 1 := by
        simp only [boxPos, centreSite, Int.cast_add, Int.cast_natCast, Int.cast_one]
      rw [e, Nat.cast_add_one]
      nlinarith
    have hsum := sum_le_sum fun i (_ : i ∈ univ) => hsq i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (((L + 1 : ℕ) : ℝ) + 1) / 2 = ((L : ℝ) + 2) / 2 := by
      push_cast
      ring
    rw [e] at hsum ⊢
    nlinarith [mul_le_mul_of_nonneg_left hsum hd0.le]
  refine tendsto_atTop_mono hlow (Tendsto.atTop_div_const (by positivity) ?_)
  refine tendsto_atTop_add_const_right _ _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-! ### A loss at every toppling -/

/-- **With a loss there is no criticality**: the mean size is at most `1 / m` for every box. -/
theorem meanSize_box_le_inv (hm : 0 < m) (x : Fin d → Fin L) :
    meanSize (boxMatrix d L m) x ≤ (m : ℝ)⁻¹ :=
  (isTopplingMatrix_box (Or.inr hm)).meanSize_le_inv (by exact_mod_cast hm) le_sum_boxMatrix x

/-- **With a loss the influence of a grain decays exponentially** with the distance
`|x - y| = ∑ i, |x i - y i|`. -/
theorem green_box_le (hm : 0 < m) (x y : Fin d → Fin L) :
    green (boxMatrix d L m) x y
      ≤ (m : ℝ)⁻¹ * (2 * d / (2 * d + m)) ^ ∑ i, (boxPos x i - boxPos y i).natAbs := by
  set r : ℝ := 2 * d / (2 * d + m) with hr
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : (0 : ℝ) < 2 * d + m := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hden).2 (le_add_of_nonneg_right hmR.le)
  have hrd : (2 * d + m) * r = 2 * d := mul_div_cancel₀ _ hden.ne'
  set l : (Fin d → ℤ) → ℕ := fun a => ∑ i, (a i - boxPos y i).natAbs with hl
  set g : (Fin d → ℤ) → ℝ := fun a => (m : ℝ)⁻¹ * r ^ l a with hg
  have hg0 : ∀ a, 0 ≤ g a := fun a => mul_nonneg (inv_nonneg.2 hmR.le) (pow_nonneg hr0 _)
  refine (isTopplingMatrix_box (Or.inr hm)).green_le y (f := fun z => g (boxPos z))
    (fun z => ?_) x
  rw [realMatrix_box_mulVec]
  set a := boxPos z with ha
  have hin : ∑ q, (if InBox L (a + boxStep q) then g (a + boxStep q) else 0)
      ≤ ∑ q, g (a + boxStep q) := sum_le_sum fun q _ => by
    split_ifs
    exacts [le_rfl, hg0 _]
  have hcard : ∀ c : ℝ, ∑ _q : Fin d × Bool, c = 2 * d * c := fun c => by
    simp [mul_comm (d : ℝ)]
  rcases eq_or_ne z y with rfl | hzy
  · rw [Pi.single_eq_same]
    have hl0 : l a = 0 := by simp [hl, ha]
    have hl1 : ∀ q, l (a + boxStep q) = 1 := fun q => by
      have e : ∀ i, ((a + boxStep q) i - boxPos z i).natAbs = if i = q.1 then 1 else 0 :=
        fun i => by
          rw [Pi.add_apply, ← ha, add_sub_cancel_left, boxStep_apply]
          split_ifs <;> simp
      simp only [hl, e, sum_ite_eq', mem_univ, ite_true]
    have hsum : ∑ q, g (a + boxStep q) = 2 * d * ((m : ℝ)⁻¹ * r) := by
      rw [← hcard]
      exact sum_congr rfl fun q _ => by simp only [hg, hl1, pow_one]
    have hga : g a = (m : ℝ)⁻¹ := by simp only [hg, hl0, pow_zero, mul_one]
    have h2 : 2 * d * ((m : ℝ)⁻¹ * r) ≤ 2 * d * (m : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (inv_nonneg.2 hmR.le) hr1) (by positivity)
    have h3 : (2 * d + m) * (m : ℝ)⁻¹ = 2 * d * (m : ℝ)⁻¹ + 1 := by
      rw [add_mul, mul_inv_cancel₀ hmR.ne']
    rw [hga, h3]
    linarith
  · rw [Pi.single_eq_of_ne hzy]
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · exact absurd (funext fun i => i.elim0) hzy
      · exact h
    have hrpos : 0 < r := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    have hstep : ∀ q, r * g (a + boxStep q) ≤ g a := fun q => by
      have h : l a ≤ l (a + boxStep q) + 1 := by
        have e : ∀ i, (a i - boxPos y i).natAbs
            ≤ ((a + boxStep q) i - boxPos y i).natAbs + if i = q.1 then 1 else 0 := fun i => by
          rw [Pi.add_apply, boxStep_apply]
          split_ifs <;> omega
        refine (sum_le_sum fun i _ => e i).trans_eq ?_
        rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
      have h' := pow_le_pow_of_le_one hr0 hr1 h
      rw [pow_succ'] at h'
      have h'' := mul_le_mul_of_nonneg_left h' (inv_nonneg.2 hmR.le)
      simp only [hg]
      linarith
    have hsum : r * ∑ q, g (a + boxStep q) ≤ 2 * d * g a := by
      rw [mul_sum, ← hcard]
      exact sum_le_sum fun q _ => hstep q
    have h : ∑ q, g (a + boxStep q) ≤ (2 * d + m) * g a := by
      refine le_of_mul_le_mul_left (hsum.trans_eq ?_) hrpos
      linear_combination (-(g a)) * hrd
    linarith

end PhysicsMath.StatisticalMechanics.Sandpiles
