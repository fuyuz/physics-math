module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt

/-!
# Averages and variances over blocks of independent coins

A configuration is a finite set `S` of positions; independently each position belongs to it with the
probability `q`. `blockAverage q Λ f S` averages `f` over the positions of the block `Λ`, the others
staying as in `S`, and `blockVariance` is the variance of the same. Includes the Poincaré inequality
for two blocks of which the second is only refreshed when the first is in a given set, with the
optimal constant `1/(1 - √(1 - p))`. Pure mathematics; no physical assumption is used.

## Main results
- `blockAverage_union`, `blockAverage_blockAverage_of_subset`
- `blockAverage_blockVariance_le`: conditional variances are at most the variance
- `sum_sum_sq_sub_mean_eq`: the law of total variance for two independent variables
- `two_block_poincare`, `blockVariance_le_two_block`

## References
- N. Cancrini, F. Martinelli, C. Roberto, C. Toninelli, *Kinetically constrained spin models*,
  Probab. Theory Relat. Fields **140**, 459 (2008)
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

/-! ### The inequality for two blocks -/

/-- **The law of total variance** for two independent variables: the variance is the average
variance in `x` for fixed `y`, plus the variance of the conditional mean. -/
theorem sum_sum_sq_sub_mean_eq {X Y : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
    (hμ1 : ∑ x, μ x = 1) (F : X → Y → ℝ) :
    ∑ x, ∑ y, μ x * ν y * (F x y - ∑ x', ∑ y', μ x' * ν y' * F x' y') ^ 2
      = (∑ y, ν y * ∑ x, μ x * (F x y - ∑ x', μ x' * F x' y) ^ 2)
        + ∑ y, ν y * ((∑ x, μ x * F x y) - ∑ x', ∑ y', μ x' * ν y' * F x' y') ^ 2 := by
  set m : ℝ := ∑ x', ∑ y', μ x' * ν y' * F x' y' with hm
  set h : Y → ℝ := fun y => ∑ x, μ x * F x y with hh
  have hw0 : ∀ y, ∑ x, μ x * (F x y - h y) = 0 := fun y => by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ1, one_mul, hh, sub_self]
  have h1 : ∀ y, ∑ x, μ x * ν y * (F x y - m) ^ 2
      = (∑ x, μ x * (ν y * (F x y - h y) ^ 2)) + ν y * (h y - m) ^ 2 := fun y => by
    have h2 : ∀ x, μ x * ν y * (F x y - m) ^ 2 = μ x * (ν y * (F x y - h y) ^ 2)
        + (2 * ν y * (h y - m)) * (μ x * (F x y - h y))
        + (ν y * (h y - m) ^ 2) * μ x := fun x => by ring
    simp only [h2, sum_add_distrib, ← mul_sum, hw0, hμ1, mul_zero, add_zero, mul_one]
  rw [sum_comm]
  simp only [h1, sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun y _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- Cauchy-Schwarz for a weighted sum of functions, in the mean square with the weights `ν`. -/
theorem sum_mul_sq_sum_le {X Y : Type*} [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hν : ∀ y, 0 ≤ ν y) (H : Finset X) (v : X → Y → ℝ) :
    ∑ y, ν y * (∑ x ∈ H, μ x * v x y) ^ 2
      ≤ (∑ x ∈ H, μ x) * ∑ x ∈ H, μ x * ∑ y, ν y * v x y ^ 2 := by
  have h1 : ∀ y, (∑ x ∈ H, μ x * v x y) ^ 2 ≤ (∑ x ∈ H, μ x) * ∑ x ∈ H, μ x * v x y ^ 2 :=
    fun y => sum_sq_le_sum_mul_sum_of_sq_le_mul H (fun x _ => hμ x)
      (fun x _ => mul_nonneg (hμ x) (sq_nonneg _)) fun x _ => le_of_eq (by ring)
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (hν y)).trans_eq ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- **Poincaré's inequality for two independent variables, the second refreshed only if the first
lies in `G`**, a set of probability `p < 1`:
`(1 - √(1 - p)) Var f ≤ E[Var_X f] + E[1_G Var_Y f]`. -/
theorem two_block_poincare {X Y : Type*} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hμ1 : ∑ x, μ x = 1) (hν1 : ∑ y, ν y = 1)
    (G : Finset X) {p : ℝ} (hp : ∑ x ∈ G, μ x = p) (hp0 : 0 < p) (hp1 : p < 1)
    (F : X → Y → ℝ) :
    (1 - √(1 - p)) * ∑ x, ∑ y, μ x * ν y * (F x y - ∑ x', ∑ y', μ x' * ν y' * F x' y') ^ 2
      ≤ (∑ y, ν y * ∑ x, μ x * (F x y - ∑ x', μ x' * F x' y) ^ 2)
        + ∑ x ∈ G, μ x * ∑ y, ν y * (F x y - ∑ y', ν y' * F x y') ^ 2 := by
  classical
  set h : Y → ℝ := fun y => ∑ x, μ x * F x y with hh
  set m : ℝ := ∑ y, ν y * h y with hm
  set k : Y → ℝ := fun y => h y - m with hk
  set w : X → Y → ℝ := fun x y => F x y - h y with hw
  set a : X → ℝ := fun x => ∑ y, ν y * w x y with ha
  set v : X → Y → ℝ := fun x y => w x y - a x with hv
  have hmean : ∑ x', ∑ y', μ x' * ν y' * F x' y' = m := by
    rw [sum_comm, hm]
    refine sum_congr rfl fun y _ => ?_
    rw [hh, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hw0 : ∀ y, ∑ x, μ x * w x y = 0 := fun y => by
    simp only [hw, mul_sub, sum_sub_distrib, ← sum_mul, hμ1, one_mul, hh, sub_self]
  have hk0 : ∑ y, ν y * k y = 0 := by
    simp only [hk, mul_sub, sum_sub_distrib, ← sum_mul, hν1, one_mul, ← hm, sub_self]
  set W : ℝ := ∑ x, μ x * ∑ y, ν y * w x y ^ 2 with hW
  set V : ℝ := ∑ y, ν y * k y ^ 2 with hV
  have hfirst : ∑ y, ν y * ∑ x, μ x * (F x y - ∑ x', μ x' * F x' y) ^ 2 = W := by
    simp only [hW, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [hw, hh]; ring
  have htot : ∑ x, ∑ y, μ x * ν y * (F x y - m) ^ 2 = W + V := by
    rw [← hmean, sum_sum_sq_sub_mean_eq hμ1, hfirst, hmean]
  have hsecond : ∀ x, ∑ y, ν y * (F x y - ∑ y', ν y' * F x y') ^ 2
      = V + 2 * (∑ y, ν y * k y * v x y) + ∑ y, ν y * v x y ^ 2 := fun x => by
    have hax : a x = (∑ y', ν y' * F x y') - m := by
      simp only [ha, hw, mul_sub, sum_sub_distrib, hm]
    have h1 : ∀ y, ν y * (F x y - ∑ y', ν y' * F x y') ^ 2
        = ν y * k y ^ 2 + 2 * (ν y * k y * v x y) + ν y * v x y ^ 2 := fun y => by
      have e : F x y - ∑ y', ν y' * F x y' = k y + v x y := by
        simp only [hv, hw, hk, hax]
        ring
      rw [e]
      ring
    simp only [h1, sum_add_distrib, ← mul_sum, ← hV]
  set z : Y → ℝ := fun y => ∑ x ∈ G, μ x * v x y with hz
  have hv0 : ∀ y, ∑ x, μ x * v x y = 0 := fun y => by
    have h0 : ∑ x, μ x * a x = 0 := by
      have e : ∑ x, μ x * a x = ∑ y, ν y * ∑ x, μ x * w x y := by
        simp only [ha, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      simp only [e, hw0, mul_zero, sum_const_zero]
    simp only [hv, mul_sub, sum_sub_distrib, hw0, h0, sub_self]
  have hzc : ∀ y, ∑ x ∈ Gᶜ, μ x * v x y = -z y := fun y => by
    have h1 := sum_add_sum_compl G fun x => μ x * v x y
    rw [hv0] at h1
    simp only [hz]
    linarith
  have hcompl : ∑ x ∈ Gᶜ, μ x = 1 - p := by
    have h1 := sum_add_sum_compl G μ
    rw [hp, hμ1] at h1
    linarith
  set A : ℝ := ∑ x ∈ G, μ x * ∑ y, ν y * v x y ^ 2 with hA
  set B : ℝ := ∑ x ∈ Gᶜ, μ x * ∑ y, ν y * v x y ^ 2 with hB
  have hAB : A + B ≤ W := by
    rw [hA, hB, sum_add_sum_compl G fun x => μ x * ∑ y, ν y * v x y ^ 2, hW]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ x)
    have h1 : ∀ y, ν y * v x y ^ 2
        = ν y * w x y ^ 2 - 2 * a x * (ν y * w x y) + a x ^ 2 * ν y := fun y => by
      simp only [hv]
      ring
    simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hν1]
    nlinarith [sq_nonneg (a x)]
  set Z : ℝ := ∑ y, ν y * z y ^ 2 with hZ
  have hZA : Z ≤ p * A := by
    have h1 := sum_mul_sq_sum_le hμ hν G v
    rwa [hp] at h1
  have hZB : Z ≤ (1 - p) * B := by
    have h1 := sum_mul_sq_sum_le hμ hν Gᶜ v
    simp only [hzc, neg_sq, hcompl] at h1
    exact h1
  set s := √(1 - p) with hs
  have hs2 : s ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs1 : s < 1 := by
    have h1 : s ^ 2 < 1 := by linarith
    exact (pow_lt_one_iff_of_nonneg hs0.le two_ne_zero).1 h1
  set c := s * (1 - s) with hc
  have hc0 : 0 < c := mul_pos hs0 (sub_pos.2 hs1)
  have hrhs : ∑ x ∈ G, μ x * ∑ y, ν y * (F x y - ∑ y', ν y' * F x y') ^ 2
      = p * V + 2 * (∑ y, ν y * k y * z y) + A := by
    have h1 : ∑ x ∈ G, μ x * (2 * ∑ y, ν y * k y * v x y) = 2 * ∑ y, ν y * k y * z y := by
      simp only [hz, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    simp only [hsecond, mul_add, sum_add_distrib, ← sum_mul, hp, h1, ← hA]
  have hsq : 0 ≤ Z + c ^ 2 * V + 2 * c * ∑ y, ν y * k y * z y := by
    have e : Z + c ^ 2 * V + 2 * c * (∑ y, ν y * k y * z y)
        = ∑ y, ν y * (z y + c * k y) ^ 2 := by
      rw [hZ, hV, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [e]
    exact sum_nonneg fun y _ => mul_nonneg (hν y) (sq_nonneg _)
  have hZc : Z ≤ c * (s * (A + B) + A) := by
    have h1 : (1 - p) * B = s ^ 2 * B := by rw [hs2]
    have h2 : p * A = (1 - s) * (1 + s) * A := by
      rw [show p = 1 - s ^ 2 by linarith]
      ring
    have h3 := mul_le_mul_of_nonneg_left hZA hs0.le
    have h4 := mul_le_mul_of_nonneg_left hZB (sub_nonneg.2 hs1.le)
    rw [h2] at h3
    rw [h1] at h4
    have e : c * (s * (A + B) + A) = s * ((1 - s) * (1 + s) * A) + (1 - s) * (s ^ 2 * B) := by
      rw [hc]
      ring
    linarith
  rw [hmean, htot, hfirst, hrhs]
  have hfin : 0 ≤ (s * (A + B) + A) + c * V + 2 * ∑ y, ν y * k y * z y := by
    refine nonneg_of_mul_nonneg_right (a := c) ?_ hc0
    nlinarith [hsq, hZc]
  have hsW := mul_le_mul_of_nonneg_left hAB hs0.le
  have hcV : c * V = p * V - (1 - s) * V := by
    rw [hc, show p = 1 - s ^ 2 by linarith]
    ring
  linarith

/-! ### Blocks of coins -/

variable {q : ℝ} {Λ Λ₁ Λ₂ S S' T : Finset ℕ} {f g : Finset ℕ → ℝ}

/-- The probability `q^#T (1 - q)^(#Λ - #T)` of the configuration `T` of the block `Λ`. -/
def blockWeight (q : ℝ) (Λ T : Finset ℕ) : ℝ := q ^ #T * (1 - q) ^ (#Λ - #T)

/-- The average of `f` over the positions of `Λ`, the others staying as in `S`. -/
def blockAverage (q : ℝ) (Λ : Finset ℕ) (f : Finset ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ T ∈ Λ.powerset, blockWeight q Λ T * f (S \ Λ ∪ T)

/-- The variance of `f` over the positions of `Λ`, the others staying as in `S`. -/
def blockVariance (q : ℝ) (Λ : Finset ℕ) (f : Finset ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  blockAverage q Λ (fun U => (f U - blockAverage q Λ f S) ^ 2) S

theorem blockWeight_nonneg (hq : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ blockWeight q Λ T :=
  mul_nonneg (pow_nonneg hq _) (pow_nonneg (sub_nonneg.2 hq1) _)

theorem sum_blockWeight (q : ℝ) (Λ : Finset ℕ) : ∑ T ∈ Λ.powerset, blockWeight q Λ T = 1 := by
  have h := sum_pow_mul_eq_add_pow q (1 - q) Λ
  rwa [show q + (1 - q) = 1 by ring, one_pow] at h

theorem blockAverage_const (c : ℝ) : blockAverage q Λ (fun _ => c) S = c := by
  rw [blockAverage, ← sum_mul, sum_blockWeight, one_mul]

theorem blockAverage_add :
    blockAverage q Λ (fun U => f U + g U) S = blockAverage q Λ f S + blockAverage q Λ g S := by
  simp only [blockAverage, mul_add, sum_add_distrib]

theorem blockAverage_const_mul (c : ℝ) :
    blockAverage q Λ (fun U => c * f U) S = c * blockAverage q Λ f S := by
  simp only [blockAverage, mul_sum, mul_left_comm]

theorem blockAverage_sum {κ : Type*} (s : Finset κ) (F : κ → Finset ℕ → ℝ) :
    blockAverage q Λ (fun U => ∑ i ∈ s, F i U) S = ∑ i ∈ s, blockAverage q Λ (F i) S := by
  simp only [blockAverage, mul_sum]
  exact sum_comm

/-- The average only depends on the values at the configurations it runs over. -/
theorem blockAverage_congr (h : ∀ T ⊆ Λ, f (S \ Λ ∪ T) = g (S \ Λ ∪ T)) :
    blockAverage q Λ f S = blockAverage q Λ g S :=
  sum_congr rfl fun T hT => by rw [h T (mem_powerset.1 hT)]

theorem blockAverage_mono (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (h : ∀ T ⊆ Λ, f (S \ Λ ∪ T) ≤ g (S \ Λ ∪ T)) :
    blockAverage q Λ f S ≤ blockAverage q Λ g S :=
  sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (h T (mem_powerset.1 hT))
    (blockWeight_nonneg hq hq1)

theorem blockVariance_nonneg (hq : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ blockVariance q Λ f S :=
  sum_nonneg fun _ _ => mul_nonneg (blockWeight_nonneg hq hq1) (sq_nonneg _)

/-- A factor that does not depend on the block comes out of the average. -/
theorem blockAverage_mul_of_forall (h : ∀ T ⊆ Λ, g (S \ Λ ∪ T) = g S) :
    blockAverage q Λ (fun U => g U * f U) S = g S * blockAverage q Λ f S := by
  rw [← blockAverage_const_mul]
  exact blockAverage_congr fun T hT => by rw [h T hT]

/-- The average over `Λ` does not depend on the positions in `Λ`. -/
theorem blockAverage_sdiff_union (hT : T ⊆ Λ) :
    blockAverage q Λ f (S \ Λ ∪ T) = blockAverage q Λ f S := by
  have e : (S \ Λ ∪ T) \ Λ = S \ Λ := by
    rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hT, union_empty, _root_.sdiff_idem]
  simp only [blockAverage, e]

/-- **Averaging over two disjoint blocks** one after the other. -/
theorem blockAverage_union (h : Disjoint Λ₁ Λ₂) (f : Finset ℕ → ℝ) (S : Finset ℕ) :
    blockAverage q (Λ₁ ∪ Λ₂) f S = blockAverage q Λ₁ (blockAverage q Λ₂ f) S := by
  simp only [blockAverage, mul_sum]
  rw [← sum_product']
  have hsub : ∀ U ⊆ Λ₁, Disjoint U Λ₂ := fun U hU => h.mono_left hU
  symm
  refine sum_bij' (fun x _ => x.1 ∪ x.2) (fun T _ => (T ∩ Λ₁, T ∩ Λ₂)) (fun x hx => ?_)
    (fun T _ => ?_) (fun x hx => ?_) (fun T hT => ?_) (fun x hx => ?_)
  · rw [mem_product, mem_powerset, mem_powerset] at hx
    exact mem_powerset.2 (union_subset_union hx.1 hx.2)
  · exact mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_powerset.2 inter_subset_right⟩
  · rw [mem_product, mem_powerset, mem_powerset] at hx
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [union_inter_distrib_right, inter_eq_left.2 hx.1,
        disjoint_iff_inter_eq_empty.1 (h.symm.mono_left hx.2), union_empty]
    · dsimp only
      rw [union_inter_distrib_right, inter_eq_left.2 hx.2,
        disjoint_iff_inter_eq_empty.1 (hsub _ hx.1), empty_union]
  · rw [mem_powerset] at hT
    dsimp only
    rw [← inter_union_distrib_left, inter_eq_left.2 hT]
  · rw [mem_product, mem_powerset, mem_powerset] at hx
    have h1 : #(x.1 ∪ x.2) = #x.1 + #x.2 :=
      card_union_of_disjoint ((hsub _ hx.1).mono_right hx.2)
    have h2 : #(Λ₁ ∪ Λ₂) = #Λ₁ + #Λ₂ := card_union_of_disjoint h
    have h3 := card_le_card hx.1
    have h4 := card_le_card hx.2
    have e : (S \ Λ₁ ∪ x.1) \ Λ₂ ∪ x.2 = S \ (Λ₁ ∪ Λ₂) ∪ (x.1 ∪ x.2) := by
      rw [union_sdiff_distrib, sdiff_sdiff_left, sdiff_eq_self_of_disjoint (hsub _ hx.1),
        union_assoc]
    rw [e, blockWeight, blockWeight, blockWeight, h1, h2,
      show #Λ₁ + #Λ₂ - (#x.1 + #x.2) = (#Λ₁ - #x.1) + (#Λ₂ - #x.2) by omega, pow_add, pow_add]
    ring

/-- Averaging first over a part of the block changes nothing. -/
theorem blockAverage_blockAverage_of_subset (h : Λ₁ ⊆ Λ) (f : Finset ℕ → ℝ) (S : Finset ℕ) :
    blockAverage q Λ (blockAverage q Λ₁ f) S = blockAverage q Λ f S := by
  have e : Λ \ Λ₁ ∪ Λ₁ = Λ := sdiff_union_of_subset h
  rw [← e, blockAverage_union sdiff_disjoint, blockAverage_union sdiff_disjoint]
  refine blockAverage_congr fun T _ => ?_
  refine (blockAverage_congr (g := fun _ => _) fun U hU => blockAverage_sdiff_union hU).trans
    (blockAverage_const _)

/-- The variance is the average of the square minus the square of the average. -/
theorem blockVariance_eq : blockVariance q Λ f S
    = blockAverage q Λ (fun U => f U ^ 2) S - blockAverage q Λ f S ^ 2 := by
  set m := blockAverage q Λ f S with hm
  have e : (fun U => (f U - m) ^ 2) = fun U => f U ^ 2 + ((-2 * m) * f U + m ^ 2) := by
    funext U
    ring
  rw [blockVariance, ← hm, e, blockAverage_add, blockAverage_add, blockAverage_const_mul,
    blockAverage_const, ← hm]
  ring

/-- **The average of the conditional variance is at most the variance.** -/
theorem blockAverage_blockVariance_le (hq : 0 ≤ q) (hq1 : q ≤ 1) (h : Disjoint Λ₁ Λ₂) :
    blockAverage q Λ₁ (blockVariance q Λ₂ f) S ≤ blockVariance q (Λ₁ ∪ Λ₂) f S := by
  set F := blockAverage q Λ₂ f with hF
  have hv : blockVariance q Λ₂ f
      = fun U => blockAverage q Λ₂ (fun U => f U ^ 2) U + (-1) * F U ^ 2 := by
    funext U
    rw [blockVariance_eq, ← hF]
    ring
  have e : blockVariance q (Λ₁ ∪ Λ₂) f S
      = blockAverage q Λ₁ (blockVariance q Λ₂ f) S + blockVariance q Λ₁ F S := by
    rw [hv, blockAverage_add, blockAverage_const_mul, blockVariance_eq, blockVariance_eq,
      blockAverage_union h, blockAverage_union h]
    ring
  rw [e]
  exact le_add_of_nonneg_right (blockVariance_nonneg hq hq1)

/-- **The two-block inequality for blocks of coins**: `G` depends only on the positions of `Λ₁`
and has the probability `p` in `(0, 1)`. -/
theorem blockVariance_le_two_block (hq : 0 ≤ q) (hq1 : q ≤ 1) (h : Disjoint Λ₁ Λ₂)
    (G : Finset ℕ → Prop) [DecidablePred G] {p : ℝ}
    (hG : ∀ T₁ ⊆ Λ₁, ∀ T₂ ⊆ Λ₂, (G (S \ (Λ₁ ∪ Λ₂) ∪ (T₁ ∪ T₂)) ↔ G (S \ Λ₁ ∪ T₁)))
    (hp : blockAverage q Λ₁ (fun U => if G U then 1 else 0) S = p) (hp0 : 0 < p) (hp1 : p < 1)
    (f : Finset ℕ → ℝ) :
    (1 - √(1 - p)) * blockVariance q (Λ₁ ∪ Λ₂) f S
      ≤ blockAverage q (Λ₁ ∪ Λ₂) (blockVariance q Λ₁ f) S
        + blockAverage q (Λ₁ ∪ Λ₂) (fun U => if G U then blockVariance q Λ₂ f U else 0) S := by
  set F : Λ₁.powerset → Λ₂.powerset → ℝ :=
    fun x y => f (S \ (Λ₁ ∪ Λ₂) ∪ (x.1 ∪ y.1)) with hF
  set μ : Λ₁.powerset → ℝ := fun x => blockWeight q Λ₁ x.1 with hμ
  set ν : Λ₂.powerset → ℝ := fun y => blockWeight q Λ₂ y.1 with hν
  have hsum : ∀ (A : Finset ℕ) (g : Finset ℕ → ℝ),
      ∑ x : A.powerset, g x.1 = ∑ T ∈ A.powerset, g T := fun A g => sum_coe_sort _ g
  have hμ1 : ∑ x, μ x = 1 := by rw [hμ, hsum Λ₁ (blockWeight q Λ₁), sum_blockWeight]
  have hν1 : ∑ y, ν y = 1 := by rw [hν, hsum Λ₂ (blockWeight q Λ₂), sum_blockWeight]
  have hsub1 : ∀ x : Λ₁.powerset, x.1 ⊆ Λ₁ := fun x => mem_powerset.1 x.2
  have hsub2 : ∀ y : Λ₂.powerset, y.1 ⊆ Λ₂ := fun y => mem_powerset.1 y.2
  have havg : ∀ g : Finset ℕ → ℝ, blockAverage q (Λ₁ ∪ Λ₂) g S
      = ∑ x : Λ₁.powerset, ∑ y : Λ₂.powerset, μ x * ν y
          * g (S \ (Λ₁ ∪ Λ₂) ∪ (x.1 ∪ y.1)) := fun g => by
    rw [blockAverage_union h]
    simp only [blockAverage]
    rw [← hsum Λ₁]
    refine sum_congr rfl fun x _ => ?_
    rw [← hsum Λ₂, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have e : (S \ Λ₁ ∪ x.1) \ Λ₂ ∪ y.1 = S \ (Λ₁ ∪ Λ₂) ∪ (x.1 ∪ y.1) := by
      rw [union_sdiff_distrib, sdiff_sdiff_left,
        sdiff_eq_self_of_disjoint (h.mono_left (hsub1 x)), union_assoc]
    rw [e]
    simp only [hμ, hν, mul_assoc]
  have h1 : ∀ x : Λ₁.powerset, ∀ y : Λ₂.powerset,
      (S \ (Λ₁ ∪ Λ₂) ∪ (x.1 ∪ y.1)) \ Λ₁ = S \ (Λ₁ ∪ Λ₂) ∪ y.1 := fun x y => by
    ext a
    have h3 : a ∈ x.1 → a ∈ Λ₁ := fun ha => hsub1 x ha
    have h4 : a ∈ y.1 → a ∉ Λ₁ := fun ha h' => disjoint_left.1 h h' (hsub2 y ha)
    simp only [mem_sdiff, mem_union]
    tauto
  have h2 : ∀ x : Λ₁.powerset, ∀ y : Λ₂.powerset,
      (S \ (Λ₁ ∪ Λ₂) ∪ (x.1 ∪ y.1)) \ Λ₂ = S \ (Λ₁ ∪ Λ₂) ∪ x.1 := fun x y => by
    ext a
    have h3 : a ∈ y.1 → a ∈ Λ₂ := fun ha => hsub2 y ha
    have h4 : a ∈ x.1 → a ∉ Λ₂ := fun ha => disjoint_left.1 h (hsub1 x ha)
    simp only [mem_sdiff, mem_union]
    tauto
  have havg1 : ∀ (x : Λ₁.powerset) (y : Λ₂.powerset),
      blockAverage q Λ₁ f (S \ (Λ₁ ∪ Λ₂) ∪ (x.1 ∪ y.1))
      = ∑ x' : Λ₁.powerset, μ x' * F x' y := fun x y => by
    rw [blockAverage, h1, ← hsum Λ₁]
    refine sum_congr rfl fun x' _ => ?_
    rw [hF, union_assoc, union_comm y.1]
  have havg2 : ∀ (x : Λ₁.powerset) (y : Λ₂.powerset),
      blockAverage q Λ₂ f (S \ (Λ₁ ∪ Λ₂) ∪ (x.1 ∪ y.1))
      = ∑ y' : Λ₂.powerset, ν y' * F x y' := fun x y => by
    rw [blockAverage, h2, ← hsum Λ₂]
    refine sum_congr rfl fun y' _ => ?_
    rw [hF, union_assoc]
  have hvar1 : ∀ (x : Λ₁.powerset) (y : Λ₂.powerset),
      blockVariance q Λ₁ f (S \ (Λ₁ ∪ Λ₂) ∪ (x.1 ∪ y.1))
      = ∑ x' : Λ₁.powerset, μ x' * (F x' y - ∑ x'', μ x'' * F x'' y) ^ 2 := fun x y => by
    rw [blockVariance, havg1, blockAverage, h1, ← hsum Λ₁]
    refine sum_congr rfl fun x' _ => ?_
    rw [hF, union_assoc, union_comm y.1]
  have hvar2 : ∀ (x : Λ₁.powerset) (y : Λ₂.powerset),
      blockVariance q Λ₂ f (S \ (Λ₁ ∪ Λ₂) ∪ (x.1 ∪ y.1))
      = ∑ y' : Λ₂.powerset, ν y' * (F x y' - ∑ y'', ν y'' * F x y'') ^ 2 := fun x y => by
    rw [blockVariance, havg2, blockAverage, h2, ← hsum Λ₂]
    refine sum_congr rfl fun y' _ => ?_
    rw [hF, union_assoc]
  classical
  set GX : Finset Λ₁.powerset := {x | G (S \ Λ₁ ∪ x.1)} with hGX
  have hpX : ∑ x ∈ GX, μ x = p := by
    rw [← hp, blockAverage, ← hsum Λ₁, hGX, sum_filter]
    exact sum_congr rfl fun x _ => by simp only [mul_ite, mul_one, mul_zero, hμ]
  have key := two_block_poincare (μ := μ) (ν := ν) (fun _ => blockWeight_nonneg hq hq1)
    (fun _ => blockWeight_nonneg hq hq1) hμ1 hν1 GX hpX hp0 hp1 F
  have hV : blockVariance q (Λ₁ ∪ Λ₂) f S = ∑ x, ∑ y, μ x * ν y
      * (F x y - ∑ x', ∑ y', μ x' * ν y' * F x' y') ^ 2 := by
    rw [blockVariance, havg, havg]
  have hfirst : blockAverage q (Λ₁ ∪ Λ₂) (blockVariance q Λ₁ f) S
      = ∑ y, ν y * ∑ x, μ x * (F x y - ∑ x', μ x' * F x' y) ^ 2 := by
    rw [havg, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [hvar1]
    rw [← sum_mul, ← sum_mul, hμ1, one_mul]
  have hsecond : blockAverage q (Λ₁ ∪ Λ₂)
        (fun U => if G U then blockVariance q Λ₂ f U else 0) S
      = ∑ x ∈ GX, μ x * ∑ y, ν y * (F x y - ∑ y', ν y' * F x y') ^ 2 := by
    rw [havg, hGX, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    have hGx : ∀ y : Λ₂.powerset, (G (S \ (Λ₁ ∪ Λ₂) ∪ (x.1 ∪ y.1)) ↔ G (S \ Λ₁ ∪ x.1)) :=
      fun y => hG _ (hsub1 x) _ (hsub2 y)
    simp only [hGx, hvar2]
    split_ifs
    · rw [← sum_mul, ← mul_sum, hν1, mul_one]
    · simp only [mul_zero, sum_const_zero]
  rwa [hV, hfirst, hsecond]

end PhysicsMath.Mathematics
