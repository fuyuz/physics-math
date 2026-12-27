module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Sequences with a uniform average

A sequence has the **uniform average** `a` if the average over a block of `ℓ` consecutive terms
tends to `a` as `ℓ → ∞`, uniformly in where the block starts. Then `∑ⱼ fⱼ qⱼ²` is close to
`a ∑ⱼ qⱼ²` for every `q` that varies slowly, as measured by `∑ⱼ (qⱼ₊₁ - qⱼ)²`.

## Main results
- `abs_sum_sub_mul_sq_le`
- `hasUniformAverage_mechanical`: the sequence `⌊(j+2)α⌋ - ⌊(j+1)α⌋` has the uniform average `α`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

/-- The averages of `f` over blocks of `ℓ` consecutive terms tend to `a`, uniformly in the start of
the block. -/
def HasUniformAverage (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ s : ℕ, |∑ j ∈ range ℓ, (f (s + j) - a)| ≤ ε * ℓ

theorem HasUniformAverage.affine {f : ℕ → ℝ} {a : ℝ} (h : HasUniformAverage f a) (u v : ℝ) :
    HasUniformAverage (fun j => u + v * f j) (u + v * a) := by
  intro ε hε
  obtain ⟨ℓ₀, h₀⟩ := h (ε / (|v| + 1)) (by positivity)
  refine ⟨ℓ₀, fun ℓ hℓ s => ?_⟩
  have e : ∑ j ∈ range ℓ, (u + v * f (s + j) - (u + v * a))
      = v * ∑ j ∈ range ℓ, (f (s + j) - a) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e, abs_mul]
  refine (mul_le_mul_of_nonneg_left (h₀ ℓ hℓ s) (abs_nonneg v)).trans ?_
  rw [← mul_assoc, mul_div_assoc']
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- A lower bound of the terms bounds the uniform average. -/
theorem HasUniformAverage.le_of_forall_le {f : ℕ → ℝ} {a l : ℝ} (h : HasUniformAverage f a)
    (hl : ∀ j, l ≤ f j) : l ≤ a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨ℓ₀, h₀⟩ := h ε hε
  have h1 := (abs_le.1 (h₀ (ℓ₀ + 1) (by omega) 0)).2
  have h2 : ∑ _j ∈ range (ℓ₀ + 1), (l - a) ≤ ∑ j ∈ range (ℓ₀ + 1), (f (0 + j) - a) :=
    sum_le_sum fun j _ => sub_le_sub_right (hl _) a
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  have h3 : (l - a) * (ℓ₀ + 1 : ℕ) ≤ ε * (ℓ₀ + 1 : ℕ) := by
    rw [mul_comm]
    exact h2.trans h1
  have := le_of_mul_le_mul_right h3 (by exact_mod_cast Nat.succ_pos ℓ₀)
  linarith

/-- The **mechanical word** `⌊(j+2)α⌋ - ⌊(j+1)α⌋`, a sequence of zeros and ones for
`0 ≤ α ≤ 1`. -/
noncomputable def mechanicalWord (α : ℝ) (j : ℕ) : ℝ :=
  (⌊((j : ℝ) + 2) * α⌋ : ℝ) - ⌊((j : ℝ) + 1) * α⌋

theorem mechanicalWord_eq_zero_or_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (j : ℕ) :
    mechanicalWord α j = 0 ∨ mechanicalWord α j = 1 := by
  have e : ((j : ℝ) + 2) * α = ((j : ℝ) + 1) * α + α := by ring
  have l : ⌊((j : ℝ) + 1) * α⌋ ≤ ⌊((j : ℝ) + 2) * α⌋ := Int.floor_mono (by linarith)
  have u : ⌊((j : ℝ) + 2) * α⌋ ≤ ⌊((j : ℝ) + 1) * α⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith)
  rcases (by omega : ⌊((j : ℝ) + 2) * α⌋ = ⌊((j : ℝ) + 1) * α⌋
      ∨ ⌊((j : ℝ) + 2) * α⌋ = ⌊((j : ℝ) + 1) * α⌋ + 1) with h | h
  · exact Or.inl (by rw [mechanicalWord, h, sub_self])
  · exact Or.inr (by rw [mechanicalWord, h, Int.cast_add, Int.cast_one, add_sub_cancel_left])

theorem sum_mechanicalWord (α : ℝ) (s ℓ : ℕ) :
    ∑ j ∈ range ℓ, mechanicalWord α (s + j)
      = (⌊((s + ℓ : ℕ) + 1) * α⌋ : ℝ) - ⌊((s : ℝ) + 1) * α⌋ := by
  have h := sum_range_sub (fun j : ℕ => (⌊(((s + j : ℕ) : ℝ) + 1) * α⌋ : ℝ)) ℓ
  simp only [add_zero] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  simp only [mechanicalWord]
  congr 4
  push_cast
  ring

/-- A mechanical word of slope `α` has the uniform average `α`. -/
theorem hasUniformAverage_mechanical (α : ℝ) : HasUniformAverage (mechanicalWord α) α := by
  intro ε hε
  obtain ⟨ℓ₀, h₀⟩ := exists_nat_ge (1 / ε)
  refine ⟨ℓ₀, fun ℓ hℓ s => ?_⟩
  have h1 : 1 ≤ ε * ℓ := by
    have : 1 / ε ≤ ℓ := h₀.trans (by exact_mod_cast hℓ)
    rwa [div_le_iff₀' hε] at this
  refine le_trans ?_ h1
  rw [sum_sub_distrib, sum_mechanicalWord, sum_const, card_range, nsmul_eq_mul, abs_le]
  have a1 := Int.floor_le ((((s + ℓ : ℕ) : ℝ) + 1) * α)
  have a2 := Int.lt_floor_add_one ((((s + ℓ : ℕ) : ℝ) + 1) * α)
  have a3 := Int.floor_le (((s : ℝ) + 1) * α)
  have a4 := Int.lt_floor_add_one (((s : ℝ) + 1) * α)
  have e : (((s + ℓ : ℕ) : ℝ) + 1) * α = ((s : ℝ) + 1) * α + ℓ * α := by
    push_cast
    ring
  constructor <;> linarith

/-- The estimate on one block of length `L`, on which the average of `f - a` is at most `δ`. -/
private theorem block_le {f q : ℕ → ℝ} {a M δ η : ℝ} (hM : ∀ j, |f j - a| ≤ M) (hη : 0 < η)
    (hδ : 0 ≤ δ) (s L : ℕ) (hav : |∑ j ∈ range L, (f (s + j) - a)| ≤ δ * L) :
    |∑ j ∈ range L, (f (s + j) - a) * q (s + j) ^ 2|
      ≤ (2 * δ + M * η) * ∑ j ∈ range L, q (s + j) ^ 2
        + (2 * δ + M * (1 + 1 / η)) * ((L : ℝ) ^ 2
          * ∑ j ∈ range (L - 1), (q (s + j + 1) - q (s + j)) ^ 2) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set D := ∑ j ∈ range (L - 1), (q (s + j + 1) - q (s + j)) ^ 2 with hD
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  set c := q s with hc
  -- `q` stays close to its value at the start of the block
  have hr : ∀ j ∈ range L, (q (s + j) - c) ^ 2 ≤ L * D := by
    intro j hj
    have hj' : j ≤ L - 1 := by
      have := mem_range.1 hj
      omega
    have e : q (s + j) - c = ∑ i ∈ range j, (q (s + i + 1) - q (s + i)) := by
      have := sum_range_sub (fun i => q (s + i)) j
      simp only [add_zero, ← add_assoc] at this
      rw [hc, this]
    rw [e]
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    rw [card_range]
    refine mul_le_mul (by exact_mod_cast (mem_range.1 hj).le) ?_
      (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    exact sum_le_sum_of_subset_of_nonneg (range_mono hj') fun _ _ _ => sq_nonneg _
  have hR : ∑ j ∈ range L, (q (s + j) - c) ^ 2 ≤ (L : ℝ) ^ 2 * D := by
    refine (sum_le_sum hr).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    ring
  set Q := ∑ j ∈ range L, q (s + j) ^ 2 with hQ
  set R := ∑ j ∈ range L, (q (s + j) - c) ^ 2 with hRdef
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => sq_nonneg _
  have hc2 : (L : ℝ) * c ^ 2 ≤ 2 * Q + 2 * R := by
    have h : ∑ _j ∈ range L, c ^ 2
        ≤ ∑ j ∈ range L, (2 * q (s + j) ^ 2 + 2 * (q (s + j) - c) ^ 2) :=
      sum_le_sum fun j _ => by nlinarith [sq_nonneg (2 * q (s + j) - c)]
    rwa [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at h
  have hdiff : ∀ j, |q (s + j) ^ 2 - c ^ 2|
      ≤ η * q (s + j) ^ 2 + (1 + 1 / η) * (q (s + j) - c) ^ 2 := by
    intro j
    set x := q (s + j)
    have h1 : |2 * x * (x - c)| ≤ η * x ^ 2 + 1 / η * (x - c) ^ 2 := by
      have e : η * x ^ 2 + 1 / η * (x - c) ^ 2 = (η ^ 2 * x ^ 2 + (x - c) ^ 2) / η := by
        field_simp
      rw [e, le_div_iff₀ hη]
      have := two_mul_le_add_sq (η * |x|) |x - c|
      rw [mul_pow, sq_abs, sq_abs] at this
      rw [abs_mul, abs_mul, abs_two]
      linarith
    have e : x ^ 2 - c ^ 2 = 2 * x * (x - c) - (x - c) ^ 2 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg (x - c))]
    linarith
  have e : ∑ j ∈ range L, (f (s + j) - a) * q (s + j) ^ 2
      = (∑ j ∈ range L, (f (s + j) - a)) * c ^ 2
        + ∑ j ∈ range L, (f (s + j) - a) * (q (s + j) ^ 2 - c ^ 2) := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have h1 : |(∑ j ∈ range L, (f (s + j) - a)) * c ^ 2| ≤ δ * (2 * Q + 2 * R) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
    refine (mul_le_mul_of_nonneg_right hav (sq_nonneg c)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hc2 hδ
  have h2 : |∑ j ∈ range L, (f (s + j) - a) * (q (s + j) ^ 2 - c ^ 2)|
      ≤ M * (η * Q + (1 + 1 / η) * R) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hQ, hRdef, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hM _) (hdiff j) (abs_nonneg _) hM0
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h3 : 0 ≤ 2 * δ + M * (1 + 1 / η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hR h3]

/-- **Averaging against a slowly varying function**: if the averages of `f - a` over all blocks of
at least `ℓ` terms are at most `δ`, then `∑ (f - a) q²` is small compared with `∑ q²`, up to a
multiple of `∑ (Δq)²`. -/
theorem abs_sum_sub_mul_sq_le {f q : ℕ → ℝ} {a M δ η : ℝ} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hM : ∀ j, |f j - a| ≤ M) (hη : 0 < η) (hδ : 0 ≤ δ)
    (hav : ∀ L ≥ ℓ, ∀ s, |∑ j ∈ range L, (f (s + j) - a)| ≤ δ * L) {N : ℕ} (hN : ℓ ≤ N) :
    |∑ j ∈ range N, (f j - a) * q j ^ 2|
      ≤ (2 * δ + M * η) * ∑ j ∈ range N, q j ^ 2
        + (2 * δ + M * (1 + 1 / η)) * ((2 * ℓ : ℝ) ^ 2
          * ∑ j ∈ range (N - 1), (q (j + 1) - q j) ^ 2) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set A := 2 * δ + M * η with hA
  set B := 2 * δ + M * (1 + 1 / η) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have key : ∀ N, ℓ ≤ N → ∀ s, |∑ j ∈ range N, (f (s + j) - a) * q (s + j) ^ 2|
      ≤ A * ∑ j ∈ range N, q (s + j) ^ 2
        + B * ((2 * ℓ : ℝ) ^ 2 * ∑ j ∈ range (N - 1), (q (s + j + 1) - q (s + j)) ^ 2) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN s
      have short : ∀ L, ℓ ≤ L → L ≤ 2 * ℓ → ∀ s,
          |∑ j ∈ range L, (f (s + j) - a) * q (s + j) ^ 2|
            ≤ A * ∑ j ∈ range L, q (s + j) ^ 2
              + B * ((2 * ℓ : ℝ) ^ 2
                * ∑ j ∈ range (L - 1), (q (s + j + 1) - q (s + j)) ^ 2) := by
        intro L hL hL2 s
        refine (block_le hM hη hδ s L (hav L hL s)).trans ?_
        have hsq : (L : ℝ) ^ 2 ≤ (2 * ℓ : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hL2) 2
        have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq
          (sum_nonneg (s := range (L - 1)) fun j _ => sq_nonneg (q (s + j + 1) - q (s + j)))) hB0
        exact add_le_add_right h _
      rcases le_or_gt N (2 * ℓ) with h | h
      · exact short N hN h s
      obtain ⟨R, rfl⟩ : ∃ R, N = ℓ + R := ⟨N - ℓ, by omega⟩
      have h1 := short ℓ le_rfl (by omega) s
      have h2 := ih R (by omega) (by omega) (s + ℓ)
      rw [sum_range_add, sum_range_add (fun j => q (s + j) ^ 2)]
      simp only [← add_assoc]
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have hD : ∑ j ∈ range (ℓ - 1), (q (s + j + 1) - q (s + j)) ^ 2
          + ∑ j ∈ range (R - 1), (q (s + ℓ + j + 1) - q (s + ℓ + j)) ^ 2
            ≤ ∑ j ∈ range (ℓ + R - 1), (q (s + j + 1) - q (s + j)) ^ 2 := by
        rw [show ℓ + R - 1 = ℓ + (R - 1) by omega, sum_range_add]
        simp only [← add_assoc]
        refine add_le_add_left (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
          fun _ _ _ => sq_nonneg _) _
      have h3 := mul_le_mul_of_nonneg_left hD (mul_nonneg hB0 (sq_nonneg (2 * ℓ : ℝ)))
      rw [mul_add A]
      nlinarith [h3]
  simpa only [zero_add] using key N hN 0

end PhysicsMath.Mathematics
