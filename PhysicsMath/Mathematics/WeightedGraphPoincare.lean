module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Real.Sqrt

/-!
# The inequality of Poincaré on a connected weighted graph

For nonnegative weights on a finite set whose positive entries connect all points, the Dirichlet
form `∑ K_ij (y_i - y_j)²` controls the square of a function of mean zero. Pure mathematics; no
physical assumption is used.

## Main results
- `exists_pos_mul_sum_sq_le_dirichlet`
-/

@[expose] public section

open Set Finset

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι]

/-- **Inequality of Poincaré** on a finite connected weighted graph. -/
theorem exists_pos_mul_sum_sq_le_dirichlet {K : ι → ι → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < K a b) i j) :
    ∃ lam > 0, ∀ y : ι → ℝ, ∑ i, y i = 0 →
      lam * ∑ i, y i ^ 2 ≤ ∑ i, ∑ j, K i j * (y i - y j) ^ 2 := by
  set Q : (ι → ℝ) → ℝ := fun y => ∑ i, ∑ j, K i j * (y i - y j) ^ 2 with hQ
  set S : Set (ι → ℝ) := {y | ∑ i, y i = 0 ∧ ∑ i, y i ^ 2 = 1} with hS
  have hterm : ∀ (y : ι → ℝ) i j, 0 ≤ K i j * (y i - y j) ^ 2 := fun y i j =>
    mul_nonneg (hK i j) (sq_nonneg _)
  have hQ0 : ∀ y, 0 ≤ Q y := fun y => sum_nonneg fun i _ => sum_nonneg fun j _ => hterm y i j
  have hpos : ∀ y ∈ S, 0 < Q y := by
    intro y hy
    refine (hQ0 y).lt_of_ne fun h => ?_
    have h1 : ∀ i j, 0 < K i j → y i = y j := fun i j hij => by
      have h2 := (sum_eq_zero_iff_of_nonneg fun i _ =>
        sum_nonneg fun j _ => hterm y i j).mp h.symm i (Finset.mem_univ i)
      have h3 := (sum_eq_zero_iff_of_nonneg fun j _ => hterm y i j).mp h2 j (mem_univ j)
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
        ((mul_eq_zero.mp h3).resolve_left hij.ne'))
    have hconst : ∀ i j, y i = y j := fun i j => by
      induction hconn i j with
      | refl => rfl
      | tail _ hab ih => exact ih.trans (h1 _ _ hab)
    have hzero : ∀ i, y i = 0 := fun i => by
      have h2 := hy.1
      rw [sum_congr rfl fun j _ => hconst j i, sum_const, nsmul_eq_mul] at h2
      have : Nonempty ι := ⟨i⟩
      exact (mul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr (card_pos.mpr univ_nonempty).ne')
    have h2 := hy.2
    simp [hzero] at h2
  have hcpt : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · refine (isBounded_iff_forall_norm_le (E := ι → ℝ)).mpr ⟨1, fun y hy => ?_⟩
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      exact hy.2 ▸
        single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hmin : ∃ lam > 0, ∀ y ∈ S, lam ≤ Q y := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy => absurd (h ▸ hy) (Set.notMem_empty y)⟩
    · obtain ⟨y, hy, hmin⟩ := hcpt.exists_isMinOn h
        (show Continuous Q by fun_prop).continuousOn
      exact ⟨Q y, hpos y hy, fun z hz => hmin hz⟩
  obtain ⟨lam, hlam, h⟩ := hmin
  refine ⟨lam, hlam, fun y hy => ?_⟩
  set n := ∑ i, y i ^ 2 with hn
  rcases (sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (y i)).eq_or_lt with h0 | h0
  · rw [hn, ← h0, mul_zero]
    exact hQ0 y
  rw [← hn] at h0
  set r := √n with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr h0
  have hr2 : r ^ 2 = n := Real.sq_sqrt h0.le
  have hmem : (fun i => y i / r) ∈ S := by
    refine ⟨by rw [← Finset.sum_div, hy, zero_div], ?_⟩
    simp only [div_pow]
    rw [← Finset.sum_div, ← hn, hr2, div_self h0.ne']
  have h1 := h _ hmem
  have h2 : Q (fun i => y i / r) = Q y / n := by
    simp only [hQ, ← sub_div, div_pow, hr2, Finset.sum_div, mul_div_assoc]
  rw [h2, le_div_iff₀ h0] at h1
  exact h1

end PhysicsMath.Mathematics
