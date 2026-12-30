module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Expectations

/-!
# A jump process reaches its absorbing set

If a set of microstates cannot be left, and it can be reached from every microstate by possible
jumps, then the probability to be outside of it tends to zero.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process with rates that do not depend
on time.

## Main results
- `tendsto_sum_of_absorbing`
-/

@[expose] public section

open Finset Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open StochasticThermodynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ} {p : ℝ → ι → ℝ}

/-- There is a path of `n` possible jumps from `x` into the set `A`. -/
private def ReachIn (r : ι → ι → ℝ) (A : ι → Prop) : ℕ → ι → Prop
  | 0, x => A x
  | n + 1, x => ∃ y, (x ≠ y ∧ 0 < r x y) ∧ ReachIn r A n y

/-- **Absorption**: if no jump leaves the set `A`, and `A` can be reached from every microstate,
then the probability to be outside of `A` tends to zero. -/
theorem tendsto_sum_of_absorbing (hr : IsRateMatrix r) (A : ι → Prop) [DecidablePred A]
    (habs : ∀ x y, A x → x ≠ y → ¬A y → r x y = 0)
    (hreach : ∀ x, ∃ y, A y ∧ Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < r a b) x y)
    (hp : SolvesMasterEquation (fun _ => r) p (Ici 0)) (h0 : ∀ x, 0 ≤ p 0 x) :
    Tendsto (fun t => ∑ x with ¬A x, p t x) atTop (𝓝 0) := by
  classical
  have hex : ∀ x, ∃ n, ReachIn r A n x := fun x => by
    obtain ⟨y, hy, h⟩ := hreach x
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, hy⟩
    | head hstep _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, hstep, hn⟩
  set d : ι → ℕ := fun x => Nat.find (hex x) with hd
  have hdA : ∀ x, A x → d x = 0 := fun x hx => (Nat.find_eq_zero (hex x)).2 hx
  have hdpos : ∀ x, ¬A x → d x ≠ 0 := fun x hx h => hx ((Nat.find_eq_zero (hex x)).1 h)
  -- the smallest rate of a possible jump
  obtain ⟨m, hm, hmin⟩ : ∃ m > 0, ∀ x y, x ≠ y ∧ 0 < r x y → m ≤ r x y := by
    set S := (univ : Finset (ι × ι)).filter fun z => z.1 ≠ z.2 ∧ 0 < r z.1 z.2 with hS
    rcases S.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun x y h => ?_⟩
      have : (x, y) ∈ S := mem_filter.2 ⟨mem_univ _, h⟩
      rw [he] at this
      exact absurd this (Finset.notMem_empty _)
    · obtain ⟨z, hz, hle⟩ := exists_min_image S (fun z => r z.1 z.2) hne
      exact ⟨_, (mem_filter.1 hz).2.2, fun x y h => hle (x, y) (mem_filter.2 ⟨mem_univ _, h⟩)⟩
  set Λ : ℝ := (∑ x, ∑ y, |r x y|) + m with hΛ
  have hΛ0 : 0 < Λ := add_pos_of_nonneg_of_pos
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hm
  set δ : ℝ := m / (2 * Λ) with hδ
  have hδ0 : 0 < δ := div_pos hm (by positivity)
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by positivity)]
    have : m ≤ Λ := le_add_of_nonneg_left
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    linarith
  set D := univ.sup d with hD
  set g : ι → ℝ := fun x => 1 - δ ^ d x with hg
  set c : ℝ := δ ^ D * (m / 2) with hc
  have hg0 : ∀ x, 0 ≤ g x := fun x => sub_nonneg.2 (pow_le_one₀ hδ0.le hδ1.le)
  have hg1 : ∀ x, g x ≤ 1 := fun x => sub_le_self _ (pow_nonneg hδ0.le _)
  have hdecay : ∀ x, ∑ y, r x y * (g y - g x) ≤ -c * g x := by
    intro x
    by_cases hx : A x
    · have hgx : g x = 0 := by simp only [hg, hdA x hx, pow_zero, sub_self]
      rw [hgx, mul_zero]
      refine sum_nonpos fun y _ => ?_
      rcases eq_or_ne x y with rfl | hxy
      · rw [hgx, sub_self, mul_zero]
      by_cases hy : A y
      · have hgy : g y = 0 := by simp only [hg, hdA y hy, pow_zero, sub_self]
        rw [hgy, sub_self, mul_zero]
      · rw [habs x y hx hxy hy, zero_mul]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (hdpos x hx)
    obtain ⟨y₀, hstep, hy₀⟩ : ∃ y, (x ≠ y ∧ 0 < r x y) ∧ ReachIn r A n y := by
      have h := Nat.find_spec (hex x)
      change ReachIn r A (d x) x at h
      rwa [hn] at h
    have hdy : d y₀ ≤ n := Nat.find_min' (hex y₀) hy₀
    -- every jump gains at most `δ^(n+1)`, the jump to `y₀` loses almost `δ^n`
    have hterm : ∀ y, r x y * (g y - g x)
        ≤ |r x y| * δ ^ (n + 1) - (if y = y₀ then r x y₀ * δ ^ n else 0) := by
      intro y
      have e : g y - g x = δ ^ (n + 1) - δ ^ d y := by
        simp only [hg, hn, Nat.succ_eq_add_one]
        ring
      rcases eq_or_ne x y with rfl | hxy
      · rw [sub_self, mul_zero, ite_eq_right hstep.1, sub_zero]
        exact mul_nonneg (abs_nonneg _) (pow_nonneg hδ0.le _)
      have hrxy := hr x y hxy
      rw [e, mul_sub, abs_of_nonneg hrxy]
      refine sub_le_sub_left ?_ _
      split_ifs with h
      · rw [h]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ0.le hδ1.le hdy) (h ▸ hrxy)
      · exact mul_nonneg hrxy (pow_nonneg hδ0.le _)
    have hsum : ∑ y, |r x y| ≤ Λ := by
      refine le_trans ?_ (le_add_of_nonneg_right hm.le)
      exact single_le_sum (f := fun x => ∑ y, |r x y|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ x)
    refine (sum_le_sum fun y _ => hterm y).trans ?_
    rw [sum_sub_distrib, ← sum_mul, sum_ite_eq' univ y₀, ite_eq_left (Finset.mem_univ _)]
    have h1 : (∑ y, |r x y|) * δ ^ (n + 1) ≤ δ ^ n * (m / 2) := by
      have e : Λ * δ ^ (n + 1) = δ ^ n * (m / 2) := by
        rw [pow_succ, hδ]
        field_simp
      exact e ▸ mul_le_mul_of_nonneg_right hsum (pow_nonneg hδ0.le _)
    have h2 : m * δ ^ n ≤ r x y₀ * δ ^ n :=
      mul_le_mul_of_nonneg_right (hmin x y₀ hstep) (pow_nonneg hδ0.le _)
    have h3 : c ≤ δ ^ n * (m / 2) := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ0.le hδ1.le ?_) (by positivity)
      have : d x ≤ D := le_sup (mem_univ x)
      omega
    have h4 : c * g x ≤ c := mul_le_of_le_one_right (by positivity) (hg1 x)
    rw [neg_mul]
    linarith
  have hlim := tendsto_expectation_zero hr hp h0 (by positivity : 0 < c) hg0 hdecay
  have hlim' := hlim.div_const (1 - δ)
  rw [zero_div] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact sum_nonneg fun x _ => nonneg_of_solves_Ici hr hp h0 ht x
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have hnn := nonneg_of_solves_Ici hr hp h0 ht
    rw [le_div_iff₀ (sub_pos.2 hδ1), sum_mul, sum_filter]
    refine sum_le_sum fun x _ => ?_
    split_ifs with h
    · exact mul_nonneg (hnn x) (hg0 x)
    · refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (hnn x)
      exact pow_le_of_le_one hδ0.le hδ1.le (hdpos x h)

end PhysicsMath.StatisticalMechanics.OrderingDynamics
