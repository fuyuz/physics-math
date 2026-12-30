module

public import PhysicsMath.StatisticalMechanics.Traffic.Randomness

/-!
# The flow of traffic with randomness on the infinite road

In the automaton with randomness (`Randomness.lean`) the stationary weight on the ring is that of
an Ising chain. On the infinite road it is a stationary Markov chain along the road. If `P a b` is
the probability that two neighbouring sites have the occupations `a`, `b`, the chain with density
`ρ` belongs to this weight if

`P(10) P(01) (1 - q) = P(11) P(00)`.

A car moves if it has an empty site in front and is chosen, so the flow is `q P(10)`. It is

`q P(10) = (1 - √(1 - 4 q ρ (1-ρ))) / 2`.

It is largest at `ρ = 1/2`, smaller than the flow `min ρ (1-ρ)` of the deterministic automaton for
`q < 1`, and tends to it for `q → 1`.

## Physical assumptions
The rule of motion of `Randomness.lean`. The stationary state of the infinite road is taken to be
the Markov chain along the road with the weight found on the ring; that the flow on the ring tends
to this value as `L → ∞` is not proved here.

## Main definitions
- `IsRoadState q ρ P`: the pair probabilities of such a chain
- `roadFlow q ρ`

## Main results
- `prod_pairs_eq_of_balance`: on the ring a chain with this relation gives each configuration the
  weight `(1 - q) ^ (-n)` of `Randomness.lean`
- `IsRoadState.flow_eq`: **the flow**, `exists_isRoadState`
- `roadFlow_lt_half`, `roadFlow_lt_min`, `tendsto_roadFlow`

## Not covered
The limit `L → ∞`; larger speeds.

## References
- M. Schreckenberg, A. Schadschneider, K. Nagel, N. Ito, *Discrete stochastic models for traffic
  flow*, Phys. Rev. E **51**, 2939 (1995)
-/

@[expose] public section

open Finset Filter
open scoped Topology
open PhysicsMath.StatisticalMechanics.ExclusionProcesses

namespace PhysicsMath.StatisticalMechanics.Traffic

variable {L N : ℕ} [NeZero L] {q ρ : ℝ}

/-- **The pair probabilities of a stationary chain along the road** with density `ρ`, belonging to
the stationary weight of traffic with the hopping probability `q`. -/
structure IsRoadState (q ρ : ℝ) (P : Bool → Bool → ℝ) : Prop where
  /-- Probabilities are not negative. -/
  nonneg : ∀ a b, 0 ≤ P a b
  /-- The first site of a pair is occupied with probability `ρ`. -/
  density_left : P true true + P true false = ρ
  /-- So is the second: the chain is the same everywhere. -/
  density_right : P true true + P false true = ρ
  /-- The four probabilities add up to one. -/
  total : P true true + P true false + P false true + P false false = 1
  /-- The relation of the Ising chain with the weight `(1 - q) ^ (-n)`. -/
  balance : P true false * P false true * (1 - q) = P true true * P false false

/-- The flow of cars on the infinite road. -/
noncomputable def roadFlow (q ρ : ℝ) : ℝ := (1 - √(1 - 4 * q * ρ * (1 - ρ))) / 2

/-- **The flow** `q P(10)` of the infinite road. -/
theorem IsRoadState.flow_eq {P : Bool → Bool → ℝ} (h : IsRoadState q ρ P) (hq1 : q ≤ 1) :
    q * P true false = roadFlow q ρ := by
  have h10 : P false true = P true false := by linarith [h.density_left, h.density_right]
  have h11 : P true true = ρ - P true false := by linarith [h.density_left]
  have h00 : P false false = 1 - ρ - P true false := by
    linarith [h.total, h.density_left]
  have hb := h.balance
  rw [h10, h11, h00] at hb
  have hx : P true false ≤ 1 / 2 := by
    linarith [h.nonneg true true, h.nonneg false false]
  have hy : q * P true false ≤ 1 / 2 := (mul_le_of_le_one_left (h.nonneg _ _) hq1).trans hx
  have hs : 1 - 4 * q * ρ * (1 - ρ) = (1 - 2 * (q * P true false)) ^ 2 := by
    linear_combination (4 * q) * hb
  rw [roadFlow, hs, Real.sqrt_sq (by linarith)]
  ring

private theorem abs_le_sqrt (hq1 : q ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    |1 - 2 * ρ| ≤ √(1 - 4 * q * ρ * (1 - ρ)) := by
  refine Real.abs_le_sqrt ?_
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hq1) hρ0) (sub_nonneg.2 hρ1)]

private theorem min_eq_abs (ρ : ℝ) : min ρ (1 - ρ) = (1 - |1 - 2 * ρ|) / 2 := by
  rcases le_total ρ (1 - ρ) with h | h
  · rw [min_eq_left h, abs_of_nonneg (by linarith)]
    ring
  · rw [min_eq_right h, abs_of_nonpos (by linarith)]
    ring

/-- Every density has such a chain. -/
theorem exists_isRoadState (hq : 0 < q) (hq1 : q ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ P, IsRoadState q ρ P := by
  have hD : 0 ≤ 1 - 4 * q * ρ * (1 - ρ) := by
    nlinarith [sq_nonneg (1 - 2 * ρ), mul_nonneg (mul_nonneg (sub_nonneg.2 hq1) hρ0)
      (sub_nonneg.2 hρ1)]
  set x := roadFlow q ρ / q with hx
  have hqx : q * x = roadFlow q ρ := mul_div_cancel₀ _ hq.ne'
  have hsq := Real.sq_sqrt hD
  have hs1 : √(1 - 4 * q * ρ * (1 - ρ)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [mul_nonneg (mul_nonneg hq.le hρ0) (sub_nonneg.2 hρ1)]
  have hx0 : 0 ≤ x := div_nonneg (by unfold roadFlow; linarith) hq.le
  have hb : q * x ^ 2 - x + ρ * (1 - ρ) = 0 := by
    have : q * (q * x ^ 2 - x + ρ * (1 - ρ)) = 0 := by
      have e : q * x = (1 - √(1 - 4 * q * ρ * (1 - ρ))) / 2 := hqx
      linear_combination (q * x - (1 + √(1 - 4 * q * ρ * (1 - ρ))) / 2) * e + (1 / 4 : ℝ) * hsq
    exact (mul_eq_zero.1 this).resolve_left hq.ne'
  have hmin : x ≤ min ρ (1 - ρ) := by
    set m := min ρ (1 - ρ) with hm
    have h1 : q * x ≤ m := by
      have := abs_le_sqrt hq1 hρ0 hρ1
      rw [hqx, hm, min_eq_abs, roadFlow]
      linarith
    have hprod : ρ * (1 - ρ) = m * (1 - m) := by
      rcases le_total ρ (1 - ρ) with h | h
      · rw [hm, min_eq_left h]
      · rw [hm, min_eq_right h]
        ring
    have hm1 : 0 < 1 - m := by
      have : m ≤ 1 / 2 := by
        rw [hm, min_eq_abs]
        linarith [abs_nonneg (1 - 2 * ρ)]
      linarith
    refine le_of_mul_le_mul_right ?_ hm1
    calc x * (1 - m) ≤ x * (1 - q * x) := mul_le_mul_of_nonneg_left (by linarith) hx0
      _ = m * (1 - m) := by
        rw [← hprod]
        linear_combination -hb
  rw [le_min_iff] at hmin
  refine ⟨fun a b => if a then (if b then ρ - x else x) else (if b then x else 1 - ρ - x), ?_⟩
  constructor
  · rintro (_ | _) (_ | _) <;> simp <;> linarith [hmin.1, hmin.2]
  · simp
  · simp
  · simp only [↓reduceIte, Bool.false_eq_true]
    ring
  · simp only [↓reduceIte, Bool.false_eq_true]
    linear_combination -hb

/-- **The flow is largest at `ρ = 1/2`.** -/
theorem roadFlow_lt_half (hq : 0 < q) (hq1 : q ≤ 1) (hρ : ρ ≠ 1 / 2) :
    roadFlow q ρ < roadFlow q (1 / 2) := by
  have h : 0 < (ρ - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hρ)
  have key : √(1 - 4 * q * (1 / 2) * (1 - 1 / 2)) < √(1 - 4 * q * ρ * (1 - ρ)) := by
    refine Real.sqrt_lt_sqrt (by linarith) ?_
    nlinarith [mul_pos hq h]
  unfold roadFlow
  linarith

/-- **Randomness lowers the flow** below that of the deterministic automaton. -/
theorem roadFlow_lt_min (hq1 : q < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    roadFlow q ρ < min ρ (1 - ρ) := by
  have h : |1 - 2 * ρ| < √(1 - 4 * q * ρ * (1 - ρ)) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
    nlinarith [mul_pos (mul_pos (sub_pos.2 hq1) hρ0) (sub_pos.2 hρ1)]
  rw [min_eq_abs, roadFlow]
  linarith

/-- For `q → 1` the flow of the deterministic automaton comes back. -/
theorem tendsto_roadFlow (ρ : ℝ) :
    Tendsto (fun q => roadFlow q ρ) (𝓝 1) (𝓝 (min ρ (1 - ρ))) := by
  have h : Continuous fun q => roadFlow q ρ := by
    unfold roadFlow
    fun_prop
  have e : roadFlow 1 ρ = min ρ (1 - ρ) := by
    have hs : 1 - 4 * 1 * ρ * (1 - ρ) = (1 - 2 * ρ) ^ 2 := by ring
    rw [roadFlow, hs, Real.sqrt_sq_eq_abs, min_eq_abs]
  exact e ▸ h.tendsto 1

/-! ### The chain on the ring -/

/-- **The chain is the Ising chain of the ring**: the product of its pair probabilities around a
configuration with `N` cars is proportional to `(1 - q) ^ (-n)`, where `n` is the number of cars
with an empty site in front. -/
theorem prod_pairs_eq_of_balance {P : Bool → Bool → ℝ}
    (h : P true false * P false true * (1 - q) = P true true * P false false)
    {η : ZMod L → Bool} (hN : particleNumber η = N) :
    (1 - q) ^ #(movers η) * ∏ x, P (η x) (η (x + 1))
      = P true true ^ N * P false false ^ (L - N) := by
  set c : Bool → Bool → ℕ := fun a b => #{x | η x = a ∧ η (x + 1) = b} with hc
  have hprod : ∏ x, P (η x) (η (x + 1)) = ∏ a, ∏ b, P a b ^ c a b := by
    rw [← Fintype.prod_prod_type' (f := fun a b => P a b ^ c a b),
      ← prod_fiberwise_of_maps_to' (s := univ) (t := univ)
        (g := fun x => (η x, η (x + 1))) (fun _ _ => mem_univ _) (fun j => P j.1 j.2)]
    refine prod_congr rfl fun j _ => ?_
    simp only [prod_const, hc, Prod.ext_iff]
  -- the numbers of pairs
  have split : ∀ p : ZMod L → Prop, ∀ [DecidablePred p] (f : ZMod L → Bool),
      #{x | p x ∧ f x = true} + #{x | p x ∧ f x = false} = #{x | p x} := by
    intro p _ f
    have := card_filter_add_card_filter_not (s := {x | p x}) (fun x => f x = true)
    simpa only [filter_filter, Bool.not_eq_true] using this
  have shift : #{x | η (x + 1) = true} = N := by
    rw [← hN, particleNumber]
    exact card_equiv (Equiv.addRight 1) (by simp)
  have h1 : c true true + c true false = N := by
    rw [← hN, particleNumber]
    exact split (fun x => η x = true) fun x => η (x + 1)
  have h2 : c true true + c false true = N := by
    have := split (fun x => η (x + 1) = true) η
    simp only [and_comm (a := η (_ + 1) = true)] at this
    rw [shift] at this
    exact this
  have h3 : c false true + c false false = L - N := by
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (ZMod L)))
      (fun x => η x = true)
    simp only [Bool.not_eq_true, card_univ, ZMod.card] at htot
    have h4 : c false true + c false false = #{x | η x = false} :=
      split (fun x => η x = false) fun x => η (x + 1)
    rw [particleNumber] at hN
    omega
  have hn : #(movers η) = c true false := rfl
  have e1 : N = c true true + c true false := h1.symm
  have e2 : c false true = c true false := by omega
  have e3 : L - N = c true false + c false false := by omega
  rw [hprod, hn, e3, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool, e2]
  conv_rhs => rw [e1]
  rw [pow_add, pow_add]
  have hpow : (1 - q) ^ c true false * P true false ^ c true false * P false true ^ c true false
      = P true true ^ c true false * P false false ^ c true false := by
    rw [← mul_pow, ← mul_pow, ← mul_pow, ← h]
    ring_nf
  linear_combination (P true true ^ c true true * P false false ^ c false false) * hpow

end PhysicsMath.StatisticalMechanics.Traffic
