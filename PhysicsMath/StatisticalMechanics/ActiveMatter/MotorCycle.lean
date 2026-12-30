module

public import PhysicsMath.StatisticalMechanics.ActiveMatter.CycleCurrent
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Uncertainty

/-!
# Molecular motors and Feynman's ratchet

A motor goes through a cycle of `N` states. In a full cycle it uses the free energy `Δμ` of a
chemical reaction and makes a step `d` against the load `F`. Local detailed balance then fixes the
ratio of the products of the rates, `∏ kp / ∏ km = e^{(Δμ - F d)/T}`. With the current `J` of
cycles per unit time the velocity is `d J`. It has the sign of `Δμ - F d`, the motor stalls at
`F = Δμ/d`, the efficiency `F d / Δμ` is at most `1` and reaches it only at rest, and by the
thermodynamic uncertainty relation the scatter of the steps is at least `2T/(Δμ - F d)`.

Feynman's ratchet makes a step forward with the rate `ν e^{-(ε + F d)/T₁}` (a fluctuation of the
vanes at `T₁` lifts the pawl) and backward with the rate `ν e^{-ε/T₂}` (the pawl at `T₂` lifts
itself). Its efficiency is at most Carnot's.

## Physical assumptions
The motor and the ratchet are Markov jump processes with the master equation of the library; the
rates, including local detailed balance with the load and the chemical potential, are inputs.

## Main definitions
- `IsMotorCycle`: positive rates with local detailed balance
- `cycleIncrement`: the counter of cycles
- `ratchetForward`, `ratchetBackward`

## Main results
- `IsMotorCycle.current_pos_iff`, `IsMotorCycle.current_eq_zero_iff`: direction and stall force
- `IsMotorCycle.efficiency_le_one`
- `IsMotorCycle.uncertainty`: `V (Δμ - F d) ≥ 2 T J` for the variance rate `V` of the number of
  cycles
- `ratchet_current_pos_iff`, `ratchet_current_eq_zero`, `ratchet_efficiency_le_carnot`

## References
- M. E. Fisher, A. B. Kolomeisky, *The force exerted by a molecular motor*, Proc. Natl. Acad. Sci.
  USA **96**, 6597 (1999)
-/

@[expose] public section

open Real Finset Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

open StochasticThermodynamics Canonical

variable {N : ℕ} [NeZero N] {kp km p : ZMod N → ℝ} {T Δμ F d : ℝ}

/-- **The cycle of a motor**: positive rates whose products obey local detailed balance,
`∏ kp = ∏ km · e^{(Δμ - F d)/T}`, with the free energy `Δμ` used per cycle, the load `F` and the
step length `d`. -/
structure IsMotorCycle (T Δμ F d : ℝ) (kp km : ZMod N → ℝ) : Prop where
  forward_pos : ∀ i, 0 < kp i
  backward_pos : ∀ i, 0 < km i
  /-- Local detailed balance around the cycle. -/
  balance : ∏ i, kp i = (∏ i, km i) * exp ((Δμ - F * d) / T)

/-- **The direction of a motor**: it moves forward exactly if the free energy of the reaction
exceeds the work against the load. -/
theorem IsMotorCycle.current_pos_iff (h : IsMotorCycle T Δμ F d kp km) (hT : 0 < T)
    (hd : IsDistribution p) (hs : IsStationaryDistribution (cycleRates kp km) p) (i : ZMod N) :
    0 < cycleCurrent kp km p i ↔ F * d < Δμ := by
  have hb : 0 < ∏ i, km i := prod_pos fun i _ => h.backward_pos i
  rw [cycleCurrent_pos_iff h.forward_pos h.backward_pos hd hs, h.balance,
    lt_mul_iff_one_lt_right hb, one_lt_exp_iff, div_pos_iff_of_pos_right hT, sub_pos]

/-- **The stall force**: the motor is at rest exactly if `F d = Δμ`. -/
theorem IsMotorCycle.current_eq_zero_iff (h : IsMotorCycle T Δμ F d kp km) (hT : 0 < T)
    (hd : IsDistribution p) (hs : IsStationaryDistribution (cycleRates kp km) p) (i : ZMod N) :
    cycleCurrent kp km p i = 0 ↔ F * d = Δμ := by
  have hb : (∏ i, km i) ≠ 0 := (prod_pos fun i _ => h.backward_pos i).ne'
  rw [cycleCurrent_eq_zero_iff h.forward_pos h.backward_pos hd hs, h.balance,
    mul_eq_left₀ hb, exp_eq_one_iff, div_eq_zero_iff, or_iff_left hT.ne', sub_eq_zero, eq_comm]

/-- **The efficiency** `F d / Δμ` of a motor that does not move backwards is at most `1`, and it
is `1` only at rest. -/
theorem IsMotorCycle.efficiency_le_one (h : IsMotorCycle T Δμ F d kp km) (hT : 0 < T)
    (hΔ : 0 < Δμ) (hd : IsDistribution p)
    (hs : IsStationaryDistribution (cycleRates kp km) p) {i : ZMod N}
    (hJ : 0 ≤ cycleCurrent kp km p i) :
    F * d / Δμ ≤ 1 ∧ (F * d / Δμ = 1 ↔ cycleCurrent kp km p i = 0) := by
  have hle : F * d ≤ Δμ := by
    rcases hJ.lt_or_eq with hJ | hJ
    · exact ((h.current_pos_iff hT hd hs i).1 hJ).le
    · exact ((h.current_eq_zero_iff hT hd hs i).1 hJ.symm).le
  exact ⟨(div_le_one hΔ).2 hle, by
    rw [div_eq_one_iff_eq hΔ.ne', h.current_eq_zero_iff hT hd hs]⟩

/-! ### The scatter of the steps -/

/-- The counter of cycles: a jump forwards counts `1/N`, a jump backwards `-1/N`. -/
noncomputable def cycleIncrement (i j : ZMod N) : ℝ :=
  ((if j = i + 1 then 1 else 0) - (if i = j + 1 then 1 else 0)) / N

omit [NeZero N] in
/-- The counter is antisymmetric. -/
theorem cycleIncrement_swap (i j : ZMod N) : cycleIncrement j i = -cycleIncrement i j := by
  unfold cycleIncrement
  ring

omit [NeZero N] in
private theorem two_ne_zero_zmod (hN : 3 ≤ N) : (2 : ZMod N) ≠ 0 := fun h => by
  have : ((2 : ℕ) : ZMod N) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact absurd (Nat.le_of_dvd two_pos this) (by omega)

omit [NeZero N] in
private theorem one_ne_zero_zmod (hN : 3 ≤ N) : (1 : ZMod N) ≠ 0 := fun h =>
  two_ne_zero_zmod hN (by rw [← one_add_one_eq_two, h, add_zero])

/-- On a ring of at least three states only the two neighbours are reached, by one channel
each. -/
private theorem sum_neighbours (hN : 3 ≤ N) (i : ZMod N) (f : ZMod N → ℝ)
    (hf : ∀ j, j ≠ i + 1 → j ≠ i - 1 → f j = 0) : ∑ j, f j = f (i + 1) + f (i - 1) := by
  have hne : i + 1 ≠ i - 1 := fun h => two_ne_zero_zmod hN (by linear_combination h)
  rw [← sum_pair hne]
  refine (sum_subset (subset_univ _) fun j _ hj => ?_).symm
  rw [mem_insert, mem_singleton, not_or] at hj
  exact hf j hj.1 hj.2

omit [NeZero N] in
private theorem rates_eq (hN : 3 ≤ N) (i : ZMod N) :
    cycleRates kp km i (i + 1) = kp i ∧ cycleRates kp km i (i - 1) = km i := by
  have hne : i + 1 ≠ i - 1 := fun h => two_ne_zero_zmod hN (by linear_combination h)
  simp [cycleRates, hne, hne.symm]

omit [NeZero N] in
private theorem flux_eq (hN : 3 ≤ N) (i : ZMod N) :
    flux (cycleRates kp km) p i (i + 1) = p i * kp i
      ∧ flux (cycleRates kp km) p i (i - 1) = p i * km i := by
  have h1 : i ≠ i + 1 := fun h => one_ne_zero_zmod hN (by linear_combination -h)
  have h2 : i ≠ i - 1 := fun h => one_ne_zero_zmod hN (by linear_combination h)
  rw [flux, flux, ite_eq_right h1, ite_eq_right h2, (rates_eq hN i).1, (rates_eq hN i).2]
  exact ⟨rfl, rfl⟩

omit [NeZero N] in
private theorem flux_zero {i j : ZMod N} (h1 : j ≠ i + 1) (h2 : j ≠ i - 1) :
    flux (cycleRates kp km) p i j = 0 ∧ flux (cycleRates kp km) p j i = 0 := by
  have h3 : i ≠ j + 1 := fun h => h2 (by rw [h]; ring)
  have h4 : i ≠ j - 1 := fun h => h1 (by rw [h]; ring)
  simp [flux, cycleRates, h1, h2, h3, h4]

private theorem sum_shift (f : ZMod N → ℝ) : ∑ i, f (i + 1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) f

private theorem meanCurrent_cycle (hN : 3 ≤ N)
    (hs : IsStationaryDistribution (cycleRates kp km) p) (i₀ : ZMod N) :
    meanCurrent (cycleRates kp km) p cycleIncrement = cycleCurrent kp km p i₀ := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hrow : ∀ i : ZMod N, ∑ j, flux (cycleRates kp km) p i j * cycleIncrement i j
      = (p i * kp i - p i * km i) / N := fun i => by
    have h1 : i ≠ i + 1 + 1 := fun h => two_ne_zero_zmod hN (by linear_combination -h)
    have h2 : i - 1 ≠ i + 1 := fun h => two_ne_zero_zmod hN (by linear_combination -h)
    rw [sum_neighbours hN i _ fun j h1 h2 => by rw [(flux_zero h1 h2).1, zero_mul],
      (flux_eq hN i).1, (flux_eq hN i).2]
    simp only [cycleIncrement, sub_add_cancel, ite_eq_right h1, ite_eq_right h2, ite_true]
    ring
  have hsum : ∑ i, (p i * kp i - p i * km i) = (N : ℝ) * cycleCurrent kp km p i₀ := by
    have : ∑ i, cycleCurrent kp km p i = (N : ℝ) * cycleCurrent kp km p i₀ := by
      rw [sum_congr rfl fun i _ => cycleCurrent_eq_of_stationary hs i i₀, sum_const, card_univ,
        ZMod.card, nsmul_eq_mul]
    rw [← this]
    simp only [cycleCurrent, sum_sub_distrib]
    rw [sum_shift fun i => p i * km i]
  rw [meanCurrent_eq cycleIncrement_swap, sum_congr rfl fun i _ => hrow i, ← sum_div, hsum,
    mul_div_cancel_left₀ _ hn]

private theorem entropyProductionRate_cycle (hN : 3 ≤ N) (hkp : ∀ i, 0 < kp i)
    (hkm : ∀ i, 0 < km i) (hp : ∀ i, 0 < p i)
    (hs : IsStationaryDistribution (cycleRates kp km) p) (i₀ : ZMod N) :
    entropyProductionRate (cycleRates kp km) p
      = cycleCurrent kp km p i₀ * log ((∏ i, kp i) / ∏ i, km i) := by
  set A : ZMod N → ℝ := fun i => cycleCurrent kp km p i
    * log (p i * kp i / (p (i + 1) * km (i + 1))) with hA
  have hrow : ∀ i : ZMod N, ∑ j, current (cycleRates kp km) p i j
      * log (flux (cycleRates kp km) p i j / flux (cycleRates kp km) p j i)
      = A i + A (i - 1) := fun i => by
    rw [sum_neighbours hN i _ fun j h1 h2 => by
      rw [current, (flux_zero h1 h2).1, (flux_zero h1 h2).2, sub_self, zero_mul]]
    have e1 := (flux_eq (kp := kp) (km := km) (p := p) hN (i + 1)).2
    have e2 := (flux_eq (kp := kp) (km := km) (p := p) hN (i - 1)).1
    rw [add_sub_cancel_right] at e1
    rw [sub_add_cancel] at e2
    rw [current, current, (flux_eq hN i).1, (flux_eq hN i).2, e1, e2]
    congr 1
    simp only [hA, cycleCurrent, sub_add_cancel]
    rw [← inv_div (p (i - 1) * kp (i - 1)), log_inv]
    ring
  have hshift : ∑ i, A (i - 1) = ∑ i, A i := by
    rw [← sum_shift fun i => A (i - 1)]
    exact sum_congr rfl fun i _ => by rw [add_sub_cancel_right]
  have hlog : ∑ i, log (p i * kp i / (p (i + 1) * km (i + 1)))
      = log ((∏ i, kp i) / ∏ i, km i) := by
    have h1 : ∀ i, log (p i * kp i / (p (i + 1) * km (i + 1)))
        = (log (p i) - log (p (i + 1))) + (log (kp i) - log (km (i + 1))) := fun i => by
      rw [log_div (mul_pos (hp _) (hkp _)).ne' (mul_pos (hp _) (hkm _)).ne',
        log_mul (hp _).ne' (hkp _).ne', log_mul (hp _).ne' (hkm _).ne']
      ring
    rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      sum_shift fun i => log (p i), sum_shift fun i => log (km i), sub_self, zero_add,
      log_div (prod_pos fun i _ => hkp i).ne' (prod_pos fun i _ => hkm i).ne',
      log_prod fun i _ => (hkp i).ne', log_prod fun i _ => (hkm i).ne']
  have hAsum : ∑ i, A i = cycleCurrent kp km p i₀ * log ((∏ i, kp i) / ∏ i, km i) := by
    rw [← hlog, mul_sum]
    exact sum_congr rfl fun i _ => by rw [hA]; simp only [cycleCurrent_eq_of_stationary hs i i₀]
  rw [entropyProductionRate, sum_congr rfl fun i _ => hrow i, sum_add_distrib, hshift, ← hAsum]
  ring

/-- **The uncertainty relation of a motor**: the variance of the number of cycles grows as `V t`
with `V (Δμ - F d) ≥ 2 T J`, if the motor moves forward. So its "diffusion constant"
`D = d² V/2` and velocity `v = d J` obey `2D/(v d) ≥ 2T/(Δμ - F d)`. -/
theorem IsMotorCycle.uncertainty (h : IsMotorCycle T Δμ F d kp km) (hT : 0 < T) (hN : 3 ≤ N)
    (hd : IsDistribution p) (hs : IsStationaryDistribution (cycleRates kp km) p) {i : ZMod N}
    (hJ : 0 < cycleCurrent kp km p i) :
    ∃ V, Tendsto (fun t => accumulatedVariance
        (currentMoment (cycleRates kp km) cycleIncrement p 1)
        (currentMoment (cycleRates kp km) cycleIncrement p 2) t / t) atTop (𝓝 V) ∧
      2 * T / (Δμ - F * d) ≤ V / cycleCurrent kp km p i := by
  have hr : IsRateMatrix (cycleRates kp km) :=
    isRateMatrix_cycleRates (fun i => (h.forward_pos i).le) fun i => (h.backward_pos i).le
  have hirr : IsIrreducible (cycleRates kp km) :=
    isIrreducible_cycleRates h.forward_pos fun i => (h.backward_pos i).le
  have hrev : IsReversible (cycleRates kp km) := fun a b _ => by
    have key : ∀ x y : ZMod N, 0 < cycleRates kp km x y ↔ y = x + 1 ∨ y = x - 1 := by
      intro x y
      constructor
      · intro hxy
        by_contra hc
        rw [not_or] at hc
        simp [cycleRates, hc.1, hc.2] at hxy
      · rintro (rfl | rfl)
        · rw [(rates_eq hN x).1]
          exact h.forward_pos x
        · rw [(rates_eq hN x).2]
          exact h.backward_pos x
    have e1 : (b = a + 1) = (a = b - 1) := propext ⟨fun h => by rw [h]; ring,
      fun h => by rw [h]; ring⟩
    have e2 : (b = a - 1) = (a = b + 1) := propext ⟨fun h => by rw [h]; ring,
      fun h => by rw [h]; ring⟩
    rw [key, key, e1, e2, or_comm]
  have hF := (h.current_pos_iff hT hd hs i).1 hJ
  obtain ⟨V, hV, hle⟩ := uncertainty_relation hr hrev hirr hd hs
    (cycleIncrement_swap (N := N))
  refine ⟨V, hV, ?_⟩
  have hb : (∏ i, km i) ≠ 0 := (prod_pos fun i _ => h.backward_pos i).ne'
  rw [meanCurrent_cycle hN hs i, entropyProductionRate_cycle hN h.forward_pos h.backward_pos
    (pos_of_stationary_cycle h.forward_pos h.backward_pos hd hs) hs i, h.balance,
    mul_div_cancel_left₀ _ hb, log_exp] at hle
  set J := cycleCurrent kp km p i
  have hA : 0 < Δμ - F * d := sub_pos.2 hF
  rw [div_le_div_iff₀ hA hJ]
  have h2 : J * (2 * J * T) ≤ J * (V * (Δμ - F * d)) := by
    have := mul_le_mul_of_nonneg_right hle hT.le
    have e : V * (J * ((Δμ - F * d) / T)) * T = J * (V * (Δμ - F * d)) := by
      field_simp
    rw [e] at this
    linarith
  have := le_of_mul_le_mul_left h2 hJ
  linarith

/-! ### Feynman's ratchet -/

/-- The rate `ν e^{-(ε + F d)/T₁}` of a step forward. -/
noncomputable def ratchetForward (ν ε F d T₁ : ℝ) : ℝ := ν * exp (-(ε + F * d) / T₁)

/-- The rate `ν e^{-ε/T₂}` of a step backward. -/
noncomputable def ratchetBackward (ν ε T₂ : ℝ) : ℝ := ν * exp (-ε / T₂)

/-- With the same rates at every tooth, the number `N J` of steps per unit time is the difference
of the two rates. -/
theorem card_mul_cycleCurrent_const {a b : ℝ} (hd : IsDistribution p)
    (hs : IsStationaryDistribution (cycleRates (fun _ => a) fun _ => b) p) (i : ZMod N) :
    N * cycleCurrent (fun _ => a) (fun _ => b) p i = a - b := by
  have h : ∑ j, cycleCurrent (fun _ => a) (fun _ => b) p j
      = N * cycleCurrent (fun _ => a) (fun _ => b) p i := by
    rw [sum_congr rfl fun j _ => cycleCurrent_eq_of_stationary hs j i, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul]
  rw [← h]
  simp only [cycleCurrent, sum_sub_distrib]
  rw [sum_shift fun j => p j * b, ← sum_mul, ← sum_mul, hd.sum_eq_one, one_mul, one_mul]

variable {ν ε T₁ T₂ : ℝ}

/-- **The ratchet turns forward** exactly if `(ε + F d)/T₁ < ε/T₂`. -/
theorem ratchet_current_pos_iff (hν : 0 < ν) (hd : IsDistribution p)
    (hs : IsStationaryDistribution (cycleRates (fun _ => ratchetForward ν ε F d T₁)
      fun _ => ratchetBackward ν ε T₂) p) (i : ZMod N) :
    0 < cycleCurrent (fun _ => ratchetForward ν ε F d T₁) (fun _ => ratchetBackward ν ε T₂) p i
      ↔ (ε + F * d) / T₁ < ε / T₂ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  rw [← mul_pos_iff_of_pos_left hN, card_mul_cycleCurrent_const hd hs, sub_pos, ratchetForward,
    ratchetBackward, mul_lt_mul_iff_right₀ hν, exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]

/-- **No motion in equilibrium**: with equal temperatures and no load the ratchet does not
turn. -/
theorem ratchet_current_eq_zero (hd : IsDistribution p)
    (hs : IsStationaryDistribution (cycleRates (fun _ => ratchetForward ν ε 0 d T₁)
      fun _ => ratchetBackward ν ε T₁) p) (i : ZMod N) :
    cycleCurrent (fun _ => ratchetForward ν ε 0 d T₁) (fun _ => ratchetBackward ν ε T₁) p i
      = 0 := by
  have h := card_mul_cycleCurrent_const hd hs i
  unfold ratchetForward ratchetBackward at h ⊢
  rw [zero_mul, add_zero] at h ⊢
  rw [sub_self] at h
  exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne N))

/-- **Carnot's bound for the ratchet**: when it does not turn backwards, the efficiency
`F d/(ε + F d)`, the work done per heat taken from the hot bath, is at most `1 - T₂/T₁`. -/
theorem ratchet_efficiency_le_carnot (hν : 0 < ν) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hε : 0 < ε + F * d) (hd : IsDistribution p)
    (hs : IsStationaryDistribution (cycleRates (fun _ => ratchetForward ν ε F d T₁)
      fun _ => ratchetBackward ν ε T₂) p) {i : ZMod N}
    (hJ : 0 ≤ cycleCurrent (fun _ => ratchetForward ν ε F d T₁)
      (fun _ => ratchetBackward ν ε T₂) p i) :
    F * d / (ε + F * d) ≤ 1 - T₂ / T₁ := by
  have h := card_mul_cycleCurrent_const hd hs i
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hJ
  rw [h, sub_nonneg, ratchetForward, ratchetBackward, mul_le_mul_iff_right₀ hν, exp_le_exp,
    neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hT₁ hT₂] at h0
  rw [le_sub_iff_add_le, div_add_div _ _ hε.ne' hT₁.ne', div_le_one (mul_pos hε hT₁)]
  nlinarith

end PhysicsMath.StatisticalMechanics.ActiveMatter
