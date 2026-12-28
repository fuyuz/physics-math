module

public import PhysicsMath.Mathematics.LogSumExp
public import PhysicsMath.StatisticalMechanics.EscapeRates.Chain

/-!
# Arrhenius' law for a chain

A chain whose states have energies `E i`, with jumps over barriers `B i` between `i` and `i + 1`:
`π i = e^{-E i/T}`, `u i = s i e^{-(B i - E i)/T}` and, by detailed balance,
`v (i+1) = s i e^{-(B i - E (i+1))/T}`. The prefactors `s i > 0` do not depend on the temperature.
At low temperature the mean first passage time from `x` to `n` grows exponentially in `1/T`:
`T log h(x) → max (B y - E z)` over `z ≤ y`, `x ≤ y < n`. The maximum is the height of the largest
barrier that has to be climbed.

## Physical assumptions
The master equation of a Markov jump process (`StochasticThermodynamics/Postulates.lean`). The
form of the rates is an input. The physical picture requires `B i ≥ max (E i) (E (i+1))`, which the
limit does not use.

Not covered: the prefactor of the exponential, prefactors that depend on the temperature, and
networks that are not chains.

## Main results
- `tendsto_mul_log_chainPassageTime`
- `tendsto_mul_log_integral_survivalProbability`: the same for solutions of the master equation

## References
- S. Arrhenius, *Über die Reaktionsgeschwindigkeit bei der Inversion von Rohrzucker durch Säuren*,
  Z. Phys. Chem. **4**, 226 (1889)
- P. Hänggi, P. Talkner, M. Borkovec, *Reaction-rate theory: fifty years after Kramers*,
  Rev. Mod. Phys. **62**, 251 (1990)
-/

@[expose] public section

open MeasureTheory Set Finset Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.EscapeRates

open StochasticThermodynamics

variable {n x : ℕ} {E B s : ℕ → ℝ} {T : ℝ}

/-- The Boltzmann weight `e^{-E i/T}` of the state `i`. -/
noncomputable def chainWeight (E : ℕ → ℝ) (T : ℝ) (i : ℕ) : ℝ := Real.exp (-E i / T)

/-- The Arrhenius rate `s i e^{-(B i - E i)/T}` of the jumps from `i` to `i + 1`. -/
noncomputable def arrheniusRight (E B s : ℕ → ℝ) (T : ℝ) (i : ℕ) : ℝ :=
  s i * Real.exp (-(B i - E i) / T)

/-- The Arrhenius rate `s (i-1) e^{-(B (i-1) - E i)/T}` of the jumps from `i` to `i - 1`, over the
same barrier. -/
noncomputable def arrheniusLeft (E B s : ℕ → ℝ) (T : ℝ) (i : ℕ) : ℝ :=
  s (i - 1) * Real.exp (-(B (i - 1) - E i) / T)

/-- The Arrhenius rates are in detailed balance with the Boltzmann weights. -/
theorem arrhenius_detailedBalance (E B s : ℕ → ℝ) (T : ℝ) (y : ℕ) :
    chainWeight E T y * arrheniusRight E B s T y
      = chainWeight E T (y + 1) * arrheniusLeft E B s T (y + 1) := by
  simp only [chainWeight, arrheniusRight, arrheniusLeft, Nat.add_sub_cancel]
  rw [mul_left_comm, mul_left_comm (Real.exp (-E (y + 1) / T)), ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- The pairs `(y, z)` with `x ≤ y < n` and `z ≤ y`: a barrier and a state before it. -/
def barrierPairs (n x : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Ico x n).sigma fun y => Finset.range (y + 1)

theorem barrierPairs_nonempty (hx : x < n) : (barrierPairs n x).Nonempty :=
  ⟨⟨x, 0⟩, by simp [barrierPairs, hx]⟩

/-- **The largest barrier** `max (B y - E z)` on the way from `x` to `n`. -/
noncomputable def largestBarrier (E B : ℕ → ℝ) (hx : x < n) : ℝ :=
  (barrierPairs n x).sup' (barrierPairs_nonempty hx) fun q => B q.1 - E q.2

/-- **Arrhenius' law**: `T log h(x) → max (B y - E z)` as `T → 0`. -/
theorem tendsto_mul_log_chainPassageTime (hs : ∀ y < n, 0 < s y) (hx : x < n) :
    Tendsto (fun T => T * Real.log
        (chainPassageTime (chainWeight E T) (arrheniusRight E B s T) n x)) (𝓝[>] 0)
      (𝓝 (largestBarrier E B hx)) := by
  have h := tendsto_mul_log_sum_mul_exp_div (barrierPairs_nonempty hx)
    (a := fun q => B q.1 - E q.2) (c := fun q => (s q.1)⁻¹) fun q hq => by
      rw [barrierPairs, Finset.mem_sigma, Finset.mem_Ico] at hq
      exact inv_pos.2 (hs _ hq.1.2)
  refine h.congr fun T => ?_
  rw [chainPassageTime, barrierPairs, sum_sigma]
  congr 2
  refine sum_congr rfl fun y _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun z _ => ?_
  have h1 : chainWeight E T y * arrheniusRight E B s T y = s y * Real.exp (-B y / T) := by
    simp only [chainWeight, arrheniusRight]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have h2 : Real.exp ((B y - E z) / T) * Real.exp (-B y / T) = chainWeight E T z := by
    rw [chainWeight, ← Real.exp_add]
    congr 1
    ring
  have h3 := (Real.exp_pos (-B y / T)).ne'
  rw [h1, ← h2, mul_div_mul_right _ _ h3]
  exact (div_eq_inv_mul _ _).symm

/-- **Arrhenius' law for the mean first passage time**: let `p T` solve the master equation of the
chain at the temperature `T` with the particle at `x` at the start. Then
`T log ∫₀^∞ S_T(t) dt → max (B y - E z)` as `T → 0`. -/
theorem tendsto_mul_log_integral_survivalProbability (hs : ∀ y < n, 0 < s y)
    {p : ℝ → ℝ → Fin (n + 1) → ℝ} {x : Fin (n + 1)} (hx : (x : ℕ) < n)
    (hp : ∀ T, 0 < T → SolvesMasterEquation (fun _ => absorbingRates {Fin.last n}
      (chainRates n (arrheniusRight E B s T) (arrheniusLeft E B s T))) (p T) (Ici 0))
    (h0 : ∀ T, 0 < T → p T 0 = Pi.single x 1) :
    Tendsto (fun T => T * Real.log (∫ t in Ioi 0, survivalProbability {Fin.last n} (p T) t))
      (𝓝[>] 0) (𝓝 (largestBarrier E B hx)) := by
  refine (tendsto_mul_log_chainPassageTime hs hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  rw [(integral_survivalProbability_chain (π := chainWeight E T)
    (u := arrheniusRight E B s T) (v := arrheniusLeft E B s T) (fun _ _ => Real.exp_pos _)
    (fun y hy => mul_pos (hs y hy) (Real.exp_pos _))
    (fun y _ => arrhenius_detailedBalance E B s T y) (hp T hT) (h0 T hT)).2]

end PhysicsMath.StatisticalMechanics.EscapeRates
