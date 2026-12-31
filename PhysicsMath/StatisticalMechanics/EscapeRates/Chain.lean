module

public import PhysicsMath.StatisticalMechanics.EscapeRates.FirstPassage

/-!
# Mean first passage times along a chain

The states `0, 1, …, n` of a chain, with jumps to the neighbours only: from `i` to `i + 1` with
rate `u i`, and from `i` to `i - 1` with rate `v i`. The end `0` is reflecting and `n` is the
target. With weights `π` in detailed balance, `π i u i = π (i+1) v (i+1)`, the mean first passage
time from `x` to `n` is `h(x) = ∑_{y=x}^{n-1} (1/(π y u y)) ∑_{z ≤ y} π z`.

## Physical assumptions
The master equation of a Markov jump process (`StochasticThermodynamics/Postulates.lean`). The
rates and the weights in detailed balance are inputs that describe the system.

Not covered: chains with jumps over several sites, infinite chains, chains without detailed balance
(on a chain with positive rates there are always such weights).

## Main definitions
- `chainRates n u v`: the rates
- `chainPassageTime π u n x`: the formula for the mean first passage time

## Main results
- `solvesBackwardEquation_chain`: the formula solves the backward equation
- `integral_survivalProbability_chain`: it is `∫₀^∞ S` for a particle that starts at `x`

## References
- P. Hänggi, P. Talkner, M. Borkovec, *Reaction-rate theory: fifty years after Kramers*,
  Rev. Mod. Phys. **62**, 251 (1990)
-/

@[expose] public section

open MeasureTheory Set Finset

namespace PhysicsMath.StatisticalMechanics.EscapeRates

open StochasticThermodynamics

variable {n : ℕ} {π u v : ℕ → ℝ}

/-- The rates of a chain with the states `0, …, n`: `u i` to the right and `v i` to the left. -/
def chainRates (n : ℕ) (u v : ℕ → ℝ) (i j : Fin (n + 1)) : ℝ :=
  if (j : ℕ) = i + 1 then u i else if (j : ℕ) + 1 = i then v i else 0

/-- **The mean first passage time from `x` to `n`**,
`∑_{y=x}^{n-1} (1/(π y u y)) ∑_{z ≤ y} π z`. -/
noncomputable def chainPassageTime (π u : ℕ → ℝ) (n x : ℕ) : ℝ :=
  ∑ y ∈ Ico x n, (∑ z ∈ range (y + 1), π z) / (π y * u y)

theorem chainPassageTime_self (π u : ℕ → ℝ) (n : ℕ) : chainPassageTime π u n n = 0 := by
  simp [chainPassageTime]

private theorem chainPassageTime_step {x : ℕ} (hx : x < n) :
    chainPassageTime π u n x
      = (∑ z ∈ range (x + 1), π z) / (π x * u x) + chainPassageTime π u n (x + 1) :=
  sum_eq_sum_Ico_succ_bot hx _

/-- In detailed balance the rates to the left are positive. -/
private theorem pos_left (hπ : ∀ y < n, 0 < π y) (hu : ∀ y < n, 0 < u y)
    (hdb : ∀ y, y + 1 < n → π y * u y = π (y + 1) * v (y + 1)) {y : ℕ} (hy : y + 1 < n) :
    0 < v (y + 1) := by
  have hy' : y < n := (Nat.lt_succ_self y).trans hy
  exact pos_of_mul_pos_right (hdb y hy ▸ mul_pos (hπ y hy') (hu y hy')) (hπ _ hy).le

/-- The rates of the chain with the absorbing end `n` are nonnegative. -/
theorem isRateMatrix_absorbingRates_chain (hπ : ∀ y < n, 0 < π y) (hu : ∀ y < n, 0 < u y)
    (hdb : ∀ y, y + 1 < n → π y * u y = π (y + 1) * v (y + 1)) :
    IsRateMatrix (absorbingRates {Fin.last n} (chainRates n u v)) := by
  intro i j _
  rw [absorbingRates]
  split_ifs with hi
  · exact le_rfl
  have hin : (i : ℕ) < n := Fin.val_lt_last (by simpa using hi)
  unfold chainRates
  split_ifs with h1 h2
  · exact (hu i hin).le
  · have h := pos_left hπ hu hdb (y := j) (h2 ▸ hin)
    rw [h2] at h
    exact h.le
  · exact le_rfl

/-- The generator of the chain at a state below `n`: only the two neighbours contribute, and the
state `0` has none to the left. -/
theorem sum_chainRates_mul (u v g : ℕ → ℝ) (i : Fin (n + 1)) (hn : (i : ℕ) < n) :
    ∑ j : Fin (n + 1), chainRates n u v i j * (g j - g i)
      = u i * (g (i + 1) - g i) + if (i : ℕ) = 0 then 0 else v i * (g (i - 1) - g i) := by
  have hsplit : ∀ j : Fin (n + 1), chainRates n u v i j * (g j - g i)
      = (if j = ⟨i + 1, by omega⟩ then u i * (g (i + 1) - g i) else 0)
        + if j = ⟨i - 1, by omega⟩ then
            if (i : ℕ) = 0 then 0 else v i * (g (i - 1) - g i) else 0 := by
    intro j
    simp only [chainRates, Fin.ext_iff]
    by_cases h1 : (j : ℕ) = i + 1
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega), h1, add_zero]
    rw [ite_eq_right h1, ite_eq_right h1, zero_add]
    by_cases h2 : (j : ℕ) + 1 = i
    · rw [ite_eq_left h2, ite_eq_left (by omega), ite_eq_right (by omega),
        show (j : ℕ) = i - 1 by omega]
    rw [ite_eq_right h2, zero_mul]
    split_ifs with h3 h4
    · rfl
    · omega
    · rfl
  simp only [hsplit, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The formula solves the backward equation** of the chain with the target `n` and the
reflecting end `0`. -/
theorem solvesBackwardEquation_chain (hπ : ∀ y < n, 0 < π y) (hu : ∀ y < n, 0 < u y)
    (hdb : ∀ y, y + 1 < n → π y * u y = π (y + 1) * v (y + 1)) :
    SolvesBackwardEquation (chainRates n u v) {Fin.last n}
      (fun x : Fin (n + 1) => chainPassageTime π u n x) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [Finset.mem_singleton] at hi
    simp [hi, chainPassageTime_self]
  have hin : (i : ℕ) < n := Fin.val_lt_last (by simpa using hi)
  set g : ℕ → ℝ := fun x => chainPassageTime π u n x with hg
  have hu' : u i * (g (i + 1) - g i) = -(∑ z ∈ range (i + 1), π z) / π i := by
    have h1 := (hπ i hin).ne'
    have h2 := (hu i hin).ne'
    simp only [hg]
    rw [chainPassageTime_step hin]
    field_simp
    ring
  change ∑ j : Fin (n + 1), chainRates n u v i j * (g j - g i) = -1
  rw [sum_chainRates_mul u v g i hin, hu']
  have hπi := (hπ i hin).ne'
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
  · rw [ite_eq_left h0, add_zero, h0, sum_range_one]
    rw [h0] at hπi
    field_simp
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le' h0
  have hyn : y + 1 < n := hy ▸ hin
  have hv' : v (y + 1) * (g y - g (y + 1)) = (∑ z ∈ range (y + 1), π z) / π (y + 1) := by
    have hyn' : y < n := (Nat.lt_succ_self y).trans hyn
    have h1 := (hπ y hyn').ne'
    have h2 := (hu y hyn').ne'
    have h3 := (hπ _ hyn).ne'
    simp only [hg]
    rw [chainPassageTime_step hyn', add_sub_cancel_right, hdb y hyn]
    have h4 := (pos_left hπ hu hdb hyn).ne'
    field_simp
  rw [ite_eq_right h0.ne', hy, Nat.add_sub_cancel, hv', sum_range_succ π (y + 1)]
  rw [hy] at hπi
  field_simp
  ring

/-- **The mean first passage time of the chain**: for a particle that starts at `x`,
`∫₀^∞ S(t) dt = ∑_{y=x}^{n-1} (1/(π y u y)) ∑_{z ≤ y} π z`. -/
theorem integral_survivalProbability_chain (hπ : ∀ y < n, 0 < π y) (hu : ∀ y < n, 0 < u y)
    (hdb : ∀ y, y + 1 < n → π y * u y = π (y + 1) * v (y + 1)) {p : ℝ → Fin (n + 1) → ℝ}
    (hp : SolvesMasterEquation (fun _ => absorbingRates {Fin.last n} (chainRates n u v)) p (Ici 0))
    {x : Fin (n + 1)} (h0 : p 0 = Pi.single x 1) :
    IntegrableOn (survivalProbability {Fin.last n} p) (Ioi 0) ∧
      ∫ t in Ioi 0, survivalProbability {Fin.last n} p t = chainPassageTime π u n x := by
  have h := integral_survivalProbability (isRateMatrix_absorbingRates_chain hπ hu hdb) hp
    (solvesBackwardEquation_chain hπ hu hdb) fun i => by
      rw [h0]
      exact (Pi.single_nonneg.2 zero_le_one : (0 : Fin (n + 1) → ℝ) ≤ Pi.single x 1) i
  refine ⟨h.1, h.2.trans ?_⟩
  simp [h0, Pi.single_apply]

end PhysicsMath.StatisticalMechanics.EscapeRates
