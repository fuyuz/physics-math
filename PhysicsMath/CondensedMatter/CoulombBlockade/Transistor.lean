module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.CondensedMatter.CoulombBlockade.Island
public import PhysicsMath.CondensedMatter.CoulombBlockade.Tunnelling
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary

/-!
# The single electron transistor

An island between two leads `L` and `R`, with the charging energy `E(n) = E_C (n - n_g)²` of
`Island.lean`. The electrons of the leads have the electrochemical potentials `μ_L`, `μ_R`. Through
a junction an electron can enter the island, at the cost `E(n + 1) - E(n) - μ`, or leave it, at
the cost `E(n - 1) - E(n) + μ`; the rates are those of `Tunnelling.lean`.

## Physical assumptions
- Sequential tunnelling through two junctions with the conductances `g_L`, `g_R` (`e = ħ = 1`),
  each at the rate of the golden rule. Coherent processes over both junctions (cotunnelling) are
  neglected, and the island relaxes to equilibrium between two events.
- The number of electrons changes by a Markov process with these rates.
- For the current and the conductance: only the numbers `n` and `n + 1` occur (the other states
  cost too much energy), which needs `T` and the voltage small compared with `E_C`.
- The bias does not change `n_g`; the potentials of the leads do enter the gate charge of
  `Island.lean`, so this is a condition on how the voltage is applied.

## Main results
- `blockaded_iff`: no event can happen at zero temperature exactly if `μ_L` and `μ_R` both lie in
  `[E(n) - E(n - 1), E(n + 1) - E(n)]`: the diamonds of the blockade
- `isGreatest_blockade_voltage`: with `μ = ±v/2`, the largest voltage without current is
  `2 E_C (1 - 2 |n_g - round n_g|)`
- `transistorCurrent_eq`, `transistorCurrent_right`: the stationary current
- `hasDerivAt_transistorCurrent`, `hasDerivAt_transistorCurrent_peak`: the linear conductance
  `½ (g_L g_R/(g_L + g_R)) (δ/T)/sinh(δ/T)` with `δ = E(n + 1) - E(n) - μ`, and at the peak half of
  the series conductance, whatever the temperature

## References
- D. V. Averin, K. K. Likharev, *Coulomb blockade of single-electron tunneling, and coherent
  oscillations in small tunnel junctions*, J. Low Temp. Phys. **62**, 345 (1986), doi
  10.1007/BF00683469
- C. W. J. Beenakker, *Theory of Coulomb-blockade oscillations in the conductance of a quantum dot*,
  Phys. Rev. B **44**, 1646 (1991), doi 10.1103/PhysRevB.44.1646
-/

@[expose] public section

open Real Filter Set
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
  PhysicsMath.StatisticalMechanics.FluctuationTheorems
open scoped Topology

namespace PhysicsMath.CondensedMatter.CoulombBlockade

variable {EC ng gL gR T δ δL δR μL μR κ : ℝ} {n : ℤ}

/-! ### The diamonds -/

/-- The cost of the event in which an electron of a lead with the potential `μ` enters the island
with `n` electrons. -/
def entryCost (EC ng : ℝ) (n : ℤ) (μ : ℝ) : ℝ :=
  chargingEnergy EC ng (n + 1) - chargingEnergy EC ng n - μ

/-- The cost of the event in which an electron leaves the island with `n` electrons into a lead
with the potential `μ`. -/
def exitCost (EC ng : ℝ) (n : ℤ) (μ : ℝ) : ℝ :=
  chargingEnergy EC ng (n - 1) - chargingEnergy EC ng n + μ

/-- No tunnelling event through either junction has a rate at zero temperature, with the island at
`n` electrons; the rate at zero temperature is `g max(0, -Δ)`
(`tendsto_tunnellingRate_zero_temperature`). -/
def Blockaded (EC ng gL gR : ℝ) (n : ℤ) (μL μR : ℝ) : Prop :=
  gL * max 0 (-entryCost EC ng n μL) = 0 ∧ gL * max 0 (-exitCost EC ng n μL) = 0 ∧
    gR * max 0 (-entryCost EC ng n μR) = 0 ∧ gR * max 0 (-exitCost EC ng n μR) = 0

private theorem mem_window_iff {g μ : ℝ} (hg : g ≠ 0) :
    (g * max 0 (-entryCost EC ng n μ) = 0 ∧ g * max 0 (-exitCost EC ng n μ) = 0) ↔
      μ ∈ Icc (chargingEnergy EC ng n - chargingEnergy EC ng (n - 1))
        (chargingEnergy EC ng (n + 1) - chargingEnergy EC ng n) := by
  simp only [mul_eq_zero, hg, false_or, max_eq_left_iff, neg_nonpos, entryCost, exitCost,
    mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- **The diamonds of the Coulomb blockade.** -/
theorem blockaded_iff (hL : gL ≠ 0) (hR : gR ≠ 0) :
    Blockaded EC ng gL gR n μL μR ↔
      μL ∈ Icc (chargingEnergy EC ng n - chargingEnergy EC ng (n - 1))
          (chargingEnergy EC ng (n + 1) - chargingEnergy EC ng n) ∧
        μR ∈ Icc (chargingEnergy EC ng n - chargingEnergy EC ng (n - 1))
          (chargingEnergy EC ng (n + 1) - chargingEnergy EC ng n) := by
  rw [Blockaded, ← and_assoc, mem_window_iff hL, mem_window_iff hR]

private theorem blockaded_symm_iff (hL : gL ≠ 0) (hR : gR ≠ 0) (n : ℤ) (v : ℝ) :
    Blockaded EC ng gL gR n (v / 2) (-(v / 2)) ↔
      |v| / 2 ≤ EC * (2 * (n - ng) + 1) ∧ |v| / 2 ≤ EC * (1 - 2 * (n - ng)) := by
  have h1 := chargingEnergy_add_one_sub EC ng n
  have h2 := chargingEnergy_add_one_sub EC ng (n - 1)
  rw [sub_add_cancel, Int.cast_sub, Int.cast_one] at h2
  have e : |v| / 2 = |v / 2| := by rw [abs_div, abs_two]
  rw [blockaded_iff hL hR, h1, h2, e, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨abs_le'.2 ⟨by linarith, by linarith⟩, abs_le'.2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨a, b⟩
    rw [abs_le'] at a b
    exact ⟨⟨by linarith [b.2], by linarith [a.1]⟩, by linarith [b.1], by linarith [a.2]⟩

/-- **The largest voltage without current** for the symmetric bias `μ_L = v/2 = -μ_R`:
`2 E_C (1 - 2 |n_g - round n_g|)`. It is `2 E_C` for integer and `0` for half-integer `n_g`. -/
theorem isGreatest_blockade_voltage (hEC : 0 ≤ EC) (hL : gL ≠ 0) (hR : gR ≠ 0) (ng : ℝ) :
    IsGreatest {v | ∃ n, Blockaded EC ng gL gR n (v / 2) (-(v / 2))}
      (2 * EC * (1 - 2 * |ng - round ng|)) := by
  have hr := abs_sub_round ng
  have h0 : 0 ≤ 2 * EC * (1 - 2 * |ng - round ng|) :=
    mul_nonneg (mul_nonneg two_pos.le hEC) (by linarith)
  constructor
  · refine ⟨round ng, (blockaded_symm_iff hL hR _ _).2 ?_⟩
    rw [abs_of_nonneg h0]
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (ng - round ng)) hEC
    have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (ng - round ng)) hEC
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro v ⟨n, hn⟩
    obtain ⟨a, b⟩ := (blockaded_symm_iff hL hR _ _).1 hn
    have hd : |ng - round ng| ≤ |(n : ℝ) - ng| := by
      rw [abs_sub_comm (n : ℝ)]
      exact round_le ng n
    refine (le_abs_self v).trans ?_
    have h : |v| / 2 ≤ EC * (1 - 2 * |(n : ℝ) - ng|) := by
      rcases abs_cases ((n : ℝ) - ng) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      exacts [b, a.trans_eq (by ring)]
    nlinarith [mul_le_mul_of_nonneg_left hd hEC]

/-! ### Two states: current and conductance -/

/-- The rates of the jumps between `n` electrons (state `0`) and `n + 1` (state `1`), with the
costs `δ_L`, `δ_R` of entering through the two junctions. -/
noncomputable def transistorRates (gL gR T δL δR : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then tunnellingRate gL T δL + tunnellingRate gR T δR
  else if i = 1 ∧ j = 0 then tunnellingRate gL T (-δL) + tunnellingRate gR T (-δR)
  else 0

/-- The stationary number of electrons per unit time that enter the island through the left
junction. -/
noncomputable def transistorCurrent (gL gR T δL δR : ℝ) : ℝ :=
  stationaryDistribution (transistorRates gL gR T δL δR) 0 * tunnellingRate gL T δL
    - stationaryDistribution (transistorRates gL gR T δL δR) 1 * tunnellingRate gL T (-δL)

/-- The stationary distribution of the two states. -/
theorem stationaryDistribution_transistorRates (hL : 0 < gL) (hR : 0 < gR) (hT : 0 < T)
    (δL δR : ℝ) :
    let a := tunnellingRate gL T δL + tunnellingRate gR T δR
    let b := tunnellingRate gL T (-δL) + tunnellingRate gR T (-δR)
    stationaryDistribution (transistorRates gL gR T δL δR) = ![b / (a + b), a / (a + b)] := by
  intro a b
  have ha : 0 < a := add_pos (tunnellingRate_pos hL hT _) (tunnellingRate_pos hR hT _)
  have hb : 0 < b := add_pos (tunnellingRate_pos hL hT _) (tunnellingRate_pos hR hT _)
  have h01 : transistorRates gL gR T δL δR 0 1 = a := by simp [transistorRates, a]
  have h10 : transistorRates gL gR T δL δR 1 0 = b := by simp [transistorRates, b]
  have hr : IsRateMatrix (transistorRates gL gR T δL δR) := fun i j hij => by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, ha.le.trans_eq h01.symm, hb.le.trans_eq h10.symm, absurd rfl hij]
  have hirr : IsIrreducible (transistorRates gL gR T δL δR) := fun i j => by
    fin_cases i <;> fin_cases j
    exacts [.refl, .single ⟨zero_ne_one, ha.trans_eq h01.symm⟩,
      .single ⟨one_ne_zero, hb.trans_eq h10.symm⟩, .refl]
  refine (eq_stationaryDistribution hr hirr ⟨fun i => ?_, ?_⟩ fun i => ?_).symm
  · fin_cases i
    exacts [div_nonneg hb.le (add_pos ha hb).le, div_nonneg ha.le (add_pos ha hb).le]
  · rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← add_div, add_comm b, div_self (add_pos ha hb).ne']
  · fin_cases i <;> simp [masterRHS, flux, Fin.sum_univ_two, h01, h10] <;> ring

/-- **The stationary current** through the transistor. -/
theorem transistorCurrent_eq (hL : 0 < gL) (hR : 0 < gR) (hT : 0 < T) (δL δR : ℝ) :
    transistorCurrent gL gR T δL δR
      = (tunnellingRate gL T δL * tunnellingRate gR T (-δR)
          - tunnellingRate gR T δR * tunnellingRate gL T (-δL))
        / (tunnellingRate gL T δL + tunnellingRate gR T δR
          + (tunnellingRate gL T (-δL) + tunnellingRate gR T (-δR))) := by
  rw [transistorCurrent, stationaryDistribution_transistorRates hL hR hT]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- What enters through the left junction leaves through the right one. -/
theorem transistorCurrent_right (hL : 0 < gL) (hR : 0 < gR) (hT : 0 < T) (δL δR : ℝ) :
    transistorCurrent gL gR T δL δR
      = -(stationaryDistribution (transistorRates gL gR T δL δR) 0 * tunnellingRate gR T δR
        - stationaryDistribution (transistorRates gL gR T δL δR) 1
          * tunnellingRate gR T (-δR)) := by
  rw [transistorCurrent_eq hL hR hT, stationaryDistribution_transistorRates hL hR hT]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem hasDerivAt_transistorCurrent_aux (hL : 0 < gL) (hR : 0 < gR) (hT : 0 < T)
    (δ κ : ℝ) :
    HasDerivAt (fun v => transistorCurrent gL gR T (δ - κ * v) (δ + (1 - κ) * v))
      (gL * gR / (gL + gR) * (tunnellingRate 1 T δ / T) * (exp (δ / T) / (1 + exp (δ / T)))) 0 := by
  set h := tunnellingRate 1 T with hh
  have hmul : ∀ g Δ, tunnellingRate g T Δ = g * h Δ := fun g Δ => by
    simp only [hh, tunnellingRate, one_mul]
  have hpos : ∀ Δ, 0 < h Δ := fun Δ => tunnellingRate_pos one_pos hT Δ
  set F : ℝ → ℝ := fun v => gL * h (δ - κ * v) * (gR * h (δ + (1 - κ) * v))
      * exp ((δ - κ * v) / T)
    / (gL * h (δ - κ * v) + gR * h (δ + (1 - κ) * v)
      + (exp ((δ - κ * v) / T) * (gL * h (δ - κ * v))
        + exp ((δ + (1 - κ) * v) / T) * (gR * h (δ + (1 - κ) * v)))) with hF
  have hI : ∀ v, transistorCurrent gL gR T (δ - κ * v) (δ + (1 - κ) * v)
      = F v * (exp (v / T) - 1) := fun v => by
    have e : exp ((δ + (1 - κ) * v) / T) = exp ((δ - κ * v) / T) * exp (v / T) := by
      rw [← exp_add]
      congr 1
      ring
    rw [transistorCurrent_eq hL hR hT]
    simp only [tunnellingRate_neg _ _ hT, hmul, hF]
    rw [e]
    ring
  have hFc : Continuous F := by
    have hc : Continuous h := continuous_tunnellingRate 1 hT
    refine Continuous.div (by fun_prop) (by fun_prop) fun v => (add_pos ?_ ?_).ne'
    exacts [add_pos (mul_pos hL (hpos _)) (mul_pos hR (hpos _)),
      add_pos (mul_pos (exp_pos _) (mul_pos hL (hpos _)))
        (mul_pos (exp_pos _) (mul_pos hR (hpos _)))]
  have hF0 : F 0 = gL * gR / (gL + gR) * h δ * (exp (δ / T) / (1 + exp (δ / T))) := by
    simp only [hF, mul_zero, sub_zero, add_zero]
    have h1 := (hpos δ).ne'
    have h2 := (add_pos hL hR).ne'
    have h3 : 1 + exp (δ / T) ≠ 0 := by positivity
    have h4 : gL * h δ + gR * h δ + (exp (δ / T) * (gL * h δ) + exp (δ / T) * (gR * h δ))
        = (gL + gR) * h δ * (1 + exp (δ / T)) := by ring
    rw [h4]
    field_simp
  have hG : HasDerivAt (fun v : ℝ => exp (v / T) - 1) T⁻¹ 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).div_const T).exp).sub_const 1
    simpa using h
  have key : HasDerivAt (fun v => F v * (exp (v / T) - 1)) (F 0 * T⁻¹) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 := (hFc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine (h1.mul (hasDerivAt_iff_tendsto_slope.1 hG)).congr fun v => ?_
    simp only [slope_def_field, zero_div, exp_zero, sub_self, mul_zero, sub_zero]
    ring
  simp only [hI]
  refine key.congr_deriv ?_
  rw [hF0]
  ring

/-- **The linear conductance** of the transistor, with `μ_L = μ + κ v`, `μ_R = μ - (1 - κ) v` and
`δ = E(n + 1) - E(n) - μ`: the costs of entering are `δ - κ v` and `δ + (1 - κ) v`. -/
theorem hasDerivAt_transistorCurrent (hL : 0 < gL) (hR : 0 < gR) (hT : 0 < T) (hδ : δ ≠ 0)
    (κ : ℝ) :
    HasDerivAt (fun v => transistorCurrent gL gR T (δ - κ * v) (δ + (1 - κ) * v))
      (1 / 2 * (gL * gR / (gL + gR)) * ((δ / T) / sinh (δ / T))) 0 := by
  refine (hasDerivAt_transistorCurrent_aux hL hR hT δ κ).congr_deriv ?_
  have hx : δ / T ≠ 0 := div_ne_zero hδ hT.ne'
  have h1 : exp (δ / T) - 1 ≠ 0 := by rwa [sub_ne_zero, Ne, exp_eq_one_iff]
  have h2 : 1 + exp (δ / T) ≠ 0 := by positivity
  have h3 : sinh (δ / T) = (exp (δ / T) - 1) * (1 + exp (δ / T)) / (2 * exp (δ / T)) := by
    rw [sinh_eq, exp_neg]
    have := (exp_pos (δ / T)).ne'
    field_simp
    ring
  have h4 : tunnellingRate 1 T δ / T = (δ / T) / (exp (δ / T) - 1) := by
    rw [tunnellingRate_eq 1 hT hδ, one_mul, div_right_comm]
  rw [h4, h3]
  have := (exp_pos (δ / T)).ne'
  field_simp

/-- **At the peak** the conductance is half of that of the two junctions in series, whatever the
temperature. -/
theorem hasDerivAt_transistorCurrent_peak (hL : 0 < gL) (hR : 0 < gR) (hT : 0 < T) (κ : ℝ) :
    HasDerivAt (fun v => transistorCurrent gL gR T (-(κ * v)) ((1 - κ) * v))
      (1 / 2 * (gL * gR / (gL + gR))) 0 := by
  have h := hasDerivAt_transistorCurrent_aux hL hR hT 0 κ
  simp only [zero_sub, zero_add] at h
  refine h.congr_deriv ?_
  rw [tunnellingRate_zero 1 hT, one_mul, div_self hT.ne', zero_div, exp_zero]
  ring

end PhysicsMath.CondensedMatter.CoulombBlockade
