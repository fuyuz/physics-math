module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary

/-!
# A level that holds at most one electron, with spin

A level of a quantum dot between two leads. Because of a strong repulsion it holds at most one
electron, of either spin: the states are empty, spin up and spin down. From the lead `α` an
electron of either spin enters the empty level at the rate `Γ_α f_α`, and leaves it for the lead
at the rate `Γ_α (1 - f_α)`, where `f_α` is the occupation of the states of the lead at the energy
of the level.

## Physical assumptions
- Sequential tunnelling at the rates of the golden rule (inputs; `Γ_α` are constants of the
  barriers), and the number of electrons changes by a Markov process with these rates.
- Infinitely strong repulsion: two electrons on the level are excluded. Coherence between the spin
  states and higher order processes are neglected.
- Units with `e = ħ = 1`.

## Main results
- `levelCurrent_eq`: the stationary current `2 Γ_L Γ_R (f_L - f_R)/(Γ_L (1 + f_L) + Γ_R (1 + f_R))`
- `levelCurrent_large_voltage`: at a large voltage, `f_L = 1`, `f_R = 0`, it is
  `2 Γ_L Γ_R/(2 Γ_L + Γ_R)`
- `levelCurrent_not_symmetric`: not the same with left and right exchanged

## References
- C. W. J. Beenakker, *Theory of Coulomb-blockade oscillations in the conductance of a quantum dot*,
  Phys. Rev. B **44**, 1646 (1991), doi 10.1103/PhysRevB.44.1646
-/

@[expose] public section

open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
  PhysicsMath.StatisticalMechanics.FluctuationTheorems

namespace PhysicsMath.CondensedMatter.QuantumDots

variable {ΓL ΓR fL fR : ℝ}

/-- The rates between the empty level (state `0`) and the two states of one electron (`1`, `2`):
`a` to enter and `b` to leave. -/
def levelRates (a b : ℝ) (i j : Fin 3) : ℝ :=
  if i = 0 ∧ j ≠ 0 then a else if i ≠ 0 ∧ j = 0 then b else 0

/-- The stationary number of electrons per unit time that enter from the left lead, both spins. -/
noncomputable def levelCurrent (ΓL ΓR fL fR : ℝ) : ℝ :=
  let p := stationaryDistribution (levelRates (ΓL * fL + ΓR * fR) (ΓL * (1 - fL) + ΓR * (1 - fR)))
  2 * (p 0 * (ΓL * fL)) - (p 1 + p 2) * (ΓL * (1 - fL))

/-- The stationary distribution of the level. -/
theorem stationaryDistribution_levelRates {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    stationaryDistribution (levelRates a b) = ![b / (b + 2 * a), a / (b + 2 * a),
      a / (b + 2 * a)] := by
  have h01 : levelRates a b 0 1 = a := by simp [levelRates]
  have h02 : levelRates a b 0 2 = a := by simp [levelRates]
  have h10 : levelRates a b 1 0 = b := by simp [levelRates]
  have h20 : levelRates a b 2 0 = b := by simp [levelRates]
  have h12 : levelRates a b 1 2 = 0 := by simp [levelRates]
  have h21 : levelRates a b 2 1 = 0 := by simp [levelRates]
  have hr : IsRateMatrix (levelRates a b) := fun i j _ => by
    unfold levelRates
    split_ifs
    exacts [ha.le, hb.le, le_rfl]
  have hto : ∀ i : Fin 3, i ≠ 0 → (0 : Fin 3) ≠ i ∧ 0 < levelRates a b 0 i := fun i hi => by
    refine ⟨hi.symm, ?_⟩
    simpa [levelRates, hi] using ha
  have hfrom : ∀ i : Fin 3, i ≠ 0 → i ≠ 0 ∧ 0 < levelRates a b i 0 := fun i hi => by
    refine ⟨hi, ?_⟩
    simpa [levelRates, hi] using hb
  have hirr : IsIrreducible (levelRates a b) := fun i j => by
    have h1 : Relation.ReflTransGen (fun u v => u ≠ v ∧ 0 < levelRates a b u v) i 0 := by
      rcases eq_or_ne i 0 with rfl | hi
      exacts [.refl, .single (hfrom i hi)]
    have h2 : Relation.ReflTransGen (fun u v => u ≠ v ∧ 0 < levelRates a b u v) 0 j := by
      rcases eq_or_ne j 0 with rfl | hj
      exacts [.refl, .single (hto j hj)]
    exact h1.trans h2
  have hs : 0 < b + 2 * a := by positivity
  refine (eq_stationaryDistribution hr hirr ⟨fun i => ?_, ?_⟩ fun i => ?_).symm
  · fin_cases i
    exacts [div_nonneg hb.le hs.le, div_nonneg ha.le hs.le, div_nonneg ha.le hs.le]
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hs.ne']
    ring
  · fin_cases i <;>
      simp [masterRHS, flux, Fin.sum_univ_three, h01, h02, h10, h20, h12, h21] <;> ring

/-- **The stationary current** through the level, if both processes are possible. -/
theorem levelCurrent_eq (ha : 0 < ΓL * fL + ΓR * fR)
    (hb : 0 < ΓL * (1 - fL) + ΓR * (1 - fR)) :
    levelCurrent ΓL ΓR fL fR
      = 2 * ΓL * ΓR * (fL - fR) / (ΓL * (1 + fL) + ΓR * (1 + fR)) := by
  rw [levelCurrent]
  simp only [stationaryDistribution_levelRates ha hb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have e : ΓL * (1 - fL) + ΓR * (1 - fR) + 2 * (ΓL * fL + ΓR * fR)
      = ΓL * (1 + fL) + ΓR * (1 + fR) := by ring
  rw [e]
  ring

/-- **At a large voltage** the current is `2 Γ_L Γ_R/(2 Γ_L + Γ_R)`. -/
theorem levelCurrent_large_voltage (hL : 0 < ΓL) (hR : 0 < ΓR) :
    levelCurrent ΓL ΓR 1 0 = 2 * ΓL * ΓR / (2 * ΓL + ΓR) := by
  rw [levelCurrent_eq (by simpa using hL) (by simpa using hR), sub_zero, mul_one,
    one_add_one_eq_two, add_zero, mul_one, mul_comm ΓL]

/-- **The blockade is not symmetric**: exchanging the barriers changes the current unless they are
equal. -/
theorem levelCurrent_not_symmetric (hL : 0 < ΓL) (hR : 0 < ΓR) (h : ΓL ≠ ΓR) :
    levelCurrent ΓL ΓR 1 0 ≠ levelCurrent ΓR ΓL 1 0 := by
  rw [levelCurrent_large_voltage hL hR, levelCurrent_large_voltage hR hL, Ne,
    div_eq_div_iff (by positivity) (by positivity)]
  intro h'
  have h2 : 2 * ΓL * ΓR * (ΓR - ΓL) = 0 := by linear_combination h'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hL.ne') hR.ne')
    (sub_ne_zero.2 h.symm) h2

end PhysicsMath.CondensedMatter.QuantumDots
