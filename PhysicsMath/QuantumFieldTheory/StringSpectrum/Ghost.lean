module

public import PhysicsMath.QuantumFieldTheory.StringSpectrum.CriticalDimension
public import PhysicsMath.QuantumFieldTheory.ConformalSymmetry.OscillatorForm

/-!
# A state of negative norm above the critical dimension

The abstract result of `CriticalDimension.lean` is applied to `D` oscillators with the signature
`(-, +, …, +)`: the first one, the time component, has the momentum `-i √2`, so that its energy is
`h = -1`, and the others have no momentum. For `D > 26` there is a state with `L_0 = 1`,
`L_n = 0` for `n > 0` and negative norm.

## Physical assumptions
Those of `CriticalDimension.lean`: the model of the string. No experiment has confirmed that there
are such strings.

## Main results
- `exists_ghost`: a physical state of negative norm for `D > 26`

## References
- C. Lovelace, *Pomeron form factors and dual Regge cuts*, Phys. Lett. B **34**, 500 (1971),
  doi 10.1016/0370-2693(71)90665-4
- P. Goddard, J. Goldstone, C. Rebbi, C. B. Thorn, *Quantum dynamics of a massless relativistic
  string*, Nucl. Phys. B **56**, 109 (1973), doi 10.1016/0550-3213(73)90223-X
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumFieldTheory.StringSpectrum

open PhysicsMath.QuantumFieldTheory.ConformalSymmetry MvPolynomial Finset ComplexConjugate

/-- **A ghost above the critical dimension**: for `D = d + 1 > 26` oscillators there is a
polynomial that satisfies the conditions on physical states and has a negative norm. -/
theorem exists_ghost {d : ℕ} (hd : 26 ≤ d) :
    ∃ (p : Fin (d + 1) → ℂ) (ψ : MvPolynomial (Fin (d + 1) × ℕ) ℂ),
      IsPrimary (oscillatorSum p) 1 ψ ∧
        (oscForm (fun μ : Fin (d + 1) => if μ = 0 then (-1 : ℝ) else 1) ψ ψ).re < 0 := by
  set σ : Fin (d + 1) → ℝ := fun μ => if μ = 0 then -1 else 1 with hσdef
  set p : Fin (d + 1) → ℂ := Pi.single 0 (-(Complex.I * (√2 : ℝ))) with hpdef
  refine ⟨p, ?_⟩
  have hσ : ∀ μ, σ μ * σ μ = 1 := fun μ => by
    simp only [hσdef]
    split_ifs <;> norm_num
  have hp : ∀ μ, conj (p μ) = σ μ * p μ := fun μ => by
    by_cases h : μ = 0
    · rw [h]
      simp [hσdef, hpdef]
    · simp [hσdef, hpdef, h]
  have sq2 : p 0 ^ 2 / 2 = -1 := by
    have : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt zero_le_two
    rw [hpdef, Pi.single_eq_same, neg_sq, mul_pow, Complex.I_sq, this]
    norm_num
  have zero : ∀ μ ∈ univ.erase (0 : Fin (d + 1)), p μ = 0 := fun μ hμ =>
    Pi.single_eq_of_ne (ne_of_mem_erase hμ) _
  -- the time component and the sum of the space components
  let time : VirasoroRep (MvPolynomial (Fin (d + 1) × ℕ) ℂ) ((1 : ℝ) : ℂ) :=
    { L := oscL p 0
      comm := fun m n => by
        rw [Complex.ofReal_one]
        exact (oscillatorRep p 0).comm m n }
  let sumRep := VirasoroRep.sum (univ.erase (0 : Fin (d + 1))) (fun μ => oscillatorRep p μ)
    fun _ _ h => commute_oscL p h
  let space : VirasoroRep (MvPolynomial (Fin (d + 1) × ℕ) ℂ) ((d : ℝ) : ℂ) :=
    { L := sumRep.L
      comm := fun m n => by
        have e : ∑ _μ ∈ univ.erase (0 : Fin (d + 1)), (1 : ℂ) = ((d : ℝ) : ℂ) := by simp
        rw [← e]
        exact sumRep.comm m n }
  have space_apply : ∀ (n : ℤ) f, space.L n f = ∑ μ ∈ univ.erase 0, oscL p μ n f :=
    fun n f => LinearMap.sum_apply _ _ _
  have commute : ∀ m n, Commute (time.L m) (space.L n) := fun m n =>
    Commute.sum_right _ _ _ fun μ hμ => commute_oscL p (ne_of_mem_erase hμ).symm m n
  have timeAdj : IsAdjointPair time (oscForm σ) := fun n f g =>
    isAdjointPair_oscillatorRep σ p hσ hp 0 n f g
  have spaceAdj : IsAdjointPair space (oscForm σ) := fun n f g => by
    rw [space_apply, space_apply, map_sum, LinearMap.sum_apply, map_sum]
    exact sum_congr rfl fun μ _ => isAdjointPair_oscillatorRep σ p hσ hp μ n f g
  have hχ' : IsPrimary time (-1) (1 : MvPolynomial (Fin (d + 1) × ℕ) ℂ) :=
    ⟨sq2 ▸ oscL_one_zero p 0, fun _ hn => oscL_one_pos p 0 hn⟩
  have hχ'' : IsPrimary space 0 (1 : MvPolynomial (Fin (d + 1) × ℕ) ℂ) := by
    refine ⟨?_, fun n hn => ?_⟩
    · rw [space_apply, zero_smul]
      refine sum_eq_zero fun μ hμ => ?_
      rw [oscL_one_zero, zero μ hμ, zero_pow two_ne_zero, zero_div, zero_smul]
    · rw [space_apply]
      exact sum_eq_zero fun μ _ => oscL_one_pos p μ hn
  have h1 : space.L (-1) (1 : MvPolynomial (Fin (d + 1) × ℕ) ℂ) = 0 := by
    rw [space_apply]
    refine sum_eq_zero fun μ hμ => ?_
    rw [oscL_neg_one_one, zero μ hμ, zero_smul]
  have d26 : (26 : ℝ) ≤ d := by exact_mod_cast hd
  have hcr : (1 : ℝ) + d ≠ 26 := fun h => by linarith
  have hc : ((1 : ℝ) : ℂ) + ((d : ℝ) : ℂ) ≠ 26 := by exact_mod_cast hcr
  have phys := isPrimary_ghostState (h := commute) hχ' hχ'' h1 hc
  have norm := norm_ghostState (h := commute) hχ' hχ'' h1 hcr timeAdj spaceAdj
    (oscForm_isSymm σ)
  refine ⟨ghostState time space commute 1, ⟨?_, fun n hn => ?_⟩, ?_⟩
  · have all : (oscillatorSum p).L 0 = (time.add space commute).L 0 := by
      change ∑ μ, oscL p μ 0 = oscL p 0 0 + ∑ μ ∈ univ.erase 0, oscL p μ 0
      exact (add_sum_erase _ (fun μ => oscL p μ 0) (mem_univ 0)).symm
    rw [all]
    exact phys.zero
  · have all : (oscillatorSum p).L n = (time.add space commute).L n := by
      change ∑ μ, oscL p μ n = oscL p 0 n + ∑ μ ∈ univ.erase 0, oscL p μ n
      exact (add_sum_erase _ (fun μ => oscL p μ n) (mem_univ 0)).symm
    rw [all]
    exact phys.pos n hn
  · rw [norm, oscForm_one_one, mul_one, Complex.ofReal_re]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by norm_num))
      (by linarith)

end PhysicsMath.QuantumFieldTheory.StringSpectrum
