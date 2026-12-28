module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.CorrelationDecay
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.CriticalUpper

/-!
# The critical point of the two-dimensional Ising model

On the square lattice the spontaneous magnetization sets in at Onsager's critical coupling,

`β_c(2) = K_c = ½ log (1 + √2)`,

with `β` in units of the coupling: for a coupling `J > 0` the critical temperature is
`T_c = 2J / log (1 + √2)`. So the point where the free energy is singular and the point where the
phase transition occurs in the sense of the magnetization are the same.

The two inequalities have separate proofs. `β_c ≤ K_c` (`CriticalUpper`): below `β_c` the specific
heat is bounded, at `K_c` it diverges. `K_c ≤ β_c` (`CorrelationDecay`): below `K_c` the two-point
function decays exponentially, so that `φ_K(S) < 1` for a large box `S`.

What happens at `K_c` itself is not proved here: that the spontaneous magnetization vanishes there
is known (C. N. Yang's formula), but not formalized.

## Physical assumptions
The nearest-neighbour ferromagnetic Ising model; its Gibbs state is the canonical distribution,
which follows from the principle of maximum entropy.

## Main definitions
- `isingCriticalTemperature`: `T_c = 2J / log (1 + √2)`

## Main results
- `criticalInverseTemperature_two`: `β_c(2) = ½ log (1 + √2)`
- `spontaneousMagnetization_two_eq_zero`, `spontaneousMagnetization_two_pos`: no magnetization
  below this coupling, magnetization above it
- `spontaneousMagnetization_two_eq_zero_of_temperature`,
  `spontaneousMagnetization_two_pos_of_temperature`: the same in terms of the temperature
- `criticalInverseTemperature_three_le`: `β_c(3) ≤ ½ log (1 + √2)`, and
  `criticalInverseTemperature_three_mem`: `0.182 ≤ β_c(3) ≤ 0.441`

## Not covered
The value of the spontaneous magnetization and its vanishing at `K_c`, the critical exponents,
unequal couplings.

## References
- H. A. Kramers, G. H. Wannier, Phys. Rev. **60**, 252 (1941)
- L. Onsager, Phys. Rev. **65**, 117 (1944)
- C. N. Yang, Phys. Rev. **85**, 808 (1952)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Filter Finset Real
open scoped Topology

variable {K J T : ℝ}

/-- Below the critical coupling the dual coupling is larger than the coupling. -/
theorem lt_dualCoupling_of_lt_isingCriticalCoupling (hK : 0 < K) (h : K < isingCriticalCoupling) :
    K < dualCoupling K := by
  have h1 : sinh (2 * K) < 1 := by
    rw [← sinh_two_mul_isingCriticalCoupling, sinh_lt_sinh]
    linarith
  have h2 : isingCriticalCoupling < dualCoupling K := by
    have h3 : 1 < sinh (2 * dualCoupling K) := by
      rw [sinh_two_dualCoupling hK]
      exact (one_lt_inv₀ (sinh_pos_iff.mpr (by positivity))).mpr h1
    rw [← sinh_two_mul_isingCriticalCoupling, sinh_lt_sinh] at h3
    linarith
  exact h.trans h2

/-- The exponential decay of the two-point function gives `φ_K(S) < 1` for a large box `S`. -/
private theorem exists_phi_box_lt_one (hK : 0 < K) (h : K < isingCriticalCoupling) :
    ∃ L, phi K (box 2 L) < 1 := by
  set c := 2 * (dualCoupling K - K) with hc
  have hc0 : 0 < c := by
    have := lt_dualCoupling_of_lt_isingCriticalCoupling hK h
    linarith
  -- a boundary bond is at a distance `L + 1`, and there are only of order `L²` of them
  have hbound : ∀ L : ℕ, phi K (box 2 (L + 1))
      ≤ 36 * (((L + 1 : ℕ) : ℝ) ^ (2 : ℝ) * exp (-c * (L + 1 : ℕ))) := by
    intro L
    have hterm : ∀ b ∈ boundaryBonds (box 2 (L + 1)),
        tanh K * twoPoint (box 2 (L + 1)) K 0 (insideEnd (box 2 (L + 1)) b)
          ≤ exp (-c * (L + 1 : ℕ)) := by
      intro b hb
      have hmem := (mem_sdiff.mp (insideEnd_box_mem hb)).2
      set x := insideEnd (box 2 (L + 1)) b
      have hnorm : ((L + 1 : ℕ) : ℝ) ≤ ‖x - 0‖ := by
        rw [mem_box, not_forall] at hmem
        obtain ⟨i, hi⟩ := hmem
        have hi' : ((L + 1 : ℕ) : ℤ) ≤ |x i| := by
          push_cast
          omega
        rw [sub_zero]
        refine le_trans ?_ (norm_le_pi_norm x i)
        rw [Int.norm_eq_abs]
        exact_mod_cast hi'
      refine (mul_le_of_le_one_left (twoPoint_nonneg hK.le _ _ _) (tanh_lt_one K).le).trans ?_
      refine (twoPoint_le_exp_dualCoupling hK _ _ _).trans (exp_le_exp.mpr ?_)
      rw [← hc, neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left hnorm hc0.le
    have hcard : (boundaryBonds (box 2 (L + 1))).card ≤ 36 * (L + 1) ^ 2 := by
      refine (card_filter_le _ _).trans ((card_bonds_le _).trans ?_)
      rw [card_box_two]
      have h := Nat.pow_le_pow_left (show 2 * (L + 1) + 1 ≤ 3 * (L + 1) by omega) 2
      rw [mul_pow] at h
      omega
    refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul, rpow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (exp_pos _).le
  have hlim : Tendsto (fun L : ℕ => 36 * (((L + 1 : ℕ) : ℝ) ^ (2 : ℝ) * exp (-c * (L + 1 : ℕ))))
      atTop (𝓝 (36 * 0)) :=
    (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc0).comp
      tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)).const_mul 36
  rw [mul_zero] at hlim
  obtain ⟨L, hL⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  exact ⟨L + 1, (hbound L).trans_lt hL⟩

/-- **No spontaneous magnetization below Onsager's critical coupling.** -/
theorem spontaneousMagnetization_two_eq_zero (hK : 0 ≤ K) (h : K < isingCriticalCoupling) :
    spontaneousMagnetization 2 K = 0 := by
  rcases hK.eq_or_lt with rfl | hK
  · exact spontaneousMagnetization_at_zero 2
  obtain ⟨L, hL⟩ := exists_phi_box_lt_one hK h
  exact spontaneousMagnetization_eq_zero_of_phi_lt_one hK.le
    (mem_box.mpr fun _ => by simp) hL

/-- **The critical inverse temperature of the square lattice is Onsager's critical coupling**:
`β_c(2) = ½ log (1 + √2)`. -/
theorem criticalInverseTemperature_two :
    criticalInverseTemperature 2 = isingCriticalCoupling := by
  refine le_antisymm criticalInverseTemperature_two_le (le_of_not_gt fun h => ?_)
  obtain ⟨K, h1, h2⟩ := exists_between h
  have hK : 0 ≤ K := (criticalInverseTemperature_pos le_rfl).le.trans h1.le
  exact (spontaneousMagnetization_pos_of_critical_lt le_rfl h1).ne'
    (spontaneousMagnetization_two_eq_zero hK h2)

/-- **Spontaneous magnetization above Onsager's critical coupling.** -/
theorem spontaneousMagnetization_two_pos (h : isingCriticalCoupling < K) :
    0 < spontaneousMagnetization 2 K :=
  spontaneousMagnetization_pos_of_critical_lt le_rfl (criticalInverseTemperature_two ▸ h)

/-- The **critical temperature** `T_c = 2J / log (1 + √2)` of the square lattice with the coupling
`J`, in units of the Boltzmann constant. -/
noncomputable def isingCriticalTemperature (J : ℝ) : ℝ := 2 * J / log (1 + √2)

theorem isingCriticalTemperature_eq (J : ℝ) :
    isingCriticalTemperature J = J / isingCriticalCoupling := by
  rw [isingCriticalTemperature, isingCriticalCoupling, div_div_eq_mul_div, mul_comm]

theorem isingCriticalTemperature_pos (hJ : 0 < J) : 0 < isingCriticalTemperature J := by
  rw [isingCriticalTemperature_eq]
  exact div_pos hJ isingCriticalCoupling_pos

/-- **No spontaneous magnetization above the critical temperature** `2J / log (1 + √2)`. -/
theorem spontaneousMagnetization_two_eq_zero_of_temperature (hJ : 0 < J)
    (h : isingCriticalTemperature J < T) : spontaneousMagnetization 2 (J / T) = 0 := by
  have hT : 0 < T := (isingCriticalTemperature_pos hJ).trans h
  refine spontaneousMagnetization_two_eq_zero (div_pos hJ hT).le ?_
  rw [isingCriticalTemperature_eq, div_lt_iff₀ isingCriticalCoupling_pos] at h
  rwa [div_lt_iff₀ hT, mul_comm]

/-- **Spontaneous magnetization below the critical temperature** `2J / log (1 + √2)`. -/
theorem spontaneousMagnetization_two_pos_of_temperature (hT : 0 < T)
    (h : T < isingCriticalTemperature J) : 0 < spontaneousMagnetization 2 (J / T) := by
  refine spontaneousMagnetization_two_pos ?_
  rw [isingCriticalTemperature_eq, lt_div_iff₀ isingCriticalCoupling_pos] at h
  rwa [lt_div_iff₀ hT, mul_comm]

/-- **In three dimensions the transition is at or below Onsager's coupling.** -/
theorem criticalInverseTemperature_three_le :
    criticalInverseTemperature 3 ≤ isingCriticalCoupling :=
  criticalInverseTemperature_two ▸ criticalInverseTemperature_succ_le le_rfl

theorem isingCriticalCoupling_le : isingCriticalCoupling ≤ 0.441 := by
  have hsqrt : √2 ≤ 1.41422 := by
    rw [sqrt_le_left (by norm_num)]
    norm_num
  have hexp : 1 + √2 ≤ exp 0.882 := by
    have h := sum_le_exp_of_nonneg (x := 0.882) (by norm_num) 9
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
    norm_num at h ⊢
    linarith
  have h := log_le_log (by positivity) hexp
  rw [log_exp] at h
  rw [isingCriticalCoupling]
  norm_num at h ⊢
  linarith

/-- Numerical bounds in three dimensions: `0.182 ≤ β_c(3) ≤ 0.441`. -/
theorem criticalInverseTemperature_three_mem :
    0.182 ≤ criticalInverseTemperature 3 ∧ criticalInverseTemperature 3 ≤ 0.441 :=
  ⟨criticalInverseTemperature_three_ge,
    criticalInverseTemperature_three_le.trans isingCriticalCoupling_le⟩

end PhysicsMath.StatisticalMechanics.IsingModel
