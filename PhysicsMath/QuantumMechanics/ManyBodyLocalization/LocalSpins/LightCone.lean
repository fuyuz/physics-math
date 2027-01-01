module

public import PhysicsMath.QuantumMechanics.ManyBody.LiebRobinson
public import PhysicsMath.QuantumMechanics.ManyBody.SpectralGap.CorrelationBound
public import PhysicsMath.QuantumMechanics.ManyBodyLocalization.LocalSpins.Basic

/-!
# The logarithmic light cone

For conserved local spins, `H = ∑_Z J_Z σᶻ_Z`, and observables `A` of the sites `X` and `B` of the
sites `Y`, disjoint from `X`,

`‖[τ_t A, B]‖ ≤ 4 |t| ‖A‖ ‖B‖ ∑ {|J_Z| : Z ∩ X ≠ ∅, Z ∩ Y ≠ ∅}`.

Only the couplings that join `X` and `Y` transmit a signal. If their sum decays exponentially with
the distance `r`, `≤ J e^{-r/ξ}`, a signal of a given size needs a time proportional to
`e^{r/ξ}/J`: the light cone grows with the logarithm of the time, and the time is exponentially
longer than the bound of Lieb and Robinson (`ManyBody/LiebRobinson.lean`) requires.

## Physical assumptions
As in `Basic.lean`: no new postulate, the couplings `J_Z` are inputs, `ħ = 1`.

## Not covered
Interacting Hamiltonians that are not given in the form of conserved local spins (see
`Basic.lean` and `ManyBodyLocalization/Dressed.lean`).

## Main results
- `norm_commutator_localSpins_le`: the bound above
- `le_time_of_le_norm_commutator`: the time that a signal needs

## References
- D. A. Huse, R. Nandkishore, V. Oganesyan, Phys. Rev. B **90**, 174202 (2014)
- M. Serbyn, Z. Papić, D. A. Abanin, Phys. Rev. Lett. **111**, 127201 (2013)
-/

@[expose] public section

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace PhysicsMath.QuantumMechanics.ManyBodyLocalization

open ManyBody ManyBody.Examples Mathematics

variable {N : ℕ}

/-- `σ_Z` depends on the values of the configuration on `Z` only. -/
theorem zValue_congr {Z : Finset (Site N)} {σ τ : Config (Spins N)} (h : ∀ i ∈ Z, σ i = τ i) :
    zValue Z σ = zValue Z τ :=
  prod_congr rfl fun i hi => by rw [h i hi]

/-- The Hamiltonian of conserved local spins has at most the norm `∑_Z |J_Z|`. -/
theorem norm_hamiltonian_localSpins_le (J : Finset (Site N) → ℝ) :
    ‖((localSpins J).hamiltonian : Op (Spins N))‖ ≤ ∑ Z, |J Z| := by
  change ‖∑ Z, (localSpins J).term Z‖ ≤ _
  refine (norm_sum_le _ _).trans (sum_le_sum fun Z _ => ?_)
  change ‖(J Z : ℂ) • zString Z‖ ≤ |J Z|
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_zString_le Z)

/-- **The logarithmic light cone**: only the couplings that join the supports of `A` and `B`
contribute to `[τ_t A, B]`. -/
theorem norm_commutator_localSpins_le (J : Finset (Site N) → ℝ) {X Y : Finset (Site N)}
    (hXY : Disjoint X Y) {A B : Op (Spins N)} (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B)
    (t : ℝ) :
    ‖heisenberg (localSpins J).hamiltonian t A * B
        - B * heisenberg (localSpins J).hamiltonian t A‖
      ≤ 4 * |t| * ‖A‖ * ‖B‖ * ∑ Z with ¬Disjoint Z X ∧ ¬Disjoint Z Y, |J Z| := by
  -- the terms that meet `X` but not `Y`, and those that meet both
  set J₁ : Finset (Site N) → ℝ := fun Z => if ¬Disjoint Z X ∧ Disjoint Z Y then J Z else 0
    with hJ₁
  set J₂ : Finset (Site N) → ℝ := fun Z => if ¬Disjoint Z X ∧ ¬Disjoint Z Y then J Z else 0
    with hJ₂
  set A₁ := heisenberg (localSpins J₁).hamiltonian t A with hA₁
  -- the terms that avoid `X` do not move `A`
  have hsplit : heisenberg (localSpins J).hamiltonian t A
      = heisenberg (localSpins J₂).hamiltonian t A₁ := by
    ext σ τ
    rw [hA₁]
    simp only [heisenberg_localSpins_apply, ← mul_assoc]
    by_cases h : A σ τ = 0
    · rw [h, mul_zero, mul_zero]
    have hoff : ∀ i ∉ X, σ i = τ i := by
      obtain ⟨a, rfl⟩ := hA
      rw [onSites_apply] at h
      by_contra hc
      exact h (ite_eq_right hc)
    rw [oscillation_mul_oscillation]
    congr 2
    simp only [energy, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun Z _ => ?_
    by_cases hX : Disjoint Z X
    · have hz : zValue Z σ = zValue Z τ :=
        zValue_congr fun i hi => hoff i (disjoint_left.1 hX hi)
      simp [hJ₁, hJ₂, hX, hz]
    · by_cases hY : Disjoint Z Y <;> simp [hJ₁, hJ₂, hX, hY]
  -- `B` commutes with the evolution by the terms that avoid `Y`
  have hcomm : Commute A₁ B := by
    have hBH : Commute B ((localSpins J₁).hamiltonian : Op (Spins N)) := by
      change Commute B (∑ Z, (localSpins J₁).term Z)
      refine Commute.sum_right _ _ _ fun Z _ => ?_
      change Commute B ((J₁ Z : ℂ) • zString Z)
      by_cases hZ : Disjoint Z Y
      · exact (hB.commute (isSupportedOn_zString Z) hZ.symm).smul_right _
      · have : J₁ Z = 0 := ite_eq_right fun h => hZ h.2
        rw [this, Complex.ofReal_zero, zero_smul]
        exact .zero_right _
    have hBU : ∀ s, Commute B (propagator (localSpins J₁).hamiltonian s : Op (Spins N)) :=
      fun s => by
        rw [coe_propagator]
        exact ((hBH.smul_right Complex.I).smul_right s).exp_right
    have h := ((hBU t).mul_right (hB.commute hA hXY.symm)).mul_right (hBU (-t))
    rw [← star_propagator, ← heisenberg_apply] at h
    exact h.symm
  have hmove : ‖heisenberg (localSpins J₂).hamiltonian t A₁ - A₁‖
      ≤ 2 * (∑ Z with ¬Disjoint Z X ∧ ¬Disjoint Z Y, |J Z|) * ‖A‖ * |t| := by
    refine (norm_heisenberg_sub_le _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    refine (norm_commutator_le _ _).trans ?_
    rw [hA₁, norm_heisenberg]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (norm_nonneg _)
    refine (norm_hamiltonian_localSpins_le J₂).trans_eq ?_
    rw [sum_filter]
    exact sum_congr rfl fun Z _ => by simp only [hJ₂]; split_ifs <;> simp
  have h : heisenberg (localSpins J₂).hamiltonian t A₁ * B
        - B * heisenberg (localSpins J₂).hamiltonian t A₁
      = (heisenberg (localSpins J₂).hamiltonian t A₁ - A₁) * B
        - B * (heisenberg (localSpins J₂).hamiltonian t A₁ - A₁) := by
    rw [sub_mul, mul_sub, hcomm.eq]
    abel
  rw [hsplit, h]
  refine (norm_commutator_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmove zero_le_two)
    (norm_nonneg _)).trans_eq ?_
  ring

/-- **A signal needs an exponentially long time**: if the couplings that join the supports of `A`
and `B` have a sum of at most `J₀ e^{-r/ξ}`, and the signal `‖[τ_t A, B]‖` has reached the size
`ε ‖A‖ ‖B‖`, then `ε e^{r/ξ} ≤ 4 J₀ |t|`. -/
theorem le_time_of_le_norm_commutator (J : Finset (Site N) → ℝ) {X Y : Finset (Site N)}
    (hXY : Disjoint X Y) {A B : Op (Spins N)} (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) {J₀ ξ r ε t : ℝ}
    (hJ : ∑ Z with ¬Disjoint Z X ∧ ¬Disjoint Z Y, |J Z| ≤ J₀ * Real.exp (-r / ξ))
    (hsignal : ε * ‖A‖ * ‖B‖ ≤ ‖heisenberg (localSpins J).hamiltonian t A * B
        - B * heisenberg (localSpins J).hamiltonian t A‖) :
    ε * Real.exp (r / ξ) ≤ 4 * J₀ * |t| := by
  have hAB : 0 < ‖A‖ * ‖B‖ := mul_pos (norm_pos_iff.2 hA0) (norm_pos_iff.2 hB0)
  have h : ε * (‖A‖ * ‖B‖) ≤ 4 * |t| * (J₀ * Real.exp (-r / ξ)) * (‖A‖ * ‖B‖) := by
    rw [← mul_assoc]
    refine (hsignal.trans (norm_commutator_localSpins_le J hXY hA hB t)).trans ?_
    refine (mul_le_mul_of_nonneg_left hJ (by positivity)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right h hAB)
    (Real.exp_nonneg (r / ξ))).trans_eq ?_
  have he : Real.exp (-r / ξ) * Real.exp (r / ξ) = 1 := by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  linear_combination 4 * J₀ * |t| * he

end PhysicsMath.QuantumMechanics.ManyBodyLocalization
