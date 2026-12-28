module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import PhysicsMath.QuantumMechanics.Entropy.Relative
public import PhysicsMath.QuantumMechanics.MixedStates.Purity
public import PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Spectrum

/-!
# The equilibrium state of an isolated system

The state `ρ t` of an isolated system does not converge (see `Recurrence`), but its time average
does: `⟨ρ t⟩_T → ω = ∑_E P_E ρ P_E`. The state `ω` is stationary and has the same expectation
values as `ρ` for every conserved quantity. Among all states with these values it has the largest
entropy.

## Physical assumptions
The von Neumann equation with a time-independent Hamiltonian.

## Main definitions
- `dephase Ham X`: `∑_E P_E X P_E`
- `equilibriumState Ham ρ`: the density operator `ω`
- `population Ham ρ E`: the probability `p_E = Tr (ρ P_E)` of the energy `E`
- `effectiveDim Ham ρ`: `d_eff = 1 / ∑_E p_E²`

## Main results
- `tendsto_timeAverage_evolve`: the time average of `ρ t` tends to `ω`
- `commute_equilibriumState`, `evolve_equilibriumState`: `ω` is stationary
- `tr_equilibriumState_mul`: `Tr (ω Q) = Tr (ρ Q)` for conserved `Q`
- `purity_equilibriumState_le`: `Tr ω² ≤ Tr ρ²`
- `vonNeumannEntropy_le_equilibriumState`: `ω` has the largest entropy
- `purity_equilibriumState_le_sum_sq`, `purity_equilibriumState_of_injective`,
  `purity_equilibriumState_ofState`: `Tr ω² ≤ ∑_E p_E² = 1/d_eff`, with equality for energies
  without degeneracy and for pure states

## The effective dimension
`d_eff` is defined by the populations of the energies, as by Short and Farrelly. It equals
`1 / Tr ω²` for pure states and for energies without degeneracy, but not in general, and the bounds
of `Equilibration` are **false** with `Tr ω²` for mixed states and degenerate energies (see
`Examples/DegenerateEnergies`).

## Not covered
How long it takes until the time average is close to `ω`; systems of infinite size.

## References
- P. Reimann, *Foundation of statistical mechanics under experimentally realistic conditions*,
  Phys. Rev. Lett. **101**, 190403 (2008)
- N. Linden, S. Popescu, A. J. Short, A. Winter, *Quantum mechanical evolution towards thermal
  equilibrium*, Phys. Rev. E **79**, 061103 (2009)
- A. J. Short, T. C. Farrelly, *Quantum equilibration in finite time*, New J. Phys. **14**, 013063
  (2012)
-/

@[expose] public section

open Filter InnerProductSpace
open scoped InnerProductSpace Topology ComplexOrder

namespace PhysicsMath.StatisticalMechanics.ClosedQuantumSystems

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.MixedStates.DensityOperator
open PhysicsMath.QuantumMechanics.Entropy
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics
open PhysicsMath.QuantumMechanics.Entropy (energyBasis apply_energyBasis)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (ħ : ℝ) (Ham : Observable H)

/-- The part of `X` that is diagonal in the energy: `∑_E P_E X P_E`. -/
noncomputable def dephase (X : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ E ∈ energies Ham, eigenProj Ham E * X * eigenProj Ham E

/-- `Tr (X̄ Y) = Tr (X Ȳ)` for the diagonal parts. -/
theorem tr_dephase_mul (X Y : H →L[ℂ] H) :
    tr (dephase Ham X * Y) = tr (X * dephase Ham Y) := by
  simp only [dephase, Finset.sum_mul, Finset.mul_sum, tr_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [mul_assoc, mul_assoc, tr_mul_comm]
  simp only [mul_assoc]

/-- A conserved quantity is its own diagonal part. -/
theorem dephase_of_commute {Q : H →L[ℂ] H} (hQ : Commute Q (Ham : H →L[ℂ] H)) :
    dephase Ham Q = Q := by
  have h : ∀ E, eigenProj Ham E * Q * eigenProj Ham E = Q * eigenProj Ham E := fun E => by
    rw [← (commute_eigenProj Ham hQ E).eq, mul_assoc, eigenProj_mul_self]
  simp only [dephase, h, ← Finset.mul_sum, sum_eigenProj, mul_one]

/-- The diagonal part is conserved. -/
theorem commute_dephase (X : H →L[ℂ] H) : Commute (dephase Ham X) (Ham : H →L[ℂ] H) := by
  refine Commute.sum_left _ _ _ fun E _ => ?_
  have h1 := ham_mul_eigenProj Ham E
  have h2 : eigenProj Ham E * (Ham : H →L[ℂ] H) = (E : ℂ) • eigenProj Ham E := by
    have h := congrArg star h1
    rwa [star_mul, star_smul, selfAdjoint.star_val_eq, (isSelfAdjoint_eigenProj Ham E).star_eq,
      Complex.star_def, Complex.conj_ofReal] at h
  rw [commute_iff_eq, mul_assoc, h2, ← mul_assoc (Ham : H →L[ℂ] H), ← mul_assoc
    (Ham : H →L[ℂ] H), h1]
  simp only [mul_smul_comm, smul_mul_assoc]

/-- The **equilibrium state** `ω = ∑_E P_E ρ P_E`. -/
noncomputable def equilibriumState (ρ : DensityOperator H) : DensityOperator H where
  op := dephase Ham ρ.op
  isPositive := ContinuousLinearMap.isPositive_sum _ fun E _ => by
    have h := ρ.isPositive.conj_adjoint (eigenProj Ham E)
    rw [adjoint_eigenProj] at h
    exact h
  tr_op := by
    have h := tr_dephase_mul Ham ρ.op 1
    rw [mul_one, dephase_of_commute Ham (Commute.one_left _), mul_one] at h
    rw [h, ρ.tr_op]

/-- **The time average of the state tends to the equilibrium state.** -/
theorem tendsto_timeAverage_evolve (hħ : ħ ≠ 0) (ρ : DensityOperator H) :
    Tendsto (timeAverage (evolve ħ (fun _ => Ham) ρ.op)) atTop
      (𝓝 (equilibriumState Ham ρ).op) := by
  have h := tendsto_timeAverage_sum (energies Ham ×ˢ energies Ham) (gapFreq ħ)
    (fun p => eigenProj Ham p.1 * ρ.op * eigenProj Ham p.2)
  rw [← funext fun t => evolve_eq_sum ħ Ham ρ.op t] at h
  have hdiag : ∑ p ∈ energies Ham ×ˢ energies Ham with gapFreq ħ p = 0,
      eigenProj Ham p.1 * ρ.op * eigenProj Ham p.2 = (equilibriumState Ham ρ).op := by
    have h0 : ∀ p : ℝ × ℝ, gapFreq ħ p = 0 ↔ p.1 = p.2 := fun p => by
      rw [gapFreq, div_eq_zero_iff, or_iff_left hħ, sub_eq_zero, eq_comm]
    simp only [h0]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [Finset.sum_ite_eq, ite_eq_left hE]
  rwa [hdiag] at h

/-- `ω` commutes with the Hamiltonian. -/
theorem commute_equilibriumState (ρ : DensityOperator H) :
    Commute (equilibriumState Ham ρ).op (Ham : H →L[ℂ] H) :=
  commute_dephase Ham ρ.op

/-- **`ω` is stationary.** -/
theorem evolve_equilibriumState (ρ : DensityOperator H) (t : ℝ) :
    evolve ħ (fun _ => Ham) (equilibriumState Ham ρ).op t = (equilibriumState Ham ρ).op := by
  have h : Commute (propagator ħ (fun _ => Ham) t) (equilibriumState Ham ρ).op := by
    rw [propagator_const]
    exact Commute.sum_left _ _ _ fun E _ =>
      ((commute_eigenProj Ham (commute_equilibriumState Ham ρ) E).symm).smul_left _
  rw [evolve, h.eq, mul_assoc,
    propagator_mul_star_self (ħ := ħ) (Ham := fun _ => Ham) continuous_const, mul_one]

/-- **`ω` has the expectation values of `ρ` for all conserved quantities.** -/
theorem tr_equilibriumState_mul (ρ : DensityOperator H) {Q : H →L[ℂ] H}
    (hQ : Commute Q (Ham : H →L[ℂ] H)) :
    tr ((equilibriumState Ham ρ).op * Q) = tr (ρ.op * Q) := by
  change tr (dephase Ham ρ.op * Q) = tr (ρ.op * Q)
  rw [tr_dephase_mul, dephase_of_commute Ham hQ]

/-! ### Populations and the effective dimension -/

/-- The probability `p_E = Tr (ρ P_E)` of the energy `E`. -/
noncomputable def population (ρ : DensityOperator H) (E : ℝ) : ℝ :=
  ρ.expectation (eigenProj Ham E)

theorem tr_mul_eigenProj (ρ : DensityOperator H) (E : ℝ) :
    tr (ρ.op * eigenProj Ham E) = population Ham ρ E :=
  ρ.tr_mul_observable ⟨_, isSelfAdjoint_eigenProj Ham E⟩

theorem sum_population (ρ : DensityOperator H) : ∑ E ∈ energies Ham, population Ham ρ E = 1 := by
  simp only [population]
  rw [← expectation_sum, sum_eigenProj, expectation_one]

theorem population_nonneg (ρ : DensityOperator H) (E : ℝ) : 0 ≤ population Ham ρ E := by
  refine ρ.expectation_nonneg ?_
  have h : eigenProj Ham E = star (eigenProj Ham E) * eigenProj Ham E := by
    rw [(isSelfAdjoint_eigenProj Ham E).star_eq, eigenProj_mul_self]
  rw [h]
  exact star_mul_self_nonneg _

/-- The **effective dimension** `d_eff = 1 / ∑_E p_E²`: roughly the number of energies that take
part in the state. -/
noncomputable def effectiveDim (ρ : DensityOperator H) : ℝ :=
  (∑ E ∈ energies Ham, population Ham ρ E ^ 2)⁻¹

theorem sum_sq_population_pos (ρ : DensityOperator H) :
    0 < ∑ E ∈ energies Ham, population Ham ρ E ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun E _ => sq_nonneg _) fun h => ?_
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun E _ => sq_nonneg _).mp h.symm
  have h1 := sum_population Ham ρ
  rw [Finset.sum_eq_zero fun E hE => pow_eq_zero_iff two_ne_zero |>.mp (h0 E hE)] at h1
  exact zero_ne_one h1

theorem effectiveDim_pos (ρ : DensityOperator H) : 0 < effectiveDim Ham ρ :=
  inv_pos.mpr (sum_sq_population_pos Ham ρ)

/-! ### The purity of the equilibrium state -/

/-- The trace of `X† X` is not negative. -/
theorem re_tr_star_mul_self_nonneg (X : H →L[ℂ] H) : 0 ≤ (tr (star X * X)).re := by
  rw [tr_eq_sum_inner (stdOrthonormalBasis ℂ H), Complex.re_sum]
  refine Finset.sum_nonneg fun n _ => ?_
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_nonneg (𝕜 := ℂ)

/-- `Tr ω² = ∑_E Tr (ρ_E²)` with the blocks `ρ_E = P_E ρ P_E`. -/
theorem tr_equilibriumState_sq (ρ : DensityOperator H) :
    tr ((equilibriumState Ham ρ).op * (equilibriumState Ham ρ).op)
      = ∑ E ∈ energies Ham, tr (eigenProj Ham E * ρ.op * eigenProj Ham E
          * (eigenProj Ham E * ρ.op * eigenProj Ham E)) := by
  change tr (dephase Ham ρ.op * dephase Ham ρ.op) = _
  have h : ∀ E F, eigenProj Ham E * ρ.op * eigenProj Ham E
      * (eigenProj Ham F * ρ.op * eigenProj Ham F)
      = if E = F then eigenProj Ham E * ρ.op * eigenProj Ham E
          * (eigenProj Ham E * ρ.op * eigenProj Ham E) else 0 := fun E F => by
    split_ifs with hEF
    · rw [hEF]
    · have h0 : eigenProj Ham E * eigenProj Ham F = 0 := by
        rw [eigenProj_mul_eigenProj, ite_eq_right hEF]
      simp only [mul_assoc]
      rw [← mul_assoc (eigenProj Ham E) (eigenProj Ham F), h0, zero_mul, mul_zero, mul_zero]
  rw [dephase, Finset.sum_mul, tr_sum]
  refine Finset.sum_congr rfl fun E hE => ?_
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun F _ => h E F, Finset.sum_ite_eq, ite_eq_left hE]

/-- **`Tr ω² ≤ Tr ρ²`**: the time average is not purer than the state. -/
theorem purity_equilibriumState_le (ρ : DensityOperator H) :
    (equilibriumState Ham ρ).purity ≤ ρ.purity := by
  set P := eigenProj Ham with hP
  set c : ℝ → ℝ → ℝ := fun E F => (tr (P E * ρ.op * P F * ρ.op)).re with hc
  have hρ : star ρ.op = ρ.op := ρ.isPositive.isSelfAdjoint.star_eq
  have hPs : ∀ E, star (P E) = P E := fun E => (isSelfAdjoint_eigenProj Ham E).star_eq
  have hPP : ∀ E, P E * P E = P E := eigenProj_mul_self Ham
  have hdiag : ∀ E, tr (P E * ρ.op * P E * (P E * ρ.op * P E))
      = tr (P E * ρ.op * P E * ρ.op) := fun E => by
    have h1 : P E * ρ.op * P E * (P E * ρ.op * P E) = P E * ρ.op * P E * ρ.op * P E := by
      simp only [mul_assoc]
      rw [← mul_assoc (P E) (P E), hPP]
    have h2 : P E * (P E * ρ.op * P E * ρ.op) = P E * ρ.op * P E * ρ.op := by
      simp only [← mul_assoc, hPP]
    rw [h1, tr_mul_comm, h2]
  have hnn : ∀ E F, 0 ≤ c E F := fun E F => by
    have h := re_tr_star_mul_self_nonneg (P E * ρ.op * P F)
    have h1 : star (P E * ρ.op * P F) * (P E * ρ.op * P F) = P F * ρ.op * P E * ρ.op * P F := by
      simp only [star_mul, hPs, hρ, mul_assoc]
      rw [← mul_assoc (P E) (P E), hPP]
    have h2 : tr (P F * ρ.op * P E * ρ.op * P F) = tr (P E * ρ.op * P F * ρ.op) := by
      have e1 : P F * (P F * ρ.op * P E * ρ.op) = P F * ρ.op * P E * ρ.op := by
        simp only [← mul_assoc, hPP]
      have e2 : P F * ρ.op * P E * ρ.op = (P F * ρ.op) * (P E * ρ.op) := by
        simp only [mul_assoc]
      rw [tr_mul_comm, e1, e2, tr_mul_comm]
      simp only [mul_assoc]
    rwa [h1, h2] at h
  have h1 : (equilibriumState Ham ρ).purity = ∑ E ∈ energies Ham, c E E := by
    rw [purity, tr_equilibriumState_sq, Complex.re_sum]
    exact Finset.sum_congr rfl fun E _ => congrArg Complex.re (hdiag E)
  have h2 : ρ.purity = ∑ E ∈ energies Ham, ∑ F ∈ energies Ham, c E F := by
    have h : ρ.op * ρ.op = ∑ E ∈ energies Ham, ∑ F ∈ energies Ham,
        P E * ρ.op * P F * ρ.op := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, hP, sum_eigenProj, one_mul, mul_one]
    rw [purity, h, tr_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun E _ => by rw [tr_sum, Complex.re_sum]
  rw [h1, h2]
  exact Finset.sum_le_sum fun E hE => Finset.single_le_sum (fun F _ => hnn E F) hE

/-- **`Tr ω² ≤ ∑_E p_E² = 1/d_eff`.** -/
theorem purity_equilibriumState_le_sum_sq (ρ : DensityOperator H) :
    (equilibriumState Ham ρ).purity ≤ ∑ E ∈ energies Ham, population Ham ρ E ^ 2 := by
  rw [purity, tr_equilibriumState_sq, Complex.re_sum]
  refine Finset.sum_le_sum fun E _ => ?_
  set B := eigenProj Ham E * ρ.op * eigenProj Ham E with hB
  have hBpos : (B : H →ₗ[ℂ] H).IsPositive := by
    have h := ρ.isPositive.conj_adjoint (eigenProj Ham E)
    rw [adjoint_eigenProj] at h
    exact h.toLinearMap
  set b := hBpos.isSymmetric.eigenvectorBasis rfl with hb
  set l := hBpos.isSymmetric.eigenvalues rfl with hl
  have hBb : ∀ i, B (b i) = (l i : ℂ) • b i :=
    fun i => hBpos.isSymmetric.apply_eigenvectorBasis rfl i
  have hl0 : ∀ i, 0 ≤ l i := fun i => hBpos.nonneg_eigenvalues rfl i
  have hinner : ∀ i, ⟪b i, b i⟫_ℂ = 1 := fun i => by
    rw [inner_self_eq_norm_sq_to_K, b.norm_eq_one]
    simp
  have htr : tr B = ∑ i, (l i : ℂ) := by
    rw [tr_eq_sum_inner b]
    exact Finset.sum_congr rfl fun i _ => by rw [hBb, inner_smul_right, hinner, mul_one]
  have htr2 : tr (B * B) = ∑ i, ((l i ^ 2 : ℝ) : ℂ) := by
    rw [tr_eq_sum_inner b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, hBb, map_smul, hBb, inner_smul_right, inner_smul_right, hinner,
      mul_one, Complex.ofReal_pow, sq]
  have hp : tr B = population Ham ρ E := by
    rw [hB, ← tr_mul_eigenProj, tr_mul_comm, ← mul_assoc, eigenProj_mul_self, tr_mul_comm]
  have hp' : population Ham ρ E = ∑ i, l i := by
    refine Complex.ofReal_injective ?_
    rw [← hp, htr, Complex.ofReal_sum]
  rw [htr2, ← Complex.ofReal_sum, Complex.ofReal_re, hp']
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hl0 i

/-- If `P_E` has rank one or vanishes, the block `ρ_E` has the purity `p_E²`. -/
theorem tr_block_sq_of_rankOne (ρ : DensityOperator H) (E : ℝ) {v : H} (hv : ‖v‖ = 1)
    (hP : eigenProj Ham E = rankOne ℂ v v) :
    tr (eigenProj Ham E * ρ.op * eigenProj Ham E
        * (eigenProj Ham E * ρ.op * eigenProj Ham E)) = (population Ham ρ E : ℂ) ^ 2 := by
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  have hp : (population Ham ρ E : ℂ) = ⟪v, ρ.op v⟫_ℂ := by
    rw [← tr_mul_eigenProj, hP, tr_mul_rankOne]
  have hB : eigenProj Ham E * ρ.op * eigenProj Ham E
      = (population Ham ρ E : ℂ) • rankOne ℂ v v := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [hP]
    simp only [mul_apply_eq_comp, rankOne_apply, smul_apply, map_smul, hp,
      smul_smul, mul_comm]
  have hsq : rankOne ℂ v v * rankOne ℂ v v = rankOne ℂ v v := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [mul_apply_eq_comp, rankOne_apply, inner_smul_right, hvv, mul_one]
  rw [hB, smul_mul_smul_comm, hsq, tr_smul, tr_rankOne, hvv, mul_one, sq]

/-- For energies without degeneracy `Tr ω² = 1/d_eff`. -/
theorem purity_equilibriumState_of_injective (ρ : DensityOperator H)
    (hinj : Function.Injective (energy Ham)) :
    (equilibriumState Ham ρ).purity = ∑ E ∈ energies Ham, population Ham ρ E ^ 2 := by
  rw [purity, tr_equilibriumState_sq, Complex.re_sum]
  refine Finset.sum_congr rfl fun E hE => ?_
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hE
  have hP : eigenProj Ham (energy Ham n)
      = rankOne ℂ (energyBasis Ham n) (energyBasis Ham n) := by
    have h : Finset.univ.filter (fun m => energy Ham m = energy Ham n) = {n} := by
      ext m
      simp [hinj.eq_iff]
    rw [eigenProj, h, Finset.sum_singleton]
  rw [tr_block_sq_of_rankOne Ham ρ _ ((energyBasis Ham).norm_eq_one n) hP, ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- For a pure state `Tr ω² = 1/d_eff`. -/
theorem purity_equilibriumState_ofState (ψ : State H) :
    (equilibriumState Ham (ofState ψ)).purity
      = ∑ E ∈ energies Ham, population Ham (ofState ψ) E ^ 2 := by
  rw [purity, tr_equilibriumState_sq, Complex.re_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  set w := eigenProj Ham E ψ.vec with hw
  have hB : eigenProj Ham E * (ofState ψ).op * eigenProj Ham E = rankOne ℂ w w := by
    refine ContinuousLinearMap.ext fun x => ?_
    change eigenProj Ham E (rankOne ℂ ψ.vec ψ.vec (eigenProj Ham E x)) = rankOne ℂ w w x
    rw [rankOne_apply, rankOne_apply, map_smul, hw, inner_eigenProj_left]
  have hp : (population Ham (ofState ψ) E : ℂ) = ⟪w, w⟫_ℂ := by
    rw [← tr_mul_eigenProj, tr_ofState_mul, hw, inner_eigenProj_left, ← mul_apply_eq_comp,
      eigenProj_mul_self]
  have hsq : rankOne ℂ w w * rankOne ℂ w w = ⟪w, w⟫_ℂ • rankOne ℂ w w := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [mul_apply_eq_comp, rankOne_apply, smul_apply, inner_smul_right, smul_smul,
      mul_comm]
  rw [hB, hsq, tr_smul, tr_rankOne, ← hp, ← sq, ← Complex.ofReal_pow, Complex.ofReal_re]

/-! ### Maximal entropy -/

/-- **The equilibrium state has the largest entropy** among all states that agree with `ρ` on all
conserved quantities. -/
theorem vonNeumannEntropy_le_equilibriumState (ρ σ : DensityOperator H)
    (h : ∀ Q : H →L[ℂ] H, Commute Q (Ham : H →L[ℂ] H) → tr (σ.op * Q) = tr (ρ.op * Q)) :
    vonNeumannEntropy σ ≤ vonNeumannEntropy (equilibriumState Ham ρ) := by
  set ω := equilibriumState Ham ρ with hω
  have hagree : ∀ Q : H →L[ℂ] H, Commute Q (Ham : H →L[ℂ] H) → tr (σ.op * Q) = tr (ω.op * Q) :=
    fun Q hQ => by rw [h Q hQ, hω, tr_equilibriumState_mul Ham ρ hQ]
  have hsupp : SupportedOn σ ω := by
    intro v hv
    have hker : ∀ w, ω.op w = 0 → ω.op ((Ham : H →L[ℂ] H) w) = 0 := fun w hw => by
      rw [← mul_apply_eq_comp, (commute_equilibriumState Ham ρ).eq, mul_apply_eq_comp, hw,
        map_zero]
    set K : Submodule ℂ H := LinearMap.ker (ω.op : H →ₗ[ℂ] H) with hK
    set Q : H →L[ℂ] H := K.starProjection with hQ
    have hQcomm : Commute Q (Ham : H →L[ℂ] H) := by
      have hQm : ∀ x, ω.op (Q x) = 0 := fun x => K.starProjection_apply_mem x
      have h1 : (Ham : H →L[ℂ] H) * Q = Q * (Ham : H →L[ℂ] H) * Q :=
        ContinuousLinearMap.ext fun x =>
          (Submodule.starProjection_eq_self_iff.mpr (show (Ham : H →L[ℂ] H) (Q x) ∈ K from
            hker _ (hQm x))).symm
      have hQs : star Q = Q := isStarProjection_starProjection.isSelfAdjoint.star_eq
      have h2 := congrArg star h1
      simp only [star_mul, hQs, selfAdjoint.star_val_eq] at h2
      rw [commute_iff_eq, h2, ← mul_assoc]
      exact h1.symm
    have h0 : tr (σ.op * Q) = 0 := by
      have : ω.op * Q = 0 := ContinuousLinearMap.ext fun x => K.starProjection_apply_mem x
      rw [hagree Q hQcomm, this]
      simp [tr]
    have hvQ : Q v = v := Submodule.starProjection_eq_self_iff.mpr hv
    -- a positive operator with `Tr (σ Q) = 0` annihilates the range of the projection `Q`
    set b := σ.eigenvectorBasis with hb
    have hQQ : ∀ x y, ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ := fun x y =>
      K.inner_starProjection_left_eq_right x y
    have hsum : ∑ i, σ.eigenvalues i * ‖Q (b i)‖ ^ 2 = 0 := by
      have h1 : tr (σ.op * Q) = ∑ i, ((σ.eigenvalues i * ‖Q (b i)‖ ^ 2 : ℝ) : ℂ) := by
        rw [tr_eq_sum_inner b]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 : ⟪b i, σ.op (Q (b i))⟫_ℂ = ⟪σ.op (b i), Q (b i)⟫_ℂ :=
          (σ.isSymmetric _ _).symm
        have h3 : Q (Q (b i)) = Q (b i) :=
          Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem _)
        have h4 : ⟪b i, Q (b i)⟫_ℂ = ((‖Q (b i)‖ ^ 2 : ℝ) : ℂ) := by
          conv_lhs => rw [← h3, ← hQQ]
          rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
          rfl
        rw [mul_apply_eq_comp, h2, hb, σ.op_apply_eigenvectorBasis, inner_smul_left,
          Complex.conj_ofReal, ← hb, h4, ← Complex.ofReal_mul]
      rw [h0, ← Complex.ofReal_sum] at h1
      exact_mod_cast h1.symm
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (σ.eigenvalues_nonneg i) (sq_nonneg _)).mp hsum
    rw [← b.sum_repr' v, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, hb, σ.op_apply_eigenvectorBasis, ← hb]
    rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with hi | hi
    · rw [hi, Complex.ofReal_zero, zero_smul, smul_zero]
    · rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at hi
      have : ⟪b i, v⟫_ℂ = 0 := by
        rw [← hvQ, ← hQQ, hi, inner_zero_left]
      rw [this, zero_smul]
  have hlog : Commute (CFC.log ω.op) (Ham : H →L[ℂ] H) :=
    Commute.cfc_real (commute_equilibriumState Ham ρ) Real.log
  have h1 := relativeEntropy_nonneg hsupp
  have h2 := relativeEntropy_self ω
  rw [relativeEntropy] at h1 h2
  rw [hagree _ hlog] at h1
  linarith

end PhysicsMath.StatisticalMechanics.ClosedQuantumSystems
