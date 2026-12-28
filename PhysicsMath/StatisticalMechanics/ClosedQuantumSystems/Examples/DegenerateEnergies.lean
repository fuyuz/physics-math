module

public import PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Equilibration
public import PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Examples.Diagonal

/-!
# Degenerate energies: `1 / Tr ω²` is not the effective dimension of a mixed state

Two energies `0` and `ħΩ`, each twice, so the gaps are nondegenerate. In the mixture of the two
superpositions `(b₀ + b₂)/√2` and `(b₁ + b₃)/√2`, with `A` the permutation that exchanges
`b₀ ↔ b₂` and `b₁ ↔ b₃`, the mean square deviation of `Tr (ρ t A)` is `½`, while
`‖A‖² Tr ω² ≤ ¼`. So the bound of Reimann's theorem holds with `d_eff = 1/∑_E p_E²`, as in
`Equilibration.reimann` (here `∑_E p_E² = ½`, and it is attained), but not with `1 / Tr ω²`.

## Physical assumptions
The Schrödinger equation.

## Main results
- `purity_equilibrium_twoLevels`: `Tr ω² = ¼`
- `meanSquare_twoLevels`: the mean square deviation tends to `½`
- `not_reimann_purity_of_degenerate`: together: it exceeds `‖A‖² Tr ω²`

## References
- A. J. Short, T. C. Farrelly, *Quantum equilibration in finite time*, New J. Phys. **14**, 013063
  (2012)
-/

@[expose] public section

open Filter InnerProductSpace
open scoped InnerProductSpace Topology ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Examples

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.MixedStates.DensityOperator
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics

variable (ħ Ω : ℝ)

local notation "H4" => EuclideanSpace ℂ (Fin 4)

/-- The eigenvectors. -/
noncomputable def pairBasis : OrthonormalBasis (Fin 4) ℂ H4 := EuclideanSpace.basisFun _ ℂ

/-- The energies `0, 0, ħΩ, ħΩ`. -/
noncomputable def pairEnergy : Fin 4 → ℝ := ![0, 0, ħ * Ω, ħ * Ω]

/-- The Hamiltonian with two doubly degenerate energies. -/
noncomputable def pairHam : Observable H4 := diagonalHam pairBasis (pairEnergy ħ Ω)

/-- The coefficients of `(b₀ + b₂)/√2` and `(b₁ + b₃)/√2`. -/
noncomputable def pairCoeff : Fin 2 → Fin 4 → ℂ :=
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  ![![c, 0, c, 0], ![0, c, 0, c]]

/-- The two solutions of the Schrödinger equation. -/
noncomputable def pairWave (j : Fin 2) (t : ℝ) : H4 :=
  wave pairBasis (pairEnergy ħ Ω) ħ (pairCoeff j) t

theorem inner_pairBasis_pairWave (j : Fin 2) (n : Fin 4) (t : ℝ) :
    ⟪pairBasis n, pairWave ħ Ω j t⟫_ℂ
      = pairCoeff j n * oscillation (-(pairEnergy ħ Ω n / ħ)) t := by
  rw [pairWave, wave]
  exact pairBasis.orthonormal.inner_right_fintype
    (fun m => pairCoeff j m * oscillation (-(pairEnergy ħ Ω m / ħ)) t) n

theorem norm_pairWave_zero (j : Fin 2) : ‖pairWave ħ Ω j 0‖ = 1 := by
  have h : ‖pairWave ħ Ω j 0‖ ^ 2 = 1 := by
    have hc : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two,
        one_div]
    rw [← pairBasis.sum_sq_norm_inner_right]
    simp only [inner_pairBasis_pairWave, oscillation_zero_right, mul_one, Fin.sum_univ_four]
    fin_cases j <;>
      simp only [pairCoeff, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, norm_zero, hc] <;> norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- The two pure initial states. -/
noncomputable def pairState (j : Fin 2) : State H4 := ⟨pairWave ħ Ω j 0, norm_pairWave_zero ħ Ω j⟩

/-- Their mixture with equal weights. -/
noncomputable def pairMixture : DensityOperator H4 :=
  mix (fun _ : Fin 2 => 1 / 2) (fun _ => by norm_num) (by rw [Fin.sum_univ_two]; norm_num)
    fun j => ofState (pairState ħ Ω j)

/-- The permutation `0 ↔ 2`, `1 ↔ 3` of the indices. -/
def pairPerm : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

/-- The permutation `b₀ ↔ b₂`, `b₁ ↔ b₃`. -/
noncomputable def pairSwap : H4 →L[ℂ] H4 :=
  (pairBasis.equiv pairBasis pairPerm).toContinuousLinearEquiv
    |>.toContinuousLinearMap

theorem pairSwap_apply_basis (n : Fin 4) :
    pairSwap (pairBasis n) = pairBasis (pairPerm n) :=
  pairBasis.equiv_apply_basis _ _ n

theorem norm_pairSwap_le : ‖pairSwap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (LinearIsometryEquiv.norm_map _ x).le

theorem evolve_pairMixture (hħ : 0 < ħ) (t : ℝ) :
    evolve ħ (fun _ => pairHam ħ Ω) (pairMixture ħ Ω).op t
      = ∑ j, ((1 / 2 : ℝ) : ℂ) • rankOne ℂ (pairWave ħ Ω j t) (pairWave ħ Ω j t) := by
  have h : ∀ j, evolve ħ (fun _ => pairHam ħ Ω) (ofState (pairState ħ Ω j)).op t
      = rankOne ℂ (pairWave ħ Ω j t) (pairWave ħ Ω j t) := fun j =>
    evolve_rankOne_wave pairBasis _ hħ (pairCoeff j) t
  simp only [← h]
  simp only [evolve, pairMixture, mix, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]

/-- `Tr (ρ t A) = cos Ωt`. -/
theorem expectation_pairSwap (hħ : 0 < ħ) (t : ℝ) :
    tr (evolve ħ (fun _ => pairHam ħ Ω) (pairMixture ħ Ω).op t * pairSwap)
      = (Real.cos (Ω * t) : ℂ) := by
  have hcos : oscillation Ω t + oscillation (-Ω) t = 2 * (Real.cos (Ω * t) : ℂ) := by
    rw [← conj_oscillation, Complex.add_conj, oscillation, Complex.exp_ofReal_mul_I_re]
    push_cast
    ring
  have h : ∀ j, ⟪pairWave ħ Ω j t, pairSwap (pairWave ħ Ω j t)⟫_ℂ = (Real.cos (Ω * t) : ℂ) := by
    intro j
    set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hc
    have hcc : c * c = 1 / 2 := by
      rw [hc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
      norm_num
    have hcs : conj c = c := Complex.conj_ofReal _
    have hω : -(ħ * Ω / ħ) = -Ω := by rw [mul_div_cancel_left₀ _ hħ.ne']
    have hA : pairSwap (pairWave ħ Ω j t)
        = ∑ n, (pairCoeff j n * oscillation (-(pairEnergy ħ Ω n / ħ)) t)
          • pairBasis (pairPerm n) := by
      rw [pairWave, wave, map_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [map_smul, pairSwap_apply_basis]
    have h0 : pairPerm 0 = 2 := by decide
    have h1 : pairPerm 1 = 3 := by decide
    have h2 : pairPerm 2 = 0 := by decide
    have h3 : pairPerm 3 = 1 := by decide
    have hinner : ∀ n, ⟪pairWave ħ Ω j t, pairBasis n⟫_ℂ
        = conj (pairCoeff j n * oscillation (-(pairEnergy ħ Ω n / ħ)) t) := fun n => by
      rw [← inner_conj_symm, inner_pairBasis_pairWave]
    rw [hA, inner_sum, Fin.sum_univ_four]
    simp only [inner_smul_right, h0, h1, h2, h3, hinner]
    have e : (Real.cos (Ω * t) : ℂ) = c * c * (oscillation Ω t + oscillation (-Ω) t) := by
      rw [hcc, hcos]
      ring
    rw [e]
    fin_cases j <;>
      simp only [pairCoeff, pairEnergy, ← hc, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_div, neg_zero, oscillation_zero_left, hω,
        map_mul, map_zero, map_one, conj_oscillation, neg_neg, hcs] <;> ring
  rw [evolve_pairMixture ħ Ω hħ, Finset.sum_mul, tr_sum]
  simp only [smul_mul_assoc, tr_smul]
  have h' : ∀ j, tr (rankOne ℂ (pairWave ħ Ω j t) (pairWave ħ Ω j t) * pairSwap)
      = (Real.cos (Ω * t) : ℂ) := fun j => by
    rw [tr_mul_comm, tr_mul_rankOne, h]
  simp only [h', Fin.sum_univ_two]
  push_cast
  ring

theorem pairHam_apply_basis (n : Fin 4) :
    (pairHam ħ Ω : H4 →L[ℂ] H4) (pairBasis n) = (pairEnergy ħ Ω n : ℂ) • pairBasis n :=
  diagonalHam_apply_basis _ _ n

theorem energies_pairHam : energies (pairHam ħ Ω) = {0, ħ * Ω} := by
  rw [energies_eq_of_basis _ pairBasis (pairHam_apply_basis ħ Ω)]
  ext E
  simp [pairEnergy, Fin.exists_fin_succ, eq_comm]

/-- The gaps are nondegenerate, as there are only two energies. -/
theorem hasNondegenerateGaps_pairHam : HasNondegenerateGaps (pairHam ħ Ω) := by
  intro E hE E' hE' F hF F' hF' hne hgap
  rw [energies_pairHam, Finset.mem_insert, Finset.mem_singleton] at hE hE' hF hF'
  rcases hE with rfl | rfl <;> rcases hE' with rfl | rfl <;> rcases hF with rfl | rfl <;>
    rcases hF' with rfl | rfl <;> refine ⟨?_, ?_⟩ <;>
    first
      | rfl
      | exact absurd rfl hne
      | linarith

/-- `P_E ρ P_E = P_E / 4` for both energies. -/
private theorem block_pairMixture (hΩ : ħ * Ω ≠ 0) {E : ℝ} (hE : E ∈ energies (pairHam ħ Ω)) :
    eigenProj (pairHam ħ Ω) E * (pairMixture ħ Ω).op * eigenProj (pairHam ħ Ω) E
      = (1 / 4 : ℂ) • eigenProj (pairHam ħ Ω) E := by
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hc
  have hcc : c * c = 1 / 2 := by
    rw [hc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hP : eigenProj (pairHam ħ Ω) E
      = ∑ n with pairEnergy ħ Ω n = E, rankOne ℂ (pairBasis n) (pairBasis n) :=
    eigenProj_eq_of_basis _ pairBasis (pairHam_apply_basis ħ Ω) E
  -- the two projected vectors are `c` times two different basis vectors of the level
  obtain ⟨m, hm, hPE⟩ : ∃ m : Fin 2 → Fin 4,
      (∀ j, eigenProj (pairHam ħ Ω) E (pairState ħ Ω j).vec = c • pairBasis (m j)) ∧
      eigenProj (pairHam ħ Ω) E = ∑ j, rankOne ℂ (pairBasis (m j)) (pairBasis (m j)) := by
    have hvec : ∀ j, (pairState ħ Ω j).vec = ∑ n, pairCoeff j n • pairBasis n := fun j => by
      simp only [pairState, pairWave]
      exact wave_zero _ _ _ _
    have happ : ∀ j, eigenProj (pairHam ħ Ω) E (pairState ħ Ω j).vec
        = ∑ n, pairCoeff j n • if E = pairEnergy ħ Ω n then pairBasis n else 0 := fun j => by
      rw [hvec, map_sum]
      exact Finset.sum_congr rfl fun n _ => by
        rw [map_smul, eigenProj_apply_of_eigenvector _ (pairHam_apply_basis ħ Ω n)]
    rw [energies_pairHam, Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl
    · refine ⟨![0, 1], fun j => ?_, ?_⟩
      · rw [happ, Fin.sum_univ_four]
        fin_cases j <;> simp [pairCoeff, pairEnergy, ← hc, Ne.symm hΩ]
      · have hf : Finset.univ.filter (fun n => pairEnergy ħ Ω n = 0) = {0, 1} := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hΩ
          fin_cases n <;> simp [pairEnergy, h1, h2]
        rw [hP, hf, Finset.sum_pair (by decide), Fin.sum_univ_two]
        rfl
    · refine ⟨![2, 3], fun j => ?_, ?_⟩
      · rw [happ, Fin.sum_univ_four]
        fin_cases j <;> simp [pairCoeff, pairEnergy, ← hc, hΩ]
      · have hf : Finset.univ.filter (fun n => pairEnergy ħ Ω n = ħ * Ω) = {2, 3} := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hΩ
          fin_cases n <;> simp [pairEnergy, h1, h2]
        rw [hP, hf, Finset.sum_pair (by decide), Fin.sum_univ_two]
        rfl
  refine ContinuousLinearMap.ext fun x => ?_
  have hinner : ∀ j, ⟪(pairState ħ Ω j).vec, eigenProj (pairHam ħ Ω) E x⟫_ℂ
      = c * ⟪pairBasis (m j), x⟫_ℂ := fun j => by
    rw [← inner_eigenProj_left, hm, inner_smul_left, hc, Complex.conj_ofReal]
  have hL : (eigenProj (pairHam ħ Ω) E * (pairMixture ħ Ω).op * eigenProj (pairHam ħ Ω) E) x
      = ∑ j, ((1 / 2 : ℝ) : ℂ) • (⟪(pairState ħ Ω j).vec, eigenProj (pairHam ħ Ω) E x⟫_ℂ
          • eigenProj (pairHam ħ Ω) E (pairState ħ Ω j).vec) := by
    simp only [mul_apply_eq_comp, pairMixture, mix, ofState, _root_.sum_apply, smul_apply,
      rankOne_apply, map_sum, map_smul]
  have hR : eigenProj (pairHam ħ Ω) E x = ∑ j, ⟪pairBasis (m j), x⟫_ℂ • pairBasis (m j) := by
    rw [hPE, _root_.sum_apply]
    simp only [rankOne_apply]
  rw [hL, smul_apply]
  simp only [hinner, hm]
  rw [hR, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  linear_combination (1 / 2 : ℂ) * ⟪pairBasis (m j), x⟫_ℂ * hcc

/-- The equilibrium state is `1/4`, the maximally mixed state. -/
theorem equilibriumState_pairMixture (hΩ : ħ * Ω ≠ 0) :
    (equilibriumState (pairHam ħ Ω) (pairMixture ħ Ω)).op = (1 / 4 : ℂ) • 1 := by
  change ∑ E ∈ energies (pairHam ħ Ω), eigenProj (pairHam ħ Ω) E * (pairMixture ħ Ω).op
    * eigenProj (pairHam ħ Ω) E = _
  rw [Finset.sum_congr rfl fun E hE => block_pairMixture ħ Ω hΩ hE, ← Finset.smul_sum,
    sum_eigenProj]

/-- `Tr ω² = 1/4`. -/
theorem purity_equilibrium_twoLevels (hΩ : ħ * Ω ≠ 0) :
    (equilibriumState (pairHam ħ Ω) (pairMixture ħ Ω)).purity = 1 / 4 := by
  have h1 : tr (1 : H4 →L[ℂ] H4) = 4 :=
    (LinearMap.trace_one ℂ H4).trans (by rw [finrank_euclideanSpace_fin]; norm_num)
  rw [purity, equilibriumState_pairMixture ħ Ω hΩ, smul_mul_smul_comm, mul_one, tr_smul, h1]
  norm_num

/-- The equilibrium value of the observable is `0`. -/
theorem tr_equilibrium_pairSwap (hΩ : ħ * Ω ≠ 0) :
    tr ((equilibriumState (pairHam ħ Ω) (pairMixture ħ Ω)).op * pairSwap) = 0 := by
  have h : tr pairSwap = 0 := by
    change LinearMap.trace ℂ H4 (pairSwap : H4 →ₗ[ℂ] H4) = 0
    rw [LinearMap.trace_eq_sum_inner _ pairBasis]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [ContinuousLinearMap.coe_coe, pairSwap_apply_basis]
    refine pairBasis.inner_eq_zero ?_
    revert n
    decide
  rw [equilibriumState_pairMixture ħ Ω hΩ, smul_mul_assoc, one_mul, tr_smul, h, mul_zero]

/-- **The mean square deviation is `1/2`.** -/
theorem meanSquare_twoLevels (hħ : 0 < ħ) (hΩ : Ω ≠ 0) :
    Tendsto (timeAverage fun t =>
        ‖tr (evolve ħ (fun _ => pairHam ħ Ω) (pairMixture ħ Ω).op t * pairSwap)
          - tr ((equilibriumState (pairHam ħ Ω) (pairMixture ħ Ω)).op * pairSwap)‖ ^ 2) atTop
      (𝓝 (1 / 2)) := by
  set ω : Fin 2 → ℝ := ![Ω, -Ω] with hω
  set c : Fin 2 → ℂ := fun _ => 1 / 2 with hc
  have hf : (fun t => ‖tr (evolve ħ (fun _ => pairHam ħ Ω) (pairMixture ħ Ω).op t * pairSwap)
          - tr ((equilibriumState (pairHam ħ Ω) (pairMixture ħ Ω)).op * pairSwap)‖ ^ 2)
      = fun t => ‖∑ p, oscillation (ω p) t * c p‖ ^ 2 := by
    funext t
    have hcos : oscillation Ω t + oscillation (-Ω) t = 2 * (Real.cos (Ω * t) : ℂ) := by
      rw [← conj_oscillation, Complex.add_conj, oscillation, Complex.exp_ofReal_mul_I_re]
      push_cast
      ring
    rw [expectation_pairSwap ħ Ω hħ, tr_equilibrium_pairSwap ħ Ω (mul_ne_zero hħ.ne' hΩ),
      sub_zero, Fin.sum_univ_two]
    simp only [hω, hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← add_mul, hcos]
    congr 2
    ring
  rw [hf]
  have h := tendsto_timeAverage_sq_norm_sum Finset.univ ω c
  have hinj : Function.Injective ω := by
    have hne : Ω ≠ -Ω := fun h => hΩ (by linarith)
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  rw [meanSquare_of_injOn _ _ _ hinj.injOn] at h
  refine h.trans_eq (congrArg 𝓝 ?_)
  rw [Fin.sum_univ_two, hc]
  norm_num

/-- **Reimann's bound does not hold with `1 / Tr ω²` as effective dimension** if energies are
degenerate and the state is mixed, although the gaps are nondegenerate. -/
theorem not_reimann_purity_of_degenerate (hħ : 0 < ħ) (hΩ : Ω ≠ 0) :
    HasNondegenerateGaps (pairHam ħ Ω) ∧ ∃ L,
      ‖pairSwap‖ ^ 2 * (equilibriumState (pairHam ħ Ω) (pairMixture ħ Ω)).purity < L ∧
      Tendsto (timeAverage fun t =>
        ‖tr (evolve ħ (fun _ => pairHam ħ Ω) (pairMixture ħ Ω).op t * pairSwap)
          - tr ((equilibriumState (pairHam ħ Ω) (pairMixture ħ Ω)).op * pairSwap)‖ ^ 2) atTop
        (𝓝 L) := by
  refine ⟨hasNondegenerateGaps_pairHam ħ Ω, 1 / 2, ?_, meanSquare_twoLevels ħ Ω hħ hΩ⟩
  rw [purity_equilibrium_twoLevels ħ Ω (mul_ne_zero hħ.ne' hΩ)]
  have h : ‖pairSwap‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) norm_pairSwap_le
  linarith

end PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Examples
