module

public import PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Equilibration
public import PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Examples.Diagonal

/-!
# Equally spaced energies: no equilibration despite a large effective dimension

The energies `n ħΩ`, `n < d`, have degenerate gaps. In the equal superposition of all eigenvectors
and with `A` = half of the shift plus its adjoint, `‖A‖ ≤ 1`, the expectation value is
`((d-1)/d) cos Ωt`: it oscillates for ever, with a mean square deviation of `½ ((d-1)/d)²`, although
the effective dimension `d_eff = d` is large. So the hypothesis on the gaps in Reimann's theorem
cannot be dropped. It is satisfied by almost all spectra
(`Mathematics.ae_injective_and_sub_ne_sub`).

## Physical assumptions
The Schrödinger equation.

## Main results
- `expectation_shift`: `Tr (ρ t A) = ((d-1)/d) cos Ωt`
- `effectiveDim_equalState`: `d_eff = d`
- `meanSquare_shift`: the mean square deviation tends to `½ ((d-1)/d)²`

## References
- P. Reimann, *Foundation of statistical mechanics under experimentally realistic conditions*,
  Phys. Rev. Lett. **101**, 190403 (2008)
-/

@[expose] public section

open Filter InnerProductSpace
open scoped InnerProductSpace Topology ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Examples

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.MixedStates.DensityOperator
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics

variable (k : ℕ) (ħ Ω : ℝ)

local notation "Hk" => EuclideanSpace ℂ (Fin (k + 1))

/-- The eigenvectors. -/
noncomputable def levels : OrthonormalBasis (Fin (k + 1)) ℂ Hk := EuclideanSpace.basisFun _ ℂ

/-- The energies `n ħΩ` with `n < d = k + 1`. -/
noncomputable def ladderHam : Observable Hk := diagonalHam (levels k) fun n => (n : ℝ) * (ħ * Ω)

/-- The coefficients `1/√d` of the equal superposition. -/
noncomputable def equalCoeff : Fin (k + 1) → ℂ := fun _ => ((Real.sqrt (k + 1))⁻¹ : ℝ)

/-- The solution of the Schrödinger equation that starts in the equal superposition. -/
noncomputable def ladderWave (t : ℝ) : Hk :=
  wave (levels k) (fun n => (n : ℝ) * (ħ * Ω)) ħ (equalCoeff k) t

/-- The shift `e_n ↦ e_{n+1}`, which annihilates the highest vector. -/
noncomputable def shift : Hk →L[ℂ] Hk :=
  ∑ n : Fin k, rankOne ℂ (levels k n.succ) (levels k n.castSucc)

/-- The observable: half of the shift plus its adjoint. -/
noncomputable def shiftObservable : Hk →L[ℂ] Hk := (1 / 2 : ℂ) • (shift k + star (shift k))

theorem norm_equalCoeff_sq (n : Fin (k + 1)) : ‖equalCoeff k n‖ ^ 2 = 1 / (k + 1) := by
  rw [equalCoeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity), one_div]

theorem inner_levels_ladderWave (n : Fin (k + 1)) (t : ℝ) :
    ⟪levels k n, ladderWave k ħ Ω t⟫_ℂ
      = equalCoeff k n * oscillation (-((n : ℝ) * (ħ * Ω) / ħ)) t :=
  (levels k).orthonormal.inner_right_fintype _ n

/-- The initial state is normalized. -/
theorem norm_ladderWave_zero : ‖ladderWave k ħ Ω 0‖ = 1 := by
  have h : ‖ladderWave k ħ Ω 0‖ ^ 2 = 1 := by
    rw [← (levels k).sum_sq_norm_inner_right]
    have h : ∀ n, ‖⟪levels k n, ladderWave k ħ Ω 0⟫_ℂ‖ ^ 2 = 1 / (k + 1) := fun n => by
      rw [inner_levels_ladderWave, oscillation_zero_right, mul_one, norm_equalCoeff_sq]
    rw [Finset.sum_congr rfl fun n _ => h n, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add_one]
    field_simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- The equal superposition as a state. -/
noncomputable def equalState : State Hk := ⟨ladderWave k ħ Ω 0, norm_ladderWave_zero k ħ Ω⟩

theorem evolve_equalState (hħ : 0 < ħ) (t : ℝ) :
    evolve ħ (fun _ => ladderHam k ħ Ω) (ofState (equalState k ħ Ω)).op t
      = rankOne ℂ (ladderWave k ħ Ω t) (ladderWave k ħ Ω t) :=
  evolve_rankOne_wave (levels k) _ hħ (equalCoeff k) t

/-- **The expectation value oscillates for ever**: `Tr (ρ t A) = ((d-1)/d) cos Ωt`. -/
theorem expectation_shift (hħ : 0 < ħ) (t : ℝ) :
    tr (evolve ħ (fun _ => ladderHam k ħ Ω) (ofState (equalState k ħ Ω)).op t
        * shiftObservable k)
      = ((k / (k + 1) * Real.cos (Ω * t) : ℝ) : ℂ) := by
  set ψ := ladderWave k ħ Ω t with hψ
  have hshift : ⟪ψ, shift k ψ⟫_ℂ = (k / (k + 1) : ℝ) * oscillation Ω t := by
    have h : ∀ n : Fin k, ⟪ψ, rankOne ℂ (levels k n.succ) (levels k n.castSucc) ψ⟫_ℂ
        = ((1 / (k + 1) : ℝ) : ℂ) * oscillation Ω t := fun n => by
      have hosc : conj (oscillation (-(((n.succ : ℕ) : ℝ) * (ħ * Ω) / ħ)) t)
            * oscillation (-(((n.castSucc : ℕ) : ℝ) * (ħ * Ω) / ħ)) t = oscillation Ω t := by
        rw [conj_oscillation, oscillation_mul_oscillation]
        congr 1
        rw [Fin.val_succ, Fin.val_castSucc]
        push_cast
        field_simp
        ring
      have hc : equalCoeff k n.castSucc * conj (equalCoeff k n.succ)
          = ((1 / (k + 1) : ℝ) : ℂ) := by
        rw [show equalCoeff k n.succ = equalCoeff k n.castSucc from rfl, Complex.mul_conj',
          ← Complex.ofReal_pow, norm_equalCoeff_sq]
      rw [rankOne_apply, inner_smul_right, ← inner_conj_symm ψ, hψ, inner_levels_ladderWave,
        inner_levels_ladderWave, map_mul, ← hosc, ← hc]
      ring
    rw [shift, _root_.sum_apply, inner_sum, Finset.sum_congr rfl fun n _ => h n, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hstar : ⟪ψ, star (shift k) ψ⟫_ℂ = conj ⟪ψ, shift k ψ⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]
  have hcos : oscillation Ω t + conj (oscillation Ω t) = 2 * (Real.cos (Ω * t) : ℂ) := by
    rw [Complex.add_conj, oscillation, Complex.exp_ofReal_mul_I_re]
    push_cast
    ring
  rw [evolve_equalState k ħ Ω hħ, ← hψ, tr_mul_comm, tr_mul_rankOne, shiftObservable,
    smul_apply, add_apply, inner_smul_right, inner_add_right, hstar, hshift, map_mul,
    Complex.conj_ofReal, ← mul_add, hcos]
  push_cast
  ring

/-- `‖A‖ ≤ 1`. -/
theorem norm_shiftObservable_le : ‖shiftObservable k‖ ≤ 1 := by
  have hS : ‖shift k‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← (levels k).sum_sq_norm_inner_right (shift k x), ← (levels k).sum_sq_norm_inner_right x,
      Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun i => ‖⟪levels k i, x⟫_ℂ‖ ^ 2)]
    have h0 : ⟪levels k 0, shift k x⟫_ℂ = 0 := by
      rw [shift, _root_.sum_apply, inner_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [rankOne_apply, inner_smul_right, (levels k).inner_eq_zero (Fin.succ_ne_zero n).symm,
        mul_zero]
    have h1 : ∀ m : Fin k, ⟪levels k m.succ, shift k x⟫_ℂ = ⟪levels k m.castSucc, x⟫_ℂ := by
      intro m
      rw [shift, _root_.sum_apply, inner_sum, Finset.sum_eq_single m]
      · rw [rankOne_apply, inner_smul_right, (levels k).inner_eq_ite, ite_eq_left rfl, mul_one]
      · intro n _ hn
        rw [rankOne_apply, inner_smul_right,
          (levels k).inner_eq_zero fun h => hn (Fin.succ_injective _ h).symm, mul_zero]
      · simp
    simp only [h0, h1, norm_zero]
    rw [zero_pow two_ne_zero, zero_add]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [shiftObservable, norm_smul]
  have h2 : ‖shift k + star (shift k)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint.norm_map]
    linarith
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_two]
  rw [h3]
  linarith

theorem ladderHam_apply_levels (n : Fin (k + 1)) :
    (ladderHam k ħ Ω : Hk →L[ℂ] Hk) (levels k n)
      = (((n : ℝ) * (ħ * Ω) : ℝ) : ℂ) • levels k n :=
  diagonalHam_apply_basis _ _ n

private theorem injective_ladder (h : ħ * Ω ≠ 0) :
    Function.Injective fun n : Fin (k + 1) => (n : ℝ) * (ħ * Ω) := fun _ _ hmn =>
  Fin.val_injective (Nat.cast_injective (R := ℝ) (mul_right_cancel₀ h hmn))

private theorem eigenProj_ladder (h : ħ * Ω ≠ 0) (n : Fin (k + 1)) :
    eigenProj (ladderHam k ħ Ω) ((n : ℝ) * (ħ * Ω))
      = rankOne ℂ (levels k n) (levels k n) := by
  have hf : Finset.univ.filter (fun m : Fin (k + 1) => (m : ℝ) * (ħ * Ω) = (n : ℝ) * (ħ * Ω))
      = {n} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact (injective_ladder k ħ Ω h).eq_iff
  rw [eigenProj_eq_of_basis _ (levels k) (ladderHam_apply_levels k ħ Ω), hf, Finset.sum_singleton]

private theorem sum_energies_ladder (h : ħ * Ω ≠ 0) {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ E ∈ energies (ladderHam k ħ Ω), f E = ∑ n : Fin (k + 1), f ((n : ℝ) * (ħ * Ω)) := by
  rw [energies_eq_of_basis _ (levels k) (ladderHam_apply_levels k ħ Ω),
    Finset.sum_image (injective_ladder k ħ Ω h).injOn]

/-- **The effective dimension is `d`**: all levels are occupied equally. -/
theorem effectiveDim_equalState (h : ħ * Ω ≠ 0) :
    effectiveDim (ladderHam k ħ Ω) (ofState (equalState k ħ Ω)) = k + 1 := by
  have hp : ∀ n : Fin (k + 1), population (ladderHam k ħ Ω) (ofState (equalState k ħ Ω))
      ((n : ℝ) * (ħ * Ω)) = 1 / (k + 1) := by
    intro n
    refine Complex.ofReal_injective ?_
    rw [← tr_mul_eigenProj, eigenProj_ladder k ħ Ω h, tr_ofState_mul, rankOne_apply,
      inner_smul_right, ← inner_conj_symm (equalState k ħ Ω).vec, Complex.mul_conj',
      ← Complex.ofReal_pow]
    change ((‖⟪levels k n, ladderWave k ħ Ω 0⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = _
    rw [inner_levels_ladderWave, oscillation_zero_right, mul_one, norm_equalCoeff_sq]
  rw [effectiveDim, sum_energies_ladder k ħ Ω h, Finset.sum_congr rfl fun n _ => by rw [hp],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
  field_simp

/-- The equilibrium value of the observable is `0`. -/
theorem tr_equilibrium_shift (h : ħ * Ω ≠ 0) :
    tr ((equilibriumState (ladderHam k ħ Ω) (ofState (equalState k ħ Ω))).op
      * shiftObservable k) = 0 := by
  have hdiag : ∀ n, ⟪levels k n, shiftObservable k (levels k n)⟫_ℂ = 0 := by
    intro n
    have h0 : ⟪levels k n, shift k (levels k n)⟫_ℂ = 0 := by
      rw [shift, _root_.sum_apply, inner_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [rankOne_apply, inner_smul_right, (levels k).inner_eq_ite, (levels k).inner_eq_ite]
      split_ifs with h1 h2
      · have e1 := congrArg Fin.val h1
        have e2 := congrArg Fin.val h2
        simp only [Fin.val_succ, Fin.val_castSucc] at e1 e2
        omega
      all_goals simp
    have h1 : ⟪levels k n, star (shift k) (levels k n)⟫_ℂ = 0 := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ← inner_conj_symm, h0, map_zero]
    rw [shiftObservable, smul_apply, add_apply, inner_smul_right, inner_add_right, h0, h1,
      add_zero, mul_zero]
  have hA : dephase (ladderHam k ħ Ω) (shiftObservable k) = 0 := by
    rw [dephase, sum_energies_ladder k ħ Ω h]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [eigenProj_ladder k ħ Ω h]
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [mul_apply_eq_comp, rankOne_apply, map_smul, hdiag, zero_smul, smul_zero,
      zero_apply]
  change tr (dephase (ladderHam k ħ Ω) (ofState (equalState k ħ Ω)).op * shiftObservable k) = 0
  rw [tr_dephase_mul, hA, mul_zero]
  simp [tr]

/-- **No equilibration on average**: the mean square deviation from the equilibrium value tends to
`½ ((d-1)/d)²`, although `d_eff = d`. -/
theorem meanSquare_shift (hħ : 0 < ħ) (hΩ : Ω ≠ 0) :
    Tendsto (timeAverage fun t =>
        ‖tr (evolve ħ (fun _ => ladderHam k ħ Ω) (ofState (equalState k ħ Ω)).op t
            * shiftObservable k)
          - tr ((equilibriumState (ladderHam k ħ Ω) (ofState (equalState k ħ Ω))).op
            * shiftObservable k)‖ ^ 2) atTop
      (𝓝 ((k / (k + 1)) ^ 2 / 2)) := by
  set ω : Fin 2 → ℝ := ![Ω, -Ω] with hω
  set c : Fin 2 → ℂ := fun _ => ((k / (k + 1) / 2 : ℝ) : ℂ) with hc
  have hf : (fun t => ‖tr (evolve ħ (fun _ => ladderHam k ħ Ω) (ofState (equalState k ħ Ω)).op t
            * shiftObservable k)
          - tr ((equilibriumState (ladderHam k ħ Ω) (ofState (equalState k ħ Ω))).op
            * shiftObservable k)‖ ^ 2)
      = fun t => ‖∑ p, oscillation (ω p) t * c p‖ ^ 2 := by
    funext t
    have hcos : oscillation Ω t + oscillation (-Ω) t = 2 * (Real.cos (Ω * t) : ℂ) := by
      rw [← conj_oscillation, Complex.add_conj, oscillation, Complex.exp_ofReal_mul_I_re]
      push_cast
      ring
    rw [expectation_shift k ħ Ω hħ, tr_equilibrium_shift k ħ Ω (mul_ne_zero hħ.ne' hΩ),
      sub_zero, Fin.sum_univ_two]
    simp only [hω, hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← add_mul, hcos]
    congr 2
    push_cast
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
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

end PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Examples
