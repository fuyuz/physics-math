module

public import PhysicsMath.Mathematics.FermionParity
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Duality

/-!
# The largest eigenvalues of the transfer matrix in the two sectors

Above the critical temperature, `0 ≤ K₂ < K₁*`, the two vacua, of the antiperiodic and of the
periodic momenta, are both even under the fermion parity. The parity of a vacuum is the sign of
`tr (P W)`, which depends continuously on `K₂`, does not vanish as long as all one-particle
energies are positive, and is positive at `K₂ = 0`. Hence

* the even functions of a row contain an eigenvector of the transfer matrix with the eigenvalue
  `λ = c e^(∑_anti ε / 2)`, `c = (2 sinh 2K₁)^(N/2)`;
* every odd eigenvector has an eigenvalue of at most `c e^(∑_per ε / 2 - ε(0))`, where
  `ε(0) = 2 (K₁* - K₂)` is the gap.

## Physical assumptions
Those of `Transfer`.

## Main results
- `exists_even_eigenvector_transferMatrix`: the even eigenvector with the eigenvalue `λ`
- `le_of_odd_eigenvector_transferMatrix`: the bound in the odd sector

## References
- T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of many
  fermions*, Rev. Mod. Phys. **36**, 856 (1964)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Matrix Finset Real Complex PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains
open scoped ComplexOrder

variable {N : ℕ} [NeZero N] {K₁ K₂ : ℝ}

/-- The energies are positive above the critical temperature. -/
private theorem onsagerEnergy_pos_of_lt_dual (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂)
    (h : K₂ < dualCoupling K₁) (q : ℝ) : 0 < onsagerEnergy K₁ K₂ q :=
  lt_of_lt_of_le (mul_pos two_pos (abs_pos.mpr (sub_ne_zero.mpr h.ne')))
    (two_mul_abs_le_onsagerEnergy hK₁ hK₂ q)

private theorem continuous_rowExpClosing (s : ℕ) : Continuous (rowExpClosing N s) := by
  have h : ∀ t : Finset (Fin N), Continuous fun θ =>
      t.noncommProd (pairFactor majorana (rowPairs N) (closingSign s) θ)
        fun _ _ _ _ hne => commute_pairFactor isCliffordFamily_majorana θ θ hne := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact (continuous_const (y := (1 : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ))).congr
        fun _ => (noncommProd_empty _ _).symm
    | insert j t hj ih =>
      refine (Continuous.mul ?_ ih).congr fun _ => (noncommProd_insert_of_notMem _ _ _ _ hj).symm
      unfold pairFactor
      exact ((continuous_ofReal.comp Real.continuous_cosh).smul continuous_const).add
        ((continuous_ofReal.comp Real.continuous_sinh).smul continuous_const)
  exact h univ

omit [NeZero N] in
private theorem isHermitian_parity : (parity N).IsHermitian := by
  refine isHermitian_diagonal_of_self_adjoint _ (funext fun S => ?_)
  simp

/-- At `K₂ = 0` the trace of `P W` is a product of positive numbers. -/
private theorem trace_parity_fockTransferClosing_zero_pos (s : ℕ) (hK₁ : 0 < K₁) :
    0 < (parity N * fockTransferClosing N s K₁ 0).trace.re := by
  set θ := dualCoupling K₁ with hθ
  have hθ0 : 0 < θ := dualCoupling_pos hK₁
  have hrow : rowExpClosing N s (0 / 2) = 1 := by
    rw [zero_div, rowExpClosing, pairExp_zero]
  have hbond : bondExp N θ
      = diagonal fun S => (Real.exp (θ * ∑ j, rowSpin S j) : ℂ) := by
    refine Matrix.ext_of_mulVec_single fun T => ?_
    rw [bondExp_mulVec]
    funext S
    rw [mulVec_diagonal]
  have hterm : ∀ S : Finset (Fin N), (-1 : ℝ) ^ S.card * Real.exp (θ * ∑ j, rowSpin S j)
      = (∏ _j ∈ S, -Real.exp (-θ)) * ∏ _j ∈ univ \ S, Real.exp θ := by
    intro S
    have h1 : ∑ j, rowSpin S j = ((univ \ S).card : ℝ) - S.card := by
      have hout : ∑ j ∈ univ \ S, rowSpin S j = (univ \ S).card := by
        have h : ∀ j ∈ univ \ S, rowSpin S j = 1 := fun j hj => by
          unfold rowSpin
          exact ite_eq_right (mem_sdiff.mp hj).2
        rw [sum_congr rfl h]
        simp
      have hin : ∑ j ∈ S, rowSpin S j = -(S.card : ℝ) := by
        have h : ∀ j ∈ S, rowSpin S j = -1 := fun j hj => by
          unfold rowSpin
          exact ite_eq_left hj
        rw [sum_congr rfl h]
        simp
      rw [← sum_sdiff (subset_univ S), hout, hin, ← sub_eq_add_neg]
    rw [h1, prod_const, prod_const, neg_pow (Real.exp (-θ)), ← Real.exp_natCast_mul,
      ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have htr : (parity N * fockTransferClosing N s K₁ 0).trace
      = ((transferScale N K₁ * ∏ _j : Fin N, (-Real.exp (-θ) + Real.exp θ) : ℝ) : ℂ) := by
    rw [prod_add, powerset_univ, ← sum_congr rfl fun S _ => hterm S]
    rw [fockTransferClosing, hrow, Matrix.one_mul, Matrix.mul_one, ← hθ, hbond, parity,
      Matrix.mul_smul, diagonal_mul_diagonal, trace_smul, trace_diagonal, smul_eq_mul]
    push_cast
    ring
  rw [htr, ofReal_re]
  refine mul_pos (transferScale_pos hK₁) (prod_pos fun _ _ => ?_)
  have h : Real.exp (-θ) < Real.exp θ := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- The parity of the vacuum and the trace of `P W`, for either closing sign. -/
private theorem vacuum_parity_fockTransferClosing {s : ℕ} (hs : s < 2) (hK₁ : 0 < K₁)
    (hK₂ : 0 ≤ K₂) (h : K₂ < dualCoupling K₁) :
    (parity N * fockTransferClosing N s K₁ K₂).trace.re ≠ 0 := by
  have hε : ∀ k : Fin N, 0 < onsagerEnergy K₁ K₂ (closingMomentum s N k) := fun k =>
    onsagerEnergy_pos_of_lt_dual hK₁ hK₂ h _
  obtain ⟨a, haa, haa', hVa, haP⟩ := exists_fermionModes_closing hK₁ hK₂ hs hε
  obtain ⟨_, σ, _, hσ, _, _, htr⟩ := vacuum_parity_of_ladder
    (posDef_fockTransferClosing s hK₁ K₂) hε haa haa' hVa Fintype.card_finset
    (transferScale_pos hK₁) (det_fockTransferClosing s K₁ K₂) isHermitian_parity
    (parity_mul_self N) (commute_parity_fockTransferClosing s K₁ K₂) haP
  rw [htr, ofReal_re]
  refine mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num)
    (mul_ne_zero (transferScale_pos hK₁).ne' (prod_ne_zero_iff.mpr fun k _ => ?_))
  exact sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith [hε k])).ne'

/-- **Both vacua are even**: `tr (P W) > 0` above the critical temperature. -/
theorem trace_parity_fockTransferClosing_pos {s : ℕ} (hs : s < 2) (hK₁ : 0 < K₁)
    (hK₂ : 0 ≤ K₂) (h : K₂ < dualCoupling K₁) :
    0 < (parity N * fockTransferClosing N s K₁ K₂).trace.re := by
  set f : ℝ → ℝ := fun x => (parity N * fockTransferClosing N s K₁ x).trace.re with hf
  have hcont : Continuous f := by
    have hr : Continuous fun x : ℝ => rowExpClosing N s (x / 2) :=
      (continuous_rowExpClosing s).comp (continuous_id.div_const 2)
    have hW : Continuous fun x => fockTransferClosing N s K₁ x := by
      unfold fockTransferClosing
      exact ((hr.matrix_mul continuous_const).matrix_mul hr).const_smul (transferScale N K₁ : ℂ)
    exact continuous_re.comp (Continuous.matrix_trace (continuous_const.matrix_mul hW))
  by_contra hle
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hK₂ hcont.continuousOn
    ⟨not_lt.mp hle, (trace_parity_fockTransferClosing_zero_pos s hK₁).le⟩
  exact vacuum_parity_fockTransferClosing hs hK₁ hx.1 (hx.2.trans_lt h) hx0

/-- **The even sector**: above the critical temperature the transfer matrix has an eigenvector
that is invariant under spin reversal and has the eigenvalue `λ = c e^(∑_anti ε / 2)`. -/
theorem exists_even_eigenvector_transferMatrix (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂)
    (h : K₂ < dualCoupling K₁) :
    ∃ g : Finset (Fin N) → ℂ, g ≠ 0 ∧ (∀ T, g Tᶜ = g T)
      ∧ transferMatrix N K₁ K₂ *ᵥ g = (onsagerEigenvalue N K₁ K₂ : ℂ) • g := by
  have hε : ∀ k : Fin N, 0 < onsagerEnergy K₁ K₂ (closingMomentum 1 N k) := fun k =>
    onsagerEnergy_pos_of_lt_dual hK₁ hK₂ h _
  obtain ⟨a, haa, haa', hVa, haP⟩ := exists_fermionModes_closing hK₁ hK₂ one_lt_two hε
  have hpos := posDef_fockTransferClosing (N := N) 1 hK₁ K₂
  obtain ⟨ψ, σ, hψ0, hσ, hPψ, hVψ, htr⟩ := vacuum_parity_of_ladder hpos hε haa haa' hVa
    Fintype.card_finset (transferScale_pos hK₁) (det_fockTransferClosing 1 K₁ K₂)
    isHermitian_parity (parity_mul_self N) (commute_parity_fockTransferClosing 1 K₁ K₂) haP
  have hσ1 : σ = 1 := by
    refine hσ.resolve_right fun hσ => ?_
    have hp := trace_parity_fockTransferClosing_pos (N := N) one_lt_two hK₁ hK₂ h
    have h0 : 0 ≤ transferScale N K₁ * ∏ k : Fin N,
        (Real.exp (onsagerEnergy K₁ K₂ (closingMomentum 1 N k) / 2)
          - Real.exp (-(onsagerEnergy K₁ K₂ (closingMomentum 1 N k) / 2))) :=
      mul_nonneg (transferScale_pos hK₁).le (prod_nonneg fun k _ => sub_nonneg.mpr
        (Real.exp_le_exp.mpr (by linarith [hε k])))
    rw [htr, ofReal_re, hσ, neg_one_mul] at hp
    linarith
  rw [hσ1, ofReal_one, one_smul] at hPψ
  -- the vacuum is even, so it comes from a function of the row that is invariant under reversal
  set g : Finset (Fin N) → ℂ := (2 ^ N : ℂ)⁻¹ • (charMatrix N *ᵥ ψ) with hg
  have hHg : charMatrix N *ᵥ g = ψ := by
    rw [hg, mulVec_smul, mulVec_mulVec, charMatrix_mul_self, smul_mulVec, one_mulVec,
      inv_smul_smul₀ (pow_ne_zero _ two_ne_zero)]
  have hginv : ∀ T, g Tᶜ = g T := fun T => by
    have hψ : ∀ S : Finset (Fin N), (-1) ^ S.card * ψ S = ψ S := fun S => by
      rw [← parity_mulVec, hPψ]
    simp only [hg, Pi.smul_apply, charMatrix_mulVec_apply]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    rw [rowChar_comm, rowChar_compl, rowChar_comm]
    push_cast
    linear_combination (rowChar T S : ℂ) * hψ S
  refine ⟨g, fun h0 => hψ0 (by rw [← hHg, h0, mulVec_zero]), hginv, ?_⟩
  refine charMatrix_mulVec_injective N ?_
  have hW := fockTransferClosing_mulVec_charMatrix 1 hK₁ K₂ (g := g)
    (fun T => by rw [hginv, neg_one_sq, one_mul])
  rw [hHg, hVψ] at hW
  simp only [mulVec_smul, hHg, ← hW, onsagerEigenvalue, antiMomentum_eq]

/-- **The odd sector**: an eigenvector of the transfer matrix that changes sign under spin
reversal has an eigenvalue of at most `c e^(∑_per ε / 2 - ε(0))`. -/
theorem le_of_odd_eigenvector_transferMatrix (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂)
    (h : K₂ < dualCoupling K₁) {ν : ℝ} {g : Finset (Fin N) → ℂ} (hg : g ≠ 0)
    (hodd : ∀ T, g Tᶜ = -g T) (hV : transferMatrix N K₁ K₂ *ᵥ g = (ν : ℂ) • g) :
    ν ≤ transferScale N K₁
      * Real.exp ((∑ k, onsagerEnergy K₁ K₂ (closingMomentum 0 N k)) / 2
        - onsagerEnergy K₁ K₂ 0) := by
  have hε : ∀ k : Fin N, 0 < onsagerEnergy K₁ K₂ (closingMomentum 0 N k) := fun k =>
    onsagerEnergy_pos_of_lt_dual hK₁ hK₂ h _
  obtain ⟨a, haa, haa', hVa, haP⟩ := exists_fermionModes_closing hK₁ hK₂ two_pos hε
  have hodd' : ∀ T, g Tᶜ = (-1) ^ 1 * g T := fun T => by rw [pow_one, neg_one_mul, hodd]
  refine le_of_odd_eigenvector_of_ladder (posDef_fockTransferClosing 0 hK₁ K₂) hε haa haa' hVa
    Fintype.card_finset (transferScale_pos hK₁) (det_fockTransferClosing 0 K₁ K₂)
    isHermitian_parity (parity_mul_self N) (commute_parity_fockTransferClosing 0 K₁ K₂) haP
    (trace_parity_fockTransferClosing_pos two_pos hK₁ hK₂ h) (fun k => ?_)
    (φ := charMatrix N *ᵥ g) (fun h0 => hg ?_) ?_ ?_
  · rw [onsagerEnergy_zero]
    exact two_mul_abs_le_onsagerEnergy hK₁ hK₂ _
  · exact charMatrix_mulVec_injective N (h0.trans (mulVec_zero _).symm)
  · funext S
    rw [parity_mulVec, neg_one_pow_mul_charMatrix_mulVec_of_compl hodd', pow_one, neg_one_mul,
      Pi.neg_apply]
  · rw [fockTransferClosing_mulVec_charMatrix 0 hK₁ K₂ (by simpa using hodd'), hV, mulVec_smul]

end PhysicsMath.StatisticalMechanics.IsingModel
