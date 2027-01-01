module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Dispersion
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Fock

/-!
# The fermion modes of the transfer matrix

The waves with the momenta `q_k = (2k+s)π/N` turn the linear map `R` of `fockTransferClosing` into
`2×2` matrices with the eigenvalues `e^(±ε(q_k))`. Their eigenvectors give `N` fermion operators
`a_k` with `W a_k = e^(ε(q_k)) a_k W`.

## Physical assumptions
Those of `Transfer`.

## Main definitions
- `closingMomentum`: the momenta `q_k`; `antiMomentum`: the antiperiodic ones

## Main results
- `exists_fermionModes_closing`, `exists_fermionModes`: the operators `a_k`

## References
- T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of many
  fermions*, Rev. Mod. Phys. **36**, 856 (1964)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Matrix Finset Real Complex PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains
open scoped ComplexOrder ComplexConjugate

variable {N : ℕ} {K₁ K₂ : ℝ}

/-- The momenta `q_k = (2k+s)π/N`, which belong to the closing sign `(-1)^s`: periodic for `s = 0`
and antiperiodic for `s = 1`. -/
noncomputable def closingMomentum (s N : ℕ) (k : Fin N) : ℝ := (2 * k + s) * π / N

/-- The phase `z_k = e^(i q_k)` of the momentum `q_k = (2k+s)π/N`. -/
noncomputable def closingPhase (s N : ℕ) (k : Fin N) : ℂ := exp (closingMomentum s N k * I)

/-- The **antiperiodic momenta** `q_k = (2k+1)π/N`. -/
noncomputable def antiMomentum (N : ℕ) (k : Fin N) : ℝ := (2 * k + 1) * π / N

/-- The phase `z_k = e^(i q_k)`. -/
noncomputable def antiPhase (N : ℕ) (k : Fin N) : ℂ := exp (antiMomentum N k * I)

theorem antiMomentum_eq (k : Fin N) : antiMomentum N k = closingMomentum 1 N k := by
  rw [antiMomentum, closingMomentum, Nat.cast_one]

theorem antiPhase_eq (k : Fin N) : antiPhase N k = closingPhase 1 N k := by
  rw [antiPhase, closingPhase, antiMomentum_eq]

theorem cos_antiMomentum_ne_one (k : Fin N) : Real.cos (antiMomentum N k) ≠ 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast k.pos
  have hk : (2 * (k : ℝ) + 1) < 2 * N := by
    have h : 2 * (k : ℕ) + 1 < 2 * N := by
      have := k.isLt
      omega
    exact_mod_cast h
  have h0 : 0 < antiMomentum N k := by
    unfold antiMomentum
    positivity
  have h2 : antiMomentum N k < 2 * π := by
    rw [antiMomentum, div_lt_iff₀ hN]
    nlinarith [pi_pos]
  rw [Ne, Real.cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) h2]
  exact h0.ne'

theorem conj_closingPhase_mul_self (s : ℕ) (k : Fin N) :
    conj (closingPhase s N k) * closingPhase s N k = 1 := by
  rw [closingPhase, ← exp_conj, map_mul, conj_ofReal, conj_I, ← Complex.exp_add, mul_neg,
    neg_add_cancel, Complex.exp_zero]

theorem closingPhase_add_conj (s : ℕ) (k : Fin N) :
    closingPhase s N k + conj (closingPhase s N k)
      = 2 * (Real.cos (closingMomentum s N k) : ℂ) := by
  rw [closingPhase, add_conj, exp_ofReal_mul_I_re]
  push_cast
  ring

/-- `z_k = ζ^(2k+s)` with the primitive root `ζ = e^(2πi / 2N)`. -/
theorem closingPhase_eq_pow (s : ℕ) (k : Fin N) :
    closingPhase s N k = exp (2 * π * I / (2 * N : ℕ)) ^ (2 * (k : ℕ) + s) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  rw [closingPhase, ← Complex.exp_natCast_mul, closingMomentum]
  congr 1
  push_cast
  field_simp

theorem closingPhase_pow_card (s : ℕ) (k : Fin N) : closingPhase s N k ^ N = (-1) ^ s := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  have h : (N : ℂ) * (closingMomentum s N k * I)
      = (k : ℕ) * (2 * π * I) + (s : ℕ) * (π * I) := by
    rw [closingMomentum]
    push_cast
    field_simp
  rw [closingPhase, ← Complex.exp_natCast_mul, h, Complex.exp_add, exp_nat_mul_two_pi_mul_I,
    one_mul, Complex.exp_natCast_mul, exp_pi_mul_I]

/-- Waves with different momenta are orthogonal. -/
theorem sum_closingPhase_pow_mul_conj {s : ℕ} (hs : s < 2) {k l : Fin N} (h : k ≠ l) :
    ∑ j : Fin N, closingPhase s N k ^ (j : ℕ) * conj (closingPhase s N l ^ (j : ℕ)) = 0 := by
  have hN : 2 * N ≠ 0 := by
    have := k.pos
    omega
  have hw : closingPhase s N k * conj (closingPhase s N l) ≠ 1 := by
    intro hw
    apply h
    have heq : closingPhase s N k = closingPhase s N l := by
      have h1 := congrArg (· * closingPhase s N l) hw
      simpa only [mul_assoc, conj_closingPhase_mul_self, mul_one, one_mul] using h1
    rw [closingPhase_eq_pow, closingPhase_eq_pow] at heq
    have h2 := (Complex.isPrimitiveRoot_exp _ hN).pow_inj (by have := k.isLt; omega)
      (by have := l.isLt; omega) heq
    exact Fin.ext (by omega)
  have hwN : (closingPhase s N k * conj (closingPhase s N l)) ^ N = 1 := by
    rw [mul_pow, ← map_pow, closingPhase_pow_card, closingPhase_pow_card, map_pow, map_neg,
      map_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [map_pow, ← mul_pow]
  rw [Fin.sum_univ_eq_sum_range (fun j => (closingPhase s N k * conj (closingPhase s N l)) ^ j),
    geom_sum_eq hw, hwN, sub_self, zero_div]

/-- The coefficients of the wave with the amplitudes `u 0` on the `a_j` and `u 1` on the
`b_j`. -/
def waveVec (z : ℂ) (u : Fin 2 → ℂ) : Fin N ⊕ Fin N → ℂ :=
  Sum.elim (fun j => u 0 * z ^ (j : ℕ)) fun j => u 1 * z ^ (j : ℕ)

/-- The action of `e^(θ H₂)` on the amplitudes of a wave. -/
noncomputable def rowBlock (θ : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cosh (2 * θ) : ℂ), I * Real.sinh (2 * θ) * conj z;
    -(I * Real.sinh (2 * θ) * z), (Real.cosh (2 * θ) : ℂ)]

/-- The action of `e^(θ H₁)` on the amplitudes of a wave. -/
noncomputable def bondBlock (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cosh (2 * θ) : ℂ), -(I * Real.sinh (2 * θ));
    I * Real.sinh (2 * θ), (Real.cosh (2 * θ) : ℂ)]

/-- The action of `R` on the amplitudes of a wave. -/
noncomputable def momentumMatrix (K₁ K₂ : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rowBlock (K₂ / 2) z * bondBlock (dualCoupling K₁) * rowBlock (K₂ / 2) z

theorem pairRotate_row_waveVec [NeZero N] (s : ℕ) (θ : ℝ) (k : Fin N) (u : Fin 2 → ℂ) :
    pairRotate (rowPairs N) (closingSign s) θ (waveVec (closingPhase s N k) u)
      = waveVec (closingPhase s N k) (rowBlock θ (closingPhase s N k) *ᵥ u) := by
  set z := closingPhase s N k with hz
  -- the wave returns to itself up to the closing sign
  have hshift : ∀ j : Fin N,
      z ^ ((j + 1 : Fin N) : ℕ) = closingSign s j * z ^ (j : ℕ) * z := by
    intro j
    have hval : ((j + 1 : Fin N) : ℕ) = (j.val + 1) % N := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    unfold closingSign
    split_ifs with hj
    · have h1 : j.val + 1 = N := by
        have h0 : (j.val + 1) % N = 0 := by rw [← hval, hj, Fin.val_zero]
        refine le_antisymm j.isLt (not_lt.mp fun hlt => ?_)
        rw [Nat.mod_eq_of_lt hlt] at h0
        exact Nat.succ_ne_zero _ h0
      rw [hj, Fin.val_zero, pow_zero, ofReal_pow, ofReal_neg, ofReal_one, mul_assoc, ← pow_succ,
        h1, hz, closingPhase_pow_card, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    · have h1 : j.val + 1 < N := by
        refine lt_of_le_of_ne j.isLt fun h => hj (Fin.ext ?_)
        rw [hval, show j.val + 1 = N from h, Nat.mod_self, Fin.val_zero]
      rw [ofReal_one, one_mul, ← pow_succ, hval, Nat.mod_eq_of_lt h1]
  have hzz : conj z * z = 1 := conj_closingPhase_mul_self s k
  funext x
  obtain ⟨y, rfl⟩ := (rowPairs N).surjective x
  have h0 : ∀ j, rowPairs N (.inl j) = .inl (j + 1) := fun j => rfl
  have h1 : ∀ j : Fin N, rowPairs N (.inr j) = .inr j := fun j => rfl
  rcases y with j | j
  · rw [pairRotate_inl]
    simp only [h0, h1, waveVec, Sum.elim_inl, Sum.elim_inr, hshift, rowBlock, mulVec, dotProduct,
      Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    linear_combination
      (-(I * (closingSign s j : ℂ) * (Real.sinh (2 * θ) : ℂ) * u 1 * z ^ (j : ℕ))) * hzz
  · rw [pairRotate_inr]
    have hτ : (closingSign s j : ℂ) * closingSign s j = 1 := by
      exact_mod_cast closingSign_mul_self s j
    simp only [h0, h1, waveVec, Sum.elim_inl, Sum.elim_inr, hshift, rowBlock, mulVec, dotProduct,
      Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    linear_combination (-(I * (Real.sinh (2 * θ) : ℂ) * u 0 * z ^ (j : ℕ) * z)) * hτ

theorem pairRotate_bond_waveVec (θ : ℝ) (z : ℂ) (u : Fin 2 → ℂ) :
    pairRotate (Equiv.sumComm (Fin N) (Fin N)) (fun _ => (1 : ℝ)) θ (waveVec z u)
      = waveVec z (bondBlock θ *ᵥ u) := by
  funext x
  obtain ⟨y, rfl⟩ := (Equiv.sumComm (Fin N) (Fin N)).surjective x
  rcases y with j | j
  · rw [pairRotate_inl]
    simp only [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, waveVec, Sum.elim_inl,
      Sum.elim_inr, bondBlock, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, ofReal_one, mul_one]
    ring
  · rw [pairRotate_inr]
    simp only [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, waveVec, Sum.elim_inl,
      Sum.elim_inr, bondBlock, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, ofReal_one, mul_one]
    ring

theorem fockRotate_waveVec [NeZero N] (s : ℕ) (k : Fin N) (u : Fin 2 → ℂ) :
    fockRotateClosing N s K₁ K₂ (waveVec (closingPhase s N k) u)
      = waveVec (closingPhase s N k) (momentumMatrix K₁ K₂ (closingPhase s N k) *ᵥ u) := by
  simp only [fockRotateClosing, LinearMap.comp_apply, pairRotate_row_waveVec,
    pairRotate_bond_waveVec, momentumMatrix, mulVec_mulVec, Matrix.mul_assoc]

/-- `e^(ε(q))` is an eigenvalue of the momentum matrix. -/
theorem exists_momentumMatrix_eigenvector (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (s : ℕ) (k : Fin N) :
    ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ momentumMatrix K₁ K₂ (closingPhase s N k) *ᵥ u
      = (Real.exp (onsagerEnergy K₁ K₂ (closingMomentum s N k)) : ℂ) • u := by
  set z := closingPhase s N k with hz
  set e := onsagerEnergy K₁ K₂ (closingMomentum s N k) with he
  set M := momentumMatrix K₁ K₂ z with hM
  have hzz : conj z * z = 1 := conj_closingPhase_mul_self s k
  have h2 : 2 * (K₂ / 2) = K₂ := by ring
  have hdet : M.det = 1 := by
    have hrow : (rowBlock (K₂ / 2) z).det = 1 := by
      have hc : (Real.cosh K₂ : ℂ) ^ 2 - (Real.sinh K₂ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cosh_sq_sub_sinh_sq K₂
      rw [rowBlock, det_fin_two_of, h2]
      linear_combination hc + (Real.sinh K₂ : ℂ) ^ 2 * conj z * z * I_mul_I
        - (Real.sinh K₂ : ℂ) ^ 2 * hzz
    have hbond : (bondBlock (dualCoupling K₁)).det = 1 := by
      have hc : (Real.cosh (2 * dualCoupling K₁) : ℂ) ^ 2
          - (Real.sinh (2 * dualCoupling K₁) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cosh_sq_sub_sinh_sq (2 * dualCoupling K₁)
      rw [bondBlock, det_fin_two_of]
      linear_combination hc + (Real.sinh (2 * dualCoupling K₁) : ℂ) ^ 2 * I_mul_I
    rw [hM, momentumMatrix, det_mul, det_mul, hrow, hbond, one_mul, one_mul]
  have htr : M 0 0 + M 1 1 = (2 * Real.cosh e : ℝ) := by
    have hc : (Real.cosh K₂ : ℂ) ^ 2 + (Real.sinh K₂ : ℂ) ^ 2 = Real.cosh (2 * K₂) := by
      exact_mod_cast (Real.cosh_two_mul K₂).symm
    have hsh : 2 * (Real.sinh K₂ : ℂ) * Real.cosh K₂ = Real.sinh (2 * K₂) := by
      exact_mod_cast (Real.sinh_two_mul K₂).symm
    have hcos : z + conj z = 2 * (Real.cos (closingMomentum s N k) : ℂ) :=
      closingPhase_add_conj s k
    have harg : (Real.cosh e : ℂ) = Real.cosh (2 * dualCoupling K₁) * Real.cosh (2 * K₂)
        - Real.sinh (2 * dualCoupling K₁) * Real.sinh (2 * K₂)
          * Real.cos (closingMomentum s N k) := by
      rw [he, cosh_onsagerEnergy hK₁ hK₂, dispersionArg]
      push_cast
      ring
    rw [hM, momentumMatrix, rowBlock, bondBlock, h2]
    simp only [mul_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    set c : ℂ := (Real.cosh K₂ : ℂ)
    set t : ℂ := (Real.sinh K₂ : ℂ)
    set C : ℂ := (Real.cosh (2 * dualCoupling K₁) : ℂ)
    set S : ℂ := (Real.sinh (2 * dualCoupling K₁) : ℂ)
    rw [show ((2 * Real.cosh e : ℝ) : ℂ) = 2 * (Real.cosh e : ℂ) by push_cast; ring, harg]
    linear_combination 2 * C * hc + 2 * C * t ^ 2 * hzz
      - 2 * C * t ^ 2 * conj z * z * I_mul_I + 2 * S * c * t * (z + conj z) * I_mul_I
      - 2 * S * c * t * hcos - 2 * S * (Real.cos (closingMomentum s N k) : ℂ) * hsh
  have hzero : (M - (Real.exp e : ℂ) • 1).det = 0 := by
    have hexp : (Real.exp e : ℂ) * Real.exp (-e) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
    have hcosh : ((2 * Real.cosh e : ℝ) : ℂ) = Real.exp e + Real.exp (-e) := by
      rw [Real.cosh_eq]
      push_cast
      ring
    rw [det_fin_two] at hdet ⊢
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, ne_eq,
      Fin.reduceEq, not_false_eq_true, one_apply_ne, mul_zero, sub_zero]
    linear_combination hdet - (Real.exp e : ℂ) * (htr.trans hcosh) - hexp
  obtain ⟨u, hu0, hu⟩ := exists_mulVec_eq_zero_iff.mpr hzero
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hu
  exact ⟨u, hu0, hu⟩

/-- **The fermion modes of the transfer matrix** for either closing sign, if all energies are
positive: operators that satisfy the canonical anticommutation relations and raise the eigenvalues
of `W` by `e^(ε(q_k))`. -/
theorem exists_fermionModes_closing [NeZero N] (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) {s : ℕ} (hs : s < 2)
    (hεpos : ∀ k : Fin N, 0 < onsagerEnergy K₁ K₂ (closingMomentum s N k)) :
    ∃ a : Fin N → Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ,
      (∀ k l, a k * a l + a l * a k = 0)
      ∧ (∀ k l, a k * (a l)ᴴ + (a l)ᴴ * a k = if k = l then 1 else 0)
      ∧ (∀ k, fockTransferClosing N s K₁ K₂ * a k
          = (Real.exp (onsagerEnergy K₁ K₂ (closingMomentum s N k)) : ℂ)
            • (a k * fockTransferClosing N s K₁ K₂))
      ∧ ∀ k, a k * parity N = -(parity N * a k) := by
  set ε := fun k => onsagerEnergy K₁ K₂ (closingMomentum s N k) with hε
  -- eigenvectors normalized to `|u 0|² + |u 1|² = 1 / 2N`
  have hu : ∀ k : Fin N, ∃ u : Fin 2 → ℂ,
      momentumMatrix K₁ K₂ (closingPhase s N k) *ᵥ u = (Real.exp (ε k) : ℂ) • u
        ∧ 2 * N * (u 0 * conj (u 0) + u 1 * conj (u 1)) = 1 := by
    intro k
    obtain ⟨u, hu0, hu⟩ := exists_momentumMatrix_eigenvector hK₁ hK₂ s k
    set r : ℝ := 2 * N * (normSq (u 0) + normSq (u 1)) with hr
    have hrpos : 0 < r := by
      have h : 0 < normSq (u 0) + normSq (u 1) := by
        refine lt_of_le_of_ne (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) fun h => hu0 ?_
        have h0 := (add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _)).mp h.symm
        funext i
        fin_cases i
        · exact normSq_eq_zero.mp h0.1
        · exact normSq_eq_zero.mp h0.2
      have : (0 : ℝ) < N := by exact_mod_cast k.pos
      positivity
    refine ⟨((√r)⁻¹ : ℝ) • u, ?_, ?_⟩
    · rw [mulVec_smul, hu, smul_comm]
    · have hsq : ((√r : ℝ) : ℂ)⁻¹ * ((√r : ℝ) : ℂ)⁻¹ = (r : ℂ)⁻¹ := by
        rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt hrpos.le]
      have hr' : (r : ℂ) = 2 * N * (u 0 * conj (u 0) + u 1 * conj (u 1)) := by
        rw [hr, mul_conj, mul_conj]
        push_cast
        ring
      simp only [Pi.smul_apply, real_smul, map_mul, ofReal_inv, map_inv₀, conj_ofReal]
      calc 2 * (N : ℂ) * ((√r : ℂ)⁻¹ * u 0 * ((√r : ℂ)⁻¹ * conj (u 0))
              + (√r : ℂ)⁻¹ * u 1 * ((√r : ℂ)⁻¹ * conj (u 1)))
          = (√r : ℂ)⁻¹ * (√r : ℂ)⁻¹ * (2 * N * (u 0 * conj (u 0) + u 1 * conj (u 1))) := by ring
        _ = 1 := by rw [hsq, ← hr', inv_mul_cancel₀ (ofReal_ne_zero.mpr hrpos.ne')]
  choose u hu hnorm using hu
  set v := fun k => waveVec (N := N) (closingPhase s N k) (u k) with hv
  set a := fun k => majoranaLin majorana (v k) with ha
  have hcl := isCliffordFamily_majorana (N := N)
  have hVa : ∀ k, fockTransferClosing N s K₁ K₂ * a k
      = (Real.exp (ε k) : ℂ) • (a k * fockTransferClosing N s K₁ K₂) := by
    intro k
    have hsmul : majoranaLin majorana (fockRotateClosing N s K₁ K₂ (v k))
        = (Real.exp (ε k) : ℂ) • a k := by
      have h : fockRotateClosing N s K₁ K₂ (v k) = (Real.exp (ε k) : ℂ) • v k := by
        rw [hv]
        simp only [fockRotate_waveVec, hu]
        funext x
        rcases x with j | j <;>
          simp only [waveVec, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [h, ha]
      simp only [majoranaLin, smul_sum, Pi.smul_apply, smul_eq_mul, smul_smul]
    rw [ha, fockTransferClosing_mul_majoranaLin s, hsmul, Matrix.smul_mul]
  refine ⟨a, ?_, ?_, hVa, ?_⟩
  · intro k l
    have h := hcl.majoranaLin_anticomm (v k) (v l)
    set t := 2 * ∑ x, v k x * v l x with ht
    -- the anticommutator is a number, and `W` multiplies it by `e^(ε_k + ε_l) ≠ 1`
    have ht0 : t = 0 := by
      have hcomm : fockTransferClosing N s K₁ K₂ * (a k * a l + a l * a k)
          = ((Real.exp (ε k) : ℂ) * Real.exp (ε l))
            • ((a k * a l + a l * a k) * fockTransferClosing N s K₁ K₂) := by
        have h2 : ∀ i j, fockTransferClosing N s K₁ K₂ * (a i * a j)
            = ((Real.exp (ε i) : ℂ) * Real.exp (ε j))
              • (a i * a j * fockTransferClosing N s K₁ K₂) := fun i j => by
          rw [← Matrix.mul_assoc, hVa, Matrix.smul_mul, Matrix.mul_assoc, hVa, Matrix.mul_smul,
            smul_smul, Matrix.mul_assoc]
        rw [Matrix.mul_add, h2, h2, mul_comm (Real.exp (ε l) : ℂ), Matrix.add_mul, smul_add]
      rw [ha] at hcomm
      simp only [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        smul_smul] at hcomm
      have hW : fockTransferClosing N s K₁ K₂ ≠ 0 := by
        intro h0
        have hpos := (posDef_fockTransferClosing (N := N) s hK₁ K₂).det_pos
        rw [h0, Matrix.det_zero] at hpos
        exact lt_irrefl _ hpos
      have hc := smul_left_injective ℂ hW hcomm
      have hne : (Real.exp (ε k) : ℂ) * Real.exp (ε l) ≠ 1 := by
        rw [← ofReal_mul, ← Real.exp_add, Ne, ofReal_eq_one, Real.exp_eq_one_iff]
        exact (add_pos (hεpos k) (hεpos l)).ne'
      have h0 : t * (1 - (Real.exp (ε k) : ℂ) * Real.exp (ε l)) = 0 := by
        linear_combination hc
      exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne.symm)
    rw [ha]
    simp only [h, ht0, zero_smul]
  · intro k l
    have h := hcl.majoranaLin_anticomm (v k) (star (v l))
    rw [ha]
    simp only [hcl.conjTranspose_majoranaLin, h]
    have hsum : 2 * ∑ x, v k x * star (v l) x = if k = l then 1 else 0 := by
      have hfac : ∑ x, v k x * star (v l) x
          = (u k 0 * conj (u l 0) + u k 1 * conj (u l 1))
            * ∑ j : Fin N, closingPhase s N k ^ (j : ℕ) * conj (closingPhase s N l ^ (j : ℕ)) := by
        rw [Fintype.sum_sum_type, add_mul, mul_sum, mul_sum]
        congr 1 <;> refine sum_congr rfl fun j _ => ?_ <;>
        · simp only [hv, waveVec, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Complex.star_def,
            map_mul]
          ring
      rw [hfac]
      split_ifs with hkl
      · subst hkl
        have h1 : ∀ j : Fin N,
            closingPhase s N k ^ (j : ℕ) * conj (closingPhase s N k ^ (j : ℕ)) = 1 := fun j => by
          rw [map_pow, ← mul_pow, mul_comm, conj_closingPhase_mul_self, one_pow]
        simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        linear_combination hnorm k
      · rw [sum_closingPhase_pow_mul_conj hs hkl, mul_zero, mul_zero]
    rw [hsum]
    split_ifs <;> simp
  · intro k
    simp only [ha, majoranaLin, sum_mul, mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      majorana_mul_parity, smul_neg, sum_neg_distrib]

/-- **The fermion modes of the transfer matrix** of the even sector. -/
theorem exists_fermionModes [NeZero N] (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) :
    ∃ a : Fin N → Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ,
      (∀ k l, a k * a l + a l * a k = 0)
      ∧ (∀ k l, a k * (a l)ᴴ + (a l)ᴴ * a k = if k = l then 1 else 0)
      ∧ (∀ k, fockTransfer N K₁ K₂ * a k
          = (Real.exp (onsagerEnergy K₁ K₂ (antiMomentum N k)) : ℂ)
            • (a k * fockTransfer N K₁ K₂))
      ∧ ∀ k, a k * parity N = -(parity N * a k) := by
  simp only [fockTransfer, antiMomentum_eq]
  exact exists_fermionModes_closing hK₁ hK₂ one_lt_two fun k =>
    onsagerEnergy_pos hK₁ hK₂ (antiMomentum_eq k ▸ cos_antiMomentum_ne_one k)

end PhysicsMath.StatisticalMechanics.IsingModel
