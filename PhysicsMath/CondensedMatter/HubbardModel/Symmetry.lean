module

public import PhysicsMath.CondensedMatter.HubbardModel.Basic
public import PhysicsMath.Mathematics.PauliMatrices

/-!
# Conserved quantities of the Hubbard model: particle numbers and the total spin

The Hamiltonian conserves the numbers `N_↑`, `N_↓` of electrons and the total spin
`S^a = ½ ∑_x c†_x σ^a c_x`. The components of `S` obey the algebra of angular momentum: neither
the hopping nor the interaction singles out a direction of the spin.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main definitions
- `electronSpin a`: the component `a = 0, 1, 2` of the total spin
- `electronSpinSq`: `S² = ∑_a S^a S^a`
- `spinRaise`, `spinLower`: `S^± = S^x ± i S^y`

## Main results
- `commute_hubbard_spinNumber`, `commute_hubbard_electronSpin`, `commute_hubbard_electronSpinSq`
- `electronSpin_lie₀₁`, `electronSpin_lie₁₂`, `electronSpin_lie₂₀`
- `electronSpinSq_eq_lower_mul_raise`: `S² = S^- S^+ + S^z (S^z + 1)`
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.Mathematics

variable {N : ℕ}

/-! ### The interaction -/

/-- The number `n_x` of electrons at the site `x`. -/
def siteDensity (x : Fin N) : HubbardOp N := density (x, 0) + density (x, 1)

theorem siteDensity_eq_dGamma (x : Fin N) :
    siteDensity x
      = dGamma electron (Matrix.single x x (1 : ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have h : ∀ p q : Fin N × Fin 2,
      (Matrix.single x x (1 : ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) p q
        = if q = p then (if p.1 = x then 1 else 0) else 0 := by
    rintro ⟨u, σ⟩ ⟨v, τ⟩
    simp only [kronecker_apply, Matrix.one_apply, Matrix.single_apply, Prod.mk.injEq]
    by_cases h1 : x = u <;> by_cases h2 : x = v <;> by_cases h3 : σ = τ <;>
      simp [h1, h2, h3, eq_comm]
  simp only [dGamma, h, ite_smul, zero_smul, one_smul, sum_ite_eq', mem_univ, ite_true]
  rw [Fintype.sum_prod_type, sum_eq_single x]
  · simp only [ite_true, Fin.sum_univ_two, siteDensity, density]
  · intro y _ hy
    simp [hy]
  · simp

theorem commute_siteDensity_spinBilinear (x : Fin N) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (siteDensity x) (spinBilinear B) := by
  rw [siteDensity_eq_dGamma]
  refine isAnticommuting_electron.commute_dGamma ?_
  rw [commute_iff_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

/-- `n_{x↑} n_{x↓} = (n_x² - n_x) / 2`. -/
theorem density_mul_density_eq (x : Fin N) :
    density (x, 0) * density (x, 1)
      = (2⁻¹ : ℂ) • (siteDensity x * siteDensity x - siteDensity x) := by
  have h0 : density (x, 0) * density (x, 0) = density (x, 0) :=
    isAnticommuting_electron.density_mul_self _
  have h1 : density (x, 1) * density (x, 1) = density (x, 1) :=
    isAnticommuting_electron.density_mul_self _
  have hc : density (x, 1) * density (x, 0) = density (x, 0) * density (x, 1) := by
    rw [density_eq_diagonal, density_eq_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  rw [siteDensity, add_mul, mul_add, mul_add, h0, h1, hc]
  module

/-- **The interaction does not single out a direction of the spin.** -/
theorem commute_interaction_spinBilinear (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (interaction N) (spinBilinear B) := by
  refine Commute.sum_left _ _ _ fun x _ => ?_
  rw [density_mul_density_eq]
  have h := commute_siteDensity_spinBilinear x B
  exact ((h.mul_left h).sub_left h).smul_left _

/-- **The Hamiltonian commutes with every sum over the sites of one spin matrix.** -/
theorem commute_hubbard_spinBilinear (t : Matrix (Fin N) (Fin N) ℝ) (U : ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) : Commute (hubbard t U) (spinBilinear B) :=
  (commute_kinetic_spinBilinear t B).add_left
    ((commute_interaction_spinBilinear B).smul_left _)

/-- **The numbers of up and down electrons are conserved.** -/
theorem commute_hubbard_spinNumber (t : Matrix (Fin N) (Fin N) ℝ) (U : ℝ) (σ : Fin 2) :
    Commute (hubbard t U) (spinNumber σ) := by
  rw [spinNumber_eq_spinBilinear]
  exact commute_hubbard_spinBilinear t U _

/-! ### The total spin -/

/-- The component `a` of the total spin, `½ ∑_x c†_x σ^a c_x`. -/
noncomputable def electronSpin (a : Fin 3) : HubbardOp N :=
  spinBilinear ((2⁻¹ : ℂ) • pauliSigma a)

/-- The square `S²` of the total spin. -/
noncomputable def electronSpinSq (N : ℕ) : HubbardOp N := ∑ a, electronSpin a * electronSpin a

theorem isHermitian_electronSpin (a : Fin 3) : (electronSpin a : HubbardOp N).IsHermitian := by
  rw [IsHermitian, electronSpin, spinBilinear, conjTranspose_dGamma, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_smul, conjTranspose_pauliSigma, star_inv₀, star_ofNat]

/-- **The total spin is conserved.** -/
theorem commute_hubbard_electronSpin (t : Matrix (Fin N) (Fin N) ℝ) (U : ℝ) (a : Fin 3) :
    Commute (hubbard t U) (electronSpin a) :=
  commute_hubbard_spinBilinear t U _

theorem commute_hubbard_electronSpinSq (t : Matrix (Fin N) (Fin N) ℝ) (U : ℝ) :
    Commute (hubbard t U) (electronSpinSq N) :=
  Commute.sum_right _ _ _ fun a _ =>
    (commute_hubbard_electronSpin t U a).mul_right (commute_hubbard_electronSpin t U a)

theorem spinBilinear_commutator (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (spinBilinear A : HubbardOp N) * spinBilinear B - spinBilinear B * spinBilinear A
      = spinBilinear (A * B - B * A) := by
  rw [spinBilinear, spinBilinear, isAnticommuting_electron.dGamma_commutator, spinBilinear,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
  congr 1
  ext p q
  simp only [Matrix.sub_apply, kroneckerMap_apply, mul_sub]

theorem spinBilinear_smul (c : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (spinBilinear (c • B) : HubbardOp N) = c • spinBilinear B := by
  simp only [spinBilinear, dGamma, kronecker_smul, Matrix.smul_apply, smul_sum, smul_smul,
    smul_eq_mul]

private theorem electronSpin_lie {a b c : Fin 3}
    (h : pauliSigma a * pauliSigma b - pauliSigma b * pauliSigma a
      = (2 * Complex.I) • pauliSigma c) :
    (electronSpin a : HubbardOp N) * electronSpin b - electronSpin b * electronSpin a
      = Complex.I • electronSpin c := by
  rw [electronSpin, electronSpin, electronSpin, spinBilinear_commutator, ← spinBilinear_smul]
  congr 1
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    ← smul_sub, h, smul_smul, smul_smul]
  congr 1
  ring

/-- `[S^x, S^y] = i S^z`. -/
theorem electronSpin_lie₀₁ :
    (electronSpin 0 : HubbardOp N) * electronSpin 1 - electronSpin 1 * electronSpin 0
      = Complex.I • electronSpin 2 := by
  refine electronSpin_lie ?_
  rw [pauliSigma_zero_mul_one, pauliSigma_one_mul_zero]
  module

/-- `[S^y, S^z] = i S^x`. -/
theorem electronSpin_lie₁₂ :
    (electronSpin 1 : HubbardOp N) * electronSpin 2 - electronSpin 2 * electronSpin 1
      = Complex.I • electronSpin 0 := by
  refine electronSpin_lie ?_
  rw [pauliSigma_one_mul_two, pauliSigma_two_mul_one]
  module

/-- `[S^z, S^x] = i S^y`. -/
theorem electronSpin_lie₂₀ :
    (electronSpin 2 : HubbardOp N) * electronSpin 0 - electronSpin 0 * electronSpin 2
      = Complex.I • electronSpin 1 := by
  refine electronSpin_lie ?_
  rw [pauliSigma_two_mul_zero, pauliSigma_zero_mul_two]
  module

/-! ### Ladder operators -/

/-- `S^z = (N_↑ - N_↓) / 2`. -/
theorem electronSpin_two_eq :
    (electronSpin 2 : HubbardOp N) = (2⁻¹ : ℂ) • (spinNumber 0 - spinNumber 1) := by
  have h : pauliSigma 2 = Matrix.single 0 0 1 - Matrix.single 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma]
  rw [electronSpin, spinBilinear_smul, h, spinNumber_eq_spinBilinear, spinNumber_eq_spinBilinear]
  simp only [spinBilinear, dGamma, kroneckerMap_apply, Matrix.sub_apply, mul_sub, sub_smul,
    sum_sub_distrib]

/-- The raising operator `S^+ = ∑_x c†_{x↑} c_{x↓}`. -/
noncomputable def spinRaise : HubbardOp N := spinBilinear (Matrix.single 0 1 1)

/-- The lowering operator `S^- = ∑_x c†_{x↓} c_{x↑}`. -/
noncomputable def spinLower : HubbardOp N := spinBilinear (Matrix.single 1 0 1)

theorem spinBilinear_single (σ τ : Fin 2) :
    (spinBilinear (Matrix.single σ τ 1) : HubbardOp N)
      = ∑ x, (electron (x, σ))ᴴ * electron (x, τ) := by
  rw [spinBilinear, dGamma, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single σ]
  · rw [sum_eq_single (x, τ)]
    · simp
    · rintro ⟨y, ρ⟩ _ hq
      by_cases h : x = y
      · have : τ ≠ ρ := fun e => hq (by rw [h, e])
        simp [h, this]
      · simp [h]
    · simp
  · intro ρ _ hρ
    exact sum_eq_zero fun q _ => by simp [hρ.symm]
  · simp

private theorem spinBilinear_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (spinBilinear (A + B) : HubbardOp N) = spinBilinear A + spinBilinear B := by
  simp only [spinBilinear, dGamma, kronecker_add, Matrix.add_apply, add_smul, sum_add_distrib]

/-- `S^+ S^- = S^- S^+ + 2 S^z`. -/
theorem spinRaise_mul_spinLower :
    (spinRaise : HubbardOp N) * spinLower = spinLower * spinRaise + (2 : ℂ) • electronSpin 2 := by
  rw [← sub_eq_iff_eq_add', spinRaise, spinLower, spinBilinear_commutator, electronSpin,
    ← spinBilinear_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliSigma]

/-- `S² = S^- S^+ + S^z (S^z + 1)`. -/
theorem electronSpinSq_eq_lower_mul_raise :
    electronSpinSq N = spinLower * spinRaise + electronSpin 2 * electronSpin 2
      + electronSpin 2 := by
  have h0 : (2⁻¹ : ℂ) • pauliSigma 0
      = (2⁻¹ : ℂ) • (Matrix.single 0 1 1 + Matrix.single 1 0 1) := by
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma]
  have h1 : (2⁻¹ : ℂ) • pauliSigma 1
      = (2⁻¹ * Complex.I : ℂ) • (Matrix.single 1 0 1 - Matrix.single 0 1 1) := by
    rw [mul_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma]
  have hx : (electronSpin 0 : HubbardOp N) = (2⁻¹ : ℂ) • (spinRaise + spinLower) := by
    rw [electronSpin, h0, spinBilinear_smul, spinBilinear_add, spinRaise, spinLower]
  have hy : (electronSpin 1 : HubbardOp N) = (2⁻¹ * Complex.I : ℂ) • (spinLower - spinRaise) := by
    rw [electronSpin, h1, spinBilinear_smul, sub_eq_add_neg,
      ← neg_one_smul ℂ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)), spinBilinear_add,
      spinBilinear_smul, neg_one_smul, ← sub_eq_add_neg, spinRaise, spinLower]
  rw [electronSpinSq, Fin.sum_univ_three, hx, hy]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, smul_add,
    smul_sub, smul_smul, spinRaise_mul_spinLower]
  match_scalars <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- A state that is annihilated by `S^+` and has `S^z = m` has the total spin `m`. -/
theorem electronSpinSq_mulVec_of_raise {ψ : ModeSet N → ℂ} {m : ℂ}
    (h1 : spinRaise *ᵥ ψ = 0) (h2 : electronSpin 2 *ᵥ ψ = m • ψ) :
    electronSpinSq N *ᵥ ψ = (m * (m + 1)) • ψ := by
  rw [electronSpinSq_eq_lower_mul_raise, add_mulVec, add_mulVec, ← mulVec_mulVec, h1,
    mulVec_zero, zero_add, ← mulVec_mulVec, h2, mulVec_smul, h2, smul_smul, ← add_smul]
  congr 1
  ring

/-- `S²` commutes with the components of the total spin. -/
theorem commute_electronSpinSq_electronSpin (b : Fin 3) :
    Commute (electronSpinSq N) (electronSpin b) := by
  have key : ∀ X Y : HubbardOp N, X * X * Y - Y * (X * X)
      = X * (X * Y - Y * X) + (X * Y - Y * X) * X := fun X Y => by noncomm_ring
  have swap : ∀ {X Y Z : HubbardOp N}, X * Y - Y * X = Z → Y * X - X * Y = -Z :=
    fun h => by rw [← h, neg_sub]
  rw [commute_iff_eq, ← sub_eq_zero, electronSpinSq, sum_mul, mul_sum, ← sum_sub_distrib]
  simp only [key, Fin.sum_univ_three]
  fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sub_self, electronSpin_lie₀₁,
      electronSpin_lie₁₂, electronSpin_lie₂₀, swap electronSpin_lie₀₁, swap electronSpin_lie₁₂,
      swap electronSpin_lie₂₀, mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul,
      mul_smul_comm, smul_mul_assoc] <;>
    module

/-- The lowering operator does not change the total spin. -/
theorem commute_electronSpinSq_spinLower : Commute (electronSpinSq N) spinLower := by
  have h : (spinLower : HubbardOp N) = electronSpin 0 - Complex.I • electronSpin 1 := by
    have h0 : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ)
        = (2⁻¹ : ℂ) • pauliSigma 0 - Complex.I • (2⁻¹ : ℂ) • pauliSigma 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pauliSigma] <;> ring_nf <;> rw [Complex.I_sq] <;>
        ring
    rw [electronSpin, electronSpin, spinLower, h0, sub_eq_add_neg,
      ← neg_one_smul ℂ (Complex.I • _), spinBilinear_add, smul_smul (-1 : ℂ),
      spinBilinear_smul (-1 * Complex.I), neg_one_mul, neg_smul, ← sub_eq_add_neg]
  rw [h]
  exact (commute_electronSpinSq_electronSpin 0).sub_right
    ((commute_electronSpinSq_electronSpin 1).smul_right _)

end PhysicsMath.CondensedMatter.HubbardModel
