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

## Main results
- `commute_hubbard_spinNumber`, `commute_hubbard_electronSpin`, `commute_hubbard_electronSpinSq`
- `electronSpin_lie₀₁`, `electronSpin_lie₁₂`, `electronSpin_lie₂₀`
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

end PhysicsMath.CondensedMatter.HubbardModel
