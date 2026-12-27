module

public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Eigenfunctions

/-!
# Fluctuations of position and momentum in the stationary states

With `x = ℓ (a + a†)/√2` and `p = iħ (a† - a)/(√2 ℓ)`, the means of `x` and `p` in `φₙ` vanish,
`⟨x²⟩ = (ħ/(mω)) (n + 1/2)` and `⟨p²⟩ = mωħ (n + 1/2)`. So `Δx Δp = ħ (n + 1/2)`; the ground
state, a Gaussian, attains Heisenberg's bound `ħ/2`.

## Physical input
The oscillator of `HarmonicOscillator/Basic.lean`.

## Main results
- `positionOp_eq_ladder`, `momentumOp_eq_ladder`
- `norm_sq_positionOp_eigenfunction`, `norm_sq_momentumOp_eigenfunction`
- `variance_position_eigenfunction`, `variance_momentum_eigenfunction`
- `uncertainty_eigenfunction`, `uncertainty_groundState`

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.3
-/

@[expose] public section

open MeasureTheory SchwartzMap
open scoped InnerProductSpace ComplexConjugate SchwartzMap

namespace PhysicsMath.QuantumMechanics.HarmonicOscillator

open Unbounded

variable (o : Oscillator)

/-- `x = ℓ (a + a†)/√2`. -/
theorem positionOp_eq_ladder (f : 𝓢(ℝ, ℂ)) :
    positionOp f = ((o.length : ℂ) / Real.sqrt 2) • (loweringOp o f + raisingOp o f) := by
  have hs : ((Real.sqrt 2 : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hs2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hl : ((o.length : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr o.length_pos.ne'
  simp only [loweringOp, raisingOp, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply]
  match_scalars <;> field_simp
  · linear_combination hs2
  · ring

/-- `p = iħ (a† - a)/(√2 ℓ)`. -/
theorem momentumOp_eq_ladder (f : 𝓢(ℝ, ℂ)) :
    momentumOp o f = (Complex.I * o.hbar / (Real.sqrt 2 * o.length))
      • (raisingOp o f - loweringOp o f) := by
  have hs : ((Real.sqrt 2 : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hs2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hl : ((o.length : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr o.length_pos.ne'
  simp only [momentumOp, loweringOp, raisingOp, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply]
  match_scalars <;> field_simp
  · linear_combination -(o.hbar : ℂ) * hs2
  · ring

private theorem inner_eigenfunction_of_ne {m n : ℕ} (h : m ≠ n) :
    ⟪toL2 (eigenfunction o m), toL2 (eigenfunction o n)⟫_ℂ = 0 :=
  (orthonormal_eigenfunction o).inner_eq_zero h

/-- `⟨φₙ, a φₙ⟩ = 0`. -/
theorem inner_loweringOp_eigenfunction (n : ℕ) :
    ⟪toL2 (eigenfunction o n), toL2 (loweringOp o (eigenfunction o n))⟫_ℂ = 0 := by
  cases n with
  | zero => rw [loweringOp_eigenfunction_zero, map_zero, inner_zero_right]
  | succ n =>
    rw [loweringOp_eigenfunction_succ, map_smul, inner_smul_right,
      inner_eigenfunction_of_ne o n.succ_ne_self, mul_zero]

/-- `⟨φₙ, a† φₙ⟩ = 0`. -/
theorem inner_raisingOp_eigenfunction (n : ℕ) :
    ⟪toL2 (eigenfunction o n), toL2 (raisingOp o (eigenfunction o n))⟫_ℂ = 0 := by
  rw [← inner_loweringOp, ← inner_conj_symm, inner_loweringOp_eigenfunction, map_zero]

/-- `‖a φₙ‖² = n`. -/
theorem norm_sq_loweringOp_eigenfunction (n : ℕ) :
    ‖toL2 (loweringOp o (eigenfunction o n))‖ ^ 2 = n := by
  cases n with
  | zero => simp [loweringOp_eigenfunction_zero]
  | succ n =>
    rw [loweringOp_eigenfunction_succ, map_smul, norm_smul, norm_toL2_eigenfunction, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), Nat.cast_succ]

/-- `‖a† φₙ‖² = n + 1`. -/
theorem norm_sq_raisingOp_eigenfunction (n : ℕ) :
    ‖toL2 (raisingOp o (eigenfunction o n))‖ ^ 2 = n + 1 := by
  rw [raisingOp_eigenfunction, map_smul, norm_smul, norm_toL2_eigenfunction, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

/-- `a φₙ` and `a† φₙ` are orthogonal. -/
theorem inner_loweringOp_raisingOp_eigenfunction (n : ℕ) :
    ⟪toL2 (loweringOp o (eigenfunction o n)), toL2 (raisingOp o (eigenfunction o n))⟫_ℂ = 0 := by
  cases n with
  | zero => rw [loweringOp_eigenfunction_zero, map_zero, inner_zero_left]
  | succ n =>
    rw [loweringOp_eigenfunction_succ, raisingOp_eigenfunction, map_smul, map_smul,
      inner_smul_left, inner_smul_right,
      inner_eigenfunction_of_ne o (by omega : n ≠ n + 1 + 1), mul_zero, mul_zero]

/-- `⟨x²⟩ = (ħ/(mω)) (n + 1/2)` in `φₙ`. -/
theorem norm_sq_positionOp_eigenfunction (n : ℕ) :
    ‖toL2 (positionOp (eigenfunction o n))‖ ^ 2
      = o.hbar / (o.mass * o.freq) * (n + 1 / 2) := by
  rw [positionOp_eq_ladder o, map_smul, map_add, norm_smul, mul_pow, @norm_add_sq ℂ,
    inner_loweringOp_raisingOp_eigenfunction, norm_sq_loweringOp_eigenfunction,
    norm_sq_raisingOp_eigenfunction, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg o.length_pos.le, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt zero_le_two, o.length_sq, map_zero]
  ring

/-- `⟨p²⟩ = mωħ (n + 1/2)` in `φₙ`. -/
theorem norm_sq_momentumOp_eigenfunction (n : ℕ) :
    ‖toL2 (momentumOp o (eigenfunction o n))‖ ^ 2
      = o.mass * o.freq * o.hbar * (n + 1 / 2) := by
  have hm := o.mass_pos.ne'
  have hw := o.freq_pos.ne'
  have hh := o.hbar_pos.ne'
  rw [momentumOp_eq_ladder, map_smul, map_sub, norm_smul, mul_pow, @norm_sub_sq ℂ,
    ← inner_conj_symm, inner_loweringOp_raisingOp_eigenfunction, norm_sq_loweringOp_eigenfunction,
    norm_sq_raisingOp_eigenfunction, norm_div, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, one_mul,
    Real.norm_of_nonneg o.hbar_pos.le, Real.norm_of_nonneg o.length_pos.le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, Real.sq_sqrt zero_le_two,
    o.length_sq, map_zero, map_zero]
  field_simp
  ring

/-- The mean position in a stationary state is zero. -/
theorem expectation_position_eigenfunction (n : ℕ) :
    expectation (schwartzPMap positionOp)
      ⟨toL2 (eigenfunction o n), toL2_mem_schwartzPMap _ _⟩ = 0 := by
  rw [expectation, schwartzPMap_apply, positionOp_eq_ladder o, map_smul, map_add,
    inner_smul_right, inner_add_right, inner_loweringOp_eigenfunction,
    inner_raisingOp_eigenfunction, add_zero, mul_zero, Complex.zero_re]

/-- The mean momentum in a stationary state is zero. -/
theorem expectation_momentum_eigenfunction (n : ℕ) :
    expectation (schwartzPMap (momentumOp o))
      ⟨toL2 (eigenfunction o n), toL2_mem_schwartzPMap _ _⟩ = 0 := by
  rw [expectation, schwartzPMap_apply, momentumOp_eq_ladder, map_smul, map_sub,
    inner_smul_right, inner_sub_right, inner_loweringOp_eigenfunction,
    inner_raisingOp_eigenfunction, sub_zero, mul_zero, Complex.zero_re]

/-- `Δx² = (ħ/(mω)) (n + 1/2)` in `φₙ`. -/
theorem variance_position_eigenfunction (n : ℕ) :
    variance (schwartzPMap positionOp)
        ⟨toL2 (eigenfunction o n), toL2_mem_schwartzPMap _ _⟩
      = o.hbar / (o.mass * o.freq) * (n + 1 / 2) := by
  rw [variance, expectation_position_eigenfunction, Complex.ofReal_zero, zero_smul, sub_zero,
    schwartzPMap_apply, norm_sq_positionOp_eigenfunction]

/-- `Δp² = mωħ (n + 1/2)` in `φₙ`. -/
theorem variance_momentum_eigenfunction (n : ℕ) :
    variance (schwartzPMap (momentumOp o))
        ⟨toL2 (eigenfunction o n), toL2_mem_schwartzPMap _ _⟩
      = o.mass * o.freq * o.hbar * (n + 1 / 2) := by
  rw [variance, expectation_momentum_eigenfunction, Complex.ofReal_zero, zero_smul, sub_zero,
    schwartzPMap_apply, norm_sq_momentumOp_eigenfunction]

/-- `Δx² Δp² = (ħ (n + 1/2))²` in `φₙ`. -/
theorem uncertainty_eigenfunction (n : ℕ) :
    variance (schwartzPMap positionOp)
          ⟨toL2 (eigenfunction o n), toL2_mem_schwartzPMap _ _⟩
        * variance (schwartzPMap (momentumOp o))
          ⟨toL2 (eigenfunction o n), toL2_mem_schwartzPMap _ _⟩
      = (o.hbar * (n + 1 / 2)) ^ 2 := by
  have hm := o.mass_pos.ne'
  have hw := o.freq_pos.ne'
  rw [variance_position_eigenfunction, variance_momentum_eigenfunction]
  field_simp

/-- **The ground state attains Heisenberg's bound** `Δx Δp = ħ/2`. -/
theorem uncertainty_groundState :
    variance (schwartzPMap positionOp)
          ⟨toL2 (groundState o), toL2_mem_schwartzPMap _ _⟩
        * variance (schwartzPMap (momentumOp o))
          ⟨toL2 (groundState o), toL2_mem_schwartzPMap _ _⟩
      = (o.hbar / 2) ^ 2 := by
  refine (uncertainty_eigenfunction o 0).trans ?_
  rw [Nat.cast_zero]
  ring

end PhysicsMath.QuantumMechanics.HarmonicOscillator
