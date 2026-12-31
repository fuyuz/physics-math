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
- `positionOp_eigenfunction`, `positionOp_positionOp_eigenfunction`
- `norm_sq_positionOp_positionOp_eigenfunction`: `⟨x⁴⟩ = ℓ⁴ (6n² + 6n + 3)/4`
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

/-- `x φₙ = ℓ (√n φₙ₋₁ + √(n+1) φₙ₊₁)/√2`. -/
theorem positionOp_eigenfunction (n : ℕ) :
    positionOp (eigenfunction o n)
      = ((o.length : ℂ) / Real.sqrt 2)
        • ((Real.sqrt n : ℂ) • eigenfunction o (n - 1)
          + (Real.sqrt (n + 1) : ℂ) • eigenfunction o (n + 1)) := by
  rw [positionOp_eq_ladder o, raisingOp_eigenfunction]
  cases n with
  | zero => simp [loweringOp_eigenfunction_zero]
  | succ n => rw [loweringOp_eigenfunction_succ, Nat.add_sub_cancel, Nat.cast_succ]

/-- `x² φₙ = (ℓ²/2) (√(n(n-1)) φₙ₋₂ + (2n+1) φₙ + √((n+1)(n+2)) φₙ₊₂)`. -/
theorem positionOp_positionOp_eigenfunction (n : ℕ) :
    positionOp (positionOp (eigenfunction o n))
      = ((o.length : ℂ) / Real.sqrt 2) ^ 2
        • (((Real.sqrt n * Real.sqrt (n - 1 : ℕ) : ℝ) : ℂ) • eigenfunction o (n - 2)
          + ((2 * n + 1 : ℝ) : ℂ) • eigenfunction o n
          + ((Real.sqrt (n + 1) * Real.sqrt (n + 2) : ℝ) : ℂ) • eigenfunction o (n + 2)) := by
  have hsq : ∀ k : ℕ, (Real.sqrt k : ℂ) ^ 2 = k := fun k => by
    rw [← Complex.ofReal_pow, Real.sq_sqrt k.cast_nonneg, Complex.ofReal_natCast]
  have h1 : (Real.sqrt (n + 1) : ℂ) ^ 2 = n + 1 := by exact_mod_cast hsq (n + 1)
  have h2 : ((n : ℝ) + 1 + 1) = n + 2 := by ring
  rw [positionOp_eigenfunction o n, map_smul, map_add, map_smul, map_smul,
    positionOp_eigenfunction o (n + 1), Nat.add_sub_cancel, Nat.cast_succ, h2]
  cases n with
  | zero =>
    norm_num only [Nat.cast_zero, zero_add, Nat.zero_sub, Real.sqrt_zero, Real.sqrt_one,
      Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_mul, zero_smul, one_smul, zero_mul,
      mul_zero]
    module
  | succ k =>
    have hk : (Real.sqrt (k + 1 : ℕ) : ℂ) ^ 2 = k + 1 := by exact_mod_cast hsq (k + 1)
    rw [positionOp_eigenfunction o (k + 1 - 1), Nat.add_sub_cancel,
      show k + 1 - 2 = k - 1 from rfl]
    cases k with
    | zero =>
      have h2' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsq 2
      norm_num only [Nat.cast_zero, Nat.cast_one, zero_add, Nat.zero_sub, Nat.sub_self,
        Real.sqrt_zero, Real.sqrt_one, Complex.ofReal_zero, Complex.ofReal_one,
        Complex.ofReal_mul, zero_smul, one_smul, mul_zero, one_mul]
      match_scalars
      · linear_combination ((o.length : ℂ) / Real.sqrt 2) ^ 2 * h2'
      · ring
    | succ j =>
      push_cast at hk h1 ⊢
      match_scalars
      · ring
      · linear_combination ((o.length : ℂ) / Real.sqrt 2) ^ 2 * (hk + h1)
      · ring

/-- The norm of a combination of three stationary states. -/
private theorem norm_sq_combination {i j k : ℕ} {a b c : ℝ} (hij : a = 0 ∨ i ≠ j)
    (hik : a = 0 ∨ i ≠ k) (hjk : j ≠ k) :
    ‖toL2 ((a : ℂ) • eigenfunction o i + (b : ℂ) • eigenfunction o j
      + (c : ℂ) • eigenfunction o k)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  have e : ∀ (u v : ℕ) (x y : ℝ), x = 0 ∨ u ≠ v →
      ⟪(x : ℂ) • toL2 (eigenfunction o u), (y : ℂ) • toL2 (eigenfunction o v)⟫_ℂ = 0 := by
    rintro u v x y (rfl | h)
    · simp
    · rw [inner_smul_left, inner_smul_right, inner_eigenfunction_of_ne o h, mul_zero, mul_zero]
  simp only [map_add, map_smul]
  rw [@norm_add_sq ℂ, @norm_add_sq ℂ, inner_add_left, e i j a b hij, e i k a c hik,
    e j k b c (Or.inr hjk)]
  simp only [norm_smul, norm_toL2_eigenfunction, Complex.norm_real, Real.norm_eq_abs, mul_one,
    sq_abs]
  simp

/-- **The fourth moment** of the position: `⟨x⁴⟩ = ℓ⁴ (6n² + 6n + 3)/4` in `φₙ`. -/
theorem norm_sq_positionOp_positionOp_eigenfunction (n : ℕ) :
    ‖toL2 (positionOp (positionOp (eigenfunction o n)))‖ ^ 2
      = o.length ^ 4 * (6 * n ^ 2 + 6 * n + 3) / 4 := by
  have hl : ‖((o.length : ℂ) / Real.sqrt 2) ^ 2‖ ^ 2 = o.length ^ 4 / 4 := by
    rw [norm_pow, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
      o.length_pos.le, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt zero_le_two]
    ring
  have h0 : 2 ≤ n ∨ Real.sqrt n * Real.sqrt (n - 1 : ℕ) = 0 := by
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 => exact Or.inl (Nat.le_add_left _ _)
  have ha : (Real.sqrt n * Real.sqrt (n - 1 : ℕ)) ^ 2 = n * (n - 1) := by
    rw [mul_pow, Real.sq_sqrt n.cast_nonneg, Real.sq_sqrt (Nat.cast_nonneg _)]
    cases n with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, Nat.cast_succ, add_sub_cancel_right]
  have hc : (Real.sqrt (n + 1) * Real.sqrt (n + 2)) ^ 2 = (n + 1) * (n + 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [positionOp_positionOp_eigenfunction, map_smul, norm_smul, mul_pow, hl,
    norm_sq_combination o (h0.symm.imp_right fun h => by omega)
      (h0.symm.imp_right fun h => by omega) (by omega), ha, hc]
  ring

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
