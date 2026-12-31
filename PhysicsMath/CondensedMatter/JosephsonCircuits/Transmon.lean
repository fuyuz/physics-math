module

public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Moments

/-!
# The transmon

For `E_J ≫ E_C` the box of Cooper pairs is a weakly anharmonic oscillator in the phase `φ`:
`H = 4E_C n² - E_J cos φ` with `n = -i d/dφ`, and `cos φ` is expanded up to `φ⁴`:
`H₄ = -E_J + 4E_C n² + E_J φ²/2 - E_J φ⁴/24`.

## Physical assumptions
- The expansion of `cos φ` up to `φ⁴`, the phase taken as a variable on the whole line, and first
  order perturbation theory in the `φ⁴` term. `E_C` and `E_J` are inputs.

## Main results
- `norm_sq_positionOp_positionOp_eigenfunction`: `⟨x⁴⟩ = ℓ⁴ (6m² + 6m + 3)/4`
- `inner_transmonHamiltonian`, `transmonLevel_eq`: the levels
  `E_m = -E_J + √(8E_C E_J) (m + 1/2) - (E_C/12)(6m² + 6m + 3)`
- `transmonLevel_anharmonicity`: `E₂ - 2E₁ + E₀ = -E_C`

## Not covered
The error of the expansion, and the dependence on the gate charge.

## References
- J. Koch and others, Phys. Rev. A **76**, 042319 (2007), doi 10.1103/PhysRevA.76.042319
-/

@[expose] public section

open SchwartzMap
open scoped InnerProductSpace
open PhysicsMath.QuantumMechanics.HarmonicOscillator

namespace PhysicsMath.CondensedMatter.JosephsonCircuits

/-- **The fourth moment** of the position in the stationary states of an oscillator. -/
theorem norm_sq_positionOp_positionOp_eigenfunction (o : Oscillator) (m : ℕ) :
    ‖toL2 (positionOp (positionOp (eigenfunction o m)))‖ ^ 2
      = o.length ^ 4 * (6 * m ^ 2 + 6 * m + 3) / 4 := by
  have hs : (√2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hs0 : (√2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos)
  have hX : ∀ n, positionOp (eigenfunction o (n + 1))
      = ((o.length : ℂ) / √2) • ((√(n + 1) : ℂ) • eigenfunction o n
        + (√(n + 2) : ℂ) • eigenfunction o (n + 2)) := fun n => by
    rw [positionOp_eq_ladder o, loweringOp_eigenfunction_succ, raisingOp_eigenfunction]
    push_cast
    rw [add_assoc, one_add_one_eq_two]
  have hX0 : positionOp (eigenfunction o 0)
      = ((o.length : ℂ) / √2) • eigenfunction o 1 := by
    rw [positionOp_eq_ladder o, loweringOp_eigenfunction_zero, raisingOp_eigenfunction]
    norm_num
  have hsq : ∀ k : ℕ, (√k : ℂ) ^ 2 = k := fun k => by
    rw [← Complex.ofReal_pow, Real.sq_sqrt k.cast_nonneg, Complex.ofReal_natCast]
  have h1sq : ∀ n : ℕ, (√(n + 1) : ℂ) ^ 2 = n + 1 := fun n => by exact_mod_cast hsq (n + 1)
  have h2sq : ∀ n : ℕ, (√(n + 2) : ℂ) ^ 2 = n + 2 := fun n => by exact_mod_cast hsq (n + 2)
  -- the norm of a combination of three different stationary states
  have hnorm : ∀ (i j k : ℕ), i ≠ j → i ≠ k → j ≠ k → ∀ a b c : ℝ,
      ‖(a : ℂ) • toL2 (eigenfunction o i) + (b : ℂ) • toL2 (eigenfunction o j)
        + (c : ℂ) • toL2 (eigenfunction o k)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    intro i j k hij hik hjk a b c
    have h := orthonormal_eigenfunction o
    have e : ∀ u v : ℕ, u ≠ v → ⟪toL2 (eigenfunction o u), toL2 (eigenfunction o v)⟫_ℂ = 0 :=
      fun u v huv => h.inner_eq_zero huv
    rw [@norm_add_sq ℂ, @norm_add_sq ℂ, inner_add_left]
    simp only [inner_smul_left, inner_smul_right, e i j hij, e i k hik, e j k hjk, mul_zero,
      add_zero, map_zero, norm_smul, h.1, Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
  have hl : ‖((o.length : ℂ) / √2) ^ 2‖ ^ 2 = o.length ^ 4 / 4 := by
    rw [div_pow, hs, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.norm_two]
    ring
  match m with
  | 0 =>
    have e : positionOp (positionOp (eigenfunction o 0))
        = ((o.length : ℂ) / √2) ^ 2 • (((1 : ℝ) : ℂ) • eigenfunction o 0
          + ((√2 : ℝ) : ℂ) • eigenfunction o 2 + ((0 : ℝ) : ℂ) • eigenfunction o 1) := by
      rw [hX0, map_smul, hX 0]
      norm_num [smul_smul, pow_two]
    rw [e]
    simp only [map_smul, map_add]
    rw [norm_smul, mul_pow, hl, hnorm 0 2 1 (by omega) (by omega) (by omega),
      Real.sq_sqrt zero_le_two]
    push_cast
    ring
  | 1 =>
    have e : positionOp (positionOp (eigenfunction o 1))
        = ((o.length : ℂ) / √2) ^ 2 • (((3 : ℝ) : ℂ) • eigenfunction o 1
          + ((√6 : ℝ) : ℂ) • eigenfunction o 3 + ((0 : ℝ) : ℂ) • eigenfunction o 0) := by
      have h6 : ((√2 : ℝ) : ℂ) * (√3 : ℝ) = (√6 : ℝ) := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul zero_le_two]
        norm_num
      have h22 : (√2 : ℂ) * √2 = 2 := by rw [← pow_two, hs]
      rw [hX 0, map_smul, map_add, map_smul, map_smul, hX0, hX 1]
      norm_num only [Nat.cast_zero, Nat.cast_one, zero_add, Real.sqrt_one, Complex.ofReal_one,
        one_smul, Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_ofNat]
      match_scalars
      · linear_combination ((o.length : ℂ) / √2) ^ 2 * h22
      · linear_combination ((o.length : ℂ) / √2) ^ 2 * h6
    rw [e]
    simp only [map_smul, map_add]
    rw [norm_smul, mul_pow, hl, hnorm 1 3 0 (by omega) (by omega) (by omega),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    push_cast
    ring
  | n + 2 =>
    have e : positionOp (positionOp (eigenfunction o (n + 2)))
        = ((o.length : ℂ) / √2) ^ 2
          • (((√(n + 1) * √(n + 2) : ℝ) : ℂ) • eigenfunction o n
            + ((2 * n + 5 : ℝ) : ℂ) • eigenfunction o (n + 2)
            + ((√(n + 3) * √(n + 4) : ℝ) : ℂ) • eigenfunction o (n + 4)) := by
      have h2 := hX (n + 1)
      have h3 := hX (n + 2)
      have c2 : (((n + 1 : ℕ) : ℝ) + 1) = n + 2 := by push_cast; ring
      have c3 : (((n + 1 : ℕ) : ℝ) + 2) = n + 3 := by push_cast; ring
      have c4 : (((n + 2 : ℕ) : ℝ) + 1) = n + 3 := by push_cast; ring
      have c5 : (((n + 2 : ℕ) : ℝ) + 2) = n + 4 := by push_cast; ring
      rw [c2, c3] at h2
      rw [c4, c5] at h3
      have s2 : (√(n + 2) : ℂ) ^ 2 = n + 2 := h2sq n
      have s3 : (√(n + 3) : ℂ) ^ 2 = n + 3 := by
        have h := hsq (n + 3)
        push_cast at h
        exact h
      rw [h2, map_smul, map_add, map_smul, map_smul, hX n, h3]
      push_cast
      match_scalars
      · ring
      · linear_combination ((o.length : ℂ) / √2) ^ 2 * (s2 + s3)
      · ring
    rw [e]
    simp only [map_smul, map_add]
    rw [norm_smul, mul_pow, hl, hnorm n (n + 2) (n + 4) (by omega) (by omega) (by omega)]
    have q : ∀ k : ℕ, √(n + k) ^ 2 = n + k := fun k => Real.sq_sqrt (by positivity)
    have q1 := q 1
    have q2 := q 2
    have q3 := q 3
    have q4 := q 4
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at q1 q2 q3 q4
    rw [mul_pow, mul_pow, q1, q2, q3, q4]
    push_cast
    ring

/-- The oscillator of the phase: mass `1/(8E_C)` and frequency `√(8E_C E_J)`, with `ħ = 1`. -/
noncomputable def phaseOscillator {EC EJ : ℝ} (hC : 0 < EC) (hJ : 0 < EJ) : Oscillator where
  mass := 1 / (8 * EC)
  freq := √(8 * EC * EJ)
  hbar := 1
  mass_pos := by positivity
  freq_pos := Real.sqrt_pos.2 (by positivity)
  hbar_pos := one_pos

/-- The Hamiltonian `H₄`, with `cos φ` expanded up to `φ⁴`. -/
noncomputable def transmonHamiltonian {EC EJ : ℝ} (hC : 0 < EC) (hJ : 0 < EJ) :
    𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  hamiltonianOp (phaseOscillator hC hJ) - (EJ : ℂ) • LinearMap.id
    - (EJ / 24 : ℂ) • (positionOp ∘ₗ positionOp ∘ₗ positionOp ∘ₗ positionOp)

/-- The level `E_m` in first order: the expectation value of `H₄` in the `m`-th state of the
harmonic part. -/
noncomputable def transmonLevel {EC EJ : ℝ} (hC : 0 < EC) (hJ : 0 < EJ) (m : ℕ) : ℝ :=
  (⟪toL2 (eigenfunction (phaseOscillator hC hJ) m),
    toL2 (transmonHamiltonian hC hJ (eigenfunction (phaseOscillator hC hJ) m))⟫_ℂ).re

/-- The expectation value of `H₄`. -/
theorem inner_transmonHamiltonian {EC EJ : ℝ} (hC : 0 < EC) (hJ : 0 < EJ) (m : ℕ) :
    ⟪toL2 (eigenfunction (phaseOscillator hC hJ) m),
        toL2 (transmonHamiltonian hC hJ (eigenfunction (phaseOscillator hC hJ) m))⟫_ℂ
      = (-EJ + √(8 * EC * EJ) * (m + 1 / 2) - EC / 12 * (6 * m ^ 2 + 6 * m + 3) : ℝ) := by
  set o := phaseOscillator hC hJ with ho
  have hn : ⟪toL2 (eigenfunction o m), toL2 (eigenfunction o m)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_toL2_eigenfunction]
    simp
  have h4 : ⟪toL2 (eigenfunction o m),
        toL2 (positionOp (positionOp (positionOp (positionOp (eigenfunction o m)))))⟫_ℂ
      = (o.length ^ 4 * (6 * m ^ 2 + 6 * m + 3) / 4 : ℝ) := by
    rw [← inner_positionOp, ← inner_positionOp, inner_self_eq_norm_sq_to_K,
      ← norm_sq_positionOp_positionOp_eigenfunction]
    norm_cast
  have hl : o.length ^ 4 = 8 * EC / EJ := by
    have h : o.length ^ 2 = 1 / (1 / (8 * EC) * √(8 * EC * EJ)) := o.length_sq
    have hr : √(8 * EC * EJ) ^ 2 = 8 * EC * EJ := Real.sq_sqrt (by positivity)
    have hr0 : √(8 * EC * EJ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [show o.length ^ 4 = (o.length ^ 2) ^ 2 by ring, h]
    field_simp
    linear_combination -hr
  have he : energy o m = √(8 * EC * EJ) * (m + 1 / 2) := by
    change 1 * √(8 * EC * EJ) * ((m : ℝ) + 1 / 2) = _
    rw [one_mul]
  have key : transmonHamiltonian hC hJ (eigenfunction o m)
      = (energy o m : ℂ) • eigenfunction o m - (EJ : ℂ) • eigenfunction o m
        - (EJ / 24 : ℂ)
          • positionOp (positionOp (positionOp (positionOp (eigenfunction o m)))) := by
    simp only [transmonHamiltonian, ← ho, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.comp_apply, hamiltonianOp_eigenfunction]
  rw [key]
  simp only [map_sub, map_smul, inner_sub_right, inner_smul_right, hn, h4, he, hl]
  push_cast
  have hJ' : (EJ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hJ.ne'
  field_simp
  ring

/-- **The levels of the transmon.** -/
theorem transmonLevel_eq {EC EJ : ℝ} (hC : 0 < EC) (hJ : 0 < EJ) (m : ℕ) :
    transmonLevel hC hJ m
      = -EJ + √(8 * EC * EJ) * (m + 1 / 2) - EC / 12 * (6 * m ^ 2 + 6 * m + 3) := by
  rw [transmonLevel, inner_transmonHamiltonian, Complex.ofReal_re]

/-- **The anharmonicity** is `-E_C`: the second transition is lower than the first one. -/
theorem transmonLevel_anharmonicity {EC EJ : ℝ} (hC : 0 < EC) (hJ : 0 < EJ) :
    transmonLevel hC hJ 2 - 2 * transmonLevel hC hJ 1 + transmonLevel hC hJ 0 = -EC := by
  simp only [transmonLevel_eq]
  push_cast
  ring

end PhysicsMath.CondensedMatter.JosephsonCircuits
