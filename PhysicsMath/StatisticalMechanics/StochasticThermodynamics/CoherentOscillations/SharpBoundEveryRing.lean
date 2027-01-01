module

public import PhysicsMath.Mathematics.BandPolynomialExtremal
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.CurrentFormula
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SharpCurrentForm

/-!
# The sharp price of a clock for every drive

Let `-λ_R ± i λ_I`, `λ_I ≠ 0`, be the exponent of an oscillating mode of a ring of `N` states with
the stationary current `J` and the affinity `A`. Then

  **`λ_R ≥ min_{3 ≤ k ≤ N} 2k sin² (π/k) · J coth (A/2k)`**.

There is no condition on the rates, on the ratio `λ_R / λ_I` or on the strength of the driving. The
number with the index `k` is the decay rate of the slowest mode of a uniform ring of `k` states with
this current and this affinity. For strong driving `k = N` gives the smallest number, for weak
driving it can be a smaller `k`: a state with a very small stationary probability does not take part
in the oscillation, and the ring behaves as a ring with fewer states. This is why the bound with
`k = N` alone holds for `λ_R ≤ λ_I` (`SharpCurrentForm.lean`), but not for every mode
(`SharpFormWeakDriving.lean`).

The proof does not use the mode, only the discriminant `D` of the ring (`Discriminant.lean`). In
units of the current it is the polynomial `p z = D(-|J| z) / √(PQ)`. It has real bands: `p - 2` and
`p + 2` have only positive zeros. The current and the affinity are its value and its slope at zero,
`p 0 = 2 cosh (A/2)` and `p' 0 = -2 sinh (|A|/2)`, and the modes are the zeros of `p - p 0`. So the
bound is a theorem about polynomials (`Mathematics/BandPolynomialExtremal.lean`). It is the best
bound in terms of `N`, `J` and `A` (`SharpBoundOptimal.lean`).

The result was not found in the literature in a search in January 2027.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main definitions
- `SingleCycle.bandPolynomial`: the discriminant in units of the current

## Main results
- `SingleCycle.isBandPolynomial`: **the discriminant has real bands**
- `SingleCycle.exists_mode_iff_aeval_discriminant`: the exponents of the modes are the solutions of
  `D(lam) = D(0)`
- `SingleCycle.exists_sharp_bound`: **the sharp price of a clock for every drive**
- `SingleCycle.exists_sharp_entropyRate_bound`: the same for the entropy production rate
- `SingleCycle.min_le_of_four_states`: the two numbers for a ring of four states

The smallest number always belongs to `k = 3` or to `k = N` (`ThreeOrAllStates.lean`).

## References
- L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical
  oscillations*, Phys. Rev. E **106**, 014106 (2022)
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
- A. Kolchinsky, N. Ohga, S. Ito, *Cycle affinity and winding localize eigenvalues of Markov
  generators*, arXiv:2605.15884 (2026)
- P. van Moerbeke, *The spectrum of Jacobi matrices*, Invent. Math. **37**, 45 (1976)
-/

@[expose] public section

open Finset Polynomial

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- The discriminant of the ring in units of the current, `D(-|J| z) / √(PQ)`. -/
noncomputable def bandPolynomial : ℝ[X] :=
  C (√((∏ i, S.a i) * ∏ i, S.b i))⁻¹ * S.discriminant.comp (C (-|S.current|) * X)

theorem aeval_bandPolynomial (z : ℂ) : aeval z S.bandPolynomial
    = ((√((∏ i, S.a i) * ∏ i, S.b i) : ℝ) : ℂ)⁻¹
      * aeval (-((|S.current| : ℝ) : ℂ) * z) S.discriminant := by
  simp [bandPolynomial, aeval_comp]

private theorem sqrt_prod_pos : 0 < √((∏ i, S.a i) * ∏ i, S.b i) :=
  Real.sqrt_pos.2 (mul_pos (prod_pos fun i _ => S.a_pos i) (prod_pos fun i _ => S.b_pos i))

/-- `P = √(PQ) e^{A/2}`. -/
private theorem prod_a_eq :
    ∏ i, S.a i = √((∏ i, S.a i) * ∏ i, S.b i) * Real.exp (S.affinity / 2) := by
  have hP := prod_pos fun i (_ : i ∈ univ) => S.a_pos i
  have hQ := prod_pos fun i (_ : i ∈ univ) => S.b_pos i
  rw [Real.exp_half, S.affinity_eq_log, Real.exp_log (div_pos hP hQ),
    ← Real.sqrt_mul (mul_pos hP hQ).le, mul_assoc, mul_div_cancel₀ _ hQ.ne',
    Real.sqrt_mul_self hP.le]

/-- `Q = √(PQ) e^{-A/2}`. -/
private theorem prod_b_eq :
    ∏ i, S.b i = √((∏ i, S.a i) * ∏ i, S.b i) * Real.exp (-(S.affinity / 2)) := by
  have hP := prod_pos fun i (_ : i ∈ univ) => S.a_pos i
  have hQ := prod_pos fun i (_ : i ∈ univ) => S.b_pos i
  rw [Real.exp_neg, Real.exp_half, S.affinity_eq_log, Real.exp_log (div_pos hP hQ),
    ← Real.sqrt_inv, inv_div, ← Real.sqrt_mul (mul_pos hP hQ).le, mul_comm (∏ i, S.a i), mul_assoc,
    mul_div_cancel₀ _ hP.ne', Real.sqrt_mul_self hQ.le]

/-- The affinity is the value at zero, `p 0 = 2 cosh (A/2)`. -/
theorem aeval_bandPolynomial_zero :
    aeval (0 : ℂ) S.bandPolynomial = ((2 * Real.cosh (|S.affinity| / 2) : ℝ) : ℂ) := by
  have hr := S.sqrt_prod_pos.ne'
  have h1 : (√((∏ i, S.a i) * ∏ i, S.b i))⁻¹ * (∏ i, S.a i + ∏ i, S.b i)
      = 2 * Real.cosh (|S.affinity| / 2) := by
    have h2 : |S.affinity| / 2 = |S.affinity / 2| := by rw [abs_div, abs_two]
    rw [h2, Real.cosh_abs, Real.cosh_eq, inv_mul_eq_iff_eq_mul₀ hr]
    linear_combination S.prod_a_eq + S.prod_b_eq
  rw [aeval_bandPolynomial, mul_zero, aeval_zero_discriminant, ← h1, Complex.ofReal_mul,
    Complex.ofReal_inv]

/-- In units of the current the slope at zero is `-2 sinh (|A|/2)`. -/
theorem eval_derivative_bandPolynomial :
    S.bandPolynomial.derivative.eval 0 = -(2 * Real.sinh (|S.affinity| / 2)) := by
  have hr := S.sqrt_prod_pos.ne'
  have h1 := S.current_mul_derivative
  have h2 : ∏ i, S.a i - ∏ i, S.b i
      = √((∏ i, S.a i) * ∏ i, S.b i) * (2 * Real.sinh (S.affinity / 2)) := by
    rw [Real.sinh_eq]
    linear_combination S.prod_a_eq - S.prod_b_eq
  have h3 : |S.current| * S.discriminant.derivative.eval 0
      = √((∏ i, S.a i) * ∏ i, S.b i) * (2 * Real.sinh (|S.affinity| / 2)) := by
    rcases lt_or_ge 0 S.affinity with h | h
    · rw [abs_of_pos h, abs_of_pos (S.current_pos_iff.2 h), h1, h2]
    · rw [abs_of_nonpos h, abs_of_nonpos (not_lt.1 fun h0 => h.not_gt (S.current_pos_iff.1 h0)),
        neg_div, Real.sinh_neg]
      linear_combination -h1 - h2
  simp only [bandPolynomial, derivative_comp, derivative_mul, derivative_C,
    derivative_X, eval_mul, eval_C, eval_comp, eval_X, mul_zero, zero_mul, zero_add, mul_one]
  rw [neg_mul, mul_neg, h3, inv_mul_cancel_left₀ hr]

/-- A ring with a force has a current. -/
theorem current_ne_zero_of_affinity (hA : S.affinity ≠ 0) : S.current ≠ 0 := fun h => by
  have h1 := S.current_mul_derivative
  rw [h, zero_mul, eq_comm, sub_eq_zero] at h1
  rw [S.affinity_eq_log, h1, div_self (prod_pos fun i _ => S.b_pos i).ne', Real.log_one] at hA
  exact hA rfl

/-- **The discriminant of a ring is a band polynomial.** -/
theorem isBandPolynomial (hA : S.affinity ≠ 0) :
    IsBandPolynomial N (2 * Real.cosh (|S.affinity| / 2)) (2 * Real.sinh (|S.affinity| / 2))
      S.bandPolynomial := by
  have hr := S.sqrt_prod_pos.ne'
  have hr' := Complex.ofReal_ne_zero.2 hr
  have hJ : 0 < |S.current| := abs_pos.2 (S.current_ne_zero_of_affinity hA)
  have h1 : ∀ w : ℂ, aeval w S.bandPolynomial = 2 → ∃ x > 0, w = ((x : ℝ) : ℂ) := fun w hw => by
    rw [aeval_bandPolynomial, inv_mul_eq_iff_eq_mul₀ hr', mul_comm _ (2 : ℂ), ← sub_eq_zero,
      S.discriminant_sub_eq_prod] at hw
    obtain ⟨j, -, hj⟩ := prod_eq_zero_iff.1 hw
    refine ⟨S.nu j / |S.current|, div_pos (S.nu_pos hA j) hJ, ?_⟩
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hJ.ne')]
    linear_combination -hj
  have h2 : ∀ w : ℂ, aeval w S.bandPolynomial = -2 → ∃ x > 0, w = ((x : ℝ) : ℂ) := fun w hw => by
    rw [aeval_bandPolynomial, inv_mul_eq_iff_eq_mul₀ hr', mul_neg, mul_comm _ (2 : ℂ),
      eq_neg_iff_add_eq_zero, S.discriminant_add_eq_prod] at hw
    obtain ⟨j, -, hj⟩ := prod_eq_zero_iff.1 hw
    refine ⟨S.mu j / |S.current|, div_pos (S.mu_pos j) hJ, ?_⟩
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hJ.ne')]
    linear_combination -hj
  refine ⟨?_, ?_, S.eval_derivative_bandPolynomial, splits_of_im_eq_zero fun w hw => ?_,
    splits_of_im_eq_zero fun w hw => ?_, fun x hx => ?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [S.natDegree_discriminant]
    exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans_eq
      (mul_one _)
  · have h := S.aeval_bandPolynomial_zero
    rw [← Complex.ofReal_zero, ← Complex.coe_algebraMap, aeval_algebraMap_apply,
      coe_aeval_eq_eval] at h
    exact Complex.ofReal_injective h
  · obtain ⟨x, -, rfl⟩ := h1 w (by simpa [sub_eq_zero] using hw)
    exact Complex.ofReal_im x
  · obtain ⟨x, -, rfl⟩ := h2 w (by simpa [add_eq_zero_iff_eq_neg] using hw)
    exact Complex.ofReal_im x
  · have h : aeval (x : ℂ) S.bandPolynomial = ((S.bandPolynomial.eval x : ℝ) : ℂ) := by
      rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
    obtain ⟨y, hy, hxy⟩ : ∃ y > 0, (x : ℂ) = ((y : ℝ) : ℂ) := by
      rcases (abs_eq two_pos.le).1 hx with h3 | h3
      · exact h1 x (by rw [h, h3, Complex.ofReal_ofNat])
      · exact h2 x (by rw [h, h3, Complex.ofReal_neg, Complex.ofReal_ofNat])
    rwa [Complex.ofReal_injective hxy]

/-- **The exponents of the modes** are the solutions of `D(lam) = D(0)`. -/
theorem exists_mode_iff_aeval_discriminant :
    (∃ v, IsRelaxationMode S.rates lam v)
      ↔ aeval lam S.discriminant = aeval (0 : ℂ) S.discriminant := by
  have h1 := S.discriminant_sub_eq_prod lam
  have h2 := S.discriminant_sub_eq_prod 0
  simp only [zero_add] at h2
  rw [S.exists_mode_iff, ← h1, ← h2, sub_left_inj]

/-- The modes of the ring are the zeros of `p - p 0`. -/
theorem aeval_bandPolynomial_mode (h : IsRelaxationMode S.rates lam v) (hJ : S.current ≠ 0) :
    aeval (-lam / |S.current|) S.bandPolynomial
      = ((2 * Real.cosh (|S.affinity| / 2) : ℝ) : ℂ) := by
  have hJ' : ((|S.current| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (abs_ne_zero.2 hJ)
  rw [← S.aeval_bandPolynomial_zero, aeval_bandPolynomial, aeval_bandPolynomial, mul_zero,
    ← S.exists_mode_iff_aeval_discriminant.1 ⟨v, h⟩]
  congr 2
  field_simp

/-- **The sharp price of a clock for every drive.** For every oscillating mode of every ring of `N`
states there is a number `k` with `3 ≤ k ≤ N` and `λ_R ≥ 2k sin² (π/k) · J coth (A/2k)`. -/
theorem exists_sharp_bound (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ N ∧ 2 * k * Real.sin (Real.pi / k) ^ 2
      * (S.current / Real.tanh (S.affinity / (2 * k))) ≤ -lam.re := by
  have hA := S.affinity_ne_zero h him
  have hJ := S.current_ne_zero h him
  have hJ' := abs_pos.2 hJ
  obtain ⟨k, h3, hN, hk⟩ := (S.isBandPolynomial hA).exists_le_re (abs_pos.2 hA)
    (S.aeval_bandPolynomial_mode h hJ) (by
      rw [Complex.div_ofReal_im, Complex.neg_im]
      exact div_ne_zero (neg_ne_zero.2 him) hJ'.ne')
  refine ⟨k, h3, hN, ?_⟩
  rw [Complex.div_ofReal_re, Complex.neg_re, le_div_iff₀ hJ'] at hk
  rw [S.current_div_tanh]
  exact (by ring : _ = _).trans_le hk

/-- **The cost of a clock for every drive**: `σ λ_R ≥ 2k sin² (π/k) · J² A coth (A/2k)` for a number
`k` with `3 ≤ k ≤ N`. -/
theorem exists_sharp_entropyRate_bound (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ N ∧ 2 * k * Real.sin (Real.pi / k) ^ 2
      * (S.current ^ 2 * (S.affinity / Real.tanh (S.affinity / (2 * k))))
        ≤ S.entropyRate * -lam.re := by
  obtain ⟨k, h3, hN, hk⟩ := S.exists_sharp_bound h him
  have hσ : 0 ≤ S.entropyRate := by
    rw [S.entropyRate_eq_abs]
    positivity
  refine ⟨k, h3, hN, le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hk hσ)⟩
  rw [S.entropyRate_eq]
  ring

/-- **Four states**: `λ_R` is at least the smaller one of `9/2 J coth (A/6)` and
`4 J coth (A/8)`. -/
theorem min_le_of_four_states (S : SingleCycle 4) {v : ZMod 4 → ℂ}
    (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    min (9 / 2 * (S.current / Real.tanh (S.affinity / 6)))
      (4 * (S.current / Real.tanh (S.affinity / 8))) ≤ -lam.re := by
  obtain ⟨k, h3, h4, hk⟩ := S.exists_sharp_bound h him
  obtain rfl | rfl : k = 3 ∨ k = 4 := by omega
  · refine (min_le_left _ _).trans (le_of_eq_of_le ?_ hk)
    push_cast
    rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · refine (min_le_right _ _).trans (le_of_eq_of_le ?_ hk)
    push_cast
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
