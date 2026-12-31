module

public import PhysicsMath.QuantumMechanics.Information.HolevoBound

/-!
# Which path, and how much interference: the duality relation

A particle has two paths, taken with equal amplitudes, and a second system records the path: it is
in the state `d₁` if the particle takes the first path and in `d₂` for the second,
`(|1⟩|d₁⟩ + |2⟩|d₂⟩)/√2`. The pattern seen by the particle alone has the visibility
`V = |⟨d₁, d₂⟩|`, the best probability to guess the path from a measurement of the second system is
`(1 + D)/2` with `D = √(1 − V²)`, so that `D² + V² = 1`. If the second system starts in a mixed
state, `D² + V² ≤ 1`. A measurement of the second system in a suitable basis, with the particle
counts sorted by its outcome, brings back the pattern in each part (the quantum eraser).

## Physical assumptions
The Born rule for the joint system, with the particle detected in `(|1⟩ + e^{-iδ}|2⟩)/√2`: the
amplitude left in the second system is `(d₁ + e^{iδ} d₂)/2`. That the paths have equal amplitudes
and that the second system does not disturb them are inputs.

## Main definitions
- `pattern d₁ d₂ δ`: the probability of detection at the phase `δ`
- `guessProb d₁ d₂ M`: the probability to guess the path with the measurement `M`

## Main results
- `isGreatest_pattern`, `isLeast_pattern`, `visibility_eq`: `V = |⟨d₁, d₂⟩|`
- `isGreatest_guessProb`: **the best guess** is right with the probability `(1 + √(1 − V²))/2`
- `sq_add_sq_eq_one`: **`D² + V² = 1`**
- `sq_add_sq_le_one_of_mixture`: **`D² + V² ≤ 1`** for a mixed second system
- `sum_patternWith`, `patternWith_add`, `patternWith_sub`: **the quantum eraser**

## Not covered
Paths with different amplitudes (predictability), and a second system that starts in an infinite
mixture.

## References
- B.-G. Englert, *Fringe Visibility and Which-Way Information: An Inequality*, Phys. Rev. Lett.
  77, 2154 (1996), doi 10.1103/PhysRevLett.77.2154
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Real
open InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Contextuality

open Information

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The phase factor `e^{iδ}` between the two paths at the point of detection. -/
noncomputable def phaseFactor (δ : ℝ) : ℂ := Complex.exp (δ * Complex.I)

private theorem norm_phaseFactor (δ : ℝ) : ‖phaseFactor δ‖ = 1 := Complex.norm_exp_ofReal_mul_I δ

/-- **The pattern**: the probability to detect the particle at the phase `δ`, whatever the state of
the second system. -/
noncomputable def pattern (d₁ d₂ : K) (δ : ℝ) : ℝ := ‖(2 : ℂ)⁻¹ • (d₁ + phaseFactor δ • d₂)‖ ^ 2

variable {d₁ d₂ : K}

/-- The pattern is `(1 + Re (e^{iδ} ⟨d₁, d₂⟩))/2`. -/
theorem pattern_eq (h₁ : ‖d₁‖ = 1) (h₂ : ‖d₂‖ = 1) (δ : ℝ) :
    pattern d₁ d₂ δ = (1 + (phaseFactor δ * ⟪d₁, d₂⟫_ℂ).re) / 2 := by
  rw [pattern, norm_smul, mul_pow, @norm_add_sq ℂ, norm_smul, norm_phaseFactor, inner_smul_right,
    h₁, h₂, norm_inv, Complex.norm_ofNat, RCLike.re_to_complex]
  ring

private theorem exists_phase (γ : ℂ) : ∃ δ : ℝ, phaseFactor δ * γ = ‖γ‖ := by
  refine ⟨-γ.arg, ?_⟩
  have e : phaseFactor (-γ.arg) * Complex.exp (γ.arg * Complex.I) = 1 := by
    rw [phaseFactor, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel,
      Complex.exp_zero]
  have h : phaseFactor (-γ.arg) * γ
      = phaseFactor (-γ.arg) * (‖γ‖ * Complex.exp (γ.arg * Complex.I)) := by
    rw [Complex.norm_mul_exp_arg_mul_I]
  rw [h, mul_left_comm, e, mul_one]

private theorem abs_re_phaseFactor_mul (δ : ℝ) (γ : ℂ) : |(phaseFactor δ * γ).re| ≤ ‖γ‖ := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, norm_phaseFactor, one_mul]

/-- **The maxima of the pattern** have the height `(1 + |⟨d₁, d₂⟩|)/2`. -/
theorem isGreatest_pattern (h₁ : ‖d₁‖ = 1) (h₂ : ‖d₂‖ = 1) :
    IsGreatest (Set.range (pattern d₁ d₂)) ((1 + ‖⟪d₁, d₂⟫_ℂ‖) / 2) := by
  constructor
  · obtain ⟨δ, hδ⟩ := exists_phase ⟪d₁, d₂⟫_ℂ
    exact ⟨δ, by rw [pattern_eq h₁ h₂, hδ, Complex.ofReal_re]⟩
  · rintro _ ⟨δ, rfl⟩
    rw [pattern_eq h₁ h₂]
    linarith [(abs_le.mp (abs_re_phaseFactor_mul δ ⟪d₁, d₂⟫_ℂ)).2]

/-- **The minima of the pattern** have the height `(1 − |⟨d₁, d₂⟩|)/2`. -/
theorem isLeast_pattern (h₁ : ‖d₁‖ = 1) (h₂ : ‖d₂‖ = 1) :
    IsLeast (Set.range (pattern d₁ d₂)) ((1 - ‖⟪d₁, d₂⟫_ℂ‖) / 2) := by
  constructor
  · obtain ⟨δ, hδ⟩ := exists_phase (-⟪d₁, d₂⟫_ℂ)
    refine ⟨δ, ?_⟩
    rw [mul_neg, norm_neg, neg_eq_iff_eq_neg] at hδ
    rw [pattern_eq h₁ h₂, hδ, Complex.neg_re, Complex.ofReal_re, ← sub_eq_add_neg]
  · rintro _ ⟨δ, rfl⟩
    rw [pattern_eq h₁ h₂]
    linarith [(abs_le.mp (abs_re_phaseFactor_mul δ ⟪d₁, d₂⟫_ℂ)).1]

/-- **The visibility** `(max − min)/(max + min)` of the pattern is `|⟨d₁, d₂⟩|`. -/
theorem visibility_eq (h₁ : ‖d₁‖ = 1) (h₂ : ‖d₂‖ = 1) {a b : ℝ}
    (ha : IsGreatest (Set.range (pattern d₁ d₂)) a)
    (hb : IsLeast (Set.range (pattern d₁ d₂)) b) : (a - b) / (a + b) = ‖⟪d₁, d₂⟫_ℂ‖ := by
  rw [ha.unique (isGreatest_pattern h₁ h₂), hb.unique (isLeast_pattern h₁ h₂)]
  ring

/-! ### The quantum eraser -/

/-- The probability to detect the particle at the phase `δ` **and** to find the second system in
the state `e`. -/
noncomputable def patternWith (d₁ d₂ e : K) (δ : ℝ) : ℝ :=
  ‖⟪e, (2 : ℂ)⁻¹ • (d₁ + phaseFactor δ • d₂)⟫_ℂ‖ ^ 2

/-- **The parts add up to the whole**: the sum over the outcomes of a measurement of the second
system in any orthonormal basis is the pattern. -/
theorem sum_patternWith {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ K) (d₁ d₂ : K)
    (δ : ℝ) : ∑ i, patternWith d₁ d₂ (b i) δ = pattern d₁ d₂ δ :=
  b.sum_sq_norm_inner_right _

private theorem patternWith_of_orthonormal (h₁ : ‖d₁‖ = 1) (h₂ : ‖d₂‖ = 1)
    (h : ⟪d₁, d₂⟫_ℂ = 0) {s : ℂ} (hs : ‖s‖ = 1) (δ : ℝ) :
    patternWith d₁ d₂ (((Real.sqrt 2 : ℂ))⁻¹ • (d₁ + s • d₂)) δ
      = (1 + (conj s * phaseFactor δ).re) / 4 := by
  have h' : ⟪d₂, d₁⟫_ℂ = 0 := inner_eq_zero_symm.mp h
  have e : ⟪((Real.sqrt 2 : ℂ))⁻¹ • (d₁ + s • d₂), (2 : ℂ)⁻¹ • (d₁ + phaseFactor δ • d₂)⟫_ℂ
      = ((Real.sqrt 2 : ℂ))⁻¹ * (2 : ℂ)⁻¹ * (1 + conj s * phaseFactor δ) := by
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, h, h',
      inner_self_eq_norm_sq_to_K, h₁, h₂, map_inv₀, Complex.conj_ofReal, map_one, one_pow]
    ring
  have hz : ‖conj s * phaseFactor δ‖ = 1 := by
    rw [norm_mul, RCLike.norm_conj, hs, norm_phaseFactor, one_mul]
  rw [patternWith, e, norm_mul, norm_mul, mul_pow, mul_pow, @norm_add_sq ℂ, norm_inv,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt zero_le_two, hz, norm_one, Complex.norm_ofNat, RCLike.inner_apply, map_one,
    mul_one, RCLike.re_to_complex]
  ring

/-- **The quantum eraser**, one outcome: for orthogonal `d₁`, `d₂` the counts for which the second
system is found in `(d₁ + d₂)/√2` show the full pattern `(1 + cos δ)/4`, although the sum over
all outcomes shows none. -/
theorem patternWith_add (h₁ : ‖d₁‖ = 1) (h₂ : ‖d₂‖ = 1) (h : ⟪d₁, d₂⟫_ℂ = 0) (δ : ℝ) :
    patternWith d₁ d₂ (((Real.sqrt 2 : ℂ))⁻¹ • (d₁ + d₂)) δ = (1 + Real.cos δ) / 4 := by
  have := patternWith_of_orthonormal h₁ h₂ h (s := 1) norm_one δ
  rwa [one_smul, map_one, one_mul, phaseFactor, Complex.exp_ofReal_mul_I_re] at this

/-- The quantum eraser, the other outcome: the counts for `(d₁ − d₂)/√2` show the pattern
`(1 − cos δ)/4`, shifted by half a period. -/
theorem patternWith_sub (h₁ : ‖d₁‖ = 1) (h₂ : ‖d₂‖ = 1) (h : ⟪d₁, d₂⟫_ℂ = 0) (δ : ℝ) :
    patternWith d₁ d₂ (((Real.sqrt 2 : ℂ))⁻¹ • (d₁ - d₂)) δ = (1 - Real.cos δ) / 4 := by
  have := patternWith_of_orthonormal h₁ h₂ h (s := -1) (by rw [norm_neg, norm_one]) δ
  rwa [neg_one_smul, ← sub_eq_add_neg, map_neg, map_one, neg_one_mul, Complex.neg_re,
    phaseFactor, Complex.exp_ofReal_mul_I_re, ← sub_eq_add_neg] at this

/-- If the second system distinguishes the paths with certainty there is no pattern: for orthogonal
`d₁`, `d₂` the probability does not depend on the phase. -/
theorem pattern_of_inner_eq_zero (h₁ : ‖d₁‖ = 1) (h₂ : ‖d₂‖ = 1) (h : ⟪d₁, d₂⟫_ℂ = 0) (δ : ℝ) :
    pattern d₁ d₂ δ = 1 / 2 := by
  rw [pattern_eq h₁ h₂, h, mul_zero, Complex.zero_re, add_zero]

/-! ### Guessing the path -/

variable [CompleteSpace K]

/-- The probability to guess the path correctly: the second system is measured, the outcome `0` is
read as the first path and the outcome `1` as the second. Both paths have probability `1/2`. -/
noncomputable def guessProb (d₁ d₂ : K) (M : EffectMeasurement K (Fin 2)) : ℝ :=
  (⟪d₁, M.effect 0 d₁⟫_ℂ).re / 2 + (⟪d₂, M.effect 1 d₂⟫_ℂ).re / 2

/-- The difference of the probabilities of the outcome `0` for the two paths. -/
private theorem two_mul_guessProb_sub_one (h₂ : ‖d₂‖ = 1) (M : EffectMeasurement K (Fin 2)) :
    2 * guessProb d₁ d₂ M - 1
      = (⟪d₁, M.effect 0 d₁⟫_ℂ).re - (⟪d₂, M.effect 0 d₂⟫_ℂ).re := by
  have h : M.effect 1 = 1 - M.effect 0 := by
    rw [← M.sum_effect, Fin.sum_univ_two, add_sub_cancel_left]
  have e : (⟪d₂, d₂⟫_ℂ).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, h₂]
    simp
  rw [guessProb, h, _root_.sub_apply, one_apply_eq_self, inner_sub_right,
    Complex.sub_re, e]
  ring

/-- For an effect `E`, `⟨a, (E − 1/2) b⟩` is bounded by `‖a‖‖b‖/2`. -/
private theorem re_inner_effect_le (M : EffectMeasurement K (Fin 2)) (a b : K) :
    (⟪a, M.effect 0 b⟫_ℂ).re - (⟪a, b⟫_ℂ).re / 2 ≤ ‖a‖ * ‖b‖ / 2 := by
  set F : K →L[ℂ] K := M.effect 0 - (2 : ℂ)⁻¹ • 1 with hF
  have hsymm : ∀ x y : K, ⟪M.effect 0 x, y⟫_ℂ = ⟪x, M.effect 0 y⟫_ℂ :=
    (M.isPositive 0).isSymmetric
  have hFa : ∀ x y : K, (⟪x, F y⟫_ℂ).re = (⟪x, M.effect 0 y⟫_ℂ).re - (⟪x, y⟫_ℂ).re / 2 := by
    intro x y
    have e : (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
    rw [hF, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_right,
      inner_smul_right, e, Complex.sub_re, Complex.re_ofReal_mul]
    ring
  have hsw : ∀ x y : K, (⟪y, F x⟫_ℂ).re = (⟪x, F y⟫_ℂ).re := by
    intro x y
    rw [hFa, hFa, ← hsymm y x, ← inner_conj_symm (𝕜 := ℂ) (M.effect 0 y) x,
      ← inner_conj_symm (𝕜 := ℂ) y x, Complex.conj_re, Complex.conj_re]
  have hbound : ∀ x : K, |(⟪x, F x⟫_ℂ).re| ≤ ‖x‖ ^ 2 / 2 := by
    intro x
    have h0 : 0 ≤ (⟪x, M.effect 0 x⟫_ℂ).re := (M.isPositive 0).re_inner_nonneg_right x
    have h1 : 0 ≤ (⟪x, M.effect 1 x⟫_ℂ).re := (M.isPositive 1).re_inner_nonneg_right x
    have h : M.effect 1 = 1 - M.effect 0 := by
      rw [← M.sum_effect, Fin.sum_univ_two, add_sub_cancel_left]
    have e : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [h, _root_.sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re, e] at h1
    rw [hFa, e, abs_le]
    constructor <;> linarith
  rw [← hFa]
  have key : ∀ x y : K, (⟪x, F y⟫_ℂ).re ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 4 := by
    intro x y
    have h1 := (abs_le.mp (hbound (x + y))).2
    have h2 := (abs_le.mp (hbound (x - y))).1
    have hp := parallelogram_law_with_norm ℂ x y
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, Complex.add_re, Complex.sub_re] at h1 h2
    have := hsw x y
    linarith
  by_cases h : ‖a‖ * ‖b‖ = 0
  · rcases mul_eq_zero.mp h with h0 | h0 <;> rw [norm_eq_zero] at h0 <;> simp [h0]
  have hpos : 0 < ‖a‖ * ‖b‖ :=
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)).lt_of_ne' h
  have hk := key ((‖b‖ : ℂ) • a) ((‖a‖ : ℂ) • b)
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, norm_smul, norm_smul, Complex.norm_real,
    Complex.norm_real, norm_norm, norm_norm] at hk
  refine le_of_mul_le_mul_left (hk.trans_eq ?_) (mul_comm ‖a‖ ‖b‖ ▸ hpos)
  ring

/-- **The bound**: no measurement of the second system guesses better. -/
theorem two_mul_guessProb_sub_one_le (h₁ : ‖d₁‖ = 1) (h₂ : ‖d₂‖ = 1)
    (M : EffectMeasurement K (Fin 2)) :
    2 * guessProb d₁ d₂ M - 1 ≤ Real.sqrt (1 - ‖⟪d₁, d₂⟫_ℂ‖ ^ 2) := by
  obtain ⟨δ, hδ⟩ := exists_phase ⟪d₁, d₂⟫_ℂ
  set d := phaseFactor δ • d₂ with hd
  have hdn : ‖d‖ = 1 := by rw [hd, norm_smul, norm_phaseFactor, one_mul, h₂]
  have hg : ⟪d₁, d⟫_ℂ = ‖⟪d₁, d₂⟫_ℂ‖ := by rw [hd, inner_smul_right, hδ]
  have hg' : ⟪d, d₁⟫_ℂ = ‖⟪d₁, d₂⟫_ℂ‖ := by
    rw [← inner_conj_symm, hg, Complex.conj_ofReal]
  have hq : (⟪d, M.effect 0 d⟫_ℂ).re = (⟪d₂, M.effect 0 d₂⟫_ℂ).re := by
    rw [hd, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
      norm_phaseFactor, Complex.ofReal_one, one_pow, one_mul]
  set g := ‖⟪d₁, d₂⟫_ℂ‖ with hgd
  have ha : ‖d₁ + d‖ ^ 2 = 2 + 2 * g := by
    rw [@norm_add_sq ℂ, h₁, hdn, hg, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have hb : ‖d₁ - d‖ ^ 2 = 2 - 2 * g := by
    rw [@norm_sub_sq ℂ, h₁, hdn, hg, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have hsum := re_inner_effect_le M (d₁ + d) (d₁ - d)
  have hsymm : ⟪d, M.effect 0 d₁⟫_ℂ = conj ⟪d₁, M.effect 0 d⟫_ℂ := by
    rw [inner_conj_symm]
    exact ((M.isPositive 0).isSymmetric d d₁).symm
  have e1 : (⟪d₁ + d, M.effect 0 (d₁ - d)⟫_ℂ).re - (⟪d₁ + d, d₁ - d⟫_ℂ).re / 2
      = 2 * guessProb d₁ d₂ M - 1 := by
    rw [two_mul_guessProb_sub_one h₂, ← hq]
    have n1 : ⟪d₁, d₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₁]; simp
    have n2 : ⟪d, d⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hdn]; simp
    simp only [map_sub, inner_add_left, inner_sub_right, Complex.sub_re, Complex.add_re, hsymm,
      Complex.conj_re, n1, n2, hg, hg']
    ring
  rw [e1] at hsum
  refine hsum.trans_eq ?_
  have hprod : ‖d₁ + d‖ * ‖d₁ - d‖ / 2 = Real.sqrt ((‖d₁ + d‖ * ‖d₁ - d‖ / 2) ^ 2) :=
    (Real.sqrt_sq (by positivity)).symm
  rw [hprod, div_pow, mul_pow, ha, hb]
  congr 1
  ring

/-- The measurement with the effects `E` and `1 − E` for a projection `E`. -/
private noncomputable def projectionMeasurement (E : K →L[ℂ] K) (hE : IsStarProjection E) :
    EffectMeasurement K (Fin 2) where
  effect := ![E, 1 - E]
  isPositive y := by
    refine ContinuousLinearMap.IsPositive.of_isStarProjection ?_
    fin_cases y
    exacts [hE, hE.one_sub]
  sum_effect := by simp [Fin.sum_univ_two]

/-- **A best measurement exists.** -/
theorem exists_guessProb_eq (h₁ : ‖d₁‖ = 1) (h₂ : ‖d₂‖ = 1) :
    ∃ M : EffectMeasurement K (Fin 2),
      2 * guessProb d₁ d₂ M - 1 = Real.sqrt (1 - ‖⟪d₁, d₂⟫_ℂ‖ ^ 2) := by
  obtain ⟨δ, hδ⟩ := exists_phase ⟪d₁, d₂⟫_ℂ
  set d := phaseFactor δ • d₂ with hd
  have hdn : ‖d‖ = 1 := by rw [hd, norm_smul, norm_phaseFactor, one_mul, h₂]
  set g := ‖⟪d₁, d₂⟫_ℂ‖ with hgd
  have hg : ⟪d₁, d⟫_ℂ = (g : ℂ) := by rw [hd, inner_smul_right, hδ]
  have hg' : ⟪d, d₁⟫_ℂ = (g : ℂ) := by rw [← inner_conj_symm, hg, Complex.conj_ofReal]
  have hg1 : g ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) d₁ d₂
    rwa [h₁, h₂, mul_one] at this
  set α := ‖d₁ + d‖ with hα
  set β := ‖d₁ - d‖ with hβ
  have ha : α ^ 2 = 2 + 2 * g := by
    rw [hα, @norm_add_sq ℂ, h₁, hdn, hg, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have hb : β ^ 2 = 2 - 2 * g := by
    rw [hβ, @norm_sub_sq ℂ, h₁, hdn, hg, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have hs : Real.sqrt (1 - g ^ 2) = α * β / 2 := by
    have e : 1 - g ^ 2 = (α * β / 2) ^ 2 := by
      rw [div_pow, mul_pow, ha, hb]
      ring
    rw [e, Real.sqrt_sq (by positivity)]
  by_cases hβ0 : β = 0
  · refine ⟨projectionMeasurement 0 (.zero _), ?_⟩
    rw [hs, hβ0, two_mul_guessProb_sub_one h₂]
    simp [projectionMeasurement]
  have hα0 : α ≠ 0 := by
    intro h
    rw [h] at ha
    have : 0 ≤ g := norm_nonneg _
    nlinarith
  set f : K := ((Real.sqrt 2 : ℂ))⁻¹ • (((α : ℂ))⁻¹ • (d₁ + d) + ((β : ℂ))⁻¹ • (d₁ - d))
    with hf
  have n1 : ⟪d₁, d₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₁]; simp
  have n2 : ⟪d, d⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hdn]; simp
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0
  have hac : (α : ℂ) ^ 2 = 2 + 2 * g := by exact_mod_cast ha
  have hbc : (β : ℂ) ^ 2 = 2 - 2 * g := by exact_mod_cast hb
  have hs2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hs0 : ((Real.sqrt 2 : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hfn : ‖f‖ = 1 := by
    have h : ⟪f, f⟫_ℂ = 1 := by
      simp only [hf, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, n1, n2, hg, hg', map_inv₀, Complex.conj_ofReal]
      field_simp
      rw [hs2, hac, hbc]
      ring_nf
      rw [hac, hbc]
      ring
    rw [@norm_eq_sqrt_re_inner ℂ, h, RCLike.one_re, Real.sqrt_one]
  have hproj : ∀ x : K, (⟪x, rankOne ℂ f f x⟫_ℂ).re = ‖⟪f, x⟫_ℂ‖ ^ 2 := by
    intro x
    rw [rankOne_apply, inner_smul_right, ← inner_conj_symm x f, Complex.mul_conj', ←
      Complex.ofReal_pow, Complex.ofReal_re]
  have f1 : ⟪f, d₁⟫_ℂ = (((α + β) / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
    simp only [hf, inner_smul_left, inner_add_left, inner_sub_left, n1, hg', map_inv₀,
      Complex.conj_ofReal]
    push_cast
    field_simp
    linear_combination (-(β : ℂ)) * hac - (α : ℂ) * hbc
  have f2 : ⟪f, d⟫_ℂ = (((α - β) / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
    simp only [hf, inner_smul_left, inner_add_left, inner_sub_left, n2, hg, map_inv₀,
      Complex.conj_ofReal]
    push_cast
    field_simp
    linear_combination (-(β : ℂ)) * hac + (α : ℂ) * hbc
  have hq : ‖⟪f, d₂⟫_ℂ‖ = ‖⟪f, d⟫_ℂ‖ := by
    rw [hd, inner_smul_right, norm_mul, norm_phaseFactor, one_mul]
  refine ⟨projectionMeasurement (rankOne ℂ f f) (isStarProjection_rankOne_self hfn), ?_⟩
  have e0 : (projectionMeasurement (rankOne ℂ f f) (isStarProjection_rankOne_self hfn)).effect 0
      = rankOne ℂ f f := rfl
  rw [two_mul_guessProb_sub_one h₂, e0, hproj, hproj, hq, f1, f2, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hs, div_pow, div_pow,
    mul_pow, Real.sq_sqrt zero_le_two]
  ring

/-- **The best guess** of the path is right with the probability `(1 + D)/2`,
`D = √(1 − |⟨d₁, d₂⟩|²)`. -/
theorem isGreatest_guessProb (h₁ : ‖d₁‖ = 1) (h₂ : ‖d₂‖ = 1) :
    IsGreatest (Set.range (guessProb d₁ d₂))
      ((1 + Real.sqrt (1 - ‖⟪d₁, d₂⟫_ℂ‖ ^ 2)) / 2) := by
  constructor
  · obtain ⟨M, hM⟩ := exists_guessProb_eq h₁ h₂
    exact ⟨M, by linarith⟩
  · rintro _ ⟨M, rfl⟩
    linarith [two_mul_guessProb_sub_one_le h₁ h₂ M]

/-- **The duality relation** `D² + V² = 1`: `D` is read off the best probability `(1 + D)/2` to
guess the path, and `V` is the visibility of the pattern. -/
theorem sq_add_sq_eq_one (h₁ : ‖d₁‖ = 1) (h₂ : ‖d₂‖ = 1) {D a b : ℝ}
    (hD : IsGreatest (Set.range (guessProb d₁ d₂)) ((1 + D) / 2))
    (ha : IsGreatest (Set.range (pattern d₁ d₂)) a)
    (hb : IsLeast (Set.range (pattern d₁ d₂)) b) : D ^ 2 + ((a - b) / (a + b)) ^ 2 = 1 := by
  have e := hD.unique (isGreatest_guessProb h₁ h₂)
  have eD : D = Real.sqrt (1 - ‖⟪d₁, d₂⟫_ℂ‖ ^ 2) := by linarith
  have hg1 : ‖⟪d₁, d₂⟫_ℂ‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) d₁ d₂
    rwa [h₁, h₂, mul_one] at this
  rw [visibility_eq h₁ h₂ ha hb, eD,
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hg1)), sub_add_cancel]

/-- **A mixed second system**: it starts in the state `χ_j` with the probability `w_j` and ends in
`d₁ j` or `d₂ j` according to the path. The pattern is the mean of the patterns, with the
visibility `V = |∑ w_j ⟨d₁ j, d₂ j⟩|`, the measurement does not know `j`, and `D² + V² ≤ 1` for
`D = 2 P − 1` with the probability `P` of a correct guess of any measurement. -/
theorem sq_add_sq_le_one_of_mixture {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hsum : ∑ j, w j = 1) {d₁ d₂ : ι → K} (h₁ : ∀ j, ‖d₁ j‖ = 1) (h₂ : ∀ j, ‖d₂ j‖ = 1)
    (M : EffectMeasurement K (Fin 2)) :
    (2 * (∑ j, w j * guessProb (d₁ j) (d₂ j) M) - 1) ^ 2
      + ‖∑ j, (w j : ℂ) * ⟪d₁ j, d₂ j⟫_ℂ‖ ^ 2 ≤ 1 := by
  set g : ι → ℝ := fun j => ‖⟪d₁ j, d₂ j⟫_ℂ‖ with hg
  set s : ι → ℝ := fun j => Real.sqrt (1 - g j ^ 2) with hs
  have hg1 : ∀ j, g j ≤ 1 := fun j => by
    have := norm_inner_le_norm (𝕜 := ℂ) (d₁ j) (d₂ j)
    rwa [h₁, h₂, mul_one] at this
  -- swapping the two outcomes gives the lower bound
  have habs : ∀ j, |2 * guessProb (d₁ j) (d₂ j) M - 1| ≤ s j := by
    intro j
    set N : EffectMeasurement K (Fin 2) :=
      { effect := ![M.effect 1, M.effect 0]
        isPositive := fun y => by
          fin_cases y
          exacts [M.isPositive 1, M.isPositive 0]
        sum_effect := by
          rw [← M.sum_effect]
          simp [Fin.sum_univ_two, add_comm] }
    have h := two_mul_guessProb_sub_one_le (h₁ j) (h₂ j) N
    have h' := two_mul_guessProb_sub_one_le (h₁ j) (h₂ j) M
    have e : 2 * guessProb (d₁ j) (d₂ j) N - 1 = -(2 * guessProb (d₁ j) (d₂ j) M - 1) := by
      have hM : M.effect 1 = 1 - M.effect 0 := by
        rw [← M.sum_effect, Fin.sum_univ_two, add_sub_cancel_left]
      have n : ∀ x : K, ‖x‖ = 1 → (⟪x, x⟫_ℂ).re = 1 := fun x hx => by
        rw [inner_self_eq_norm_sq_to_K, hx]
        simp
      have e0 : N.effect 0 = M.effect 1 := rfl
      have e1 : N.effect 1 = M.effect 0 := rfl
      simp only [guessProb, e0, e1, hM, _root_.sub_apply, one_apply_eq_self, inner_sub_right,
        Complex.sub_re, n _ (h₁ j), n _ (h₂ j)]
      ring
    exact abs_le.mpr ⟨by linarith, h'⟩
  have hD : |2 * (∑ j, w j * guessProb (d₁ j) (d₂ j) M) - 1| ≤ ∑ j, w j * s j := by
    have e : 2 * (∑ j, w j * guessProb (d₁ j) (d₂ j) M) - 1
        = ∑ j, w j * (2 * guessProb (d₁ j) (d₂ j) M - 1) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, Finset.mul_sum, mul_left_comm]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw j)]
    exact mul_le_mul_of_nonneg_left (habs j) (hw j)
  have hV : ‖∑ j, (w j : ℂ) * ⟪d₁ j, d₂ j⟫_ℂ‖ ≤ ∑ j, w j * g j := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j)]
  -- the points `g_j + i s_j` lie on the unit circle
  have hcirc : ‖∑ j, (w j : ℂ) * (g j + s j * Complex.I)‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans (le_of_le_of_eq (Finset.sum_le_sum fun j _ => ?_) hsum)
    have hz : ‖(g j : ℂ) + s j * Complex.I‖ = 1 := by
      have h0 : 0 ≤ 1 - g j ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hg1 j))
      rw [Complex.norm_add_mul_I, hs]
      dsimp only
      rw [Real.sq_sqrt h0, add_sub_cancel, Real.sqrt_one]
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (hw j)]
  have e : ∑ j, (w j : ℂ) * (g j + s j * Complex.I)
      = ((∑ j, w j * g j : ℝ) : ℂ) + ((∑ j, w j * s j : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, Complex.norm_add_mul_I, Real.sqrt_le_one] at hcirc
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hD 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
  rw [sq_abs] at h1
  linarith

end PhysicsMath.QuantumMechanics.Contextuality
