module

public import PhysicsMath.CondensedMatter.BandGeometry.QuantumMetric
public import PhysicsMath.CondensedMatter.ChernInsulators.TwoBand

/-!
# The metric of a band is bounded below by its curvature and its Chern number

With `X_i = (1 - P) ∂_i P P` the metric is `g_ij = Re ⟨X_i, X_j⟩` and the curvature
`Ω = -2 Im ⟨X₁, X₂⟩`, so `tr g ± Ω = |X₁ ± i X₂|²`. Hence at every momentum `tr g ≥ |Ω|`, with
equality exactly if `(1 - P)(∂₁P ± i ∂₂P) P = 0`, and by the inequality of Cauchy and Schwarz
`4 det g ≥ Ω²` (Roy). Integrated over the Brillouin zone, `∫∫ tr g ≥ 2π |C|`: **a band with a
Chern number cannot consist of states that hardly change**.

For the lower band of a two-band model with the unit vector `n` the metric is
`g_ij = ¼ ∂_i n · ∂_j n`, the curvature `Ω = ½ n · (∂₁n × ∂₂n)`, and `4 det g = Ω²` everywhere.

## Physical assumptions
None beyond the description of the system (`QuantumMetric.lean`).

## Main results
- `trace_quantumMetric_add_curvature`, `trace_quantumMetric_sub_curvature`
- `abs_quantumCurvature_le_trace`: `|Ω| ≤ tr g`
- `trace_quantumMetric_eq_abs_iff`: the case of equality
- `sq_quantumCurvature_le_det`: `Ω² ≤ 4 det g`
- `two_pi_mul_norm_chernNumber_le`: **`2π |C| ≤ ∫∫ tr g`**
- `quantumMetric_lowerBand`, `quantumCurvature_lowerBand`, `four_det_quantumMetric_lowerBand`

## Not covered
Momenta in three or more dimensions, and the bands for which `tr g = |Ω|` everywhere (ideal
bands): only the condition at one momentum is given.

## References
- R. Roy, *Band geometry of fractional topological insulators*, Phys. Rev. B **90**, 165139 (2014)
- S. Peotta, P. Törmä, *Superfluidity in topologically nontrivial flat bands*, Nat. Commun. **6**,
  8944 (2015)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.BandGeometry

open Matrix Complex MeasureTheory Set intervalIntegral
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open scoped Real ComplexConjugate InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {P : ℝ × ℝ → Matrix n n ℂ}

private theorem trace_add_mul_curvature (hP : IsBand P) (k : ℝ × ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    quantumMetric P k 0 0 + quantumMetric P k 1 1 + s * quantumCurvature P k
      = ‖frobeniusVec (bandTangent P 0 k)
        + ((s : ℂ) * I) • frobeniusVec (bandTangent P 1 k)‖ ^ 2 := by
  have self : ∀ x : EuclideanSpace ℂ (n × n), (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := fun x =>
    inner_self_eq_norm_sq (𝕜 := ℂ) x
  have c : ‖(s : ℂ) * I‖ ^ 2 = 1 := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, sq_abs, hs]
  rw [quantumMetric_apply_eq_inner hP, quantumMetric_apply_eq_inner hP,
    quantumCurvature_eq_inner hP, self, self, @norm_add_sq ℂ, inner_smul_right, norm_smul,
    mul_pow, c, one_mul, RCLike.re_to_complex, mul_assoc, re_ofReal_mul, I_mul_re]
  ring

/-- `tr g + Ω = |X₁ + i X₂|²`. -/
theorem trace_quantumMetric_add_curvature (hP : IsBand P) (k : ℝ × ℝ) :
    (quantumMetric P k).trace + quantumCurvature P k
      = ‖frobeniusVec (bandTangent P 0 k + I • bandTangent P 1 k)‖ ^ 2 := by
  have h := trace_add_mul_curvature hP k (one_pow 2)
  rwa [one_mul, ofReal_one, one_mul, ← frobeniusVec_smul, ← frobeniusVec_add,
    ← Fin.sum_univ_two fun i => quantumMetric P k i i] at h

/-- `tr g - Ω = |X₁ - i X₂|²`. -/
theorem trace_quantumMetric_sub_curvature (hP : IsBand P) (k : ℝ × ℝ) :
    (quantumMetric P k).trace - quantumCurvature P k
      = ‖frobeniusVec (bandTangent P 0 k - I • bandTangent P 1 k)‖ ^ 2 := by
  have h := trace_add_mul_curvature hP k (s := -1) (by norm_num)
  rwa [neg_one_mul, ofReal_neg, ofReal_one, neg_one_mul, neg_smul, ← sub_eq_add_neg,
    ← sub_eq_add_neg, ← frobeniusVec_smul,
    show ∀ X Y : Matrix n n ℂ, frobeniusVec X - frobeniusVec Y = frobeniusVec (X - Y) from
      fun _ _ => rfl,
    ← Fin.sum_univ_two fun i => quantumMetric P k i i] at h

omit [DecidableEq n] in
/-- **`tr g ≥ |Ω|`.** -/
theorem abs_quantumCurvature_le_trace (hP : IsBand P) (k : ℝ × ℝ) :
    |quantumCurvature P k| ≤ (quantumMetric P k).trace := by
  classical
  have a := trace_quantumMetric_add_curvature hP k ▸ sq_nonneg _
  have b := trace_quantumMetric_sub_curvature hP k ▸ sq_nonneg _
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Equality in `tr g ≥ |Ω|`** holds exactly if `(1 - P)(∂₁P ± i ∂₂P) P = 0` for one of the
signs. -/
theorem trace_quantumMetric_eq_abs_iff (hP : IsBand P) (k : ℝ × ℝ) :
    (quantumMetric P k).trace = |quantumCurvature P k|
      ↔ (1 - P k) * (bandDeriv P 0 k + I • bandDeriv P 1 k) * P k = 0
        ∨ (1 - P k) * (bandDeriv P 0 k - I • bandDeriv P 1 k) * P k = 0 := by
  have plus : (1 - P k) * (bandDeriv P 0 k + I • bandDeriv P 1 k) * P k
      = bandTangent P 0 k + I • bandTangent P 1 k := by
    simp only [bandTangent, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have minus : (1 - P k) * (bandDeriv P 0 k - I • bandDeriv P 1 k) * P k
      = bandTangent P 0 k - I • bandTangent P 1 k := by
    simp only [bandTangent, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have zero : ∀ X : Matrix n n ℂ, ‖frobeniusVec X‖ ^ 2 = 0 ↔ X = 0 := fun X => by
    rw [sq_eq_zero_iff, norm_eq_zero, frobeniusVec_eq_zero_iff]
  rw [plus, minus, ← zero, ← zero, ← trace_quantumMetric_add_curvature hP,
    ← trace_quantumMetric_sub_curvature hP]
  have le := abs_quantumCurvature_le_trace hP k
  rw [abs_le] at le
  constructor
  · intro h
    rcases abs_cases (quantumCurvature P k) with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inr (by rw [h, e, sub_self])
    · exact Or.inl (by rw [h, e, neg_add_cancel])
  · rintro (h | h)
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith

omit [DecidableEq n] in
/-- **Roy's inequality**: `Ω² ≤ 4 det g`. -/
theorem sq_quantumCurvature_le_det (hP : IsBand P) (k : ℝ × ℝ) :
    quantumCurvature P k ^ 2 ≤ 4 * (quantumMetric P k).det := by
  classical
  set x := frobeniusVec (bandTangent P 0 k)
  set y := frobeniusVec (bandTangent P 1 k)
  have self : ∀ z : EuclideanSpace ℂ (n × n), (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := fun z =>
    inner_self_eq_norm_sq (𝕜 := ℂ) z
  have cs : (⟪x, y⟫_ℂ).re ^ 2 + (⟪x, y⟫_ℂ).im ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) x y) 2
    rw [← normSq_eq_norm_sq, normSq_apply, mul_pow] at h
    simpa only [sq] using h
  have sym : quantumMetric P k 1 0 = quantumMetric P k 0 1 := by
    have h := (quantumMetric_isHermitian P k).apply 0 1
    rwa [star_trivial] at h
  rw [det_fin_two, quantumCurvature_eq_inner hP, sym, quantumMetric_apply_eq_inner hP,
    quantumMetric_apply_eq_inner hP, quantumMetric_apply_eq_inner hP, self, self]
  linear_combination 4 * cs

/-! ### The Chern number -/

omit [DecidableEq n] in
private theorem continuous_quantumMetric (hP : IsBand P) (i j : Fin 2) :
    Continuous fun k => quantumMetric P k i j := by
  have h : ∀ (i : Fin 2) (a b : n), Continuous fun k => bandDeriv P i k a b := by
    intro i a b
    refine continuous_iff_continuousAt.2 fun k => ?_
    exact (SmoothMatrixAt.matrixDeriv (N := 1) (e := direction i)
      (by rw [one_add_one_eq_two]; exact hP.smooth k)).continuousAt a b
  simp only [quantumMetric_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact (continuous_re.comp (continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ => (h i a b).mul (h j b a))).div_const 2

omit [DecidableEq n] in
/-- **The integral of the metric is bounded below by the Chern number**:
`2π |C| ≤ ∫∫ tr g` over the Brillouin zone. -/
theorem two_pi_mul_norm_chernNumber_le (hP : IsBand P) :
    2 * π * ‖chernNumber P‖
      ≤ ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, (quantumMetric P (x, y)).trace := by
  classical
  have π0 : (0 : ℝ) ≤ 2 * π := by positivity
  have cont : Continuous fun k => (quantumMetric P k).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum _ fun i _ => continuous_quantumMetric hP i i
  have bound : ∀ k, ‖berryCurvature P k‖ ≤ (quantumMetric P k).trace := by
    intro k
    have h := congrArg norm (ofReal_quantumCurvature hP k)
    rw [norm_real, Real.norm_eq_abs, norm_mul, norm_I, one_mul] at h
    exact h ▸ abs_quantumCurvature_le_trace hP k
  have inner : ∀ x, ‖∫ y in (0 : ℝ)..2 * π, berryCurvature P (x, y)‖
      ≤ ∫ y in (0 : ℝ)..2 * π, (quantumMetric P (x, y)).trace := fun x =>
    norm_integral_le_of_norm_le π0 (ae_of_all _ fun y _ => bound (x, y))
      ((cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have outer := norm_integral_le_of_norm_le π0
    (f := fun x => ∫ y in (0 : ℝ)..2 * π, berryCurvature P (x, y)) (μ := volume)
    (g := fun x => ∫ y in (0 : ℝ)..2 * π, (quantumMetric P (x, y)).trace)
    (ae_of_all _ fun x _ => inner x)
    ((continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => (quantumMetric P (x, y)).trace) cont 0 (2 * π)).intervalIntegrable _ _)
  have norm_two_pi : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    rw [show (2 * π * I : ℂ) = ((2 * π : ℝ) : ℂ) * I by push_cast; ring, norm_mul, norm_I,
      mul_one, norm_real, Real.norm_of_nonneg π0]
  rw [chernNumber_eq_integral, norm_mul, norm_inv, norm_two_pi,
    mul_inv_cancel_left₀ (by positivity)]
  exact outer

/-! ### Two bands -/

variable {d : ℝ × ℝ → Fin 3 → ℝ}

private theorem trace_sigmaDot_mul_sigmaDot (a b : Fin 3 → ℝ) :
    (sigmaDot a * sigmaDot b).trace = ((2 * (a ⬝ᵥ b) : ℝ) : ℂ) := by
  simp only [sigmaDot_eq_of, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, empty_val', dotProduct,
    Fin.sum_univ_three]
  push_cast
  linear_combination (-2 * (a 1 : ℂ) * b 1) * I_sq

/-- **The metric of a two-band model**: `g_ij = ¼ ∂_i n · ∂_j n`. -/
theorem quantumMetric_lowerBand (hd : IsGappedTwoBand d) (k : ℝ × ℝ) (i j : Fin 2) :
    quantumMetric (lowerBand d) k i j
      = (unitVectorDeriv d (direction i) k ⬝ᵥ unitVectorDeriv d (direction j) k) / 4 := by
  rw [quantumMetric_apply, bandDeriv, bandDeriv, hd.matrixDeriv_lowerBand,
    hd.matrixDeriv_lowerBand, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
    trace_sigmaDot_mul_sigmaDot, smul_eq_mul,
    show (-(2 : ℂ)⁻¹ * -(2 : ℂ)⁻¹) = ((4⁻¹ : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul,
    ofReal_re]
  ring

/-- **The curvature of a two-band model**: `Ω = ½ n · (∂₁n × ∂₂n)`. -/
theorem quantumCurvature_lowerBand (hd : IsGappedTwoBand d) (k : ℝ × ℝ) :
    quantumCurvature (lowerBand d) k
      = (unitVector d k ⬝ᵥ crossProduct (unitVectorDeriv d (direction 0) k)
        (unitVectorDeriv d (direction 1) k)) / 2 := by
  have h : ∀ r : ℝ, I * (-(I / 2) * r) = ((r / 2 : ℝ) : ℂ) := fun r => by
    push_cast
    linear_combination (-(r : ℂ) / 2) * I_sq
  rw [quantumCurvature, hd.berryCurvature_eq, h, ofReal_re]
  rfl

/-- The derivative of a unit vector is orthogonal to it. -/
private theorem unitVector_dotProduct_deriv (hd : IsGappedTwoBand d) (e k : ℝ × ℝ) :
    unitVector d k ⬝ᵥ unitVectorDeriv d e k = 0 := by
  have r0 := (hd.dNorm_pos k).ne'
  have r2 := IsGappedTwoBand.dNorm_sq (d := d) k
  rw [Fin.sum_univ_three] at r2
  simp only [dotProduct, Fin.sum_univ_three, hd.unitVectorDeriv_eq, unitVector]
  field_simp
  rw [r2]
  ring

/-- **For two bands Roy's inequality is an equality**: `4 det g = Ω²`. -/
theorem four_det_quantumMetric_lowerBand (hd : IsGappedTwoBand d) (k : ℝ × ℝ) :
    4 * (quantumMetric (lowerBand d) k).det = quantumCurvature (lowerBand d) k ^ 2 := by
  have unit := hd.sum_unitVector_sq k
  have a := unitVector_dotProduct_deriv hd (direction 0) k
  have b := unitVector_dotProduct_deriv hd (direction 1) k
  rw [quantumCurvature_lowerBand hd, det_fin_two]
  simp only [quantumMetric_lowerBand hd]
  generalize unitVector d k = v at *
  generalize unitVectorDeriv d (direction 0) k = x at *
  generalize unitVectorDeriv d (direction 1) k = y at *
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, cons_val_zero, cons_val_one,
    cons_val] at a b unit ⊢
  linear_combination
    (-((x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * (y 0 * y 0 + y 1 * y 1 + y 2 * y 2)
        - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2) / 4) * unit
    + ((x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * (v 0 * y 0 + v 1 * y 1 + v 2 * y 2) / 4
        - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) / 2) * b
    + ((y 0 * y 0 + y 1 * y 1 + y 2 * y 2) * (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) / 4) * a

end PhysicsMath.CondensedMatter.BandGeometry
