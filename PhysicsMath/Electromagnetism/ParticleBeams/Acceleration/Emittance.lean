module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Electromagnetism.ParticleBeams.Focusing.OnePeriod
public import PhysicsMath.Mathematics.RotationAverage

/-!
# The emittance of a beam

A beam is described across one direction by the matrix `S` of second moments of the states
`(x, x')` of its particles; `√det S` is its **emittance**. Maps of determinant one do not change
it. Acceleration along the axis turns `x'` into `x' p₀/p₁`, so `p √det S` is constant (adiabatic
damping). A beam that does not fit the ellipse `(α, β, γ)` of the ring fills, averaged over all
phases, the ellipse of the ring with the larger emittance `(γS₁₁ + 2αS₁₂ + βS₂₂)/2`; for
`sin μ ≠ 0` the averages over many turns tend to this.

## Physical assumptions
- Inputs that describe the system: independent particles, linear maps.

## Main definitions
- `secondMoments y`, `emittance S`, `matchedMoments α β γ ε`, `filledEmittance α β γ S`

## Main results
- `secondMoments_mulVec`, `emittance_conj`, `momentum_mul_emittance_acceleration`
- `average_oneTurnMatrix_conj`, `emittance_le_filledEmittance`, `filledEmittance_eq_iff`
- `tendsto_average_turns`

## References
- E. D. Courant, H. S. Snyder, *Theory of the alternating-gradient synchrotron*, Ann. Phys. **3**,
  1 (1958), doi 10.1016/0003-4916(58)90012-5
-/

@[expose] public section

open Matrix Real Filter Finset
open scoped Topology

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics

variable {M S : Matrix (Fin 2) (Fin 2) ℝ} {μ α β γ ε : ℝ} {N : ℕ}

/-- The matrix of second moments of `N` particles with the states `y i`. -/
noncomputable def secondMoments (y : Fin N → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (N : ℝ)⁻¹ • ∑ i, vecMulVec (y i) (y i)

/-- The **emittance** `√det S`. -/
noncomputable def emittance (S : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := √S.det

/-- A linear map of the states maps the moments by `S ↦ M S Mᵀ`. -/
theorem secondMoments_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin N → Fin 2 → ℝ) :
    secondMoments (fun i => M *ᵥ y i) = M * secondMoments y * Mᵀ := by
  simp only [secondMoments, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- The emittance is multiplied by `|det M|`; **maps of determinant one keep it**. -/
theorem emittance_conj (M S : Matrix (Fin 2) (Fin 2) ℝ) :
    emittance (M * S * Mᵀ) = |M.det| * emittance S := by
  rw [emittance, emittance, det_mul, det_mul, det_transpose,
    show M.det * S.det * M.det = M.det ^ 2 * S.det by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs]

/-- **Adiabatic damping**: if the momentum along the axis grows from `p₀` to `p₁`, so that
`x' ↦ x' p₀/p₁`, the product of momentum and emittance stays. -/
theorem momentum_mul_emittance_acceleration {p₀ p₁ : ℝ} (h0 : 0 ≤ p₀) (h1 : 0 < p₁)
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    p₁ * emittance (!![1, 0; 0, p₀ / p₁] * S * (!![1, 0; 0, p₀ / p₁])ᵀ) = p₀ * emittance S := by
  rw [emittance_conj, det_fin_two_of, one_mul, mul_zero, sub_zero,
    abs_of_nonneg (div_nonneg h0 h1.le), ← mul_assoc, mul_div_cancel₀ _ h1.ne']

/-- The moments of a beam that fits the ellipse of the ring with the emittance `ε`. -/
def matchedMoments (α β γ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ε • !![β, -α; -α, γ]

/-- `(γS₁₁ + 2αS₁₂ + βS₂₂)/2`, the emittance after filling the ellipse. -/
noncomputable def filledEmittance (α β γ : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (γ * S 0 0 + 2 * α * S 0 1 + β * S 1 1) / 2

theorem emittance_matchedMoments (hn : β * γ - α ^ 2 = 1) (hε : 0 ≤ ε) :
    emittance (matchedMoments α β γ ε) = ε := by
  have h : (matchedMoments α β γ ε).det = ε ^ 2 := by
    rw [matchedMoments, det_smul, det_fin_two_of, Fintype.card_fin]
    linear_combination ε ^ 2 * hn
  rw [emittance, h, sqrt_sq hε]

/-- A matched beam stays matched. -/
theorem oneTurnMatrix_conj_matchedMoments (hn : β * γ - α ^ 2 = 1) (μ ε : ℝ) :
    oneTurnMatrix μ α β γ * matchedMoments α β γ ε * (oneTurnMatrix μ α β γ)ᵀ
      = matchedMoments α β γ ε := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oneTurnMatrix, matchedMoments, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (ε * β * sin μ ^ 2) * hn + (ε * β) * sin_sq_add_cos_sq μ
  · linear_combination (-(ε * α * sin μ ^ 2)) * hn - (ε * α) * sin_sq_add_cos_sq μ
  · linear_combination (-(ε * α * sin μ ^ 2)) * hn - (ε * α) * sin_sq_add_cos_sq μ
  · linear_combination (ε * γ * sin μ ^ 2) * hn + (ε * γ) * sin_sq_add_cos_sq μ

/-- The turned moments are the filled ellipse plus two parts that oscillate with `2μ`. -/
theorem oneTurnMatrix_conj_eq (hn : β * γ - α ^ 2 = 1) (hS : S.IsSymm) :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, ∀ μ,
      oneTurnMatrix μ α β γ * S * (oneTurnMatrix μ α β γ)ᵀ
        = matchedMoments α β γ (filledEmittance α β γ S) + cos (2 * μ) • X + sin (2 * μ) • Y := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![α, β; -γ, -α] with hJ
  have hR : ∀ μ, oneTurnMatrix μ α β γ = cos μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + sin μ • J := by
    intro μ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oneTurnMatrix, hJ] <;> ring
  have h10 : S 1 0 = S 0 1 := hS.apply 0 1
  have hA : S + J * S * Jᵀ
      = (2 : ℝ) • matchedMoments α β γ (filledEmittance α β γ S) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hJ, matchedMoments, filledEmittance, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one, h10, smul_eq_mul]
    · linear_combination (-(S 0 0)) * hn
    · linear_combination (-(S 0 1)) * hn
    · linear_combination (-(S 0 1)) * hn
    · linear_combination (-(S 1 1)) * hn
  refine ⟨(1 / 2 : ℝ) • (S - J * S * Jᵀ), (1 / 2 : ℝ) • (J * S + S * Jᵀ), fun μ => ?_⟩
  have hm : matchedMoments α β γ (filledEmittance α β γ S) = (1 / 2 : ℝ) • (S + J * S * Jᵀ) := by
    rw [hA, smul_smul]
    norm_num
  have hc : cos (2 * μ) = cos μ ^ 2 - sin μ ^ 2 := cos_two_mul' μ
  have h1 := sin_sq_add_cos_sq μ
  rw [hm, hR, transpose_add, transpose_smul, transpose_smul, transpose_one, hc, sin_two_mul]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  generalize J * S * Jᵀ = U
  generalize J * S = V
  generalize S * Jᵀ = W
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination ((S i j + U i j) / 2) * h1

/-- **The average over all phases** of the turned moments is the ellipse of the ring with the
filled emittance. -/
theorem average_oneTurnMatrix_conj (hn : β * γ - α ^ 2 = 1) (hS : S.IsSymm) (i j : Fin 2) :
    (2 * π)⁻¹ * ∫ μ in (0 : ℝ)..2 * π,
        (oneTurnMatrix μ α β γ * S * (oneTurnMatrix μ α β γ)ᵀ) i j
      = matchedMoments α β γ (filledEmittance α β γ S) i j := by
  obtain ⟨X, Y, h⟩ := oneTurnMatrix_conj_eq hn hS
  set A := matchedMoments α β γ (filledEmittance α β γ S) with hA
  have e : ∀ μ, (oneTurnMatrix μ α β γ * S * (oneTurnMatrix μ α β γ)ᵀ) i j
      = A i j + cos (2 * μ) * X i j + sin (2 * μ) * Y i j := fun μ => by
    simp only [h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hc : ∫ μ in (0 : ℝ)..2 * π, cos (2 * μ) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) two_ne_zero, integral_cos,
      mul_zero, sin_zero, show 2 * (2 * π) = (4 : ℕ) * π by push_cast; ring, sin_nat_mul_pi,
      sub_zero, smul_zero]
  have hs : ∫ μ in (0 : ℝ)..2 * π, sin (2 * μ) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) two_ne_zero, integral_sin,
      mul_zero, cos_zero, show 2 * (2 * π) = (2 : ℕ) * (2 * π) by push_cast; ring,
      cos_nat_mul_two_pi, sub_self, smul_zero]
  have i1 : IntervalIntegrable (fun μ => cos (2 * μ) * X i j) MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous fun μ => cos (2 * μ) * X i j).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun μ => sin (2 * μ) * Y i j) MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous fun μ => sin (2 * μ) * Y i j).intervalIntegrable _ _
  simp only [e]
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add i1) i2,
    intervalIntegral.integral_add intervalIntegrable_const i1, intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hc, hs, zero_mul,
    add_zero, zero_mul, add_zero, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ two_pi_pos.ne']

/-- **The averages over many turns** tend to the filled ellipse, if `sin μ ≠ 0`. -/
theorem tendsto_average_turns (hn : β * γ - α ^ 2 = 1) (hS : S.IsSymm) (hμ : sin μ ≠ 0)
    (i j : Fin 2) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N,
        (oneTurnMatrix μ α β γ ^ n * S * (oneTurnMatrix μ α β γ ^ n)ᵀ) i j)
      atTop (𝓝 (matchedMoments α β γ (filledEmittance α β γ S) i j)) := by
  obtain ⟨X, Y, h⟩ := oneTurnMatrix_conj_eq hn hS
  set A := matchedMoments α β γ (filledEmittance α β γ S) with hA
  have he : Complex.exp ((2 * μ : ℝ) * Complex.I) ≠ 1 := by
    intro h1
    have hc := congrArg Complex.re h1
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re, cos_two_mul'] at hc
    refine hμ (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    linear_combination (sin_sq_add_cos_sq μ - hc) / 2
  have key := (((tendsto_average_cos he).mul_const (X i j)).add
    ((tendsto_average_sin he).mul_const (Y i j))).const_add (A i j)
  rw [zero_mul, zero_mul, add_zero, add_zero] at key
  refine key.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have e : ∀ n : ℕ, (oneTurnMatrix μ α β γ ^ n * S * (oneTurnMatrix μ α β γ ^ n)ᵀ) i j
      = A i j + cos (n * (2 * μ)) * X i j + sin (n * (2 * μ)) * Y i j := fun n => by
    simp only [oneTurnMatrix_pow hn, h, show 2 * (n * μ) = n * (2 * μ) by ring, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [e, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]
  generalize ∑ n ∈ range N, cos (n * (2 * μ)) = C
  generalize ∑ n ∈ range N, sin (n * (2 * μ)) = D
  field_simp
  ring

/-- `4β² (ε_f² - det S)` is a sum of squares. -/
private theorem four_mul_sq_filled_sub (hn : β * γ - α ^ 2 = 1) (hS : S.IsSymm) :
    4 * β ^ 2 * (filledEmittance α β γ S ^ 2 - S.det)
      = (S 0 0 - (β ^ 2 * S 1 1 + 2 * α * β * S 0 1 + α ^ 2 * S 0 0)) ^ 2
        + 4 * (β * S 0 1 + α * S 0 0) ^ 2 := by
  have h10 : S 1 0 = S 0 1 := hS.apply 0 1
  have e : 2 * (β * filledEmittance α β γ S)
      = S 0 0 + (β ^ 2 * S 1 1 + 2 * α * β * S 0 1 + α ^ 2 * S 0 0) := by
    rw [filledEmittance]
    linear_combination S 0 0 * hn
  rw [det_fin_two, h10]
  linear_combination (2 * (β * filledEmittance α β γ S)
    + (S 0 0 + (β ^ 2 * S 1 1 + 2 * α * β * S 0 1 + α ^ 2 * S 0 0))) * e

theorem filledEmittance_nonneg (hβ : 0 < β) (hn : β * γ - α ^ 2 = 1) (hS : S.PosSemidef) :
    0 ≤ filledEmittance α β γ S := by
  have h1 : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (S *ᵥ v) := fun v => by
    simpa using hS.dotProduct_mulVec_nonneg v
  have h10 : S 1 0 = S 0 1 := by simpa using hS.isHermitian.apply 0 1
  have h00 := h1 ![1, 0]
  have ha := h1 ![α, β]
  simp [dotProduct, mulVec, Fin.sum_univ_two] at h00 ha
  have e : 2 * (β * filledEmittance α β γ S)
      = S 0 0 + (α * (S 0 0 * α + S 0 1 * β) + β * (S 1 0 * α + S 1 1 * β)) := by
    rw [filledEmittance, h10]
    linear_combination S 0 0 * hn
  refine nonneg_of_mul_nonneg_right ?_ hβ
  linarith

/-- **A beam that does not fit grows**: the filled emittance is at least the emittance. -/
theorem emittance_le_filledEmittance (hβ : 0 < β) (hn : β * γ - α ^ 2 = 1) (hS : S.PosSemidef) :
    emittance S ≤ filledEmittance α β γ S := by
  have h0 := filledEmittance_nonneg hβ hn hS
  have hs : S.IsSymm := by
    have h := hS.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  refine sqrt_le_iff.2 ⟨h0, sub_nonneg.1 ?_⟩
  refine nonneg_of_mul_nonneg_right (?_ : 0 ≤ 4 * β ^ 2 * _) (by positivity)
  rw [four_mul_sq_filled_sub hn hs]
  positivity

/-- Equality holds exactly for a beam that fits the ellipse of the ring. -/
theorem filledEmittance_eq_iff (hβ : 0 < β) (hn : β * γ - α ^ 2 = 1) (hS : S.PosSemidef) :
    filledEmittance α β γ S = emittance S ↔ S = matchedMoments α β γ (emittance S) := by
  constructor
  · intro h
    have hs : S.IsSymm := by
      have h := hS.isHermitian.eq
      rwa [conjTranspose_eq_transpose_of_trivial] at h
    have h10 : S 1 0 = S 0 1 := hs.apply 0 1
    have hdet : 0 ≤ S.det := hS.det_nonneg
    have key := four_mul_sq_filled_sub hn hs
    rw [h, emittance, sq_sqrt hdet, sub_self, mul_zero] at key
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity)).1 key.symm
    rw [sq_eq_zero_iff, sub_eq_zero] at h1
    rw [mul_eq_zero, sq_eq_zero_iff] at h2
    replace h2 := h2.resolve_left four_ne_zero
    have hε : β * emittance S = S 0 0 := by
      rw [← h, filledEmittance]
      linear_combination (S 0 0 / 2) * hn - h1 / 2
    have e01 : S 0 1 = -α * emittance S := by
      refine mul_left_cancel₀ hβ.ne' ?_
      linear_combination h2 + α * hε
    have e11 : S 1 1 = γ * emittance S := by
      refine mul_left_cancel₀ (pow_ne_zero 2 hβ.ne') ?_
      linear_combination -h1 - 2 * α * β * e01 + (α ^ 2 - 1) * hε - β * emittance S * hn
        + 2 * α ^ 2 * hε - 2 * α ^ 2 * hε
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matchedMoments, h10, e01, e11, ← hε, mul_comm]
  · intro h
    have h0 : 0 ≤ emittance S := sqrt_nonneg _
    conv_lhs => rw [h]
    rw [filledEmittance, matchedMoments]
    simp only [Matrix.smul_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, smul_eq_mul]
    linear_combination (emittance S) * hn

end PhysicsMath.Electromagnetism.ParticleBeams
