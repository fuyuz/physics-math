module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import PhysicsMath.Optics.Crystals.Basic

/-!
# Fresnel's equation, and the optic axes

With the principal axes of the crystal as coordinate axes, `ε = diag(ε₀, ε₁, ε₂)` (the principal
values are numbered from `0`). A wave with the index `n` in the direction `s` exists exactly if
`N = n²` satisfies Fresnel's quadratic equation. For `ε₀ ≤ ε₁ ≤ ε₂` one root lies in `[ε₀, ε₁]`
and one in `[ε₁, ε₂]`. In a biaxial crystal, `ε₀ < ε₁ < ε₂`, the two roots agree in exactly two
directions up to sign, the optic axes.

## Physical assumptions
Those of `Crystals/Basic.lean` with `D = εE` and a diagonal `ε`.

Not covered: refraction at a surface of the crystal.

## Main results
- `exists_isCrystalWave_iff`: a nonzero wave exists exactly if Fresnel's equation holds
- `fresnel_factorization`: the two roots and where they lie
- `fresnel_double_root_iff`: the condition for a double root
- `exists_optic_axes`: there are exactly two optic axes

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
- L. D. Landau, E. M. Lifshitz, *Electrodynamics of Continuous Media* (Course of Theoretical
  Physics, vol. 8)
-/

@[expose] public section

open Complex Matrix Set PhysicsMath.Optics.Interfaces

namespace PhysicsMath.Optics.Crystals

variable {a s : Fin 3 → ℝ}

/-- The leading coefficient `Σ ε_i s_i²` of Fresnel's equation. -/
def fresnelCoefficient (a s : Fin 3 → ℝ) : ℝ := a 0 * s 0 ^ 2 + a 1 * s 1 ^ 2 + a 2 * s 2 ^ 2

/-- **Fresnel's polynomial** `(Σ ε_i s_i²) N² - (Σ s_i² ε_i (ε_j + ε_k)) N + ε₀ε₁ε₂`. -/
def fresnelPolynomial (a s : Fin 3 → ℝ) (N : ℝ) : ℝ :=
  fresnelCoefficient a s * N ^ 2
    - (s 0 ^ 2 * a 0 * (a 1 + a 2) + s 1 ^ 2 * a 1 * (a 0 + a 2)
      + s 2 ^ 2 * a 2 * (a 0 + a 1)) * N
    + a 0 * a 1 * a 2

theorem sum_sq_of_unit (hs : s ⬝ᵥ s = 1) : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 1 := by
  rw [← hs]
  simp only [dotProduct, Fin.sum_univ_three, sq]

/-- **Fresnel's equation**: a wave with a nonzero field and the index `n` in the direction `s`
exists exactly if `n²` is a root of Fresnel's polynomial. -/
theorem exists_isCrystalWave_iff (hs : s ⬝ᵥ s = 1) (n : ℝ) :
    (∃ e : Fin 3 → ℂ, e ≠ 0 ∧ IsCrystalWave (diagonal a) s n e)
      ↔ fresnelPolynomial a s (n ^ 2) = 0 := by
  set N : ℂ := (n : ℂ) ^ 2 with hN
  set σ := complexVector s with hσ
  set M : Matrix (Fin 3) (Fin 3) ℂ :=
    diagonal (fun i => N - a i) - N • vecMulVec σ σ with hM
  have hMe : ∀ e : Fin 3 → ℂ, M *ᵥ e = 0 ↔ IsCrystalWave (diagonal a) s n e := by
    intro e
    have h : M *ᵥ e = N • (e - (σ ⬝ᵥ e) • σ) - displacement (diagonal a) e := by
      funext i
      have hd : displacement (diagonal a) e i = a i * e i := by
        rw [displacement, diagonal_map ofReal_zero, mulVec_diagonal]
      have hv : (vecMulVec σ σ *ᵥ e) i = (σ ⬝ᵥ e) * σ i := by
        simp only [mulVec, vecMulVec_apply, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hM, sub_mulVec, Pi.sub_apply, mulVec_diagonal, smul_mulVec, Pi.smul_apply, hv,
        Pi.sub_apply, hd]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [h, sub_eq_zero, IsCrystalWave]
  have hdet : M.det = -((fresnelPolynomial a s (n ^ 2) : ℝ) : ℂ) := by
    have hs' : (s 0 : ℂ) ^ 2 + (s 1 : ℂ) ^ 2 + (s 2 : ℂ) ^ 2 = 1 := by
      exact_mod_cast sum_sq_of_unit hs
    have e : ∀ i j, M i j = (if i = j then N - a i else 0) - N * ((s i : ℂ) * (s j : ℂ)) := by
      intro i j
      simp [hM, hσ, complexVector, diagonal_apply, vecMulVec_apply]
    rw [det_fin_three]
    simp only [e, Fin.reduceEq, ite_true, ite_false, fresnelPolynomial, fresnelCoefficient]
    push_cast
    rw [← hN]
    linear_combination (-(N ^ 3 - (a 0 + a 1 + a 2) * N ^ 2
      + (a 0 * a 1 + a 0 * a 2 + a 1 * a 2) * N)) * hs'
  calc (∃ e : Fin 3 → ℂ, e ≠ 0 ∧ IsCrystalWave (diagonal a) s n e)
      ↔ ∃ e ≠ 0, M *ᵥ e = 0 := by simp only [hMe]
    _ ↔ M.det = 0 := exists_mulVec_eq_zero_iff
    _ ↔ fresnelPolynomial a s (n ^ 2) = 0 := by rw [hdet, neg_eq_zero, ofReal_eq_zero]

theorem fresnelPolynomial_first (hs : s ⬝ᵥ s = 1) :
    fresnelPolynomial a s (a 0) = a 0 * s 0 ^ 2 * ((a 1 - a 0) * (a 2 - a 0)) := by
  unfold fresnelPolynomial fresnelCoefficient
  linear_combination (-(a 0 * a 1 * a 2)) * sum_sq_of_unit hs

theorem fresnelPolynomial_middle (hs : s ⬝ᵥ s = 1) :
    fresnelPolynomial a s (a 1) = -(a 1 * s 1 ^ 2 * ((a 1 - a 0) * (a 2 - a 1))) := by
  unfold fresnelPolynomial fresnelCoefficient
  linear_combination (-(a 0 * a 1 * a 2)) * sum_sq_of_unit hs

theorem fresnelPolynomial_last (hs : s ⬝ᵥ s = 1) :
    fresnelPolynomial a s (a 2) = a 2 * s 2 ^ 2 * ((a 2 - a 0) * (a 2 - a 1)) := by
  unfold fresnelPolynomial fresnelCoefficient
  linear_combination (-(a 0 * a 1 * a 2)) * sum_sq_of_unit hs

theorem fresnelCoefficient_mem (hs : s ⬝ᵥ s = 1) (h01 : a 0 ≤ a 1) (h12 : a 1 ≤ a 2) :
    fresnelCoefficient a s ∈ Icc (a 0) (a 2) := by
  have h := sum_sq_of_unit hs
  unfold fresnelCoefficient
  have e0 : a 0 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) = a 0 := by rw [h, mul_one]
  have e2 : a 2 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) = a 2 := by rw [h, mul_one]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 h01) (sq_nonneg (s 1)),
      mul_nonneg (sub_nonneg.2 (h01.trans h12)) (sq_nonneg (s 2))]
  · nlinarith [mul_nonneg (sub_nonneg.2 h12) (sq_nonneg (s 1)),
      mul_nonneg (sub_nonneg.2 (h01.trans h12)) (sq_nonneg (s 0))]

/-- A quadratic with two distinct roots is the product of the linear factors. -/
private theorem factor_of_roots {A B C x y : ℝ} (hxy : x ≠ y) (hx : A * x ^ 2 - B * x + C = 0)
    (hy : A * y ^ 2 - B * y + C = 0) (N : ℝ) :
    A * N ^ 2 - B * N + C = A * (N - x) * (N - y) := by
  have h : A * (x + y) - B = 0 := by
    have h : (x - y) * (A * (x + y) - B) = 0 := by linear_combination hx - hy
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hxy)
  linear_combination hx + (N - x) * h

/-- **The two roots of Fresnel's equation** lie in `[ε₀, ε₁]` and in `[ε₁, ε₂]`. -/
theorem fresnel_factorization (hs : s ⬝ᵥ s = 1) (h0 : 0 < a 0) (h01 : a 0 ≤ a 1)
    (h12 : a 1 ≤ a 2) :
    ∃ N₁ ∈ Icc (a 0) (a 1), ∃ N₂ ∈ Icc (a 1) (a 2),
      ∀ N, fresnelPolynomial a s N = fresnelCoefficient a s * (N - N₁) * (N - N₂) := by
  have hA := fresnelCoefficient_mem hs h01 h12
  have hA0 : 0 < fresnelCoefficient a s := h0.trans_le hA.1
  have ha1 : 0 < a 1 := h0.trans_le h01
  have hc : Continuous (fresnelPolynomial a s) := by
    unfold fresnelPolynomial
    fun_prop
  have f0 : 0 ≤ fresnelPolynomial a s (a 0) := by
    rw [fresnelPolynomial_first hs]
    exact mul_nonneg (mul_nonneg h0.le (sq_nonneg _))
      (mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 (h01.trans h12)))
  have f1 : fresnelPolynomial a s (a 1) ≤ 0 := by
    rw [fresnelPolynomial_middle hs, neg_nonpos]
    exact mul_nonneg (mul_nonneg ha1.le (sq_nonneg _))
      (mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 h12))
  have f2 : 0 ≤ fresnelPolynomial a s (a 2) := by
    rw [fresnelPolynomial_last hs]
    exact mul_nonneg (mul_nonneg (ha1.le.trans h12) (sq_nonneg _))
      (mul_nonneg (sub_nonneg.2 (h01.trans h12)) (sub_nonneg.2 h12))
  rcases f1.lt_or_eq with f1 | f1
  · obtain ⟨x, hx, ex⟩ := intermediate_value_Icc' h01 hc.continuousOn ⟨f1.le, f0⟩
    obtain ⟨y, hy, ey⟩ := intermediate_value_Icc h12 hc.continuousOn ⟨f1.le, f2⟩
    have hxy : x ≠ y := by
      intro h
      have : x = a 1 := le_antisymm hx.2 (h ▸ hy.1)
      rw [← this, ex] at f1
      exact lt_irrefl _ f1
    exact ⟨x, hx, y, hy, factor_of_roots hxy ex ey⟩
  -- `ε₁` is a root; the other one is `ε₀ε₂ / Σ ε_i s_i²`
  set N' := a 0 * a 2 / fresnelCoefficient a s with hN'
  have key : ∀ N, fresnelPolynomial a s N
      = fresnelCoefficient a s * (N - a 1) * (N - N') := by
    intro N
    have hAN : fresnelCoefficient a s * N' = a 0 * a 2 := mul_div_cancel₀ _ hA0.ne'
    have hB : a 1 * (s 0 ^ 2 * a 0 * (a 1 + a 2) + s 1 ^ 2 * a 1 * (a 0 + a 2)
        + s 2 ^ 2 * a 2 * (a 0 + a 1))
        = a 1 * (fresnelCoefficient a s * a 1 + a 0 * a 2) := by
      unfold fresnelPolynomial at f1
      linear_combination -f1
    have hB' := mul_left_cancel₀ ha1.ne' hB
    unfold fresnelPolynomial
    linear_combination (-N) * hB' + (N - a 1) * hAN
  have hN'0 : a 0 ≤ N' := by
    rw [hN', le_div_iff₀ hA0]
    exact mul_le_mul_of_nonneg_left hA.2 h0.le
  have hN'2 : N' ≤ a 2 := by
    rw [hN', div_le_iff₀ hA0, mul_comm]
    exact mul_le_mul_of_nonneg_left hA.1 (ha1.le.trans h12)
  rcases le_total N' (a 1) with h | h
  · refine ⟨N', ⟨hN'0, h⟩, a 1, ⟨le_rfl, h12⟩, fun N => ?_⟩
    rw [key]
    ring
  · exact ⟨a 1, ⟨h01, le_rfl⟩, N', ⟨h, hN'2⟩, key⟩

/-- **The two indices agree** in a biaxial crystal exactly for `s₁ = 0` and
`s₀² (1/ε₁ - 1/ε₂) = s₂² (1/ε₀ - 1/ε₁)`. -/
theorem fresnel_double_root_iff (hs : s ⬝ᵥ s = 1) (h0 : 0 < a 0) (h01 : a 0 < a 1)
    (h12 : a 1 < a 2) :
    (∃ N₀, ∀ N, fresnelPolynomial a s N = fresnelCoefficient a s * (N - N₀) ^ 2)
      ↔ s 1 = 0 ∧ s 0 ^ 2 * ((a 1)⁻¹ - (a 2)⁻¹) = s 2 ^ 2 * ((a 0)⁻¹ - (a 1)⁻¹) := by
  have ha1 : 0 < a 1 := h0.trans h01
  have ha2 : 0 < a 2 := ha1.trans h12
  have hA0 : 0 < fresnelCoefficient a s :=
    h0.trans_le (fresnelCoefficient_mem hs h01.le h12.le).1
  have hu := sum_sq_of_unit hs
  have cond : s 0 ^ 2 * ((a 1)⁻¹ - (a 2)⁻¹) = s 2 ^ 2 * ((a 0)⁻¹ - (a 1)⁻¹)
      ↔ s 0 ^ 2 * a 0 * (a 2 - a 1) = s 2 ^ 2 * a 2 * (a 1 - a 0) := by
    rw [inv_sub_inv ha1.ne' ha2.ne', inv_sub_inv h0.ne' ha1.ne', mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (mul_ne_zero ha1.ne' ha2.ne') (mul_ne_zero h0.ne' ha1.ne')]
    constructor
    · intro h
      exact mul_left_cancel₀ ha1.ne' (by linear_combination h)
    · intro h
      linear_combination a 1 * h
  rw [cond]
  have double : s 1 = 0 → (s 0 ^ 2 * a 0 * (a 2 - a 1) = s 2 ^ 2 * a 2 * (a 1 - a 0)
      ↔ fresnelCoefficient a s * a 1 = a 0 * a 2) := by
    intro h1
    rw [h1] at hu
    have e : fresnelCoefficient a s * a 1 - a 0 * a 2
        = -(s 0 ^ 2 * a 0 * (a 2 - a 1) - s 2 ^ 2 * a 2 * (a 1 - a 0)) := by
      unfold fresnelCoefficient
      rw [h1]
      linear_combination (a 0 * a 2) * hu
    rw [← sub_eq_zero, ← sub_eq_zero (b := a 0 * a 2), e, neg_eq_zero]
  constructor
  · rintro ⟨N₀, h⟩
    obtain ⟨x, hx, y, hy, hf⟩ := fresnel_factorization hs h0 h01.le h12.le
    have root : ∀ z, fresnelPolynomial a s z = 0 → z = N₀ := by
      intro z hz
      rw [h, mul_eq_zero, or_iff_right hA0.ne', pow_eq_zero_iff two_ne_zero, sub_eq_zero] at hz
      exact hz
    have ex := root x (by rw [hf, sub_self, mul_zero, zero_mul])
    have ey := root y (by rw [hf, sub_self, mul_zero])
    have hN : N₀ = a 1 := le_antisymm (ex ▸ hx.2) (ey ▸ hy.1)
    rw [hN] at h
    have f1 := h (a 1)
    rw [sub_self, zero_pow two_ne_zero, mul_zero, fresnelPolynomial_middle hs, neg_eq_zero] at f1
    have h1 : s 1 = 0 := by
      have p : (a 1 - a 0) * (a 2 - a 1) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.2 h01.ne') (sub_ne_zero.2 h12.ne')
      rcases mul_eq_zero.1 ((mul_eq_zero.1 f1).resolve_right p) with h | h
      · exact absurd h ha1.ne'
      · exact (pow_eq_zero_iff two_ne_zero).1 h
    refine ⟨h1, (double h1).2 ?_⟩
    have f0 := h 0
    unfold fresnelPolynomial at f0
    refine mul_left_cancel₀ ha1.ne' ?_
    linear_combination -f0
  · rintro ⟨h1, h2⟩
    have hA := (double h1).1 h2
    refine ⟨a 1, fun N => ?_⟩
    have hB : s 0 ^ 2 * a 0 * (a 1 + a 2) + s 1 ^ 2 * a 1 * (a 0 + a 2)
        + s 2 ^ 2 * a 2 * (a 0 + a 1) = 2 * (fresnelCoefficient a s * a 1) := by
      have f1 := fresnelPolynomial_middle (a := a) hs
      rw [h1, zero_pow two_ne_zero, mul_zero, zero_mul, neg_zero] at f1
      unfold fresnelPolynomial at f1
      rw [h1] at f1 ⊢
      refine mul_left_cancel₀ ha1.ne' ?_
      linear_combination -f1 - a 1 * hA
    unfold fresnelPolynomial
    rw [hB]
    linear_combination (-(a 1)) * hA

/-- **A biaxial crystal has exactly two optic axes**: there are `α, β > 0` with `α² + β² = 1`
such that the two indices agree exactly in the directions `±(α, 0, β)` and `±(α, 0, -β)`. -/
theorem exists_optic_axes (h0 : 0 < a 0) (h01 : a 0 < a 1) (h12 : a 1 < a 2) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α ^ 2 + β ^ 2 = 1 ∧ ∀ s : Fin 3 → ℝ, s ⬝ᵥ s = 1 →
      ((∃ N₀, ∀ N, fresnelPolynomial a s N = fresnelCoefficient a s * (N - N₀) ^ 2)
        ↔ ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧ s = ![σ * α, 0, τ * β]) := by
  have ha1 : 0 < a 1 := h0.trans h01
  set p := (a 0)⁻¹ - (a 1)⁻¹ with hp
  set q := (a 1)⁻¹ - (a 2)⁻¹ with hq
  have p0 : 0 < p := sub_pos.2 (inv_strictAnti₀ h0 h01)
  have q0 : 0 < q := sub_pos.2 (inv_strictAnti₀ ha1 h12)
  have hpq : 0 < p + q := add_pos p0 q0
  have hα : √(p / (p + q)) ^ 2 = p / (p + q) := Real.sq_sqrt (div_pos p0 hpq).le
  have hβ : √(q / (p + q)) ^ 2 = q / (p + q) := Real.sq_sqrt (div_pos q0 hpq).le
  have h1 : p / (p + q) + q / (p + q) = 1 := by rw [← add_div, div_self hpq.ne']
  refine ⟨√(p / (p + q)), √(q / (p + q)), Real.sqrt_pos.2 (div_pos p0 hpq),
    Real.sqrt_pos.2 (div_pos q0 hpq), by rw [hα, hβ, h1], fun s hs => ?_⟩
  rw [fresnel_double_root_iff hs h0 h01 h12, ← hp, ← hq]
  have hu := sum_sq_of_unit hs
  have sign : ∀ x y : ℝ, x ^ 2 = y ^ 2 → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ x = σ * y := by
    intro x y h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, h]⟩
  constructor
  · rintro ⟨h1', h2⟩
    rw [h1'] at hu
    have e0 : s 0 ^ 2 = p / (p + q) := by
      rw [eq_div_iff hpq.ne']
      linear_combination h2 + p * hu
    have e2 : s 2 ^ 2 = q / (p + q) := by
      rw [eq_div_iff hpq.ne']
      linear_combination -h2 + q * hu
    obtain ⟨σ, hσ, es⟩ := sign _ _ (e0.trans hα.symm)
    obtain ⟨τ, hτ, et⟩ := sign _ _ (e2.trans hβ.symm)
    refine ⟨σ, τ, hσ, hτ, funext fun i => ?_⟩
    fin_cases i
    exacts [es, h1', et]
  · rintro ⟨σ, τ, hσ, hτ, rfl⟩
    have sq1 : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ ^ 2 = 1 := by
      rintro σ (rfl | rfl) <;> norm_num
    refine ⟨rfl, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      mul_pow, sq1 σ hσ, sq1 τ hτ, one_mul, hα, hβ]
    ring

end PhysicsMath.Optics.Crystals
