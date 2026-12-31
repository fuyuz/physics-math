module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The pentagon inequality of Klyachko, Can, Binicioğlu and Shumovsky

Five projections of a three-level system onto vectors `v_k`, where neighbours `v_k`, `v_{k+1}` are
orthogonal, so that each pair of neighbours can be measured together. If every projection has a
value `0` or `1` that does not depend on the neighbour with which it is measured, and at most one
of two neighbours has the value `1`, then the mean of the sum is at most `2`. Quantum mechanics
gives `√5 > 2` for suitable vectors and a suitable state, and `√5` is the largest value that it
allows, which is shown with the argument of Lovász.

## Physical assumptions
The probability to find the outcome of the projection onto the unit vector `v` in the state `ψ`
is `|⟨v, ψ⟩|²` (the Born rule of `Foundations`). The **hypothesis that is refuted** is that there
are values that do not depend on the context. It is not a postulate of the library.

## Main results
- `sum_norm_sq_inner_le_sqrt_five`: **the quantum bound** `∑ |⟨v_k, ψ⟩|² ≤ √5 ‖ψ‖²`
- `sum_norm_sq_inner_pentagonVector`: the value `√5` is reached
- `sum_integral_le_two`: **the pentagon inequality** for noncontextual values
- `not_exists_noncontextual_model`: no such values reproduce the quantum probabilities

## Not covered
Cycles of other lengths, and inequalities that do not need the orthogonality of neighbours.

## References
- A. A. Klyachko, M. A. Can, S. Binicioğlu, A. S. Shumovsky, *Simple Test for Hidden Variables in
  Spin-1 Systems*, Phys. Rev. Lett. 101, 020403 (2008), doi 10.1103/PhysRevLett.101.020403
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate Real

namespace PhysicsMath.QuantumMechanics.Contextuality

/-- The opening angle of the pentagon: `cos² θ = 1/√5`. -/
noncomputable def pentagonCos : ℝ := Real.sqrt (Real.sqrt 5)⁻¹

/-- `sin θ` for the opening angle of the pentagon. -/
noncomputable def pentagonSin : ℝ := Real.sqrt (1 - (Real.sqrt 5)⁻¹)

/-- The five real unit vectors `(sin θ cos(4πk/5), sin θ sin(4πk/5), cos θ)`. -/
noncomputable def pentagonVector (k : Fin 5) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![((pentagonSin * Real.cos (4 * π * k / 5) : ℝ) : ℂ),
    ((pentagonSin * Real.sin (4 * π * k / 5) : ℝ) : ℂ), (pentagonCos : ℂ)]

/-- The state `(0, 0, 1)` on the axis of the pentagon. -/
noncomputable def pentagonState : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]

private theorem inv_sqrt_five_le_one : (Real.sqrt 5)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))

private theorem pentagonCos_sq : pentagonCos ^ 2 = (Real.sqrt 5)⁻¹ :=
  Real.sq_sqrt (inv_nonneg.mpr (Real.sqrt_nonneg _))

private theorem pentagonSin_sq : pentagonSin ^ 2 = 1 - (Real.sqrt 5)⁻¹ :=
  Real.sq_sqrt (sub_nonneg.mpr inv_sqrt_five_le_one)

private theorem inner_pentagonVector (j k : Fin 5) :
    ⟪pentagonVector j, pentagonVector k⟫_ℂ
      = ((pentagonSin ^ 2 * Real.cos (4 * π * k / 5 - 4 * π * j / 5) + pentagonCos ^ 2 : ℝ)
        : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, Real.cos_sub]
  have h0 : 0 ≤ pentagonCos := Real.sqrt_nonneg _
  simp [pentagonVector, abs_of_nonneg h0, -Complex.ofReal_cos, -Complex.ofReal_sin]
  push_cast
  ring

/-- The five vectors are unit vectors. -/
theorem norm_pentagonVector (k : Fin 5) : ‖pentagonVector k‖ = 1 := by
  have h : ‖pentagonVector k‖ ^ 2 = 1 := by
    have := inner_pentagonVector k k
    rw [sub_self, Real.cos_zero, mul_one, pentagonSin_sq, pentagonCos_sq, sub_add_cancel,
      inner_self_eq_norm_sq_to_K] at this
    simpa [← Complex.ofReal_pow] using this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- **Neighbours are orthogonal**: the projections onto `v_k` and `v_{k+1}` can be measured
together. -/
theorem inner_pentagonVector_succ (k : Fin 5) :
    ⟪pentagonVector k, pentagonVector (k + 1)⟫_ℂ = 0 := by
  have hc : Real.cos (4 * π * ((k + 1 : Fin 5) : ℕ) / 5 - 4 * π * (k : ℕ) / 5)
      = -((1 + Real.sqrt 5) / 4) := by
    have h45 : Real.cos (4 * π / 5) = -((1 + Real.sqrt 5) / 4) := by
      rw [← Real.cos_pi_div_five, ← Real.cos_pi_sub]
      congr 1
      ring
    rw [← h45]
    by_cases hk : (k : ℕ) < 4
    · have e : ((k + 1 : Fin 5) : ℕ) = (k : ℕ) + 1 :=
        Fin.val_add_one_of_lt (by simpa [Fin.lt_def] using hk)
      rw [e]
      congr 1
      push_cast
      ring
    · have h4 : ∀ j : Fin 5, ¬(j : ℕ) < 4 → j = 4 := by decide
      have hk4 : k = 4 := h4 k hk
      subst hk4
      have e : ((4 + 1 : Fin 5) : ℕ) = 0 := rfl
      rw [e, ← Real.cos_add_int_mul_two_pi (4 * π / 5) (-2)]
      have e4 : ((4 : Fin 5) : ℕ) = 4 := rfl
      rw [e4]
      congr 1
      push_cast
      ring
  rw [inner_pentagonVector, hc, pentagonSin_sq, pentagonCos_sq]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have : (1 - (Real.sqrt 5)⁻¹) * -((1 + Real.sqrt 5) / 4) + (Real.sqrt 5)⁻¹ = 0 := by
    field_simp
    linear_combination -h5
  rw [this, Complex.ofReal_zero]

/-- **The quantum value** of the pentagon: `∑ |⟨v_k, ψ⟩|² = √5`. -/
theorem sum_norm_sq_inner_pentagonVector :
    ∑ k, ‖⟪pentagonVector k, pentagonState⟫_ℂ‖ ^ 2 = Real.sqrt 5 := by
  have h : ∀ k, ⟪pentagonVector k, pentagonState⟫_ℂ = (pentagonCos : ℂ) := by
    intro k
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [pentagonVector, pentagonState]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [h, Complex.norm_real, Real.norm_eq_abs, sq_abs, pentagonCos_sq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  linear_combination -h5

/-- The state of the pentagon is normalized. -/
theorem norm_pentagonState : ‖pentagonState‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [pentagonState]

private theorem inner_eq_zero_of_neighbours {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (f : Fin 5 → F) (hf : ∀ k, ⟪f k, f (k + 1)⟫_ℂ = 0) (j k : Fin 5)
    (hjk : k = j + 1 ∨ j = k + 1) : ⟪f j, f k⟫_ℂ = 0 := by
  rcases hjk with rfl | rfl
  · exact hf j
  · exact inner_eq_zero_symm.mp (hf k)

/-- **The quantum bound** (Lovász): for any unit vectors with orthogonal neighbours in any inner
product space, `∑ |⟨v_k, ψ⟩|² ≤ √5 ‖ψ‖²`. -/
theorem sum_norm_sq_inner_le_sqrt_five {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : Fin 5 → E) (hv : ∀ k, ‖v k‖ = 1)
    (horth : ∀ k, ⟪v k, v (k + 1)⟫_ℂ = 0) (ψ : E) :
    ∑ k, ‖⟪v k, ψ⟫_ℂ‖ ^ 2 ≤ Real.sqrt 5 * ‖ψ‖ ^ 2 := by
  -- the same pentagon in the order `0, 3, 1, 4, 2`: now the non-neighbours are orthogonal
  set u : Fin 5 → EuclideanSpace ℂ (Fin 3) := fun k => pentagonVector (3 * k) with hu
  set w : Fin 5 → PiLp 2 (fun _ : Fin 3 => E) := fun k => WithLp.toLp 2 fun i => u k i • v k with hw
  set Ψ : PiLp 2 (fun _ : Fin 3 => E) := WithLp.toLp 2 fun i => pentagonState i • ψ with hΨ
  have htensor : ∀ (a b : EuclideanSpace ℂ (Fin 3)) (x y : E),
      ⟪WithLp.toLp 2 (fun i => a i • x), WithLp.toLp 2 (fun i => b i • y)⟫_ℂ
        = ⟪a, b⟫_ℂ * ⟪x, y⟫_ℂ := by
    intro a b x y
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [inner_smul_left, inner_smul_right, RCLike.inner_apply]
    ring
  have hon : Orthonormal ℂ w := by
    refine ⟨fun k => ?_, fun j k hjk => ?_⟩
    · have h1 : ‖w k‖ ^ 2 = 1 := by
        have := htensor (u k) (u k) (v k) (v k)
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
          hu, norm_pentagonVector, hv] at this
        simpa [hw, hu, ← Complex.ofReal_pow] using this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
    · simp only [hw]
      rw [htensor]
      have hcases : ∀ j k : Fin 5, j ≠ k → (k = j + 1 ∨ j = k + 1)
          ∨ (3 * k = 3 * j + 1 ∨ 3 * j = 3 * k + 1) := by decide
      rcases hcases j k hjk with h | h
      · rw [inner_eq_zero_of_neighbours v horth j k h, mul_zero]
      · have h0 : ⟪u j, u k⟫_ℂ = 0 :=
          inner_eq_zero_of_neighbours pentagonVector inner_pentagonVector_succ _ _ h
        rw [h0, zero_mul]
  have hΨn : ‖Ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have := htensor pentagonState pentagonState ψ ψ
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      norm_pentagonState] at this
    simpa [hΨ, ← Complex.ofReal_pow] using this
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hterm : ∀ k, ‖⟪w k, Ψ⟫_ℂ‖ ^ 2 = (Real.sqrt 5)⁻¹ * ‖⟪v k, ψ⟫_ℂ‖ ^ 2 := by
    intro k
    have h : ⟪u k, pentagonState⟫_ℂ = (pentagonCos : ℂ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [hu, pentagonVector, pentagonState]
    rw [hw, hΨ, htensor, h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      pentagonCos_sq]
  have hb := hon.sum_inner_products_le Ψ (s := Finset.univ)
  simp only [hterm, hΨn] at hb
  rw [← Finset.mul_sum, inv_mul_le_iff₀ h0] at hb
  exact hb

/-- With values `0` or `1` of which no two neighbouring ones are both `1`, at most two are `1`. -/
theorem sum_le_two {a : Fin 5 → ℝ} (h01 : ∀ k, a k = 0 ∨ a k = 1)
    (hex : ∀ k, a k * a (k + 1) = 0) : ∑ k, a k ≤ 2 := by
  have h0 := hex 0
  have h1 := hex 1
  have h2 := hex 2
  have h3 := hex 3
  have h4 := hex 4
  simp only [show (0 : Fin 5) + 1 = 1 from rfl, show (1 : Fin 5) + 1 = 2 from rfl,
    show (2 : Fin 5) + 1 = 3 from rfl, show (3 : Fin 5) + 1 = 4 from rfl,
    show (4 : Fin 5) + 1 = 0 from rfl] at h0 h1 h2 h3 h4
  rw [Fin.sum_univ_five]
  rcases h01 0 with e0 | e0 <;> rcases h01 1 with e1 | e1 <;> rcases h01 2 with e2 | e2 <;>
    rcases h01 3 with e3 | e3 <;> rcases h01 4 with e4 | e4 <;>
    simp [e0, e1, e2, e3, e4] at h0 h1 h2 h3 h4 ⊢ <;> norm_num

/-- **The pentagon inequality**: for values that do not depend on the context, distributed with any
probability measure, the mean of the sum is at most `2`. -/
theorem sum_integral_le_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Fin 5 → Ω → ℝ) (hm : ∀ k, AEStronglyMeasurable (a k) μ)
    (h01 : ∀ k ω, a k ω = 0 ∨ a k ω = 1) (hex : ∀ k ω, a k ω * a (k + 1) ω = 0) :
    ∑ k, ∫ ω, a k ω ∂μ ≤ 2 := by
  have hi : ∀ k, Integrable (a k) μ := fun k => by
    refine (integrable_const (1 : ℝ)).mono' (hm k) (ae_of_all _ fun ω => ?_)
    rcases h01 k ω with h | h <;> simp [h]
  rw [← integral_finsetSum _ fun k _ => hi k]
  refine (integral_mono (integrable_finsetSum _ fun k _ => hi k) (integrable_const 2)
    fun ω => sum_le_two (fun k => h01 k ω) fun k => hex k ω).trans_eq ?_
  simp

/-- **No noncontextual values** reproduce the probabilities of quantum mechanics for the five
vectors of the pentagon. -/
theorem not_exists_noncontextual_model {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    ¬∃ a : Fin 5 → Ω → ℝ, (∀ k, AEStronglyMeasurable (a k) μ)
      ∧ (∀ k ω, a k ω = 0 ∨ a k ω = 1) ∧ (∀ k ω, a k ω * a (k + 1) ω = 0)
      ∧ ∀ k, ∫ ω, a k ω ∂μ = ‖⟪pentagonVector k, pentagonState⟫_ℂ‖ ^ 2 := by
  rintro ⟨a, hm, h01, hex, hq⟩
  have h := sum_integral_le_two μ a hm h01 hex
  simp only [hq, sum_norm_sq_inner_pentagonVector] at h
  have : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt zero_le_two]
    norm_num
  linarith

end PhysicsMath.QuantumMechanics.Contextuality
