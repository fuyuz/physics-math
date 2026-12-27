module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import PhysicsMath.Mathematics.BoundedTransfer

/-!
# Operators defined by a family of measures

Let `μ_ψ`, `ψ ∈ H`, be finite measures with total mass `‖ψ‖²` which satisfy the linear identities
that the numbers `⟪ψ, T ψ⟫` satisfy for every operator `T`. Then for every bounded measurable `f`
there is a bounded operator `∫f` with `⟪ψ, (∫f) ψ⟫ = ∫ f dμ_ψ`. Both the integral against a
projection-valued measure and the Borel functional calculus of a self-adjoint operator are obtained
in this way. Pure mathematics; no physical assumption is used.

## Main definitions
- `QuadraticMeasures α H`
- `QuadraticMeasures.op f`: the operator `∫f`

## Main results
- `inner_op_self`: `⟪ψ, (∫f) ψ⟫ = ∫ f dμ_ψ`
- `op_add`, `op_smul`, `op_one`, `adjoint_op`
- `op_mul`, `op_mul_of_class`: `∫(fg) = ∫f ∫g`, if this holds on a class of test functions

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VII.2
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

/-- Two operators on a complex inner product space with the same quadratic form are equal. -/
theorem clm_ext_inner_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S T : H →L[ℂ] H} (h : ∀ ψ, ⟪ψ, S ψ⟫_ℂ = ⟪ψ, T ψ⟫_ℂ) : S = T := by
  refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).mp fun ψ => ?_)
  rw [← inner_conj_symm]
  conv_rhs => rw [← inner_conj_symm]
  exact congrArg _ (h ψ)

/-- Finite measures labelled by the vectors of a Hilbert space that behave like the quadratic forms
`⟪ψ, E(s) ψ⟫` of a projection-valued measure `E`. -/
structure QuadraticMeasures (α H : Type*) [MeasurableSpace α] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  /-- The measure `μ_ψ`. -/
  measure : H → Measure α
  /-- The measures are finite. -/
  isFiniteMeasure : ∀ ψ, IsFiniteMeasure (measure ψ)
  /-- The total mass of `μ_ψ` is `‖ψ‖²`. -/
  real_univ : ∀ ψ, (measure ψ).real Set.univ = ‖ψ‖ ^ 2
  /-- A linear identity that holds for `⟪χ j, T (χ j)⟫` for every operator `T` holds for the
  measures `μ_(χ j)`. -/
  compat : ∀ (n : ℕ) (c : Fin n → ℂ) (χ : Fin n → H),
    (∀ T : H →L[ℂ] H, ∑ j, c j * ⟪χ j, T (χ j)⟫_ℂ = 0) →
    ∀ s, MeasurableSet s → ∑ j, c j * ∫ x, s.indicator (1 : α → ℂ) x ∂measure (χ j) = 0

namespace QuadraticMeasures

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (μ : QuadraticMeasures α H) {f g : α → ℂ}

instance (ψ : H) : IsFiniteMeasure (μ.measure ψ) := μ.isFiniteMeasure ψ

/-- `∫ f dμ_ψ`. -/
noncomputable def quad (f : α → ℂ) (ψ : H) : ℂ := ∫ x, f x ∂μ.measure ψ

/-- The sesquilinear form obtained from `quad` by polarization. -/
noncomputable def polar (f : α → ℂ) (φ ψ : H) : ℂ :=
  (μ.quad f (φ + ψ) - μ.quad f (φ - ψ) - Complex.I * μ.quad f (φ + Complex.I • ψ)
    + Complex.I * μ.quad f (φ - Complex.I • ψ)) / 4

/-- The linear identities carry over from operators to bounded measurable functions. -/
theorem sum_quad_eq_zero (hf : IsBddMeasurable f) {n : ℕ} (c : Fin n → ℂ) (χ : Fin n → H)
    (h : ∀ T : H →L[ℂ] H, ∑ j, c j * ⟪χ j, T (χ j)⟫_ℂ = 0) : ∑ j, c j * μ.quad f (χ j) = 0 := by
  have := sum_integral_eq_zero_of_indicator (fun j => μ.measure (χ j)) c (fun _ => 1)
    (fun _ => IsBddMeasurable.one) (fun s hs => by simpa using μ.compat n c χ h s hs) hf
  simpa [quad] using this

/-- `polar` is additive in the second argument. -/
theorem polar_add_right (hf : IsBddMeasurable f) (φ ψ χ : H) :
    μ.polar f φ (ψ + χ) = μ.polar f φ ψ + μ.polar f φ χ := by
  have h := μ.sum_quad_eq_zero hf
    ![1, -1, -Complex.I, Complex.I, -1, 1, Complex.I, -Complex.I, -1, 1, Complex.I, -Complex.I]
    ![φ + (ψ + χ), φ - (ψ + χ), φ + Complex.I • (ψ + χ), φ - Complex.I • (ψ + χ),
      φ + ψ, φ - ψ, φ + Complex.I • ψ, φ - Complex.I • ψ,
      φ + χ, φ - χ, φ + Complex.I • χ, φ - Complex.I • χ] (fun T => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        map_add, map_sub, map_smul, smul_add, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      ring_nf)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  unfold polar
  linear_combination h / 4

/-- `polar` is additive in the first argument. -/
theorem polar_add_left (hf : IsBddMeasurable f) (φ ψ χ : H) :
    μ.polar f (φ + ψ) χ = μ.polar f φ χ + μ.polar f ψ χ := by
  have h := μ.sum_quad_eq_zero hf
    ![1, -1, -Complex.I, Complex.I, -1, 1, Complex.I, -Complex.I, -1, 1, Complex.I, -Complex.I]
    ![φ + ψ + χ, φ + ψ - χ, φ + ψ + Complex.I • χ, φ + ψ - Complex.I • χ,
      φ + χ, φ - χ, φ + Complex.I • χ, φ - Complex.I • χ,
      ψ + χ, ψ - χ, ψ + Complex.I • χ, ψ - Complex.I • χ] (fun T => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      ring_nf)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  unfold polar
  linear_combination h / 4

/-- `polar` is linear in the second argument. -/
theorem polar_smul_right (hf : IsBddMeasurable f) (a : ℂ) (φ ψ : H) :
    μ.polar f φ (a • ψ) = a * μ.polar f φ ψ := by
  have h := μ.sum_quad_eq_zero hf
    ![1, -1, -Complex.I, Complex.I, -a, a, a * Complex.I, -(a * Complex.I)]
    ![φ + a • ψ, φ - a • ψ, φ + Complex.I • a • ψ, φ - Complex.I • a • ψ,
      φ + ψ, φ - ψ, φ + Complex.I • ψ, φ - Complex.I • ψ] (fun T => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      ring_nf
      simp only [Complex.I_sq]
      ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  unfold polar
  linear_combination h / 4

/-- `polar` is conjugate linear in the first argument. -/
theorem polar_smul_left (hf : IsBddMeasurable f) (a : ℂ) (φ ψ : H) :
    μ.polar f (a • φ) ψ = conj a * μ.polar f φ ψ := by
  have h := μ.sum_quad_eq_zero hf
    ![1, -1, -Complex.I, Complex.I, -conj a, conj a, conj a * Complex.I, -(conj a * Complex.I)]
    ![a • φ + ψ, a • φ - ψ, a • φ + Complex.I • ψ, a • φ - Complex.I • ψ,
      φ + ψ, φ - ψ, φ + Complex.I • ψ, φ - Complex.I • ψ] (fun T => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      ring_nf
      simp only [Complex.I_sq]
      ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  unfold polar
  linear_combination h / 4

/-- On the diagonal `polar` is `∫ f dμ_ψ`. -/
theorem polar_self (hf : IsBddMeasurable f) (ψ : H) : μ.polar f ψ ψ = μ.quad f ψ := by
  have h := μ.sum_quad_eq_zero hf
    ![1, -1, -Complex.I, Complex.I, -4]
    ![ψ + ψ, ψ - ψ, ψ + Complex.I • ψ, ψ - Complex.I • ψ, ψ] (fun T => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      ring_nf)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  unfold polar
  linear_combination h / 4

/-- `‖∫ f dμ_ψ‖ ≤ sup ‖f‖ · ‖ψ‖²`. -/
theorem norm_quad_le {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (ψ : H) : ‖μ.quad f ψ‖ ≤ C * ‖ψ‖ ^ 2 := by
  have := norm_integral_le_of_norm_le_const (μ := μ.measure ψ) (f := f)
    (Filter.Eventually.of_forall hC)
  rwa [μ.real_univ] at this

/-- The bound of the polarized form. -/
theorem norm_polar_le (hf : IsBddMeasurable f) {C : ℝ} (_hC0 : 0 ≤ C) (hC : ∀ x, ‖f x‖ ≤ C)
    (φ ψ : H) : ‖μ.polar f φ ψ‖ ≤ 2 * C * ‖φ‖ * ‖ψ‖ := by
  have h1 : ∀ φ ψ : H, ‖μ.polar f φ ψ‖ ≤ C * (‖φ‖ ^ 2 + ‖ψ‖ ^ 2) := by
    intro φ ψ
    have p1 := parallelogram_law_with_norm ℂ φ ψ
    have p2 := parallelogram_law_with_norm ℂ φ (Complex.I • ψ)
    rw [norm_smul, Complex.norm_I, one_mul] at p2
    have b := fun χ => μ.norm_quad_le hC χ
    have hI : ∀ z : ℂ, ‖Complex.I * z‖ = ‖z‖ := fun z => by
      rw [norm_mul, Complex.norm_I, one_mul]
    unfold polar
    rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, div_le_iff₀ (by norm_num)]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
      le_rfl).trans ?_
    rw [hI, hI]
    refine (add_le_add (add_le_add (add_le_add (b _) (b _)) (b _)) (b _)).trans
      (le_of_eq ?_)
    linear_combination C * p1 + C * p2
  rcases eq_or_ne φ 0 with rfl | hφ
  · have := μ.polar_smul_left hf 0 0 ψ
    rw [zero_smul, map_zero, zero_mul] at this
    simp [this]
  rcases eq_or_ne ψ 0 with rfl | hψ
  · have := μ.polar_smul_right hf 0 φ 0
    rw [zero_smul, zero_mul] at this
    simp [this]
  have hp : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  have hq : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have key := h1 (((‖φ‖ : ℂ))⁻¹ • φ) (((‖ψ‖ : ℂ))⁻¹ • ψ)
  have n1 : ‖((‖φ‖ : ℂ))⁻¹ • φ‖ = 1 := norm_smul_inv_norm hφ
  have n2 : ‖((‖ψ‖ : ℂ))⁻¹ • ψ‖ = 1 := norm_smul_inv_norm hψ
  rw [n1, n2, μ.polar_smul_left hf, μ.polar_smul_right hf, norm_mul, norm_mul, RCLike.norm_conj,
    norm_inv, norm_inv, Complex.norm_real, Complex.norm_real, norm_norm, norm_norm, ← mul_assoc,
    ← mul_inv, inv_mul_le_iff₀ (mul_pos hp hq)] at key
  exact key.trans (le_of_eq (by ring))

variable [CompleteSpace H]

/-- The sesquilinear form of a bounded measurable function. -/
noncomputable def sesq (hf : IsBddMeasurable f) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (μ.polar f) (μ.polar_add_left hf)
      (μ.polar_smul_left hf) (μ.polar_add_right hf) (μ.polar_smul_right hf))
    (2 * hf.exists_nonneg_bound.choose) (fun φ ψ =>
      μ.norm_polar_le hf hf.exists_nonneg_bound.choose_spec.1
        hf.exists_nonneg_bound.choose_spec.2 φ ψ)

open Classical in
/-- The operator `∫f`. It is zero if `f` is not bounded and measurable. -/
noncomputable def op (f : α → ℂ) : H →L[ℂ] H :=
  if hf : IsBddMeasurable f then
    ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin (μ.sesq hf))
  else 0

/-- `⟪φ, (∫f) ψ⟫` is the polarized form. -/
theorem inner_op (hf : IsBddMeasurable f) (φ ψ : H) : ⟪φ, μ.op f ψ⟫_ℂ = μ.polar f φ ψ := by
  rw [op, dite_eq_left_of_eq_true (eq_true hf), ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

/-- **The quadratic form of `∫f`** is `∫ f dμ_ψ`. -/
theorem inner_op_self (hf : IsBddMeasurable f) (ψ : H) :
    ⟪ψ, μ.op f ψ⟫_ℂ = ∫ x, f x ∂μ.measure ψ := by
  rw [μ.inner_op hf, μ.polar_self hf]
  rfl

/-- `∫(f + g) = ∫f + ∫g`. -/
theorem op_add (hf : IsBddMeasurable f) (hg : IsBddMeasurable g) :
    μ.op (f + g) = μ.op f + μ.op g := by
  refine clm_ext_inner_self fun ψ => ?_
  rw [add_apply, inner_add_right, μ.inner_op_self hf, μ.inner_op_self hg,
    μ.inner_op_self (hf.add hg), ← integral_add (hf.integrable _) (hg.integrable _)]
  rfl

/-- `∫(a f) = a ∫f`. -/
theorem op_smul (a : ℂ) (hf : IsBddMeasurable f) : μ.op (a • f) = a • μ.op f := by
  refine clm_ext_inner_self fun ψ => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_right, μ.inner_op_self hf,
    μ.inner_op_self (hf.smul a), ← integral_const_mul]
  rfl

/-- `∫(f - g) = ∫f - ∫g`. -/
theorem op_sub (hf : IsBddMeasurable f) (hg : IsBddMeasurable g) :
    μ.op (f - g) = μ.op f - μ.op g := by
  refine clm_ext_inner_self fun ψ => ?_
  rw [sub_apply, inner_sub_right, μ.inner_op_self hf, μ.inner_op_self hg,
    μ.inner_op_self (hf.sub hg), ← integral_sub (hf.integrable _) (hg.integrable _)]
  rfl

/-- `∫1 = 1`. -/
theorem op_one : μ.op 1 = 1 := by
  refine clm_ext_inner_self fun ψ => ?_
  rw [μ.inner_op_self IsBddMeasurable.one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
  simp [μ.real_univ]

/-- `∫(conj f)` is the adjoint of `∫f`. -/
theorem adjoint_op (hf : IsBddMeasurable f) :
    ContinuousLinearMap.adjoint (μ.op f) = μ.op (fun x => conj (f x)) := by
  refine clm_ext_inner_self fun ψ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, μ.inner_op_self hf,
    μ.inner_op_self hf.star, integral_conj]

/-- **Multiplicativity from a test class** `P`: if `∫(p q) = ∫p ∫q` for `p`, `q` in `P`, and
linear identities between integrals which hold on `P` hold for all bounded measurable functions,
then `∫(f g) = ∫f ∫g`. -/
theorem op_mul_of_class (P : (α → ℂ) → Prop) (hPb : ∀ p, P p → IsBddMeasurable p)
    (hP : ∀ (n : ℕ) (χ : Fin n → H) (c : Fin n → ℂ) (h : Fin n → α → ℂ),
      (∀ j, IsBddMeasurable (h j)) →
      (∀ p, P p → ∑ j, c j * ∫ x, p x * h j x ∂μ.measure (χ j) = 0) →
      ∀ f, IsBddMeasurable f → ∑ j, c j * ∫ x, f x * h j x ∂μ.measure (χ j) = 0)
    (h : ∀ p q, P p → P q → μ.op (p * q) = μ.op p * μ.op q)
    (hf : IsBddMeasurable f) (hg : IsBddMeasurable g) : μ.op (f * g) = μ.op f * μ.op g := by
  -- First `g` is in the test class.
  have step : ∀ q, P q → ∀ f : α → ℂ, IsBddMeasurable f → μ.op (f * q) = μ.op f * μ.op q := by
    intro q hq f hf
    have hT := hPb q hq
    refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
    set χ := μ.op q ψ with hχ
    have key := hP 8 ![φ + ψ, φ - ψ, φ + Complex.I • ψ, φ - Complex.I • ψ,
        φ + χ, φ - χ, φ + Complex.I • χ, φ - Complex.I • χ]
      ![1, -1, -Complex.I, Complex.I, -1, 1, Complex.I, -Complex.I]
      ![q, q, q, q, 1, 1, 1, 1]
      (fun j => by fin_cases j <;> first | exact hT | exact IsBddMeasurable.one)
      (fun p hp => by
        have hS := hPb p hp
        have e := congrArg (fun T : H →L[ℂ] H => ⟪φ, T ψ⟫_ℂ) (h p q hp hq)
        simp only [mul_apply_eq_comp, ← hχ] at e
        rw [μ.inner_op (hS.mul hT), μ.inner_op hS] at e
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
          Matrix.cons_val_succ, Pi.one_apply, mul_one]
        unfold polar quad at e
        simp only [Pi.mul_apply] at e
        linear_combination 4 * e) f hf
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Pi.one_apply, mul_one] at key
    rw [mul_apply_eq_comp, ← hχ, μ.inner_op (hf.mul hT), μ.inner_op hf]
    unfold polar quad
    simp only [Pi.mul_apply]
    linear_combination key / 4
  refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
  set χ := ContinuousLinearMap.adjoint (μ.op f) φ with hχ
  have e1 : ∀ k : α → ℂ, IsBddMeasurable k → ⟪φ, (μ.op f * μ.op k) ψ⟫_ℂ = μ.polar k χ ψ := by
    intro k hk
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, ← hχ, μ.inner_op hk]
  have key := hP 8 ![φ + ψ, φ - ψ, φ + Complex.I • ψ, φ - Complex.I • ψ,
      χ + ψ, χ - ψ, χ + Complex.I • ψ, χ - Complex.I • ψ]
    ![1, -1, -Complex.I, Complex.I, -1, 1, Complex.I, -Complex.I]
    ![f, f, f, f, 1, 1, 1, 1]
    (fun j => by fin_cases j <;> first | exact hf | exact IsBddMeasurable.one)
    (fun p hp => by
      have hS := hPb p hp
      have e := congrArg (fun T : H →L[ℂ] H => ⟪φ, T ψ⟫_ℂ) (step p hp f hf)
      simp only [e1 _ hS] at e
      rw [μ.inner_op (hf.mul hS)] at e
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Pi.one_apply, mul_one]
      unfold polar quad at e
      simp only [Pi.mul_apply, mul_comm (f _)] at e
      linear_combination 4 * e) g hg
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Pi.one_apply, mul_one] at key
  rw [e1 g hg, μ.inner_op (hf.mul hg)]
  unfold polar quad
  simp only [Pi.mul_apply, mul_comm (f _)]
  linear_combination key / 4

/-- **Multiplicativity**: if `∫(1_s 1_t) = ∫1_s ∫1_t`, then `∫(f g) = ∫f ∫g`. -/
theorem op_mul
    (h : ∀ s t : Set α, MeasurableSet s → MeasurableSet t →
      μ.op (s.indicator 1 * t.indicator 1) = μ.op (s.indicator 1) * μ.op (t.indicator 1))
    (hf : IsBddMeasurable f) (hg : IsBddMeasurable g) : μ.op (f * g) = μ.op f * μ.op g := by
  refine μ.op_mul_of_class (fun p => ∃ s, MeasurableSet s ∧ p = s.indicator 1) ?_ ?_ ?_ hf hg
  · rintro _ ⟨s, hs, rfl⟩
    exact IsBddMeasurable.indicator hs
  · intro n χ c k hk H0 f hf
    exact sum_integral_eq_zero_of_indicator (fun j => μ.measure (χ j)) c k hk
      (fun s hs => H0 _ ⟨s, hs, rfl⟩) hf
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact h s t hs ht

end QuadraticMeasures

end PhysicsMath.Mathematics
