module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PhysicsMath.Mathematics.PositiveSpectrum

/-!
# The algebra of functions of nonnegative frequency

The complex linear combinations of Fourier transforms of finite measures on `[0, ∞)` form an
algebra, and a linear combination of this kind that is the Fourier transform of a finite measure
`μ` can only be so if `μ` lives on `[0, ∞)`. So to show that the frequencies of a function of
positive type are nonnegative, it is enough to write it with sums and products of such functions,
with arbitrary complex coefficients. Pure mathematics; no physical assumption is used.

## Main definitions
- `frequencyAlgebra`: the algebra spanned by the functions of nonnegative frequency

## Main results
- `IsNonnegativeFrequency.mul`
- `isNonnegativeFrequency_of_mem_frequencyAlgebra`
- `UnitaryGroup.exists_charFun_eq_inner`: `⟪v, U(t) v⟫` is the Fourier transform of a measure
- `inner_mem_frequencyAlgebra`: polarization
-/

@[expose] public section

open MeasureTheory Set Submodule
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace PhysicsMath.Mathematics

theorem isNonnegativeFrequency_one : IsNonnegativeFrequency 1 :=
  ⟨Measure.dirac 0, inferInstance, by simp, fun t => by simp⟩

/-- The product of two functions of nonnegative frequency is one: convolution of the measures. -/
theorem IsNonnegativeFrequency.mul {f g : ℝ → ℂ} (hf : IsNonnegativeFrequency f)
    (hg : IsNonnegativeFrequency g) : IsNonnegativeFrequency (f * g) := by
  obtain ⟨μ, _, hμ, hf⟩ := hf
  obtain ⟨ν, _, hν, hg⟩ := hg
  exact ⟨μ.conv ν, inferInstance, conv_Iio_zero hμ hν,
    fun t => by rw [charFun_conv, hf, hg, Pi.mul_apply]⟩

theorem IsNonnegativeFrequency.add {f g : ℝ → ℂ} (hf : IsNonnegativeFrequency f)
    (hg : IsNonnegativeFrequency g) : IsNonnegativeFrequency (f + g) := by
  obtain ⟨μ, _, hμ, hf⟩ := hf
  obtain ⟨ν, _, hν, hg⟩ := hg
  refine ⟨μ + ν, inferInstance, by simp [hμ, hν], fun t => ?_⟩
  have hi : ∀ ρ : Measure ℝ, IsFiniteMeasure ρ →
      Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) ρ := fun ρ _ =>
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  rw [Pi.add_apply, ← hf, ← hg, charFun_apply_real, charFun_apply_real, charFun_apply_real,
    integral_add_measure (hi μ inferInstance) (hi ν inferInstance)]

theorem isNonnegativeFrequency_zero : IsNonnegativeFrequency 0 :=
  ⟨0, inferInstance, rfl, fun t => by simp⟩

theorem IsNonnegativeFrequency.const_mul {f : ℝ → ℂ} (hf : IsNonnegativeFrequency f) (c : ℝ≥0) :
    IsNonnegativeFrequency fun t => (c : ℝ) * f t := by
  obtain ⟨μ, _, hμ, hf⟩ := hf
  refine ⟨c • μ, inferInstance, by simp [hμ], fun t => ?_⟩
  beta_reduce
  rw [← hf, charFun_apply_real, charFun_apply_real, integral_smul_nnreal_measure,
    NNReal.smul_def, Complex.real_smul]

/-- A function `e^{irt}` with `r ≥ 0` has a nonnegative frequency. -/
theorem isNonnegativeFrequency_exp {r : ℝ} (hr : 0 ≤ r) :
    IsNonnegativeFrequency fun t => Complex.exp (((r * t : ℝ) : ℂ) * Complex.I) := by
  refine ⟨Measure.dirac r, inferInstance, ?_, fun t => ?_⟩
  · simp [hr]
  · beta_reduce
    rw [charFun_apply_real, integral_dirac, Complex.ofReal_mul, mul_comm (r : ℂ)]

/-- The algebra of the complex linear combinations of functions of nonnegative frequency. -/
noncomputable def frequencyAlgebra : Subalgebra ℂ (ℝ → ℂ) :=
  Algebra.adjoin ℂ {f | IsNonnegativeFrequency f}

theorem IsNonnegativeFrequency.mem_frequencyAlgebra {f : ℝ → ℂ} (hf : IsNonnegativeFrequency f) :
    f ∈ frequencyAlgebra :=
  Algebra.subset_adjoin hf

/-- The elements of the algebra are differences of functions of nonnegative frequency, with real
and imaginary parts. -/
theorem exists_decomposition_of_mem_frequencyAlgebra {f : ℝ → ℂ} (hf : f ∈ frequencyAlgebra) :
    ∃ a b c d : ℝ → ℂ, IsNonnegativeFrequency a ∧ IsNonnegativeFrequency b
      ∧ IsNonnegativeFrequency c ∧ IsNonnegativeFrequency d
      ∧ f = a - b + Complex.I • (c - d) := by
  have h0 := isNonnegativeFrequency_zero
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact ⟨f, 0, 0, 0, hf, h0, h0, h0, by simp⟩
  | algebraMap r =>
    have h : ∀ x : ℝ, IsNonnegativeFrequency fun _ : ℝ => ((max x 0 : ℝ) : ℂ) := by
      intro x
      have := isNonnegativeFrequency_one.const_mul x.toNNReal
      simpa using this
    refine ⟨_, _, _, _, h r.re, h (-r.re), h r.im, h (-r.im), funext fun t => ?_⟩
    have e : ∀ x : ℝ, ((max x 0 : ℝ) : ℂ) - ((max (-x) 0 : ℝ) : ℂ) = x := fun x => by
      rw [← Complex.ofReal_sub, ← posPart_def, ← negPart_def,
        posPart_sub_negPart]
    rw [Pi.algebraMap_apply, Algebra.algebraMap_self_apply, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, Pi.sub_apply, e, e, smul_eq_mul, mul_comm, Complex.re_add_im]
  | add f g _ _ hf hg =>
    obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := hf
    obtain ⟨a', b', c', d', ha', hb', hc', hd', rfl⟩ := hg
    exact ⟨a + a', b + b', c + c', d + d', ha.add ha', hb.add hb', hc.add hc', hd.add hd',
      by module⟩
  | mul f g _ _ hf hg =>
    obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := hf
    obtain ⟨a', b', c', d', ha', hb', hc', hd', rfl⟩ := hg
    refine ⟨a * a' + b * b' + (c * d' + d * c'), a * b' + b * a' + (c * c' + d * d'),
      a * c' + b * d' + (c * a' + d * b'), a * d' + b * c' + (c * b' + d * a'),
      ((ha.mul ha').add (hb.mul hb')).add ((hc.mul hd').add (hd.mul hc')),
      ((ha.mul hb').add (hb.mul ha')).add ((hc.mul hc').add (hd.mul hd')),
      ((ha.mul hc').add (hb.mul hd')).add ((hc.mul ha').add (hd.mul hb')),
      ((ha.mul hd').add (hb.mul hc')).add ((hc.mul hb').add (hd.mul ha')), funext fun t => ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (c t - d t) * (c' t - d' t) * Complex.I_mul_I

/-- **A Fourier transform of a finite measure `μ` that is a complex combination of functions of
nonnegative frequency has a nonnegative frequency**: `μ` lives on `[0, ∞)`. -/
theorem isNonnegativeFrequency_of_mem_frequencyAlgebra {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : charFun μ ∈ frequencyAlgebra) : IsNonnegativeFrequency (charFun μ) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, e⟩ := exists_decomposition_of_mem_frequencyAlgebra h
  have hsym : ∀ {f : ℝ → ℂ}, IsNonnegativeFrequency f → ∀ t, f (-t) = conj (f t) := by
    rintro f ⟨ν, _, -, hf⟩ t
    rw [← hf, ← hf, charFun_neg]
  have h1 : charFun μ + b = a := by
    funext t
    have e1 := congrFun e t
    have e2 := congrArg conj (congrFun e (-t))
    rw [charFun_neg, Complex.conj_conj] at e2
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub,
      map_mul, Complex.conj_I, hsym ha, hsym hb, hsym hc, hsym hd, Complex.conj_conj] at e1 e2
    rw [Pi.add_apply]
    linear_combination (e1 + e2) / 2
  obtain ⟨ν, hν, h0, hf⟩ := ha
  obtain ⟨β, hβ, -, hg⟩ := hb
  have h2 : μ + β = ν := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have hi : ∀ ρ : Measure ℝ, IsFiniteMeasure ρ →
        Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) ρ := fun ρ _ =>
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    rw [hf, ← h1, Pi.add_apply, ← hg, charFun_apply_real, charFun_apply_real,
      charFun_apply_real, integral_add_measure (hi μ inferInstance) (hi β hβ)]
  refine ⟨μ, inferInstance, ?_, fun t => rfl⟩
  rw [← h2, _root_.add_apply, add_eq_zero] at h0
  exact h0.1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `t ↦ ⟪v, U(t) v⟫` is the Fourier transform of a finite measure on the line: the measure of
the frequencies of the vector `v`. -/
theorem UnitaryGroup.exists_charFun_eq_inner (G : UnitaryGroup H) (v : H) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, charFun μ t = ⟪v, G.U t v⟫_ℂ := by
  have hA := G.isSelfAdjoint_generator
  set E := spectralMeasure hA with hE
  refine ⟨(E.measure v).map Neg.neg, inferInstance, fun t => ?_⟩
  rw [unitaryGroup_eq_integral hA rfl, ← hE, E.inner_integral_self (isBddMeasurable_phase _),
    charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [phase]
  push_cast
  ring_nf

omit [CompleteSpace H] in
/-- **Polarization**: for a family `A(t)` of operators, if all `⟪v, A(t) v⟫` with `v` in a
subspace belong to the algebra of nonnegative frequency, then so do the matrix elements
`⟪v, A(t) w⟫`. -/
theorem inner_mem_frequencyAlgebra (A : ℝ → H →ₗ[ℂ] H) {s : Submodule ℂ H}
    (h : ∀ v ∈ s, (fun t => ⟪v, A t v⟫_ℂ) ∈ frequencyAlgebra) {v w : H} (hv : v ∈ s)
    (hw : w ∈ s) : (fun t => ⟪v, A t w⟫_ℂ) ∈ frequencyAlgebra := by
  have e : (fun t => ⟪v, A t w⟫_ℂ)
      = (4⁻¹ : ℂ) • ((fun t => ⟪v + w, A t (v + w)⟫_ℂ) - (fun t => ⟪v - w, A t (v - w)⟫_ℂ))
        + (4⁻¹ * Complex.I : ℂ) • ((fun t => ⟪v - Complex.I • w, A t (v - Complex.I • w)⟫_ℂ)
          - fun t => ⟪v + Complex.I • w, A t (v + Complex.I • w)⟫_ℂ) := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub,
      map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    linear_combination (⟪v, A t w⟫_ℂ - ⟪w, A t v⟫_ℂ) / 2 * Complex.I_mul_I
  rw [e]
  refine add_mem (Subalgebra.smul_mem _ (sub_mem (h _ (add_mem hv hw)) (h _ (sub_mem hv hw))) _)
    (Subalgebra.smul_mem _ (sub_mem (h _ (sub_mem hv (s.smul_mem _ hw)))
      (h _ (add_mem hv (s.smul_mem _ hw)))) _)

/-- A determinant of functions of a subalgebra belongs to it. -/
theorem det_mem_subalgebra {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (S : Subalgebra ℂ (X → ℂ)) (M : ι → ι → X → ℂ) (h : ∀ i j, M i j ∈ S) :
    (fun x => (Matrix.of fun i j => M i j x).det) ∈ S := by
  have e : (fun x => (Matrix.of fun i j => M i j x).det) = (Matrix.of M).det := by
    funext x
    exact ((Pi.evalRingHom (fun _ : X => ℂ) x).map_det (Matrix.of M)).symm
  rw [e, Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

end PhysicsMath.Mathematics
