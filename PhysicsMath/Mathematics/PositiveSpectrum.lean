module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import PhysicsMath.Mathematics.SpectralGroup
public import PhysicsMath.Mathematics.Yosida

/-!
# Unitary groups with a nonnegative spectrum

A function of `t` is of positive type on the nonnegative half line if it is the Fourier
transform `∫ e^{itx} dμ(x)` of a finite measure on `[0, ∞)`. That `t ↦ ⟪ψ, U(t) ψ⟫` is of this
form for every `ψ` says that the generator of `U(t) = e^{itA}` is nonnegative. It is enough to
check this on a set with dense span. Pure mathematics; no physical assumption is used.

## Main definitions
- `IsNonnegativeFrequency f`

## Main results
- `IsNonnegativeFrequency.cexp`: the exponential of such a function is one
- `isNonnegativeFrequency_inner_of_dense_span`
-/

@[expose] public section

open MeasureTheory Set Submodule
open scoped InnerProductSpace ENNReal NNReal Nat

namespace PhysicsMath.Mathematics

/-- `f` is the Fourier transform of a finite measure on `[0, ∞)`. -/
def IsNonnegativeFrequency (f : ℝ → ℂ) : Prop :=
  ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Iio 0) = 0 ∧ ∀ t, charFun μ t = f t

theorem conv_Iio_zero {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] (hμ : μ (Iio 0) = 0)
    (hν : ν (Iio 0) = 0) : (μ.conv ν) (Iio 0) = 0 := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iio]
  refine measure_mono_null (t := Iio 0 ×ˢ univ ∪ univ ×ˢ Iio 0) (fun p hp => ?_)
    (measure_union_null (by rw [Measure.prod_prod, hμ, zero_mul])
      (by rw [Measure.prod_prod, hν, mul_zero]))
  simp only [mem_preimage, mem_Iio] at hp
  simp only [mem_union, mem_prod, mem_Iio, mem_univ, and_true, true_and]
  by_contra h
  rw [not_or, not_lt, not_lt] at h
  exact absurd hp (not_lt.2 (add_nonneg h.1 h.2))

/-- The exponential of a Fourier transform of a finite measure on `[0, ∞)` is one: it belongs to
the exponential `∑ μ^{*n} / n!` of the measure. -/
theorem IsNonnegativeFrequency.cexp {f : ℝ → ℂ} (h : IsNonnegativeFrequency f) :
    IsNonnegativeFrequency fun t => Complex.exp (f t) := by
  obtain ⟨ν, hν, h0, hf⟩ := h
  set P : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m.conv ν) n with hP
  have hfin : ∀ n, IsFiniteMeasure (P n) := by
    intro n
    induction n with
    | zero => exact inferInstanceAs (IsFiniteMeasure (Measure.dirac (0 : ℝ)))
    | succ n ih => exact inferInstanceAs (IsFiniteMeasure ((P n).conv ν))
  have hnull : ∀ n, P n (Iio 0) = 0 := by
    intro n
    induction n with
    | zero => simp [hP]
    | succ n ih => exact conv_Iio_zero ih h0
  have hmass : ∀ n, P n univ = ν univ ^ n := by
    intro n
    induction n with
    | zero => simp [hP]
    | succ n ih =>
      change ((P n).conv ν) univ = _
      rw [Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
        ← univ_prod_univ, Measure.prod_prod, ih, pow_succ]
  have hchar : ∀ n t, charFun (P n) t = f t ^ n := by
    intro n t
    induction n with
    | zero => simp [hP]
    | succ n ih =>
      change charFun ((P n).conv ν) t = _
      rw [charFun_conv, ih, hf, pow_succ]
  set μ : Measure ℝ := Measure.sum fun n => (n ! : ℝ≥0∞)⁻¹ • P n with hμ
  have hμfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    set a : ℝ≥0 := (ν univ).toNNReal
    have ha : (a : ℝ≥0∞) = ν univ := ENNReal.coe_toNNReal (measure_ne_top ν univ)
    have hs : Summable fun n : ℕ => (n ! : ℝ≥0)⁻¹ * a ^ n := by
      rw [← NNReal.summable_coe]
      refine (Real.summable_pow_div_factorial (a : ℝ)).congr fun n => ?_
      simp [div_eq_inv_mul]
    have e : μ univ = ∑' n : ℕ, (((n ! : ℝ≥0)⁻¹ * a ^ n : ℝ≥0) : ℝ≥0∞) := by
      rw [hμ, Measure.sum_apply _ MeasurableSet.univ]
      refine tsum_congr fun n => ?_
      rw [_root_.smul_apply, smul_eq_mul, hmass, ← ha, ENNReal.coe_mul, ENNReal.coe_pow,
        ENNReal.coe_inv (Nat.cast_ne_zero.2 n.factorial_ne_zero), ENNReal.coe_natCast]
    rw [e]
    exact (ENNReal.tsum_coe_ne_top_iff_summable.2 hs).lt_top
  refine ⟨μ, hμfin, ?_, fun t => ?_⟩
  · rw [hμ, Measure.sum_apply _ measurableSet_Iio, tsum_eq_zero_iff]
    intro n
    rw [_root_.smul_apply, hnull, smul_zero]
  · have hi : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) μ := by
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    have e : Complex.exp (f t) = ∑' n : ℕ, f t ^ n / n ! := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    change _ = Complex.exp (f t)
    rw [charFun_apply_real, hμ, integral_sum_measure hi, e]
    refine tsum_congr fun n => ?_
    rw [integral_smul_measure, ← charFun_apply_real, hchar, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Complex.real_smul]
    push_cast
    ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A unitary group has a nonnegative spectrum** if this holds on a set with dense span: if
`t ↦ ⟪v, U(t) v⟫` is the Fourier transform of a finite measure on `[0, ∞)` for all `v` in the
set, then this holds for all vectors. -/
theorem isNonnegativeFrequency_inner_of_dense_span (G : UnitaryGroup H) {s : Set H}
    (hs : Dense (span ℂ s : Set H))
    (h : ∀ v ∈ s, IsNonnegativeFrequency fun t => ⟪v, G.U t v⟫_ℂ) (ψ : H) :
    IsNonnegativeFrequency fun t => ⟪ψ, G.U t ψ⟫_ℂ := by
  have hA := G.isSelfAdjoint_generator
  set E := spectralMeasure hA with hE
  have hchar : ∀ (v : H) (t : ℝ), charFun ((E.measure v).map Neg.neg) t = ⟪v, G.U t v⟫_ℂ := by
    intro v t
    rw [unitaryGroup_eq_integral hA rfl, ← hE,
      E.inner_integral_self (isBddMeasurable_phase _), charFun_apply_real,
      integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change Complex.exp (t * ((-x : ℝ) : ℂ) * Complex.I) = phase t x
    rw [phase]
    push_cast
    ring_nf
  have hmap : ∀ v : H, (E.measure v).map Neg.neg (Iio 0) = E.measure v (Ioi 0) := by
    intro v
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1
    ext x
    simp
  have hzero : ∀ v : H, E.measure v (Ioi 0) = 0 ↔ E.proj (Ioi 0) v = 0 := by
    intro v
    rw [E.measure_apply v measurableSet_Ioi, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero]
  have hall : ∀ v : H, E.proj (Ioi 0) v = 0 := by
    have hsub : span ℂ s ≤ LinearMap.ker (E.proj (Ioi 0)).toLinearMap := by
      refine span_le.2 fun v hv => LinearMap.mem_ker.2 ((hzero v).1 ?_)
      obtain ⟨ν, hν, h0, hf⟩ := h v hv
      have e : (E.measure v).map Neg.neg = ν :=
        Measure.ext_of_charFun (funext fun t => by rw [hchar, hf])
      rw [← hmap, e, h0]
    intro v
    exact ((E.proj (Ioi 0)).isClosed_ker.closure_subset_iff.2 hsub) (hs v)
  refine ⟨(E.measure ψ).map Neg.neg, inferInstance, ?_, hchar ψ⟩
  rw [hmap, hzero]
  exact hall ψ

end PhysicsMath.Mathematics
