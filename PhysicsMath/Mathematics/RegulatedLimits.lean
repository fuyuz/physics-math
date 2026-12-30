module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Logarithms and poles with a small regulator, and their limits

Bounds for `log` and `1/x` on numbers that stay away from zero, also for `Δ - iε`, and the limits
`ε → 0+` of integrals over compact sets of `w/(Δ - iε)` and of `log(Δ - iε)` where `Δ > 0`. Pure
mathematics; no physical assumption is used.

## Main results
- `abs_log_le_add_abs_log`, `abs_log_sub_log_le_div`
- `tendsto_setIntegral_mul_inv_sub_mul_I`, `tendsto_setIntegral_log_sub_mul_I`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Complex Set Filter
open scoped Real Topology

/-- `log` of a number between `a > 0` and `b` is bounded by `|log a| + |log b|`. -/
theorem abs_log_le_add_abs_log {a b r : ℝ} (ha : 0 < a) (h1 : a ≤ r) (h2 : r ≤ b) :
    |Real.log r| ≤ |Real.log a| + |Real.log b| :=
  (abs_le_max_abs_abs (Real.log_le_log ha h1) (Real.log_le_log (ha.trans_le h1) h2)).trans
    (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

/-- On `[c, ∞)` with `c > 0` the logarithm changes at most by `1/c` times the change of its
argument. -/
theorem abs_log_sub_log_le_div {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have half : ∀ a b : ℝ, c ≤ a → c ≤ b → Real.log a - Real.log b ≤ |a - b| / c := by
    intro a b ha hb
    have ha0 := hc.trans_le ha
    have hb0 := hc.trans_le hb
    have h := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne', div_sub_one hb0.ne'] at h
    exact h.trans (div_le_div₀ (abs_nonneg _) (le_abs_self _) hc hb)
  refine abs_le.2 ⟨?_, half a b ha hb⟩
  have h := half b a hb ha
  rw [abs_sub_comm] at h
  linarith

/-! ### The regulator `-iε` -/

/-- `|1/(Δ - iε)| ≤ 1/c` if `0 < c ≤ Δ`. -/
theorem norm_inv_ofReal_sub_mul_I_le {c Δ : ℝ} (hc : 0 < c) (h : c ≤ Δ) (ε : ℝ) :
    ‖((Δ : ℂ) - ε * I)⁻¹‖ ≤ c⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hc (h.trans ?_)
  have hre : ((Δ : ℂ) - ε * I).re = Δ := by simp
  have h' := re_le_norm ((Δ : ℂ) - ε * I)
  rwa [hre] at h'

/-- A bound of `log(Δ - iε)` for `0 < c ≤ Δ ≤ B` and `0 ≤ ε ≤ 1`. -/
theorem norm_log_ofReal_sub_mul_I_le {c B Δ ε : ℝ} (hc : 0 < c) (h1 : c ≤ Δ) (h2 : Δ ≤ B)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖Complex.log ((Δ : ℂ) - ε * I)‖ ≤ |Real.log c| + |Real.log (B + 1)| + π := by
  set z : ℂ := (Δ : ℂ) - ε * I with hz
  have hre : z.re = Δ := by simp [hz]
  have hlow : c ≤ ‖z‖ := by
    have h := re_le_norm z
    rw [hre] at h
    exact h1.trans h
  have hupp : ‖z‖ ≤ B + 1 := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_real, Real.norm_of_nonneg (hc.le.trans h1)]
      exact h2
    · rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hε]
      exact hε1
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [log_re, log_im]
  exact add_le_add (abs_log_le_add_abs_log hc hlow hupp) (abs_arg_le_pi z)

theorem tendsto_inv_ofReal_sub_mul_I {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Tendsto (fun ε : ℝ => ((Δ : ℂ) - ε * I)⁻¹) (𝓝 0) (𝓝 ((Δ⁻¹ : ℝ) : ℂ)) := by
  have h : Tendsto (fun ε : ℝ => (Δ : ℂ) - ε * I) (𝓝 0) (𝓝 ((Δ : ℂ) - (0 : ℝ) * I)) :=
    Continuous.tendsto (by fun_prop) 0
  rw [ofReal_zero, zero_mul, sub_zero] at h
  rw [ofReal_inv]
  exact h.inv₀ (ofReal_ne_zero.2 hΔ)

theorem tendsto_log_ofReal_sub_mul_I {Δ : ℝ} (hΔ : 0 < Δ) :
    Tendsto (fun ε : ℝ => Complex.log ((Δ : ℂ) - ε * I)) (𝓝 0) (𝓝 (Real.log Δ : ℂ)) := by
  have h : Tendsto (fun ε : ℝ => (Δ : ℂ) - ε * I) (𝓝 0) (𝓝 ((Δ : ℂ) - (0 : ℝ) * I)) :=
    Continuous.tendsto (by fun_prop) 0
  rw [ofReal_zero, zero_mul, sub_zero] at h
  rw [ofReal_log hΔ.le]
  exact h.clog (ofReal_mem_slitPlane.2 hΔ)

/-! ### Integrals over compact sets -/

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {s : Set X} {w Δ : X → ℝ}

/-- **`∫ w/(Δ - iε) → ∫ w/Δ`** over a compact set on which `Δ > 0`. -/
theorem tendsto_setIntegral_mul_inv_sub_mul_I (hs : IsCompact s) (hw : ContinuousOn w s)
    (hΔ : ContinuousOn Δ s) (hpos : ∀ x ∈ s, 0 < Δ x) :
    Tendsto (fun ε : ℝ => ∫ x in s, (w x : ℂ) * ((Δ x : ℂ) - ε * I)⁻¹ ∂μ) (𝓝[>] 0)
      (𝓝 ((∫ x in s, w x * (Δ x)⁻¹ ∂μ : ℝ) : ℂ)) := by
  have hsm := hs.measurableSet
  have hinv : ContinuousOn (fun x => (Δ x)⁻¹) s := hΔ.inv₀ fun x hx => (hpos x hx).ne'
  rw [← integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |w x| * (Δ x)⁻¹) ?_ ?_
    ((hw.abs.mul hinv).integrableOn_compact hs) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ContinuousOn.aestronglyMeasurable_of_isCompact ?_ hs hsm
    refine (continuous_ofReal.comp_continuousOn hw).mul (ContinuousOn.inv₀
      ((continuous_ofReal.comp_continuousOn hΔ).sub continuousOn_const) fun x _ h => hε.ne' ?_)
    simpa using congrArg Complex.im h
  · refine Eventually.of_forall fun ε => ?_
    filter_upwards [ae_restrict_mem hsm] with x hx
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_inv_ofReal_sub_mul_I_le (hpos x hx) le_rfl ε)
      (abs_nonneg _)
  · filter_upwards [ae_restrict_mem hsm] with x hx
    rw [ofReal_mul]
    exact ((tendsto_inv_ofReal_sub_mul_I (hpos x hx).ne').mono_left
      nhdsWithin_le_nhds).const_mul _

/-- **`∫ log(Δ - iε) → ∫ log Δ`** over a compact set on which `Δ > 0`. -/
theorem tendsto_setIntegral_log_sub_mul_I (hs : IsCompact s) (hΔ : ContinuousOn Δ s)
    (hpos : ∀ x ∈ s, 0 < Δ x) :
    Tendsto (fun ε : ℝ => ∫ x in s, Complex.log ((Δ x : ℂ) - ε * I) ∂μ) (𝓝[>] 0)
      (𝓝 ((∫ x in s, Real.log (Δ x) ∂μ : ℝ) : ℂ)) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hsm := hs.measurableSet
  obtain ⟨y, hy, hmin⟩ := hs.exists_isMinOn hne hΔ
  obtain ⟨z, _, hmax⟩ := hs.exists_isMaxOn hne hΔ
  rw [← integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => |Real.log (Δ y)| + |Real.log (Δ z + 1)| + π) ?_ ?_
    (integrableOn_const hs.measure_lt_top.ne) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ContinuousOn.aestronglyMeasurable_of_isCompact ?_ hs hsm
    refine ((continuous_ofReal.comp_continuousOn hΔ).sub continuousOn_const).clog
      fun x hx => Or.inl ?_
    simpa using hpos x hx
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    filter_upwards [ae_restrict_mem hsm] with x hx
    exact norm_log_ofReal_sub_mul_I_le (hpos y hy) (hmin hx) (hmax hx) hε.1.le hε.2.le
  · filter_upwards [ae_restrict_mem hsm] with x hx
    exact (tendsto_log_ofReal_sub_mul_I (hpos x hx)).mono_left nhdsWithin_le_nhds

end PhysicsMath.Mathematics
