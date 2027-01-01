module

public import PhysicsMath.CondensedMatter.Ferroelectrics.CrystalWaves

/-!
# Polaritons

Transverse waves in an ionic crystal obey `K² = ω² ε(ω)`. For each wave number `K ≠ 0` there are two
frequencies, the lower and the upper **polariton branch**. Both increase with `K`. The lower one
starts as light in a medium of permittivity `ε_s` and ends at `ω_T`; the upper one starts at
`ω_L` and ends as light in a medium of permittivity `ε_∞`. Between `ω_T` and `ω_L` no wave
travels.

## Physical assumptions
Those of `IonicCrystal`: Huang's equations with one mode, without damping, and long waves.

## Main definitions
- `IonicCrystal.lowerBranch`, `IonicCrystal.upperBranch`

## Main results
- `IonicCrystal.dispersion_iff`: exactly the two branches
- `IonicCrystal.strictMonoOn_lowerBranch`, `IonicCrystal.strictMonoOn_upperBranch`
- `IonicCrystal.lowerBranch_lt`, `IonicCrystal.longitudinalFrequency_le_upperBranch`
- `IonicCrystal.tendsto_lowerBranch_div`, `IonicCrystal.tendsto_upperBranch_div`
- `IonicCrystal.tendsto_lowerBranch`
- `IonicCrystal.not_dispersion_of_mem_gap`

## References
- K. Huang, *Lattice Vibrations and Optical Waves in Ionic Crystals*, Nature **167**, 779
  (1951), doi 10.1038/167779b0
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace PhysicsMath.CondensedMatter.Ferroelectrics

namespace IonicCrystal

variable (C : IonicCrystal) (K : ℝ)

/-- The coefficient `ε_∞ ω_L² + K²` of the quadratic equation for `ω²`. -/
private noncomputable def linCoeff : ℝ := C.εInf * C.longitudinalFrequency ^ 2 + K ^ 2

/-- The discriminant of the quadratic equation for `ω²`. -/
private noncomputable def discr : ℝ := C.linCoeff K ^ 2 - 4 * C.εInf * (K ^ 2 * C.ωT ^ 2)

/-- The square of the lower frequency. -/
private noncomputable def lowerSq : ℝ := (C.linCoeff K - √(C.discr K)) / (2 * C.εInf)

/-- The square of the upper frequency. -/
private noncomputable def upperSq : ℝ := (C.linCoeff K + √(C.discr K)) / (2 * C.εInf)

/-- The **lower polariton branch** `ω₋(K)`. -/
noncomputable def lowerBranch : ℝ := √((C.εInf * C.longitudinalFrequency ^ 2 + K ^ 2
  - √((C.εInf * C.longitudinalFrequency ^ 2 + K ^ 2) ^ 2 - 4 * C.εInf * (K ^ 2 * C.ωT ^ 2)))
    / (2 * C.εInf))

/-- The **upper polariton branch** `ω₊(K)`. -/
noncomputable def upperBranch : ℝ := √((C.εInf * C.longitudinalFrequency ^ 2 + K ^ 2
  + √((C.εInf * C.longitudinalFrequency ^ 2 + K ^ 2) ^ 2 - 4 * C.εInf * (K ^ 2 * C.ωT ^ 2)))
    / (2 * C.εInf))

private theorem lowerBranch_def : C.lowerBranch K = √(C.lowerSq K) := rfl

private theorem upperBranch_def : C.upperBranch K = √(C.upperSq K) := rfl

private theorem discr_pos : 0 < C.discr K := by
  have hε := C.εInf_pos
  have hT := C.ωT_sq_lt_longitudinalFrequency_sq
  have hT0 := pow_pos C.ωT_pos 2
  set L := C.longitudinalFrequency ^ 2 with hL
  have e : C.discr K = (K ^ 2 - C.εInf * C.ωT ^ 2 * 2 + C.εInf * L) ^ 2
      + 4 * C.εInf ^ 2 * C.ωT ^ 2 * (L - C.ωT ^ 2) := by
    rw [discr, linCoeff, ← hL]
    ring
  rw [e]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (mul_pos (mul_pos four_pos (pow_pos hε 2)) hT0) (sub_pos.mpr hT))

private theorem add_sq : C.lowerSq K + C.upperSq K = C.linCoeff K / C.εInf := by
  have hε := C.εInf_pos.ne'
  rw [lowerSq, upperSq]
  field_simp
  ring

private theorem mul_sq : C.lowerSq K * C.upperSq K = K ^ 2 * C.ωT ^ 2 / C.εInf := by
  have hε := C.εInf_pos.ne'
  have h := Real.sq_sqrt (C.discr_pos K).le
  rw [lowerSq, upperSq, div_mul_div_comm, div_eq_div_iff (by positivity) hε]
  generalize √(C.discr K) = s at h ⊢
  rw [discr] at h
  linear_combination (-C.εInf) * h

/-- The quadratic polynomial in `x = ω²` factorizes. -/
private theorem quadratic_eq (x : ℝ) :
    C.εInf * x ^ 2 - C.linCoeff K * x + K ^ 2 * C.ωT ^ 2
      = C.εInf * ((x - C.lowerSq K) * (x - C.upperSq K)) := by
  have h1 := C.add_sq K
  have h2 := C.mul_sq K
  rw [eq_div_iff C.εInf_pos.ne'] at h1 h2
  linear_combination x * h1 - h2

private theorem lowerSq_lt_upperSq : C.lowerSq K < C.upperSq K := by
  refine div_lt_div_of_pos_right ?_ (mul_pos two_pos C.εInf_pos)
  have := Real.sqrt_pos.mpr (C.discr_pos K)
  linarith

private theorem lowerSq_lt_and_lt_upperSq :
    C.lowerSq K < C.ωT ^ 2 ∧ C.ωT ^ 2 < C.upperSq K := by
  have h := C.quadratic_eq K (C.ωT ^ 2)
  have hneg : C.εInf * (C.ωT ^ 2) ^ 2 - C.linCoeff K * C.ωT ^ 2 + K ^ 2 * C.ωT ^ 2 < 0 := by
    have h1 : 0 < C.εInf * C.ωT ^ 2 * (C.longitudinalFrequency ^ 2 - C.ωT ^ 2) :=
      mul_pos (mul_pos C.εInf_pos (pow_pos C.ωT_pos 2))
        (sub_pos.mpr C.ωT_sq_lt_longitudinalFrequency_sq)
    refine lt_of_eq_of_lt ?_ (neg_lt_zero.mpr h1)
    rw [linCoeff]
    ring
  rw [h] at hneg
  have h2 := neg_of_mul_neg_right hneg C.εInf_pos.le
  have h3 := C.lowerSq_lt_upperSq K
  rcases mul_neg_iff.mp h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨sub_pos.mp ha, sub_neg.mp hb⟩
  · exact absurd (sub_neg.mp ha) (by linarith [sub_pos.mp hb])

private theorem upperSq_pos : 0 < C.upperSq K :=
  (pow_pos C.ωT_pos 2).trans (C.lowerSq_lt_and_lt_upperSq K).2

private theorem lowerSq_nonneg : 0 ≤ C.lowerSq K := by
  refine nonneg_of_mul_nonneg_left ?_ (C.upperSq_pos K)
  rw [C.mul_sq]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) C.εInf_pos.le

private theorem lowerBranch_sq : C.lowerBranch K ^ 2 = C.lowerSq K :=
  Real.sq_sqrt (C.lowerSq_nonneg K)

private theorem upperBranch_sq : C.upperBranch K ^ 2 = C.upperSq K :=
  Real.sq_sqrt (C.upperSq_pos K).le

/-- **The lower branch lies below `ω_T`.** -/
theorem lowerBranch_lt : C.lowerBranch K < C.ωT :=
  (Real.sqrt_lt' C.ωT_pos).mpr (C.lowerSq_lt_and_lt_upperSq K).1

/-- **The upper branch lies above `ω_L`.** -/
theorem longitudinalFrequency_le_upperBranch :
    C.longitudinalFrequency ≤ C.upperBranch K := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := C.quadratic_eq K (C.longitudinalFrequency ^ 2)
  have hle : C.εInf * (C.longitudinalFrequency ^ 2) ^ 2
      - C.linCoeff K * C.longitudinalFrequency ^ 2 + K ^ 2 * C.ωT ^ 2 ≤ 0 := by
    have h1 : 0 ≤ K ^ 2 * (C.longitudinalFrequency ^ 2 - C.ωT ^ 2) :=
      mul_nonneg (sq_nonneg _) (sub_pos.mpr C.ωT_sq_lt_longitudinalFrequency_sq).le
    refine le_of_eq_of_le ?_ (neg_nonpos.mpr h1)
    rw [linCoeff]
    ring
  rw [h] at hle
  have h2 : 0 < C.longitudinalFrequency ^ 2 - C.lowerSq K := by
    linarith [C.ωT_sq_lt_longitudinalFrequency_sq, (C.lowerSq_lt_and_lt_upperSq K).1]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
    (nonpos_of_mul_nonpos_right hle C.εInf_pos) h2)

/-- Away from the resonance, `K² = ω² ε(ω)` is the quadratic equation for `ω²`. -/
private theorem dispersion_iff_quadratic {ω : ℝ} (hω : ω ^ 2 ≠ C.ωT ^ 2) :
    K ^ 2 = ω ^ 2 * C.permittivity ω ↔
      C.εInf * (ω ^ 2) ^ 2 - C.linCoeff K * ω ^ 2 + K ^ 2 * C.ωT ^ 2 = 0 := by
  have h : C.ωT ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hω.symm
  rw [C.permittivity_eq_ratio hω, ← mul_div_assoc, eq_div_iff h, linCoeff, ← sub_eq_zero]
  constructor <;> intro e <;> linear_combination e

/-- **Exactly two waves**: for `ω > 0` away from the resonance, `K² = ω² ε(ω)` holds exactly on
the two polariton branches. -/
theorem dispersion_iff {ω : ℝ} (hω0 : 0 < ω) (hω : ω ^ 2 ≠ C.ωT ^ 2) :
    K ^ 2 = ω ^ 2 * C.permittivity ω ↔ ω = C.lowerBranch K ∨ ω = C.upperBranch K := by
  have h : ∀ y, 0 ≤ y → (ω ^ 2 = y ↔ ω = √y) := fun y hy => by
    constructor
    · intro h
      rw [← h, Real.sqrt_sq hω0.le]
    · intro h
      rw [h, Real.sq_sqrt hy]
  rw [C.dispersion_iff_quadratic K hω, C.quadratic_eq, mul_eq_zero,
    or_iff_right C.εInf_pos.ne', mul_eq_zero, sub_eq_zero, sub_eq_zero,
    h _ (C.lowerSq_nonneg K), h _ (C.upperSq_pos K).le, lowerBranch_def, upperBranch_def]

/-- Both branches solve the dispersion relation. -/
theorem dispersion_lowerBranch :
    K ^ 2 = C.lowerBranch K ^ 2 * C.permittivity (C.lowerBranch K) := by
  have h : C.lowerBranch K ^ 2 ≠ C.ωT ^ 2 := by
    rw [C.lowerBranch_sq]
    exact (C.lowerSq_lt_and_lt_upperSq K).1.ne
  rw [C.dispersion_iff_quadratic K h, C.quadratic_eq, C.lowerBranch_sq, sub_self, zero_mul,
    mul_zero]

theorem dispersion_upperBranch :
    K ^ 2 = C.upperBranch K ^ 2 * C.permittivity (C.upperBranch K) := by
  have h : C.upperBranch K ^ 2 ≠ C.ωT ^ 2 := by
    rw [C.upperBranch_sq]
    exact (C.lowerSq_lt_and_lt_upperSq K).2.ne'
  rw [C.dispersion_iff_quadratic K h, C.quadratic_eq, C.upperBranch_sq, sub_self, mul_zero,
    mul_zero]

/-- On each side of the resonance `x ε` increases with `x = ω²`. -/
private theorem lt_of_dispersion {x y : ℝ} (hxy : x < y) (h : y < C.ωT ^ 2 ∨ C.ωT ^ 2 < x) :
    x * (C.εInf + C.g ^ 2 / (C.ωT ^ 2 - x)) < y * (C.εInf + C.g ^ 2 / (C.ωT ^ 2 - y)) := by
  have hx : C.ωT ^ 2 - x ≠ 0 := by
    rcases h with h | h
    · exact (sub_pos.mpr (hxy.trans h)).ne'
    · exact (sub_neg.mpr h).ne
  have hy : C.ωT ^ 2 - y ≠ 0 := by
    rcases h with h | h
    · exact (sub_pos.mpr h).ne'
    · exact (sub_neg.mpr (h.trans hxy)).ne
  have hp : 0 < (C.ωT ^ 2 - x) * (C.ωT ^ 2 - y) := by
    rcases h with h | h
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have e : y * (C.εInf + C.g ^ 2 / (C.ωT ^ 2 - y)) - x * (C.εInf + C.g ^ 2 / (C.ωT ^ 2 - x))
      = C.εInf * (y - x)
        + C.g ^ 2 * C.ωT ^ 2 * (y - x) / ((C.ωT ^ 2 - x) * (C.ωT ^ 2 - y)) := by
    field_simp
    ring
  have h1 : 0 < C.εInf * (y - x) := mul_pos C.εInf_pos (sub_pos.mpr hxy)
  have h2 : 0 ≤ C.g ^ 2 * C.ωT ^ 2 * (y - x) / ((C.ωT ^ 2 - x) * (C.ωT ^ 2 - y)) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_pos.mpr hxy).le) hp.le
  linarith

/-- **The lower branch increases.** -/
theorem strictMonoOn_lowerBranch : StrictMonoOn C.lowerBranch (Ici 0) := by
  intro a (ha : 0 ≤ a) b _ hab
  rw [lowerBranch_def, lowerBranch_def]
  refine Real.sqrt_lt_sqrt (C.lowerSq_nonneg a) (not_le.mp fun hle => ?_)
  have hsq : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha two_ne_zero
  have h1 := C.dispersion_lowerBranch a
  have h2 := C.dispersion_lowerBranch b
  rw [permittivity, C.lowerBranch_sq] at h1 h2
  rcases hle.eq_or_lt with h | h
  · rw [h, ← h1] at h2
    exact hsq.ne' h2
  · have := C.lt_of_dispersion h (Or.inl (C.lowerSq_lt_and_lt_upperSq a).1)
    rw [← h1, ← h2] at this
    exact this.not_gt hsq

/-- **The upper branch increases.** -/
theorem strictMonoOn_upperBranch : StrictMonoOn C.upperBranch (Ici 0) := by
  intro a (ha : 0 ≤ a) b _ hab
  rw [upperBranch_def, upperBranch_def]
  refine Real.sqrt_lt_sqrt (C.upperSq_pos a).le (not_le.mp fun hle => ?_)
  have hsq : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha two_ne_zero
  have h1 := C.dispersion_upperBranch a
  have h2 := C.dispersion_upperBranch b
  rw [permittivity, C.upperBranch_sq] at h1 h2
  rcases hle.eq_or_lt with h | h
  · rw [h, ← h1] at h2
    exact hsq.ne' h2
  · have := C.lt_of_dispersion h (Or.inr (C.lowerSq_lt_and_lt_upperSq b).2)
    rw [← h1, ← h2] at this
    exact this.not_gt hsq

theorem lowerBranch_zero : C.lowerBranch 0 = 0 := by
  have h := C.mul_sq 0
  rw [zero_pow two_ne_zero, zero_mul, zero_div, mul_eq_zero,
    or_iff_left (C.upperSq_pos 0).ne'] at h
  rw [lowerBranch_def, h, Real.sqrt_zero]

theorem upperBranch_zero : C.upperBranch 0 = C.longitudinalFrequency := by
  have h := C.add_sq 0
  have h0 := C.lowerBranch_zero
  rw [lowerBranch_def, Real.sqrt_eq_zero (C.lowerSq_nonneg 0)] at h0
  rw [h0, zero_add, linCoeff, zero_pow two_ne_zero, add_zero,
    mul_div_cancel_left₀ _ C.εInf_pos.ne'] at h
  rw [upperBranch_def, h, Real.sqrt_sq C.longitudinalFrequency_pos.le]

private theorem continuous_upperSq : Continuous C.upperSq := by
  unfold upperSq discr linCoeff
  fun_prop

/-- **Long waves on the lower branch** travel like light in a medium of permittivity `ε_s`:
`ω₋(K)/K → 1/√ε_s` for `K → 0+`. -/
theorem tendsto_lowerBranch_div :
    Tendsto (fun K => C.lowerBranch K / K) (𝓝[>] 0) (𝓝 (1 / √C.staticPermittivity)) := by
  have hε := C.εInf_pos
  have hT := (pow_pos C.ωT_pos 2).ne'
  have h0 : C.upperSq 0 = C.longitudinalFrequency ^ 2 := by
    rw [← C.upperBranch_sq, C.upperBranch_zero]
  have hlim : Tendsto (fun K => C.ωT ^ 2 / (C.εInf * C.upperSq K)) (𝓝[>] 0)
      (𝓝 (C.staticPermittivity)⁻¹) := by
    have e : (C.staticPermittivity)⁻¹ = C.ωT ^ 2 / (C.εInf * C.upperSq 0) := by
      rw [h0, longitudinalFrequency_sq, staticPermittivity_eq, mul_add,
        mul_div_cancel₀ _ hε.ne', add_div' _ _ _ hT, inv_div]
    rw [e]
    refine (tendsto_const_nhds.div (tendsto_const_nhds.mul
      (C.continuous_upperSq.tendsto 0)) ?_).mono_left nhdsWithin_le_nhds
    exact mul_ne_zero hε.ne' (C.upperSq_pos 0).ne'
  have h := hlim.sqrt
  rw [Real.sqrt_inv, inv_eq_one_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with K (hK : 0 < K)
  have h1 : C.lowerSq K = K ^ 2 * (C.ωT ^ 2 / (C.εInf * C.upperSq K)) := by
    rw [← mul_div_assoc, ← div_div, eq_div_iff (C.upperSq_pos K).ne', C.mul_sq]
  rw [lowerBranch_def, h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK.le,
    mul_div_cancel_left₀ _ hK.ne']

/-- **Short waves on the upper branch** travel like light in a medium of permittivity `ε_∞`:
`ω₊(K)/K → 1/√ε_∞`. -/
theorem tendsto_upperBranch_div :
    Tendsto (fun K => C.upperBranch K / K) atTop (𝓝 (1 / √C.εInf)) := by
  have hε := C.εInf_pos.ne'
  have hlim : Tendsto (fun K => C.upperSq K / K ^ 2) atTop (𝓝 C.εInf⁻¹) := by
    have h0 : Tendsto (fun K : ℝ => (C.longitudinalFrequency ^ 2 - C.lowerSq K) / K ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun K => (C.longitudinalFrequency ^ 2) / K ^ 2)
        (fun K => ?_) (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg K)]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have h1 := (C.lowerSq_lt_and_lt_upperSq K).1.trans C.ωT_sq_lt_longitudinalFrequency_sq
      rw [abs_of_pos (sub_pos.mpr h1)]
      linarith [C.lowerSq_nonneg K]
    have h := h0.add_const C.εInf⁻¹
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have h1 := C.add_sq K
    rw [linCoeff, add_div, mul_div_cancel_left₀ _ hε] at h1
    have h2 : C.upperSq K = C.longitudinalFrequency ^ 2 - C.lowerSq K + K ^ 2 / C.εInf := by
      linarith
    rw [h2]
    field_simp
  have h := hlim.sqrt
  rw [Real.sqrt_inv, inv_eq_one_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  rw [upperBranch_def, Real.sqrt_div (C.upperSq_pos K).le, Real.sqrt_sq hK.le]

/-- **Short waves on the lower branch** are lattice vibrations: `ω₋(K) → ω_T`. -/
theorem tendsto_lowerBranch : Tendsto C.lowerBranch atTop (𝓝 C.ωT) := by
  have hε := C.εInf_pos.ne'
  have h1 : Tendsto (fun K => C.upperSq K / K ^ 2) atTop (𝓝 C.εInf⁻¹) := by
    have h := C.tendsto_upperBranch_div.pow 2
    rw [div_pow, one_pow, Real.sq_sqrt C.εInf_pos.le, one_div] at h
    exact h.congr fun K => by rw [div_pow, C.upperBranch_sq]
  have h2 : Tendsto (fun K => C.ωT ^ 2 / (C.εInf * (C.upperSq K / K ^ 2))) atTop
      (𝓝 (C.ωT ^ 2)) := by
    have h := (tendsto_const_nhds (x := C.ωT ^ 2)).div ((tendsto_const_nhds (x := C.εInf)).mul h1)
      (mul_ne_zero hε (inv_ne_zero hε))
    rwa [mul_inv_cancel₀ hε, div_one] at h
  have h := h2.sqrt
  rw [Real.sqrt_sq C.ωT_pos.le] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have h3 : C.ωT ^ 2 / (C.εInf * (C.upperSq K / K ^ 2)) = C.lowerSq K := by
    have h4 := C.mul_sq K
    have h5 := (C.upperSq_pos K).ne'
    rw [eq_div_iff hε] at h4
    field_simp
    linear_combination -h4
  rw [lowerBranch_def, h3]

/-- **No travelling wave between `ω_T` and `ω_L`**: there the permittivity is negative, so no
real wave number satisfies `K² = ω² ε(ω)`. -/
theorem not_dispersion_of_mem_gap {ω : ℝ} (hω0 : 0 < ω)
    (h : ω ∈ Ioo C.ωT C.longitudinalFrequency) : K ^ 2 ≠ ω ^ 2 * C.permittivity ω := by
  have h1 : C.ωT ^ 2 < ω ^ 2 := pow_lt_pow_left₀ h.1 C.ωT_pos.le two_ne_zero
  have h2 := pow_lt_pow_left₀ h.2 hω0.le two_ne_zero
  have h3 := (C.permittivity_neg_iff h1.ne').mpr ⟨h1, h2⟩
  exact ((mul_neg_of_pos_of_neg (pow_pos hω0 2) h3).trans_le (sq_nonneg K)).ne'

end IonicCrystal

end PhysicsMath.CondensedMatter.Ferroelectrics
