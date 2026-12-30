module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The length of a curve of rays

For a curve `u` of unit vectors in a complex inner product space, the angle `arccos |⟨u a, u b⟩|`
between the rays at its ends is at most the length of the curve of rays, the integral of the norm of
the part of `u'` orthogonal to `u` (Fubini–Study distance). Pure analysis; no physical assumption is
used.

## Main results
- `arccos_norm_inner_le_integral`
-/

@[expose] public section

open Set Real MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate Topology

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `arccos (2x² - 1) / 2 = arccos x` for `x ∈ [0, 1]`. -/
theorem arccos_two_mul_sq_sub_one_div_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    arccos (2 * x ^ 2 - 1) / 2 = arccos x := by
  have h : cos (2 * arccos x) = 2 * x ^ 2 - 1 := by
    rw [cos_two_mul, cos_arccos (by linarith) h1]
  have hle : arccos x ≤ π / 2 := arccos_le_pi_div_two.mpr h0
  rw [← h, arccos_cos (mul_nonneg zero_le_two (arccos_nonneg x)) (by linarith)]
  ring

/-- For unit vectors `a`, `u` and `p ⊥ u`: `|⟨a, p⟩| ≤ √(1 - |⟨u, a⟩|²) ‖p‖`, since only the part
of `a` orthogonal to `u` contributes. -/
theorem norm_inner_le_of_orthogonal {a u p : E} (ha : ‖a‖ = 1) (hu : ‖u‖ = 1)
    (h0 : ⟪u, p⟫_ℂ = 0) : ‖⟪a, p⟫_ℂ‖ ≤ √(1 - Complex.normSq ⟪a, u⟫_ℂ) * ‖p‖ := by
  set w := a - ⟪u, a⟫_ℂ • u with hw
  have h1 : ⟪w, p⟫_ℂ = ⟪a, p⟫_ℂ := by
    rw [hw, inner_sub_left, inner_smul_left, h0, mul_zero, sub_zero]
  have h2 : ‖w‖ ^ 2 = 1 - Complex.normSq ⟪a, u⟫_ℂ := by
    have h3 : ⟪a, ⟪u, a⟫_ℂ • u⟫_ℂ = (Complex.normSq ⟪a, u⟫_ℂ : ℂ) := by
      rw [inner_smul_right, ← inner_conj_symm u a, Complex.normSq_eq_conj_mul_self]
    rw [hw, @norm_sub_sq ℂ, h3, norm_smul, ha, hu, mul_one, ← inner_conj_symm u a,
      RCLike.norm_conj, RCLike.re_to_complex, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ring
  rw [← h1, ← h2, sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm w p

/-- If `|c'| ≤ 2 √(1 - c²) g` for `c` with values in `[-1, 1]`, then the angle
`arccos c / 2` changes at most by `∫ g`. The bound is applied to `(1 - ε) c`, which keeps away
from the points where `arccos` is not differentiable. -/
theorem arccos_div_two_sub_le_integral {c g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn c (Icc a b)) (h1c : ∀ t ∈ Icc a b, |c t| ≤ 1)
    (hg : IntegrableOn g (Icc a b)) (hg0 : ∀ t ∈ Ioo a b, 0 ≤ g t)
    (hderiv : ∀ t ∈ Ioo a b, ∃ c', HasDerivAt c c' t ∧ |c'| ≤ 2 * √(1 - c t ^ 2) * g t) :
    arccos (c b) / 2 - arccos (c a) / 2 ≤ ∫ t in a..b, g t := by
  -- the regularized angle
  have hreg : ∀ ε ∈ Ioo (0 : ℝ) 1,
      arccos ((1 - ε) * c b) / 2 - arccos ((1 - ε) * c a) / 2 ≤ ∫ t in a..b, g t := by
    intro ε hε
    have hε0 : 0 ≤ 1 - ε := by linarith [hε.2]
    have hlt : ∀ t ∈ Icc a b, |(1 - ε) * c t| < 1 := by
      intro t ht
      have h1 : |c t| ≤ 1 := h1c t ht
      rw [abs_mul, abs_of_nonneg hε0]
      calc (1 - ε) * |c t| ≤ (1 - ε) * 1 := mul_le_mul_of_nonneg_left h1 hε0
        _ < 1 := by linarith [hε.1]
    have hex : ∀ t ∈ Ioo a b, ∃ h', HasDerivAt (fun s => arccos ((1 - ε) * c s) / 2) h' t
        ∧ h' ≤ g t := by
      intro t ht
      obtain ⟨c', hc', hle⟩ := hderiv t ht
      have h1 := abs_lt.mp (hlt t (Ioo_subset_Icc_self ht))
      have h2 := ((hasDerivAt_arccos h1.1.ne' h1.2.ne).comp t (hc'.const_mul (1 - ε))).div_const 2
      refine ⟨_, h2, ?_⟩
      have hpos : 0 < √(1 - ((1 - ε) * c t) ^ 2) := by
        refine sqrt_pos.mpr (sub_pos.mpr ?_)
        rw [sq_lt_one_iff_abs_lt_one]
        exact hlt t (Ioo_subset_Icc_self ht)
      have h3 : (1 - ε) * √(1 - c t ^ 2) ≤ √(1 - ((1 - ε) * c t) ^ 2) := by
        rw [← sqrt_sq hε0, ← sqrt_mul (sq_nonneg _), sqrt_sq hε0]
        refine sqrt_le_sqrt ?_
        have h4 : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ hε0 (by linarith [hε.1])
        linear_combination h4
      have h5 : -((1 - ε) * c') ≤ 2 * g t * √(1 - ((1 - ε) * c t) ^ 2) :=
        calc -((1 - ε) * c') ≤ (1 - ε) * |c'| := by
              rw [← mul_neg]
              exact mul_le_mul_of_nonneg_left (neg_le_abs _) hε0
          _ ≤ (1 - ε) * (2 * √(1 - c t ^ 2) * g t) := mul_le_mul_of_nonneg_left hle hε0
          _ = 2 * g t * ((1 - ε) * √(1 - c t ^ 2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two (hg0 t ht))
      have h6 : -(1 / √(1 - ((1 - ε) * c t) ^ 2)) * ((1 - ε) * c') / 2
          = -((1 - ε) * c') / (2 * √(1 - ((1 - ε) * c t) ^ 2)) := by
        field_simp
      rw [h6, div_le_iff₀ (mul_pos two_pos hpos)]
      linear_combination h5
    choose! h' hh' hle using hex
    exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
      ((continuous_arccos.comp_continuousOn (hcont.const_smul (1 - ε))).div_const 2)
      (fun t ht => (hh' t ht).hasDerivWithinAt) hg hle
  have hlim : Tendsto (fun ε => arccos ((1 - ε) * c b) / 2 - arccos ((1 - ε) * c a) / 2)
      (𝓝[>] 0) (𝓝 (arccos (c b) / 2 - arccos (c a) / 2)) := by
    have h : Continuous fun ε => arccos ((1 - ε) * c b) / 2 - arccos ((1 - ε) * c a) / 2 :=
      ((continuous_arccos.comp ((continuous_const.sub continuous_id).mul
        continuous_const)).div_const 2).sub ((continuous_arccos.comp
        ((continuous_const.sub continuous_id).mul continuous_const)).div_const 2)
    have h0 := h.tendsto 0
    simp only [sub_zero, one_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (b := ∫ t in a..b, g t) (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    exact hreg ε hε)

/-- **The angle between two rays is at most the length of a curve between them.** `u'` is the
derivative of the curve `u` of unit vectors, and `g` bounds the norm of its part orthogonal to
`u`. -/
theorem arccos_norm_inner_le_integral {u u' : ℝ → E} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hn : ∀ t ∈ Icc a b, ‖u t‖ = 1) (hg : IntegrableOn g (Icc a b))
    (hbound : ∀ t ∈ Ioo a b, ‖u' t - ⟪u t, u' t⟫_ℂ • u t‖ ≤ g t) :
    arccos ‖⟪u a, u b⟫_ℂ‖ ≤ ∫ t in a..b, g t := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  set z : ℝ → ℂ := fun t => ⟪u a, u t⟫_ℂ with hz
  set c : ℝ → ℝ := fun t => 2 * Complex.normSq (z t) - 1 with hc
  have hz1 : ∀ t ∈ Icc a b, Complex.normSq (z t) ≤ 1 := by
    intro t ht
    have h := norm_inner_le_norm (𝕜 := ℂ) (u a) (u t)
    rw [hn a ha, hn t ht, one_mul] at h
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) h
  have hcont : ContinuousOn c (Icc a b) :=
    ((Complex.continuous_normSq.comp_continuousOn (continuousOn_const.inner hu)).const_smul
      (2 : ℝ)).sub continuousOn_const
  -- the derivative of `c` and its bound
  have hderiv : ∀ t ∈ Ioo a b, ∃ c', HasDerivAt c c' t ∧ |c'| ≤ 2 * √(1 - c t ^ 2) * g t := by
    intro t ht
    have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
    set p := u' t - ⟪u t, u' t⟫_ℂ • u t with hp
    have hzd : HasDerivAt z ⟪u a, u' t⟫_ℂ t := by
      have h := (hasDerivAt_const t (u a)).inner ℂ (hd t ht)
      rwa [inner_zero_left, add_zero] at h
    have hre : (⟪u t, u' t⟫_ℂ).re = 0 := by
      have h1 : HasDerivAt (fun s => ⟪u s, u s⟫_ℂ) (⟪u t, u' t⟫_ℂ + ⟪u' t, u t⟫_ℂ) t :=
        (hd t ht).inner ℂ (hd t ht)
      have h2 : (fun s => ⟪u s, u s⟫_ℂ) =ᶠ[𝓝 t] fun _ => (1 : ℂ) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [inner_self_eq_norm_sq_to_K, hn s (Ioo_subset_Icc_self hs)]
        simp
      have h3 := h1.unique ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq h2)
      have h4 := congrArg Complex.re h3
      rw [Complex.add_re, ← inner_conj_symm (u' t) (u t), Complex.conj_re, Complex.zero_re] at h4
      linarith
    have hnorm : HasDerivAt (fun s => Complex.normSq (z s))
        (2 * (conj (z t) * ⟪u a, u' t⟫_ℂ).re) t := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hzd.star.mul hzd)
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · change Complex.normSq (z s) = (conj (z s) * z s).re
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      · change (conj ⟪u a, u' t⟫_ℂ * z t + conj (z t) * ⟪u a, u' t⟫_ℂ).re = _
        have h2 : conj ⟪u a, u' t⟫_ℂ * z t = conj (conj (z t) * ⟪u a, u' t⟫_ℂ) := by
          rw [map_mul, Complex.conj_conj, mul_comm]
        rw [h2, Complex.add_re, Complex.conj_re]
        ring
    have hsplit : (conj (z t) * ⟪u a, u' t⟫_ℂ).re = (conj (z t) * ⟪u a, p⟫_ℂ).re := by
      have h1 : ⟪u a, u' t⟫_ℂ = ⟪u a, p⟫_ℂ + ⟪u t, u' t⟫_ℂ * z t := by
        rw [hp, inner_sub_right, inner_smul_right]
        simp only [hz]
        ring
      have h2 : conj (z t) * (⟪u t, u' t⟫_ℂ * z t)
          = (Complex.normSq (z t) : ℂ) * ⟪u t, u' t⟫_ℂ := by
        rw [Complex.normSq_eq_conj_mul_self]
        ring
      rw [h1, mul_add, Complex.add_re, h2, Complex.re_ofReal_mul, hre, mul_zero, add_zero]
    have hperp : ‖⟪u a, p⟫_ℂ‖ ≤ √(1 - Complex.normSq (z t)) * g t := by
      have h0 : ⟪u t, p⟫_ℂ = 0 := by
        rw [hp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn t ht']
        simp
      exact (norm_inner_le_of_orthogonal (hn a ha) (hn t ht') h0).trans
        (mul_le_mul_of_nonneg_left (hbound t ht) (sqrt_nonneg _))
    refine ⟨2 * (2 * (conj (z t) * ⟪u a, u' t⟫_ℂ).re), (hnorm.const_mul 2).sub_const 1, ?_⟩
    have hsq : √(1 - c t ^ 2) = 2 * ‖z t‖ * √(1 - Complex.normSq (z t)) := by
      have h1 : 1 - c t ^ 2 = (2 * ‖z t‖) ^ 2 * (1 - Complex.normSq (z t)) := by
        simp only [hc, Complex.normSq_eq_norm_sq]
        ring
      rw [h1, sqrt_mul (sq_nonneg _), sqrt_sq (mul_nonneg zero_le_two (norm_nonneg _))]
    have h1 : |(conj (z t) * ⟪u a, p⟫_ℂ).re|
        ≤ ‖z t‖ * (√(1 - Complex.normSq (z t)) * g t) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left hperp (norm_nonneg _)
    rw [hsplit, hsq, abs_mul, abs_mul, abs_two]
    linear_combination 4 * h1
  have h := arccos_div_two_sub_le_integral hab hcont (fun t ht => by
      rw [abs_le]
      constructor <;> simp only [hc] <;> linarith [hz1 t ht, Complex.normSq_nonneg (z t)])
    hg (fun t ht => (norm_nonneg _).trans (hbound t ht)) hderiv
  have hca : c a = 1 := by
    simp only [hc, hz, inner_self_eq_norm_sq_to_K, hn a ha]
    norm_num
  have hzb : ‖z b‖ ≤ 1 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (u a) (u b)
    rwa [hn a ha, hn b hb, one_mul] at h
  rw [hca, arccos_one, zero_div, sub_zero] at h
  simp only [hc, Complex.normSq_eq_norm_sq] at h
  rwa [arccos_two_mul_sq_sub_one_div_two (norm_nonneg _) hzb] at h

end PhysicsMath.Mathematics
