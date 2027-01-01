module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.LinearCombination

/-!
# The inequalities of Schwarz, Pick and Julia in the upper half-plane

A holomorphic map `H` of the upper half-plane into itself does not increase the hyperbolic distance,
`|H z - H w|² Im z Im w ≤ |z - w|² Im (H z) Im (H w)`. If `w` tends to the boundary point `0`, where
`H` has the real value `h₀` and the slope `c`, this becomes Julia's inequality
`|H z - h₀|² Im z ≤ c |z|² Im (H z)`. Pure mathematics; no physical assumption is used.

## Main results
- `normSq_sub_mul_im_le`: **the inequality of Schwarz and Pick**
- `normSq_sub_mul_im_le_of_tendsto`: **Julia's inequality**

## References
- G. Julia, *Extension nouvelle d'un lemme de Schwarz*, Acta Math. **42**, 349 (1920)
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- The distances of `a` from `b` and from the reflected point `conj b`. -/
theorem normSq_sub_conj (a b : ℂ) :
    normSq (a - conj b) = normSq (a - b) + 4 * (a.im * b.im) := by
  simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
  ring

private theorem sub_conj_ne_zero {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) : a - conj b ≠ 0 :=
  fun h => by
    have := congrArg im h
    simp only [sub_im, conj_im, zero_im] at this
    linarith

variable {H : ℂ → ℂ}

/-- **The inequality of Schwarz and Pick**: a holomorphic map of the upper half-plane into itself
does not increase the hyperbolic distance of two points. -/
theorem normSq_sub_mul_im_le (hd : DifferentiableOn ℂ H {z | 0 < z.im})
    (hm : ∀ z : ℂ, 0 < z.im → 0 < (H z).im) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    normSq (H z - H w) * (z.im * w.im) ≤ normSq (z - w) * ((H z).im * (H w).im) := by
  -- the disc is mapped to the half-plane by `ψ`, with `ψ 0 = w`
  set ψ : ℂ → ℂ := fun ζ => (w - conj w * ζ) / (1 - ζ) with hψ
  have h1 : ∀ ζ ∈ ball (0 : ℂ) 1, 1 - ζ ≠ 0 := fun ζ hζ h0 => by
    rw [mem_ball_zero_iff, ← sub_eq_zero.1 h0, norm_one] at hζ
    exact hζ.false
  have h2 : ∀ ζ ∈ ball (0 : ℂ) 1, 0 < (ψ ζ).im := fun ζ hζ => by
    have h3 : 0 < normSq (1 - ζ) := normSq_pos.2 (h1 ζ hζ)
    have h4 : normSq ζ < 1 := by
      rw [mem_ball_zero_iff] at hζ
      rw [normSq_eq_norm_sq]
      exact pow_lt_one₀ (norm_nonneg _) hζ two_ne_zero
    have h5 : (ψ ζ).im = w.im * (1 - normSq ζ) / normSq (1 - ζ) := by
      simp only [hψ, div_im, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im,
        normSq_apply ζ]
      ring
    rw [h5]
    exact div_pos (mul_pos hw (sub_pos.2 h4)) h3
  set g : ℂ → ℂ := fun ζ => (H (ψ ζ) - H w) / (H (ψ ζ) - conj (H w)) with hg
  have hdg : DifferentiableOn ℂ g (ball 0 1) := by
    have h3 : DifferentiableOn ℂ ψ (ball 0 1) := by
      refine DifferentiableOn.div ?_ ?_ h1 <;> fun_prop
    have h4 : DifferentiableOn ℂ (fun ζ => H (ψ ζ)) (ball 0 1) := hd.comp h3 h2
    exact (h4.sub_const _).div (h4.sub_const _) fun ζ hζ =>
      sub_conj_ne_zero (hm _ (h2 ζ hζ)) (hm w hw)
  have key : ∀ a b : ℂ, ‖(a - b) / (a - conj b)‖ ^ 2
      = normSq (a - b) / (normSq (a - b) + 4 * (a.im * b.im)) := fun a b => by
    rw [← normSq_eq_norm_sq, normSq_div, normSq_sub_conj]
  have hmaps : MapsTo g (ball 0 1) (closedBall 0 1) := fun ζ hζ => by
    have h3 := hm _ (h2 ζ hζ)
    have h4 := mul_pos h3 (hm w hw)
    rw [mem_closedBall_zero_iff, ← abs_of_nonneg (norm_nonneg (g ζ)), ← sq_le_one_iff_abs_le_one,
      hg, key]
    have h5 := normSq_nonneg (H (ψ ζ) - H w)
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hg0 : g 0 = 0 := by simp [hg, hψ]
  have hz0 : z - conj w ≠ 0 := sub_conj_ne_zero hz hw
  have hw0 : w - conj w ≠ 0 := sub_conj_ne_zero hw hw
  have hζ2 := key z w
  have hζ1 : ‖(z - w) / (z - conj w)‖ < 1 := by
    have h4 := mul_pos hz hw
    have h5 := normSq_nonneg (z - w)
    rw [← abs_of_nonneg (norm_nonneg ((z - w) / (z - conj w))), ← sq_lt_one_iff_abs_lt_one, hζ2,
      div_lt_one (by linarith)]
    linarith
  have hψz : ψ ((z - w) / (z - conj w)) = z := by
    have h3 : 1 - (z - w) / (z - conj w) = (w - conj w) / (z - conj w) := by
      field_simp
      ring
    simp only [hψ]
    rw [h3, div_eq_iff (div_ne_zero hw0 hz0)]
    field_simp
    ring
  have h3 := norm_le_norm_of_mapsTo_ball hdg hmaps hg0 hζ1
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  simp only [hg] at h4
  rw [hψz, hζ2, key] at h4
  have h5 := mul_pos hz hw
  have h6 := mul_pos (hm z hz) (hm w hw)
  have h7 := normSq_nonneg (z - w)
  have h8 := normSq_nonneg (H z - H w)
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at h4
  linarith

/-- **Julia's inequality** for the boundary point `0`: if `H (iε) → h₀` and `Im H (iε) / ε → c` for
`ε → 0`, then `|H z - h₀|² Im z ≤ c |z|² Im (H z)`. -/
theorem normSq_sub_mul_im_le_of_tendsto (hd : DifferentiableOn ℂ H {z | 0 < z.im})
    (hm : ∀ z : ℂ, 0 < z.im → 0 < (H z).im) {h₀ : ℂ} {c : ℝ}
    (h0 : Tendsto (fun ε : ℝ => H (ε * I)) (𝓝[>] 0) (𝓝 h₀))
    (hc : Tendsto (fun ε : ℝ => (H (ε * I)).im / ε) (𝓝[>] 0) (𝓝 c)) {z : ℂ} (hz : 0 < z.im) :
    normSq (H z - h₀) * z.im ≤ c * normSq z * (H z).im := by
  have h1 : Tendsto (fun ε : ℝ => normSq (H z - H (ε * I)) * z.im) (𝓝[>] 0)
      (𝓝 (normSq (H z - h₀) * z.im)) :=
    ((continuous_normSq.tendsto _).comp (tendsto_const_nhds.sub h0)).mul_const _
  have h2 : Tendsto (fun ε : ℝ => (H (ε * I)).im / ε * normSq (z - ε * I) * (H z).im) (𝓝[>] 0)
      (𝓝 (c * normSq z * (H z).im)) := by
    refine (hc.mul ?_).mul_const _
    have h3 : Continuous fun ε : ℝ => normSq (z - ε * I) := by fun_prop
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h4
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  have hεI : ((ε : ℂ) * I).im = ε := by simp
  have h3 := normSq_sub_mul_im_le hd hm hz (by rwa [hεI] : 0 < ((ε : ℂ) * I).im)
  rw [hεI, ← mul_assoc] at h3
  rw [← mul_le_mul_iff_left₀ hε0]
  refine h3.trans_eq ?_
  field_simp

end PhysicsMath.Mathematics
