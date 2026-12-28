module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Pinsker's inequality

For two probability densities `p` and `q > 0`, `(∫ |p - q|)² ≤ 2 ∫ p log (p/q)`. In particular the
relative entropy is nonnegative and vanishes only for `p = q`. Pure mathematics; no physical
assumption is used.

## Main results
- `three_mul_sq_sub_le`: `3 (t - 1)² ≤ (2t + 4) (t log t - t + 1)`
- `pinsker`, `relativeEntropy_nonneg`, `ae_eq_of_relativeEntropy_eq_zero`

## References
- M. S. Pinsker, *Information and Information Stability of Random Variables and Processes* (1964)
-/

@[expose] public section

open Real MeasureTheory Set InformationTheory

namespace PhysicsMath.Mathematics

/-- The pointwise inequality behind Pinsker's: `3 (t - 1)² ≤ (2t + 4) klFun t` for `t ≥ 0`. -/
theorem three_mul_sq_sub_le {t : ℝ} (ht : 0 ≤ t) :
    3 * (t - 1) ^ 2 ≤ (2 * t + 4) * klFun t := by
  set g : ℝ → ℝ := fun t => (2 * t + 4) * klFun t - 3 * (t - 1) ^ 2 with hg
  set g' : ℝ → ℝ := fun t => 2 * klFun t + (2 * t + 4) * log t - 6 * (t - 1) with hg'
  have hgd : ∀ x : ℝ, 0 < x → HasDerivAt g (g' x) x := fun x hx =>
    ((((hasDerivAt_id x).const_mul 2).add_const 4).mul (hasDerivAt_klFun hx.ne')
      |>.sub ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul 3)).congr_deriv (by
        simp only [g', id_eq]; push_cast; ring)
  have hg'd : ∀ x : ℝ, 0 < x → HasDerivAt g' (4 * (log x + x⁻¹ - 1)) x := fun x hx =>
    (((hasDerivAt_klFun hx.ne').const_mul 2).add
      ((((hasDerivAt_id x).const_mul 2).add_const 4).mul (hasDerivAt_log hx.ne'))
      |>.sub (((hasDerivAt_id x).sub_const 1).const_mul 6)).congr_deriv (by
        have := hx.ne'
        simp only [id_eq]
        field_simp
        ring)
  have hg'mono : MonotoneOn g' (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun x hx => (hg'd x hx).continuousAt.continuousWithinAt)
      (f' := fun x => 4 * (log x + x⁻¹ - 1)) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ioi] at hx ⊢
      exact (hg'd x hx).hasDerivWithinAt
    · rw [interior_Ioi] at hx
      have h := log_le_sub_one_of_pos (inv_pos.2 (show (0 : ℝ) < x from hx))
      rw [log_inv] at h
      linarith
  have hg'1 : g' 1 = 0 := by simp [g', klFun_one]
  have hgc : Continuous g := by
    have := continuous_klFun
    fun_prop
  have hg1 : g 1 = 0 := by simp [g, klFun_one]
  have key : 0 ≤ g t := by
    rcases le_total t 1 with h | h
    · have hanti : AntitoneOn g (Icc 0 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hgc.continuousOn
          (f' := g') (fun x hx => ?_) fun x hx => ?_
        · rw [interior_Icc] at hx ⊢
          exact (hgd x hx.1).hasDerivWithinAt
        · rw [interior_Icc] at hx
          exact hg'1 ▸ hg'mono hx.1 (mem_Ioi.2 one_pos) hx.2.le
      exact hg1 ▸ hanti ⟨ht, h⟩ ⟨zero_le_one, le_rfl⟩ h
    · have hmono : MonotoneOn g (Ici 1) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) hgc.continuousOn
          (f' := g') (fun x hx => ?_) fun x hx => ?_
        · rw [interior_Ici] at hx ⊢
          exact (hgd x (one_pos.trans hx)).hasDerivWithinAt
        · rw [interior_Ici] at hx
          exact hg'1 ▸ hg'mono (mem_Ioi.2 one_pos) (mem_Ioi.2 (one_pos.trans hx)) (le_of_lt hx)
      exact hg1 ▸ hmono (mem_Ici.2 le_rfl) h h
  simp only [g] at key
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ}

/-- **Pinsker's inequality**: `(∫ |p - q|)² ≤ 2 ∫ p log (p/q)`. The integrand is written as
`p (log p - log q)`. -/
theorem pinsker (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) (hpi : Integrable p μ)
    (hqi : Integrable q μ) (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1)
    (hl : Integrable (fun x => p x * (log (p x) - log (q x))) μ) :
    (∫ x, |p x - q x| ∂μ) ^ 2 ≤ 2 * ∫ x, p x * (log (p x) - log (q x)) ∂μ := by
  set D := ∫ x, p x * (log (p x) - log (q x)) ∂μ with hD
  set I := ∫ x, |p x - q x| ∂μ with hI
  have hgi : Integrable (fun x => p x * (log (p x) - log (q x)) - p x + q x) μ :=
    (hl.sub hpi).add hqi
  have hg : ∫ x, (p x * (log (p x) - log (q x)) - p x + q x) ∂μ = D := by
    have h1 := integral_add (hl.sub hpi) hqi
    have h2 := integral_sub hl hpi
    simp only [Pi.sub_apply] at h1 h2
    rw [h1, h2, hp1, hq1, hD]
    ring
  have hklf : ∀ x, p x * (log (p x) - log (q x)) - p x + q x = q x * klFun (p x / q x) := by
    intro x
    rcases (hp x).eq_or_lt with h | h
    · simp [← h, klFun_zero]
    · rw [klFun, log_div h.ne' (hq x).ne']
      have := (hq x).ne'
      field_simp
      ring
  have hpt : ∀ x, 0 ≤ p x * (log (p x) - log (q x)) - p x + q x := fun x => by
    rw [hklf]
    exact mul_nonneg (hq x).le (klFun_nonneg (div_nonneg (hp x) (hq x).le))
  have hsq : ∀ x, (p x - q x) ^ 2
      ≤ (2 * p x + 4 * q x) / 3 * (p x * (log (p x) - log (q x)) - p x + q x) := by
    intro x
    have h := mul_le_mul_of_nonneg_left (three_mul_sq_sub_le (div_nonneg (hp x) (hq x).le))
      (sq_nonneg (q x))
    have h1 : q x ^ 2 * (3 * (p x / q x - 1) ^ 2) = 3 * (p x - q x) ^ 2 := by
      have := (hq x).ne'
      field_simp
    have h2 : q x ^ 2 * ((2 * (p x / q x) + 4) * klFun (p x / q x))
        = (2 * p x + 4 * q x) * (q x * klFun (p x / q x)) := by
      have := (hq x).ne'
      field_simp
    rw [h1, h2, ← hklf] at h
    linarith
  -- the arithmetic–geometric mean, then integrate
  have key : ∀ l : ℝ, 0 < l → I ≤ l + D / (2 * l) := by
    intro l hl0
    have hpt2 : ∀ x, |p x - q x| ≤ l / 2 * ((2 * p x + 4 * q x) / 3)
        + (p x * (log (p x) - log (q x)) - p x + q x) / (2 * l) := by
      intro x
      set w := (2 * p x + 4 * q x) / 3 with hw
      set g := p x * (log (p x) - log (q x)) - p x + q x with hg
      have hw0 : 0 < w := by
        have := hp x
        have := hq x
        positivity
      have hg0 : 0 ≤ g := hpt x
      have h2 : |p x - q x| ^ 2 ≤ (l / 2 * w + g / (2 * l)) ^ 2 := by
        rw [sq_abs]
        have h3 : (l / 2 * w + g / (2 * l)) ^ 2 = (l / 2 * w - g / (2 * l)) ^ 2 + w * g := by
          field_simp
          ring
        rw [h3]
        exact (hsq x).trans (le_add_of_nonneg_left (sq_nonneg _))
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 h2
    have hwi : Integrable (fun x => l / 2 * ((2 * p x + 4 * q x) / 3)) μ :=
      (((hpi.const_mul 2).add (hqi.const_mul 4)).div_const 3).const_mul _
    have h := integral_mono (hpi.sub hqi).abs (hwi.add (hgi.div_const (2 * l))) hpt2
    have h1 : ∫ x, l / 2 * ((2 * p x + 4 * q x) / 3) ∂μ = l := by
      rw [integral_const_mul, integral_div, integral_add (hpi.const_mul 2) (hqi.const_mul 4),
        integral_const_mul, integral_const_mul, hp1, hq1]
      ring
    simp only [Pi.sub_apply, Pi.add_apply] at h
    rwa [integral_add hwi (hgi.div_const _), integral_div, h1, hg] at h
  have hI0 : 0 ≤ I := integral_nonneg fun x => abs_nonneg _
  have hD0 : 0 ≤ D := hg ▸ integral_nonneg hpt
  rcases hI0.eq_or_lt with h | h
  · rw [← h]
    linarith
  have h1 := key (I / 2) (half_pos h)
  have h2 : D / (2 * (I / 2)) = D / I := by ring
  rw [h2, ← sub_le_iff_le_add', sub_half, le_div_iff₀ h] at h1
  nlinarith

/-- The relative entropy of two probability densities is nonnegative (Gibbs' inequality). -/
theorem relativeEntropy_nonneg (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) (hpi : Integrable p μ)
    (hqi : Integrable q μ) (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1)
    (hl : Integrable (fun x => p x * (log (p x) - log (q x))) μ) :
    0 ≤ ∫ x, p x * (log (p x) - log (q x)) ∂μ := by
  have := pinsker hp hq hpi hqi hp1 hq1 hl
  nlinarith [sq_nonneg (∫ x, |p x - q x| ∂μ)]

/-- The relative entropy vanishes only if the densities agree almost everywhere. -/
theorem ae_eq_of_relativeEntropy_eq_zero (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hpi : Integrable p μ) (hqi : Integrable q μ) (hp1 : ∫ x, p x ∂μ = 1)
    (hq1 : ∫ x, q x ∂μ = 1) (hl : Integrable (fun x => p x * (log (p x) - log (q x))) μ)
    (h0 : ∫ x, p x * (log (p x) - log (q x)) ∂μ = 0) : p =ᵐ[μ] q := by
  have h := pinsker hp hq hpi hqi hp1 hq1 hl
  rw [h0, mul_zero] at h
  have h1 : ∫ x, |p x - q x| ∂μ = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) (hpi.sub hqi).abs).1 h1
  filter_upwards [h2] with x hx
  exact sub_eq_zero.1 (abs_eq_zero.1 hx)

end PhysicsMath.Mathematics
