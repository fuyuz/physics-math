module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Differentiating a solution of `F(μ(T), T) = n` with `F` increasing in `μ`

An implicit function theorem in two real variables in which monotonicity gives the continuity of
the solution, so that the partial derivative in the parameter is only needed along one line. Pure
analysis; no physical assumption is used.

## Main results
- `hasDerivAt_of_level_of_deriv_pos`: `μ' = -∂_T F / ∂_μ F`
- `hasDerivAt_sub_of_partial`: the part of `d F(μ(T), T)/dT` that comes from `μ`
- `strictMonoOn_sq_div_one_sub`: `x²/(1 - x)` grows strictly on `[0, 1)`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Set Filter
open scoped Topology

/-- The mean value theorem for `F(·, T)` between `μ(T₀)` and `μ(T)`, with intermediate points
that tend to `μ(T₀)`. -/
theorem exists_tendsto_mean_value {F F₁ : ℝ → ℝ → ℝ} {μ : ℝ → ℝ} {T₀ μ₀ : ℝ}
    (h₁ : ∀ᶠ T in 𝓝 T₀, ∀ m, HasDerivAt (fun m => F m T) (F₁ m T) m)
    (continuity : Tendsto μ (𝓝 T₀) (𝓝 μ₀)) :
    ∃ ξ : ℝ → ℝ, Tendsto ξ (𝓝 T₀) (𝓝 μ₀) ∧
      ∀ᶠ T in 𝓝 T₀, F (μ T) T - F μ₀ T = F₁ (ξ T) T * (μ T - μ₀) := by
  have mean : ∀ T, ∃ ξ, (∀ m, HasDerivAt (fun m => F m T) (F₁ m T) m) →
      |ξ - μ₀| ≤ |μ T - μ₀| ∧ F (μ T) T - F μ₀ T = F₁ ξ T * (μ T - μ₀) := by
    intro T
    by_cases h : ∀ m, HasDerivAt (fun m => F m T) (F₁ m T) m
    swap
    · exact ⟨μ₀, fun h' => absurd h' h⟩
    have value : ∀ a b : ℝ, a < b → ∃ ξ ∈ Ioo a b, F b T - F a T = F₁ ξ T * (b - a) := by
      intro a b hab
      obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun m => F m T) (fun m => F₁ m T) hab
        (fun x _ => (h x).continuousAt.continuousWithinAt) fun x _ => h x
      exact ⟨ξ, hξ, by rw [e, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]⟩
    rcases lt_trichotomy (μ T) μ₀ with hlt | heq | hgt
    · obtain ⟨ξ, hξ, e⟩ := value _ _ hlt
      refine ⟨ξ, fun _ => ⟨?_, by linear_combination -e⟩⟩
      rw [abs_of_neg (sub_neg.2 hξ.2), abs_of_neg (sub_neg.2 hlt)]
      linarith [hξ.1]
    · exact ⟨μ₀, fun _ => by simp [heq]⟩
    · obtain ⟨ξ, hξ, e⟩ := value _ _ hgt
      refine ⟨ξ, fun _ => ⟨?_, e⟩⟩
      rw [abs_of_pos (sub_pos.2 hξ.1), abs_of_pos (sub_pos.2 hgt)]
      linarith [hξ.2]
  choose ξ hξ using mean
  refine ⟨ξ, ?_, h₁.mono fun T h => (hξ T h).2⟩
  have bound : Tendsto (fun T => |μ T - μ₀|) (𝓝 T₀) (𝓝 0) := by
    simpa using (continuity.sub_const μ₀).abs
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
    fun _ => norm_nonneg _) (h₁.mono fun T h => (hξ T h).1) bound)

/-- The part of the derivative of `F(μ(T), T)` that comes from `μ`:
`T ↦ F(μ(T), T) - F(μ(T₀), T)` has the derivative `∂_μ F · μ'` at `T₀`. -/
theorem hasDerivAt_sub_of_partial {F F₁ : ℝ → ℝ → ℝ} {μ : ℝ → ℝ} {T₀ μ' : ℝ}
    (h₁ : ∀ᶠ T in 𝓝 T₀, ∀ m, HasDerivAt (fun m => F m T) (F₁ m T) m)
    (cont : ContinuousAt (fun p : ℝ × ℝ => F₁ p.1 p.2) (μ T₀, T₀)) (hμ : HasDerivAt μ μ' T₀) :
    HasDerivAt (fun T => F (μ T) T - F (μ T₀) T) (F₁ (μ T₀) T₀ * μ') T₀ := by
  obtain ⟨ξ, ξ_tendsto, mean⟩ := exists_tendsto_mean_value h₁ hμ.continuousAt.tendsto
  have coefficient : Tendsto (fun T => F₁ (ξ T) T) (𝓝 T₀) (𝓝 (F₁ (μ T₀) T₀)) :=
    cont.tendsto.comp (ξ_tendsto.prodMk_nhds tendsto_id)
  rw [hasDerivAt_iff_tendsto_slope]
  have lim := (coefficient.mono_left nhdsWithin_le_nhds).mul (hasDerivAt_iff_tendsto_slope.1 hμ)
  refine lim.congr' (nhdsWithin_le_nhds (mean.mono fun T e => ?_))
  simp only [slope_def_field, sub_self, sub_zero]
  rw [e, mul_div_assoc]

/-- If `F(μ T, T) = n` near `T₀`, `F` is differentiable in its first argument with a positive
derivative `F₁` that is continuous at the solution, and differentiable in `T` there with the
derivative `d`, then `μ` has the derivative `-d / F₁` at `T₀`. -/
theorem hasDerivAt_of_level_of_deriv_pos {F F₁ : ℝ → ℝ → ℝ} {μ : ℝ → ℝ} {T₀ n d : ℝ}
    (h₁ : ∀ᶠ T in 𝓝 T₀, ∀ m, HasDerivAt (fun m => F m T) (F₁ m T) m)
    (pos : ∀ᶠ T in 𝓝 T₀, ∀ m, 0 < F₁ m T)
    (cont : ContinuousAt (fun p : ℝ × ℝ => F₁ p.1 p.2) (μ T₀, T₀))
    (h₂ : HasDerivAt (F (μ T₀)) d T₀) (other : ∀ m, ContinuousAt (F m) T₀)
    (level : ∀ᶠ T in 𝓝 T₀, F (μ T) T = n) :
    HasDerivAt μ (-d / F₁ (μ T₀) T₀) T₀ := by
  set μ₀ := μ T₀ with hμ₀
  have mono : ∀ᶠ T in 𝓝 T₀, StrictMono fun m => F m T :=
    (h₁.and pos).mono fun T h => strictMono_of_hasDerivAt_pos h.1 h.2
  have level₀ : F μ₀ T₀ = n := level.self_of_nhds
  have continuity : Tendsto μ (𝓝 T₀) (𝓝 μ₀) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    have low : ∀ᶠ T in 𝓝 T₀, F (μ₀ - δ) T < n :=
      (other _).eventually_lt_const (level₀ ▸ mono.self_of_nhds (by linarith : μ₀ - δ < μ₀))
    have high : ∀ᶠ T in 𝓝 T₀, n < F (μ₀ + δ) T :=
      (other _).eventually_const_lt (level₀ ▸ mono.self_of_nhds (by linarith : μ₀ < μ₀ + δ))
    refine ((low.and high).and (mono.and level)).mono fun T ⟨⟨hl, hh⟩, hm, he⟩ => ?_
    rw [← he] at hl hh
    have h1 := hm.lt_iff_lt.1 hl
    have h2 := hm.lt_iff_lt.1 hh
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨ξ, ξ_tendsto, mean⟩ := exists_tendsto_mean_value h₁ continuity
  have coefficient : Tendsto (fun T => F₁ (ξ T) T) (𝓝 T₀) (𝓝 (F₁ μ₀ T₀)) :=
    cont.tendsto.comp (ξ_tendsto.prodMk_nhds tendsto_id)
  have positive : 0 < F₁ μ₀ T₀ := pos.self_of_nhds μ₀
  rw [hasDerivAt_iff_tendsto_slope]
  have lim := ((hasDerivAt_iff_tendsto_slope.1 h₂).neg).div
    (coefficient.mono_left nhdsWithin_le_nhds) positive.ne'
  refine lim.congr' (nhdsWithin_le_nhds ((mean.and (pos.and level)).mono
    fun T ⟨e, hp, he⟩ => ?_))
  have h0 := (hp (ξ T)).ne'
  have key : F μ₀ T - F μ₀ T₀ = -(F₁ (ξ T) T * (μ T - μ₀)) := by
    rw [level₀, ← he]
    linear_combination -e
  simp only [Pi.div_apply, slope_def_field, ← hμ₀]
  rw [key]
  field_simp

/-- `x²/(1 - x)` grows strictly on `[0, 1)`. -/
theorem strictMonoOn_sq_div_one_sub : StrictMonoOn (fun x : ℝ => x ^ 2 / (1 - x)) (Ico 0 1) := by
  intro a ha b hb hab
  have h : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.1 two_ne_zero
  exact div_lt_div₀ h (by linarith) (sq_nonneg _) (by linarith [hb.2])

end PhysicsMath.Mathematics
