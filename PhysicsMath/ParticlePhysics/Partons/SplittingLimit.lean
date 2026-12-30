module

public import PhysicsMath.ParticlePhysics.Partons.Splitting

/-!
# What the moments say about the densities

A solution of the equation of evolution is determined by its moments at the start, since
polynomials are dense. All moments `n ≥ 2` of a positive density decrease, and for large `τ` it
tends weakly to its number times `δ₀`: the quarks move to smaller momentum fractions.

## Physical assumptions
Those of `Splitting.lean`.

## Main results
- `IsQuarkEvolution.quarkMoment_antitoneOn`: the moments of a positive density decrease
- `IsQuarkEvolution.tendsto_integral`: **a positive density tends to its number times `δ₀`**
- `IsQuarkEvolution.unique`: uniqueness from the moments
- `IsQuarkEvolution.sub`: a signed density from two positive ones

## References
- G. Altarelli, G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126, 298 (1977)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped Topology ENNReal

variable {μ ν μ' ν' : ℝ → Measure ℝ} {φ : ℝ → ℝ} {τ : ℝ}

/-- **The moments of a positive density decrease.** -/
theorem IsQuarkEvolution.quarkMoment_antitoneOn (h : IsQuarkEvolution μ (fun _ => 0)) {n : ℕ}
    (hn : 1 ≤ n) : AntitoneOn (quarkMoment μ (fun _ => 0) n) (Ici 0) := by
  intro a ha b hb hab
  have h0 : 0 ≤ quarkMoment μ (fun _ => 0) n 0 := by
    unfold quarkMoment
    rw [integral_zero_measure, sub_zero]
    refine integral_nonneg_of_ae ?_
    filter_upwards [h.supported_pos 0] with x hx
    exact pow_nonneg hx.1 _
  rw [h.moment_eq hn ha, h.moment_eq hn hb]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) h0
  have hγ : 0 ≤ anomalousDimension n := by
    rcases eq_or_lt_of_le hn with h1 | h1
    · rw [← h1, anomalousDimension_one]
    · exact (anomalousDimension_pos h1).le
  exact mul_le_mul_of_nonpos_left hab (neg_nonpos.2 hγ)

/-- **A positive density tends weakly to its number times `δ₀`.** -/
theorem IsQuarkEvolution.tendsto_integral (h : IsQuarkEvolution μ (fun _ => 0))
    (hφ : ContinuousOn φ (Icc 0 1)) :
    Tendsto (fun τ => ∫ x, φ x ∂μ τ) atTop (𝓝 ((μ 0).real univ * φ 0)) := by
  have := h.finite_pos
  set N : ℝ := (μ 0).real univ with hN
  set ρ : Measure ℝ := (μ 0 univ) • Measure.dirac (0 : ℝ) with hρ
  have hfin : IsFiniteMeasure ρ := ⟨by simp [hρ, measure_lt_top]⟩
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂ρ = N * f 0 := fun f => by
    rw [hρ, integral_smul_measure, integral_dirac, smul_eq_mul, hN, measureReal_def]
  have hmom : ∀ (m : ℕ) (τ : ℝ), 0 ≤ τ →
      ∫ x, x ^ m ∂μ τ = (∫ x, x ^ m ∂μ 0) * exp (-anomalousDimension (m + 1) * τ) := by
    intro m τ hτ
    have := h.moment_eq (n := m + 1) (Nat.le_add_left 1 m) hτ
    simpa [quarkMoment] using this
  have hmass : ∀ τ, 0 ≤ τ → (μ τ).real univ = N := fun τ hτ => by
    simpa [anomalousDimension_one] using hmom 0 τ hτ
  rw [← hint]
  refine tendsto_integral_of_tendsto_moments (l := atTop) (C := N)
    (Eventually.of_forall h.supported_pos) ?_ ?_ (fun m => ?_) hφ
  · rw [hρ]
    exact Measure.ae_smul_measure (by simp) _
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact (hmass τ hτ).le
  rw [hint]
  rcases eq_or_ne m 0 with h0 | h0
  · subst h0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    simp [hmass τ hτ]
  have hγ : 0 < anomalousDimension (m + 1) := anomalousDimension_pos (by lia)
  have ht : Tendsto (fun τ : ℝ => (∫ x, x ^ m ∂μ 0) * exp (-anomalousDimension (m + 1) * τ))
      atTop (𝓝 ((∫ x, x ^ m ∂μ 0) * 0)) := by
    refine (tendsto_exp_atBot.comp ?_).const_mul _
    exact tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hγ)
  rw [mul_zero] at ht
  rw [zero_pow h0, mul_zero]
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  exact (hmom m τ hτ).symm

/-- **Uniqueness**: two solutions whose moments agree at the start are equal as signed
measures. -/
theorem IsQuarkEvolution.unique (h : IsQuarkEvolution μ ν) (h' : IsQuarkEvolution μ' ν')
    (h0 : ∀ n, 1 ≤ n → quarkMoment μ ν n 0 = quarkMoment μ' ν' n 0) (hτ : 0 ≤ τ) :
    μ τ + ν' τ = μ' τ + ν τ := by
  have := h.finite_pos τ
  have := h.finite_neg τ
  have := h'.finite_pos τ
  have := h'.finite_neg τ
  refine measure_eq_of_moments_eq (ae_add_measure_iff.2 ⟨h.supported_pos τ, h'.supported_neg τ⟩)
    (ae_add_measure_iff.2 ⟨h'.supported_pos τ, h.supported_neg τ⟩) fun m => ?_
  have hi : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], (∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) →
      Integrable (fun x : ℝ => x ^ m) ρ := fun ρ _ hρ =>
    integrable_of_continuousOn_unit hρ (by fun_prop)
  rw [integral_add_measure (hi _ (h.supported_pos τ)) (hi _ (h'.supported_neg τ)),
    integral_add_measure (hi _ (h'.supported_pos τ)) (hi _ (h.supported_neg τ))]
  have e : quarkMoment μ ν (m + 1) τ = quarkMoment μ' ν' (m + 1) τ := by
    rw [h.moment_eq (Nat.le_add_left 1 m) hτ, h'.moment_eq (Nat.le_add_left 1 m) hτ,
      h0 _ (Nat.le_add_left 1 m)]
  simp only [quarkMoment, Nat.add_sub_cancel] at e
  linear_combination e

/-- The difference of two positive solutions is a solution. -/
theorem IsQuarkEvolution.sub (h : IsQuarkEvolution μ (fun _ => 0))
    (h' : IsQuarkEvolution ν (fun _ => 0)) : IsQuarkEvolution μ ν where
  finite_pos := h.finite_pos
  finite_neg := h'.finite_pos
  supported_pos := h.supported_pos
  supported_neg := h'.supported_pos
  evolves φ hφ τ hτ := by
    have h1 := h.evolves φ hφ τ hτ
    have h2 := h'.evolves φ hφ τ hτ
    simp only [integral_zero_measure, sub_zero] at h1 h2
    exact h1.sub h2

end PhysicsMath.ParticlePhysics.Partons
