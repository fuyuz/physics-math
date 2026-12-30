module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.Relativity.Cosmology.Friedmann
public import PhysicsMath.Relativity.CosmicStrings.Loops

/-!
# A gas of cosmic strings

The stress of a string in the gauge of `NambuGoto.lean` is `T_ij = μ ∫ (ẋ_i ẋ_j - x'_i x'_j) dσ`,
so its trace is `E (2v² - 1)`, with the energy `E = μ L` of a piece of length `L` and the mean
square velocity `v²` of its points. An isotropic gas of strings with energy density `ε` has
therefore the pressure `p = (2v² - 1) ε/3`, and in an expanding universe `ε a^(2(1 + v²))` is
constant. Strings at rest are diluted like `a⁻²` only and would dominate over matter and radiation;
loops, with `v² = 1/2`, behave like matter.

## Physical assumptions
The stress of a string is an input; it is the variation of the action of Nambu and Goto with
respect to the metric, which is not derived here. That the average stress of the gas is isotropic,
`p δ_ij`, and that the gas is a perfect fluid that obeys the equation of continuity of an
expanding universe, are assumptions of the statements. Strings do not interact with each other.

## Main definitions
- `stringStressSpace μ x L t i j`, `meanSquareVelocity x L t`

## Main results
- `trace_stringStressSpace`
- `stringGas_pressure`
- `stringGas_dilution`
- `tendsto_strings_over_matter_radiation`

## Not covered
The evolution of the network of strings, in which strings cross, form loops and radiate, so that
the density stays a fixed fraction of the total.

## References
- T. W. B. Kibble, *Topology of cosmic domains and strings*, J. Phys. A **9**, 1387 (1976),
  doi 10.1088/0305-4470/9/8/029
-/

@[expose] public section

open Real InnerProductSpace MeasureTheory Set Filter PhysicsMath.Relativity.Cosmology

namespace PhysicsMath.Relativity.CosmicStrings

variable {x : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {μ L t n p : ℝ}

/-- The **stress** `T_ij = μ ∫_0^L (ẋ_i ẋ_j - x'_i x'_j) dσ` of a piece of string. -/
noncomputable def stringStressSpace (μ : ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (L t : ℝ)
    (i j : Fin 3) : ℝ :=
  μ * ∫ σ in (0)..L, (velocity x t σ i * velocity x t σ j - slope x t σ i * slope x t σ j)

/-- The **mean square velocity** of the points of the piece `0 ≤ σ ≤ L` at the time `t`. -/
noncomputable def meanSquareVelocity (x : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (L t : ℝ) : ℝ :=
  (∫ σ in (0)..L, ‖velocity x t σ‖ ^ 2) / L

private theorem continuous_velocity_slope (h : IsStringMotion x) (t : ℝ) :
    Continuous (velocity x t) ∧ Continuous (slope x t) := by
  have hd : Differentiable ℝ (Function.uncurry x) := h.contDiff.differentiable two_ne_zero
  have hc : Continuous (fderiv ℝ (Function.uncurry x)) := h.contDiff.continuous_fderiv two_ne_zero
  have e1 : velocity x t = fun σ => fderiv ℝ (Function.uncurry x) (t, σ) (1, 0) := by
    funext σ
    have h2 : HasDerivAt (fun s => (s, σ)) ((1, 0) : ℝ × ℝ) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t σ)
    exact ((hd (t, σ)).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, σ)) t h2).deriv
  have e2 : slope x t = fun σ => fderiv ℝ (Function.uncurry x) (t, σ) (0, 1) := by
    funext σ
    have h2 : HasDerivAt (fun τ => (t, τ)) ((0, 1) : ℝ × ℝ) σ :=
      (hasDerivAt_const σ t).prodMk (hasDerivAt_id σ)
    exact ((hd (t, σ)).hasFDerivAt.comp_hasDerivAt (f := fun τ => (t, τ)) σ h2).deriv
  rw [e1, e2]
  exact ⟨(hc.comp (by fun_prop)).clm_apply continuous_const,
    (hc.comp (by fun_prop)).clm_apply continuous_const⟩

/-- **The trace of the stress is `E (2v² - 1)`**, with the energy `E = μ L` of the piece. -/
theorem trace_stringStressSpace (h : IsStringMotion x) (hL : L ≠ 0) (t : ℝ) :
    ∑ i, stringStressSpace μ x L t i i = μ * L * (2 * meanSquareVelocity x L t - 1) := by
  obtain ⟨hv, hs⟩ := continuous_velocity_slope h t
  have hint : ∀ i : Fin 3, IntervalIntegrable (fun σ => velocity x t σ i * velocity x t σ i
      - slope x t σ i * slope x t σ i) volume 0 L := fun i =>
    (by fun_prop : Continuous fun σ => velocity x t σ i * velocity x t σ i
      - slope x t σ i * slope x t σ i).intervalIntegrable _ _
  have hsum : ∀ σ, ∑ i, (velocity x t σ i * velocity x t σ i - slope x t σ i * slope x t σ i)
      = 2 * ‖velocity x t σ‖ ^ 2 - 1 := by
    intro σ
    have hn : ∀ w : EuclideanSpace ℝ (Fin 3), ∑ i, w i * w i = ‖w‖ ^ 2 := fun w => by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [Finset.sum_sub_distrib, hn, hn]
    linear_combination -h.normalized t σ
  simp only [stringStressSpace]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun i _ => hint i]
  simp only [hsum]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun σ =>
      2 * ‖velocity x t σ‖ ^ 2).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, meanSquareVelocity,
    sub_zero, smul_eq_mul, mul_one]
  field_simp

/-- **The pressure of an isotropic gas of strings** is `p = (2v² - 1) ε/3`: if the `n` pieces per
unit of volume have the average stress `p δ_ij`, and `ε = n μ L`. -/
theorem stringGas_pressure (h : IsStringMotion x) (hL : L ≠ 0)
    (hiso : ∀ i j, n * stringStressSpace μ x L t i j = if i = j then p else 0) :
    p = (2 * meanSquareVelocity x L t - 1) / 3 * (n * (μ * L)) := by
  have h3 : ∑ i : Fin 3, n * stringStressSpace μ x L t i i = 3 * p := by
    simp [hiso]
  rw [← Finset.mul_sum, trace_stringStressSpace h hL] at h3
  linear_combination -h3 / 3

/-- **The dilution of a gas of strings**: if the pressure is `(2v² - 1) ε/3` and the gas obeys the
equation of continuity, then `ε a^(2(1 + v²))` is constant. -/
theorem stringGas_dilution {a : ScaleFactor} {ε : ℝ → ℝ} {s : Set ℝ} {v2 : ℝ} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hsa : s ⊆ a.times)
    (hc : ∀ t ∈ s, HasDerivAt ε
      (-3 * (deriv a.toFun t / a.toFun t) * (ε t + (2 * v2 - 1) / 3 * ε t)) t)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    ε t₁ * a.toFun t₁ ^ (2 * (1 + v2)) = ε t₂ * a.toFun t₂ ^ (2 * (1 + v2)) := by
  have h := mul_rpow_eq_of_equationOfState (w := (2 * v2 - 1) / 3) hs hs' hsa hc h₁ h₂
  have e : 3 * (1 + (2 * v2 - 1) / 3) = 2 * (1 + v2) := by ring
  rwa [e] at h

/-- **Strings at rest would dominate**: their density, proportional to `a⁻²`, becomes larger than
any multiple of the density of matter and radiation, `∝ a⁻³` and `a⁻⁴`. -/
theorem tendsto_strings_over_matter_radiation {Cs Cm Cr : ℝ} (hs : 0 < Cs) (hm : 0 < Cm)
    (hr : 0 ≤ Cr) :
    Tendsto (fun a : ℝ => Cs / a ^ 2 / (Cm / a ^ 3 + Cr / a ^ 4)) atTop atTop := by
  have h : Tendsto (fun a : ℝ => Cs / (Cm + Cr) * a) atTop atTop :=
    tendsto_id.const_mul_atTop (div_pos hs (by linarith))
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [eventually_ge_atTop 1] with a ha
  have ha0 : 0 < a := by linarith
  have e : Cs / a ^ 2 / (Cm / a ^ 3 + Cr / a ^ 4) = Cs * a / (Cm + Cr / a) := by
    field_simp
  rw [e, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith [div_le_self hr ha])

end PhysicsMath.Relativity.CosmicStrings
