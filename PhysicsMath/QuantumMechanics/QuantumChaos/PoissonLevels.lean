module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Levels without any relation do not repel

The model of Berry and Tabor for a system with regular classical motion: its energy levels look
like independent random points. Take `N` levels, one of them at `x` and the others independent and
uniform in `[0, N]`, so that the mean spacing is `1`. The probability that the next level above
`x` is further away than `s` is `(1 - s/N)^{N-1}`, which tends to `e^{-s}`: a spacing below `ε`
has a probability of order `ε`, not `ε²` or `ε³` as for the random matrices of `LevelSpacing`,
and small spacings are the most probable ones.

## Physical assumptions
That the levels of a regular system are statistically independent points is a **statistical
assumption**, an input (conjectured by Berry and Tabor, not proved in general). Everything that
follows from it is exact.

## Main definitions
- `uniformLevel L`: the uniform distribution of a level in `[0, L]`

## Main results
- `probability_no_level`: `(1 - s/N)^{N-1}`
- `tendsto_probability_no_level`: the limit `e^{-s}`
- `tendsto_probability_no_level_div`: a spacing below `ε` has the probability `ε + o(ε)`

## Not covered
Which systems have such levels; correlations of more than two levels.

## References
- M. V. Berry, M. Tabor, *Level clustering in the regular spectrum*, Proc. R. Soc. Lond. A
  **356**, 375 (1977)
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace PhysicsMath.QuantumMechanics.QuantumChaos

/-- The uniform distribution of a level in `[0, L]`. -/
noncomputable def uniformLevel (L : ℝ) : Measure ℝ :=
  (ENNReal.ofReal L)⁻¹ • volume.restrict (Icc 0 L)

theorem isProbabilityMeasure_uniformLevel {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (uniformLevel L) := by
  refine ⟨?_⟩
  rw [uniformLevel, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    smul_eq_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top]

private theorem uniformLevel_real_compl_Ioc {L x s : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (hs : 0 ≤ s)
    (h : x + s ≤ L) : (uniformLevel L).real (Ioc x (x + s))ᶜ = 1 - s / L := by
  have := isProbabilityMeasure_uniformLevel hL
  have hsub : Ioc x (x + s) ⊆ Icc 0 L := fun y hy => ⟨hx.trans hy.1.le, hy.2.trans h⟩
  rw [probReal_compl_eq_one_sub measurableSet_Ioc, measureReal_def, uniformLevel,
    smul_apply, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 hsub,
    Real.volume_Ioc, add_sub_cancel_left, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hL.le, ENNReal.toReal_ofReal hs, inv_mul_eq_div]

/-- **The probability of a gap**: with one level at `x` and `n` further levels that are
independent and uniform in `[0, n + 1]`, none of them lies within the distance `s` above `x` with
probability `(1 - s/(n+1))^n`. -/
theorem probability_no_level (n : ℕ) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (h : x + s ≤ n + 1) :
    (Measure.pi fun _ : Fin n => uniformLevel (n + 1)).real {y | ∀ i, y i ∉ Ioc x (x + s)}
      = (1 - s / (n + 1)) ^ n := by
  have hL : (0 : ℝ) < n + 1 := by positivity
  have := isProbabilityMeasure_uniformLevel hL
  have e : {y : Fin n → ℝ | ∀ i, y i ∉ Ioc x (x + s)}
      = univ.pi fun _ => (Ioc x (x + s))ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_univ_pi, mem_compl_iff]
  rw [e, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← measureReal_def,
    uniformLevel_real_compl_Ioc hL hx hs h]

/-- **The spacings of independent levels are exponentially distributed**: the probability of
`probability_no_level` tends to `e^{-s}` for many levels. -/
theorem tendsto_probability_no_level {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => uniformLevel (n + 1)).real
      {y | ∀ i, y i ∉ Ioc x (x + s)}) atTop (𝓝 (exp (-s))) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, x + s < n + 1 := hcast.eventually_gt_atTop _
  have h1 : Tendsto (fun n : ℕ => (1 + -s / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) atTop
      (𝓝 (exp (-s))) :=
    (tendsto_one_add_div_pow_exp (-s)).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => 1 + -s / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (hcast.const_div_atTop (-s)).const_add 1
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [hev] with n hn
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have hne : 1 + -s / ((n : ℝ) + 1) ≠ 0 := by
    have : s / ((n : ℝ) + 1) < 1 := (div_lt_one hpos).2 (by linarith)
    rw [neg_div]
    linarith
  rw [probability_no_level n hx hs hn.le, Pi.div_apply]
  push_cast
  rw [pow_succ, mul_div_assoc, div_self hne, mul_one, neg_div, ← sub_eq_add_neg]

/-- **No repulsion**: in the limit, the probability of a spacing below `ε` is `ε` to leading
order, so the density of the spacings does not vanish at `0`. -/
theorem tendsto_probability_no_level_div :
    Tendsto (fun ε : ℝ => (1 - exp (-ε)) / ε) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt (fun ε : ℝ => 1 - exp (-ε)) 1 0 := by
    simpa using ((hasDerivAt_neg (0 : ℝ)).exp.const_sub 1)
  refine h.tendsto_slope_zero.congr fun ε => ?_
  simp [div_eq_inv_mul]

end PhysicsMath.QuantumMechanics.QuantumChaos
