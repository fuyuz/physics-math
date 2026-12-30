module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.FisherInformation
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.RelativeEntropy

/-!
# The Fisher information is the curvature of the relative entropy

For a family of distributions on a finite set, `D (p_θ ‖ p_{θ+ε}) = I(θ) ε²/2 + o(ε²)`, and the
same for the two arguments in the other order. Only the first derivative of the family at `θ` is
needed. The probabilities at `θ` are positive: where one of them vanishes and grows like `ε²`,
this term changes the order `ε²` of the relative entropy.

## Physical assumptions
None. The family of distributions is arbitrary.

## Main results
- `tendsto_relEntropy_div_sq`: `D (p_θ ‖ p_{θ+ε})/ε² → I/2`
- `tendsto_relEntropy_div_sq'`: `D (p_{θ+ε} ‖ p_θ)/ε² → I/2`

## Not covered
Families with vanishing probabilities at `θ`, infinite sets of outcomes.

## References
- R. A. Fisher, *On the mathematical foundations of theoretical statistics*,
  Phil. Trans. R. Soc. Lond. A 222, 309 (1922)
-/

@[expose] public section

open Real Finset Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.InformationGeometry

open Mathematics FluctuationTheorems

variable {X : Type*} [Fintype X] {p : ℝ → X → ℝ} {dp : X → ℝ} {θ : ℝ}

/-- The remainder of the logarithm after the second order is small compared with `ε²` if `r` is of
the order of `ε`. -/
private theorem tendsto_log_remainder {r : ℝ → ℝ} {a : ℝ} {l : Filter ℝ}
    (h : Tendsto (fun ε => r ε / ε) l (𝓝 a)) (h0 : Tendsto r l (𝓝 0)) :
    Tendsto (fun ε => (log (1 + r ε) - r ε + r ε ^ 2 / 2) / ε ^ 2) l (𝓝 0) := by
  have hb : Tendsto (fun ε => (r ε / ε) ^ 2 * (|r ε| / (1 - |r ε|))) l (𝓝 0) := by
    have h1 := h0.abs
    have h2 := (h.pow 2).mul (h1.div (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h1)
      (by rw [abs_zero, sub_zero]; exact one_ne_zero))
    rwa [abs_zero, zero_div, mul_zero] at h2
  refine squeeze_zero_norm' ?_ hb
  have hsmall : ∀ᶠ ε in l, |r ε| < 1 := by
    have h1 := h0.abs
    rw [abs_zero] at h1
    exact h1.eventually_lt_const one_pos
  filter_upwards [hsmall] with ε hε
  have h1 := abs_log_sub_add_sum_range_le (x := -r ε) (by rwa [abs_neg]) 2
  have e : (∑ i ∈ range 2, (-r ε) ^ (i + 1) / ((i : ℝ) + 1)) + log (1 - -r ε)
      = log (1 + r ε) - r ε + r ε ^ 2 / 2 := by
    rw [sum_range_succ, sum_range_one, sub_neg_eq_add]
    push_cast
    ring
  rw [e, abs_neg] at h1
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
  refine (div_le_div_of_nonneg_right h1 (sq_nonneg _)).trans_eq ?_
  rw [show |r ε| ^ (2 + 1) = r ε ^ 2 * |r ε| by rw [pow_succ, sq_abs], div_pow]
  ring

omit [Fintype X] in
/-- The relative change of a probability, divided by the change of the parameter. -/
private theorem tendsto_ratio {x : X} (hd : HasDerivAt (fun t => p t x) (dp x) θ) :
    Tendsto (fun ε => (p (θ + ε) x - p θ x) / p θ x / ε) (𝓝[≠] 0) (𝓝 (dp x / p θ x)) ∧
      Tendsto (fun ε => (p (θ + ε) x - p θ x) / p θ x) (𝓝[≠] 0) (𝓝 0) := by
  constructor
  · refine ((hd.tendsto_slope_zero).div_const (p θ x)).congr fun ε => ?_
    rw [smul_eq_mul]
    ring
  · have h1 : Tendsto (fun ε => p (θ + ε) x) (𝓝 0) (𝓝 (p θ x)) := by
      have h2 : Tendsto (fun ε : ℝ => θ + ε) (𝓝 0) (𝓝 θ) := by
        simpa using (tendsto_const_nhds (x := θ)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
      exact hd.continuousAt.tendsto.comp h2
    have h3 := (h1.sub_const (p θ x)).div_const (p θ x)
    rw [sub_self, zero_div] at h3
    exact h3.mono_left nhdsWithin_le_nhds

/-- The relative changes have the mean zero. -/
private theorem eventually_sum_mul_ratio (hp : ∀ x, 0 < p θ x)
    (hsum : ∀ᶠ t in 𝓝 θ, ∑ x, p t x = 1) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∑ x, p θ x * ((p (θ + ε) x - p θ x) / p θ x) = 0 := by
  have h2 : Tendsto (fun ε : ℝ => θ + ε) (𝓝 0) (𝓝 θ) := by
    simpa using (tendsto_const_nhds (x := θ)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  filter_upwards [(h2.eventually hsum).filter_mono nhdsWithin_le_nhds] with ε hε
  simp only [fun x => mul_div_cancel₀ (p (θ + ε) x - p θ x) (hp x).ne']
  rw [sum_sub_distrib, hε, hsum.self_of_nhds, sub_self]

private theorem eventually_pos_shift (hp : ∀ x, 0 < p θ x)
    (hd : ∀ x, HasDerivAt (fun t => p t x) (dp x) θ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ x, 0 < p (θ + ε) x := by
  have h2 : Tendsto (fun ε : ℝ => θ + ε) (𝓝 0) (𝓝 θ) := by
    simpa using (tendsto_const_nhds (x := θ)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  refine eventually_all.mpr fun x => ?_
  exact (h2.eventually ((hd x).continuousAt.eventually_const_lt (hp x))).filter_mono
    nhdsWithin_le_nhds

private theorem sum_half (hp : ∀ x, 0 < p θ x) :
    ∑ x, p θ x * ((dp x / p θ x) ^ 2 / 2) = fisherInformation (p θ) dp / 2 := by
  rw [fisherInformation, sum_div]
  refine sum_congr rfl fun x _ => ?_
  have := (hp x).ne'
  field_simp

/-- **The curvature of the relative entropy**: `D (p_θ ‖ p_{θ+ε})/ε² → I(θ)/2`. -/
theorem tendsto_relEntropy_div_sq (hp : ∀ x, 0 < p θ x) (hsum : ∀ᶠ t in 𝓝 θ, ∑ x, p t x = 1)
    (hd : ∀ x, HasDerivAt (fun t => p t x) (dp x) θ) :
    Tendsto (fun ε => relEntropy (p θ) (p (θ + ε)) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (fisherInformation (p θ) dp / 2)) := by
  set r : X → ℝ → ℝ := fun x ε => (p (θ + ε) x - p θ x) / p θ x with hr
  have hlim : Tendsto (fun ε => ∑ x, p θ x * ((r x ε / ε) ^ 2 / 2
      - (log (1 + r x ε) - r x ε + r x ε ^ 2 / 2) / ε ^ 2)) (𝓝[≠] 0)
      (𝓝 (∑ x, p θ x * ((dp x / p θ x) ^ 2 / 2 - 0))) :=
    tendsto_finsetSum _ fun x _ => ((((tendsto_ratio (hd x)).1.pow 2).div_const 2).sub
      (tendsto_log_remainder (tendsto_ratio (hd x)).1 (tendsto_ratio (hd x)).2)).const_mul _
  simp only [sub_zero, sum_half hp] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_sum_mul_ratio hp hsum, eventually_pos_shift hp hd] with ε h0 hpos
  have hlog : ∀ x, log (p θ x / p (θ + ε) x) = -log (1 + r x ε) := by
    intro x
    have h1 : 1 + r x ε = p (θ + ε) x / p θ x := by
      have := (hp x).ne'
      simp only [hr]
      field_simp
      ring
    rw [h1, ← log_inv, inv_div]
  have hterm : ∀ x, p θ x * log (p θ x / p (θ + ε) x) / ε ^ 2
      = p θ x * ((r x ε / ε) ^ 2 / 2 - (log (1 + r x ε) - r x ε + r x ε ^ 2 / 2) / ε ^ 2)
        - p θ x * r x ε / ε ^ 2 := by
    intro x
    rw [hlog]
    ring
  rw [relEntropy, sum_div]
  simp only [hterm, sum_sub_distrib, ← sum_div]
  rw [h0, zero_div, sub_zero]

/-- **The same curvature with the arguments in the other order**:
`D (p_{θ+ε} ‖ p_θ)/ε² → I(θ)/2`. -/
theorem tendsto_relEntropy_div_sq' (hp : ∀ x, 0 < p θ x) (hsum : ∀ᶠ t in 𝓝 θ, ∑ x, p t x = 1)
    (hd : ∀ x, HasDerivAt (fun t => p t x) (dp x) θ) :
    Tendsto (fun ε => relEntropy (p (θ + ε)) (p θ) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (fisherInformation (p θ) dp / 2)) := by
  set r : X → ℝ → ℝ := fun x ε => (p (θ + ε) x - p θ x) / p θ x with hr
  have hlim : Tendsto (fun ε => ∑ x, p θ x * ((r x ε / ε) ^ 2 / 2 - (r x ε / ε) ^ 2 * r x ε / 2
      + (1 + r x ε) * ((log (1 + r x ε) - r x ε + r x ε ^ 2 / 2) / ε ^ 2))) (𝓝[≠] 0)
      (𝓝 (∑ x, p θ x * ((dp x / p θ x) ^ 2 / 2 - (dp x / p θ x) ^ 2 * 0 / 2 + (1 + 0) * 0))) :=
    tendsto_finsetSum _ fun x _ => (((((tendsto_ratio (hd x)).1.pow 2).div_const 2).sub
      ((((tendsto_ratio (hd x)).1.pow 2).mul (tendsto_ratio (hd x)).2).div_const 2)).add
      (((tendsto_ratio (hd x)).2.const_add 1).mul
        (tendsto_log_remainder (tendsto_ratio (hd x)).1 (tendsto_ratio (hd x)).2))).const_mul _
  simp only [mul_zero, zero_div, sub_zero, add_zero, sum_half hp] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_sum_mul_ratio hp hsum] with ε h0
  have hq : ∀ x, p (θ + ε) x = p θ x * (1 + r x ε) := by
    intro x
    have := (hp x).ne'
    simp only [hr]
    field_simp
    ring
  have hterm : ∀ x, p (θ + ε) x * log (p (θ + ε) x / p θ x) / ε ^ 2
      = p θ x * ((r x ε / ε) ^ 2 / 2 - (r x ε / ε) ^ 2 * r x ε / 2
          + (1 + r x ε) * ((log (1 + r x ε) - r x ε + r x ε ^ 2 / 2) / ε ^ 2))
        + p θ x * r x ε / ε ^ 2 := by
    intro x
    rw [hq x, mul_div_cancel_left₀ _ (hp x).ne']
    ring
  rw [relEntropy, sum_div]
  simp only [hterm, sum_add_distrib, ← sum_div]
  rw [h0, zero_div, add_zero]

end PhysicsMath.StatisticalMechanics.InformationGeometry
