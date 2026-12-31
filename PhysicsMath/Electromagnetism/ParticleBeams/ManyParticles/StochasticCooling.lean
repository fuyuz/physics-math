module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

/-!
# Stochastic cooling (van der Meer)

No linear map of determinant one makes a beam smaller (`Acceleration/Emittance.lean`). A
correction that sees single particles does: it measures the mean `x̄` of a sample of `N`
particles and moves each by `-g x̄`. For particles whose second moments are uncorrelated and of
equal size the expected `∑ x_i²` shrinks by the factor `1 - (2g - g²)/N`, most for `g = 1`; for
`g > 2` the sample is heated. With a new sample at each step the variance falls like
`(1 - (2g - g²)/N)ⁿ`, `(1 - 1/N)ⁿ` at the best gain.

## Physical assumptions
- Inputs that describe the system: the pick-up measures the mean of the sample without noise, the
  kicker moves every particle of the sample by the same amount, and every step sees a new sample
  of uncorrelated particles (perfect mixing).

## Main definitions
- `sampleMean x`, `cooled g x`

## Main results
- `sum_sq_cooled`, `integral_sum_sq_cooled`, `uncorrelated_of_iIndepFun`
- `cooling_factor_min`, `variance_after_steps`

## References
- S. van der Meer, *Stochastic cooling and the accumulation of antiprotons*, Rev. Mod. Phys.
  **57**, 689 (1985), doi 10.1103/RevModPhys.57.689
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace PhysicsMath.Electromagnetism.ParticleBeams

variable {N : ℕ} {g s : ℝ}

/-- The mean of the sample. -/
noncomputable def sampleMean (x : Fin N → ℝ) : ℝ := (∑ i, x i) / N

/-- The sample after the correction with gain `g`. -/
noncomputable def cooled (g : ℝ) (x : Fin N → ℝ) : Fin N → ℝ := fun i => x i - g * sampleMean x

/-- The correction removes `N (2g - g²) x̄²` from the sum of the squares. -/
theorem sum_sq_cooled (g : ℝ) (x : Fin N → ℝ) :
    ∑ i, cooled g x i ^ 2 = ∑ i, x i ^ 2 - N * (2 * g - g ^ 2) * sampleMean x ^ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hsum : ∑ i, x i = N * sampleMean x := by
    rw [sampleMean, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN)]
  have e : ∀ i, cooled g x i ^ 2
      = x i ^ 2 - 2 * g * sampleMean x * x i + g ^ 2 * sampleMean x ^ 2 := fun i => by
    rw [cooled]
    ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, hsum]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin N → Ω → ℝ}

/-- **One step of cooling**: for square integrable displacements with `E[x_i x_j] = s δ_ij` the
expected sum of the squares is multiplied by `1 - (2g - g²)/N`. -/
theorem integral_sum_sq_cooled (hX : ∀ i, MemLp (X i) 2 P)
    (h : ∀ i j, ∫ ω, X i ω * X j ω ∂P = if i = j then s else 0) (g : ℝ) :
    ∫ ω, ∑ i, cooled g (fun i => X i ω) i ^ 2 ∂P
      = (1 - (2 * g - g ^ 2) / N) * ∫ ω, ∑ i, X i ω ^ 2 ∂P := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hint : ∀ i j, Integrable (fun ω => X i ω * X j ω) P := fun i j =>
    (hX i).integrable_mul (hX j)
  have hsq : ∫ ω, ∑ i, X i ω ^ 2 ∂P = N * s := by
    simp only [sq]
    rw [integral_finsetSum _ fun i _ => hint i i]
    simp [h]
  have hmean : ∫ ω, sampleMean (fun i => X i ω) ^ 2 ∂P = s / N := by
    have e : ∀ ω, sampleMean (fun i => X i ω) ^ 2
        = (∑ i, ∑ j, X i ω * X j ω) / (N : ℝ) ^ 2 := fun ω => by
      rw [sampleMean, div_pow, sq (∑ i, X i ω), sum_mul_sum]
    simp only [e]
    rw [integral_div, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    simp only [integral_finsetSum _ fun j _ => hint _ j, h, sum_ite_eq, mem_univ, ite_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hm : MemLp (fun ω => sampleMean (fun i => X i ω)) 2 P := by
    simp only [sampleMean, div_eq_mul_inv]
    exact (memLp_finsetSum _ fun i _ => hX i).mul_const _
  simp only [sum_sq_cooled]
  rw [integral_sub (integrable_finsetSum _ fun i _ => (hX i).integrable_sq)
    (hm.integrable_sq.const_mul _), integral_const_mul, hmean, hsq]
  field_simp

/-- Independent particles with mean zero and equal variance are uncorrelated in this sense. -/
theorem uncorrelated_of_iIndepFun (hX : ∀ i, MemLp (X i) 2 P) (hind : iIndepFun X P)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hs : ∀ i, ∫ ω, X i ω ^ 2 ∂P = s) (i j : Fin N) :
    ∫ ω, X i ω * X j ω ∂P = if i = j then s else 0 := by
  split_ifs with h
  · subst h
    simp only [← sq, hs]
  · rw [(hind.indepFun h).integral_fun_mul_eq_mul_integral (hX i).aestronglyMeasurable
      (hX j).aestronglyMeasurable, h0, zero_mul]

/-- **The best gain is `g = 1`**: the factor is smallest there, `1 - 1/N`; it exceeds one for
`g > 2` (and `g < 0`). -/
theorem cooling_factor_min (hN : 0 < N) (g : ℝ) :
    1 - 1 / (N : ℝ) ≤ 1 - (2 * g - g ^ 2) / N ∧
      (1 - (2 * g - g ^ 2) / N = 1 - 1 / (N : ℝ) ↔ g = 1) ∧
      (2 < g → 1 < 1 - (2 * g - g ^ 2) / N) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have : 2 * g - g ^ 2 ≤ 1 := by nlinarith [sq_nonneg (g - 1)]
    gcongr
  · have h1 := (div_left_inj₀ hN'.ne').1 (sub_right_injective h)
    have h2 : (g - 1) ^ 2 = 0 := by linear_combination -h1
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 h2)
  · rw [h]
    norm_num
  · have : (2 * g - g ^ 2) / N < 0 := div_neg_of_neg_of_pos (by nlinarith) hN'
    linarith

/-- **Repeated cooling**: if at each step a new sample of uncorrelated particles is drawn whose
variance `v n` is the mean square left by the step before, then
`v n = (1 - (2g - g²)/N)ⁿ v 0`. -/
theorem variance_after_steps (hN : 0 < N) {Y : ℕ → Fin N → Ω → ℝ} {v : ℕ → ℝ}
    (hY : ∀ n i, MemLp (Y n i) 2 P)
    (h : ∀ n i j, ∫ ω, Y n i ω * Y n j ω ∂P = if i = j then v n else 0)
    (hstep : ∀ n, v (n + 1) = (∫ ω, ∑ i, cooled g (fun i => Y n i ω) i ^ 2 ∂P) / N) (n : ℕ) :
    v n = (1 - (2 * g - g ^ 2) / N) ^ n * v 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  induction n with
  | zero => simp
  | succ n ih =>
    have hsq : ∫ ω, ∑ i, Y n i ω ^ 2 ∂P = N * v n := by
      have hint : ∀ i, Integrable (fun ω => Y n i ω * Y n i ω) P := fun i =>
        (hY n i).integrable_mul (hY n i)
      simp only [sq]
      rw [integral_finsetSum _ fun i _ => hint i]
      simp [h]
    rw [hstep, integral_sum_sq_cooled (hY n) (h n), hsq,
      pow_succ' (1 - (2 * g - g ^ 2) / (N : ℝ)), mul_assoc, ← ih,
      mul_left_comm, mul_div_cancel_left₀ _ hN']

end PhysicsMath.Electromagnetism.ParticleBeams
