module

public import PhysicsMath.Mathematics.GaussianTail
public import PhysicsMath.StatisticalMechanics.SpinGlasses.SherringtonKirkpatrick

/-!
# Guerra's replica-symmetric bound

For every `q ≥ 0`, every number of spins and every `β`, `h`,

`p_N(β, h) ≤ log 2 + E log cosh(β √q z + h) + (β² / 4) (1 - q)²`,

with a standard Gaussian `z`. The proof interpolates between the model of Sherrington and
Kirkpatrick and independent spins in independent Gaussian fields `√q z i`; the difference of the
two sides is `β² / 4` times an average of `(R - q)²`, where `R` is the overlap of two copies.

The right side at a stationary `q` is the *replica-symmetric solution* of Sherrington and
Kirkpatrick. It is an upper bound for `p` (a lower bound for the free energy); the true value of
`p` is given by Parisi's formula (Talagrand), which is **not** proved here. The bound shows that
the annealed value `log 2 + β² / 4` is wrong at low temperature.

## Physical assumptions
No new postulate, see `SherringtonKirkpatrick.lean`.

## Not covered
The stationarity condition for `q`, broken replica symmetry, Parisi's formula.

## Main results
- `skPressure_le_replicaSymmetric`, `skLimit_le_replicaSymmetric`: Guerra's bound
- `skLimit_lt_annealed`: `p(β, 0) < log 2 + β² / 4` for `β > 4`

## References
- D. Sherrington, S. Kirkpatrick, *Solvable model of a spin-glass*, Phys. Rev. Lett. **35**, 1792
  (1975)
- F. Guerra, *Broken replica symmetry bounds in the mean field spin glass model*, Commun. Math.
  Phys. **233**, 1 (2003)
- G. Parisi, *Infinite number of order parameters for spin-glasses*, Phys. Rev. Lett. **43**, 1754
  (1979)
- M. Talagrand, *The Parisi formula*, Ann. Math. **163**, 221 (2006)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.SpinGlasses

/-- The replica-symmetric expression `log 2 + E log cosh(β √q z + h) + (β² / 4) (1 - q)²`. -/
noncomputable def skReplicaSymmetric (β h q : ℝ) : ℝ :=
  log 2 + (∫ z, log (cosh (β * √q * z + h)) ∂gaussianReal 0 1) + β ^ 2 / 4 * (1 - q) ^ 2

theorem log_cosh_nonneg (x : ℝ) : 0 ≤ log (cosh x) := log_nonneg (one_le_cosh x)

theorem log_cosh_le_abs (x : ℝ) : log (cosh x) ≤ |x| := by
  rw [log_le_iff_le_exp (cosh_pos x), ← cosh_abs, cosh_eq]
  have : exp (-|x|) ≤ exp |x| := exp_le_exp.2 (by linarith [abs_nonneg x])
  linarith

theorem integrable_log_cosh (a h : ℝ) :
    Integrable (fun z => log (cosh (a * z + h))) (gaussianReal 0 1) := by
  have hz : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable (by norm_num)).abs
  refine ((hz.const_mul |a|).add (integrable_const |h|)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun z => ?_)
  rw [norm_of_nonneg (log_cosh_nonneg _), Pi.add_apply, ← abs_mul]
  exact (log_cosh_le_abs _).trans (abs_add_le _ _)

/-- The coefficients of independent Gaussian fields `β √q z i` on the spins. -/
private noncomputable def fieldCoeff (β q : ℝ) {N : ℕ} (σ : Fin N → ℤˣ) (i : Fin N) : ℝ :=
  β * √q * signValue (σ i)

/-- Independent spins in random fields. -/
private theorem gaussianLogSum_fieldCoeff (N : ℕ) (β h q : ℝ) :
    gaussianLogSum (skWeight (V := Fin N) h) (fieldCoeff β q)
      = N * (log 2 + ∫ z, log (cosh (β * √q * z + h)) ∂gaussianReal 0 1) := by
  have hZ : ∀ g : Fin N → ℝ, log (expSum (skWeight h) (fieldCoeff β q) g)
      = ∑ i, (log 2 + log (cosh (β * √q * g i + h))) := by
    intro g
    have : expSum (skWeight h) (fieldCoeff β q) g
        = ∏ i, 2 * cosh (β * √q * g i + h) := by
      rw [← sum_exp_sum_signValue]
      refine sum_congr rfl fun σ _ => ?_
      rw [skWeight, ← exp_add, mul_sum, ← sum_add_distrib]
      refine congrArg exp (sum_congr rfl fun i _ => ?_)
      rw [fieldCoeff]
      ring
    rw [this, log_prod fun i _ => (mul_pos two_pos (cosh_pos _)).ne']
    exact sum_congr rfl fun i _ => log_mul two_ne_zero (cosh_pos _).ne'
  have hint : Integrable (fun z => log 2 + log (cosh (β * √q * z + h))) (gaussianReal 0 1) :=
    (integrable_const _).add (integrable_log_cosh _ _)
  have h1 : ∀ i : Fin N, Integrable (fun g : Fin N → ℝ => log 2 + log (cosh (β * √q * g i + h)))
      (stdGaussianPi (Fin N)) := fun i =>
    (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i).integrable_comp_of_integrable
      hint
  have h2 : ∀ i : Fin N, ∫ g : Fin N → ℝ, (log 2 + log (cosh (β * √q * g i + h)))
        ∂stdGaussianPi (Fin N)
      = log 2 + ∫ z, log (cosh (β * √q * z + h)) ∂gaussianReal 0 1 := fun i => by
    rw [integral_comp_eval (μ := fun _ : Fin N => gaussianReal 0 1) (i := i)
      (f := fun z => log 2 + log (cosh (β * √q * z + h))) hint.aestronglyMeasurable,
      integral_add (integrable_const _) (integrable_log_cosh _ _), integral_const, probReal_univ,
      one_smul]
  simp only [gaussianLogSum, hZ]
  rw [integral_finsetSum _ fun i _ => h1 i]
  simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Guerra's bound**: `p_N(β, h) ≤ log 2 + E log cosh(β √q z + h) + (β² / 4) (1 - q)²` for
every `q ≥ 0` and every `N`. -/
theorem skPressure_le_replicaSymmetric (N : ℕ) (β h : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    skPressure N β h ≤ skReplicaSymmetric β h q := by
  rcases N.eq_zero_or_pos with rfl | hN
  · have h1 := log_nonneg (x := 2) one_le_two
    have h2 : 0 ≤ ∫ z, log (cosh (β * √q * z + h)) ∂gaussianReal 0 1 :=
      integral_nonneg fun z => log_cosh_nonneg _
    simp only [skPressure, CharP.cast_eq_zero, div_zero, skReplicaSymmetric]
    positivity
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hD : ∀ σ τ : Fin N → ℤˣ,
      gaussianCov (fieldCoeff β q) σ τ = β ^ 2 * q * overlapSum σ τ := by
    intro σ τ
    rw [gaussianCov, overlapSum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [fieldCoeff, fieldCoeff]
    linear_combination (β ^ 2 * signValue (σ i) * signValue (τ i)) * sq_sqrt hq
  have key := gaussianLogSum_sub_le (w := skWeight (V := Fin N) h) (skWeight_pos h)
    (a := skCoeff β) (b := fieldCoeff β q) (d := β ^ 2 * N / 2 - β ^ 2 * q * N)
    (e := -(β ^ 2 * q ^ 2 * N / 2)) (fun σ => by
      rw [gaussianCov_skCoeff_self, hD, overlapSum_self, Fintype.card_fin]) (fun σ τ => by
      rw [gaussianCov_skCoeff, hD, Fintype.card_fin]
      -- the difference is `β² / (2 N)` times the square `(N R - N q)²`, minus a constant
      have h0 : 0 ≤ β ^ 2 / (2 * N) * (overlapSum σ τ - q * N) ^ 2 := by positivity
      have e : β ^ 2 / (2 * N) * (overlapSum σ τ - q * N) ^ 2
          = β ^ 2 / (2 * N) * overlapSum σ τ ^ 2 - β ^ 2 * q * overlapSum σ τ
            + β ^ 2 * q ^ 2 * N / 2 := by
        field_simp
        ring
      linarith)
  rw [gaussianLogSum_fieldCoeff] at key
  rw [skPressure, div_le_iff₀ hN', skReplicaSymmetric]
  linear_combination key

/-- Guerra's bound in the thermodynamic limit. -/
theorem skLimit_le_replicaSymmetric (β h : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    skLimit β h ≤ skReplicaSymmetric β h q :=
  ciSup_le fun N => skPressure_le_replicaSymmetric N β h hq

/-- **The annealed value is wrong at low temperature**: without a field, `p(β, 0)` is smaller
than `log 2 + β² / 4` for `β > 4`. -/
theorem skLimit_lt_annealed {β : ℝ} (hβ : 4 < β) : skLimit β 0 < log 2 + β ^ 2 / 4 := by
  have h := skLimit_le_replicaSymmetric β 0 (q := 1) zero_le_one
  have hz : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable (by norm_num)).abs
  have hint : ∫ z, log (cosh (β * √1 * z + 0)) ∂gaussianReal 0 1 ≤ β := by
    refine (integral_mono (integrable_log_cosh _ _) (hz.const_mul β) fun z => ?_).trans ?_
    · refine (log_cosh_le_abs _).trans_eq ?_
      rw [sqrt_one, mul_one, add_zero, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < β)]
    · rw [integral_const_mul]
      exact mul_le_of_le_one_right (by linarith) integral_abs_gaussianReal_le_one
  rw [skReplicaSymmetric, sub_self] at h
  have : β < β ^ 2 / 4 := by nlinarith
  linarith

end PhysicsMath.StatisticalMechanics.SpinGlasses
