module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.HarmonicIntegrals
public import PhysicsMath.Mathematics.MomentDetermination

/-!
# The evolution of the quarks with the resolution

A quark of momentum fraction `y` radiates a gluon and keeps the fraction `z` of its momentum at
the rate `P(z) dz dτ`, `P(z) = C_F (1+z²)/(1-z)`, `C_F = 4/3`, `dτ = (α_s/2π) d ln Q²`
(Gribov and Lipatov; Altarelli and Parisi). The balance of gain and loss of a density `q_τ` of a
quark number on `[0, 1]`, such as `q - q̄`, is for every test function `φ` that is `C¹` on `[0, 1]`

`d/dτ ∫ φ dq_τ = ∫ dq_τ(y) ∫₀¹ P(z) (φ(zy) - φ(y)) dz`.

The integral over `z` exists although `P` is not integrable: what is usually written as the
"plus prescription" is nothing but the loss term. The density is a signed measure, written as the
difference of two finite positive measures `μ_τ - ν_τ`; a positive density has `ν = 0`.

The number of quarks is conserved and the moments `M_n = ∫ x^{n-1} dq` obey `M_n' = -γ_n M_n` with
`γ_n = C_F (2 H_n - 3/2 - 1/(n(n+1)))`: `γ_1 = 0`, strictly increasing, so all moments `n ≥ 2`
of a positive density decrease and the quarks move to smaller `x`.

## Physical assumptions
The rate `P(z)` of the branching (input; `SplittingAmplitude.lean` derives it from the amplitude
of first order) and that the branchings happen independently, at the rate that the equation states.

## Main definitions
- `colourFactor`, `splittingKernel`, `splittingOperator`
- `IsQuarkEvolution μ ν`: the equation of evolution
- `quarkMoment`, `anomalousDimension`

## Main results
- `IsQuarkEvolution.number_eq`: the number of quarks is conserved
- `IsQuarkEvolution.moment_eq`: **`M_n(τ) = M_n(0) e^{-γ_n τ}`**
- `anomalousDimension_one`, `anomalousDimension_strictMono`

## Not covered
The derivation of the equation from field theory, gluons (see `QuarksGluons.lean`), higher orders.

## References
- G. Altarelli, G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126, 298 (1977)
- D. J. Gross, F. Wilczek, *Asymptotically free gauge theories. II*, Phys. Rev. D 9, 980 (1974)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped Topology NNReal

/-- `C_F = 4/3` for three colours (`ColourFactor.lean`). -/
noncomputable def colourFactor : ℝ := 4 / 3

/-- The rate `P(z) = C_F (1+z²)/(1-z)` of the branching `q → q + g`, quark with the fraction
`z`. -/
noncomputable def splittingKernel (z : ℝ) : ℝ := colourFactor * (1 + z ^ 2) / (1 - z)

/-- `∫₀¹ P(z) (φ(zy) - φ(y)) dz`: gain minus loss. -/
noncomputable def splittingOperator (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in Ioo (0 : ℝ) 1, splittingKernel z * (φ (z * y) - φ y)

variable {μ ν : ℝ → Measure ℝ} {φ : ℝ → ℝ} {τ : ℝ}

/-! ### The operator -/

private theorem mul_mem_unit {z y : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    z * y ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hz.1.le hy.1, (mul_le_mul hz.2.le hy.2 hy.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem measurable_splittingKernel : Measurable splittingKernel := by
  unfold splittingKernel
  fun_prop

/-- For a Lipschitz function the integrand is bounded. -/
theorem abs_splittingKernel_mul_sub_le {K : ℝ≥0} (h : LipschitzWith K φ) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    |splittingKernel z * (φ (z * y) - φ y)| ≤ 2 * colourFactor * K * |y| := by
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have h2 : |φ (z * y) - φ y| ≤ K * ((1 - z) * |y|) := by
    have := h.dist_le_mul (z * y) y
    rw [Real.dist_eq, Real.dist_eq] at this
    refine this.trans_eq ?_
    rw [show z * y - y = -((1 - z) * y) by ring, abs_neg, abs_mul, abs_of_pos h1]
  have hk : 0 ≤ splittingKernel z := by
    unfold splittingKernel colourFactor
    positivity
  rw [abs_mul, abs_of_nonneg hk]
  refine (mul_le_mul_of_nonneg_left h2 hk).trans ?_
  have e : splittingKernel z * (K * ((1 - z) * |y|))
      = (1 + z ^ 2) * (colourFactor * K * |y|) := by
    unfold splittingKernel
    field_simp
  rw [e]
  have hz2 : z ^ 2 ≤ 1 := pow_le_one₀ hz.1.le hz.2.le
  have h0 : 0 ≤ colourFactor * K * |y| := by
    unfold colourFactor
    positivity
  calc (1 + z ^ 2) * (colourFactor * K * |y|) ≤ 2 * (colourFactor * K * |y|) := by
        exact mul_le_mul_of_nonneg_right (by linarith) h0
    _ = 2 * colourFactor * K * |y| := by ring

/-- For a Lipschitz function the integral over `z` exists. -/
theorem integrableOn_splitting {K : ℝ≥0} (h : LipschitzWith K φ) (y : ℝ) :
    IntegrableOn (fun z => splittingKernel z * (φ (z * y) - φ y)) (Ioo 0 1) := by
  refine Measure.integrableOn_of_bounded (M := 2 * colourFactor * K * |y|)
    measure_Ioo_lt_top.ne ?_ ?_
  · have := h.continuous.measurable
    exact (measurable_splittingKernel.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_eq_abs]
    exact abs_splittingKernel_mul_sub_le h hz y

theorem continuous_splittingOperator {K : ℝ≥0} (h : LipschitzWith K φ) :
    Continuous (splittingOperator φ) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  refine continuousAt_of_dominated (bound := fun _ => 2 * colourFactor * K * (|y₀| + 1))
    (Eventually.of_forall fun y => (integrableOn_splitting h y).aestronglyMeasurable) ?_
    (integrable_const _) (Eventually.of_forall fun z => ?_)
  · filter_upwards [Metric.ball_mem_nhds y₀ one_pos] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_eq_abs]
    refine (abs_splittingKernel_mul_sub_le h hz y).trans ?_
    rw [Metric.mem_ball, Real.dist_eq] at hy
    refine mul_le_mul_of_nonneg_left ?_ (by unfold colourFactor; positivity)
    have := abs_sub_abs_le_abs_sub y y₀
    linarith
  · have := h.continuous
    exact (by fun_prop : Continuous fun y => splittingKernel z * (φ (z * y) - φ y)).continuousAt

/-- A function that is `C¹` on `[0, 1]` agrees there with a Lipschitz function. -/
theorem exists_lipschitzWith_eqOn (h : ContDiffOn ℝ 1 φ (Icc 0 1)) :
    ∃ (Φ : ℝ → ℝ) (K : ℝ≥0), LipschitzWith K Φ ∧ EqOn Φ φ (Icc 0 1) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  obtain ⟨Φ, hΦ, he⟩ := hK.extend_real
  exact ⟨Φ, K, hΦ, he.symm⟩

/-- On `[0, 1]` the operator only sees the values of the function there. -/
theorem splittingOperator_eqOn {Φ : ℝ → ℝ} (h : EqOn Φ φ (Icc 0 1)) :
    EqOn (splittingOperator Φ) (splittingOperator φ) (Icc 0 1) := by
  intro y hy
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  simp only [h (mul_mem_unit hz hy), h hy]

/-- The operator of a `C¹` function is continuous on `[0, 1]`. -/
theorem continuousOn_splittingOperator (h : ContDiffOn ℝ 1 φ (Icc 0 1)) :
    ContinuousOn (splittingOperator φ) (Icc 0 1) := by
  obtain ⟨Φ, K, hΦ, he⟩ := exists_lipschitzWith_eqOn h
  exact (continuous_splittingOperator hΦ).continuousOn.congr (splittingOperator_eqOn he).symm

/-! ### The equation of evolution -/

/-- **The equation of evolution** of a density of a quark number, the signed measure
`μ_τ - ν_τ` on `[0, 1]`, for the times `τ ≥ 0`. -/
structure IsQuarkEvolution (μ ν : ℝ → Measure ℝ) : Prop where
  /-- Both measures are finite … -/
  finite_pos : ∀ τ, IsFiniteMeasure (μ τ)
  /-- … both of them. -/
  finite_neg : ∀ τ, IsFiniteMeasure (ν τ)
  /-- The momentum fractions lie in `[0, 1]`. -/
  supported_pos : ∀ τ, ∀ᵐ x ∂μ τ, x ∈ Icc (0 : ℝ) 1
  /-- The momentum fractions lie in `[0, 1]`. -/
  supported_neg : ∀ τ, ∀ᵐ x ∂ν τ, x ∈ Icc (0 : ℝ) 1
  /-- The balance of gain and loss. -/
  evolves : ∀ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ (Icc 0 1) → ∀ τ ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun τ => (∫ x, φ x ∂μ τ) - ∫ x, φ x ∂ν τ)
      ((∫ x, splittingOperator φ x ∂μ τ) - ∫ x, splittingOperator φ x ∂ν τ) (Ici 0) τ

/-- The moment `M_n = ∫ x^{n-1} dq`. -/
noncomputable def quarkMoment (μ ν : ℝ → Measure ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  (∫ x, x ^ (n - 1) ∂μ τ) - ∫ x, x ^ (n - 1) ∂ν τ

/-- `γ_n = C_F (2 H_n - 3/2 - 1/(n(n+1)))`. -/
noncomputable def anomalousDimension (n : ℕ) : ℝ :=
  colourFactor * (2 * (harmonic n : ℝ) - 3 / 2 - 1 / (n * (n + 1)))

private theorem harmonic_succ_real (n : ℕ) :
    (harmonic (n + 1) : ℝ) = harmonic n + 1 / ((n : ℝ) + 1) := by
  rw [harmonic_succ]
  push_cast
  rw [one_div]

/-- The operator of `x^m` is `-γ_{m+1} x^m`. -/
theorem splittingOperator_pow (m : ℕ) (y : ℝ) :
    splittingOperator (fun x => x ^ m) y = -anomalousDimension (m + 1) * y ^ m := by
  have h : splittingOperator (fun x => x ^ m) y
      = (-colourFactor * y ^ m)
        * ∫ z in (0 : ℝ)..1, (1 + z ^ 2) * (1 - z ^ m) / (1 - z) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
    simp only [splittingKernel, mul_pow]
    ring
  have e : anomalousDimension (m + 1)
      = colourFactor * ((harmonic m : ℝ) + (harmonic (m + 2) : ℝ) - 3 / 2) := by
    unfold anomalousDimension
    rw [harmonic_succ_real (m + 1), harmonic_succ_real m]
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [h, integral_one_add_sq_mul_one_sub_pow_div, e]
  ring

/-- `γ_1 = 0`. -/
theorem anomalousDimension_one : anomalousDimension 1 = 0 := by
  norm_num [anomalousDimension, harmonic, colourFactor]

theorem anomalousDimension_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    anomalousDimension n < anomalousDimension (n + 1) := by
  unfold anomalousDimension colourFactor
  rw [harmonic_succ_real]
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  have h1 : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1)) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- **The anomalous dimensions increase** with `n ≥ 1`. -/
theorem anomalousDimension_strictMono : StrictMono fun n => anomalousDimension (n + 1) :=
  strictMono_nat_of_lt_succ fun n => anomalousDimension_lt_succ (Nat.le_add_left 1 n)

/-- `γ_n > 0` for `n ≥ 2`. -/
theorem anomalousDimension_pos {n : ℕ} (hn : 2 ≤ n) : 0 < anomalousDimension n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  rw [← anomalousDimension_one]
  exact anomalousDimension_strictMono (show 0 < m by lia)

/-! ### The moments -/

/-- A function on `[0, ∞)` with `f' = -c f` is an exponential. -/
theorem eq_mul_exp_of_hasDerivWithinAt {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (-c * f t) (Ici 0) t) (hτ : 0 ≤ τ) :
    f τ = f 0 * exp (-c * τ) := by
  set g : ℝ → ℝ := fun t => f t * exp (c * t) with hg
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) t := fun t ht => by
    have h := (hf t ht).mul (((hasDerivAt_id t).const_mul c).exp.hasDerivWithinAt (s := Ici 0))
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have h := constant_of_has_deriv_right_zero (f := g) (a := 0) (b := τ)
    (fun t ht => (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun t ht => (hd t ht.1).mono (Ici_subset_Ici.2 ht.1)) τ (right_mem_Icc.2 hτ)
  simp only [hg, mul_zero, exp_zero, mul_one] at h
  rw [← h, mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, mul_one]

/-- **The moments**: `dM_n/dτ = -γ_n M_n`. -/
theorem IsQuarkEvolution.hasDerivWithinAt_moment (h : IsQuarkEvolution μ ν) {n : ℕ}
    (hn : 1 ≤ n) (hτ : 0 ≤ τ) :
    HasDerivWithinAt (quarkMoment μ ν n)
      (-anomalousDimension n * quarkMoment μ ν n τ) (Ici 0) τ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have h1 := h.evolves (fun x => x ^ m) (contDiffOn_id.pow m) τ hτ
  simp only [splittingOperator_pow, integral_const_mul] at h1
  unfold quarkMoment
  simp only [Nat.add_sub_cancel]
  exact h1.congr_deriv (by ring)

/-- **`M_n(τ) = M_n(0) e^{-γ_n τ}`.** -/
theorem IsQuarkEvolution.moment_eq (h : IsQuarkEvolution μ ν) {n : ℕ} (hn : 1 ≤ n)
    (hτ : 0 ≤ τ) :
    quarkMoment μ ν n τ = quarkMoment μ ν n 0 * exp (-anomalousDimension n * τ) :=
  eq_mul_exp_of_hasDerivWithinAt (fun _ ht => h.hasDerivWithinAt_moment hn ht) hτ

/-- **The number of quarks is conserved.** -/
theorem IsQuarkEvolution.number_eq (h : IsQuarkEvolution μ ν) (hτ : 0 ≤ τ) :
    quarkMoment μ ν 1 τ = quarkMoment μ ν 1 0 := by
  rw [h.moment_eq le_rfl hτ, anomalousDimension_one, neg_zero, zero_mul, exp_zero, mul_one]

end PhysicsMath.ParticlePhysics.Partons
