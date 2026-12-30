module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt

/-!
# The neutrons that are left over

Neutrons turn into protons with the rate `ℓ` and back with `e^{-Q/T} ℓ` (detailed balance), so the
fraction `X` of neutrons obeys `Ẋ = ℓ (e^{-y}(1 - X) - X)`, `y = Q/T`. With
`ℓ = (a/(τ_n y⁵))(12 + 6y + y²)` and `H = H₁/y²`,
`X' = b (12 + 6y + y²) y⁻⁴ (e^{-y}(1 - X) - X)`, `b = a/(τ_n H₁)`. There is exactly one solution on
`(0, ∞)` with values in `[0, 1]`. It starts at `1/2`, stays above the equilibrium value
`1/(1 + e^y)` and ends at
`X_∞ = ∫₀^∞ e^{-y}(1 + e^{-y})⁻² e^{-K(y)} dy > 0`,
`K(y) = b [4/y³ + 3/y² + 1/y + (4/y³ + 1/y²) e^{-y}]`. `X_∞` decreases strictly with `b`, from `1/2`
to `0`: since `H₁ ∝ √g_*`, each further light particle raises the number of neutrons.

## Physical assumptions
- Detailed balance, from the equilibrium of the reactions
  (`StatisticalMechanics/ChemicalEquilibrium/MassAction.lean`).

## Inputs
The rate `ℓ` of Bernstein, Brown and Feinberg (equal temperatures of neutrinos and electrons,
Boltzmann's statistics), `T ∝ 1/a`, `H = H₁/y²` with `H₁ ∝ √g_*`. The decay of the neutron during
this time is left out (`Helium.lean` counts it afterwards).

## Main definitions
- `IsNeutronSolution`, `equilibriumNeutronFraction`, `freezeOutExponent`, `neutronFraction`,
  `neutronFreezeOut`

## Main results
- `isNeutronSolution_neutronFraction`, `neutronFraction_mem_Icc`, `IsNeutronSolution.eqOn`
- `tendsto_neutronFraction_zero`, `tendsto_neutronFraction_atTop`
- `strictAntiOn_neutronFreezeOut`, `tendsto_neutronFreezeOut_zero`,
  `tendsto_neutronFreezeOut_atTop`, `strictMonoOn_neutronFreezeOut_species`
- `hasDerivAt_neutronFraction_time`

## References
- C. Hayashi, *Proton-Neutron Concentration Ratio in the Expanding Universe at the Stages preceding
  the Formation of the Elements*, Prog. Theor. Phys. 5, 224 (1950)
- J. Bernstein, L. S. Brown, G. Feinberg, *Cosmological helium production simplified*, Rev. Mod.
  Phys. 61, 25 (1989)
- G. Steigman, D. N. Schramm, J. E. Gunn, *Cosmological limits to the number of massive leptons*,
  Phys. Lett. B 66, 202 (1977)
-/

@[expose] public section

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace PhysicsMath.Relativity.Cosmology

variable {b y : ℝ} {X X₁ X₂ : ℝ → ℝ}

/-- `X` solves `X' = b (12 + 6y + y²) y⁻⁴ (e^{-y}(1 - X) - X)` for `y > 0`. -/
def IsNeutronSolution (b : ℝ) (X : ℝ → ℝ) : Prop :=
  ∀ y ∈ Ioi (0 : ℝ), HasDerivAt X
    (b * (12 + 6 * y + y ^ 2) / y ^ 4 * (exp (-y) * (1 - X y) - X y)) y

/-- The neutron fraction `1/(1 + e^y)` in equilibrium, `y = Q/T`. -/
noncomputable def equilibriumNeutronFraction (y : ℝ) : ℝ := (1 + exp y)⁻¹

/-- `K(y)/b = 4/y³ + 3/y² + 1/y + (4/y³ + 1/y²) e^{-y}`. -/
noncomputable def freezeOutExponent (y : ℝ) : ℝ :=
  4 / y ^ 3 + 3 / y ^ 2 + 1 / y + (4 / y ^ 3 + 1 / y ^ 2) * exp (-y)

/-- Minus the derivative of the equilibrium fraction, `e^{-y}/(1 + e^{-y})²`. -/
private noncomputable def weight (y : ℝ) : ℝ := exp (-y) / (1 + exp (-y)) ^ 2

/-- The solution of the equation, `X = X_eq + ∫₀^y e^{-s}(1 + e^{-s})⁻² e^{-(K(s) - K(y))} ds`. -/
noncomputable def neutronFraction (b y : ℝ) : ℝ :=
  equilibriumNeutronFraction y
    + ∫ s in (0 : ℝ)..y,
      exp (-s) / (1 + exp (-s)) ^ 2 * exp (-(b * (freezeOutExponent s - freezeOutExponent y)))

/-- The neutron fraction that is left over,
`X_∞ = ∫₀^∞ e^{-y}(1 + e^{-y})⁻² e^{-K(y)} dy`. -/
noncomputable def neutronFreezeOut (b : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), exp (-y) / (1 + exp (-y)) ^ 2 * exp (-(b * freezeOutExponent y))

private theorem continuous_weight : Continuous weight := by
  unfold weight
  exact (continuous_neg.rexp).div ((continuous_const.add continuous_neg.rexp).pow 2)
    fun y => by positivity

private theorem weight_pos (y : ℝ) : 0 < weight y := by
  unfold weight
  positivity

private theorem hasDerivAt_equilibrium (y : ℝ) :
    HasDerivAt equilibriumNeutronFraction (-weight y) y := by
  have h := ((hasDerivAt_exp y).const_add 1).inv (by positivity)
  refine h.congr_deriv ?_
  rw [weight, exp_neg]
  have := (exp_pos y).ne'
  field_simp
  ring

private theorem equilibrium_zero : equilibriumNeutronFraction 0 = 1 / 2 := by
  norm_num [equilibriumNeutronFraction]

/-- The equilibrium fraction vanishes at low temperature. -/
theorem tendsto_equilibriumNeutronFraction_atTop :
    Tendsto equilibriumNeutronFraction atTop (𝓝 0) :=
  (tendsto_atTop_add_const_left _ 1 tendsto_exp_atTop).inv_tendsto_atTop

private theorem integral_weight (y : ℝ) :
    ∫ s in (0 : ℝ)..y, weight s = 1 / 2 - equilibriumNeutronFraction y := by
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := y)
    (f := fun s => -equilibriumNeutronFraction s) (f' := weight)
    (fun s _ => (hasDerivAt_equilibrium s).neg.congr_deriv (neg_neg _))
    (continuous_weight.intervalIntegrable _ _)
  rw [h, equilibrium_zero]
  ring

/-- Minus the derivative of the equilibrium fraction is continuous. -/
theorem continuous_equilibriumNeutronDensity :
    Continuous fun y : ℝ => exp (-y) / (1 + exp (-y)) ^ 2 :=
  continuous_weight

/-- What minus the derivative adds up to beyond `t` is the equilibrium fraction at `t`. -/
theorem integral_Ioi_equilibriumNeutronDensity (t : ℝ) :
    IntegrableOn (fun y => exp (-y) / (1 + exp (-y)) ^ 2) (Ioi t) ∧
      ∫ y in Ioi t, exp (-y) / (1 + exp (-y)) ^ 2 = equilibriumNeutronFraction t := by
  have hd : ∀ s ∈ Ici t,
      HasDerivAt (fun s => -equilibriumNeutronFraction s) (weight s) s := fun s _ =>
    (hasDerivAt_equilibrium s).neg.congr_deriv (neg_neg _)
  have hl : Tendsto (fun s => -equilibriumNeutronFraction s) atTop (𝓝 0) := by
    simpa using tendsto_equilibriumNeutronFraction_atTop.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun s _ => (weight_pos s).le) hl, ?_⟩
  change ∫ s in Ioi t, weight s = _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun s _ => (weight_pos s).le) hl, zero_sub,
    neg_neg]

private theorem freezeOutExponent_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ freezeOutExponent y := by
  unfold freezeOutExponent
  positivity

private theorem freezeOutExponent_pos {y : ℝ} (hy : 0 < y) : 0 < freezeOutExponent y := by
  unfold freezeOutExponent
  positivity

private theorem hasDerivAt_freezeOutExponent {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt freezeOutExponent (-((12 + 6 * y + y ^ 2) / y ^ 4 * (1 + exp (-y)))) y := by
  have h3 := (hasDerivAt_const y (4 : ℝ)).fun_div (hasDerivAt_pow 3 y) (pow_ne_zero 3 hy)
  have h2 := (hasDerivAt_const y (3 : ℝ)).fun_div (hasDerivAt_pow 2 y) (pow_ne_zero 2 hy)
  have h1 := (hasDerivAt_const y (1 : ℝ)).fun_div (hasDerivAt_id y) hy
  have h4 := (hasDerivAt_const y (1 : ℝ)).fun_div (hasDerivAt_pow 2 y) (pow_ne_zero 2 hy)
  have h := ((h3.fun_add h2).fun_add h1).fun_add ((h3.fun_add h4).fun_mul (hasDerivAt_neg y).exp)
  refine h.congr_deriv ?_
  simp only [id_eq]
  push_cast
  field_simp
  ring

private theorem tendsto_freezeOutExponent_zero :
    Tendsto freezeOutExponent (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : (0 : ℝ) < y := hy
  have h : 0 ≤ 4 / y ^ 3 + 3 / y ^ 2 + (4 / y ^ 3 + 1 / y ^ 2) * exp (-y) := by positivity
  rw [freezeOutExponent, inv_eq_one_div]
  linarith

private theorem tendsto_freezeOutExponent_atTop :
    Tendsto freezeOutExponent atTop (𝓝 0) := by
  have h : ∀ n : ℕ, n ≠ 0 → ∀ c : ℝ, Tendsto (fun y : ℝ => c / y ^ n) atTop (𝓝 0) :=
    fun n hn c => tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn)
  have h1 : Tendsto (fun y : ℝ => 1 / y) atTop (𝓝 0) := by
    simpa using h 1 one_ne_zero 1
  have := (((h 3 (by norm_num) 4).add (h 2 (by norm_num) 3)).add h1).add
    (((h 3 (by norm_num) 4).add (h 2 (by norm_num) 1)).mul tendsto_exp_neg_atTop_nhds_zero)
  simp only [mul_zero, add_zero] at this
  exact this

private theorem measurable_freezeOutExponent : Measurable freezeOutExponent := by
  unfold freezeOutExponent
  fun_prop

/-- `κ` decreases: the exchange of neutrons and protons ends. -/
theorem antitoneOn_freezeOutExponent : AntitoneOn freezeOutExponent (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (f' := fun y => -((12 + 6 * y + y ^ 2) / y ^ 4 * (1 + exp (-y))))
    (fun y hy => (hasDerivAt_freezeOutExponent (ne_of_gt hy)).continuousAt.continuousWithinAt)
    (fun y hy => ?_) fun y hy => ?_
  all_goals
    rw [interior_Ioi] at hy
    have hy0 : (0 : ℝ) < y := hy
  · exact (hasDerivAt_freezeOutExponent hy0.ne').hasDerivWithinAt
  · exact neg_nonpos.2 (by positivity)

/-- Minus the derivative of the equilibrium fraction. -/
theorem hasDerivAt_equilibriumNeutronFraction (y : ℝ) :
    HasDerivAt equilibriumNeutronFraction (-(exp (-y) / (1 + exp (-y)) ^ 2)) y :=
  hasDerivAt_equilibrium y

/-- The integrand `e^{-s}(1 + e^{-s})⁻² e^{-b κ(s)}`. -/
private noncomputable def damped (b s : ℝ) : ℝ := weight s * exp (-(b * freezeOutExponent s))

private theorem norm_damped_le (hb : 0 ≤ b) {s : ℝ} (hs : 0 ≤ s) : ‖damped b s‖ ≤ weight s := by
  rw [damped, norm_of_nonneg (mul_nonneg (weight_pos s).le (exp_pos _).le)]
  refine mul_le_of_le_one_right (weight_pos s).le (exp_le_one_iff.2 ?_)
  exact neg_nonpos.2 (mul_nonneg hb (freezeOutExponent_nonneg hs))

private theorem aestronglyMeasurable_damped (b : ℝ) (μ : Measure ℝ) :
    AEStronglyMeasurable (damped b) μ :=
  (continuous_weight.measurable.mul
    ((measurable_freezeOutExponent.const_mul b).neg.exp)).aestronglyMeasurable

private theorem integrableOn_damped (hb : 0 ≤ b) : IntegrableOn (damped b) (Ioi 0) :=
  (integral_Ioi_equilibriumNeutronDensity 0).1.mono' (aestronglyMeasurable_damped _ _)
    ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun _ hs => norm_damped_le hb (le_of_lt hs)))

/-- The integrand of `neutronFreezeOut` is integrable. -/
theorem integrableOn_neutronFreezeOut (hb : 0 ≤ b) :
    IntegrableOn (fun y => exp (-y) / (1 + exp (-y)) ^ 2 * exp (-(b * freezeOutExponent y)))
      (Ioi 0) :=
  integrableOn_damped hb

private theorem intervalIntegrable_damped (hb : 0 ≤ b) (hy : 0 ≤ y) :
    IntervalIntegrable (damped b) volume 0 y :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).2
    ((integrableOn_damped hb).mono_set Ioc_subset_Ioi_self)

private theorem neutronFraction_eq (b y : ℝ) :
    neutronFraction b y = equilibriumNeutronFraction y
      + exp (b * freezeOutExponent y) * ∫ s in (0 : ℝ)..y, damped b s := by
  rw [neutronFraction, ← intervalIntegral.integral_const_mul]
  refine congrArg _ (integral_congr fun s _ => ?_)
  rw [damped, weight, mul_left_comm, ← exp_add]
  ring_nf

/-- **`neutronFraction` solves the equation.** -/
theorem isNeutronSolution_neutronFraction (hb : 0 ≤ b) :
    IsNeutronSolution b (neutronFraction b) := by
  intro y hy
  have hy0 : (0 : ℝ) < y := hy
  have hc : ContinuousAt (damped b) y := by
    unfold damped
    exact continuous_weight.continuousAt.mul
      (((hasDerivAt_freezeOutExponent hy0.ne').continuousAt.const_mul b).neg.rexp)
  have hF : HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, damped b s) (damped b y) y := by
    refine integral_hasDerivAt_right (intervalIntegrable_damped hb hy0.le) ?_ hc
    exact (continuous_weight.measurable.mul
      ((measurable_freezeOutExponent.const_mul b).neg.exp)).stronglyMeasurable
      |>.stronglyMeasurableAtFilter
  have h := (hasDerivAt_equilibrium y).fun_add
    ((((hasDerivAt_freezeOutExponent hy0.ne').const_mul b).exp).fun_mul hF)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall (neutronFraction_eq b))).congr_deriv ?_
  have e : exp (b * freezeOutExponent y) * damped b y = weight y := by
    rw [damped, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hq : exp (-y) * (1 - neutronFraction b y) - neutronFraction b y
      = (1 + exp (-y)) * (equilibriumNeutronFraction y - neutronFraction b y) := by
    have h1 : (1 + exp (-y)) * equilibriumNeutronFraction y = exp (-y) := by
      rw [equilibriumNeutronFraction, exp_neg]
      have := (exp_pos y).ne'
      field_simp
      ring
    linear_combination -h1
  rw [e, hq, neutronFraction_eq]
  ring

/-- **The fraction stays between the equilibrium value and `1/2`.** -/
theorem neutronFraction_mem_Icc (hb : 0 ≤ b) (hy : 0 ≤ y) :
    neutronFraction b y ∈ Icc (equilibriumNeutronFraction y) (1 / 2) := by
  rw [neutronFraction_eq]
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..y, damped b s :=
    integral_nonneg hy fun s _ => mul_nonneg (weight_pos s).le (exp_pos _).le
  refine ⟨le_add_of_nonneg_right (mul_nonneg (exp_pos _).le h0), ?_⟩
  have h : exp (b * freezeOutExponent y) * ∫ s in (0 : ℝ)..y, damped b s
      ≤ ∫ s in (0 : ℝ)..y, weight s := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on_of_le_Ioo hy ((intervalIntegrable_damped hb hy).const_mul _)
      (continuous_weight.intervalIntegrable _ _) fun s hs => ?_
    have hs0 : 0 < s := hs.1
    have hle : freezeOutExponent y ≤ freezeOutExponent s :=
      antitoneOn_freezeOutExponent hs0 (hs0.trans hs.2) hs.2.le
    rw [damped, mul_left_comm, ← exp_add]
    refine mul_le_of_le_one_right (weight_pos s).le (exp_le_one_iff.2 ?_)
    have := mul_le_mul_of_nonneg_left hle hb
    linarith
  rw [integral_weight] at h
  linarith

/-- **The fraction stays above its equilibrium value.** -/
theorem equilibriumNeutronFraction_lt_neutronFraction (hb : 0 ≤ b) (hy : 0 < y) :
    equilibriumNeutronFraction y < neutronFraction b y := by
  rw [neutronFraction_eq]
  refine lt_add_of_pos_right _ (mul_pos (exp_pos _) ?_)
  exact intervalIntegral_pos_of_pos (intervalIntegrable_damped hb hy.le)
    (fun s => mul_pos (weight_pos s) (exp_pos _)) hy

/-- **The solution with values in `[0, 1]` is unique.** -/
theorem IsNeutronSolution.eqOn (hb : 0 < b) (h₁ : IsNeutronSolution b X₁)
    (h₂ : IsNeutronSolution b X₂) (m₁ : ∀ y ∈ Ioi (0 : ℝ), X₁ y ∈ Icc (0 : ℝ) 1)
    (m₂ : ∀ y ∈ Ioi (0 : ℝ), X₂ y ∈ Icc (0 : ℝ) 1) : EqOn X₁ X₂ (Ioi 0) := by
  intro y hy
  set g : ℝ → ℝ := fun y => (X₁ y - X₂ y) * exp (-(b * freezeOutExponent y)) with hg
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g 0 t := fun t ht => by
    refine (((h₁ t ht).fun_sub (h₂ t ht)).fun_mul
      (((hasDerivAt_freezeOutExponent (ne_of_gt ht)).const_mul b).neg.exp)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hconst : ∀ t ∈ Ioi (0 : ℝ), g t = g y := fun t ht =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) ht hy
  have hzero : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => exp (-(b * freezeOutExponent t))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hg, norm_mul, norm_of_nonneg (exp_pos _).le]
      refine mul_le_of_le_one_left (exp_pos _).le ?_
      rw [Real.norm_eq_abs, abs_le]
      have h1 := m₁ t ht
      have h2 := m₂ t ht
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    · exact tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_freezeOutExponent_zero.const_mul_atTop hb)
  have hgy : g y = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hzero
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hconst t ht).symm
  exact sub_eq_zero.1 ((mul_eq_zero.1 hgy).resolve_right (exp_ne_zero _))

/-- **At high temperature the fraction is `1/2`.** -/
theorem tendsto_neutronFraction_zero (hb : 0 ≤ b) :
    Tendsto (neutronFraction b) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h : Tendsto equilibriumNeutronFraction (𝓝[>] 0) (𝓝 (1 / 2)) := by
    rw [← equilibrium_zero]
    exact (hasDerivAt_equilibrium 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (neutronFraction_mem_Icc hb (le_of_lt hy)).1
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (neutronFraction_mem_Icc hb (le_of_lt hy)).2

/-- **The neutrons that are left**: `X(y) → X_∞` for `y → ∞`. -/
theorem tendsto_neutronFraction_atTop (hb : 0 ≤ b) :
    Tendsto (neutronFraction b) atTop (𝓝 (neutronFreezeOut b)) := by
  have hF := intervalIntegral_tendsto_integral_Ioi (f := damped b) 0 (integrableOn_damped hb)
    tendsto_id
  have hE : Tendsto (fun y => exp (b * freezeOutExponent y)) atTop (𝓝 1) := by
    have h := (tendsto_freezeOutExponent_atTop.const_mul b).rexp
    rwa [mul_zero, exp_zero] at h
  have h := tendsto_equilibriumNeutronFraction_atTop.add (hE.mul hF)
  rw [zero_add, one_mul] at h
  exact h.congr fun y => (neutronFraction_eq b y).symm

theorem neutronFreezeOut_pos (hb : 0 ≤ b) : 0 < neutronFreezeOut b := by
  have h1 := intervalIntegral_pos_of_pos (intervalIntegrable_damped (y := 1) hb zero_le_one)
    (fun s => mul_pos (weight_pos s) (exp_pos _)) one_pos
  refine h1.trans_le ?_
  rw [integral_of_le zero_le_one]
  exact setIntegral_mono_set (integrableOn_damped hb)
    (ae_of_all _ fun s => mul_nonneg (weight_pos s).le (exp_pos _).le)
    (Eventually.of_forall fun _ hs => Ioc_subset_Ioi_self hs)

/-- **Faster reactions leave fewer neutrons**: `X_∞` decreases strictly with `b`. -/
theorem strictAntiOn_neutronFreezeOut : StrictAntiOn neutronFreezeOut (Ici 0) := by
  intro b₁ h₁ b₂ h₂ h
  have hi := (integrableOn_damped h₁).sub (integrableOn_damped h₂)
  have hlt : ∀ s ∈ Ioi (0 : ℝ), damped b₂ s < damped b₁ s := fun s hs => by
    refine mul_lt_mul_of_pos_left (exp_lt_exp.2 (neg_lt_neg ?_)) (weight_pos s)
    exact mul_lt_mul_of_pos_right h (freezeOutExponent_pos hs)
  have hpos : 0 < ∫ s in Ioi (0 : ℝ), (damped b₁ s - damped b₂ s) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs =>
        sub_nonneg.2 (hlt s hs).le)) hi]
    have : Function.support (fun s => damped b₁ s - damped b₂ s) ∩ Ioi 0 = Ioi 0 :=
      inter_eq_right.2 fun s hs => (sub_pos.2 (hlt s hs)).ne'
    rw [this, volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [integral_sub (integrableOn_damped h₁) (integrableOn_damped h₂), sub_pos] at hpos
  exact hpos

private theorem tendsto_neutronFreezeOut {l : Filter ℝ} [l.IsCountablyGenerated] {g : ℝ → ℝ}
    (hl : ∀ᶠ b in l, 0 ≤ b)
    (hg : ∀ s ∈ Ioi (0 : ℝ), Tendsto (fun b => damped b s) l (𝓝 (g s))) :
    Tendsto neutronFreezeOut l (𝓝 (∫ s in Ioi (0 : ℝ), g s)) := by
  refine tendsto_integral_filter_of_dominated_convergence weight
    (Eventually.of_forall fun b => aestronglyMeasurable_damped _ _) ?_
    (integral_Ioi_equilibriumNeutronDensity 0).1
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hg))
  filter_upwards [hl] with b hb
  exact (ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ fun s hs => norm_damped_le hb (le_of_lt hs))

/-- Slow reactions leave half of the particles as neutrons. -/
theorem tendsto_neutronFreezeOut_zero : Tendsto neutronFreezeOut (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h : ∫ s in Ioi (0 : ℝ), weight s = 1 / 2 :=
    (integral_Ioi_equilibriumNeutronDensity 0).2.trans equilibrium_zero
  rw [← h]
  refine tendsto_neutronFreezeOut ?_ fun s _ => ?_
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact le_of_lt hb
  · have h : Continuous fun b => damped b s := by
      unfold damped
      fun_prop
    have h0 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [damped] using h0

/-- Fast reactions leave no neutrons. -/
theorem tendsto_neutronFreezeOut_atTop : Tendsto neutronFreezeOut atTop (𝓝 0) := by
  have h := tendsto_neutronFreezeOut (g := fun _ => 0) (eventually_ge_atTop 0) fun s hs => by
    have h1 := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (freezeOutExponent_pos hs))
    have h2 := h1.const_mul (weight s)
    rwa [mul_zero] at h2
  rwa [MeasureTheory.integral_zero] at h

/-- **Each further light particle raises the number of neutrons**: `H₁ ∝ √g_*`, so
`b = b₀/√g_*`, and `X_∞` grows strictly with `g_*`. -/
theorem strictMonoOn_neutronFreezeOut_species {b₀ : ℝ} (hb : 0 < b₀) :
    StrictMonoOn (fun g => neutronFreezeOut (b₀ / √g)) (Ioi 0) := by
  intro g₁ h₁ g₂ h₂ h
  have hs : √g₁ < √g₂ := sqrt_lt_sqrt (le_of_lt h₁) h
  have h0 : 0 < √g₁ := sqrt_pos.2 h₁
  exact strictAntiOn_neutronFreezeOut (div_nonneg hb.le (sqrt_nonneg _))
    (div_nonneg hb.le (sqrt_nonneg _)) (div_lt_div_of_pos_left hb h0 hs)

/-- **The equation in time**: with `y = Q/T`, `ẏ = H y`, `H = H₁/y²` and `b = a/(τ H₁)`, the
fraction `X(y(t))` obeys `Ẋ = ℓ (e^{-y}(1 - X) - X)` with `ℓ = (a/(τ y⁵))(12 + 6y + y²)`. -/
theorem hasDerivAt_neutronFraction_time {yt : ℝ → ℝ} {a τ H₁ t : ℝ}
    (hX : IsNeutronSolution (a / (τ * H₁)) X) (hH : H₁ ≠ 0) (hy : 0 < yt t)
    (hyt : HasDerivAt yt (H₁ / yt t ^ 2 * yt t) t) :
    HasDerivAt (fun s => X (yt s))
      (a / (τ * yt t ^ 5) * (12 + 6 * yt t + yt t ^ 2)
        * (exp (-yt t) * (1 - X (yt t)) - X (yt t))) t := by
  refine ((hX _ hy).comp t hyt).congr_deriv ?_
  have := hy.ne'
  field_simp

end PhysicsMath.Relativity.Cosmology
