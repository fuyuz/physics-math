module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.StatisticalMechanics.Fluids.PercusYevick
public import PhysicsMath.StatisticalMechanics.Fluids.SecondVirialValues

/-!
# The Percus–Yevick equation for hard spheres: contact value and the virial route

The total correlation function `h` of the Percus–Yevick fluid of hard spheres of diameter `1`
solves Baxter's equation `r h(r) = -Q'(r) + 12η ∫₀¹ (r - t) h(|r - t|) Q(t) dt`, with `h = -1`
inside the core and `Q = 0` beyond it. Outside the core this is a Volterra equation; it has a
solution, and every solution has the contact value `g(1⁺) = (1 + η/2)/(1 - η)²`. The virial
theorem for hard spheres, `p/(ρT) = 1 + 4η g(1⁺)`, then gives a second equation of state. It
differs from the one of the compressibility route from the fourth virial coefficient on.
The mean with the weights `2` and `1` is the equation of state of Carnahan and Starling.

## Physical assumptions
- **The Percus–Yevick closure is an approximation**, and Baxter's equation is the input.
- **The contact theorem** `p/(ρT) = 1 + 4η g(1⁺)` of hard spheres is an input here; it is not
  derived from the partition function.
- The Carnahan–Starling equation is an interpolation, not a consequence of the model.

## Main results
- `exists_isPYCorrelation`: the total correlation function exists
- `IsPYCorrelation.tendsto_contact`: `g(1⁺) = (1 + η/2)/(1 - η)²`
- `pyVirialFactor_eq`: `p/(ρT) = (1 + 2η + 3η²)/(1 - η)²` by the virial route
- `pyCompressibilityFactor_sub_pyVirialFactor`: the two routes differ by `3η³/(1 - η)³`
- `carnahanStarling_eq`
- `hasDerivAt_pyVirialFactor_zero`, `hasDerivAt_pyCompressibilityFactor_zero`: both routes have
  the right second virial coefficient

## Not covered
Uniqueness of `h`, positivity of `g = 1 + h`, and other integral equations (hypernetted chain,
mean spherical approximation).

## References
- M. S. Wertheim, *Exact Solution of the Percus-Yevick Integral Equation for Hard Spheres*,
  Phys. Rev. Lett. **10**, 321 (1963)
- R. J. Baxter, *Ornstein–Zernike Relation for a Disordered Fluid*, Aust. J. Phys. **21**, 563
  (1968)
- N. F. Carnahan, K. E. Starling, *Equation of State for Nonattracting Rigid Spheres*,
  J. Chem. Phys. **51**, 635 (1969)
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Real Topology

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {η r : ℝ} {Q h : ℝ → ℝ}

/-- A total correlation function of the Percus–Yevick equation with the factor function `Q`:
`h = -1` inside the core, and Baxter's equation holds outside, where `Q' = 0`. -/
structure IsPYCorrelation (η : ℝ) (Q h : ℝ → ℝ) : Prop extends IsBaxterFactor η Q where
  core_value : ∀ r ∈ Ico (0 : ℝ) 1, h r = -1
  measurable : Measurable h
  bounded : ∀ R, ∃ M, ∀ r ∈ Icc 0 R, |h r| ≤ M
  outside : ∀ r, 1 < r → r * h r = 12 * η * ∫ t in (0 : ℝ)..1, (r - t) * h |r - t| * Q t

/-- The Picard iterates of `φ(r) = r h(r)`. -/
private noncomputable def pyIterate (η : ℝ) (q : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, r => if r < 1 then -r else 0
  | n + 1, r => if r < 1 then -r else 12 * η * ∫ t in (0 : ℝ)..1, pyIterate η q n (r - t) * q t

private theorem measurable_pyIterate {q : ℝ → ℝ} (hq : Measurable q) (n : ℕ) :
    Measurable (pyIterate η q n) := by
  induction n with
  | zero => exact Measurable.ite measurableSet_Iio measurable_neg measurable_const
  | succ n ih =>
    refine Measurable.ite measurableSet_Iio measurable_neg (Measurable.const_mul ?_ _)
    simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    have : Measurable fun p : ℝ × ℝ => pyIterate η q n (p.1 - p.2) * q p.2 :=
      (ih.comp (measurable_fst.sub measurable_snd)).mul (hq.comp measurable_snd)
    exact this.stronglyMeasurable.integral_prod_right'.measurable

private theorem pyIterate_of_lt {q : ℝ → ℝ} (n : ℕ) {s : ℝ} (hs : s < 1) :
    pyIterate η q n s = -s := by
  cases n <;> simp [pyIterate, hs]

private theorem pyIterate_succ_of_le {q : ℝ → ℝ} (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    pyIterate η q (n + 1) s = 12 * η * ∫ t in (0 : ℝ)..1, pyIterate η q n (s - t) * q t := by
  simp [pyIterate, not_lt.2 hs]

/-- Each iterate is bounded on bounded intervals. -/
private theorem exists_abs_pyIterate_le {q : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |q t| ≤ M) (hη : 0 ≤ η)
    (n : ℕ) (R : ℝ) : ∃ B, ∀ s ∈ Icc (0 : ℝ) R, |pyIterate η q n s| ≤ B := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  induction n generalizing R with
  | zero =>
    refine ⟨1, fun s hs => ?_⟩
    by_cases h1 : s < 1
    · rw [pyIterate_of_lt 0 h1, abs_neg, abs_of_nonneg hs.1]
      exact h1.le
    · simp [pyIterate, h1]
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih R
    refine ⟨max 1 (12 * η * (max B 0 * M)), fun s hs => ?_⟩
    by_cases h1 : s < 1
    · rw [pyIterate_of_lt _ h1, abs_neg, abs_of_nonneg hs.1]
      exact h1.le.trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    rw [pyIterate_succ_of_le n (not_lt.1 h1), abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 12 * η)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := max B 0 * M) (f := fun t => pyIterate η q n (s - t) * q t) fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul ((hB _ ⟨?_, ?_⟩).trans (le_max_left _ _)) (hM t) (abs_nonneg _)
          (le_max_right _ _)
        · linarith [ht.2, not_lt.1 h1]
        · linarith [ht.1, hs.2]
    simpa using h3

private theorem intervalIntegrable_pyIterate_mul {q : ℝ → ℝ} {M : ℝ} (hq : Measurable q)
    (hM : ∀ t, |q t| ≤ M) (hη : 0 ≤ η) (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    IntervalIntegrable (fun t => pyIterate η q n (s - t) * q t) volume 0 1 := by
  obtain ⟨B, hB⟩ := exists_abs_pyIterate_le hM hη n s
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine .of_bound measure_Ioc_lt_top
    (((measurable_pyIterate hq n).comp (measurable_const.sub measurable_id)).mul
      hq).aestronglyMeasurable (B * M) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
  have h1 : |pyIterate η q n (s - t)| ≤ B := hB _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul h1 (hM t) (abs_nonneg _) ((abs_nonneg _).trans h1)

private theorem integral_exp_mul_sub_le {κ : ℝ} (hκ : 0 < κ) (s : ℝ) :
    ∫ t in (0 : ℝ)..1, Real.exp (κ * (s - t)) ≤ Real.exp (κ * s) / κ := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t => -(Real.exp (κ * (s - t)) / κ))
      (Real.exp (κ * (s - t))) t := by
    intro t
    refine ((((hasDerivAt_id t).const_sub s).const_mul κ).exp.div_const κ).neg.congr_deriv ?_
    rw [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (Continuous.intervalIntegrable (by fun_prop) _ _), sub_zero]
  have : 0 ≤ Real.exp (κ * (s - 1)) / κ := div_nonneg (Real.exp_pos _).le hκ.le
  linarith

/-- **The iterates converge geometrically** in the norm with the weight `e^{-κs}`,
`κ = 24 η M + 1`. -/
private theorem abs_pyIterate_succ_sub_le {q : ℝ → ℝ} {M : ℝ} (hq : Measurable q)
    (hM : ∀ t, |q t| ≤ M) (hη : 0 ≤ η) (n : ℕ) (s : ℝ) :
    |pyIterate η q (n + 1) s - pyIterate η q n s|
      ≤ 12 * η * M * Real.exp ((24 * η * M + 1) * s) * (1 / 2) ^ n := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set κ : ℝ := 24 * η * M + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  set C : ℝ := 12 * η * M with hC
  have hC0 : 0 ≤ C := by positivity
  induction n generalizing s with
  | zero =>
    rw [pow_zero, mul_one]
    by_cases h1 : s < 1
    · rw [pyIterate_of_lt _ h1, pyIterate_of_lt _ h1, sub_self, abs_zero]
      exact mul_nonneg hC0 (Real.exp_pos _).le
    have h2 : pyIterate η q 1 s - pyIterate η q 0 s
        = 12 * η * ∫ t in (0 : ℝ)..1, pyIterate η q 0 (s - t) * q t := by
      rw [pyIterate_succ_of_le 0 (not_lt.1 h1)]
      simp [pyIterate, h1]
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M) (f := fun t => pyIterate η q 0 (s - t) * q t) fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs, abs_mul]
        refine le_trans (mul_le_mul (?_ : |pyIterate η q 0 (s - t)| ≤ 1) (hM t) (abs_nonneg _)
          zero_le_one) (one_mul M).le
        by_cases h4 : s - t < 1
        · rw [pyIterate_of_lt _ h4, abs_neg, abs_of_nonneg (by linarith [ht.2, not_lt.1 h1])]
          exact h4.le
        · simp [pyIterate, h4]
    rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at h3
    rw [h2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 12 * η)]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    rw [← hC]
    exact le_mul_of_one_le_right hC0 (Real.one_le_exp
      (mul_nonneg hκ0.le (zero_le_one.trans (not_lt.1 h1))))
  | succ n ih =>
    by_cases h1 : s < 1
    · rw [pyIterate_of_lt _ h1, pyIterate_of_lt _ h1, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) (by positivity)
    have h2 : pyIterate η q (n + 2) s - pyIterate η q (n + 1) s
        = 12 * η * ∫ t in (0 : ℝ)..1,
          (pyIterate η q (n + 1) (s - t) - pyIterate η q n (s - t)) * q t := by
      rw [pyIterate_succ_of_le (n + 1) (not_lt.1 h1), pyIterate_succ_of_le n (not_lt.1 h1),
        ← mul_sub, ← intervalIntegral.integral_sub
          (intervalIntegrable_pyIterate_mul hq hM hη _ (not_lt.1 h1))
          (intervalIntegrable_pyIterate_mul hq hM hη _ (not_lt.1 h1))]
      simp only [sub_mul]
    set D := C * (1 / 2) ^ n * M with hD
    have h3 : ‖∫ t in (0 : ℝ)..1,
          (pyIterate η q (n + 1) (s - t) - pyIterate η q n (s - t)) * q t‖
        ≤ ∫ t in (0 : ℝ)..1, D * Real.exp (κ * (s - t)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (ae_of_all _ fun t _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (ih (s - t)) (hM t) (abs_nonneg _)
        (mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) (by positivity))).trans_eq ?_
      rw [hD]
      ring
    have h4 : ∫ t in (0 : ℝ)..1, D * Real.exp (κ * (s - t)) ≤ D * (Real.exp (κ * s) / κ) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_exp_mul_sub_le hκ0 s) (by positivity)
    rw [h2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 12 * η), ← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)).trans ?_
    have h5 : 12 * η * M * (Real.exp (κ * s) / κ) ≤ Real.exp (κ * s) / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hκ0 two_pos]
      have : 12 * η * M * 2 ≤ κ := by rw [hκ]; linarith
      nlinarith [Real.exp_pos (κ * s)]
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ C * (1 / 2) ^ n)
    rw [hD, pow_succ]
    linear_combination h6

/-- Baxter's equation outside the core has a solution `φ(r) = r h(r)`. -/
private theorem exists_volterra {q : ℝ → ℝ} {M : ℝ} (hq : Measurable q) (hM : ∀ t, |q t| ≤ M)
    (hη : 0 ≤ η) :
    ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ r < 1, φ r = -r) ∧
      (∀ R, ∃ B, ∀ r ∈ Icc 0 R, |φ r| ≤ B) ∧
      ∀ r, 1 ≤ r → φ r = 12 * η * ∫ t in (0 : ℝ)..1, φ (r - t) * q t := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set κ : ℝ := 24 * η * M + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  set C : ℝ := 12 * η * M with hC
  have hC0 : 0 ≤ C := by positivity
  set φn := pyIterate η q with hφn
  have hm : ∀ n, Measurable (φn n) := measurable_pyIterate hq
  have hd : ∀ n (s : ℝ), |φn (n + 1) s - φn n s| ≤ C * Real.exp (κ * s) * (1 / 2) ^ n :=
    abs_pyIterate_succ_sub_le hq hM hη
  -- the limit
  have hsum : ∀ s, Summable fun n => φn (n + 1) s - φn n s := fun s =>
    .of_norm_bounded ((summable_geometric_two).mul_left (C * Real.exp (κ * s))) fun n => hd n s
  set φ : ℝ → ℝ := fun s => φn 0 s + ∑' n, (φn (n + 1) s - φn n s) with hφ
  have hlim : ∀ s, Tendsto (fun n => φn n s) atTop (𝓝 (φ s)) := fun s => by
    have h1 := (hsum s).hasSum.tendsto_sum_nat.const_add (φn 0 s)
    refine h1.congr fun n => ?_
    rw [Finset.sum_range_sub (fun n => φn n s)]
    ring
  have hbound : ∀ n s, |φn n s| ≤ |φn 0 s| + C * Real.exp (κ * s) * 2 := fun n s => by
    have h1 : φn n s = φn 0 s + ∑ k ∈ Finset.range n, (φn (k + 1) s - φn k s) := by
      rw [Finset.sum_range_sub (fun n => φn n s)]
      ring
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hd k s).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_geometric_two_le n)
      (mul_nonneg hC0 (Real.exp_pos _).le)
  have hbR : ∀ R : ℝ, ∃ B, ∀ n, ∀ s ∈ Icc (0 : ℝ) R, |φn n s| ≤ B := by
    intro R
    obtain ⟨B, hB⟩ := exists_abs_pyIterate_le (q := q) hM hη 0 R
    refine ⟨B + C * Real.exp (κ * R) * 2, fun n s hs =>
      (hbound n s).trans (add_le_add (hB s hs) ?_)⟩
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) zero_le_two
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hκ0.le)
  refine ⟨φ, measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 hlim), fun s hs => ?_,
    fun R => ?_, fun s hs => ?_⟩
  · exact tendsto_nhds_unique (hlim s) 
      (by simp only [hφn, pyIterate_of_lt _ hs]; exact tendsto_const_nhds)
  · obtain ⟨B, hB⟩ := hbR R
    exact ⟨B, fun s hs => le_of_tendsto' (hlim s).abs fun n => hB n s hs⟩
  · obtain ⟨B, hB⟩ := hbR s
    have h1 : Tendsto (fun n => φn (n + 1) s) atTop
        (𝓝 (12 * η * ∫ t in (0 : ℝ)..1, φ (s - t) * q t)) := by
      simp only [hφn, pyIterate_succ_of_le _ hs]
      refine Tendsto.const_mul _ ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B * M)
        (Eventually.of_forall fun n =>
          (((hm n).comp (measurable_const.sub measurable_id)).mul hq).aestronglyMeasurable)
        (Eventually.of_forall fun n => ae_of_all _ fun t ht => ?_)
        intervalIntegrable_const (ae_of_all _ fun t _ => (hlim _).mul_const _)
      rw [uIoc_of_le zero_le_one] at ht
      have h2 : |φn n (s - t)| ≤ B := hB n _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h2 (hM t) (abs_nonneg _) ((abs_nonneg _).trans h2)
    exact tendsto_nhds_unique ((hlim s).comp (tendsto_add_atTop_nat 1)) h1

/-- **The total correlation function exists**: Baxter's equation has a solution with the factor
function `pyFactor`, extended by `0` beyond the core. -/
theorem exists_isPYCorrelation (hη : 0 ≤ η) (hη1 : η ≠ 1) :
    ∃ h, IsPYCorrelation η (pyFactor η) h := by
  set q : ℝ → ℝ := fun t => if t ∈ Icc (0 : ℝ) 1 then pyFactor η t else 0 with hq
  have hqm : Measurable q :=
    Measurable.ite measurableSet_Icc (continuous_pyFactor η).measurable measurable_const
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_pyFactor η).continuousOn
  have hqM : ∀ t, |q t| ≤ max M 0 := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [hq]
      simp only [ite_eq_left ht]
      exact (hM t ht).trans (le_max_left _ _)
    · rw [hq]
      simp only [ite_eq_right ht, abs_zero, le_max_right]
  obtain ⟨φ, hφm, hφ1, hφb, hφe⟩ := exists_volterra hqm hqM hη
  set h : ℝ → ℝ := fun r => if r < 1 then -1 else φ r / r with hh
  have hmul : ∀ s, 0 < s → s * h s = φ s := fun s hs => by
    by_cases h1 : s < 1
    · simp only [hh, ite_eq_left h1, hφ1 s h1]
      ring
    · simp only [hh, ite_eq_right h1]
      rw [mul_div_cancel₀ _ hs.ne']
  refine ⟨h, { isBaxterFactor_pyFactor hη1 with
    core_value := fun r hr => by simp [hh, hr.2]
    measurable := Measurable.ite measurableSet_Iio measurable_const (hφm.div measurable_id)
    bounded := fun R => ?_
    outside := fun r hr => ?_ }⟩
  · obtain ⟨B, hB⟩ := hφb R
    refine ⟨max 1 (max B 0), fun s hs => ?_⟩
    by_cases h1 : s < 1
    · simp [hh, h1]
    refine le_trans ?_ (le_max_right _ _)
    have h2 : 1 ≤ s := not_lt.1 h1
    simp only [hh, ite_eq_right h1]
    rw [abs_div, abs_of_nonneg (zero_le_one.trans h2)]
    exact (div_le_self (abs_nonneg _) h2).trans ((hB s hs).trans (le_max_left _ _))
  · rw [hmul r (zero_lt_one.trans hr), hφe r hr.le]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have h1 : 0 < r - t := by linarith [ht.2]
    have h2 : q t = pyFactor η t := by
      rw [hq]
      exact ite_eq_left (Ioc_subset_Icc_self ht)
    rw [h2, abs_of_pos h1, hmul _ h1]

/-- At contact Baxter's integral sees only the core, where `h = -1`. -/
private theorem IsPYCorrelation.tendsto_integral_contact (H : IsPYCorrelation η Q h) :
    Tendsto (fun r => ∫ t in (0 : ℝ)..1, (r - t) * h |r - t| * Q t) (𝓝[>] 1)
      (𝓝 (∫ t in (0 : ℝ)..1, (1 - t) * (-1) * Q t)) := by
  obtain ⟨M, hM⟩ := H.bounded 2
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    H.continuousOn
  have hQm : AEStronglyMeasurable Q (volume.restrict (Ioc 0 1)) :=
    (H.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hev : ∀ᶠ r in 𝓝[>] (1 : ℝ), r ∈ Ioo 1 2 := Ioo_mem_nhdsGT one_lt_two
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * M * N)
    (Eventually.of_forall fun r => ?_) (hev.mono fun r hr => ae_of_all _ fun t ht => ?_)
    intervalIntegrable_const ?_
  · rw [uIoc_of_le zero_le_one]
    have h1 : Measurable fun t : ℝ => (r - t) * h |r - t| :=
      (measurable_const.sub measurable_id).mul
        (H.measurable.comp (measurable_const.sub measurable_id).norm)
    exact h1.aestronglyMeasurable.mul hQm
  · rw [uIoc_of_le zero_le_one] at ht
    have h1 : 0 ≤ r - t := by linarith [ht.2, hr.1]
    have h2 : r - t ≤ 2 := by linarith [ht.1, hr.2]
    have h3 : |h (r - t)| ≤ M := hM _ ⟨h1, h2⟩
    rw [norm_mul, norm_mul, Real.norm_of_nonneg h1, abs_of_nonneg h1, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul h2 h3 (abs_nonneg _) zero_le_two)
      (hN t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
      (mul_nonneg zero_le_two ((abs_nonneg _).trans h3))
  · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have htlt : t < 1 := lt_of_le_of_ne ht.2 ht1
    have h1 : ∀ᶠ r in 𝓝[>] (1 : ℝ), (r - t) * (-1) * Q t = (r - t) * h |r - t| * Q t := by
      filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + t by linarith [ht.1])] with r hr
      have h2 : 0 < r - t := by linarith [hr.1]
      rw [abs_of_pos h2, H.core_value (r - t) ⟨h2.le, by linarith [hr.2]⟩]
    refine Tendsto.congr' h1 (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto ?_ 1))
    fun_prop

/-- The contact value of the factor function `pyFactor`. -/
private theorem one_add_integral_pyFactor (hη : η ≠ 1) :
    1 + 12 * η * ∫ t in (0 : ℝ)..1, (1 - t) * (-1) * pyFactor η t
      = (1 + η / 2) / (1 - η) ^ 2 := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.2 hη.symm
  have h2 := (isBaxterFactor_pyFactor hη).core
  -- the integral is a polynomial one
  have h3 : ∫ t in (0 : ℝ)..1, (1 - t) * (-1) * pyFactor η t
      = 5 * pyA η / 24 + pyB η / 3 := by
    have hd : ∀ x : ℝ, HasDerivAt
        (fun t => pyA η / 2 * (t - t ^ 2 / 2 - t ^ 3 / 3 + t ^ 4 / 4)
          + pyB η * (t - t ^ 2 + t ^ 3 / 3))
        ((1 - x) * (-1) * pyFactor η x) x := fun x => by
      refine (((((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).sub
        ((hasDerivAt_pow 3 x).div_const 3)).add ((hasDerivAt_pow 4 x).div_const 4)).const_mul
        (pyA η / 2)).add ((((hasDerivAt_id x).sub (hasDerivAt_pow 2 x)).add
        ((hasDerivAt_pow 3 x).div_const 3)).const_mul (pyB η)) |>.congr_deriv ?_
      unfold pyFactor
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by unfold pyFactor; fun_prop) _ _)]
    ring
  rw [h3]
  unfold pyA pyB
  field_simp
  ring

/-- **The contact value** `g(1⁺) = 1 + h(1⁺) = (1 + η/2)/(1 - η)²`. -/
theorem IsPYCorrelation.tendsto_contact (H : IsPYCorrelation η Q h) (hη : η ≠ 1)
    (hη' : 1 + 2 * η ≠ 0) :
    Tendsto (fun r => 1 + h r) (𝓝[>] 1) (𝓝 ((1 + η / 2) / (1 - η) ^ 2)) := by
  have hval : ∫ t in (0 : ℝ)..1, (1 - t) * (-1) * Q t
      = ∫ t in (0 : ℝ)..1, (1 - t) * (-1) * pyFactor η t :=
    intervalIntegral.integral_congr fun t ht => by
      simp only [H.toIsBaxterFactor.eqOn_pyFactor hη hη' (uIcc_of_le (zero_le_one' ℝ) ▸ ht)]
  have hlim : Tendsto (fun r => 1 + (12 * η * ∫ t in (0 : ℝ)..1, (r - t) * h |r - t| * Q t) / r)
      (𝓝[>] 1) (𝓝 ((1 + η / 2) / (1 - η) ^ 2)) := by
    have h1 := ((H.tendsto_integral_contact.const_mul (12 * η)).div
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (1 : ℝ)))) one_ne_zero).const_add 1
    rw [div_one, hval, one_add_integral_pyFactor hη] at h1
    exact h1
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h1 : 0 < r := zero_lt_one.trans hr
  rw [← H.outside r hr, mul_div_cancel_left₀ _ h1.ne']

/-- `p/(ρT)` of the Percus–Yevick fluid by the **virial route**, `1 + 4η g(1⁺)`, with the contact
value of `IsPYCorrelation.tendsto_contact`. -/
noncomputable def pyVirialFactor (η : ℝ) : ℝ := 1 + 4 * η * ((1 + η / 2) / (1 - η) ^ 2)

theorem pyVirialFactor_eq (hη : η ≠ 1) :
    pyVirialFactor η = (1 + 2 * η + 3 * η ^ 2) / (1 - η) ^ 2 := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.2 hη.symm
  unfold pyVirialFactor
  field_simp
  ring

/-- The two routes differ, first in the order `η³`, the fourth virial coefficient. -/
theorem pyCompressibilityFactor_sub_pyVirialFactor (hη : η ≠ 1) :
    pyCompressibilityFactor η - pyVirialFactor η = 3 * η ^ 3 / (1 - η) ^ 3 := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.2 hη.symm
  rw [pyVirialFactor_eq hη, pyCompressibilityFactor]
  field_simp
  ring

/-- The equation of state of **Carnahan and Starling** is the mean of the two routes with the
weights `2` and `1`. -/
theorem carnahanStarling_eq (hη : η ≠ 1) :
    (2 * pyCompressibilityFactor η + pyVirialFactor η) / 3
      = (1 + η + η ^ 2 - η ^ 3) / (1 - η) ^ 3 := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.2 hη.symm
  rw [pyVirialFactor_eq hη, pyCompressibilityFactor]
  field_simp
  ring

/-- The second virial coefficient of hard spheres of diameter `1` is `2π/3`, so that
`B₂ ρ = 4 η`. -/
private theorem secondVirialCoefficient_unitSphere :
    secondVirialCoefficient (hardSphereFactor (1 : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ)
      = 2 * π / 3 := by
  rw [secondVirialCoefficient_hardSphere zero_le_one]
  ring

/-- The compressibility route has the **right second virial coefficient**:
`p/(ρT) = 1 + B₂ ρ + o(ρ)` with `η = πρ/6`. -/
theorem hasDerivAt_pyCompressibilityFactor_zero :
    HasDerivAt (fun ρ => pyCompressibilityFactor (π * ρ / 6))
      (secondVirialCoefficient
        (hardSphereFactor (1 : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ)) 0 := by
  rw [secondVirialCoefficient_unitSphere]
  have hx : HasDerivAt (fun ρ : ℝ => π * ρ / 6) (π / 6) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul π).div_const 6
  have h0 : (π * 0 / 6 : ℝ) = 0 := by simp
  have hZ : HasDerivAt pyCompressibilityFactor 4 (π * 0 / 6) := by
    rw [h0]
    refine ((((hasDerivAt_id (0 : ℝ)).const_add 1).add (hasDerivAt_pow 2 0)).div
      (((hasDerivAt_id (0 : ℝ)).const_sub 1).pow 3) (by simp)).congr_deriv ?_
    norm_num
  exact (hZ.comp 0 hx).congr_deriv (show 4 * (π / 6) = 2 * π / 3 by ring)

/-- The virial route has the **right second virial coefficient**. -/
theorem hasDerivAt_pyVirialFactor_zero :
    HasDerivAt (fun ρ => pyVirialFactor (π * ρ / 6))
      (secondVirialCoefficient
        (hardSphereFactor (1 : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ)) 0 := by
  rw [secondVirialCoefficient_unitSphere]
  have hx : HasDerivAt (fun ρ : ℝ => π * ρ / 6) (π / 6) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul π).div_const 6
  have h0 : (π * 0 / 6 : ℝ) = 0 := by simp
  have hZ : HasDerivAt pyVirialFactor 4 (π * 0 / 6) := by
    rw [h0]
    refine (((((hasDerivAt_id (0 : ℝ)).const_mul 4).mul
      ((((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1).div
        (((hasDerivAt_id (0 : ℝ)).const_sub 1).pow 2) (by simp))).const_add 1)).congr_deriv ?_
    norm_num
  exact (hZ.comp 0 hx).congr_deriv (show 4 * (π / 6) = 2 * π / 3 by ring)

end PhysicsMath.StatisticalMechanics.Fluids
