module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Convergence of the moments of measures on an interval

If all moments of finite measures on a compact interval converge to those of a finite measure, then
so do the integrals of every continuous function (Weierstrass). If this holds for all continuous
functions, it holds on a half line `[b, ∞)` whose end point carries no mass of the limit.

## Main results
- `integral_polynomial_eval`: the integral of a polynomial in terms of the moments
- `tendsto_integral_of_tendsto_moments`
- `tendsto_setIntegral_Ici_of_tendsto_integral`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Polynomial

namespace PhysicsMath.Mathematics

variable {ι : Type*} {l : Filter ι} {ν : ι → Measure ℝ} {ν₀ : Measure ℝ}

/-- A function that is continuous on an interval is integrable for a finite measure on it. -/
theorem integrable_of_continuousOn_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Integrable f μ := by
  have h : IntegrableOn f (Icc a b) μ := hf.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

/-- Functions that differ by at most `C` on `[a, b]` have integrals that differ by at most
`C` times the total mass. -/
theorem abs_integral_sub_integral_le {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) {C : ℝ} (h : ∀ x ∈ Icc a b, |f x - g x| ≤ C) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ C * μ.real univ := by
  rw [← integral_sub (integrable_of_continuousOn_of_ae_mem_Icc hμ hf)
    (integrable_of_continuousOn_of_ae_mem_Icc hμ hg), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [hμ] with x hx
  exact h x hx

/-- The integral of a polynomial is the combination of the moments. -/
theorem integral_polynomial_eval {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) (p : ℝ[X]) :
    ∫ x, p.eval x ∂μ = ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * ∫ x, x ^ m ∂μ := by
  simp only [Polynomial.eval_eq_sum_range]
  have h : ∀ m : ℕ, Integrable (fun x : ℝ => x ^ m) μ := fun m =>
    integrable_of_continuousOn_of_ae_mem_Icc hμ (by fun_prop)
  rw [integral_finsetSum _ fun m _ => (h m).const_mul _]
  exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _

/-- **Convergence of the moments implies convergence of the integrals of continuous functions**,
for finite measures on a compact interval. -/
theorem tendsto_integral_of_tendsto_moments {a b : ℝ} [IsFiniteMeasure ν₀]
    (hν : ∀ᶠ i in l, IsFiniteMeasure (ν i) ∧ ∀ᵐ x ∂ν i, x ∈ Icc a b)
    (hν₀ : ∀ᵐ x ∂ν₀, x ∈ Icc a b)
    (h : ∀ k : ℕ, Tendsto (fun i => ∫ x, x ^ k ∂ν i) l (𝓝 (∫ x, x ^ k ∂ν₀)))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun i => ∫ x, f x ∂ν i) l (𝓝 (∫ x, f x ∂ν₀)) := by
  have hpoly : ∀ p : ℝ[X], Tendsto (fun i => ∫ x, p.eval x ∂ν i) l (𝓝 (∫ x, p.eval x ∂ν₀)) := by
    intro p
    have hlim := tendsto_finsetSum (Finset.range (p.natDegree + 1)) fun k _ =>
      (h k).const_mul (p.coeff k)
    rw [← integral_polynomial_eval hν₀] at hlim
    refine hlim.congr' ?_
    filter_upwards [hν] with i hi
    have := hi.1
    exact (integral_polynomial_eval hi.2 p).symm
  set M : ℝ := ν₀.real univ + 1 with hM
  have hM0 : 0 < M := by positivity
  have hmass : ∀ᶠ i in l, (ν i).real univ ≤ M := by
    have h0 := h 0
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one] at h0
    exact h0.eventually_le_const (lt_add_one _)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f hf (ε / (3 * M))
    (by positivity)
  have happrox : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ x ∂μ, x ∈ Icc a b) →
      μ.real univ ≤ M → |(∫ x, f x ∂μ) - ∫ x, p.eval x ∂μ| ≤ ε / 3 := by
    intro μ _ hμ hμM
    refine (abs_integral_sub_integral_le hμ hf (by fun_prop) (C := ε / (3 * M)) fun x hx => by
      rw [abs_sub_comm]
      exact (hp x hx).le).trans ?_
    refine (mul_le_mul_of_nonneg_left hμM (by positivity)).trans_eq ?_
    field_simp
  filter_upwards [hν, hmass, Metric.tendsto_nhds.mp (hpoly p) (ε / 3) (by positivity)]
    with i hi hiM hip
  have := hi.1
  have h1 := abs_le.mp (happrox (ν i) hi.2 hiM)
  have h2 := abs_le.mp (happrox ν₀ hν₀ (le_add_of_nonneg_right zero_le_one))
  rw [Real.dist_eq, abs_lt] at hip ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hip.1, hip.2]

/-- **Convergence on a half line**: if the integrals of all bounded continuous functions converge
and the limit has no mass at `b`, then the integrals over `[b, ∞)` converge as well. -/
theorem tendsto_setIntegral_Ici_of_tendsto_integral [IsFiniteMeasure ν₀] {b : ℝ}
    (hν : ∀ᶠ i in l, IsFiniteMeasure (ν i)) (hb : ν₀ {b} = 0)
    (h : ∀ g : ℝ → ℝ, Continuous g → (∃ C, ∀ x, |g x| ≤ C) →
      Tendsto (fun i => ∫ x, g x ∂ν i) l (𝓝 (∫ x, g x ∂ν₀)))
    {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun i => ∫ x in Ici b, g x ∂ν i) l (𝓝 (∫ x in Ici b, g x ∂ν₀)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  -- continuous functions above and below the indicator of the half line
  set up : ℕ → ℝ → ℝ := fun n x => max 0 (min 1 ((n + 1) * (x - b) + 1)) with hup
  set lo : ℕ → ℝ → ℝ := fun n x => max 0 (min 1 ((n + 1) * (x - b))) with hlo
  have hupc : ∀ n, Continuous (up n) := fun n => by rw [hup]; fun_prop
  have hloc : ∀ n, Continuous (lo n) := fun n => by rw [hlo]; fun_prop
  have h01 : ∀ y : ℝ, |max 0 (min 1 y)| ≤ 1 := fun y => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hint : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (φ : ℝ → ℝ), Continuous φ → ∀ D : ℝ,
      (∀ x, |φ x| ≤ D) → Integrable φ μ := fun μ _ φ hφ D hD =>
    Integrable.of_bound hφ.aestronglyMeasurable D (ae_of_all _ fun x => hD x)
  have hgb : ∀ φ : ℝ → ℝ, (∀ x, |φ x| ≤ 1) → ∀ x, |g x * φ x| ≤ C := fun φ hφ x => by
    rw [abs_mul]
    exact (mul_le_mul (hC x) (hφ x) (abs_nonneg _) hC0).trans_eq (mul_one C)
  have hclose : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ),
      |(∫ x in Ici b, g x ∂μ) - ∫ x, g x * up n x ∂μ| ≤ C * ∫ x, (up n x - lo n x) ∂μ := by
    intro μ _ n
    have hi1 : Integrable ((Ici b).indicator g) μ :=
      (hint μ g hg C hC).indicator measurableSet_Ici
    have hi2 := hint μ (fun x => g x * up n x) (hg.mul (hupc n)) C (hgb _ fun x => h01 _)
    have hi3 : Integrable (fun x => up n x - lo n x) μ :=
      (hint μ _ (hupc n) 1 fun x => h01 _).sub (hint μ _ (hloc n) 1 fun x => h01 _)
    rw [← integral_indicator measurableSet_Ici, ← integral_sub hi1 hi2, ← integral_const_mul,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi3.const_mul C) (ae_of_all _ fun x => ?_)
    have hn : (0 : ℝ) < n + 1 := by positivity
    by_cases hx : b ≤ x
    · have h1 : up n x = 1 := by
        have : 0 ≤ (n + 1 : ℝ) * (x - b) := mul_nonneg hn.le (sub_nonneg.mpr hx)
        simp only [hup]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [indicator_of_mem (mem_Ici.mpr hx), h1, mul_one, sub_self, norm_zero]
      refine mul_nonneg hC0 (sub_nonneg.mpr ?_)
      exact max_le zero_le_one (min_le_left _ _)
    · have h1 : lo n x = 0 := by
        have : (n + 1 : ℝ) * (x - b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith [not_le.mp hx])
        simp only [hlo]
        exact max_eq_left ((min_le_right _ _).trans this)
      rw [indicator_of_notMem (notMem_Ici.mpr (not_le.mp hx)), h1, sub_zero, zero_sub, norm_neg,
        norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ up n x from le_max_left _ _)]
      exact mul_le_mul_of_nonneg_right (hC x) (le_max_left _ _)
  have hgap : Tendsto (fun n => ∫ x, (up n x - lo n x) ∂ν₀) atTop (𝓝 0) := by
    have hlim : ∫ x, ({b} : Set ℝ).indicator (fun _ => (1 : ℝ)) x ∂ν₀ = 0 := by
      rw [integral_indicator_const _ (measurableSet_singleton b), measureReal_def, hb,
        ENNReal.toReal_zero, zero_smul]
    rw [← hlim]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun n => ((hupc n).sub (hloc n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans ((add_le_add (h01 _) (h01 _)).trans_eq one_add_one_eq_two)
    have hbig : ∀ y : ℝ, 0 < y → ∀ᶠ n : ℕ in atTop, 1 ≤ (n + 1 : ℝ) * y := fun y hy => by
      have : Tendsto (fun n : ℕ => (n + 1 : ℝ) * y) atTop atTop :=
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hy
      exact this.eventually_ge_atTop 1
    rcases lt_trichotomy x b with hx | rfl | hx
    · rw [indicator_of_notMem (by simpa using hx.ne)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hbig _ (sub_pos.mpr hx)] with n hn
      have h1 : (n + 1 : ℝ) * (x - b) ≤ -1 := by linarith
      simp only [hup, hlo]
      rw [max_eq_left ((min_le_right _ _).trans (by linarith)),
        max_eq_left ((min_le_right _ _).trans (by linarith)), sub_self]
    · rw [indicator_of_mem (mem_singleton x)]
      refine tendsto_const_nhds.congr fun n => ?_
      simp [hup, hlo]
    · rw [indicator_of_notMem (by simpa using hx.ne')]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hbig _ (sub_pos.mpr hx)] with n hn
      simp only [hup, hlo]
      rw [min_eq_left hn, min_eq_left (by linarith), sub_self]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / (3 * (C + 1)) := by positivity
  obtain ⟨n, hn⟩ := (hgap.eventually_lt_const hδ).exists
  have hgapi := h (fun x => up n x - lo n x) ((hupc n).sub (hloc n))
    ⟨2, fun x => (abs_sub _ _).trans ((add_le_add (h01 _) (h01 _)).trans_eq one_add_one_eq_two)⟩
  have hmain := h (fun x => g x * up n x) (hg.mul (hupc n)) ⟨C, hgb _ fun x => h01 _⟩
  have hbound : ∀ y : ℝ, y < ε / (3 * (C + 1)) → 0 ≤ y → C * y ≤ ε / 3 := fun y hy hy0 => by
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) hy.le hy0 (by positivity)).trans_eq ?_
    field_simp
  have hnn : ∀ (μ : Measure ℝ), 0 ≤ ∫ x, (up n x - lo n x) ∂μ := fun μ => by
    refine integral_nonneg fun x => sub_nonneg.mpr ?_
    exact max_le_max le_rfl (min_le_min le_rfl (le_add_of_nonneg_right zero_le_one))
  filter_upwards [hν, hgapi.eventually_lt_const hn,
    Metric.tendsto_nhds.mp hmain (ε / 3) (by positivity)] with i hi higap himain
  have h1 := (hclose (ν i) n).trans (hbound _ higap (hnn _))
  have h2 := (hclose ν₀ n).trans (hbound _ hn (hnn _))
  rw [abs_le] at h1 h2
  rw [Real.dist_eq, abs_lt] at himain ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, himain.1, himain.2]

end PhysicsMath.Mathematics
