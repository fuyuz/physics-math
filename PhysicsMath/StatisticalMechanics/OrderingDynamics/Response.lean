module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.TwoTime

/-!
# The linear response of a jump process and the fluctuation–dissipation theorem

The rates depend on a field `h`, and the field `h φ(u)` depends on time. To first order in `h` the
mean of `f` at the time `t` changes by `h ∫_0^t φ(u) R(t, u) du`, with
`R(t, u) = ⟨L' P_{t-u} f⟩_u`, where `L'` is the derivative of the generator. If the rates satisfy
detailed balance for the energy `E - h g`, then in equilibrium `R(t, s) = β ∂_s ⟨f(t) g(s)⟩`.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process, here also with rates that
depend on time.

## Main definitions
- `responseKernel r r' p f t u`: `R(t, u)`

## Main results
- `hasDerivAt_mean_field`: the first order of the mean in the field
- `fluctuation_dissipation`: `R(t, s) = β ∂_s ⟨f(t) g(s)⟩` in equilibrium

## References
- L. F. Cugliandolo, J. Kurchan, *Analytical solution of the off-equilibrium dynamics of a
  long-range spin-glass model*, Phys. Rev. Lett. **71**, 173 (1993), for the fluctuation–dissipation
  ratio
-/

@[expose] public section

open Finset Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open StochasticThermodynamics Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The response function** `R(t, u) = ⟨L' P_{t-u} f⟩_u`, where `r'` is the derivative of the
rates with respect to the field, and the semigroup is that of the rates `r` without field. -/
noncomputable def responseKernel (r r' : ι → ι → ℝ) (p : ℝ → ι → ℝ) (f : ι → ℝ) (t u : ℝ) : ℝ :=
  ∑ x, p u x * ∑ y, r' x y * (transitionOp r (t - u) f y - transitionOp r (t - u) f x)

/-- The distribution paired with the increments of the evolved observable, weighted by continuous
coefficients, is continuous in time. -/
private theorem continuousOn_sum_mul_increments {q a : ℝ → ι → ι → ℝ} {r₀ : ι → ι → ℝ}
    {p : ℝ → ι → ℝ} {t : ℝ} (hp : SolvesMasterEquation q p (Icc 0 t))
    (ha : ∀ x y, Continuous fun u => a u x y) (f : ι → ℝ) :
    ContinuousOn (fun u => ∑ x, p u x * ∑ y, a u x y
      * (transitionOp r₀ (t - u) f y - transitionOp r₀ (t - u) f x)) (Icc 0 t) := by
  have hPc : ∀ x, Continuous fun u => transitionOp r₀ (t - u) f x := fun x =>
    (continuous_apply x).comp
      ((continuous_transitionOp r₀ f).comp (continuous_const.sub continuous_id))
  refine continuousOn_finsetSum _ fun x _ => ?_
  refine ContinuousOn.mul (fun u hu => (hp u hu x).continuousWithinAt) ?_
  exact continuousOn_finsetSum _ fun y _ => ((ha x y).mul ((hPc y).sub (hPc x))).continuousOn

/-- **Duhamel's formula**: the difference between the mean under time-dependent rates and under the
rates `r₀` is the integral of the difference of the generators. -/
private theorem duhamel {q : ℝ → ι → ι → ℝ} {r₀ : ι → ι → ℝ} {p : ℝ → ι → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hq : ∀ x y, Continuous fun u => q u x y)
    (hp : SolvesMasterEquation q p (Icc 0 t)) (f : ι → ℝ) :
    (∑ x, p t x * f x) - ∑ x, p 0 x * transitionOp r₀ t f x
      = ∫ u in (0 : ℝ)..t, ∑ x, p u x * ∑ y, (q u x y - r₀ x y)
          * (transitionOp r₀ (t - u) f y - transitionOp r₀ (t - u) f x) := by
  set G : ℝ → ℝ := fun u => ∑ x, p u x * transitionOp r₀ (t - u) f x with hG
  set G' : ℝ → ℝ := fun u => ∑ x, p u x * ∑ y, (q u x y - r₀ x y)
    * (transitionOp r₀ (t - u) f y - transitionOp r₀ (t - u) f x) with hG'
  have hd : ∀ u ∈ Icc 0 t, HasDerivWithinAt G (G' u) (Icc 0 t) u := fun u hu =>
    hasDerivWithinAt_sum_mul_transitionOp hp f t hu
  have hG'c : ContinuousOn G' (Icc 0 t) := continuousOn_sum_mul_increments hp
    (a := fun u x y => q u x y - r₀ x y) (fun x y => (hq x y).sub continuous_const) f
  have h := integral_eq_sub_of_hasDeriv_right_of_le ht (f := G) (f' := G')
    (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => ((hd u (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)).hasDerivWithinAt)
    (hG'c.intervalIntegrable_of_Icc ht)
  rw [h]
  simp only [hG, sub_self, sub_zero, transitionOp_zero]

omit [DecidableEq ι] in
/-- The increments of the evolved observable stay bounded on a time interval. -/
private theorem exists_abs_transitionOp_sub_le (r : ι → ι → ℝ) (s : ℝ) (g : ι → ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ u ∈ Icc 0 s, ∀ x y,
      |transitionOp r (s - u) g y - transitionOp r (s - u) g x| ≤ M := by
  have hc : Continuous fun u => transitionOp r (s - u) g :=
    (continuous_transitionOp r g).comp (continuous_const.sub continuous_id)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 s) hc.continuousOn
  refine ⟨2 * max M 0, by positivity, fun u hu x y => (abs_sub _ _).trans ?_⟩
  rw [two_mul]
  exact add_le_add ((norm_le_pi_norm _ y).trans ((hM u hu).trans (le_max_left _ _)))
    ((norm_le_pi_norm _ x).trans ((hM u hu).trans (le_max_left _ _)))

omit [DecidableEq ι] in
/-- For small fields the rates differ from those without field by at most `C |h|`, at all times of
a bounded interval. -/
private theorem exists_eventually_abs_sub_le {r : ℝ → ι → ι → ℝ} {r' : ι → ι → ℝ} {φ : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hr' : ∀ x y, HasDerivAt (fun h => r h x y) (r' x y) 0)
    (hφ : ContinuousOn φ (Icc 0 t)) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0 : ℝ), ∀ u ∈ Icc 0 t, ∀ x y,
      |r (h * φ u) x y - r 0 x y| ≤ C * |h| := by
  have hd : HasDerivAt r r' 0 :=
    hasDerivAt_pi.2 fun x => hasDerivAt_pi.2 fun y => hr' x y
  obtain ⟨C, hC0, hC⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, ht⟩)
  refine ⟨C * B, mul_nonneg hC0.le hB0, ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hC.bound
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hδ (by positivity : 0 < B + 1))]
    with h hh u hu x y
  rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_div_iff₀ (by positivity)] at hh
  have hk : |h * φ u| ≤ |h| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB u hu) (abs_nonneg _)
  have hmem : h * φ u ∈ Metric.ball (0 : ℝ) δ := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    refine hk.trans_lt (lt_of_le_of_lt ?_ hh)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
  have h1 := hball _ hmem
  rw [sub_zero, Real.norm_eq_abs] at h1
  have h2 := (norm_le_pi_norm ((r (h * φ u) - r 0) x) y).trans
    (norm_le_pi_norm (r (h * φ u) - r 0) x)
  refine (h2.trans (h1.trans (mul_le_mul_of_nonneg_left hk hC0.le))).trans_eq ?_
  ring

omit [DecidableEq ι] in
/-- `|∑_y a_y b_y| ≤ n c M` for `n` terms with `|a_y| ≤ c` and `|b_y| ≤ M`. -/
private theorem abs_sum_mul_le_card {a b : ι → ℝ} {c M : ℝ} (hc : 0 ≤ c) (ha : ∀ y, |a y| ≤ c)
    (hb : ∀ y, |b y| ≤ M) : |∑ y, a y * b y| ≤ Fintype.card ι * (c * M) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => c * M) fun y _ => ?_).trans_eq ?_
  · rw [abs_mul]
    exact mul_le_mul (ha y) (hb y) (abs_nonneg _) hc
  · rw [sum_const, card_univ, nsmul_eq_mul]

/-- The distribution at a given time depends continuously on the field at `h = 0`. -/
private theorem tendsto_distribution_field {q : ℝ → ℝ → ι → ι → ℝ} {r₀ : ι → ι → ℝ}
    {p : ℝ → ℝ → ι → ℝ} {p₀ : ι → ℝ} {t C : ℝ} (hC : 0 ≤ C) (hqc : ∀ h x y, Continuous (q h · x y))
    (hq0 : ∀ u x y, q 0 u x y = r₀ x y) (hp : ∀ h, SolvesMasterEquation (q h) (p h) (Icc 0 t))
    (h0 : ∀ h, p h 0 = p₀) (hdist : ∀ h, ∀ u ∈ Icc 0 t, IsDistribution (p h u))
    (hsmall : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ u ∈ Icc 0 t, ∀ x y, |q h u x y - r₀ x y| ≤ C * |h|)
    {u : ℝ} (hu : u ∈ Icc 0 t) (x : ι) :
    Tendsto (fun h => p h u x) (𝓝 0) (𝓝 (p 0 u x)) := by
  set g : ι → ℝ := Pi.single x 1 with hg
  have hval : ∀ h, ∑ z, p h u z * g z = p h u x := fun h => by
    simp [hg, Pi.single_apply]
  obtain ⟨M, hM0, hM⟩ := exists_abs_transitionOp_sub_le r₀ u g
  have hkey : ∀ h, p h u x - ∑ z, p₀ z * transitionOp r₀ u g z
      = ∫ v in (0 : ℝ)..u, ∑ z, p h v z * ∑ y, (q h v z y - r₀ z y)
        * (transitionOp r₀ (u - v) g y - transitionOp r₀ (u - v) g z) := by
    intro h
    rw [← hval h, ← h0 h]
    exact duhamel hu.1 (hqc h)
      (fun v hv z => (hp h v ⟨hv.1, hv.2.trans hu.2⟩ z).mono (Icc_subset_Icc_right hu.2)) g
  have h00 : p 0 u x = ∑ z, p₀ z * transitionOp r₀ u g z := by
    have hq : q 0 = fun _ => r₀ := funext fun v => funext fun y => funext fun z => hq0 v y z
    have h := sum_mul_eq_transitionOp (r := r₀) (p := p 0) (t := u)
      (fun v hv z => hq ▸ (hp 0 v ⟨hv.1, hv.2.trans hu.2⟩ z).mono (Icc_subset_Icc_right hu.2))
      le_rfl hu.1 g
    rwa [hval, h0, sub_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun h => Fintype.card ι * (C * |h| * M) * u) ?_ ?_
  · filter_upwards [hsmall] with h hh
    rw [h00, hkey h]
    refine (norm_integral_le_of_norm_le_const
      (C := Fintype.card ι * (C * |h| * M)) fun v hv => ?_).trans_eq ?_
    · rw [uIoc_of_le hu.1] at hv
      have hvu : v ∈ Icc 0 u := ⟨hv.1.le, hv.2⟩
      have hvt : v ∈ Icc 0 t := ⟨hv.1.le, hv.2.trans hu.2⟩
      exact (hdist h v hvt).abs_sum_mul_le fun z =>
        abs_sum_mul_le_card (mul_nonneg hC (abs_nonneg _)) (fun y => hh v hvt z y)
          fun y => hM v hvu z y
    · rw [sub_zero, abs_of_nonneg hu.1]
  · have h : Continuous fun h : ℝ => Fintype.card ι * (C * |h| * M) * u := by fun_prop
    simpa using h.tendsto 0

/-- **The linear response**: if the rates `r h` depend on a field `h` and the field at the time `u`
is `h φ(u)`, then the derivative of `⟨f⟩_t` with respect to `h` at `h = 0` is
`∫_0^t φ(u) R(t, u) du`. -/
theorem hasDerivAt_mean_field {r : ℝ → ι → ι → ℝ} {r' : ι → ι → ℝ} {φ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hr : ∀ h, IsRateMatrix (r h)) (hrc : ∀ x y, Continuous fun h => r h x y)
    (hr' : ∀ x y, HasDerivAt (fun h => r h x y) (r' x y) 0) (hφ : Continuous φ)
    {p : ℝ → ℝ → ι → ℝ} (hp : ∀ h, SolvesMasterEquation (fun u => r (h * φ u)) (p h) (Icc 0 t))
    {p₀ : ι → ℝ} (h0 : ∀ h, p h 0 = p₀) (hp₀ : IsDistribution p₀) (f : ι → ℝ) :
    HasDerivAt (fun h => ∑ x, p h t x * f x)
      (∫ u in (0 : ℝ)..t, φ u * responseKernel (r 0) r' (p 0) f t u) 0 := by
  have hqc : ∀ h x y, Continuous fun u => r (h * φ u) x y := fun h x y =>
    (hrc x y).comp (continuous_const.mul hφ)
  have hdist : ∀ h, ∀ u ∈ Icc 0 t, IsDistribution (p h u) := fun h =>
    isDistribution_of_solves (fun x y => (hqc h x y).continuousOn) (fun u _ => hr _) (hp h)
      (h0 h ▸ hp₀)
  obtain ⟨C, hC0, hsmall⟩ := exists_eventually_abs_sub_le ht hr' hφ.continuousOn
  have hpcont : ∀ u ∈ Icc 0 t, ∀ x, Tendsto (fun h => p h u x) (𝓝 0) (𝓝 (p 0 u x)) :=
    fun u hu x => tendsto_distribution_field (q := fun h u => r (h * φ u)) (r₀ := r 0) hC0 hqc
      (fun u x y => by simp only [zero_mul]) hp h0 hdist hsmall hu x
  -- the difference quotient
  obtain ⟨M, hM0, hM⟩ := exists_abs_transitionOp_sub_le (r 0) t f
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set F : ℝ → ℝ → ℝ := fun h u => ∑ x, p h u x * ∑ y, (h⁻¹ * (r (h * φ u) x y - r 0 x y))
    * (transitionOp (r 0) (t - u) f y - transitionOp (r 0) (t - u) f x) with hF
  have h00 : ∑ x, p 0 t x * f x = ∑ x, p₀ x * transitionOp (r 0) t f x := by
    have h := sum_mul_eq_transitionOp (r := r 0) (p := p 0)
      (by simpa only [zero_mul] using hp 0) le_rfl ht f
    rwa [h0, sub_zero] at h
  have hquot : ∀ h : ℝ, h⁻¹ • ((∑ x, p (0 + h) t x * f x) - ∑ x, p 0 t x * f x)
      = ∫ u in (0 : ℝ)..t, F h u := by
    intro h
    have hd := duhamel (r₀ := r 0) ht (hqc h) (hp h) f
    rw [h0] at hd
    rw [zero_add, h00, hd, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hF, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have hlim : Tendsto (fun h => ∫ u in (0 : ℝ)..t, F h u) (𝓝[≠] 0)
      (𝓝 (∫ u in (0 : ℝ)..t, φ u * responseKernel (r 0) r' (p 0) f t u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => Fintype.card ι * (C * M)) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun h => ?_
      have hc : ContinuousOn (F h) (Icc 0 t) := continuousOn_sum_mul_increments (hp h)
        (a := fun u x y => h⁻¹ * (r (h * φ u) x y - r 0 x y))
        (fun x y => continuous_const.mul ((hqc h x y).sub continuous_const)) f
      rw [uIoc_of_le ht]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh hh0
      refine Eventually.of_forall fun u hu => ?_
      rw [uIoc_of_le ht] at hu
      have hut : u ∈ Icc 0 t := ⟨hu.1.le, hu.2⟩
      refine (hdist h u hut).abs_sum_mul_le fun x => ?_
      refine abs_sum_mul_le_card hC0 (fun y => ?_) fun y => hM u hut x y
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 hh0), mul_comm |h|]
      exact hh u hut x y
    · refine Eventually.of_forall fun u hu => ?_
      rw [uIoc_of_le ht] at hu
      have hut : u ∈ Icc 0 t := ⟨hu.1.le, hu.2⟩
      have hrate : ∀ x y, Tendsto (fun h => h⁻¹ * (r (h * φ u) x y - r 0 x y)) (𝓝[≠] 0)
          (𝓝 (r' x y * φ u)) := by
        intro x y
        have h1 : HasDerivAt (fun h => h * φ u) (φ u) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (φ u)
        have h2 : HasDerivAt (fun k => r k x y) (r' x y) (0 * φ u) := by
          rw [zero_mul]; exact hr' x y
        have h3 := hasDerivAt_iff_tendsto_slope_zero.1 (h2.comp 0 h1)
        simpa only [Function.comp_apply, zero_add, zero_mul, smul_eq_mul] using h3
      have e : φ u * responseKernel (r 0) r' (p 0) f t u
          = ∑ x, p 0 u x * ∑ y, (r' x y * φ u)
            * (transitionOp (r 0) (t - u) f y - transitionOp (r 0) (t - u) f x) := by
        simp only [responseKernel, mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      rw [e]
      refine tendsto_finsetSum _ fun x _ => ?_
      refine ((hpcont u hut x).mono_left nhdsWithin_le_nhds).mul ?_
      exact tendsto_finsetSum _ fun y _ => (hrate x y).mul_const _
  exact hlim.congr fun h => (hquot h).symm

omit [DecidableEq ι] in
/-- **The fluctuation–dissipation theorem** for jump processes: if the rates `r h` are in detailed
balance with the canonical distribution of the energy `E - h g`, then in equilibrium without field
the response of `f` to the field is `R(t, s) = β ∂_s ⟨f(t) g(s)⟩`. -/
theorem fluctuation_dissipation {r : ℝ → ι → ι → ℝ} {r' : ι → ι → ℝ} {E g : ι → ℝ}
    {β : ℝ} (hr' : ∀ x y, HasDerivAt (fun h => r h x y) (r' x y) 0)
    (hdb : ∀ h x y, canonical (fun z => E z - h * g z) β x * r h x y
      = canonical (fun z => E z - h * g z) β y * r h y x) (f : ι → ℝ) (t s : ℝ) :
    HasDerivAt (fun s => β * twoTime (r 0) (fun _ => canonical E β) f g t s)
      (responseKernel (r 0) r' (fun _ => canonical E β) f t s) s := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa [twoTime, responseKernel] using hasDerivAt_const s (0 : ℝ)
  set μ := canonical E β with hμ
  set u := transitionOp (r 0) (t - s) f with hu
  have hE : (fun z => E z - 0 * g z) = E := funext fun z => by rw [zero_mul, sub_zero]
  have hsym : ∀ x y, μ x * r 0 x y = μ y * r 0 y x := fun x y => by
    have h := hdb 0 x y
    rwa [hE] at h
  -- the derivative of detailed balance with respect to the field
  have hexp : ∀ h x y, Real.exp (-β * E x) * (Real.exp (β * g x * h) * r h x y)
      = Real.exp (-β * E y) * (Real.exp (β * g y * h) * r h y x) := by
    intro h x y
    have h1 := hdb h x y
    have hZ := (partitionFunction_pos (fun z => E z - h * g z) β).ne'
    unfold canonical at h1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_left_inj₀ hZ] at h1
    have e : ∀ z, Real.exp (-β * (E z - h * g z))
        = Real.exp (-β * E z) * Real.exp (β * g z * h) := fun z => by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, e] at h1
    simpa only [mul_assoc] using h1
  have hder : ∀ x y, μ x * r' x y - μ y * r' y x = β * (μ x * r 0 x y) * (g y - g x) := by
    intro x y
    have hd : ∀ x y, HasDerivAt
        (fun h => Real.exp (-β * E x) * (Real.exp (β * g x * h) * r h x y))
        (Real.exp (-β * E x) * (β * g x * r 0 x y + r' x y)) 0 := fun x y => by
      have he : HasDerivAt (fun h => Real.exp (β * g x * h)) (β * g x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (β * g x)).exp
      refine ((he.mul (hr' x y)).const_mul _).congr_deriv ?_
      rw [mul_zero, Real.exp_zero, one_mul]
    have h := (hd x y).unique ((funext fun h => hexp h x y) ▸ hd y x)
    have hμx : ∀ z, μ z = Real.exp (-β * E z) / partitionFunction E β := fun z => rfl
    have hs := hsym x y
    simp only [hμx] at hs ⊢
    linear_combination (partitionFunction E β)⁻¹ * h
      - β * g y * hs
  have hP : ∀ x, HasDerivAt (fun s => transitionOp (r 0) (t - s) f x)
      (-(backwardOp (r 0) u x)) s := fun x => by
    have h := (hasDerivAt_pi.1 (hasDerivAt_transitionOp (r 0) f (t - s)) x).comp s
      ((hasDerivAt_id s).const_sub t)
    rwa [mul_neg_one] at h
  have hD : HasDerivAt (fun s => β * twoTime (r 0) (fun _ => μ) f g t s)
      (β * ∑ x, μ x * (g x * -(backwardOp (r 0) u x))) s := by
    unfold twoTime
    exact (HasDerivAt.fun_sum fun x _ => ((hP x).const_mul (g x)).const_mul (μ x)).const_mul β
  refine hD.congr_deriv ?_
  -- both sides are sums over pairs that may be symmetrized
  have hswap : ∀ F : ι → ι → ℝ, ∑ x, ∑ y, F x y = ∑ x, ∑ y, (F x y + F y x) / 2 := fun F => by
    simp only [← sum_div, sum_add_distrib]
    rw [sum_comm (f := fun x y => F y x)]
    ring
  have h1 : β * ∑ x, μ x * (g x * -(backwardOp (r 0) u x))
      = ∑ x, ∑ y, -(β * g x * (μ x * r 0 x y) * (u y - u x)) := by
    simp only [backwardOp_apply, ← sum_neg_distrib, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have h2 : responseKernel (r 0) r' (fun _ => μ) f t s
      = ∑ x, ∑ y, μ x * r' x y * (u y - u x) := by
    simp only [responseKernel, ← hu, mul_sum, mul_assoc]
  rw [h1, h2, hswap, hswap fun x y => μ x * r' x y * (u y - u x)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  linear_combination (-(u y - u x) / 2) * hder x y
    - (β * g y * (u y - u x) / 2) * hsym x y

end PhysicsMath.StatisticalMechanics.OrderingDynamics
