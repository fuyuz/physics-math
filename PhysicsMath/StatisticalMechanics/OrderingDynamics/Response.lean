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
  have hP : ∀ x u, HasDerivAt (fun u => transitionOp r₀ (t - u) f x)
      (-(backwardOp r₀ (transitionOp r₀ (t - u) f) x)) u := fun x u => by
    have h := (hasDerivAt_pi.1 (hasDerivAt_transitionOp r₀ f (t - u)) x).comp u
      ((hasDerivAt_id u).const_sub t)
    rwa [mul_neg_one] at h
  have hd : ∀ u ∈ Icc 0 t, HasDerivWithinAt G (G' u) (Icc 0 t) u := fun u hu => by
    refine (HasDerivWithinAt.fun_sum fun x _ =>
      (hp u hu x).mul (hP x u).hasDerivWithinAt).congr_deriv ?_
    rw [sum_add_distrib, sum_masterRHS_mul_backward, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [backwardOp_apply, sub_mul, sum_sub_distrib]
    ring
  have hPc : ∀ x, Continuous fun u => transitionOp r₀ (t - u) f x := fun x =>
    continuous_iff_continuousAt.2 fun u => (hP x u).continuousAt
  have hpc : ∀ x, ContinuousOn (fun u => p u x) (Icc 0 t) := fun x u hu =>
    (hp u hu x).continuousWithinAt
  have hG'c : ContinuousOn G' (Icc 0 t) := by
    refine continuousOn_finsetSum _ fun x _ => (hpc x).mul ?_
    refine continuousOn_finsetSum _ fun y _ => ?_
    exact (((hq x y).sub continuous_const).mul ((hPc y).sub (hPc x))).continuousOn
  have h := integral_eq_sub_of_hasDeriv_right_of_le ht (f := G) (f' := G')
    (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => ((hd u (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)).hasDerivWithinAt)
    (hG'c.intervalIntegrable_of_Icc ht)
  rw [h]
  simp only [hG, sub_self, sub_zero, transitionOp_zero]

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
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := φ) (s := Icc 0 t)
    hφ.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, ht⟩)
  -- the rates are Lipschitz at `h = 0`
  obtain ⟨C, hC0, hC⟩ : ∃ C ≥ 0, ∀ᶠ k in 𝓝 (0 : ℝ), ∀ x y, |r k x y - r 0 x y| ≤ C * |k| := by
    have h : ∀ x y, ∀ᶠ k in 𝓝 (0 : ℝ), |r k x y - r 0 x y| ≤ (|r' x y| + 1) * |k| := by
      intro x y
      have h1 := (hasDerivAt_iff_isLittleO_nhds_zero.1 (hr' x y)).def one_pos
      filter_upwards [h1] with k hk
      simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, one_mul] at hk
      have h2 := abs_add_le (r k x y - r 0 x y - k * r' x y) (k * r' x y)
      rw [sub_add_cancel, abs_mul k] at h2
      linarith
    refine ⟨∑ x, ∑ y, (|r' x y| + 1),
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity, ?_⟩
    filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y => h x y] with k hk x y
    refine (hk x y).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact (single_le_sum (f := fun y => |r' x y| + 1) (fun _ _ => by positivity)
        (mem_univ y)).trans
      (single_le_sum (f := fun x => ∑ y, (|r' x y| + 1))
        (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ x))
  -- for small fields the difference of the rates is small at all times
  have hsmall : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ u ∈ Icc 0 t, ∀ x y,
      |r (h * φ u) x y - r 0 x y| ≤ C * B * |h| := by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hC
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hδ (by positivity : 0 < B + 1))]
      with h hh u hu x y
    rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_div_iff₀ (by positivity)] at hh
    have hφu : |φ u| ≤ B := hB u hu
    have hk : |h * φ u| ≤ |h| * B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hφu (abs_nonneg _)
    have hmem : h * φ u ∈ Metric.ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      refine hk.trans_lt (lt_of_le_of_lt ?_ hh)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
    refine (hball _ hmem x y).trans ((mul_le_mul_of_nonneg_left hk hC0).trans_eq ?_)
    ring
  -- a bound for the increments of the evolved observable
  have hinc : ∀ (s : ℝ) (g : ι → ℝ), ∃ M, 0 ≤ M ∧ ∀ u ∈ Icc 0 s, ∀ x y,
      |transitionOp (r 0) (s - u) g y - transitionOp (r 0) (s - u) g x| ≤ M := by
    intro s g
    have hc : Continuous fun u => transitionOp (r 0) (s - u) g :=
      (continuous_iff_continuousAt.2 fun τ =>
        (hasDerivAt_transitionOp (r 0) g τ).continuousAt).comp (by fun_prop)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 s) hc.continuousOn
    refine ⟨2 * max M 0, by positivity, fun u hu x y => (abs_sub _ _).trans ?_⟩
    rw [two_mul]
    exact add_le_add ((norm_le_pi_norm _ y).trans ((hM u hu).trans (le_max_left _ _)))
      ((norm_le_pi_norm _ x).trans ((hM u hu).trans (le_max_left _ _)))
  have hsum : ∀ (h u : ℝ), u ∈ Icc 0 t → ∀ (a : ι → ℝ) (M : ℝ), (∀ x, |a x| ≤ M) →
      |∑ x, p h u x * a x| ≤ M := by
    intro h u hu a M ha
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun x => p h u x * M) fun x _ => ?_).trans_eq ?_
    · rw [abs_mul, abs_of_nonneg ((hdist h u hu).nonneg x)]
      exact mul_le_mul_of_nonneg_left (ha x) ((hdist h u hu).nonneg x)
    · rw [← sum_mul, (hdist h u hu).sum_eq_one, one_mul]
  have hinner : ∀ (a b : ι → ℝ) (c M : ℝ), 0 ≤ c → (∀ y, |a y| ≤ c) → (∀ y, |b y| ≤ M) →
      |∑ y, a y * b y| ≤ Fintype.card ι * (c * M) := by
    intro a b c M hc ha hb
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => c * M) fun y _ => ?_).trans_eq ?_
    · rw [abs_mul]
      exact mul_le_mul (ha y) (hb y) (abs_nonneg _) hc
    · rw [sum_const, card_univ, nsmul_eq_mul]
  -- the distributions depend continuously on the field
  have hpcont : ∀ u ∈ Icc 0 t, ∀ x, Tendsto (fun h => p h u x) (𝓝 0) (𝓝 (p 0 u x)) := by
    intro u hu x
    set g : ι → ℝ := Pi.single x 1 with hg
    have hval : ∀ h, ∑ z, p h u z * g z = p h u x := fun h => by
      simp [hg, Pi.single_apply]
    obtain ⟨M, hM0, hM⟩ := hinc u g
    have hkey : ∀ h, p h u x - ∑ z, p₀ z * transitionOp (r 0) u g z
        = ∫ v in (0 : ℝ)..u, ∑ z, p h v z * ∑ y, (r (h * φ v) z y - r 0 z y)
          * (transitionOp (r 0) (u - v) g y - transitionOp (r 0) (u - v) g z) := by
      intro h
      rw [← hval h, ← h0 h]
      exact duhamel hu.1 (hqc h)
        (fun v hv z => (hp h v ⟨hv.1, hv.2.trans hu.2⟩ z).mono (Icc_subset_Icc_right hu.2)) g
    have h00 : p 0 u x = ∑ z, p₀ z * transitionOp (r 0) u g z := by
      have h := hkey 0
      simp only [zero_mul, sub_self, sum_const_zero, mul_zero, intervalIntegral.integral_zero] at h
      exact sub_eq_zero.1 h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun h => Fintype.card ι * (C * B * |h| * M) * u) ?_ ?_
    · filter_upwards [hsmall] with h hh
      rw [h00, hkey h]
      refine (norm_integral_le_of_norm_le_const
        (C := Fintype.card ι * (C * B * |h| * M)) fun v hv => ?_).trans_eq ?_
      · rw [uIoc_of_le hu.1] at hv
        have hvu : v ∈ Icc 0 u := ⟨hv.1.le, hv.2⟩
        have hvt : v ∈ Icc 0 t := ⟨hv.1.le, hv.2.trans hu.2⟩
        refine hsum h v hvt _ _ fun z => ?_
        exact hinner _ _ _ _ (mul_nonneg (mul_nonneg hC0 hB0) (abs_nonneg _))
          (fun y => hh v hvt z y) fun y => hM v hvu z y
      · rw [sub_zero, abs_of_nonneg hu.1]
    · have h : Continuous fun h : ℝ => Fintype.card ι * (C * B * |h| * M) * u := by fun_prop
      simpa using h.tendsto 0
  -- the difference quotient
  obtain ⟨M, hM0, hM⟩ := hinc t f
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set F : ℝ → ℝ → ℝ := fun h u => ∑ x, p h u x * ∑ y, (h⁻¹ * (r (h * φ u) x y - r 0 x y))
    * (transitionOp (r 0) (t - u) f y - transitionOp (r 0) (t - u) f x) with hF
  have h00 : ∑ x, p 0 t x * f x = ∑ x, p₀ x * transitionOp (r 0) t f x := by
    have h := duhamel (r₀ := r 0) ht (hqc 0) (hp 0) f
    simp only [zero_mul, sub_self, sum_const_zero, mul_zero, intervalIntegral.integral_zero,
      h0] at h
    exact sub_eq_zero.1 h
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
      (fun _ => Fintype.card ι * (C * B * M)) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun h => ?_
      have hc : ContinuousOn (F h) (Icc 0 t) := by
        have hPc : ∀ x, Continuous fun u => transitionOp (r 0) (t - u) f x := fun x =>
          (continuous_apply x).comp ((continuous_iff_continuousAt.2 fun τ =>
            (hasDerivAt_transitionOp (r 0) f τ).continuousAt).comp (by fun_prop))
        refine continuousOn_finsetSum _ fun x _ => ?_
        refine ContinuousOn.mul (fun u hu => (hp h u hu x).continuousWithinAt) ?_
        refine continuousOn_finsetSum _ fun y _ => Continuous.continuousOn ?_
        exact (continuous_const.mul ((hqc h x y).sub continuous_const)).mul ((hPc y).sub (hPc x))
      rw [uIoc_of_le ht]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh hh0
      refine Eventually.of_forall fun u hu => ?_
      rw [uIoc_of_le ht] at hu
      have hut : u ∈ Icc 0 t := ⟨hu.1.le, hu.2⟩
      refine hsum h u hut _ _ fun x => ?_
      refine hinner _ _ _ _ (mul_nonneg hC0 hB0) (fun y => ?_) fun y => hM u hut x y
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 hh0)]
      refine (hh u hut x y).trans_eq ?_
      ring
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
theorem fluctuation_dissipation [Nonempty ι] {r : ℝ → ι → ι → ℝ} {r' : ι → ι → ℝ} {E g : ι → ℝ}
    {β : ℝ} (hr' : ∀ x y, HasDerivAt (fun h => r h x y) (r' x y) 0)
    (hdb : ∀ h x y, canonical (fun z => E z - h * g z) β x * r h x y
      = canonical (fun z => E z - h * g z) β y * r h y x) (f : ι → ℝ) (t s : ℝ) :
    HasDerivAt (fun s => β * twoTime (r 0) (fun _ => canonical E β) f g t s)
      (responseKernel (r 0) r' (fun _ => canonical E β) f t s) s := by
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
