module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Mathematics.LorentzianFourier

/-!
# A particle in a trap driven by noise with a memory

An active particle whose self-propulsion `u(t)` is a random force with the correlation
`⟨u(t) u(s)⟩ = (D/τ) e^{-|t-s|/τ}` moves in a harmonic trap, `x' = -k x + u`. In the stationary
state

`⟨x²⟩ = D/(k (1 + k τ))`.

For `τ = 0` this is equipartition with the temperature `D`. For `τ > 0` the "temperature" `k ⟨x²⟩`
depends on the trap: no single temperature describes the particle, and the relation between the
fluctuations and the static response `1/k` to a force fails.

## Physical assumptions
The equation `x' = -k x + u` and the correlation of the noise (`IsColouredNoise`) are the
description of the particle. Nothing else is assumed about the noise; it need not be Gaussian.

Not covered: the distribution of the position, and moving particles in other potentials.

## Main definitions
- `IsColouredNoise`
- `trappedPosition`: the solution of `x' = -k x + u` with `x(0) = 0`

## Main results
- `hasDerivAt_trappedPosition`
- `tendsto_integral_sq_trappedPosition`: `⟨x²⟩ → D/(k (1 + k τ))`
- `effectiveTemperature_injOn`, `not_tendsto_same_temperature`: it depends on the trap
- `exists_isColouredNoise`: such noise exists

## References
- G. Szamel, *Self-propelled particle in an external potential: Existence of an effective
  temperature*, Phys. Rev. E **90**, 012111 (2014)
-/

@[expose] public section

open Real MeasureTheory Set Filter intervalIntegral Function
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

open Mathematics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {u : ℝ → Ω → ℝ} {D τ k t : ℝ}

/-- **Noise with a memory**: a process with continuous paths and the correlation
`⟨u(t) u(s)⟩ = (D/τ) e^{-|t-s|/τ}`. -/
structure IsColouredNoise (u : ℝ → Ω → ℝ) (P : Measure Ω) (D τ : ℝ) : Prop where
  continuous : ∀ ω, Continuous fun t => u t ω
  measurable : ∀ t, Measurable (u t)
  memLp : ∀ t, MemLp (u t) 2 P
  correlation : ∀ t s, ∫ ω, u t ω * u s ω ∂P = D / τ * exp (-|t - s| / τ)

/-- The position of the particle that starts at `0`: `x(t) = ∫₀ᵗ e^{-k (t-s)} u(s) ds`. -/
noncomputable def trappedPosition (k : ℝ) (u : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in 0..t, exp (-k * (t - s)) * u s ω

/-- The position obeys `x' = -k x + u`. -/
theorem hasDerivAt_trappedPosition {ω : Ω} (hu : Continuous fun t => u t ω) (k t : ℝ) :
    HasDerivAt (fun t => trappedPosition k u t ω)
      (-k * trappedPosition k u t ω + u t ω) t := by
  have hc : Continuous fun s => exp (k * s) * u s ω := by fun_prop
  have e : ∀ t, trappedPosition k u t ω = exp (-k * t) * ∫ s in 0..t, exp (k * s) * u s ω :=
    fun t => by
      rw [trappedPosition, ← intervalIntegral.integral_const_mul]
      refine integral_congr fun s _ => ?_
      rw [← mul_assoc, ← exp_add]
      ring_nf
  simp only [e]
  have h1 : HasDerivAt (fun t => exp (-k * t)) (exp (-k * t) * -k) t := by
    simpa using ((hasDerivAt_id t).const_mul (-k)).exp
  refine (h1.mul (hc.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv ?_
  have h2 : exp (-k * t) * exp (k * t) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  linear_combination (u t ω) * h2

/-! ### The mean square -/

/-- The mean square of the position as a double integral of the correlation. -/
private theorem integral_sq_eq [IsFiniteMeasure P] (h : IsColouredNoise u P D τ) (ht : 0 ≤ t) :
    ∫ ω, trappedPosition k u t ω ^ 2 ∂P
      = ∫ s in 0..t, ∫ r in 0..t,
        exp (-k * (t - s)) * exp (-k * (t - r)) * (D / τ * exp (-|s - r| / τ)) := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 t) with hμ
  set e : ℝ → ℝ := fun s => exp (-k * (t - s)) with he
  have hec : Continuous e := by
    rw [he]
    fun_prop
  have hum : Measurable (uncurry u) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable h.continuous
      fun s => (h.measurable s).stronglyMeasurable).measurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t) hec.continuousOn
  set G : Ω → ℝ × ℝ → ℝ := fun ω z => e z.1 * u z.1 ω * (e z.2 * u z.2 ω) with hGdef
  have hGm : Measurable (uncurry G) := by
    have h1 : Measurable fun p : Ω × (ℝ × ℝ) => u p.2.1 p.1 :=
      hum.comp (measurable_snd.fst.prodMk measurable_fst)
    have h2 : Measurable fun p : Ω × (ℝ × ℝ) => u p.2.2 p.1 :=
      hum.comp (measurable_snd.snd.prodMk measurable_fst)
    exact ((hec.measurable.comp measurable_snd.fst).mul h1).mul
      ((hec.measurable.comp measurable_snd.snd).mul h2)
  have hvar : ∀ s, ∫ ω, u s ω ^ 2 ∂P = D / τ := fun s => by
    simp only [pow_two]
    rw [h.correlation, sub_self, abs_zero, neg_zero, zero_div, exp_zero, mul_one]
  have hmem : ∀ᵐ z ∂μ.prod μ, z.1 ∈ Icc 0 t ∧ z.2 ∈ Icc 0 t := by
    rw [hμ, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    exact ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩
  have hfin : IsFiniteMeasure μ := by
    rw [hμ]
    infer_instance
  have hG : Integrable (uncurry G) (P.prod (μ.prod μ)) := by
    rw [integrable_prod_iff' hGm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z =>
      ((h.memLp z.1).const_mul (e z.1)).integrable_mul ((h.memLp z.2).const_mul (e z.2)), ?_⟩
    refine Integrable.of_bound
      (hGm.stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable (C ^ 2 * (D / τ)) ?_
    filter_upwards [hmem] with z hz
    have hi : Integrable (fun ω => C ^ 2 * ((u z.1 ω ^ 2 + u z.2 ω ^ 2) / 2)) P :=
      (((h.memLp z.1).integrable_sq.add (h.memLp z.2).integrable_sq).div_const 2).const_mul _
    rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi
      (ae_of_all _ fun ω => ?_)).trans_eq ?_
    · have h1 := hC _ hz.1
      have h2 := hC _ hz.2
      have hC0 : 0 ≤ C := (norm_nonneg _).trans h1
      simp only [uncurry, hGdef, norm_mul]
      calc ‖e z.1‖ * ‖u z.1 ω‖ * (‖e z.2‖ * ‖u z.2 ω‖)
          ≤ C * ‖u z.1 ω‖ * (C * ‖u z.2 ω‖) := by gcongr
        _ = C ^ 2 * (‖u z.1 ω‖ * ‖u z.2 ω‖) := by ring
        _ ≤ C ^ 2 * ((u z.1 ω ^ 2 + u z.2 ω ^ 2) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
          have := two_mul_le_add_sq ‖u z.1 ω‖ ‖u z.2 ω‖
          simp only [norm_eq_abs, sq_abs] at this ⊢
          linarith
    · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_div,
        MeasureTheory.integral_add (h.memLp z.1).integrable_sq
        (h.memLp z.2).integrable_sq, hvar, hvar, add_self_div_two]
  have hsq : ∀ ω, trappedPosition k u t ω ^ 2 = ∫ z, G ω z ∂μ.prod μ := fun ω => by
    rw [hGdef, integral_prod_mul (fun s => e s * u s ω) (fun s => e s * u s ω), pow_two,
      trappedPosition, integral_of_le ht]
  have hcorr : ∀ z : ℝ × ℝ, ∫ ω, G ω z ∂P
      = e z.1 * e z.2 * (D / τ * exp (-|z.1 - z.2| / τ)) := fun z => by
    rw [← h.correlation, ← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => by
      simp only [hGdef]
      ring)
  rw [integral_congr_ae (ae_of_all _ hsq), integral_integral_swap hG]
  simp only [hcorr]
  have hi : Integrable (fun z : ℝ × ℝ => e z.1 * e z.2 * (D / τ * exp (-|z.1 - z.2| / τ)))
      (μ.prod μ) := by
    have := hG.integral_prod_right
    simp only [uncurry, hcorr] at this
    exact this
  rw [integral_prod _ hi, integral_of_le ht]
  simp only [integral_of_le ht, he, hμ]

/-- The inner integral `h(a) = ∫₀ᵃ e^{-k b - (a - b)/τ} db`. -/
private noncomputable def memoryIntegral (k lam a : ℝ) : ℝ :=
  ∫ b in 0..a, exp (-k * b - lam * (a - b))

private theorem hasDerivAt_memoryIntegral (k lam a : ℝ) :
    HasDerivAt (memoryIntegral k lam) (exp (-k * a) - lam * memoryIntegral k lam a) a := by
  have e : memoryIntegral k lam
      = fun a => exp (-lam * a) * ∫ b in 0..a, exp ((lam - k) * b) := funext fun a => by
    rw [memoryIntegral, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun b _ => ?_
    rw [← exp_add]
    ring_nf
  have hc : Continuous fun b => exp ((lam - k) * b) := by fun_prop
  have h1 : HasDerivAt (fun a => exp (-lam * a)) (exp (-lam * a) * -lam) a := by
    simpa using ((hasDerivAt_id a).const_mul (-lam)).exp
  have h2 : exp (-lam * a) * exp ((lam - k) * a) = exp (-k * a) := by
    rw [← exp_add]
    ring_nf
  rw [e]
  refine (h1.mul (hc.integral_hasStrictDerivAt 0 a).hasDerivAt).congr_deriv ?_
  linear_combination h2

/-- The double integral of the correlation. -/
private theorem double_integral_eq {lam : ℝ} (hk : k ≠ 0) (hkl : lam + k ≠ 0) (ht : 0 ≤ t) :
    ∫ s in 0..t, ∫ r in 0..t,
        exp (-k * (t - s)) * exp (-k * (t - r)) * exp (-lam * |s - r|)
      = 2 / (lam + k) * ((1 - exp (-(2 * k) * t)) / (2 * k)
        - exp (-k * t) * memoryIntegral k lam t) := by
  -- the times before `t`: `a = t - s`, `b = t - r`
  have hsub : ∫ s in 0..t, ∫ r in 0..t,
        exp (-k * (t - s)) * exp (-k * (t - r)) * exp (-lam * |s - r|)
      = ∫ a in 0..t, ∫ b in 0..t, exp (-k * a) * exp (-k * b) * exp (-lam * |a - b|) := by
    have hrefl : ∀ f : ℝ → ℝ, ∫ x in 0..t, f (t - x) = ∫ x in 0..t, f x := fun f => by
      rw [integral_comp_sub_left, sub_self, sub_zero]
    rw [← hrefl fun a => ∫ b in 0..t, exp (-k * a) * exp (-k * b) * exp (-lam * |a - b|)]
    refine integral_congr fun s _ => ?_
    rw [← hrefl fun b => exp (-k * (t - s)) * exp (-k * b) * exp (-lam * |t - s - b|)]
    refine integral_congr fun r _ => ?_
    rw [show t - s - (t - r) = -(s - r) by ring, abs_neg]
  have hinner : ∀ a ∈ uIcc 0 t,
      ∫ b in 0..t, exp (-k * a) * exp (-k * b) * exp (-lam * |a - b|)
      = exp (-k * a) * memoryIntegral k lam a
        + (exp (-(2 * k) * a) - exp (-k * t) * exp (-k * a - lam * (t - a))) / (lam + k) := by
    intro a ha
    rw [uIcc_of_le ht] at ha
    have hc : Continuous fun b => exp (-k * b) * exp (-lam * |a - b|) := by fun_prop
    have h1 : ∫ b in 0..a, exp (-k * b) * exp (-lam * |a - b|) = memoryIntegral k lam a := by
      refine integral_congr fun b hb => ?_
      rw [uIcc_of_le ha.1] at hb
      rw [abs_of_nonneg (sub_nonneg.2 hb.2), ← exp_add]
      ring_nf
    have h2 : ∫ b in a..t, exp (-k * b) * exp (-lam * |a - b|)
        = (exp (-k * a) - exp (lam * a - (lam + k) * t)) / (lam + k) := by
      have hd : ∀ b, HasDerivAt (fun b => -exp (lam * a - (lam + k) * b) / (lam + k))
          (exp (lam * a - (lam + k) * b)) b := fun b => by
        refine ((((hasDerivAt_id' b).const_mul (lam + k)).const_sub (lam * a)).exp.neg.div_const
          (lam + k)).congr_deriv ?_
        field_simp
      have e : ∫ b in a..t, exp (-k * b) * exp (-lam * |a - b|)
          = ∫ b in a..t, exp (lam * a - (lam + k) * b) := by
        refine integral_congr fun b hb => ?_
        rw [uIcc_of_le ha.2] at hb
        rw [abs_of_nonpos (sub_nonpos.2 hb.1), ← exp_add]
        ring_nf
      rw [e, integral_eq_sub_of_hasDerivAt (fun b _ => hd b)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        show lam * a - (lam + k) * a = -k * a by ring]
      ring
    simp only [mul_assoc]
    rw [intervalIntegral.integral_const_mul, ← integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a t), h1, h2, mul_add,
      ← mul_div_assoc, mul_sub, ← exp_add, ← exp_add, ← exp_add]
    ring_nf
  set h := memoryIntegral k lam with hh
  have hhc : Continuous h :=
    continuous_iff_continuousAt.2 fun a => (hasDerivAt_memoryIntegral k lam a).continuousAt
  have hi₁ : IntervalIntegrable (fun a => exp (-k * a) * h a) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi₂ : IntervalIntegrable (fun a => exp (-(2 * k) * a)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi₃ : IntervalIntegrable (fun a => exp (-k * a - lam * (t - a))) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h2k : ∫ a in 0..t, exp (-(2 * k) * a) = (1 - exp (-(2 * k) * t)) / (2 * k) := by
    have hd : ∀ a, HasDerivAt (fun a => -exp (-(2 * k) * a) / (2 * k)) (exp (-(2 * k) * a)) a :=
      fun a => by
        refine (((hasDerivAt_id' a).const_mul (-(2 * k))).exp.neg.div_const
          (2 * k)).congr_deriv ?_
        field_simp
    rw [integral_eq_sub_of_hasDerivAt (fun a _ => hd a) hi₂, mul_zero, exp_zero]
    ring
  have hfirst : ∫ a in 0..t, exp (-k * a) * h a
      = ((1 - exp (-(2 * k) * t)) / (2 * k) - exp (-k * t) * h t) / (lam + k) := by
    have hd : ∀ a, HasDerivAt (fun a => exp (-k * a) * h a)
        (exp (-(2 * k) * a) - (lam + k) * (exp (-k * a) * h a)) a := fun a => by
      have h1 : HasDerivAt (fun a => exp (-k * a)) (exp (-k * a) * -k) a := by
        simpa using ((hasDerivAt_id a).const_mul (-k)).exp
      refine (h1.mul (hasDerivAt_memoryIntegral k lam a)).congr_deriv ?_
      have h2 : exp (-k * a) * exp (-k * a) = exp (-(2 * k) * a) := by
        rw [← exp_add]
        ring_nf
      rw [← hh]
      linear_combination h2
    have := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun a _ => hd a)
      (hi₂.sub (hi₁.const_mul _))
    have h0 : h 0 = 0 := integral_same
    rw [intervalIntegral.integral_sub hi₂ (hi₁.const_mul _), intervalIntegral.integral_const_mul,
      h2k, h0, mul_zero, sub_zero] at this
    rw [eq_div_iff hkl]
    linear_combination -this
  have htail : ∫ a in 0..t, exp (-k * a - lam * (t - a)) = h t := by
    rw [hh, memoryIntegral]
  rw [hsub, integral_congr hinner, intervalIntegral.integral_add hi₁
    ((hi₂.sub (hi₃.const_mul _)).div_const _), intervalIntegral.integral_div,
    intervalIntegral.integral_sub hi₂ (hi₃.const_mul _), intervalIntegral.integral_const_mul,
    hfirst, h2k, htail]
  ring

/-! ### The stationary state -/

/-- The mean square of the position of a particle that started at `0` a time `t` ago. -/
theorem integral_sq_trappedPosition [IsFiniteMeasure P] (h : IsColouredNoise u P D τ)
    (hk : 0 < k) (hτ : 0 < τ) (ht : 0 ≤ t) :
    ∫ ω, trappedPosition k u t ω ^ 2 ∂P
      = D / τ * (2 / (1 / τ + k) * ((1 - exp (-(2 * k) * t)) / (2 * k)
        - exp (-k * t) * ∫ b in 0..t, exp (-k * b - 1 / τ * (t - b)))) := by
  have hkl : 1 / τ + k ≠ 0 := (add_pos (div_pos one_pos hτ) hk).ne'
  have e : ∀ s r : ℝ, exp (-k * (t - s)) * exp (-k * (t - r)) * (D / τ * exp (-|s - r| / τ))
      = D / τ * (exp (-k * (t - s)) * exp (-k * (t - r)) * exp (-(1 / τ) * |s - r|)) :=
    fun s r => by
      rw [show -(1 / τ) * |s - r| = -|s - r| / τ by ring]
      ring
  rw [integral_sq_eq h ht]
  simp only [e, intervalIntegral.integral_const_mul]
  rw [double_integral_eq hk.ne' hkl ht, memoryIntegral]

/-- **The stationary mean square** of the position is `D/(k (1 + k τ))`. -/
theorem tendsto_integral_sq_trappedPosition [IsFiniteMeasure P] (h : IsColouredNoise u P D τ)
    (hk : 0 < k) (hτ : 0 < τ) :
    Tendsto (fun t => ∫ ω, trappedPosition k u t ω ^ 2 ∂P) atTop
      (𝓝 (D / (k * (1 + k * τ)))) := by
  set I : ℝ → ℝ := fun t => ∫ b in 0..t, exp (-k * b - 1 / τ * (t - b)) with hI
  have hexp : ∀ c : ℝ, 0 < c → Tendsto (fun t => exp (-c * t)) atTop (𝓝 0) := fun c hc =>
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  -- the remainder tends to `0`
  have hrem : Tendsto (fun t => exp (-k * t) * I t) atTop (𝓝 0) := by
    have hbound : Tendsto (fun t => exp (-k * t) * (1 / k)) atTop (𝓝 0) := by
      simpa using (hexp k hk).mul_const (1 / k)
    refine squeeze_zero' ?_ ?_ hbound
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact mul_nonneg (exp_pos _).le (integral_nonneg ht fun _ _ => (exp_pos _).le)
    · filter_upwards [eventually_ge_atTop 0] with t ht
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have hd : ∀ b, HasDerivAt (fun b => -exp (-k * b) / k) (exp (-k * b)) b := fun b => by
        refine (((hasDerivAt_id' b).const_mul (-k)).exp.neg.div_const k).congr_deriv ?_
        field_simp
      have hi : IntervalIntegrable (fun b => exp (-k * b)) volume 0 t :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      refine (integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) _ _) hi
        fun b hb => ?_).trans ?_
      · refine exp_le_exp.2 ?_
        have := mul_nonneg (div_pos one_pos hτ).le (sub_nonneg.2 hb.2)
        linarith
      · rw [integral_eq_sub_of_hasDerivAt (fun b _ => hd b) hi, mul_zero, exp_zero,
          neg_div, neg_div, sub_neg_eq_add]
        have := div_nonneg (exp_pos (-k * t)).le hk.le
        linarith
  have hlim := ((((hexp (2 * k) (mul_pos two_pos hk)).const_sub 1).div_const (2 * k)).sub
    hrem).const_mul (2 / (1 / τ + k)) |>.const_mul (D / τ)
  have e : D / τ * (2 / (1 / τ + k) * ((1 - 0) / (2 * k) - 0)) = D / (k * (1 + k * τ)) := by
    have := hτ.ne'
    have := hk.ne'
    have : 1 + k * τ ≠ 0 := (add_pos one_pos (mul_pos hk hτ)).ne'
    field_simp
    ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [integral_sq_trappedPosition h hk hτ ht]

/-- **No single temperature**: for `τ > 0` the product `k ⟨x²⟩` of the stationary state,
`k · D/(k (1 + k τ))`, is different in different traps. -/
theorem effectiveTemperature_injOn (hD : D ≠ 0) (hτ : 0 < τ) :
    InjOn (fun k => k * (D / (k * (1 + k * τ)))) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have h1 : ∀ c : ℝ, 0 < c → c * (D / (c * (1 + c * τ))) = D / (1 + c * τ) := fun c hc => by
    have := hc.ne'
    field_simp
  dsimp only at hab
  rw [h1 a ha, h1 b hb, div_eq_mul_inv, div_eq_mul_inv] at hab
  have := inv_injective (mul_left_cancel₀ hD hab)
  exact mul_right_cancel₀ hτ.ne' (add_left_cancel this)

/-- There are no two traps with the same temperature: `k ⟨x²⟩` of the stationary state cannot
tend to the same number `T` for different `k`. -/
theorem not_tendsto_same_temperature [IsFiniteMeasure P] (h : IsColouredNoise u P D τ)
    (hD : D ≠ 0) (hτ : 0 < τ) {k₁ k₂ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hk : k₁ ≠ k₂) (T : ℝ) :
    ¬(Tendsto (fun t => k₁ * ∫ ω, trappedPosition k₁ u t ω ^ 2 ∂P) atTop (𝓝 T) ∧
      Tendsto (fun t => k₂ * ∫ ω, trappedPosition k₂ u t ω ^ 2 ∂P) atTop (𝓝 T)) := by
  rintro ⟨a, b⟩
  have e₁ := tendsto_nhds_unique a ((tendsto_integral_sq_trappedPosition h h₁ hτ).const_mul k₁)
  have e₂ := tendsto_nhds_unique b ((tendsto_integral_sq_trappedPosition h h₂ hτ).const_mul k₂)
  exact hk (effectiveTemperature_injOn hD hτ h₁ h₂ (e₁.symm.trans e₂))

/-! ### Such noise exists -/

/-- **Such noise exists**: `√(2D/τ) cos(W t + Φ)` with a random frequency `W` of Cauchy's
distribution of width `1/τ` and a uniform random phase `Φ`. -/
theorem exists_isColouredNoise (hD : 0 ≤ D) (hτ : 0 < τ) :
    ∃ (P : Measure (ℝ × ℝ)) (u : ℝ → ℝ × ℝ → ℝ), IsProbabilityMeasure P
      ∧ IsColouredNoise u P D τ := by
  have hw : 0 < 1 / τ := div_pos one_pos hτ
  have hwn : ∀ w, 0 ≤ lorentzian (1 / τ) w := fun w => by
    unfold lorentzian
    positivity
  set ν : Measure ℝ := volume.withDensity fun w => ENNReal.ofReal (lorentzian (1 / τ) w) with hν
  set φ : Measure ℝ := ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc 0 (2 * π)) with hφ
  -- the two distributions are probability measures
  have h0 : ∫ w, lorentzian (1 / τ) w = 1 := by
    have h := integral_exp_mul_lorentzian hw 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul,
      abs_zero, mul_zero, exp_zero, Complex.ofReal_one] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  have hνp : IsProbabilityMeasure ν := by
    constructor
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_lorentzian hw) (ae_of_all _ hwn), h0,
      ENNReal.ofReal_one]
  have hφp : IsProbabilityMeasure φ := by
    constructor
    rw [hφ, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  set A := √(2 * D / τ) with hA
  set u : ℝ → ℝ × ℝ → ℝ := fun t p => A * cos (p.1 * t + p.2) with hu
  have hum : ∀ t, Measurable (u t) := fun t => by
    rw [hu]
    fun_prop
  have hbound : ∀ t p, ‖u t p‖ ≤ A := fun t p => by
    rw [hu, norm_mul, norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
  have hmem : ∀ t, MemLp (u t) 2 (ν.prod φ) := fun t =>
    MemLp.of_bound (hum t).aestronglyMeasurable A (ae_of_all _ (hbound t))
  refine ⟨ν.prod φ, u, inferInstance, ⟨fun p => by
    rw [hu]
    fun_prop, hum, hmem, fun t s => ?_⟩⟩
  -- average over the phase
  have hphase : ∀ w, ∫ y, u t (w, y) * u s (w, y) ∂φ = D / τ * cos (w * (t - s)) := fun w => by
    have hd : ∀ y, HasDerivAt
        (fun y => (y * cos (w * (t - s)) + sin (w * (t + s) + 2 * y) / 2) / 2)
        (cos (w * t + y) * cos (w * s + y)) y := fun y => by
      have h1 := (((hasDerivAt_id' y).const_mul 2).const_add (w * (t + s))).sin.div_const 2
      refine ((((hasDerivAt_id' y).mul_const (cos (w * (t - s)))).add h1).div_const
        2).congr_deriv ?_
      have e1 : w * (t - s) = (w * t + y) - (w * s + y) := by ring
      have e2 : w * (t + s) + 2 * y = (w * t + y) + (w * s + y) := by ring
      rw [e1, e2]
      generalize w * t + y = a
      generalize w * s + y = b
      rw [cos_sub, cos_add]
      ring
    have hi : ∫ y in (0)..(2 * π), cos (w * t + y) * cos (w * s + y)
        = π * cos (w * (t - s)) := by
      rw [integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        show w * (t + s) + 2 * (2 * π) = w * (t + s) + (2 : ℕ) * (2 * π) by norm_num,
        sin_add_nat_mul_two_pi]
      ring_nf
    have hA2 : A ^ 2 = 2 * D / τ := sq_sqrt (div_nonneg (by linarith) hτ.le)
    have e : ∀ y, u t (w, y) * u s (w, y)
        = A ^ 2 * (cos (w * t + y) * cos (w * s + y)) := fun y => by
      simp only [hu]
      ring
    simp only [e]
    rw [hφ, MeasureTheory.integral_smul_measure, MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le (by positivity), hi,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hA2]
    have := pi_ne_zero
    field_simp
  have hint : Integrable (fun p => u t p * u s p) (ν.prod φ) := (hmem t).integrable_mul (hmem s)
  rw [integral_prod _ hint]
  simp only [hphase]
  -- average over the frequency
  have hcos : ∫ w, cos (w * (t - s)) ∂ν = exp (-|t - s| / τ) := by
    have h := integral_exp_mul_lorentzian hw (t - s)
    have hi : Integrable fun v : ℝ =>
        Complex.exp (-(Complex.I * (t - s : ℝ) * v)) * lorentzian (1 / τ) v := by
      refine (integrable_lorentzian hw).ofReal.bdd_mul (c := 1) (by
        exact (by fun_prop : Continuous fun v : ℝ =>
          Complex.exp (-(Complex.I * (t - s : ℝ) * v))).aestronglyMeasurable)
        (ae_of_all _ fun v => ?_)
      rw [Complex.norm_exp]
      simp
    have hre := congrArg Complex.re h
    rw [← RCLike.re_eq_complex_re, ← integral_re hi, RCLike.re_eq_complex_re,
      Complex.ofReal_re] at hre
    rw [hν, integral_withDensity_eq_integral_toReal_smul
      (by
        have := (continuous_lorentzian hw.ne').measurable
        fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      show -|t - s| / τ = -(1 / τ) * |t - s| by ring, ← hre]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [ENNReal.toReal_ofReal (hwn v), smul_eq_mul,
      Complex.re_mul_ofReal, Complex.exp_re]
    simp [mul_comm]
  rw [MeasureTheory.integral_const_mul, hcos]

end PhysicsMath.StatisticalMechanics.ActiveMatter
