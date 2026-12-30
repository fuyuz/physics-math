module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Moments.Variance
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.Aging

/-!
# The number of jumps and anomalous diffusion

The number `N(t)` of jumps of the trap model up to the time `t` has the mean `U([0,t]) - 1`. Below
the glass transition it grows like `t^μ`, above it like `t/⟨τ⟩`. A walker that makes at each jump
an independent step with mean `0` and variance `a²` has `⟨x(t)²⟩ = a² ⟨N(t)⟩`: for `T < T_g` the
spreading is slower than in ordinary diffusion (**subdiffusion**, Montroll and Weiss, Scher and
Montroll), for `T > T_g` it is ordinary diffusion.

## Physical assumptions (inputs that describe the system)
Those of `Renewal`. For the walker: at each jump an independent step with mean `0` and finite
variance, independent of the waiting times. In the trap model the walker goes to a new trap at
every jump.

## Main definitions
- `jumpNumber τ₀ t`, `position τ₀ t`

## Main results
- `integral_jumpNumber`: `⟨N(t)⟩ = U([0,t]) - 1`
- `tendsto_integral_jumpNumber_below`, `tendsto_integral_jumpNumber_above`
- `integrable_and_integral_position_sq`: `⟨x(t)²⟩ = a² ⟨N(t)⟩`
- `tendsto_integral_position_sq_below`, `tendsto_integral_position_sq_above`

## References
- E. W. Montroll, G. H. Weiss, *Random Walks on Lattices. II*, J. Math. Phys. **6**, 167 (1965)
- H. Scher, E. W. Montroll, *Anomalous transit-time dispersion in amorphous solids*, Phys. Rev. B
  **12**, 2455 (1975)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics

variable {μ τ₀ t : ℝ}

/-- The number of jumps up to the time `t`. -/
noncomputable def jumpNumber (τ₀ t : ℝ) (ω : ℕ → ℝ × ℝ) : ℕ :=
  {n | jumpTime τ₀ (n + 1) ω ≤ t}.ncard

/-- If the jump times increase and exceed `t`, the jumps up to `t` are the first
`jumpNumber τ₀ t ω`. -/
theorem jumpTime_succ_le_iff_lt_jumpNumber {ω : ℕ → ℝ × ℝ}
    (hmono : Monotone fun n => jumpTime τ₀ n ω) (hex : ∃ n, t < jumpTime τ₀ n ω) (n : ℕ) :
    jumpTime τ₀ (n + 1) ω ≤ t ↔ n < jumpNumber τ₀ t ω := by
  classical
  have hex' : ∃ n, t < jumpTime τ₀ (n + 1) ω := by
    obtain ⟨n, hn⟩ := hex
    exact ⟨n, hn.trans_le (hmono (Nat.le_succ n))⟩
  have hiff : ∀ n, jumpTime τ₀ (n + 1) ω ≤ t ↔ n < Nat.find hex' := fun n => by
    constructor
    · intro h
      by_contra hn
      have h1 := hmono (Nat.succ_le_succ (not_lt.mp hn))
      exact absurd ((Nat.find_spec hex').trans_le (h1.trans h)) (lt_irrefl t)
    · exact fun h => not_lt.mp (Nat.find_min hex' h)
  have h : jumpNumber τ₀ t ω = Nat.find hex' := by
    have hs : {n | jumpTime τ₀ (n + 1) ω ≤ t} = Set.Iio (Nat.find hex') := Set.ext hiff
    rw [jumpNumber, hs, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  rw [h]
  exact hiff n

private theorem ae_jumpNumber_eq_tsum (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (t : ℝ) :
    ∀ᵐ ω ∂walkLaw μ, (jumpNumber τ₀ t ω : ℝ≥0∞)
      = ∑' n, {ω | jumpTime τ₀ (n + 1) ω ≤ t}.indicator 1 ω := by
  filter_upwards [ae_monotone_jumpTime hμ hτ₀, ae_exists_lt_jumpTime hμ hτ₀ t] with ω hm hex
  have h := jumpTime_succ_le_iff_lt_jumpNumber hm hex
  rw [tsum_eq_sum (s := Finset.range (jumpNumber τ₀ t ω))]
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun n hn => ?_]
    · simp
    · exact indicator_of_mem ((h n).mpr (Finset.mem_range.mp hn)) _
  · intro n hn
    exact indicator_of_notMem (fun hc => hn (Finset.mem_range.mpr ((h n).mp hc))) _

private theorem measurableSet_jumpTime_le (τ₀ t : ℝ) (n : ℕ) :
    MeasurableSet {ω | jumpTime τ₀ n ω ≤ t} :=
  measurableSet_le (measurable_jumpTime τ₀ n) measurable_const

theorem aemeasurable_jumpNumber (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (t : ℝ) :
    AEMeasurable (jumpNumber τ₀ t) (walkLaw μ) := by
  set F : (ℕ → ℝ × ℝ) → ℝ≥0∞ := fun ω => ∑' n,
    {ω | jumpTime τ₀ (n + 1) ω ≤ t}.indicator (1 : (ℕ → ℝ × ℝ) → ℝ≥0∞) ω with hF
  have hFm : Measurable F := Measurable.tsum fun n =>
    measurable_one.indicator (measurableSet_jumpTime_le τ₀ t (n + 1))
  refine ⟨fun ω => ⌊(F ω).toReal⌋₊, hFm.ennreal_toReal.nat_floor, ?_⟩
  filter_upwards [ae_jumpNumber_eq_tsum hμ hτ₀ t] with ω h
  have h' : F ω = (jumpNumber τ₀ t ω : ℝ≥0∞) := by rw [hF]; exact h.symm
  rw [h', ENNReal.toReal_natCast, Nat.floor_natCast]

private theorem lintegral_jumpNumber (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) :
    ∫⁻ ω, (jumpNumber τ₀ t ω : ℝ≥0∞) ∂walkLaw μ + 1 = renewalMeasure μ τ₀ (Icc 0 t) := by
  have := isProbabilityMeasure_walkLaw hμ
  have hlaw : ∀ n, (walkLaw μ).map (jumpTime τ₀ n) (Icc 0 t)
      = walkLaw μ {ω | jumpTime τ₀ n ω ≤ t} := fun n => by
    rw [Measure.map_apply (measurable_jumpTime τ₀ n) measurableSet_Icc]
    refine measure_congr (eventuallyEqSet_iff.mpr ?_)
    filter_upwards [ae_monotone_jumpTime hμ hτ₀] with ω hω
    refine and_iff_right (le_trans ?_ (hω (Nat.zero_le n)))
    simp [jumpTime]
  have h0 : walkLaw μ {ω | jumpTime τ₀ 0 ω ≤ t} = 1 := by
    have h : {ω : ℕ → ℝ × ℝ | jumpTime τ₀ 0 ω ≤ t} = univ :=
      eq_univ_of_forall fun ω => by simpa [jumpTime] using ht
    rw [h, measure_univ]
  rw [renewalMeasure, Measure.sum_apply _ measurableSet_Icc, tsum_congr hlaw,
    tsum_eq_zero_add' CompleteLattice.summable, h0, add_comm,
    lintegral_congr_ae (ae_jumpNumber_eq_tsum hμ hτ₀ t), lintegral_tsum fun n =>
      (measurable_one.indicator (measurableSet_jumpTime_le τ₀ t (n + 1))).aemeasurable]
  congr 1
  exact tsum_congr fun n => lintegral_indicator_one (measurableSet_jumpTime_le τ₀ t (n + 1))

/-- The number of jumps has a finite mean. -/
theorem integrable_jumpNumber (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) :
    Integrable (fun ω => (jumpNumber τ₀ t ω : ℝ)) (walkLaw μ) := by
  refine ⟨(measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
    (aemeasurable_jumpNumber hμ hτ₀ t) |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Nat.cast_nonneg _)]
  simp only [ENNReal.ofReal_natCast]
  refine (le_self_add :
    _ ≤ ∫⁻ ω, (jumpNumber τ₀ t ω : ℝ≥0∞) ∂walkLaw μ + 1).trans_lt ?_
  rw [lintegral_jumpNumber hμ hτ₀ ht]
  exact renewalMeasure_Icc_lt_top hμ hτ₀ t

/-- **The mean number of jumps** is `U([0,t]) - 1`. -/
theorem integral_jumpNumber (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) :
    ∫ ω, (jumpNumber τ₀ t ω : ℝ) ∂walkLaw μ = (renewalMeasure μ τ₀).real (Icc 0 t) - 1 := by
  have h := lintegral_jumpNumber hμ hτ₀ ht
  have hfin : ∫⁻ ω, (jumpNumber τ₀ t ω : ℝ≥0∞) ∂walkLaw μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (renewalMeasure_Icc_lt_top hμ hτ₀ t).ne ?_
    rw [← h]
    exact le_self_add
  rw [measureReal_def, ← h, ENNReal.toReal_add hfin ENNReal.one_ne_top, ENNReal.toReal_one,
    add_sub_cancel_right, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => Nat.cast_nonneg _)
      (integrable_jumpNumber hμ hτ₀ ht).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]

/-- **Below the glass transition the number of jumps grows like `t^μ`**:
`⟨N(t)⟩ (τ₀/t)^μ → sin(πμ)/(πμ Γ(1+μ))`. -/
theorem tendsto_integral_jumpNumber_below (hμ : 0 < μ) (hμ1 : μ < 1) (hτ₀ : 0 < τ₀) :
    Tendsto (fun t => (∫ ω, (jumpNumber τ₀ t ω : ℝ) ∂walkLaw μ) * (τ₀ / t) ^ μ) atTop
      (𝓝 (sin (π * μ) / (π * μ * Gamma (1 + μ)))) := by
  have h1 := (tendsto_renewalMeasure_Icc_div_rpow hμ hμ1 hτ₀).mul_const (τ₀ ^ μ)
  have h2 := (tendsto_rpow_neg_atTop hμ).mul_const (τ₀ ^ μ)
  have h := h1.sub h2
  have hτμ := (rpow_pos_of_pos hτ₀ μ).ne'
  rw [zero_mul, sub_zero, show sin (π * μ) / (π * μ * τ₀ ^ μ) / Gamma (1 + μ) * τ₀ ^ μ
    = sin (π * μ) / (π * μ * Gamma (1 + μ)) by field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [integral_jumpNumber hμ hτ₀ ht.le, div_rpow hτ₀.le ht.le, rpow_neg ht.le]
  ring

/-- **Above the glass transition the number of jumps grows like `t/⟨τ⟩`.** -/
theorem tendsto_renewalMeasure_Icc_div (hμ : 1 < μ) (hτ₀ : 0 < τ₀) :
    Tendsto (fun t => (renewalMeasure μ τ₀).real (Icc 0 t) / t) atTop
      (𝓝 (meanWait μ τ₀)⁻¹) := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have h := tendsto_measureReal_Icc_div_rpow_of_tendsto_laplace (U := renewalMeasure μ τ₀)
    (ρ := 1) (c := (meanWait μ τ₀)⁻¹) zero_le_one (ae_renewalMeasure_nonneg hμ0 hτ₀)
    (fun s hs => integrable_exp_renewalMeasure hμ0 hτ₀ hs) ?_
  · rw [one_add_one_eq_two, Gamma_two, div_one] at h
    simpa only [rpow_one] using h
  refine ((tendsto_oneSubLaplace_div hμ hτ₀).inv₀ (meanWait_pos hμ hτ₀).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [integral_exp_renewalMeasure hμ0 hτ₀ hs, rpow_one, inv_div, div_eq_mul_inv]

/-- **Above the glass transition** `⟨N(t)⟩/t → 1/⟨τ⟩`. -/
theorem tendsto_integral_jumpNumber_above (hμ : 1 < μ) (hτ₀ : 0 < τ₀) :
    Tendsto (fun t => (∫ ω, (jumpNumber τ₀ t ω : ℝ) ∂walkLaw μ) / t) atTop
      (𝓝 (meanWait μ τ₀)⁻¹) := by
  have h := (tendsto_renewalMeasure_Icc_div hμ hτ₀).sub tendsto_inv_atTop_zero
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [integral_jumpNumber (zero_lt_one.trans hμ) hτ₀ ht.le]
  ring

/-! ### The walker -/

variable {η : Measure ℝ} [IsProbabilityMeasure η] {a : ℝ}

/-- The position of a walker that makes the step `ξ n` at the jump `n + 1`. -/
noncomputable def position (τ₀ t : ℝ) (p : (ℕ → ℝ × ℝ) × (ℕ → ℝ)) : ℝ :=
  ∑ n ∈ Finset.range (jumpNumber τ₀ t p.1), p.2 n

/-- The mean square of the sum of `N` independent steps with mean `0` and variance `a²`. -/
private theorem lintegral_sq_sum (h2 : MemLp id 2 η) (h0 : ∫ x, x ∂η = 0)
    (ha : ∫ x, x ^ 2 ∂η = a ^ 2) (N : ℕ) :
    ∫⁻ ξ, ENNReal.ofReal ((∑ n ∈ Finset.range N, ξ n) ^ 2)
      ∂Measure.infinitePi (fun _ : ℕ => η) = ENNReal.ofReal (N * a ^ 2) := by
  set P := Measure.infinitePi (fun _ : ℕ => η) with hP
  have heval : ∀ n, MeasurePreserving (fun ξ : ℕ → ℝ => ξ n) P η := fun n =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => η) n
  have hLp : ∀ n, MemLp (fun ξ : ℕ → ℝ => ξ n) 2 P := fun n => h2.comp_measurePreserving (heval n)
  have hind : iIndepFun (fun (n : ℕ) (ξ : ℕ → ℝ) => ξ n) P :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have hmean : ∀ n, ∫ ξ, ξ n ∂P = 0 := fun n => by
    rw [← h0, ← (heval n).map_eq, integral_map (measurable_pi_apply n).aemeasurable]
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hvar : ∀ n, variance (fun ξ : ℕ → ℝ => ξ n) P = a ^ 2 := fun n => by
    rw [variance_of_integral_eq_zero (measurable_pi_apply n).aemeasurable (hmean n), ← ha,
      ← (heval n).map_eq, integral_map (measurable_pi_apply n).aemeasurable]
    exact Measurable.aestronglyMeasurable (by fun_prop)
  set S : (ℕ → ℝ) → ℝ := ∑ n ∈ Finset.range N, fun ξ => ξ n with hS
  have hSapp : ∀ ξ, S ξ = ∑ n ∈ Finset.range N, ξ n := fun ξ => by
    simp only [hS, Finset.sum_apply]
  have hSLp : MemLp S 2 P := memLp_finsetSum' _ fun n _ => hLp n
  have hSmean : ∫ ξ, S ξ ∂P = 0 := by
    simp only [hSapp]
    rw [integral_finsetSum _ fun n _ => (hLp n).integrable one_le_two]
    exact Finset.sum_eq_zero fun n _ => hmean n
  have hSvar : ∫ ξ, S ξ ^ 2 ∂P = N * a ^ 2 := by
    rw [← variance_of_integral_eq_zero hSLp.aemeasurable hSmean, hS,
      IndepFun.variance_sum (fun n _ => hLp n) fun i _ j _ hij => hind.indepFun hij]
    simp only [hvar, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← hSvar, ofReal_integral_eq_lintegral_ofReal hSLp.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [hSapp]

omit [IsProbabilityMeasure η] in
private theorem aemeasurable_position (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (t : ℝ) :
    AEMeasurable (position τ₀ t) ((walkLaw μ).prod (Measure.infinitePi fun _ : ℕ => η)) := by
  have h : Measurable fun q : ℕ × (ℕ → ℝ) => ∑ n ∈ Finset.range q.1, q.2 n :=
    measurable_from_prod_countable_right fun N => by
      exact Finset.measurable_sum (Finset.range N) fun n _ =>
        measurable_pi_apply (X := fun _ : ℕ => ℝ) n
  have := isProbabilityMeasure_walkLaw hμ
  exact h.comp_aemeasurable ((aemeasurable_jumpNumber hμ hτ₀ t).comp_fst.prodMk
    measurable_snd.aemeasurable)

/-- **The mean square displacement is the mean number of jumps times the variance of a step**,
`⟨x(t)²⟩ = a² ⟨N(t)⟩`, with integrability. -/
theorem integrable_and_integral_position_sq (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t)
    (h2 : MemLp id 2 η) (h0 : ∫ x, x ∂η = 0) (ha : ∫ x, x ^ 2 ∂η = a ^ 2) :
    Integrable (fun p => position τ₀ t p ^ 2)
        ((walkLaw μ).prod (Measure.infinitePi fun _ : ℕ => η)) ∧
      ∫ p, position τ₀ t p ^ 2 ∂(walkLaw μ).prod (Measure.infinitePi fun _ : ℕ => η)
        = a ^ 2 * ∫ ω, (jumpNumber τ₀ t ω : ℝ) ∂walkLaw μ := by
  have := isProbabilityMeasure_walkLaw hμ
  have hm := (aemeasurable_position (η := η) hμ hτ₀ t).pow_const 2
  have hN := integrable_jumpNumber hμ hτ₀ ht
  have h : ∫⁻ p, ENNReal.ofReal (position τ₀ t p ^ 2)
        ∂(walkLaw μ).prod (Measure.infinitePi fun _ : ℕ => η)
      = ENNReal.ofReal (a ^ 2 * ∫ ω, (jumpNumber τ₀ t ω : ℝ) ∂walkLaw μ) := by
    rw [lintegral_prod _ hm.ennreal_ofReal, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hN.const_mul _)
        (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
    refine lintegral_congr fun ω => ?_
    have h := lintegral_sq_sum h2 h0 ha (jumpNumber τ₀ t ω)
    rw [mul_comm] at h
    exact h
  have hnn : 0 ≤ᵐ[(walkLaw μ).prod (Measure.infinitePi fun _ : ℕ => η)]
      fun p => position τ₀ t p ^ 2 := ae_of_all _ fun _ => sq_nonneg _
  refine ⟨⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (h ▸ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable, h, ENNReal.toReal_ofReal]
  exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => Nat.cast_nonneg _)

/-- **Subdiffusion below the glass transition**:
`⟨x(t)²⟩ (τ₀/t)^μ → a² sin(πμ)/(πμ Γ(1+μ))`. -/
theorem tendsto_integral_position_sq_below (hμ : 0 < μ) (hμ1 : μ < 1) (hτ₀ : 0 < τ₀)
    (h2 : MemLp id 2 η) (h0 : ∫ x, x ∂η = 0) (ha : ∫ x, x ^ 2 ∂η = a ^ 2) :
    Tendsto (fun t => (∫ p, position τ₀ t p ^ 2
        ∂(walkLaw μ).prod (Measure.infinitePi fun _ : ℕ => η)) * (τ₀ / t) ^ μ) atTop
      (𝓝 (a ^ 2 * (sin (π * μ) / (π * μ * Gamma (1 + μ))))) := by
  refine ((tendsto_integral_jumpNumber_below hμ hμ1 hτ₀).const_mul (a ^ 2)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [(integrable_and_integral_position_sq hμ hτ₀ ht h2 h0 ha).2, mul_assoc]

/-- **Ordinary diffusion above the glass transition**: `⟨x(t)²⟩/t → a²/⟨τ⟩`. -/
theorem tendsto_integral_position_sq_above (hμ : 1 < μ) (hτ₀ : 0 < τ₀)
    (h2 : MemLp id 2 η) (h0 : ∫ x, x ∂η = 0) (ha : ∫ x, x ^ 2 ∂η = a ^ 2) :
    Tendsto (fun t => (∫ p, position τ₀ t p ^ 2
        ∂(walkLaw μ).prod (Measure.infinitePi fun _ : ℕ => η)) / t) atTop
      (𝓝 (a ^ 2 / meanWait μ τ₀)) := by
  have h := (tendsto_integral_jumpNumber_above hμ hτ₀).const_mul (a ^ 2)
  rw [← div_eq_mul_inv] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [(integrable_and_integral_position_sq (zero_lt_one.trans hμ) hτ₀ ht h2 h0 ha).2,
    mul_div_assoc]

end PhysicsMath.StatisticalMechanics.GlassyDynamics
