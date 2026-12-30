module

public import PhysicsMath.StatisticalMechanics.GlassyDynamics.AgingFunction
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.LaplaceAsymptotics

/-!
# Aging in the trap model

Below the glass transition (`T < T_g`, `0 < μ < 1`) the system never reaches equilibrium. The
probability to stay in the trap between the times `t_w` and `t_w + r t_w` has a limit that depends
only on the ratio `r` of the two times:

`Π(t_w, r t_w) → H_μ(r)` for `t_w → ∞`

(Dynkin, Lamperti; Bouchaud). The longer one has waited, the longer the system stays, so
`Π(t_w, t)` does not become a function of `t` alone, and the two limits cannot be exchanged: for
fixed `t`, `Π(t_w, t) → 1` as `t_w → ∞`, while for fixed `t_w`, `Π(t_w, t) → 0` as `t → ∞` (**weak
breaking of ergodicity**).

## Physical assumptions (inputs that describe the system)
Those of `Renewal`: the trap model with infinitely many traps, started in a new trap.

## Main results
- `tendsto_renewalMeasure_Icc_div_rpow`: `U([0,t])/t^μ → sin(πμ)/(πμ Γ(1+μ) τ₀^μ)`
- `tendsto_persistence_aging`: `Π(t_w, r t_w) → H_μ(r)`
- `tendsto_persistence_waiting`: `Π(t_w, t) → 1` as `t_w → ∞`
- `tendsto_persistence_time`: `Π(t_w, t) → 0` as `t → ∞`

## Not covered
Finitely many traps at times shorter than the longest waiting time, response functions and the
violation of the fluctuation–dissipation theorem, the critical case `μ = 1`.

## References
- J. P. Bouchaud, *Weak ergodicity breaking and aging in disordered systems*, J. Phys. I France
  **2**, 1705 (1992)
- C. Monthus, J. P. Bouchaud, *Models of traps and glass phenomenology*, J. Phys. A: Math. Gen.
  **29**, 3847 (1996)
- J. Lamperti, *An occupation time theorem for a class of stochastic processes*, Trans. Amer. Math.
  Soc. **88**, 380 (1958)
- G. Ben Arous, A. Bovier, V. Gayrard, *Aging in the Random Energy Model*, Phys. Rev. Lett. **88**,
  087201 (2002)
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics

variable {μ τ₀ r t tw : ℝ}

/-- `s^μ Û(s) → sin(πμ)/(πμ τ₀^μ)` for the Laplace transform of the renewal measure. -/
theorem tendsto_rpow_mul_integral_exp_renewalMeasure (hμ : 0 < μ) (hμ1 : μ < 1) (hτ₀ : 0 < τ₀) :
    Tendsto (fun s => s ^ μ * ∫ x, exp (-(s * x)) ∂renewalMeasure μ τ₀) (𝓝[>] 0)
      (𝓝 (sin (π * μ) / (π * μ * τ₀ ^ μ))) := by
  have hsin := (sin_pi_mul_pos hμ hμ1).ne'
  have h := ((tendsto_oneSubLaplace_div_rpow hμ hμ1 hτ₀).inv₀
    (div_ne_zero (mul_ne_zero pi_ne_zero hμ.ne') hsin)).div_const (τ₀ ^ μ)
  rw [show (π * μ / sin (π * μ))⁻¹ / τ₀ ^ μ = sin (π * μ) / (π * μ * τ₀ ^ μ) by
    rw [inv_div, div_div]] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have := (rpow_pos_of_pos hτ₀ μ).ne'
  have := (oneSubLaplace_pos hμ hτ₀ hs).ne'
  rw [integral_exp_renewalMeasure hμ hτ₀ hs, mul_rpow hs.le hτ₀.le]
  field_simp

/-- **The number of jumps grows like `t^μ`** below the glass transition:
`U([0,t])/t^μ → sin(πμ)/(πμ τ₀^μ)/Γ(1+μ)`. -/
theorem tendsto_renewalMeasure_Icc_div_rpow (hμ : 0 < μ) (hμ1 : μ < 1) (hτ₀ : 0 < τ₀) :
    Tendsto (fun t => (renewalMeasure μ τ₀).real (Icc 0 t) / t ^ μ) atTop
      (𝓝 (sin (π * μ) / (π * μ * τ₀ ^ μ) / Gamma (1 + μ))) := by
  exact tendsto_measureReal_Icc_div_rpow_of_tendsto_laplace hμ.le
    (ae_renewalMeasure_nonneg hμ hτ₀) (fun s hs => integrable_exp_renewalMeasure hμ hτ₀ hs)
    (tendsto_rpow_mul_integral_exp_renewalMeasure hμ hμ1 hτ₀)

/-- The persistence is close to `Γ(1+μ) τ₀^μ` times the integral of `(1 + r - x/t_w)^(-μ)` against
the renewal measure, divided by `t_w^μ`, if the latter stays bounded. -/
private theorem tendsto_persistence_sub_integral (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hr : 0 < r)
    {C : ℝ} (hA : ∀ᶠ tw in atTop,
      tw ^ (-μ) * ∫ x in Icc 0 tw, (1 + r - x / tw) ^ (-μ) ∂renewalMeasure μ τ₀ ≤ C) :
    Tendsto (fun tw => persistence μ τ₀ tw (r * tw) - Gamma (1 + μ) * τ₀ ^ μ
      * (tw ^ (-μ) * ∫ x in Icc 0 tw, (1 + r - x / tw) ^ (-μ) ∂renewalMeasure μ τ₀))
      atTop (𝓝 0) := by
  set f : ℝ → ℝ := fun x => (1 + r - x) ^ (-μ) with hf
  set A : ℝ → ℝ := fun tw => tw ^ (-μ) * ∫ x in Icc 0 tw, f (x / tw) ∂renewalMeasure μ τ₀
    with hAdef
  change ∀ᶠ tw in atTop, A tw ≤ C at hA
  change Tendsto (fun tw => persistence μ τ₀ tw (r * tw) - Gamma (1 + μ) * τ₀ ^ μ * A tw)
    atTop (𝓝 0)
  have hτμ := rpow_pos_of_pos hτ₀ μ
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  set M := τ₀ ^ μ * (|C| + 1) with hM
  have hM0 : 0 < M := mul_pos hτμ (by positivity)
  have hS := Metric.tendsto_nhds.mp (tendsto_survival_mul_rpow hμ hτ₀) (ε / (2 * M))
    (by positivity)
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp hS
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (u₀ / r),
    hA] with tw htw htwu hAle
  replace hAle : A tw ≤ |C| + 1 := hAle.trans ((le_abs_self C).trans (le_add_of_nonneg_right
    zero_le_one))
  have hfin := (renewalMeasure_Icc_lt_top hμ hτ₀ tw).ne
  have := isFiniteMeasure_restrict.mpr hfin
  have hbase : ∀ x ∈ Icc 0 tw, 0 < 1 + r - x / tw := fun x hx => by
    have : x / tw ≤ 1 := (div_le_one htw).mpr hx.2
    linarith
  have hfi : IntegrableOn (fun x => f (x / tw)) (Icc 0 tw) (renewalMeasure μ τ₀) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (r ^ (-μ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_of_nonneg (rpow_nonneg (hbase x hx).le _)]
    refine rpow_le_rpow_of_nonpos hr ?_ (neg_nonpos.mpr hμ.le)
    have : x / tw ≤ 1 := (div_le_one htw).mpr hx.2
    linarith
  have hSi : IntegrableOn (fun x => survival μ τ₀ (tw + r * tw - x)) (Icc 0 tw)
      (renewalMeasure μ τ₀) := by
    refine Integrable.of_bound
      ((measurable_survival hμ τ₀).comp (by fun_prop)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_of_nonneg (survival_nonneg _ _ _)]
    refine survival_le_one hμ hτ₀ ?_
    linarith [hx.2, (mul_pos hr htw).le]
  have hptw : ∀ x ∈ Icc 0 tw,
      ‖survival μ τ₀ (tw + r * tw - x)
          - Gamma (1 + μ) * τ₀ ^ μ * tw ^ (-μ) * f (x / tw)‖
        ≤ ε / (2 * M) * (τ₀ ^ μ * tw ^ (-μ)) * f (x / tw) := by
    intro x hx
    set u := tw + r * tw - x with hu
    have hu1 : r * tw ≤ u := by linarith [hx.2]
    have hu0 : 0 < u := (mul_pos hr htw).trans_le hu1
    have huu : u₀ ≤ u := by
      refine le_trans ?_ hu1
      rw [mul_comm]
      exact (div_le_iff₀ hr).mp htwu
    have hux : u = tw * (1 + r - x / tw) := by
      rw [hu]
      field_simp
    have hpow : (u / τ₀) ^ μ * (τ₀ ^ μ * tw ^ (-μ) * f (x / tw)) = 1 := by
      have h1 := (rpow_pos_of_pos htw μ).ne'
      have h2 := (rpow_pos_of_pos (hbase x hx) μ).ne'
      have h3 := hτμ.ne'
      simp only [hf]
      rw [div_rpow hu0.le hτ₀.le, hux, mul_rpow htw.le (hbase x hx).le, rpow_neg htw.le,
        rpow_neg (hbase x hx).le]
      field_simp
      have h4 : ((1 + r) * tw - x) / tw = 1 + r - x / tw := by field_simp
      rw [h4, div_self h2]
    have hsplit : survival μ τ₀ u - Gamma (1 + μ) * τ₀ ^ μ * tw ^ (-μ) * f (x / tw)
        = (survival μ τ₀ u * (u / τ₀) ^ μ - Gamma (1 + μ))
          * (τ₀ ^ μ * tw ^ (-μ) * f (x / tw)) := by
      linear_combination (-survival μ τ₀ u) * hpow
    have hfac : 0 ≤ τ₀ ^ μ * tw ^ (-μ) * f (x / tw) :=
      mul_nonneg (mul_nonneg hτμ.le (rpow_nonneg htw.le _)) (rpow_nonneg (hbase x hx).le _)
    rw [hsplit, norm_mul, norm_of_nonneg hfac, mul_assoc (ε / (2 * M))]
    refine mul_le_mul_of_nonneg_right ?_ hfac
    have := hu₀ u huu
    rw [Real.dist_eq] at this
    exact this.le
  have heq : persistence μ τ₀ tw (r * tw) - Gamma (1 + μ) * τ₀ ^ μ * A tw
      = ∫ x in Icc 0 tw, (survival μ τ₀ (tw + r * tw - x)
        - Gamma (1 + μ) * τ₀ ^ μ * tw ^ (-μ) * f (x / tw)) ∂renewalMeasure μ τ₀ := by
    rw [integral_sub hSi (hfi.const_mul _), integral_const_mul,
      persistence_eq_integral hμ hτ₀ htw.le (mul_pos hr htw).le]
    simp only [hAdef]
    ring
  have hbound : ‖persistence μ τ₀ tw (r * tw) - Gamma (1 + μ) * τ₀ ^ μ * A tw‖
      ≤ ε / (2 * M) * (τ₀ ^ μ * A tw) := by
    rw [heq]
    refine (norm_integral_le_of_norm_le
      (hfi.const_mul (ε / (2 * M) * (τ₀ ^ μ * tw ^ (-μ)))) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hptw x hx
    · rw [integral_const_mul]
      simp only [hAdef]
      ring
  rw [dist_zero_right]
  refine hbound.trans_lt ?_
  have h1 : τ₀ ^ μ * A tw ≤ M := mul_le_mul_of_nonneg_left hAle hτμ.le
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith) hε

/-- **Aging** (Dynkin, Lamperti; Bouchaud): below the glass transition the probability to stay in
the trap from `t_w` to `t_w + r t_w` tends to `H_μ(r)`. -/
theorem tendsto_persistence_aging (hμ : 0 < μ) (hμ1 : μ < 1) (hτ₀ : 0 < τ₀) (hr : 0 < r) :
    Tendsto (fun tw => persistence μ τ₀ tw (r * tw)) atTop (𝓝 (agingFunction μ r)) := by
  set f : ℝ → ℝ := fun x => (1 + r - x) ^ (-μ) with hf
  have hfc : ContinuousOn f (Icc 0 1) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl ?_
    linarith [hx.2]
  have hA := tendsto_setIntegral_comp_div_of_tendsto_laplace (U := renewalMeasure μ τ₀) (ρ := μ)
    (c := sin (π * μ) / (π * μ * τ₀ ^ μ)) hμ (ae_renewalMeasure_nonneg hμ hτ₀)
    (fun s hs => integrable_exp_renewalMeasure hμ hτ₀ hs)
    (tendsto_rpow_mul_integral_exp_renewalMeasure hμ hμ1 hτ₀) hfc
  set A : ℝ → ℝ := fun tw => tw ^ (-μ) * ∫ x in Icc 0 tw, f (x / tw) ∂renewalMeasure μ τ₀
    with hAdef
  set L := sin (π * μ) / (π * μ * τ₀ ^ μ) / Gamma (1 + μ)
    * ∫ x in (0 : ℝ)..1, f x * (μ * x ^ (μ - 1)) with hL
  have hΓ : 0 < Gamma (1 + μ) := Gamma_pos_of_pos (by linarith)
  have hτμ := rpow_pos_of_pos hτ₀ μ
  have hlimit : Gamma (1 + μ) * τ₀ ^ μ * L = agingFunction μ r := by
    have h : ∫ x in (0 : ℝ)..1, f x * (μ * x ^ (μ - 1))
        = μ * ∫ x in (0 : ℝ)..1, x ^ (μ - 1) * (1 + r - x) ^ (-μ) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by simp only [hf]; ring
    have := hΓ.ne'
    have := hτμ.ne'
    have := hμ.ne'
    rw [hL, h, agingFunction_eq_intervalIntegral hr]
    field_simp
  -- the persistence is close to `Γ(1+μ) τ₀^μ A`
  have herr : Tendsto (fun tw => persistence μ τ₀ tw (r * tw) - Gamma (1 + μ) * τ₀ ^ μ * A tw)
      atTop (𝓝 0) :=
    tendsto_persistence_sub_integral hμ hτ₀ hr
      (hA.eventually_le_const (lt_add_one L))
  have h := herr.add (hA.const_mul (Gamma (1 + μ) * τ₀ ^ μ))
  rw [zero_add, hlimit] at h
  exact h.congr fun tw => sub_add_cancel _ _

/-! ### Weak breaking of ergodicity -/

/-- A longer window without a jump is less likely. -/
theorem persistence_anti (hμ : 0 < μ) {t' : ℝ} (h : t ≤ t') :
    persistence μ τ₀ tw t' ≤ persistence μ τ₀ tw t := by
  have := isProbabilityMeasure_walkLaw hμ
  refine measureReal_mono fun ω hω n hn => hω n ⟨hn.1, hn.2.trans ?_⟩
  linarith

theorem persistence_le_one (hμ : 0 < μ) : persistence μ τ₀ tw t ≤ 1 := by
  have := isProbabilityMeasure_walkLaw hμ
  exact measureReal_le_one

/-- **For a fixed observation time the system seems frozen** after a long waiting time:
`Π(t_w, t) → 1` as `t_w → ∞`, below the glass transition. -/
theorem tendsto_persistence_waiting (hμ : 0 < μ) (hμ1 : μ < 1) (hτ₀ : 0 < τ₀) (t : ℝ) :
    Tendsto (fun tw => persistence μ τ₀ tw t) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r, hr1, hr0⟩ := (((tendsto_agingFunction_zero hμ hμ1).eventually_const_lt
    (show 1 - ε / 2 < 1 by linarith)).and self_mem_nhdsWithin).exists
  replace hr0 : 0 < r := hr0
  filter_upwards [(tendsto_persistence_aging hμ hμ1 hτ₀ hr0).eventually_const_lt
    (show agingFunction μ r - ε / 2 < agingFunction μ r by linarith),
    eventually_ge_atTop (t / r)] with tw h1 h2
  have h3 : t ≤ r * tw := by
    rw [mul_comm]
    exact (div_le_iff₀ hr0).mp h2
  have h4 := persistence_anti (τ₀ := τ₀) (tw := tw) hμ h3
  have h5 := persistence_le_one (τ₀ := τ₀) (tw := tw) (t := t) hμ
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **For a fixed waiting time the system eventually leaves its trap**: `Π(t_w, t) → 0` as
`t → ∞`, at every temperature. -/
theorem tendsto_persistence_time (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (htw : 0 ≤ tw) :
    Tendsto (fun t => persistence μ τ₀ tw t) atTop (𝓝 0) := by
  have := isFiniteMeasure_restrict.mpr (renewalMeasure_Icc_lt_top hμ hτ₀ tw).ne
  have h : Tendsto (fun t => ∫ x in Icc 0 tw, survival μ τ₀ (tw + t - x) ∂renewalMeasure μ τ₀)
      atTop (𝓝 (∫ _ in Icc 0 tw, (0 : ℝ) ∂renewalMeasure μ τ₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun t =>
        ((measurable_survival hμ τ₀).comp (by fun_prop)).aestronglyMeasurable) ?_
      (integrable_const _) (ae_of_all _ fun x => ?_)
    · filter_upwards [eventually_ge_atTop 0] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [norm_of_nonneg (survival_nonneg _ _ _)]
      exact survival_le_one hμ hτ₀ (by linarith [hx.2])
    · have h1 : Tendsto (fun t => tw + t - x) atTop atTop := by
        simp only [sub_eq_add_neg]
        exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ tendsto_id)
      exact (tendsto_survival hμ hτ₀).comp h1
  rw [integral_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (persistence_eq_integral hμ hτ₀ htw ht).symm

end PhysicsMath.StatisticalMechanics.GlassyDynamics
