module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.HalfLineODE
public import PhysicsMath.StatisticalMechanics.DiffusionLimited.Smoluchowski
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Postulates

/-!
# The precision of a receptor (Berg and Purcell)

A cell measures the concentration `c` of a molecule with a site that binds it at the rate `k₊ c`
and releases it at the rate `k₋`, and reads off the fraction of the time `T` during which the site
is occupied. That fraction fluctuates, so the concentration is known only up to a relative error.
The correlation function of the occupation in the stationary state is `p (1-p) e^{-|t|/τ}` with
`1/τ = k₊ c + k₋`, the variance of the average over `T` is
`2 p (1-p) (τ/T) (1 - (τ/T)(1 - e^{-T/τ}))`, and for long times
**`(δc/c)² T → 2/(k₊ c (1-p))`: two over the mean number of bindings**. With Smoluchowski's rate
`k₊ = 4 π D a` this is `1/(2 π D a c (1-p) T)`.

## Physical assumptions
The master equation for the two states of the site. The rates are inputs that describe the site. In
a stationary state the correlation function is `p (P(|t|) - p)`, where `P` is the probability to be
occupied after having been occupied, and the variance of a time average is the double integral of
the correlation function divided by `T²`. Both are used as the definitions of these quantities; no
measure on the space of paths is constructed.

## Main definitions
- `receptorRates kp km c`, `receptorOccupancy kp km c`
- `receptorCorrelation`, `timeAverageVariance C T`, `concentrationError`

## Main results
- `isStationaryDistribution_receptor`
- `receptor_occupied_probability`, `receptorCorrelation_eq`: from the master equation
- `timeAverageVariance_exp`
- `hasDerivAt_receptorOccupancy`
- `tendsto_concentrationError`: **the limit of Berg and Purcell**
- `tendsto_concentrationError_smoluchowski`: with the rate of arrival by diffusion

Not covered: many sites, rebinding of the same molecule, better estimators than the fraction of
time.

## References
- H. C. Berg, E. M. Purcell, *Physics of chemoreception*, Biophys. J. **20**, 193 (1977),
  doi 10.1016/S0006-3495(77)85544-6
-/

@[expose] public section

open Set Real Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.EnzymeKinetics

open StochasticThermodynamics DiffusionLimited Mathematics

variable {kp km c T τ : ℝ} {p : ℝ → Bool → ℝ}

/-- The rates of the site: it is occupied (`true`) at the rate `k₊ c` and freed at the rate `k₋`. -/
def receptorRates (kp km c : ℝ) (i _j : Bool) : ℝ := if i then km else kp * c

/-- The stationary probability `k₊ c/(k₊ c + k₋)` that the site is occupied. -/
noncomputable def receptorOccupancy (kp km c : ℝ) : ℝ := kp * c / (kp * c + km)

/-- The two values of the occupancy form the stationary distribution of the master equation. -/
theorem isStationaryDistribution_receptor (h : kp * c + km ≠ 0) :
    IsStationaryDistribution (receptorRates kp km c)
      fun i => if i then receptorOccupancy kp km c else 1 - receptorOccupancy kp km c := by
  intro i
  cases i <;>
  · simp only [masterRHS, flux, receptorRates, receptorOccupancy, Fintype.sum_bool,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    field_simp
    ring

/-- **From the master equation**: a site that is occupied at time `0` is occupied at time `t` with
the probability `p + (1 - p) e^{-(k₊ c + k₋) t}`. -/
theorem receptor_occupied_probability (h : kp * c + km ≠ 0)
    (hp : SolvesMasterEquation (fun _ => receptorRates kp km c) p (Ici 0)) (h1 : p 0 true = 1)
    (h0 : p 0 false = 0) {t : ℝ} (ht : 0 ≤ t) :
    p t true = receptorOccupancy kp km c
      + (1 - receptorOccupancy kp km c) * exp (-(kp * c + km) * t) := by
  have hrhs : ∀ q : Bool → ℝ,
      masterRHS (receptorRates kp km c) q true = q false * (kp * c) - q true * km
        ∧ masterRHS (receptorRates kp km c) q false = q true * km - q false * (kp * c) := by
    intro q
    simp [masterRHS, flux, receptorRates]
  -- the probabilities add up to `1`
  have hsum : ∀ s, 0 ≤ s → p s false + p s true = 1 := by
    intro s hs
    have hd : ∀ r ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u => p u false + p u true) 0 (Ici 0) r := fun r hr => by
      refine ((hp r hr false).add (hp r hr true)).congr_deriv ?_
      rw [(hrhs _).1, (hrhs _).2]
      ring
    rw [eq_of_hasDerivWithinAt_eq_zero (convex_Ici 0) hd hs self_mem_Ici, h0, h1, zero_add]
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u => p u true - receptorOccupancy kp km c)
      (-(kp * c + km) * (p s true - receptorOccupancy kp km c)) (Ici 0) s := fun s hs => by
    refine ((hp s hs true).sub_const _).congr_deriv ?_
    rw [(hrhs _).1, show p s false = 1 - p s true by linarith [hsum s hs], receptorOccupancy]
    field_simp
    ring
  have he := eq_mul_exp_of_hasDerivWithinAt (c := fun _ => -(kp * c + km))
    (w := fun u => p u true - receptorOccupancy kp km c) continuousOn_const hd ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t, h1] at he
  linarith

/-- The correlation function of the occupation in the stationary state, `p (P(|t|) - p)`, where `P`
is the probability to be occupied after having been occupied. -/
noncomputable def receptorCorrelation (kp km c : ℝ) (P : ℝ → ℝ) (t : ℝ) : ℝ :=
  receptorOccupancy kp km c * (P |t| - receptorOccupancy kp km c)

/-- **The correlation function** is `p (1 - p) e^{-|t|/τ}` with `1/τ = k₊ c + k₋`. -/
theorem receptorCorrelation_eq (h : kp * c + km ≠ 0)
    (hp : SolvesMasterEquation (fun _ => receptorRates kp km c) p (Ici 0)) (h1 : p 0 true = 1)
    (h0 : p 0 false = 0) :
    receptorCorrelation kp km c (fun t => p t true) = fun t =>
      receptorOccupancy kp km c * (1 - receptorOccupancy kp km c)
        * exp (-|t| / (kp * c + km)⁻¹) := by
  funext t
  rw [receptorCorrelation, receptor_occupied_probability h hp h1 h0 (abs_nonneg t),
    div_inv_eq_mul, neg_mul, neg_mul, mul_comm |t|]
  ring

/-! ### The variance of a time average -/

/-- The variance of the average over a time `T` of a stationary quantity with the correlation
function `C`: the double integral of `C (t - s)` divided by `T²`. -/
noncomputable def timeAverageVariance (C : ℝ → ℝ) (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, C (t - s)) / T ^ 2

private theorem integral_exp_abs (hτ : τ ≠ 0) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∫ s in (0 : ℝ)..T, exp (-|t - s| / τ)
      = τ * (1 - exp (-t / τ)) + τ * (1 - exp (-(T - t) / τ)) := by
  have hc : Continuous fun s => exp (-|t - s| / τ) := by fun_prop
  have h1 : ∫ s in (0 : ℝ)..t, exp (-|t - s| / τ) = τ * (1 - exp (-t / τ)) := by
    have hd : ∀ s, HasDerivAt (fun s => τ * exp ((s - t) / τ)) (exp ((s - t) / τ)) s :=
      fun s => by
        refine ((((hasDerivAt_id s).sub_const t).div_const τ).exp.const_mul τ).congr_deriv ?_
        simp only [id_eq]
        field_simp
    rw [intervalIntegral.integral_congr (g := fun s => exp ((s - t) / τ)) fun s hs => ?_,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · rw [sub_self, zero_div, exp_zero, zero_sub, mul_sub, mul_one]
    · rw [uIcc_of_le ht0] at hs
      dsimp only
      rw [abs_of_nonneg (sub_nonneg.2 hs.2), neg_sub]
  have h2 : ∫ s in t..T, exp (-|t - s| / τ) = τ * (1 - exp (-(T - t) / τ)) := by
    have hd : ∀ s, HasDerivAt (fun s => -τ * exp ((t - s) / τ)) (exp ((t - s) / τ)) s :=
      fun s => by
        refine ((((hasDerivAt_id s).const_sub t).div_const τ).exp.const_mul (-τ)).congr_deriv ?_
        simp only [id_eq]
        field_simp
    rw [intervalIntegral.integral_congr (g := fun s => exp ((t - s) / τ)) fun s hs => ?_,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · rw [sub_self, zero_div, exp_zero, neg_sub]
      ring
    · rw [uIcc_of_le htT] at hs
      dsimp only
      rw [abs_of_nonpos (sub_nonpos.2 hs.1), neg_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
    (hc.intervalIntegrable t T), h1, h2]

/-- **The variance of the average** for a correlation `A e^{-|t|/τ}`. -/
theorem timeAverageVariance_exp (A : ℝ) (hτ : τ ≠ 0) (hT : 0 < T) :
    timeAverageVariance (fun t => A * exp (-|t| / τ)) T
      = 2 * A * (τ / T) * (1 - τ / T * (1 - exp (-T / τ))) := by
  have hin : ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..T, A * exp (-|t - s| / τ))
      = ∫ t in (0 : ℝ)..T, A * (τ * (1 - exp (-t / τ)) + τ * (1 - exp (-(T - t) / τ))) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT.le] at ht
    rw [intervalIntegral.integral_const_mul, integral_exp_abs hτ ht.1 ht.2]
  have hd : ∀ t, HasDerivAt (fun t => A * (2 * τ * t + τ ^ 2 * exp (-t / τ)
      - τ ^ 2 * exp (-(T - t) / τ)))
      (A * (τ * (1 - exp (-t / τ)) + τ * (1 - exp (-(T - t) / τ)))) t := fun t => by
    have h1 := (((hasDerivAt_id t).fun_neg).div_const τ).exp
    have h2 := ((((hasDerivAt_id t).const_sub T).fun_neg).div_const τ).exp
    refine (((((hasDerivAt_id t).const_mul (2 * τ)).add (h1.const_mul (τ ^ 2))).sub
      (h2.const_mul (τ ^ 2))).const_mul A).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  rw [timeAverageVariance, hin, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hT' := hT.ne'
  simp only [sub_self, sub_zero, neg_zero, zero_div, exp_zero, mul_zero, zero_add, mul_one]
  field_simp
  ring

/-! ### The error of the concentration -/

/-- The occupancy changes with the concentration as `c ∂p/∂c = p (1 - p)`. -/
theorem hasDerivAt_receptorOccupancy (hc : c ≠ 0) (h : kp * c + km ≠ 0) :
    HasDerivAt (receptorOccupancy kp km)
      (receptorOccupancy kp km c * (1 - receptorOccupancy kp km c) / c) c := by
  have h1 := (hasDerivAt_id c).const_mul kp
  refine (h1.div (h1.add_const km) h).congr_deriv ?_
  simp only [receptorOccupancy, id_eq]
  field_simp

/-- The square of the relative error `(δc/c)² = Var/(c ∂p/∂c)²` of the concentration that is read
off from the fraction of time with the correlation function `C`. -/
noncomputable def concentrationError (kp km c : ℝ) (C : ℝ → ℝ) (T : ℝ) : ℝ :=
  timeAverageVariance C T / (c * deriv (receptorOccupancy kp km) c) ^ 2

/-- **The limit of Berg and Purcell**: `T (δc/c)² → 2/(k₊ c (1 - p))`. -/
theorem tendsto_concentrationError (hkp : 0 < kp) (hkm : 0 < km) (hc : 0 < c)
    (hp : SolvesMasterEquation (fun _ => receptorRates kp km c) p (Ici 0)) (h1 : p 0 true = 1)
    (h0 : p 0 false = 0) :
    Tendsto (fun T => T * concentrationError kp km c
      (receptorCorrelation kp km c fun t => p t true) T) atTop
      (𝓝 (2 / (kp * c * (1 - receptorOccupancy kp km c)))) := by
  have hr : 0 < kp * c + km := add_pos (mul_pos hkp hc) hkm
  set q := receptorOccupancy kp km c with hq
  set τ := (kp * c + km)⁻¹ with hτ
  have hτ0 : 0 < τ := inv_pos.2 hr
  have hq0 : 0 < q := div_pos (mul_pos hkp hc) hr
  have hq1 : 1 - q = km * τ := by
    rw [hq, hτ, receptorOccupancy]
    field_simp
    ring
  have hq1' : 0 < 1 - q := hq1 ▸ mul_pos hkm hτ0
  have hlim : Tendsto (fun T => 2 * τ / (q * (1 - q)) * (1 - τ / T * (1 - exp (-T / τ))))
      atTop (𝓝 (2 * τ / (q * (1 - q)) * (1 - 0 * (1 - 0)))) := by
    refine tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)
    refine (tendsto_id.const_div_atTop τ).mul (tendsto_const_nhds.sub ?_)
    refine tendsto_exp_atBot.comp ?_
    exact Tendsto.atBot_div_const hτ0 tendsto_neg_atTop_atBot
  have e : 2 * τ / (q * (1 - q)) * (1 - 0 * (1 - 0)) = 2 / (kp * c * (1 - q)) := by
    have hqv : q = kp * c * τ := by rw [hq, hτ, receptorOccupancy, div_eq_mul_inv]
    rw [zero_mul, sub_zero, mul_one]
    have h3 : kp * c * (1 - q) * τ = q * (1 - q) := by
      rw [hqv]
      ring
    rw [div_eq_div_iff (mul_pos hq0 hq1').ne' (mul_pos (mul_pos hkp hc) hq1').ne']
    linear_combination 2 * h3
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [concentrationError, receptorCorrelation_eq hr.ne' hp h1 h0,
    (hasDerivAt_receptorOccupancy hc.ne' hr.ne').deriv, ← hq, ← hτ,
    timeAverageVariance_exp _ hτ0.ne' hT, mul_div_cancel₀ _ hc.ne']
  have := hT.ne'
  have := hq0.ne'
  have := hq1'.ne'
  field_simp

/-- **With diffusion**: if molecules reach the site, a ball of radius `a`, at Smoluchowski's rate
`k = 4 π D a c`, then `T (δc/c)² → 1/(2 π D a c (1 - p))`. -/
theorem tendsto_concentrationError_smoluchowski {D a k : ℝ} {n n' : ℝ → ℝ}
    (hn : IsRadialProfile D a c k (fun _ => 0) (fun _ => 0) n n') (ha : 0 < a) (hD : 0 < D)
    (hb : n a = 0) (hkm : 0 < km) (hc : 0 < c)
    (hp : SolvesMasterEquation (fun _ => receptorRates (k / c) km c) p (Ici 0))
    (h1 : p 0 true = 1) (h0 : p 0 false = 0) :
    Tendsto (fun T => T * concentrationError (k / c) km c
      (receptorCorrelation (k / c) km c fun t => p t true) T) atTop
      (𝓝 (1 / (2 * π * D * a * c * (1 - receptorOccupancy (k / c) km c)))) := by
  have hk := (hn.smoluchowski ha hD.ne' hb).1
  have hkc : k / c = 4 * π * D * a := by rw [hk, mul_div_cancel_right₀ _ hc.ne']
  have hkp : 0 < k / c := by
    rw [hkc]
    positivity
  have e : 1 / (2 * π * D * a * c * (1 - receptorOccupancy (k / c) km c))
      = 2 / (k / c * c * (1 - receptorOccupancy (k / c) km c)) := by
    have h4 : k / c * c = 2 * (2 * π * D * a * c) := by
      rw [hkc]
      ring
    have h5 := mul_div_mul_left (1 : ℝ)
      (2 * π * D * a * c * (1 - receptorOccupancy (k / c) km c)) (two_ne_zero (α := ℝ))
    rw [mul_one] at h5
    rw [← h5, h4]
    ring
  rw [e]
  exact tendsto_concentrationError hkp hkm hc hp h1 h0

end PhysicsMath.StatisticalMechanics.EnzymeKinetics
