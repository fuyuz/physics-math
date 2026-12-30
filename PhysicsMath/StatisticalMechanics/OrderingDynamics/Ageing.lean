module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import PhysicsMath.Mathematics.InverseSqrtIntegrals
public import PhysicsMath.Mathematics.LeibnizRule
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.InfiniteChain

/-!
# Ageing of the Ising chain after a quench to zero temperature

For `s → ∞` with `t/s → λ > 1` the correlation of the infinite chain tends to
`(2/π) arctan √(2/(λ-1))`, a function of `t/s` only: the older the system, the slower it moves.
The response decays like `1/s`, and the fluctuation–dissipation ratio `R/∂_s C` tends to
`(λ+1)/(2λ)`, between `1` for `λ → 1` and `½` for `λ → ∞`, not to `1` as in equilibrium.

## Physical assumptions
Those of `InfiniteChain.lean`.

## Main results
- `tendsto_chainCorrelation_ageing`
- `tendsto_mul_chainResponse`: `s R(t,s) → 1/(π √(2(λ-1)))`
- `hasDerivAt_chainCorrelation`, `tendsto_mul_deriv_chainCorrelation`
- `tendsto_fluctuationDissipationRatio`: `R/∂_s C → (λ+1)/(2λ)`

## Not covered
The persistence exponent `3/8` of Derrida, Hakim and Pasquier, and temperatures above zero.

## References
- C. Godrèche, J. M. Luck, *Response of non-equilibrium systems at criticality: exact results for
  the Glauber-Ising chain*, J. Phys. A **33**, 1151 (2000)
- E. Lippiello, M. Zannetti, *Fluctuation dissipation ratio in the one-dimensional kinetic Ising
  model*, Phys. Rev. E **61**, 3369 (2000)
- L. F. Cugliandolo, J. Kurchan, *Analytical solution of the off-equilibrium dynamics of a
  long-range spin-glass model*, Phys. Rev. Lett. **71**, 173 (1993)
-/

@[expose] public section

open Filter Set Real MeasureTheory intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics

/-! ### Long times at a fixed distance -/

/-- At large times the fraction of disagreeing spins at distance `r` is `r/√(πt)`. -/
theorem tendsto_sqrt_mul_limitDefect (r : ℕ) :
    Tendsto (fun t => √t * limitDefect t r) atTop (𝓝 (r / √π)) := by
  have h := (tendsto_integral_one_sub_cos_pow (continuous_wallKernel r) 0).comp
    (tendsto_id.const_mul_atTop (two_pos (α := ℝ)))
  have hw : wallKernel r 0 = 2 * r := by
    simp [wallKernel, two_mul]
  have hg : ∫ u in Ioi (0 : ℝ), (u ^ 2 / 2) ^ 0 * exp (-(u ^ 2 / 2)) = √(2 * π) / 2 := by
    have h := integral_gaussian_Ioi (1 / 2)
    rw [show π / (1 / 2) = 2 * π by ring] at h
    rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      rw [pow_zero, one_mul]
      congr 1
      ring
  rw [hw, hg] at h
  have h' := h.const_mul (π⁻¹ / √2)
  have e : π⁻¹ / √2 * (2 * r * (√(2 * π) / 2)) = r / √π := by
    have hπ : √π * √π = π := mul_self_sqrt pi_pos.le
    have h2 : √2 ≠ 0 := by positivity
    have hp : √π ≠ 0 := by positivity
    rw [sqrt_mul zero_le_two]
    field_simp
    linear_combination (r : ℝ) * hπ
  rw [e] at h'
  refine h'.congr fun t => ?_
  have h2 : √2 ≠ 0 := by positivity
  simp only [Function.comp_apply, id, pow_zero, one_mul, limitDefect]
  rw [sqrt_mul zero_le_two]
  field_simp

private theorem sqrt_mul_limitDefect_one_le {u : ℝ} (hu : 0 < u) :
    |√u * limitDefect u 1| ≤ 2 := by
  have h2u : 0 < 2 * u := by positivity
  have hle : ∀ k, |walkKernel (2 * u) k| ≤ 1 / √u := fun k => by
    refine (abs_walkKernel_le _ _).trans ((walkKernel_zero_le h2u).trans ?_)
    exact one_div_le_one_div_of_le (sqrt_pos.2 hu) (sqrt_le_sqrt (by linarith))
  have h : |limitDefect u 1| ≤ 2 / √u := by
    rw [limitDefect_eq_sum_walkKernel, Finset.sum_range_one]
    refine (abs_add_le _ _).trans ((add_le_add (hle _) (hle _)).trans_eq ?_)
    ring
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg u)]
  refine (mul_le_mul_of_nonneg_left h (sqrt_nonneg u)).trans_eq ?_
  have := (sqrt_pos.2 hu).ne'
  field_simp

private theorem sqrt_mul_walkKernel_le {τ : ℝ} (hτ : 0 < τ) : |√τ * walkKernel τ 0| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (walkKernel_zero_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (walkKernel_zero_le hτ) (sqrt_nonneg _)).trans_eq ?_
  have := (sqrt_pos.2 hτ).ne'
  field_simp

private theorem abs_rpow_mul_walkSlope_le {τ : ℝ} (hτ : 0 < τ) :
    |τ * √τ * walkSlope τ| ≤ 2 := by
  have h : 0 < τ * √τ := mul_pos hτ (sqrt_pos.2 hτ)
  rw [abs_mul, abs_of_pos h]
  refine (mul_le_mul_of_nonneg_left (abs_walkSlope_le hτ) h.le).trans_eq ?_
  have := h.ne'
  field_simp

/-! ### The ageing regime -/

variable {T : ℝ → ℝ} {l : ℝ}

private theorem tendsto_of_ratio (hl : 1 < l) (hT : Tendsto (fun s => T s / s) atTop (𝓝 l))
    {c : ℝ} (hc : c < l) : Tendsto (fun s => s * (T s / s - c)) atTop atTop ∧
      ∀ᶠ s in atTop, 0 < s ∧ s * (T s / s) = T s ∧ (l + 1) / 2 < T s / s := by
  refine ⟨tendsto_id.atTop_mul_pos (sub_pos.2 hc) (hT.sub_const c), ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    hT.eventually_const_lt (show (l + 1) / 2 < l by linarith)] with s hs h
  exact ⟨hs, mul_div_cancel₀ _ hs.ne', h⟩

/-- The integral of the correlation, scaled: the limit of
`∫_0^1 [(sw)^p f(sw)] [√(sv) D_1(sv)] / (√v w^p) dv` with `w = t/s + 1 - 2v`. -/
private theorem tendsto_scaled_integral (hl : 1 < l)
    (hT : Tendsto (fun s => T s / s) atTop (𝓝 l)) {F g : ℝ → ℝ} {L M : ℝ} (hF : Continuous F)
    (hFlim : Tendsto F atTop (𝓝 L)) (hFle : ∀ τ, 0 < τ → |F τ| ≤ M) (hg : Continuous g)
    (hgpos : ∀ w, 0 < w → 0 < g w) (hgmono : ∀ x y, 0 < x → x ≤ y → g x ≤ g y) :
    Tendsto (fun s => ∫ v in (0 : ℝ)..1, F (s * (T s / s + 1 - 2 * v))
        * (√(s * v) * limitDefect (s * v) 1) / (√v * g (T s / s + 1 - 2 * v))) atTop
      (𝓝 (∫ v in (0 : ℝ)..1, L * (1 / √π) / (√v * g (l + 1 - 2 * v)))) := by
  have hev := (tendsto_of_ratio hl hT hl).2
  have hm : 0 < (l - 1) / 2 := by linarith
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hFle 1 one_pos)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v => M * 2 / g ((l - 1) / 2) * (1 / √v)) (Eventually.of_forall fun s => ?_) ?_
    (intervalIntegrable_one_div_sqrt.const_mul _) (Eventually.of_forall fun v hv => ?_)
  · refine Measurable.aestronglyMeasurable (Measurable.div (Measurable.mul ?_ ?_) ?_)
    · exact (hF.comp (by fun_prop)).measurable
    · exact ((by fun_prop : Continuous fun v => √(s * v)).mul
        ((continuous_limitDefect 1).comp (by fun_prop))).measurable
    · exact (continuous_sqrt.mul (hg.comp (by fun_prop))).measurable
  · filter_upwards [hev] with s hs
    refine Eventually.of_forall fun v hv => ?_
    rw [uIoc_of_le zero_le_one] at hv
    have hw : (l - 1) / 2 ≤ T s / s + 1 - 2 * v := by linarith [hs.2.2, hv.2]
    have hw0 := hm.trans_le hw
    have hsv : 0 < s * v := mul_pos hs.1 hv.1
    have hsv0 : 0 < √v := sqrt_pos.2 hv.1
    have hden : √v * g ((l - 1) / 2) ≤ √v * g (T s / s + 1 - 2 * v) :=
      mul_le_mul_of_nonneg_left (hgmono _ _ hm hw) hsv0.le
    rw [norm_div, norm_mul, Real.norm_of_nonneg (mul_pos hsv0 (hgpos _ hw0)).le]
    refine (div_le_div₀ (mul_nonneg hMnn zero_le_two)
      (mul_le_mul (hFle _ (mul_pos hs.1 hw0)) (sqrt_mul_limitDefect_one_le hsv)
        (abs_nonneg _) hMnn) (mul_pos hsv0 (hgpos _ hm)) hden).trans_eq ?_
    have := (hgpos _ hm).ne'
    field_simp
  · rw [uIoc_of_le zero_le_one] at hv
    have hw0 : 0 < l + 1 - 2 * v := by linarith [hv.2]
    have hw : Tendsto (fun s => T s / s + 1 - 2 * v) atTop (𝓝 (l + 1 - 2 * v)) :=
      (hT.add_const 1).sub_const _
    refine Tendsto.div ((hFlim.comp (tendsto_id.atTop_mul_pos hw0 hw)).mul ?_)
      (((hg.tendsto _).comp hw).const_mul _) (mul_pos (sqrt_pos.2 hv.1) (hgpos _ hw0)).ne'
    have h := (tendsto_sqrt_mul_limitDefect 1).comp
      (tendsto_id.atTop_mul_const hv.1)
    rwa [Nat.cast_one] at h

/-- The argument of the integrals after the substitution `u = s v`. -/
private theorem integral_scale (f : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) :
    ∫ u in (0 : ℝ)..s, f u = s * ∫ v in (0 : ℝ)..1, f (s * v) := by
  rw [integral_comp_mul_left f hs, mul_zero, mul_one, smul_eq_mul, mul_inv_cancel_left₀ hs]

/-- **Ageing**: for `s → ∞` with `t/s → λ > 1`, `C(t,s) → (2/π) arctan √(2/(λ-1))`. -/
theorem tendsto_chainCorrelation_ageing (hl : 1 < l)
    (hT : Tendsto (fun s => T s / s) atTop (𝓝 l)) :
    Tendsto (fun s => chainCorrelation (T s) s) atTop (𝓝 (2 / π * arctan (√(2 / (l - 1))))) := by
  have hev := (tendsto_of_ratio hl hT hl).2
  have h1 : Tendsto (fun s => walkKernel (T s + s) 0) atTop (𝓝 0) := by
    have hTs : Tendsto (fun s => T s + s) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [hev] with s hs
      have : 0 ≤ T s := by
        rw [← hs.2.1]
        exact mul_nonneg hs.1.le (by linarith [hs.2.2])
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => walkKernel_zero_nonneg _)
      (g := fun s => 1 / √(T s + s)) ?_ ((tendsto_sqrt_atTop.comp hTs).const_div_atTop 1)
    filter_upwards [hTs.eventually_gt_atTop 0] with s hs
    exact walkKernel_zero_le hs
  have h2 := (tendsto_scaled_integral hl hT
    (F := fun τ => √τ * walkKernel τ 0) (g := sqrt) (by fun_prop) tendsto_sqrt_mul_walkKernel_zero
    (fun τ hτ => sqrt_mul_walkKernel_le hτ) continuous_sqrt (fun w hw => sqrt_pos.2 hw)
    (fun x y _ h => sqrt_le_sqrt h)).const_mul 2
  have h := h1.add h2
  have e : 0 + 2 * ∫ v in (0 : ℝ)..1,
        1 / √(2 * π) * (1 / √π) / (√v * √(l + 1 - 2 * v))
      = 2 / π * arctan (√(2 / (l - 1))) := by
    have e1 : ∀ v : ℝ, 1 / √(2 * π) * (1 / √π) / (√v * √(l + 1 - 2 * v))
        = 1 / √(2 * π) * (1 / √π) * (1 / (√v * √(l + 1 - 2 * v))) := fun v => by ring
    have earc : arctan (√(2 / (l - 1))) = arcsin (√(2 / (l + 1))) := by
      rw [arctan_eq_arcsin]
      congr 1
      have h1 : 0 < l - 1 := by linarith
      rw [sq_sqrt (by positivity), ← sqrt_div (by positivity)]
      congr 1
      field_simp
      ring
    rw [zero_add]
    simp only [e1]
    rw [intervalIntegral.integral_const_mul,
      integral_inv_sqrt_mul_sqrt (by linarith : (2 : ℝ) < l + 1), earc, sqrt_mul zero_le_two]
    have h2 : √2 ≠ 0 := by positivity
    have hp : √π ≠ 0 := by positivity
    have hπ : π = √π ^ 2 := (sq_sqrt pi_pos.le).symm
    generalize √π = c at hπ hp ⊢
    rw [hπ]
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [hev] with s hs
  unfold chainCorrelation
  rw [integral_scale _ hs.1.ne', ← intervalIntegral.integral_const_mul s]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun v hv => ?_)
  rw [uIoc_of_le zero_le_one] at hv
  have hw : 0 < T s / s + 1 - 2 * v := by linarith [hs.2.2, hv.2]
  have e2 : T s + s - 2 * (s * v) = s * (T s / s + 1 - 2 * v) := by
    linear_combination -hs.2.1
  rw [e2, sqrt_mul hs.1.le, sqrt_mul hs.1.le]
  have h1 := (sqrt_pos.2 hv.1).ne'
  have h2 := (sqrt_pos.2 hw).ne'
  have hss : √s * √s = s := mul_self_sqrt hs.1.le
  field_simp
  rw [sq_sqrt hs.1.le]

/-! ### The response and the fluctuation–dissipation ratio -/

/-- `s q_{t-s}(0) D_r(s) → r/(π √(2(λ-1)))`. -/
private theorem tendsto_mul_walkKernel_mul_limitDefect (hl : 1 < l)
    (hT : Tendsto (fun s => T s / s) atTop (𝓝 l)) (r : ℕ) :
    Tendsto (fun s => s * (walkKernel (T s - s) 0 * limitDefect s r)) atTop
      (𝓝 (r / (π * √(2 * (l - 1))))) := by
  have h1 := tendsto_of_ratio hl hT hl
  have hl1 : 0 < l - 1 := by linarith
  have hw : Tendsto (fun s => T s / s - 1) atTop (𝓝 (l - 1)) := hT.sub_const 1
  have h := ((tendsto_sqrt_mul_walkKernel_zero.comp (tendsto_of_ratio hl hT hl).1).mul
    (tendsto_sqrt_mul_limitDefect r)).div hw.sqrt (sqrt_pos.2 hl1).ne'
  have e : 1 / √(2 * π) * (r / √π) / √(l - 1) = r / (π * √(2 * (l - 1))) := by
    have hπ : √π * √π = π := mul_self_sqrt pi_pos.le
    rw [sqrt_mul zero_le_two, sqrt_mul zero_le_two]
    conv_rhs => rw [← hπ]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [h1.2] with s hs
  have hw0 : 0 < T s / s - 1 := by linarith [hs.2.2]
  have e2 : s * (T s / s - 1) = T s - s := by linear_combination hs.2.1
  simp only [Function.comp_apply, Pi.div_apply]
  rw [e2, show √(T s - s) = √s * √(T s / s - 1) by rw [← sqrt_mul hs.1.le, e2]]
  have h2 := (sqrt_pos.2 hw0).ne'
  have hss : √s * √s = s := mul_self_sqrt hs.1.le
  field_simp
  rw [sq_sqrt hs.1.le]

/-- **The response decays like `1/s`**: `s R(t,s) → 1/(π √(2(λ-1)))`. -/
theorem tendsto_mul_chainResponse (hl : 1 < l)
    (hT : Tendsto (fun s => T s / s) atTop (𝓝 l)) :
    Tendsto (fun s => s * chainResponse (T s) s) atTop (𝓝 (1 / (π * √(2 * (l - 1))))) := by
  have h := (tendsto_mul_walkKernel_mul_limitDefect hl hT 2).div_const 2
  have e : ((2 : ℕ) : ℝ) / (π * √(2 * (l - 1))) / 2 = 1 / (π * √(2 * (l - 1))) := by
    rw [Nat.cast_ofNat]
    ring
  rw [e] at h
  exact h.congr fun s => by
    unfold chainResponse
    ring

/-- The derivative `∂_s C(t,s)`. -/
theorem hasDerivAt_chainCorrelation (t s : ℝ) :
    HasDerivAt (fun s => chainCorrelation t s)
      (walkSlope (t + s) + 2 * (walkKernel (t - s) 0 * limitDefect s 1
        + ∫ u in (0 : ℝ)..s, walkSlope (t + s - 2 * u) * limitDefect u 1)) s := by
  have h1 := (hasDerivAt_walkKernel_zero (t + s)).comp s ((hasDerivAt_id s).const_add t)
  have h2 := hasDerivAt_integral_self
    (K := fun s u => walkKernel (t + s - 2 * u) 0 * limitDefect u 1)
    (K' := fun s u => walkSlope (t + s - 2 * u) * limitDefect u 1)
    (((continuous_walkKernel 0).comp (by fun_prop)).mul
      ((continuous_limitDefect 1).comp continuous_snd))
    ((continuous_walkSlope.comp (by fun_prop)).mul
      ((continuous_limitDefect 1).comp continuous_snd))
    (fun x u => by
      have h := (hasDerivAt_walkKernel_zero (t + x - 2 * u)).comp x
        (((hasDerivAt_id x).const_add t).sub_const (2 * u))
      rw [mul_one] at h
      exact h.mul_const _) 0 s
  have h := h1.add (h2.const_mul 2)
  have e : t + s - 2 * s = t - s := by ring
  rw [mul_one, e] at h
  exact h

/-- `s ∂_s C(t,s) → √2 λ / (π √(λ-1) (λ+1))`. -/
theorem tendsto_mul_deriv_chainCorrelation (hl : 1 < l)
    (hT : Tendsto (fun s => T s / s) atTop (𝓝 l)) :
    Tendsto (fun s => s * deriv (fun s' => chainCorrelation (T s) s') s) atTop
      (𝓝 (√2 * l / (π * √(l - 1) * (l + 1)))) := by
  have hev := (tendsto_of_ratio hl hT hl).2
  have hl1 : 0 < l - 1 := by linarith
  -- the end point of the first term
  have h1 : Tendsto (fun s => s * walkSlope (T s + s)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s => 2 / √s) ?_ (tendsto_sqrt_atTop.const_div_atTop 2)
    filter_upwards [hev] with s hs
    have hsT : s ≤ T s + s := by
      have : 0 ≤ T s := by
        rw [← hs.2.1]
        exact mul_nonneg hs.1.le (by linarith [hs.2.2])
      linarith
    have hτ : 0 < T s + s := hs.1.trans_le hsT
    rw [norm_mul, Real.norm_of_nonneg hs.1.le]
    refine (mul_le_mul_of_nonneg_left (abs_walkSlope_le hτ) hs.1.le).trans ?_
    have hss : s / √s = √s := div_sqrt
    have h3 : s * (2 / ((T s + s) * √(T s + s))) ≤ s * (2 / (s * √s)) := by
      refine mul_le_mul_of_nonneg_left ?_ hs.1.le
      refine div_le_div_of_nonneg_left zero_le_two (mul_pos hs.1 (sqrt_pos.2 hs.1)) ?_
      exact mul_le_mul hsT (sqrt_le_sqrt hsT) (sqrt_nonneg _) hτ.le
    refine h3.trans_eq ?_
    have := (sqrt_pos.2 hs.1).ne'
    have := hs.1.ne'
    field_simp
  -- the boundary term
  have h2 := tendsto_mul_walkKernel_mul_limitDefect hl hT 1
  -- the integral
  have h3 := tendsto_scaled_integral hl hT
    (F := fun τ => τ * √τ * walkSlope τ) (g := fun w => w * √w) (by fun_prop)
    tendsto_rpow_mul_walkSlope (fun τ hτ => abs_rpow_mul_walkSlope_le hτ) (by fun_prop)
    (fun w hw => mul_pos hw (sqrt_pos.2 hw))
    (fun x y hx h => mul_le_mul h (sqrt_le_sqrt h) (sqrt_nonneg _) (hx.le.trans h))
  have h := h1.add ((h2.add h3).const_mul 2)
  have e : 0 + 2 * (((1 : ℕ) : ℝ) / (π * √(2 * (l - 1)))
        + ∫ v in (0 : ℝ)..1, -(1 / (2 * √(2 * π))) * (1 / √π)
          / (√v * ((l + 1 - 2 * v) * √(l + 1 - 2 * v))))
      = √2 * l / (π * √(l - 1) * (l + 1)) := by
    have e1 : ∀ v : ℝ, -(1 / (2 * √(2 * π))) * (1 / √π)
          / (√v * ((l + 1 - 2 * v) * √(l + 1 - 2 * v)))
        = -(1 / (2 * √(2 * π))) * (1 / √π)
          * (1 / (√v * ((l + 1 - 2 * v) * √(l + 1 - 2 * v)))) := fun v => by ring
    simp only [e1]
    rw [intervalIntegral.integral_const_mul,
      integral_inv_sqrt_mul_rpow (by linarith : (2 : ℝ) < l + 1), zero_add, Nat.cast_one,
      sqrt_mul zero_le_two, sqrt_mul zero_le_two,
      show l + 1 - 2 = l - 1 by ring]
    have h2 : √2 ≠ 0 := by positivity
    have hp : √π ≠ 0 := by positivity
    have hl2 : √(l - 1) ≠ 0 := (sqrt_pos.2 hl1).ne'
    have hl3 : l + 1 ≠ 0 := by linarith
    have hπ : π = √π ^ 2 := (sq_sqrt pi_pos.le).symm
    have h22 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
    generalize √π = c at hπ hp ⊢
    rw [hπ]
    field_simp
    rw [h22]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [hev] with s hs
  rw [(hasDerivAt_chainCorrelation (T s) s).deriv,
    integral_scale (fun u => walkSlope (T s + s - 2 * u) * limitDefect u 1) hs.1.ne']
  have hint : s * ∫ v in (0 : ℝ)..1,
        walkSlope (T s + s - 2 * (s * v)) * limitDefect (s * v) 1
      = (∫ v in (0 : ℝ)..1, s * (T s / s + 1 - 2 * v) * √(s * (T s / s + 1 - 2 * v))
          * walkSlope (s * (T s / s + 1 - 2 * v)) * (√(s * v) * limitDefect (s * v) 1)
          / (√v * ((T s / s + 1 - 2 * v) * √(T s / s + 1 - 2 * v)))) / s := by
    rw [eq_div_iff hs.1.ne', mul_right_comm, ← intervalIntegral.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v hv => ?_)
    rw [uIoc_of_le zero_le_one] at hv
    have hw : 0 < T s / s + 1 - 2 * v := by linarith [hs.2.2, hv.2]
    have e2 : T s + s - 2 * (s * v) = s * (T s / s + 1 - 2 * v) := by
      linear_combination -hs.2.1
    rw [e2, sqrt_mul hs.1.le, sqrt_mul hs.1.le]
    have h1 := (sqrt_pos.2 hv.1).ne'
    have h2 := (sqrt_pos.2 hw).ne'
    have h3 := hw.ne'
    have hss : √s ^ 2 = s := sq_sqrt hs.1.le
    field_simp
    rw [hss]
    ring
  rw [hint]
  have := hs.1.ne'
  field_simp

/-- **The fluctuation–dissipation ratio** `R/∂_s C` tends to `(λ+1)/(2λ)`. -/
theorem tendsto_fluctuationDissipationRatio (hl : 1 < l)
    (hT : Tendsto (fun s => T s / s) atTop (𝓝 l)) :
    Tendsto (fun s => chainResponse (T s) s / deriv (fun s' => chainCorrelation (T s) s') s)
      atTop (𝓝 ((l + 1) / (2 * l))) := by
  have hl1 : 0 < l - 1 := by linarith
  have hl0 : 0 < l := by linarith
  have h := (tendsto_mul_chainResponse hl hT).div (tendsto_mul_deriv_chainCorrelation hl hT)
    (by
      have := sqrt_pos.2 hl1
      have : 0 < √2 * l / (π * √(l - 1) * (l + 1)) := by
        have : 0 < l + 1 := by linarith
        positivity
      exact this.ne')
  have e : 1 / (π * √(2 * (l - 1))) / (√2 * l / (π * √(l - 1) * (l + 1)))
      = (l + 1) / (2 * l) := by
    have h2 : √2 ≠ 0 := by positivity
    have hl2 : √(l - 1) ≠ 0 := (sqrt_pos.2 hl1).ne'
    have h22 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
    have := pi_pos.ne'
    have hl3 : l + 1 ≠ 0 := by linarith
    have hl4 := hl0.ne'
    rw [sqrt_mul zero_le_two]
    field_simp
    rw [h22]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [Pi.div_apply, mul_div_mul_left _ _ hs.ne']

end PhysicsMath.StatisticalMechanics.OrderingDynamics
