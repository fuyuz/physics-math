module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.Mathematics.LinearRiccati
public import PhysicsMath.Relativity.Cosmology.HubbleRate

/-!
# Reactions that stop: linear relaxation in an expanding universe

A quantity `Y` that relaxes to the equilibrium value `Y_eq(t)` with the rate `Γ(t) ≥ 0`,
`Y' = -Γ (Y - Y_eq)`. If `∫ Γ dt = ∞` and `Y_eq → y`, every solution tends to `y`. If
`∫ Γ dt < ∞`, the difference of two solutions tends to `e^{-∫Γ}` times its first value: the
initial state is remembered for ever. A reaction with `Γ/H = (T/T_f)^p`, `p > 0`, `T ∝ 1/a`, has
`∫ Γ dt = ∫ (Γ/H) d log a ≤ 1/p` from `T_f` on: **every such reaction freezes**.

## Physical assumptions
- None beyond the equation of relaxation.

## Inputs
The equation `Y' = -Γ (Y - Y_eq)`, the rate and the expansion `a(x⁰)`, with `T ∝ 1/a`.

## Main definitions
- `IsRelaxation`

## Main results
- `exists_isRelaxation`
- `tendsto_of_isRelaxation`: `∫ Γ = ∞`
- `tendsto_sub_of_isRelaxation`: `∫ Γ → L`
- `integral_rate_expansion`, `tendsto_sub_of_expansion`

## References
- G. Steigman, D. N. Schramm, J. E. Gunn, *Cosmological limits to the number of massive leptons*,
  Phys. Lett. B 66, 202 (1977)
-/

@[expose] public section

open Real Set Filter intervalIntegral PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Relativity.Cosmology

variable {Γ Yeq Y Y' G : ℝ → ℝ} {t₀ : ℝ}

/-- `Y` relaxes to `Y_eq` with the rate `Γ` from the time `t₀` on: `Y' = -Γ (Y - Y_eq)`. -/
def IsRelaxation (Γ Yeq Y : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∀ t ∈ Ici t₀, HasDerivAt Y (-Γ t * (Y t - Yeq t)) t

/-- There is a solution with every initial value. -/
theorem exists_isRelaxation (hΓ : Continuous Γ) (hY : Continuous Yeq) (t₀ y₀ : ℝ) :
    ∃ Y : ℝ → ℝ, Y t₀ = y₀ ∧ IsRelaxation Γ Yeq Y t₀ := by
  have hA : Continuous fun s => (-Γ (s + t₀)) • ContinuousLinearMap.id ℝ ℝ :=
    (hΓ.comp (continuous_add_const t₀)).neg.smul continuous_const
  have hg : Continuous fun s => Γ (s + t₀) * Yeq (s + t₀) :=
    (hΓ.comp (continuous_add_const t₀)).mul (hY.comp (continuous_add_const t₀))
  obtain ⟨y, hy0, hy⟩ := exists_hasDerivAt_linear hA hg y₀
  refine ⟨fun t => y (t - t₀), by simp only [sub_self, hy0], fun t _ => ?_⟩
  refine ((hy (t - t₀)).comp_sub_const t t₀).congr_deriv ?_
  simp only [_root_.smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul,
    sub_add_cancel]
  ring

/-- The difference of two solutions, with `G' = Γ`, is `D(t₀) e^{-(G(t) - G(t₀))}`. -/
theorem sub_eq_mul_exp_of_isRelaxation {Y₁ Y₂ : ℝ → ℝ} (hG : ∀ t ∈ Ici t₀, HasDerivAt G (Γ t) t)
    (h₁ : IsRelaxation Γ Yeq Y₁ t₀) (h₂ : IsRelaxation Γ Yeq Y₂ t₀) {t : ℝ} (ht : t₀ ≤ t) :
    Y₁ t - Y₂ t = (Y₁ t₀ - Y₂ t₀) * exp (-(G t - G t₀)) := by
  have hd : ∀ s ∈ Ici t₀, HasDerivAt (fun s => (Y₁ s - Y₂ s) * exp (G s)) 0 s := fun s hs => by
    refine (((h₁ s hs).fun_sub (h₂ s hs)).fun_mul (hG s hs).exp).congr_deriv ?_
    ring
  have h := constant_of_has_deriv_right_zero (a := t₀) (b := t)
    (f := fun s => (Y₁ s - Y₂ s) * exp (G s))
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) t (right_mem_Icc.2 ht)
  have e : exp (-(G t - G t₀)) = exp (G t₀) / exp (G t) := by
    rw [neg_sub, exp_sub]
  rw [e, mul_div_assoc', eq_div_iff (exp_pos _).ne', h]

/-- `∫_{t₀}^t Γ` as an antiderivative of a continuous rate. -/
private theorem hasDerivAt_integral_rate (hΓ : Continuous Γ) (t₀ t : ℝ) :
    HasDerivAt (fun t => ∫ s in t₀..t, Γ s) (Γ t) t :=
  (hΓ.integral_hasStrictDerivAt t₀ t).hasDerivAt

/-- An upper bound for a solution after the time `T`, if `Y_eq ≤ M` there. -/
private theorem le_of_isRelaxation (hΓ : Continuous Γ) (hΓ0 : ∀ t ∈ Ici t₀, 0 ≤ Γ t)
    (hY : IsRelaxation Γ Yeq Y t₀) {T M C : ℝ} (hT : t₀ ≤ T) (hM : ∀ t ∈ Ici T, Yeq t ≤ M)
    (hC : Y T - M ≤ C) {t : ℝ} (ht : T ≤ t) : Y t ≤ M + C * exp (-∫ s in T..t, Γ s) := by
  have h := nonneg_of_neg_mul_le_deriv (t₀ := T) (k := Γ)
    (f := fun s => M + C * exp (-∫ r in T..s, Γ r) - Y s)
    (f' := fun s => C * (exp (-∫ r in T..s, Γ r) * -Γ s) - -Γ s * (Y s - Yeq s))
    hΓ.continuousOn
    (fun s hs => (((hasDerivAt_integral_rate hΓ T s).neg.exp.const_mul C).const_add M).sub
      (hY s (hT.trans hs)))
    (fun s hs => by
      have h1 := mul_nonneg (hΓ0 s (hT.trans hs)) (sub_nonneg.2 (hM s hs))
      linear_combination h1)
    (by
      simp only [integral_same, neg_zero, exp_zero, mul_one]
      linarith) ht
  linarith

/-- **If `∫ Γ = ∞`, every solution follows the equilibrium**: if `Y_eq → y`, then `Y → y`. -/
theorem tendsto_of_isRelaxation {y : ℝ} (hΓ : Continuous Γ) (hΓ0 : ∀ t ∈ Ici t₀, 0 ≤ Γ t)
    (hint : Tendsto (fun t => ∫ s in t₀..t, Γ s) atTop atTop) (heq : Tendsto Yeq atTop (𝓝 y))
    (hY : IsRelaxation Γ Yeq Y t₀) : Tendsto Y atTop (𝓝 y) := by
  have key : ∀ (Z Zeq : ℝ → ℝ) (z : ℝ), IsRelaxation Γ Zeq Z t₀ → Tendsto Zeq atTop (𝓝 z) →
      ∀ ε > 0, ∀ᶠ t in atTop, Z t < z + ε := by
    intro Z Zeq z hZ hz ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((hz.eventually_le_const (lt_add_of_pos_right z (half_pos hε))).and (eventually_ge_atTop t₀))
    have hT0 : t₀ ≤ T := (hT T le_rfl).2
    have hexp : Tendsto (fun t => z + ε / 2 + (Z T - (z + ε / 2)) * exp (-∫ s in T..t, Γ s))
        atTop (𝓝 (z + ε / 2 + (Z T - (z + ε / 2)) * 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_exp_neg_atTop_nhds_zero.comp ?_))
      refine (tendsto_atTop_add_const_right _ (-∫ s in t₀..T, Γ s) hint).congr fun t => ?_
      rw [← sub_eq_add_neg, integral_interval_sub_left (hΓ.intervalIntegrable _ _)
        (hΓ.intervalIntegrable _ _)]
    rw [mul_zero, add_zero] at hexp
    filter_upwards [hexp.eventually_lt_const (show z + ε / 2 < z + ε by linarith),
      eventually_ge_atTop T] with t h1 h2
    exact (le_of_isRelaxation hΓ hΓ0 hZ hT0 (fun s hs => (hT s hs).1) le_rfl h2).trans_lt h1
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hneg : IsRelaxation Γ (fun t => -Yeq t) (fun t => -Y t) t₀ := fun t ht =>
    (hY t ht).neg.congr_deriv (by ring)
  filter_upwards [key Y Yeq y hY heq ε hε, key _ _ (-y) hneg heq.neg ε hε] with t h1 h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **If `∫ Γ < ∞`, the initial state is remembered for ever**: if `∫_{t₀}^t Γ → L`, the
difference of two solutions tends to `e^{-L}` times its first value. -/
theorem tendsto_sub_of_isRelaxation {Y₁ Y₂ : ℝ → ℝ} {L : ℝ} (hΓ : Continuous Γ)
    (hint : Tendsto (fun t => ∫ s in t₀..t, Γ s) atTop (𝓝 L)) (h₁ : IsRelaxation Γ Yeq Y₁ t₀)
    (h₂ : IsRelaxation Γ Yeq Y₂ t₀) :
    Tendsto (fun t => Y₁ t - Y₂ t) atTop (𝓝 ((Y₁ t₀ - Y₂ t₀) * exp (-L))) := by
  refine (hint.neg.rexp.const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [sub_eq_mul_exp_of_isRelaxation (fun s _ => hasDerivAt_integral_rate hΓ t₀ s) h₁ h₂ ht,
    integral_same, sub_zero]

/-! ### An expanding universe -/

variable {a : ScaleFactor} {t_f p t : ℝ}

/-- `-(a_f/a)^p/p` is an antiderivative of `H (a_f/a)^p`. -/
private theorem hasDerivAt_antiderivative_rate (hp : p ≠ 0) (htf : t_f ∈ a.times)
    (ht : t ∈ a.times) :
    HasDerivAt (fun t => -(a.toFun t_f / a.toFun t) ^ p / p)
      (hubbleRate a t * (a.toFun t_f / a.toFun t) ^ p) t := by
  have ha := a.ne_zero ht
  have h0 : a.toFun t_f / a.toFun t ≠ 0 := div_ne_zero (a.ne_zero htf) ha
  have h := (((hasDerivAt_const t (a.toFun t_f)).fun_div (a.hasDerivAt ht) ha).rpow_const
    (p := p) (Or.inl h0)).neg.div_const p
  refine h.congr_deriv ?_
  rw [hubbleRate, rpow_sub_one h0]
  have := a.ne_zero htf
  field_simp
  ring

/-- **The number of collisions after `t_f`**: with `Γ = H (a_f/a)^p`, that is
`Γ/H = (T/T_f)^p`, `∫_{t_f}^t Γ = (1 - (a_f/a(t))^p)/p`. -/
theorem integral_rate_expansion (hp : p ≠ 0) (hsub : Ici t_f ⊆ a.times) (ht : t_f ≤ t) :
    ∫ s in t_f..t, hubbleRate a s * (a.toFun t_f / a.toFun s) ^ p
      = (1 - (a.toFun t_f / a.toFun t) ^ p) / p := by
  have hmem : uIcc t_f t ⊆ a.times := by
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self.trans hsub
  have htf := hsub self_mem_Ici
  have hc : ContinuousOn (fun s => hubbleRate a s * (a.toFun t_f / a.toFun s) ^ p)
      (uIcc t_f t) := by
    intro s hs
    have hsa := hmem hs
    have h0 : a.toFun t_f / a.toFun s ≠ 0 := div_ne_zero (a.ne_zero htf) (a.ne_zero hsa)
    exact ((Cosmology.hasDerivAt_hubbleRate a hsa).continuousAt.mul
      ((continuousAt_const.div (a.hasDerivAt hsa).continuousAt
        (a.ne_zero hsa)).rpow_const (Or.inl h0))).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt (fun s hs => hasDerivAt_antiderivative_rate hp htf (hmem hs))
    hc.intervalIntegrable, div_self (a.ne_zero htf), one_rpow]
  ring

/-- **Every such reaction freezes**: if `a → ∞`, the difference of two solutions tends to
`e^{-1/p}` times its value at `t_f`: after `t_f` there are only `1/p` further collisions. -/
theorem tendsto_sub_of_expansion {Y₁ Y₂ : ℝ → ℝ} (hp : 0 < p) (hsub : Ici t_f ⊆ a.times)
    (hΓ : ∀ t ∈ Ici t_f, Γ t = hubbleRate a t * (a.toFun t_f / a.toFun t) ^ p)
    (ha : Tendsto a.toFun atTop atTop) (h₁ : IsRelaxation Γ Yeq Y₁ t_f)
    (h₂ : IsRelaxation Γ Yeq Y₂ t_f) :
    Tendsto (fun t => Y₁ t - Y₂ t) atTop (𝓝 ((Y₁ t_f - Y₂ t_f) * exp (-(1 / p)))) := by
  have htf := hsub self_mem_Ici
  set G : ℝ → ℝ := fun t => -(a.toFun t_f / a.toFun t) ^ p / p with hG
  have hGd : ∀ t ∈ Ici t_f, HasDerivAt G (Γ t) t := fun t ht => by
    rw [hΓ t ht]
    exact hasDerivAt_antiderivative_rate hp.ne' htf (hsub ht)
  have hlim : Tendsto (fun t => G t - G t_f) atTop (𝓝 (1 / p)) := by
    have h1 : Tendsto (fun t => (a.toFun t_f / a.toFun t) ^ p) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := a.toFun t_f)).div_atTop ha
      have h2 := h.rpow_const (p := p) (Or.inr hp.le)
      rwa [zero_rpow hp.ne'] at h2
    have h3 := (h1.neg.div_const p).sub_const (G t_f)
    have e : -(0 : ℝ) / p - G t_f = 1 / p := by
      simp only [hG, neg_zero, zero_div, zero_sub, div_self (a.ne_zero htf), one_rpow]
      ring
    rwa [e] at h3
  refine (hlim.neg.rexp.const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop t_f] with t ht
  rw [sub_eq_mul_exp_of_isRelaxation hGd h₁ h₂ ht]

end PhysicsMath.Relativity.Cosmology
