module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.SineComparison

/-!
# Fronts between two phases

The order parameter `u(x, t)` of a system on a line obeys `u_t = D u_xx − V'(u)`.

## Physical assumptions
The equation of Allen and Cahn, with a mobility `D > 0` and a free energy density `V`, is an input:
a macroscopic description of an order parameter that is not conserved, and therefore an
approximation. The same equation with `V'(u) = −k u(1−u)` is the equation of Fisher and of
Kolmogorov, Petrovsky and Piskunov for the spread of a favoured type. All results below are exact
consequences of the equation. A front of speed `c` is a solution `u(x, t) = U(x − ct)`.

## Main definitions
- `IsAllenCahnSolution`, `IsFront`

## Main results
- `IsFront.isAllenCahnSolution`, `isFront_of_isAllenCahnSolution`: fronts and solutions
- `IsFront.speed_mul_integral_sq`: `c ∫ U'² = V(u₊) − V(u₋)`; `IsFront.speed_pos_iff`,
  `IsFront.speed_eq_zero_iff`: **the phase with the lower `V` grows**
- `isFront_bistable`: the exact front for a double well
- `IsFront.two_sqrt_le_speed`: **a positive front into the unstable state has `c ≥ 2√(Dk)`**
- `isFront_kpp`: the front of speed `(5/√6)√(Dk)`

## Not covered
Existence of fronts of the Fisher equation for all `c ≥ 2√(Dk)`; approach of solutions to fronts.
The front of a nerve pulse in McKean's model is in
`StatisticalMechanics/ExcitableMedia/McKeanFront.lean`.

## References
- R. A. Fisher, *The wave of advance of advantageous genes*, Ann. Eugenics 7, 355 (1937)
- S. M. Allen, J. W. Cahn, *A microscopic theory for antiphase boundary motion and its application
  to antiphase domain coarsening*, Acta Metall. 27, 1085 (1979)
- M. J. Ablowitz, A. Zeppetella, *Explicit solutions of Fisher's equation for a special wave speed*,
  Bull. Math. Biol. 41, 835 (1979)
-/

@[expose] public section

open Filter Set Real MeasureTheory
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Nucleation

/-- A solution of `u_t = D u_xx − V'(u)`, where `u x t` is the order parameter at the place `x`
and time `t`. -/
def IsAllenCahnSolution (D : ℝ) (V' : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ ux uxx : ℝ → ℝ → ℝ, ∀ x t, HasDerivAt (fun y => u y t) (ux x t) x ∧
    HasDerivAt (fun y => ux y t) (uxx x t) x ∧
    HasDerivAt (fun s => u x s) (D * uxx x t - V' (u x t)) t

/-- The profile `U` of a front of speed `c`, with derivative `U'`: `D U'' + c U' = V'(U)`. -/
structure IsFront (D : ℝ) (V' : ℝ → ℝ) (c : ℝ) (U U' : ℝ → ℝ) : Prop where
  /-- `U'` is the derivative of the profile. -/
  hasDerivAt : ∀ x, HasDerivAt U (U' x) x
  /-- The equation of the profile. -/
  hasDerivAt_deriv : ∀ x, HasDerivAt U' ((V' (U x) - c * U' x) / D) x

variable {D c : ℝ} {V V' U U' : ℝ → ℝ}

/-- A front profile gives a solution that moves with the speed `c`. -/
theorem IsFront.isAllenCahnSolution (h : IsFront D V' c U U') (hD : D ≠ 0) :
    IsAllenCahnSolution D V' fun x t => U (x - c * t) := by
  refine ⟨fun x t => U' (x - c * t),
    fun x t => (V' (U (x - c * t)) - c * U' (x - c * t)) / D, fun x t =>
      ⟨(h.hasDerivAt _).comp_sub_const x (c * t), (h.hasDerivAt_deriv _).comp_sub_const x (c * t),
        ?_⟩⟩
  have hx : HasDerivAt (fun s => x - c * s) (-(c * 1)) t :=
    ((hasDerivAt_id t).const_mul c).const_sub x
  refine ((h.hasDerivAt _).comp t hx).congr_deriv ?_
  field_simp
  ring

/-- Conversely, a solution of the form `U(x − ct)` with a twice differentiable `U` is a front. -/
theorem isFront_of_isAllenCahnSolution {U'' : ℝ → ℝ} (hD : D ≠ 0)
    (hU : ∀ x, HasDerivAt U (U' x) x) (hU' : ∀ x, HasDerivAt U' (U'' x) x)
    (h : IsAllenCahnSolution D V' fun x t => U (x - c * t)) : IsFront D V' c U U' := by
  refine ⟨hU, fun x => (hU' x).congr_deriv ?_⟩
  obtain ⟨ux, uxx, h⟩ := h
  have hux : (fun y => ux y 0) = U' := by
    funext y
    have h1 := (h y 0).1
    simp only [mul_zero, sub_zero] at h1
    exact h1.unique (hU y)
  have h2 := (h x 0).2.1
  rw [hux] at h2
  have h3 := (h x 0).2.2
  have hx : HasDerivAt (fun s => x - c * s) (-(c * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub x
  have h4 : HasDerivAt (fun s => U (x - c * s)) (U' x * -(c * 1)) 0 := by
    refine HasDerivAt.comp 0 ?_ hx
    simpa using hU x
  have h5 := h3.unique h4
  simp only [mul_zero, sub_zero] at h5
  rw [(hU' x).unique h2, eq_div_iff hD]
  linear_combination h5

namespace IsFront

theorem continuous (h : IsFront D V' c U U') : Continuous U :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt x).continuousAt

theorem continuous_deriv (h : IsFront D V' c U U') : Continuous U' :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt_deriv x).continuousAt

section Energy

variable (h : IsFront D V' c U U') (hD : D ≠ 0) (hV : ∀ y, HasDerivAt V (V' y) y)

include h hD hV

/-- The first integral: `c ∫ U'²` over an interval is the loss of `D U'²/2 − V(U)`. -/
theorem speed_mul_intervalIntegral_sq (a b : ℝ) :
    c * ∫ x in a..b, U' x ^ 2
      = (D / 2 * U' a ^ 2 - V (U a)) - (D / 2 * U' b ^ 2 - V (U b)) := by
  have hH : ∀ x, HasDerivAt (fun x => D / 2 * U' x ^ 2 - V (U x)) (-(c * U' x ^ 2)) x := by
    intro x
    refine ((((h.hasDerivAt_deriv x).pow 2).const_mul (D / 2)).sub
      ((hV (U x)).comp x (h.hasDerivAt x))).congr_deriv ?_
    push_cast
    field_simp
    ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun x _ => hH x)
    ((continuous_const.mul (h.continuous_deriv.pow 2)).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at this
  linear_combination -this

variable {um up : ℝ} (hbot : Tendsto U atBot (𝓝 um)) (htop : Tendsto U atTop (𝓝 up))
  (hbot' : Tendsto U' atBot (𝓝 0)) (htop' : Tendsto U' atTop (𝓝 0))

include hbot htop hbot' htop'

theorem tendsto_speed_mul_intervalIntegral_sq :
    Tendsto (fun R : ℝ => c * ∫ x in -R..R, U' x ^ 2) atTop (𝓝 (V up - V um)) := by
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun y => (hV y).continuousAt
  have h1 : Tendsto (fun x => D / 2 * U' x ^ 2 - V (U x)) atBot (𝓝 (D / 2 * 0 ^ 2 - V um)) :=
    ((hbot'.pow 2).const_mul _).sub ((hVc.tendsto um).comp hbot)
  have h2 : Tendsto (fun x => D / 2 * U' x ^ 2 - V (U x)) atTop (𝓝 (D / 2 * 0 ^ 2 - V up)) :=
    ((htop'.pow 2).const_mul _).sub ((hVc.tendsto up).comp htop)
  have := (h1.comp tendsto_neg_atTop_atBot).sub h2
  rw [show D / 2 * 0 ^ 2 - V um - (D / 2 * 0 ^ 2 - V up) = V up - V um by ring] at this
  exact this.congr fun R => (speed_mul_intervalIntegral_sq h hD hV _ _).symm

/-- A moving front has a square integrable derivative. -/
theorem integrable_sq_deriv (hc : c ≠ 0) : Integrable fun x => U' x ^ 2 := by
  refine integrable_of_intervalIntegral_norm_tendsto ((V up - V um) / c)
    (fun R : ℝ => ((h.continuous_deriv.pow 2).integrableOn_Ioc)) tendsto_neg_atTop_atBot
    tendsto_id ?_
  have := (tendsto_speed_mul_intervalIntegral_sq h hD hV hbot htop hbot' htop').div_const c
  refine this.congr fun R => ?_
  rw [mul_div_cancel_left₀ _ hc]
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact (Real.norm_of_nonneg (sq_nonneg (U' x))).symm

/-- **The speed of a front**: `c ∫ U'² = V(u₊) − V(u₋)`. -/
theorem speed_mul_integral_sq : c * ∫ x, U' x ^ 2 = V up - V um := by
  have ht := tendsto_speed_mul_intervalIntegral_sq h hD hV hbot htop hbot' htop'
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul] at ht ⊢
    exact tendsto_nhds_unique tendsto_const_nhds ht
  · exact tendsto_nhds_unique ((intervalIntegral_tendsto_integral
      (integrable_sq_deriv h hD hV hbot htop hbot' htop' hc) tendsto_neg_atTop_atBot
      tendsto_id).const_mul c) ht

/-- A front that is not constant moves to the right exactly if the phase on the left has the lower
`V`. -/
theorem speed_pos_iff (hne : ∃ x, U' x ≠ 0) : 0 < c ↔ V um < V up := by
  have heq := speed_mul_integral_sq h hD hV hbot htop hbot' htop'
  have hI : c ≠ 0 → 0 < ∫ x, U' x ^ 2 := fun hc => by
    obtain ⟨x, hx⟩ := hne
    exact integral_pos_of_integrable_nonneg_ne_zero (h.continuous_deriv.pow 2)
      (integrable_sq_deriv h hD hV hbot htop hbot' htop' hc) (fun y => sq_nonneg _)
      (pow_ne_zero 2 hx)
  rw [← sub_pos (a := V up), ← heq]
  constructor
  · exact fun hc => mul_pos hc (hI hc.ne')
  · exact fun hp => pos_of_mul_pos_left hp (integral_nonneg fun y => sq_nonneg _)

/-- A front that is not constant rests exactly if both phases have the same `V`. -/
theorem speed_eq_zero_iff (hne : ∃ x, U' x ≠ 0) : c = 0 ↔ V um = V up := by
  have heq := speed_mul_integral_sq h hD hV hbot htop hbot' htop'
  refine ⟨fun hc => ?_, fun hVeq => ?_⟩
  · rw [hc, zero_mul] at heq
    exact (sub_eq_zero.1 heq.symm).symm
  · by_contra hc
    obtain ⟨x, hx⟩ := hne
    have hI : 0 < ∫ x, U' x ^ 2 := integral_pos_of_integrable_nonneg_ne_zero
      (h.continuous_deriv.pow 2) (integrable_sq_deriv h hD hV hbot htop hbot' htop' hc)
      (fun y => sq_nonneg _) (pow_ne_zero 2 hx)
    rw [hVeq, sub_self] at heq
    exact hI.ne' ((mul_eq_zero.1 heq).resolve_left hc)

end Energy

/-- A positive front of `u_t = D u_xx + k u(1−u)` that tends to `0` at `+∞` moves forward: a
front that rests or moves backwards would increase for large `x`. -/
private theorem speed_pos_of_kpp {k : ℝ} (hD : 0 < D) (hk : 0 ≤ k)
    (h : IsFront D (fun u => -(k * u * (1 - u))) c U U') (hpos : ∀ x, 0 < U x)
    (htop : Tendsto U atTop (𝓝 0)) : 0 < c := by
  by_contra! hc
  have hcD : c / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hD.le
  obtain ⟨X, hX⟩ := eventually_atTop.1 (htop.eventually (eventually_le_nhds one_pos))
  set P := fun x => U' x + c / D * U x with hP
  have hPd : ∀ x, HasDerivAt P (-(k * U x * (1 - U x)) / D) x := fun x => by
    refine ((h.hasDerivAt_deriv x).add ((h.hasDerivAt x).const_mul (c / D))).congr_deriv ?_
    ring
  have hPanti : AntitoneOn P (Ici X) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici X)
      (fun x _ => (hPd x).continuousAt.continuousWithinAt)
      (fun x _ => (hPd x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg
      (mul_nonneg hk (hpos x).le) (sub_nonneg.2 (hX x hx.le)))) hD.le
  -- `P` is not negative, else `U` would fall linearly
  have hP0 : ∀ x ∈ Ici X, 0 ≤ P x := by
    intro x₁ hx₁
    by_contra! hneg
    have hlim : Tendsto (fun x => c / D * U x) atTop (𝓝 0) := by
      simpa using htop.const_mul (c / D)
    obtain ⟨x₂, hx₂⟩ := eventually_atTop.1
      ((hlim.eventually (eventually_ge_nhds (show P x₁ / 2 < 0 by linarith))).and
        (eventually_ge_atTop x₁))
    have hx₂1 : x₁ ≤ x₂ := (hx₂ x₂ le_rfl).2
    have hslope : ∀ y ∈ interior (Ici x₂), deriv U y ≤ P x₁ / 2 := by
      intro y hy
      rw [interior_Ici] at hy
      have h1 := (hx₂ y hy.le).1
      have h2 : P y ≤ P x₁ := hPanti hx₁ (hx₁.trans (hx₂1.trans hy.le)) (hx₂1.trans hy.le)
      have h3 : U' y = P y - c / D * U y := by rw [hP]; ring
      rw [(h.hasDerivAt y).deriv]
      linarith
    set x := x₂ + U x₂ / (-(P x₁ / 2)) with hx
    have hx2 : x₂ ≤ x := le_add_of_nonneg_right (div_nonneg (hpos x₂).le (by linarith))
    have := (convex_Ici x₂).image_sub_le_mul_sub_of_deriv_le h.continuous.continuousOn
      (fun y _ => (h.hasDerivAt y).differentiableAt.differentiableWithinAt) hslope
      x₂ self_mem_Ici x hx2 hx2
    have e : P x₁ / 2 * (x - x₂) = -U x₂ := by
      rw [hx, add_sub_cancel_left]
      have : P x₁ ≠ 0 := hneg.ne
      field_simp
    linarith [hpos x]
  have hmono : MonotoneOn U (Ici X) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici X) h.continuous.continuousOn
      (fun x _ => (h.hasDerivAt x).hasDerivWithinAt) fun x hx => ?_
    have h1 := hP0 x (interior_subset hx)
    have h2 : c / D * U x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcD (hpos x).le
    simp only [hP] at h1
    linarith
  have : U X ≤ 0 := ge_of_tendsto htop (by
    filter_upwards [eventually_ge_atTop X] with x hx
    exact hmono self_mem_Ici hx hx)
  exact (hpos X).not_ge this

/-- A positive front of `u_t = D u_xx + k u(1−u)` that tends to `0` at `+∞` has `c² ≥ 4Dk`:
below this speed `U e^{cx/2D}` would oscillate for large `x`. -/
private theorem four_mul_le_sq_speed {k : ℝ} (hD : 0 < D)
    (h : IsFront D (fun u => -(k * u * (1 - u))) c U U') (hpos : ∀ x, 0 < U x)
    (htop : Tendsto U atTop (𝓝 0)) : 4 * D * k ≤ c ^ 2 := by
  by_contra! hc2
  set μ := c / (2 * D) with hμ
  have ec : c = 2 * D * μ := by
    rw [hμ]
    field_simp
  set q := fun x => k * (1 - U x) / D - μ ^ 2 with hq
  set q₀ := (k / D - μ ^ 2) / 2 with hq₀
  have hgap : 0 < k / D - μ ^ 2 := by
    have e : k / D - μ ^ 2 = (4 * D * k - c ^ 2) / (4 * D ^ 2) := by
      rw [ec]
      field_simp
      ring
    rw [e]
    exact div_pos (sub_pos.2 hc2) (by positivity)
  have hqlim : Tendsto q atTop (𝓝 (k * (1 - 0) / D - μ ^ 2)) :=
    (((htop.const_sub 1).const_mul k).div_const D).sub_const _
  rw [sub_zero, mul_one] at hqlim
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hqlim.eventually
    (eventually_ge_nhds (show q₀ < k / D - μ ^ 2 by rw [hq₀]; linarith)))
  have hexp : ∀ x, HasDerivAt (fun x => exp (μ * x)) (exp (μ * x) * μ) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul μ).exp
  refine PhysicsMath.Mathematics.false_of_pos_of_oscillator_le (w := fun x => U x * exp (μ * x))
    (w' := fun x => (U' x + μ * U x) * exp (μ * x)) (q := q) (X := X) (q₀ := q₀)
    (by rw [hq₀]; linarith)
    (fun x _ => ?_) (fun x _ => ?_) (fun x hx => hX x hx.1)
    (fun x _ => mul_pos (hpos x) (exp_pos _))
  · refine ((h.hasDerivAt x).mul (hexp x)).congr_deriv ?_
    ring
  · refine (((h.hasDerivAt_deriv x).add ((h.hasDerivAt x).const_mul μ)).mul
      (hexp x)).congr_deriv ?_
    simp only [hq, Pi.add_apply]
    rw [ec]
    field_simp
    ring

/-- **The smallest speed**: a positive front of `u_t = D u_xx + k u(1−u)` that tends to `0` at `+∞`
has `c ≥ 2√(Dk)`. -/
theorem two_sqrt_le_speed {k : ℝ} (hD : 0 < D) (hk : 0 ≤ k)
    (h : IsFront D (fun u => -(k * u * (1 - u))) c U U') (hpos : ∀ x, 0 < U x)
    (htop : Tendsto U atTop (𝓝 0)) : 2 * √(D * k) ≤ c := by
  have hc := speed_pos_of_kpp hD hk h hpos htop
  refine le_of_pow_le_pow_left₀ two_ne_zero hc.le ?_
  rw [mul_pow, sq_sqrt (mul_nonneg hD.le hk)]
  linarith [four_mul_le_sq_speed hD h hpos htop]

end IsFront

/-! ## Exact fronts -/

/-- The logistic profile `1/(1 + e^{x/w})` of width `w`. -/
noncomputable def logisticProfile (w x : ℝ) : ℝ := (1 + exp (x / w))⁻¹

theorem logisticProfile_pos (w x : ℝ) : 0 < logisticProfile w x :=
  inv_pos.2 (add_pos one_pos (exp_pos _))

theorem hasDerivAt_logisticProfile (w x : ℝ) :
    HasDerivAt (logisticProfile w)
      (-(logisticProfile w x * (1 - logisticProfile w x)) / w) x := by
  have h0 : 1 + exp (x / w) ≠ 0 := (add_pos one_pos (exp_pos _)).ne'
  refine ((((hasDerivAt_id x).div_const w).exp.const_add 1).inv h0).congr_deriv ?_
  simp only [id_eq, logisticProfile]
  field_simp
  ring

theorem tendsto_logisticProfile {w : ℝ} (hw : 0 < w) :
    Tendsto (logisticProfile w) atBot (𝓝 1) ∧ Tendsto (logisticProfile w) atTop (𝓝 0) := by
  constructor
  · have h : Tendsto (fun x => exp (x / w)) atBot (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.atBot_div_const hw)
    have h1 := (h.const_add 1).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rwa [add_zero, inv_one] at h1
  · have h : Tendsto (fun x => exp (x / w)) atTop atTop :=
      tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hw)
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 h)

/-- The double well `V(u) = k (u⁴/4 − (1+a) u³/3 + a u²/2)` with minima at `0` and `1`. -/
noncomputable def bistablePotential (k a u : ℝ) : ℝ :=
  k * (u ^ 4 / 4 - (1 + a) * u ^ 3 / 3 + a * u ^ 2 / 2)

theorem hasDerivAt_bistablePotential (k a u : ℝ) :
    HasDerivAt (bistablePotential k a) (-(k * u * (1 - u) * (u - a))) u := by
  refine ((((hasDerivAt_pow 4 u).div_const 4).sub
    (((hasDerivAt_pow 3 u).const_mul (1 + a)).div_const 3)).add
    (((hasDerivAt_pow 2 u).const_mul a).div_const 2)).const_mul k |>.congr_deriv ?_
  norm_num
  ring

/-- The difference of the free energy densities of the two phases. -/
theorem bistablePotential_zero_sub_one (k a : ℝ) :
    bistablePotential k a 0 - bistablePotential k a 1 = k * (1 - 2 * a) / 12 := by
  unfold bistablePotential
  ring

/-- **The exact front of the double well**: `U = 1/(1 + e^{x√(k/2D)})`, which goes from `1` to `0`,
moves with the speed `√(Dk/2) (1 − 2a)`. -/
theorem isFront_bistable {D k : ℝ} (hD : 0 < D) (hk : 0 < k) (a : ℝ) :
    IsFront D (fun u => -(k * u * (1 - u) * (u - a))) (√(D * k / 2) * (1 - 2 * a))
      (logisticProfile √(2 * D / k))
      (fun x => -(logisticProfile √(2 * D / k) x * (1 - logisticProfile √(2 * D / k) x))
        / √(2 * D / k)) := by
  set w := √(2 * D / k) with hw
  have hw0 : 0 < w := sqrt_pos.2 (div_pos (mul_pos two_pos hD) hk)
  have hD' : D = k * w ^ 2 / 2 := by
    rw [hw, sq_sqrt (div_pos (mul_pos two_pos hD) hk).le]
    field_simp
  have hc : √(D * k / 2) = k * w / 2 := by
    rw [show D * k / 2 = (k * w / 2) ^ 2 by rw [hD']; ring, sqrt_sq (by positivity)]
  refine ⟨hasDerivAt_logisticProfile w, fun x => ?_⟩
  have h := hasDerivAt_logisticProfile w x
  refine ((h.mul (h.const_sub 1)).neg.div_const w).congr_deriv ?_
  rw [hc, hD']
  have := hw0.ne'
  have := hk.ne'
  field_simp
  ring

/-- **A front of the Fisher equation**: `U = (1 + e^{x√(k/6D)})⁻²`, which goes from `1` to `0`,
moves with the speed `(5/√6)√(Dk)`. -/
theorem isFront_kpp {D k : ℝ} (hD : 0 < D) (hk : 0 < k) :
    IsFront D (fun u => -(k * u * (1 - u))) (5 / √6 * √(D * k))
      (fun x => logisticProfile √(6 * D / k) x ^ 2)
      (fun x => -(2 * logisticProfile √(6 * D / k) x ^ 2
        * (1 - logisticProfile √(6 * D / k) x)) / √(6 * D / k)) := by
  set w := √(6 * D / k) with hw
  have hw0 : 0 < w := sqrt_pos.2 (div_pos (mul_pos (by norm_num) hD) hk)
  have hD' : D = k * w ^ 2 / 6 := by
    rw [hw, sq_sqrt (div_pos (mul_pos (by norm_num) hD) hk).le]
    field_simp
  have hc : 5 / √6 * √(D * k) = 5 * k * w / 6 := by
    have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
    have : √(D * k) = k * w / √6 := by
      rw [show D * k = (k * w / √6) ^ 2 by rw [div_pow, h6, hD']; ring,
        sqrt_sq (by positivity)]
    rw [this, div_mul_div_comm, ← sq, h6]
    ring
  have h := hasDerivAt_logisticProfile w
  refine ⟨fun x => ((h x).pow 2).congr_deriv ?_, fun x => ?_⟩
  · push_cast
    ring
  refine (((((h x).pow 2).const_mul 2).mul ((h x).const_sub 1)).neg.div_const w).congr_deriv ?_
  rw [hc, hD']
  have := hw0.ne'
  have := hk.ne'
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.Nucleation
