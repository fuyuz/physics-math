module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PhysicsMath.Relativity.Cosmology.HubbleRate

/-!
# The flatness problem

For `Λ = 0` the density parameter `Ω = κ ε/(3 H²)` satisfies `Ω - 1 = k/a'²`. Hence `|Ω - 1|` does
not decrease while the expansion decelerates and does not increase while it accelerates. For one
fluid `p = w ε`, `(1/Ω - 1) a^(-(1+3w))` is constant, so `Ω = 1` is unstable for `w > -1/3`
(`|1/Ω - 1|` grows with the scale factor) and attracting for `w < -1/3` (`Ω → 1` as `a → ∞`).
This is why a universe with `Ω` near `1` today needs `Ω` extremely near `1` at early times, unless
there was a phase of accelerated expansion (inflation).

Over `N` e-folds of exponential expansion `a ∝ e^(H x⁰)`, `|Ω - 1|` decreases by the factor
`e^(-2N)`. For `k ≠ 0` this scale factor does not belong to one fluid with constant `w`; the
statement is about any solution of the Friedmann equations whose scale factor is exponential on an
interval.

## Physical assumptions
- Einstein's equation, through `FriedmannEquations` (`Cosmology/Friedmann.lean`).

## Inputs
The symmetric form of the metric and the matter.

## Main definitions
- `densityParameter`

## Main results
- `FriedmannEquations.densityParameter_sub_one`: `Ω - 1 = k/a'²`
- `monotoneOn_abs_densityParameter_sub_one`, `antitoneOn_abs_densityParameter_sub_one`
- `inv_densityParameter_sub_one_mul_rpow_eq`
- `abs_inv_densityParameter_sub_one_lt`, `abs_inv_densityParameter_sub_one_gt`
- `tendsto_densityParameter_one`
- `densityParameter_sub_one_of_exponential`

## References
- A. H. Guth, *Inflationary universe: A possible solution to the horizon and flatness problems*,
  Phys. Rev. D 23, 347 (1981)
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace PhysicsMath.Relativity.Cosmology

variable {a : ScaleFactor} {k κ w t t₀ t₁ t₂ : ℝ} {ε p : ℝ → ℝ} {s : Set ℝ}

/-- The **density parameter** `Ω = κ ε/(3 H²)`: the energy density divided by the critical density
`3 H²/κ`, at which a universe without cosmological constant is flat. -/
noncomputable def densityParameter (a : ScaleFactor) (κ : ℝ) (ε : ℝ → ℝ) (t : ℝ) : ℝ :=
  κ * ε t / (3 * hubbleRate a t ^ 2)

/-- `Ω - 1 = k/a'²` for `Λ = 0`, where `a' ≠ 0`. -/
theorem FriedmannEquations.densityParameter_sub_one (h : FriedmannEquations a k 0 κ ε p t)
    (ht : t ∈ a.times) (ha' : deriv a.toFun t ≠ 0) :
    densityParameter a κ ε t - 1 = k / deriv a.toFun t ^ 2 := by
  have ha := a.ne_zero ht
  rw [densityParameter, ← h.first, hubbleRate]
  field_simp
  ring

/-- A solution has the critical density, `Ω = 1`, exactly if it is flat. -/
theorem FriedmannEquations.densityParameter_eq_one_iff (h : FriedmannEquations a k 0 κ ε p t)
    (ht : t ∈ a.times) (ha' : deriv a.toFun t ≠ 0) : densityParameter a κ ε t = 1 ↔ k = 0 := by
  rw [← sub_eq_zero, h.densityParameter_sub_one ht ha', div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 ha')]

/-! ### Decelerating and accelerating expansion -/

private theorem antitoneOn_or_monotoneOn_deriv (hs : Convex ℝ s) (hsa : s ⊆ a.times) :
    ((∀ t ∈ s, deriv (deriv a.toFun) t ≤ 0) → AntitoneOn (deriv a.toFun) s) ∧
      ((∀ t ∈ s, 0 ≤ deriv (deriv a.toFun) t) → MonotoneOn (deriv a.toFun) s) := by
  have hc : ContinuousOn (deriv a.toFun) s := a.contDiffOn_deriv.continuousOn.mono hsa
  have hd : ∀ t ∈ interior s,
      HasDerivWithinAt (deriv a.toFun) (deriv (deriv a.toFun) t) (interior s) t := fun t ht =>
    (a.hasDerivAt_deriv (hsa (interior_subset ht))).hasDerivWithinAt
  exact ⟨fun h => antitoneOn_of_hasDerivWithinAt_nonpos hs hc hd
      fun t ht => h t (interior_subset ht),
    fun h => monotoneOn_of_hasDerivWithinAt_nonneg hs hc hd fun t ht => h t (interior_subset ht)⟩

private theorem abs_densityParameter_sub_one_eq (hF : FriedmannEquations a k 0 κ ε p t)
    (ht : t ∈ a.times) (ha' : 0 < deriv a.toFun t) :
    |densityParameter a κ ε t - 1| = |k| / deriv a.toFun t ^ 2 := by
  rw [hF.densityParameter_sub_one ht ha'.ne', abs_div, abs_of_nonneg (sq_nonneg (deriv a.toFun t))]

/-- **`|Ω - 1|` does not decrease in a decelerating universe**: expansion with `ε + 3 p ≥ 0`. -/
theorem monotoneOn_abs_densityParameter_sub_one (hs : Convex ℝ s) (hsa : s ⊆ a.times)
    (hF : ∀ t ∈ s, FriedmannEquations a k 0 κ ε p t) (hκ : 0 ≤ κ)
    (hmatter : ∀ t ∈ s, 0 ≤ ε t + 3 * p t) (ha' : ∀ t ∈ s, 0 < deriv a.toFun t) :
    MonotoneOn (fun t => |densityParameter a κ ε t - 1|) s := by
  have hanti := (antitoneOn_or_monotoneOn_deriv hs hsa).1 fun t ht => by
    have h := (hF t ht).acceleration
    rw [div_eq_iff (a.ne_zero (hsa ht))] at h
    rw [h]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (a.pos t (hsa ht)).le
    linarith [mul_nonneg hκ (hmatter t ht)]
  intro x hx y hy hxy
  simp only
  rw [abs_densityParameter_sub_one_eq (hF x hx) (hsa hx) (ha' x hx),
    abs_densityParameter_sub_one_eq (hF y hy) (hsa hy) (ha' y hy)]
  exact div_le_div_of_nonneg_left (abs_nonneg k) (pow_pos (ha' y hy) 2)
    (pow_le_pow_left₀ (ha' y hy).le (hanti hx hy hxy) 2)

/-- **`|Ω - 1|` does not increase in an accelerating universe**: expansion with `ε + 3 p ≤ 0`. -/
theorem antitoneOn_abs_densityParameter_sub_one (hs : Convex ℝ s) (hsa : s ⊆ a.times)
    (hF : ∀ t ∈ s, FriedmannEquations a k 0 κ ε p t) (hκ : 0 ≤ κ)
    (hmatter : ∀ t ∈ s, ε t + 3 * p t ≤ 0) (ha' : ∀ t ∈ s, 0 < deriv a.toFun t) :
    AntitoneOn (fun t => |densityParameter a κ ε t - 1|) s := by
  have hmono := (antitoneOn_or_monotoneOn_deriv hs hsa).2 fun t ht => by
    have h := (hF t ht).acceleration
    rw [div_eq_iff (a.ne_zero (hsa ht))] at h
    rw [h]
    refine mul_nonneg ?_ (a.pos t (hsa ht)).le
    linarith [mul_nonpos_of_nonneg_of_nonpos hκ (hmatter t ht)]
  intro x hx y hy hxy
  simp only
  rw [abs_densityParameter_sub_one_eq (hF x hx) (hsa hx) (ha' x hx),
    abs_densityParameter_sub_one_eq (hF y hy) (hsa hy) (ha' y hy)]
  exact div_le_div_of_nonneg_left (abs_nonneg k) (pow_pos (ha' x hx) 2)
    (pow_le_pow_left₀ (ha' x hx).le (hmono hx hy hxy) 2)

/-! ### One fluid -/

/-- `1/Ω - 1 = -3 k/(κ ε a²)` for `Λ = 0`, where `κ ε ≠ 0`. -/
theorem FriedmannEquations.inv_densityParameter_sub_one (h : FriedmannEquations a k 0 κ ε p t)
    (ht : t ∈ a.times) (hκ : κ ≠ 0) (hε : ε t ≠ 0) :
    (densityParameter a κ ε t)⁻¹ - 1 = -(3 * k) / (κ * ε t * a.toFun t ^ 2) := by
  have ha := a.ne_zero ht
  have h1 : κ * ε t * a.toFun t ^ 2 = 3 * (deriv a.toFun t ^ 2 + k) := by
    rw [← h.first]
    field_simp
    ring
  have h2 : κ * ε t * a.toFun t ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hκ hε) (pow_ne_zero 2 ha)
  rw [densityParameter, inv_div, hubbleRate, eq_div_iff h2]
  field_simp
  linear_combination -h1

private theorem inv_densityParameter_sub_one_eq_mul_rpow
    (hF : ∀ t ∈ a.times, FriedmannEquations a k 0 κ ε (fun t => w * ε t) t) (hκ : κ ≠ 0)
    (hs : IsOpen s) (hs' : IsPreconnected s) (hsa : s ⊆ a.times) (h₀ : t₀ ∈ s) (hε : ε t₀ ≠ 0)
    (ht : t ∈ s) :
    ε t ≠ 0 ∧ (densityParameter a κ ε t)⁻¹ - 1
      = -(3 * k) / (κ * (ε t₀ * a.toFun t₀ ^ (3 * (1 + w)))) * a.toFun t ^ (1 + 3 * w) := by
  have hC := mul_rpow_eq_of_equationOfState (ε := ε) (w := w) hs hs' hsa
    (fun t ht => hasDerivAt_energyDensity hF hκ (hsa ht)) ht h₀
  have ha := a.pos t (hsa ht)
  have h0 : ε t₀ * a.toFun t₀ ^ (3 * (1 + w)) ≠ 0 :=
    mul_ne_zero hε (rpow_pos_of_pos (a.pos t₀ (hsa h₀)) _).ne'
  have hεt : ε t ≠ 0 := fun h => h0 (by rw [← hC, h, zero_mul])
  refine ⟨hεt, ?_⟩
  have e : a.toFun t ^ (3 * (1 + w)) = a.toFun t ^ (1 + 3 * w) * a.toFun t ^ 2 := by
    rw [← rpow_natCast (a.toFun t) 2, ← rpow_add ha]
    congr 1
    push_cast
    ring
  rw [(hF t (hsa ht)).inv_densityParameter_sub_one (hsa ht) hκ hεt, ← hC, e]
  have h1 := (rpow_pos_of_pos ha (1 + 3 * w)).ne'
  have h2 := ha.ne'
  field_simp

/-- **For one fluid `(1/Ω - 1) a^(-(1+3w))` is constant**. -/
theorem inv_densityParameter_sub_one_mul_rpow_eq
    (hF : ∀ t ∈ a.times, FriedmannEquations a k 0 κ ε (fun t => w * ε t) t) (hκ : κ ≠ 0)
    (hs : IsOpen s) (hs' : IsPreconnected s) (hsa : s ⊆ a.times) (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s)
    (hε : ε t₁ ≠ 0) :
    ((densityParameter a κ ε t₁)⁻¹ - 1) * a.toFun t₁ ^ (-(1 + 3 * w))
      = ((densityParameter a κ ε t₂)⁻¹ - 1) * a.toFun t₂ ^ (-(1 + 3 * w)) := by
  have key : ∀ t ∈ s, ((densityParameter a κ ε t)⁻¹ - 1) * a.toFun t ^ (-(1 + 3 * w))
      = -(3 * k) / (κ * (ε t₁ * a.toFun t₁ ^ (3 * (1 + w)))) := fun t ht => by
    have ha := a.pos t (hsa ht)
    rw [(inv_densityParameter_sub_one_eq_mul_rpow hF hκ hs hs' hsa h₁ hε ht).2,
      rpow_neg ha.le, mul_assoc, mul_inv_cancel₀ (rpow_pos_of_pos ha _).ne', mul_one]
  rw [key t₁ h₁, key t₂ h₂]

/-- **`Ω = 1` is unstable for `w > -1/3`**: in a curved universe `|1/Ω - 1|` is strictly larger when
the scale factor is larger. -/
theorem abs_inv_densityParameter_sub_one_lt
    (hF : ∀ t ∈ a.times, FriedmannEquations a k 0 κ ε (fun t => w * ε t) t) (hκ : κ ≠ 0)
    (hs : IsOpen s) (hs' : IsPreconnected s) (hsa : s ⊆ a.times) (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s)
    (hε : ε t₁ ≠ 0) (hk : k ≠ 0) (hw : -(1 / 3) < w) (ha : a.toFun t₁ < a.toFun t₂) :
    |(densityParameter a κ ε t₁)⁻¹ - 1| < |(densityParameter a κ ε t₂)⁻¹ - 1| := by
  rw [(inv_densityParameter_sub_one_eq_mul_rpow hF hκ hs hs' hsa h₁ hε h₁).2,
    (inv_densityParameter_sub_one_eq_mul_rpow hF hκ hs hs' hsa h₁ hε h₂).2, abs_mul, abs_mul,
    abs_of_pos (rpow_pos_of_pos (a.pos _ (hsa h₁)) _),
    abs_of_pos (rpow_pos_of_pos (a.pos _ (hsa h₂)) _)]
  refine mul_lt_mul_of_pos_left (rpow_lt_rpow (a.pos _ (hsa h₁)).le ha (by linarith))
    (abs_pos.2 ?_)
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero three_ne_zero hk))
    (mul_ne_zero hκ (mul_ne_zero hε (rpow_pos_of_pos (a.pos _ (hsa h₁)) _).ne'))

/-- **For `w < -1/3` the deviation decreases**: `|1/Ω - 1|` is strictly smaller when the scale
factor is larger. -/
theorem abs_inv_densityParameter_sub_one_gt
    (hF : ∀ t ∈ a.times, FriedmannEquations a k 0 κ ε (fun t => w * ε t) t) (hκ : κ ≠ 0)
    (hs : IsOpen s) (hs' : IsPreconnected s) (hsa : s ⊆ a.times) (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s)
    (hε : ε t₁ ≠ 0) (hk : k ≠ 0) (hw : w < -(1 / 3)) (ha : a.toFun t₁ < a.toFun t₂) :
    |(densityParameter a κ ε t₂)⁻¹ - 1| < |(densityParameter a κ ε t₁)⁻¹ - 1| := by
  rw [(inv_densityParameter_sub_one_eq_mul_rpow hF hκ hs hs' hsa h₁ hε h₁).2,
    (inv_densityParameter_sub_one_eq_mul_rpow hF hκ hs hs' hsa h₁ hε h₂).2, abs_mul, abs_mul,
    abs_of_pos (rpow_pos_of_pos (a.pos _ (hsa h₁)) _),
    abs_of_pos (rpow_pos_of_pos (a.pos _ (hsa h₂)) _)]
  refine mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg (a.pos _ (hsa h₁)) ha (by linarith))
    (abs_pos.2 ?_)
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero three_ne_zero hk))
    (mul_ne_zero hκ (mul_ne_zero hε (rpow_pos_of_pos (a.pos _ (hsa h₁)) _).ne'))

/-- **`Ω = 1` is attracting for `w < -1/3`**: `Ω → 1` along any times at which `a → ∞`. -/
theorem tendsto_densityParameter_one
    (hF : ∀ t ∈ a.times, FriedmannEquations a k 0 κ ε (fun t => w * ε t) t) (hκ : κ ≠ 0)
    (hs : IsOpen s) (hs' : IsPreconnected s) (hsa : s ⊆ a.times) (h₀ : t₀ ∈ s) (hε : ε t₀ ≠ 0)
    (hw : w < -(1 / 3)) {l : Filter ℝ} (hl : ∀ᶠ t in l, t ∈ s) (ha : Tendsto a.toFun l atTop) :
    Tendsto (densityParameter a κ ε) l (𝓝 1) := by
  set C := -(3 * k) / (κ * (ε t₀ * a.toFun t₀ ^ (3 * (1 + w)))) with hC
  have h1 : Tendsto (fun t => C * a.toFun t ^ (1 + 3 * w) + 1) l (𝓝 1) := by
    have h := (tendsto_rpow_neg_atTop (y := -(1 + 3 * w)) (by linarith)).comp ha
    simp only [neg_neg] at h
    simpa using (h.const_mul C).add_const 1
  have h2 := h1.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr' (hl.mono fun t ht => ?_)
  rw [← (inv_densityParameter_sub_one_eq_mul_rpow hF hκ hs hs' hsa h₀ hε ht).2, sub_add_cancel,
    inv_inv]

/-! ### Exponential expansion -/

/-- **`N` e-folds of exponential expansion reduce `|Ω - 1|` by `e^(-2N)`**: for a solution with
`a = A e^(H x⁰)`, `H ≠ 0`, on an open set, between two times of that set, `N = H (t₂ - t₁)`. -/
theorem densityParameter_sub_one_of_exponential {A H : ℝ}
    (h₁F : FriedmannEquations a k 0 κ ε p t₁) (h₂F : FriedmannEquations a k 0 κ ε p t₂)
    (hs : IsOpen s) (hsa : s ⊆ a.times) (hexp : EqOn a.toFun (fun t => A * exp (H * t)) s)
    (hH : H ≠ 0) (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    densityParameter a κ ε t₂ - 1
      = exp (-(2 * (H * (t₂ - t₁)))) * (densityParameter a κ ε t₁ - 1) := by
  have hd : ∀ t ∈ s, deriv a.toFun t = H * a.toFun t := fun t ht => by
    have h : HasDerivAt (fun t => A * exp (H * t)) (A * (exp (H * t) * H)) t := by
      have h' := (hasDerivAt_id t).const_mul H
      simp only [id_eq, mul_one] at h'
      exact h'.exp.const_mul A
    rw [(h.congr_of_eventuallyEq (hexp.eventuallyEq_of_mem (hs.mem_nhds ht))).deriv, hexp ht]
    ring
  have hne : ∀ t ∈ s, deriv a.toFun t ≠ 0 := fun t ht => by
    rw [hd t ht]
    exact mul_ne_zero hH (a.ne_zero (hsa ht))
  have e : a.toFun t₂ = a.toFun t₁ * exp (H * (t₂ - t₁)) := by
    rw [hexp h₁, hexp h₂]
    simp only
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  have e2 : exp (-(2 * (H * (t₂ - t₁)))) = (exp (H * (t₂ - t₁)) ^ 2)⁻¹ := by
    rw [exp_neg, sq, ← exp_add, two_mul]
  rw [h₁F.densityParameter_sub_one (hsa h₁) (hne t₁ h₁),
    h₂F.densityParameter_sub_one (hsa h₂) (hne t₂ h₂), hd t₁ h₁, hd t₂ h₂, e, e2]
  ring

end PhysicsMath.Relativity.Cosmology
