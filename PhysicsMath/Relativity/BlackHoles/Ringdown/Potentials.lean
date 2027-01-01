module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PhysicsMath.Relativity.BlackHoles.Ringdown.Tortoise

/-!
# The potentials of Regge and Wheeler

A wave of spin `s` and angular momentum `l` around a black hole sees the potential
`V = f (l(l+1)/r² + (1 - s²) r_s/r³)`, `f = 1 - r_s/r`: `s = 0` a scalar field, `s = 1` light,
`s = 2` the odd (axial) perturbations of the metric. For `l ≥ s` it is positive outside the horizon,
vanishes exponentially in the tortoise radius at the horizon and like `l(l+1)/x²` far away, and has
exactly one maximum.

## Physical assumptions
Inputs: the potentials for `s = 1` and `s = 2` come from Maxwell's and the linearized Einstein
equations and are not derived here. For `s = 0` see `WaveEquation.lean`.

## Main definitions
- `reggeWheelerPotential rs s l r`, as a function of the radius
- `ringPotential rs s l x`, as a function of the tortoise radius

## Main results
- `ringPotential_pos`
- `tendsto_ringPotential_horizon`, `tendsto_ringPotential_atTop`
- `exists_max_reggeWheelerPotential`

## References
- T. Regge, J. A. Wheeler, *Stability of a Schwarzschild singularity*, Phys. Rev. 108, 1063 (1957)
-/

@[expose] public section

open Filter Set Real
open scoped Topology

namespace PhysicsMath.Relativity.BlackHoles

variable {rs r x : ℝ} {s l : ℕ}

/-- `V(r) = (1 - r_s/r) (l(l+1)/r² + (1 - s²) r_s/r³)`. -/
noncomputable def reggeWheelerPotential (rs : ℝ) (s l : ℕ) (r : ℝ) : ℝ :=
  (1 - rs / r) * (l * (l + 1) / r ^ 2 + (1 - (s : ℝ) ^ 2) * rs / r ^ 3)

/-- The potential as a function of the tortoise radius, `x ∈ ℝ`. -/
noncomputable def ringPotential (rs : ℝ) (s l : ℕ) (x : ℝ) : ℝ :=
  reggeWheelerPotential rs s l (tortoiseRadius rs x)

theorem ringPotential_tortoise (hrs : 0 < rs) (hr : rs < r) :
    ringPotential rs s l (tortoise rs r) = reggeWheelerPotential rs s l r := by
  rw [ringPotential, tortoiseRadius_tortoise hrs hr]

/-- The numerator `l(l+1) + (1 - s²) u` is positive for `0 < u < 1` and `l ≥ s`. -/
private theorem coefficient_pos (hsl : s ≤ l) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    0 < (l : ℝ) * (l + 1) + (1 - (s : ℝ) ^ 2) * u := by
  have hsl' : (s : ℝ) ≤ l := by exact_mod_cast hsl
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have hL : (s : ℝ) * (s + 1) ≤ l * (l + 1) :=
    mul_le_mul hsl' (add_le_add hsl' le_rfl) (by positivity) (by positivity)
  have h2 : 0 ≤ (s : ℝ) ^ 2 * (1 - u) := mul_nonneg (sq_nonneg _) (sub_nonneg.2 h1.le)
  linear_combination h0 + hL + h2 + hs0

/-- **The potential is positive** outside the horizon for `l ≥ s`. -/
theorem reggeWheelerPotential_pos (hrs : 0 < rs) (hsl : s ≤ l) (hr : rs < r) :
    0 < reggeWheelerPotential rs s l r := by
  have hr0 := hrs.trans hr
  have hu : rs / r < 1 := (div_lt_one hr0).2 hr
  have e : reggeWheelerPotential rs s l r
      = (1 - rs / r) * ((l * (l + 1) + (1 - (s : ℝ) ^ 2) * (rs / r)) / r ^ 2) := by
    rw [reggeWheelerPotential]
    field_simp
  rw [e]
  exact mul_pos (sub_pos.2 hu)
    (div_pos (coefficient_pos hsl (div_pos hrs hr0) hu) (pow_pos hr0 2))

theorem ringPotential_pos (hrs : 0 < rs) (hsl : s ≤ l) (x : ℝ) : 0 < ringPotential rs s l x :=
  reggeWheelerPotential_pos hrs hsl (lt_tortoiseRadius hrs x)

theorem continuous_ringPotential (hrs : 0 < rs) (s l : ℕ) : Continuous (ringPotential rs s l) := by
  have hρ := continuous_tortoiseRadius hrs
  have h0 : ∀ x, tortoiseRadius rs x ≠ 0 := fun x => (tortoiseRadius_pos hrs x).ne'
  exact (continuous_const.sub (continuous_const.div hρ h0)).mul
    ((continuous_const.div (hρ.pow 2) fun x => pow_ne_zero 2 (h0 x)).add
      (continuous_const.div (hρ.pow 3) fun x => pow_ne_zero 3 (h0 x)))

/-- `f e^{-x/r_s} = (r_s/r) e^{-r/r_s}`. -/
theorem lapse_mul_exp_neg (hrs : 0 < rs) (x : ℝ) :
    (1 - rs / tortoiseRadius rs x) * exp (-(x / rs))
      = rs / tortoiseRadius rs x * exp (-(tortoiseRadius rs x / rs)) := by
  set r := tortoiseRadius rs x with hr
  have h := lt_tortoiseRadius hrs x
  rw [← hr] at h
  have h0 := hrs.trans h
  have hy : 0 < r / rs - 1 := sub_pos.2 ((one_lt_div hrs).2 h)
  have hx : x / rs = r / rs + log (r / rs - 1) := by
    conv_lhs => rw [← tortoise_tortoiseRadius hrs x, ← hr, tortoise]
    field_simp
  rw [hx, neg_add, exp_add, exp_neg (log _), exp_log hy]
  have h1 := h0.ne'
  have h2 := hrs.ne'
  have h3 : r - rs ≠ 0 := (sub_pos.2 h).ne'
  field_simp

/-- **Exponential decay at the horizon**: `V e^{-x/r_s} → (l(l+1) + 1 - s²)/(e r_s²)`. -/
theorem tendsto_ringPotential_horizon (hrs : 0 < rs) (s l : ℕ) :
    Tendsto (fun x => ringPotential rs s l x * exp (-(x / rs))) atBot
      (𝓝 (exp (-1) * (l * (l + 1) + 1 - (s : ℝ) ^ 2) / rs ^ 2)) := by
  have hρ := tendsto_tortoiseRadius_atBot hrs
  have h0 := hrs.ne'
  have e : (fun x => ringPotential rs s l x * exp (-(x / rs)))
      = (fun r => rs / r * exp (-(r / rs)) * (l * (l + 1) / r ^ 2 + (1 - (s : ℝ) ^ 2) * rs / r ^ 3))
        ∘ tortoiseRadius rs := by
    funext x
    rw [Function.comp_apply, ← lapse_mul_exp_neg hrs, ringPotential, reggeWheelerPotential]
    ring
  have v : exp (-1) * (l * (l + 1) + 1 - (s : ℝ) ^ 2) / rs ^ 2
      = rs / rs * exp (-(rs / rs)) * (l * (l + 1) / rs ^ 2 + (1 - (s : ℝ) ^ 2) * rs / rs ^ 3) := by
    rw [div_self h0]
    field_simp
    ring
  rw [e, v]
  refine Tendsto.comp ?_ hρ
  have c : ContinuousAt (fun r => rs / r * exp (-(r / rs))
      * (l * (l + 1) / r ^ 2 + (1 - (s : ℝ) ^ 2) * rs / r ^ 3)) rs :=
    ((continuousAt_const.div continuousAt_id h0).mul
      (continuous_exp.continuousAt.comp (continuousAt_id.div_const rs).neg)).mul
        ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 h0)).add
          (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 h0)))
  exact c

private theorem tendsto_tortoise_div (hrs : 0 < rs) :
    Tendsto (fun r => tortoise rs r / r) atTop (𝓝 1) := by
  have h1 : Tendsto (fun y : ℝ => log y / (1 * y + 0)) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hsub : Tendsto (fun r => r / rs - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const hrs)
  have h2 := h1.comp hsub
  have hu : Tendsto (fun r : ℝ => rs / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun r : ℝ => 1 - rs / r) atTop (𝓝 1) := by
    simpa using hu.const_sub 1
  have h4 := (h2.mul h3).const_add 1
  rw [zero_mul, add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop rs] with r hr
  have h0 := (hrs.trans hr).ne'
  have h5 : r - rs ≠ 0 := (sub_pos.2 hr).ne'
  have h6 := hrs.ne'
  rw [Function.comp_apply, tortoise, one_mul, add_zero]
  field_simp

/-- **Far away** `x² V → l(l+1)`. -/
theorem tendsto_ringPotential_atTop (hrs : 0 < rs) (s l : ℕ) :
    Tendsto (fun x => x ^ 2 * ringPotential rs s l x) atTop (𝓝 (l * (l + 1))) := by
  have hρ := tendsto_tortoiseRadius_atTop hrs
  have hu : Tendsto (fun r : ℝ => rs / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := ((tendsto_tortoise_div hrs).pow 2).mul
    ((hu.const_sub 1).mul ((hu.const_mul (1 - (s : ℝ) ^ 2)).const_add ((l : ℝ) * (l + 1))))
  rw [one_pow, sub_zero, one_mul, one_mul, mul_zero, add_zero] at h
  refine (h.comp hρ).congr' (Eventually.of_forall fun x => ?_)
  have h0 := (tortoiseRadius_pos hrs x).ne'
  simp only [Function.comp_apply, tortoise_tortoiseRadius hrs, ringPotential,
    reggeWheelerPotential]
  field_simp

/-! ### The maximum -/

/-- `V'(r) = -(2L r² + 3(1-s²-L) r_s r - 4(1-s²) r_s²)/r⁵`, `L = l(l+1)`. -/
theorem hasDerivAt_reggeWheelerPotential (rs : ℝ) (s l : ℕ) (hr : r ≠ 0) :
    HasDerivAt (reggeWheelerPotential rs s l)
      (-(2 * (l * (l + 1)) * r ^ 2 + 3 * (1 - (s : ℝ) ^ 2 - l * (l + 1)) * rs * r
        - 4 * (1 - (s : ℝ) ^ 2) * rs ^ 2) / r ^ 5) r := by
  have h1 := ((hasDerivAt_const r rs).fun_div (hasDerivAt_id' r) hr).const_sub 1
  have h2 := (hasDerivAt_const r ((l : ℝ) * (l + 1))).fun_div (hasDerivAt_pow 2 r)
    (pow_ne_zero 2 hr)
  have h3 := (hasDerivAt_const r ((1 - (s : ℝ) ^ 2) * rs)).fun_div (hasDerivAt_pow 3 r)
    (pow_ne_zero 3 hr)
  refine (h1.fun_mul (h2.fun_add h3)).congr_deriv ?_
  push_cast
  field_simp
  ring

/-- A quadratic `a u² + b u + c` that is nonnegative at `0` and negative at `1` changes sign once
on `(0, 1)`. -/
private theorem exists_sign_change {a b c : ℝ} (hc : 0 ≤ c) (h1 : a + b + c < 0)
    (h0 : 0 < c ∨ 0 < b) :
    ∃ u₀ ∈ Ioo (0 : ℝ) 1, (∀ u ∈ Ioo 0 u₀, 0 < a * u ^ 2 + b * u + c)
      ∧ ∀ u ∈ Ioo u₀ 1, a * u ^ 2 + b * u + c < 0 := by
  set q : ℝ → ℝ := fun u => a * u ^ 2 + b * u + c with hq
  have hqc : Continuous q := by fun_prop
  -- a point near `0` where `q` is positive
  obtain ⟨e, he0, he1, hqe⟩ : ∃ e, 0 < e ∧ e < 1 ∧ 0 < q e := by
    rcases hc.lt_or_eq with h | h
    · have : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < q u := by
        refine nhdsWithin_le_nhds ((hqc.tendsto 0).eventually_const_lt ?_)
        simpa [hq] using h
      obtain ⟨u, hu, hu'⟩ := (this.and (Ioo_mem_nhdsGT zero_lt_one)).exists
      exact ⟨u, hu'.1, hu'.2, hu⟩
    · have hb := h0.resolve_left (by rw [← h]; exact lt_irrefl 0)
      have : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < a * u + b := by
        refine nhdsWithin_le_nhds (((continuous_const.mul continuous_id).add
          continuous_const).tendsto 0 |>.eventually_const_lt ?_)
        simpa using hb
      obtain ⟨u, hu, hu'⟩ := (this.and (Ioo_mem_nhdsGT zero_lt_one)).exists
      refine ⟨u, hu'.1, hu'.2, ?_⟩
      have := mul_pos hu'.1 hu
      simp only [hq, ← h]
      linear_combination this
  have hq1 : q 1 < 0 := by simpa [hq] using h1
  obtain ⟨u₀, hu₀, e0⟩ := intermediate_value_Ioo' he1.le hqc.continuousOn ⟨hq1, hqe⟩
  have hu0 : 0 < u₀ := he0.trans hu₀.1
  have e0' : a * u₀ ^ 2 + b * u₀ + c = 0 := e0
  -- `q u = (u - u₀) (a (u + u₀) + b)`, and the second factor is negative on `(0, 1)`
  have fac : ∀ u, q u = (u - u₀) * (a * (u + u₀) + b) := fun u => by
    simp only [hq]
    linear_combination e0'
  have m1 : a * (1 + u₀) + b < 0 := by
    have := fac 1
    rw [this] at hq1
    exact neg_of_mul_neg_right hq1 (sub_nonneg.2 hu₀.2.le)
  have m0 : a * u₀ + b ≤ 0 := by
    have : u₀ * (a * u₀ + b) ≤ 0 := by linear_combination hc + e0'
    exact nonpos_of_mul_nonpos_right this hu0
  have neg : ∀ u ∈ Ioo (0 : ℝ) 1, a * (u + u₀) + b < 0 := by
    intro u hu
    have h := add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hu.2.le) m0)
      (mul_neg_of_pos_of_neg hu.1 m1)
    linear_combination h
  refine ⟨u₀, ⟨hu0, hu₀.2⟩, fun u hu => ?_, fun u hu => ?_⟩
  · change 0 < q u
    rw [fac]
    exact mul_pos_of_neg_of_neg (sub_neg.2 hu.2) (neg u ⟨hu.1, hu.2.trans hu₀.2⟩)
  · change q u < 0
    rw [fac]
    exact mul_neg_of_pos_of_neg (sub_pos.2 hu.1) (neg u ⟨hu0.trans hu.1, hu.2⟩)

/-- **Exactly one maximum**: for `l ≥ s` the potential increases from the horizon up to a radius
`r₀` and decreases beyond it. -/
theorem exists_max_reggeWheelerPotential (hrs : 0 < rs) (hsl : s ≤ l) :
    ∃ r₀, rs < r₀ ∧ StrictMonoOn (reggeWheelerPotential rs s l) (Ioc rs r₀)
      ∧ StrictAntiOn (reggeWheelerPotential rs s l) (Ici r₀) := by
  set L : ℝ := l * (l + 1) with hL
  set β : ℝ := 1 - (s : ℝ) ^ 2 with hβ
  have hLβ : 0 < L + β * 1 := by
    have hsl' : (s : ℝ) ≤ l := by exact_mod_cast hsl
    have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
    have : (s : ℝ) * (s + 1) ≤ L :=
      mul_le_mul hsl' (add_le_add hsl' le_rfl) (by positivity) (by positivity)
    linear_combination this + hs0
  have h0 : 0 < 2 * L ∨ 0 < 3 * (β - L) := by
    rcases eq_or_ne l 0 with h | h
    · have hs : s = 0 := Nat.le_zero.1 (h ▸ hsl)
      right
      simp [hβ, hL, hs, h]
    · left
      have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero h
      positivity
  obtain ⟨u₀, hu₀, pos, neg⟩ := exists_sign_change (a := -4 * β) (b := 3 * (β - L)) (c := 2 * L)
    (by positivity) (by linear_combination hLβ) h0
  set r₀ := rs / u₀ with hr₀
  have hrr : rs < r₀ := (lt_div_iff₀ hu₀.1).2 (by
    have := mul_lt_mul_of_pos_left hu₀.2 hrs
    rwa [mul_one] at this)
  have hd : ∀ r, rs ≤ r → HasDerivAt (reggeWheelerPotential rs s l)
      (-((-4 * β) * (rs / r) ^ 2 + 3 * (β - L) * (rs / r) + 2 * L) / r ^ 3) r := by
    intro r hr
    have h0 := (hrs.trans_le hr).ne'
    refine (hasDerivAt_reggeWheelerPotential rs s l h0).congr_deriv ?_
    rw [← hL, ← hβ]
    field_simp
    ring
  have hc : ∀ t : Set ℝ, t ⊆ Ici rs → ContinuousOn (reggeWheelerPotential rs s l) t :=
    fun t ht r hr => (hd r (ht hr)).continuousAt.continuousWithinAt
  have sign : ∀ r, rs < r → 0 < rs / r ∧ rs / r < 1 := fun r hr =>
    ⟨div_pos hrs (hrs.trans hr), (div_lt_one (hrs.trans hr)).2 hr⟩
  -- `u = r_s/r` runs the other way
  refine ⟨r₀, hrr, ?_, ?_⟩
  · refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc _ _) (hc _ fun r hr => hr.1.le)
      (fun r hr => (hd r (interior_subset hr).1.le).hasDerivWithinAt) fun r hr => ?_
    rw [interior_Ioc] at hr
    have hr0 := hrs.trans hr.1
    have hu : u₀ < rs / r := (lt_div_iff₀ hr0).2 (by
      have := (lt_div_iff₀ hu₀.1).1 hr.2
      linear_combination this)
    have := neg _ ⟨hu, (sign r hr.1).2⟩
    exact div_pos (neg_pos.2 this) (pow_pos hr0 3)
  · refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _) (hc _ fun r hr => hrr.le.trans hr)
      (fun r hr => (hd r (hrr.le.trans (interior_subset hr))).hasDerivWithinAt) fun r hr => ?_
    rw [interior_Ici, mem_Ioi] at hr
    have hr1 := hrr.trans hr
    have hr0 := hrs.trans hr1
    have hu : rs / r < u₀ := (div_lt_iff₀ hr0).2 (by
      have := (div_lt_iff₀ hu₀.1).1 hr
      linear_combination this)
    have := pos _ ⟨(sign r hr1).1, hu⟩
    exact div_neg_of_neg_of_pos (neg_neg_of_pos this) (pow_pos hr0 3)

end PhysicsMath.Relativity.BlackHoles
