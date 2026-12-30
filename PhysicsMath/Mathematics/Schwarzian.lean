module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Schwarzian derivative

`S(p) = p'''/p' - (3/2) (p''/p')²`.

## Main results
- `tendsto_deriv_mul_div_sq_sub`: it is six times the finite part of the separated points,
  `p'(x + h/2) p'(x - h/2)/(p(x + h/2) - p(x - h/2))² - 1/h² → S(p)(x)/6`
- `schwarzian_eq_zero_iff`: on an interval where `p' > 0`, `S(p) = 0` exactly for the Möbius maps
-/

@[expose] public section

open Filter Set Asymptotics
open scoped Topology Nat

namespace PhysicsMath.Mathematics

/-- The **Schwarzian derivative** `p'''/p' - (3/2) (p''/p')²`. -/
noncomputable def schwarzian (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 3 p x / deriv p x - 3 / 2 * (iteratedDeriv 2 p x / deriv p x) ^ 2

variable {p : ℝ → ℝ} {x : ℝ}

/-- Taylor's theorem of the second order along `t ↦ x + c t`. -/
private theorem tendsto_taylor_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x c : ℝ) :
    Tendsto (fun t => (f (x + c * t) - f x - deriv f x * (c * t)) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv 2 f x * c ^ 2 / 2)) := by
  have h := (taylor_isLittleO_univ (x₀ := x) (n := 2) (f := f) (by exact_mod_cast hf))
  have hc : Tendsto (fun t => x + c * t) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + c * t := by fun_prop
    simpa using this.tendsto 0
  have h2 : (fun t => f (x + c * t) - f x - deriv f x * (c * t)
      - iteratedDeriv 2 f x * (c * t) ^ 2 / 2) =o[𝓝 0] fun t => t ^ 2 := by
    refine ((h.comp_tendsto hc).trans_isBigO ?_).congr_left fun t => ?_
    · refine IsBigO.of_bound (c ^ 2) (Eventually.of_forall fun t => ?_)
      simp [mul_pow]
    · simp only [Function.comp_apply, taylor_within_apply, Finset.sum_range_succ,
        Finset.sum_range_zero, iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_one,
        add_sub_cancel_left, smul_eq_mul, Nat.factorial]
      push_cast
      ring
  have h3 := (h2.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).tendsto_div_nhds_zero.add_const
    (iteratedDeriv 2 f x * c ^ 2 / 2)
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  field_simp
  ring

/-- The symmetric difference to the third order. -/
private theorem tendsto_symmetric_difference (hp : ContDiff ℝ 3 p) (x : ℝ) :
    Tendsto (fun h => (p (x + h / 2) - p (x - h / 2) - deriv p x * h) / h ^ 3) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv 3 p x / 24)) := by
  have h := (taylor_isLittleO_univ (x₀ := x) (n := 3) (f := p) (by exact_mod_cast hp))
  set r : ℝ → ℝ := fun y => p y - (p x + deriv p x * (y - x)
    + iteratedDeriv 2 p x * (y - x) ^ 2 / 2 + iteratedDeriv 3 p x * (y - x) ^ 3 / 6) with hr
  have h1 : r =o[𝓝 x] fun y => (y - x) ^ 3 := by
    refine h.congr_left fun y => ?_
    simp only [hr, taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul, Nat.factorial]
    push_cast
    ring
  have h2 : ∀ c : ℝ, Tendsto (fun t => r (x + c * t) / t ^ 3) (𝓝[≠] 0) (𝓝 0) := by
    intro c
    have hc : Tendsto (fun t => x + c * t) (𝓝 0) (𝓝 x) := by
      have : Continuous fun t : ℝ => x + c * t := by fun_prop
      simpa using this.tendsto 0
    have h3 : (fun t => r (x + c * t)) =o[𝓝 0] fun t => t ^ 3 := by
      refine (h1.comp_tendsto hc).trans_isBigO (IsBigO.of_bound (|c| ^ 3)
        (Eventually.of_forall fun t => ?_))
      simp [mul_pow]
    exact (h3.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
  have h4 := ((h2 (1 / 2)).sub (h2 (-(1 / 2)))).add_const (iteratedDeriv 3 p x / 24)
  rw [sub_zero, zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  have e1 : x + 1 / 2 * t = x + t / 2 := by ring
  have e2 : x + -(1 / 2) * t = x - t / 2 := by ring
  simp only [hr, e1, e2, add_sub_cancel_left, sub_sub_cancel_left]
  field_simp
  ring

/-- **The separation of points**: `p'(x + h/2) p'(x - h/2)/(p(x + h/2) - p(x - h/2))² - 1/h²`
tends to `S(p)(x)/6`. -/
theorem tendsto_deriv_mul_div_sq_sub (hp : ContDiff ℝ 3 p) (hx : deriv p x ≠ 0) :
    Tendsto (fun h => deriv p (x + h / 2) * deriv p (x - h / 2)
        / (p (x + h / 2) - p (x - h / 2)) ^ 2 - 1 / h ^ 2) (𝓝[≠] 0)
      (𝓝 (schwarzian p x / 6)) := by
  have hp' : ContDiff ℝ 2 (deriv p) := by
    have : ContDiff ℝ (2 + 1) p := by exact_mod_cast hp
    exact this.deriv'
  set a := deriv p x with ha
  set b := iteratedDeriv 2 p x with hb
  set c := iteratedDeriv 3 p x with hc
  have eb : deriv (deriv p) x = b := by
    rw [hb, iteratedDeriv_succ, iteratedDeriv_one]
  have ec : iteratedDeriv 2 (deriv p) x = c := by
    rw [hc, iteratedDeriv_succ' (n := 2)]
  set δ : ℝ → ℝ → ℝ := fun s h => deriv p (x + s * h) - a with hδ
  have h2 : ∀ s : ℝ, Tendsto (fun h => (δ s h - b * (s * h)) / h ^ 2) (𝓝[≠] 0)
      (𝓝 (c * s ^ 2 / 2)) := by
    intro s
    have := tendsto_taylor_two hp' x s
    rwa [eb, ec, ← ha] at this
  have h1 : ∀ s : ℝ, Tendsto (fun h => δ s h / h) (𝓝[≠] 0) (𝓝 (b * s)) := by
    intro s
    have hh : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have := ((h2 s).mul hh).add_const (b * s)
    rw [mul_zero, zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (h0 : h ≠ 0)
    field_simp
    ring
  set Q : ℝ → ℝ := fun h => (p (x + h / 2) - p (x - h / 2)) / h with hQ
  have hQ2 : Tendsto (fun h => (Q h - a) / h ^ 2) (𝓝[≠] 0) (𝓝 (c / 24)) := by
    refine (tendsto_symmetric_difference hp x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (h0 : h ≠ 0)
    simp only [hQ, ← ha]
    field_simp
  have hQ1 : Tendsto Q (𝓝[≠] 0) (𝓝 a) := by
    have hh : Tendsto (fun h : ℝ => h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have := (hQ2.mul hh).add_const a
    rw [mul_zero, zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (h0 : h ≠ 0)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h0), sub_add_cancel]
  -- the product of the two derivatives
  have hP : Tendsto (fun h => (deriv p (x + h / 2) * deriv p (x - h / 2) - a ^ 2) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (a * c / 4 - b ^ 2 / 4)) := by
    have := (((h2 (1 / 2)).add (h2 (-(1 / 2)))).const_mul a).add
      ((h1 (1 / 2)).mul (h1 (-(1 / 2))))
    have e : a * (c * (1 / 2) ^ 2 / 2 + c * (-(1 / 2)) ^ 2 / 2) + b * (1 / 2) * (b * -(1 / 2))
        = a * c / 4 - b ^ 2 / 4 := by ring
    rw [e] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (h0 : h ≠ 0)
    have e1 : x + 1 / 2 * h = x + h / 2 := by ring
    have e2 : x + -(1 / 2) * h = x - h / 2 := by ring
    simp only [hδ, e1, e2]
    field_simp
    ring
  have h := (hP.sub (hQ2.mul (hQ1.add_const a))).div (hQ1.pow 2) (pow_ne_zero 2 hx)
  have e : (a * c / 4 - b ^ 2 / 4 - c / 24 * (a + a)) / a ^ 2 = schwarzian p x / 6 := by
    rw [schwarzian, ← ha, ← hb, ← hc]
    field_simp
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hQ1.eventually_ne hx] with h (h0 : h ≠ 0) hQ0
  have hD : p (x + h / 2) - p (x - h / 2) = Q h * h := (div_mul_cancel₀ _ h0).symm
  simp only [Pi.div_apply, hD]
  field_simp
  ring

/-- The derivatives of a Möbius map. -/
private theorem hasDerivAt_const_div_pow (K c d : ℝ) (n : ℕ) {x : ℝ} (hx : c * x + d ≠ 0) :
    HasDerivAt (fun x => K / (c * x + d) ^ n) (-(n * c * K) / (c * x + d) ^ (n + 1)) x := by
  have h := (((hasDerivAt_id x).const_mul c).add_const d).fun_pow n
  refine ((hasDerivAt_const x K).fun_div h (pow_ne_zero n hx)).congr_deriv ?_
  rcases n with - | n
  · simp
  simp only [id_eq, add_tsub_cancel_right]
  push_cast
  field_simp
  ring

private theorem iteratedDeriv_two_eq (p : ℝ → ℝ) : iteratedDeriv 2 p = deriv (deriv p) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private theorem iteratedDeriv_three_eq (p : ℝ → ℝ) :
    iteratedDeriv 3 p = deriv (deriv (deriv p)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_eq]

/-- A function with `p' > 0` and vanishing Schwarzian derivative is a Möbius map. -/
private theorem exists_mobius_of_schwarzian_eq_zero {s : Set ℝ} (hs : IsOpen s)
    (hc : IsPreconnected s) (hp : ContDiffOn ℝ 3 p s) (h0 : ∀ x ∈ s, 0 < deriv p x) {y : ℝ}
    (hy : y ∈ s) (hS : ∀ x ∈ s, schwarzian p x = 0) :
    ∃ a b c d : ℝ, 0 < a * d - b * c ∧
      ∀ x ∈ s, c * x + d ≠ 0 ∧ p x = (a * x + b) / (c * x + d) := by
  have hp1 : ContDiffOn ℝ 2 (deriv p) s := hp.deriv_of_isOpen hs (by norm_num)
  have hp2 : ContDiffOn ℝ 1 (deriv (deriv p)) s := hp1.deriv_of_isOpen hs (by norm_num)
  have d0 : ∀ x ∈ s, HasDerivAt p (deriv p x) x := fun x hx =>
    ((hp.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hx)).hasDerivAt
  have d1 : ∀ x ∈ s, HasDerivAt (deriv p) (deriv (deriv p) x) x := fun x hx =>
    ((hp1.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hx)).hasDerivAt
  have d2 : ∀ x ∈ s, HasDerivAt (deriv (deriv p)) (deriv (deriv (deriv p)) x) x := fun x hx =>
    ((hp2.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hx)).hasDerivAt
  -- `w = p'^(-1/2)` is affine
  set w : ℝ → ℝ := fun x => (√(deriv p x))⁻¹ with hw
  set w' : ℝ → ℝ := fun x => -(deriv (deriv p) x / (2 * deriv p x) * w x) with hw'
  have hwpos : ∀ x ∈ s, 0 < w x := fun x hx => inv_pos.2 (Real.sqrt_pos.2 (h0 x hx))
  have hdw : ∀ x ∈ s, HasDerivAt w (w' x) x := fun x hx => by
    have hq := Real.sqrt_pos.2 (h0 x hx)
    refine (((d1 x hx).sqrt (h0 x hx).ne').fun_inv hq.ne').congr_deriv ?_
    have hsq := Real.sq_sqrt (h0 x hx).le
    have h0' := (h0 x hx).ne'
    simp only [hw', hw]
    rw [hsq]
    field_simp
  have hdw' : ∀ x ∈ s, HasDerivAt w' 0 x := fun x hx => by
    have h0' := (h0 x hx).ne'
    refine (((d2 x hx).fun_div ((d1 x hx).const_mul 2) (mul_ne_zero two_ne_zero h0')).fun_mul
      (hdw x hx)).fun_neg.congr_deriv ?_
    have h := hS x hx
    rw [schwarzian, iteratedDeriv_two_eq, iteratedDeriv_three_eq] at h
    field_simp at h
    simp only [hw']
    field_simp
    linear_combination (-(√(deriv p x))⁻¹) * h
  obtain ⟨α, hα⟩ := hs.exists_is_const_of_deriv_eq_zero hc
    (fun x hx => (hdw' x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hdw' x hx).deriv)
  obtain ⟨β, hβ⟩ := hs.exists_is_const_of_deriv_eq_zero hc (f := fun x => w x - α * x)
    (fun x hx => ((hdw x hx).sub ((hasDerivAt_id x).const_mul α)).differentiableAt
      |>.differentiableWithinAt)
    (fun x hx => by
      refine ((hdw x hx).fun_sub ((hasDerivAt_id x).const_mul α)).deriv.trans ?_
      rw [hα x hx, mul_one, sub_self, Pi.zero_apply])
  have haff : ∀ x ∈ s, α * x + β = w x := fun x hx => by
    linear_combination -(hβ x hx)
  have hne : ∀ x ∈ s, α * x + β ≠ 0 := fun x hx => by
    rw [haff x hx]
    exact (hwpos x hx).ne'
  have hder : ∀ x ∈ s, deriv p x = 1 / (α * x + β) ^ 2 := fun x hx => by
    rw [haff x hx, hw]
    simp only
    rw [inv_pow, Real.sq_sqrt (h0 x hx).le, one_div, inv_inv]
  -- integrate `p' = (α x + β)⁻²`
  have key : ∀ q : ℝ → ℝ, (∀ x ∈ s, HasDerivAt q (1 / (α * x + β) ^ 2) x) →
      ∀ x ∈ s, p x = q x + (p y - q y) := by
    intro q hq x hx
    obtain ⟨C, hC⟩ := hs.exists_is_const_of_deriv_eq_zero hc (f := fun x => p x - q x)
      (fun x hx => ((d0 x hx).sub (hq x hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        refine ((d0 x hx).fun_sub (hq x hx)).deriv.trans ?_
        rw [hder x hx, sub_self, Pi.zero_apply])
    linear_combination (hC x hx) - (hC y hy)
  have hβ0 : α = 0 → β ≠ 0 := fun h => by
    have := hne y hy
    rwa [h, zero_mul, zero_add] at this
  by_cases hα0 : α = 0
  · have hb := hβ0 hα0
    set C := p y - y / β ^ 2 with hC
    refine ⟨1 / β ^ 2, C, 0, 1, ?_, fun x hx => ⟨?_, ?_⟩⟩
    · rw [mul_one, mul_zero, sub_zero]
      positivity
    · rw [zero_mul, zero_add]
      exact one_ne_zero
    · have := key (fun x => x / β ^ 2) (fun x _ => by
        refine ((hasDerivAt_id x).div_const (β ^ 2)).congr_deriv ?_
        rw [hα0, zero_mul, zero_add]) x hx
      rw [this, hC, zero_mul, zero_add, div_one]
      ring
  · set q : ℝ → ℝ := fun x => -(α * (α * x + β))⁻¹ with hq
    set C := p y - q y with hC
    refine ⟨C * α ^ 2, C * α * β - 1, α ^ 2, α * β, ?_, fun x hx => ?_⟩
    · have e : C * α ^ 2 * (α * β) - (C * α * β - 1) * α ^ 2 = α ^ 2 := by ring
      rw [e]
      positivity
    have hn := hne x hx
    have e : α ^ 2 * x + α * β = α * (α * x + β) := by ring
    refine ⟨e ▸ mul_ne_zero hα0 hn, ?_⟩
    have := key q (fun x hx => by
      have hn := hne x hx
      refine (((((hasDerivAt_id x).const_mul α).add_const β).const_mul α).fun_inv
        (mul_ne_zero hα0 hn)).fun_neg.congr_deriv ?_
      simp only [id_eq]
      field_simp) x hx
    rw [this, e, eq_div_iff (mul_ne_zero hα0 hn), ← hC]
    simp only [hq]
    field_simp
    ring

/-- The Schwarzian derivative of a Möbius map with `p' ≠ 0` vanishes. -/
private theorem schwarzian_eq_zero_of_mobius {s : Set ℝ} (hs : IsOpen s) {a b c d : ℝ}
    (h : ∀ x ∈ s, c * x + d ≠ 0 ∧ p x = (a * x + b) / (c * x + d))
    (h0 : ∀ x ∈ s, deriv p x ≠ 0) (hx : x ∈ s) : schwarzian p x = 0 := by
  set K := a * d - b * c with hK
  have m0 : ∀ x ∈ s, HasDerivAt p (K / (c * x + d) ^ 2) x := fun x hx => by
    have hn := (h x hx).1
    have h1 : HasDerivAt (fun x => (a * x + b) / (c * x + d)) (K / (c * x + d) ^ 2) x := by
      refine ((((hasDerivAt_id x).const_mul a).add_const b).fun_div
        (((hasDerivAt_id x).const_mul c).add_const d) hn).congr_deriv ?_
      simp only [id_eq, hK]
      ring
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hs.mem_nhds hx] with z hz using (h z hz).2
  have m1 : EqOn (deriv p) (fun x => K / (c * x + d) ^ 2) s := fun x hx => (m0 x hx).deriv
  have m2 : EqOn (deriv (deriv p)) (fun x => -(2 * c * K) / (c * x + d) ^ 3) s := fun x hx => by
    rw [(m1.eventuallyEq_of_mem (hs.mem_nhds hx)).deriv_eq,
      (hasDerivAt_const_div_pow K c d 2 (h x hx).1).deriv]
    norm_num
  have m3 : deriv (deriv (deriv p)) x = 6 * c ^ 2 * K / (c * x + d) ^ 4 := by
    rw [(m2.eventuallyEq_of_mem (hs.mem_nhds hx)).deriv_eq,
      (hasDerivAt_const_div_pow _ c d 3 (h x hx).1).deriv]
    norm_num
    ring
  have hn := (h x hx).1
  have hK0 : K ≠ 0 := fun hK0 => by
    refine h0 x hx ?_
    rw [m1 hx]
    simp only [hK0, zero_div]
  rw [schwarzian, iteratedDeriv_two_eq, iteratedDeriv_three_eq, m3, m2 hx, m1 hx]
  field_simp
  ring

/-- **The Schwarzian derivative vanishes exactly for Möbius maps**: for `p` three times
continuously differentiable with `p' > 0` on an open interval `s`. -/
theorem schwarzian_eq_zero_iff {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    (hp : ContDiffOn ℝ 3 p s) (h0 : ∀ x ∈ s, 0 < deriv p x) :
    (∀ x ∈ s, schwarzian p x = 0) ↔ ∃ a b c d : ℝ, 0 < a * d - b * c ∧
      ∀ x ∈ s, c * x + d ≠ 0 ∧ p x = (a * x + b) / (c * x + d) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp only [mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_true, true_iff]
    exact ⟨1, 0, 0, 1, by norm_num⟩
  refine ⟨exists_mobius_of_schwarzian_eq_zero hs hc hp h0 hy, ?_⟩
  rintro ⟨a, b, c, d, -, h⟩ x hx
  exact schwarzian_eq_zero_of_mobius hs h (fun z hz => (h0 z hz).ne') hx

end PhysicsMath.Mathematics
