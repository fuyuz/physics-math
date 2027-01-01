module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.AntipodalPoints
public import PhysicsMath.Mathematics.ClockComparison
public import PhysicsMath.Mathematics.SlopeCycleCalculus

/-!
# The inequality for a slope cycle that turns once

For a slope cycle with the total angle `2π` and `ρ ≤ 1` the inequality
`∑ (w i / p i - w (i+1) / e i) ≤ ρ ∑ log (e i / p i)` holds for every number of bonds. Pure
mathematics; no physical assumption is used.

On a bond with the slope `t` and the weight `w(t)` let `θ = arctan (t - ρ)` be the direction, and
let `φ = θ + (log Q + log (1 + w)) / (2ρ)` be the phase. It increases along every bond, and by `2π`
in one turn. With `ψ = log (1 + w) / 2`, `k² = (1 + ρ²) w / (1 + w)` and the dot for `d/dφ`,
- `ψ̇² + k² θ̇² = ρ²`,
- the difference of the two sides of the inequality is the integral over one turn of
  `(1 + ρ² + 2w) (ρ²/k² - θ̇)` with respect to `φ`, because total derivatives of periodic functions
  do not contribute,
- a multiple `l (θ̇ - 1)` can be subtracted, because its integral vanishes.

There are two points with the same weight `h` whose phases differ by `π` (`AntipodalPoints.lean`).
For a function `u` of the weight that vanishes at `h`, the integral of `u̇² - u²` is not negative.
With `u = (C - H) (C + τH) / (√(1+ρ²) C)`, `C = √(1 + w)` and `H = √(1 + h)`, the integrands can be
compared at every point (`ClockComparison.lean`).

## Main definitions
- `turnPhase ρ κ t`: the phase `φ` on the bond with the constant `κ`
- `turnPotential τ H w α`: the function `(1 + ρ²) u² cot α`

## Main results
- `bond_le_of_turn`: the inequality on one bond
- `IsSlopeCycle.sum_turnPhase`: the phase increases by the total angle
- `IsSlopeCycle.sum_le_of_two_pi`: **the inequality for one turn**
-/

@[expose] public section

open Finset Real Set

namespace PhysicsMath.Mathematics

/-- **The phase along a bond**: `φ = arctan (t - ρ) + (log Q(t) + log (1 + w(t))) / (2ρ)`. -/
noncomputable def turnPhase (ρ κ t : ℝ) : ℝ :=
  arctan (t - ρ) + (log (slopeQuad ρ t) + log (1 + bondWeight ρ κ t)) / (2 * ρ)

/-- The phase increases with the rate `(t² (1 + w) + (1 + ρ²) w) / (2ρ t Q (1 + w))`. -/
theorem hasDerivAt_turnPhase {ρ κ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (hκ : t < κ) :
    HasDerivAt (turnPhase ρ κ)
      ((t ^ 2 * (1 + bondWeight ρ κ t) + (1 + ρ ^ 2) * bondWeight ρ κ t)
        / (2 * ρ * t * slopeQuad ρ t * (1 + bondWeight ρ κ t))) t := by
  have hw := bondWeight_pos (ρ := ρ) ht hκ
  have hQ := slopeQuad_pos ρ t
  refine ((hasDerivAt_arctan_sub ρ t).add (((hasDerivAt_log_slopeQuad ρ t).add
    (((hasDerivAt_bondWeight (ρ := ρ) (κ := κ) ht.ne').const_add 1).log
      (by positivity))).div_const (2 * ρ))).congr_deriv ?_
  field_simp
  ring

theorem turnPhase_deriv_pos {ρ κ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (hκ : t < κ) :
    0 < (t ^ 2 * (1 + bondWeight ρ κ t) + (1 + ρ ^ 2) * bondWeight ρ κ t)
        / (2 * ρ * t * slopeQuad ρ t * (1 + bondWeight ρ κ t)) := by
  have hw := bondWeight_pos (ρ := ρ) ht hκ
  have hQ := slopeQuad_pos ρ t
  positivity

/-- The derivative of the difference of the two sides along a bond, in terms of `θ̇`. -/
private theorem turn_identity {ρ x Q C H τ l : ℝ} (hρ : 0 < ρ) (hx : 0 < x) (hQ : 0 < Q)
    (hC : 1 < C) :
    (1 + ρ ^ 2 + 2 * (C ^ 2 - 1)) * (ρ / x - 1) / Q
      - (ρ / 2 / (C ^ 2 - 1) + ρ / (1 + ρ ^ 2) - l / (2 * ρ) / C ^ 2)
        * (((1 + ρ ^ 2) * (C ^ 2 - 1) - x ^ 2 * C ^ 2) / (x * Q))
      + l / (2 * ρ) * (2 * (x - ρ) / Q)
      - ((((C ^ 2 + τ * H ^ 2) / C ^ 2) * (((1 + ρ ^ 2) * (C ^ 2 - 1) - x ^ 2 * C ^ 2) / (x * Q)
          / (2 * C))) ^ 2
          / ((x ^ 2 * C ^ 2 + (1 + ρ ^ 2) * (C ^ 2 - 1)) / (2 * ρ * x * Q * C ^ 2))
        - ((C - H) * (C + τ * H) / C) ^ 2
          * ((x ^ 2 * C ^ 2 + (1 + ρ ^ 2) * (C ^ 2 - 1)) / (2 * ρ * x * Q * C ^ 2))) / (1 + ρ ^ 2)
      = (x ^ 2 * C ^ 2 + (1 + ρ ^ 2) * (C ^ 2 - 1)) / (2 * ρ * x * Q * C ^ 2)
        * clockForm (ρ ^ 2) τ H l C
          (2 * x * ρ * C ^ 2 / (x ^ 2 * C ^ 2 + (1 + ρ ^ 2) * (C ^ 2 - 1))) := by
  have hC0 : 0 < C := by linarith
  have hC1 : 0 < C ^ 2 - 1 := by nlinarith
  have hE : 0 < x ^ 2 * C ^ 2 + (1 + ρ ^ 2) * (C ^ 2 - 1) := by positivity
  unfold clockForm
  field_simp
  ring

/-- The function `(1 + ρ²) u² cot α` of the weight `w` and the phase `α`, where
`√(1 + ρ²) u = (C - H) (C + τH) / C` with `C = √(1 + w)`. -/
noncomputable def turnPotential (τ H w α : ℝ) : ℝ :=
  ((√(1 + w) - H) * (√(1 + w) + τ * H) / √(1 + w)) ^ 2 * (cos α / sin α)

/-- **The inequality on one bond.** The phase is shifted by `α`. Where its sine vanishes, the weight
is `H² - 1`. The hypothesis `hl` is the pointwise inequality of `exists_clock_comparison`. On the
left-hand side are the terms that add up to zero along the cycle. -/
theorem bond_le_of_turn {ρ κ p e τ H l α : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (hpe : p ≤ e)
    (hκ : e < κ)
    (hl : ∀ C : ℝ, 1 < C → ∀ s : ℝ, 0 ≤ clockForm (ρ ^ 2) τ H l C s)
    (h0 : ∀ t ∈ Icc p e, sin (turnPhase ρ κ t + α) = 0 → √(1 + bondWeight ρ κ t) = H) :
    (ρ / 2 - l / (2 * ρ)) * (log (slopeQuad ρ e) - log (slopeQuad ρ p))
        + ((ρ / 2 * log (bondWeight ρ κ e) + ρ / (1 + ρ ^ 2) * bondWeight ρ κ e
            - l / (2 * ρ) * log (1 + bondWeight ρ κ e))
          - (ρ / 2 * log (bondWeight ρ κ p) + ρ / (1 + ρ ^ 2) * bondWeight ρ κ p
            - l / (2 * ρ) * log (1 + bondWeight ρ κ p)))
        + (turnPotential τ H (bondWeight ρ κ e) (turnPhase ρ κ e + α)
          - turnPotential τ H (bondWeight ρ κ p) (turnPhase ρ κ p + α)) / (1 + ρ ^ 2)
      ≤ ρ * log (e / p) - (bondWeight ρ κ p / p - bondWeight ρ κ e / e) := by
  have hpos : ∀ t ∈ Icc p e, 0 < t := fun t ht => hp.trans_le ht.1
  have hwpos : ∀ t ∈ Icc p e, 0 < bondWeight ρ κ t := fun t ht =>
    bondWeight_pos (hpos t ht) (ht.2.trans_lt hκ)
  have hder : ∀ t ∈ Icc p e, ∃ d, HasDerivAt (fun t => ρ * log t + bondWeight ρ κ t / t
      - (ρ / 2 - l / (2 * ρ)) * log (slopeQuad ρ t)
      - (ρ / 2 * log (bondWeight ρ κ t) + ρ / (1 + ρ ^ 2) * bondWeight ρ κ t
        - l / (2 * ρ) * log (1 + bondWeight ρ κ t))
      - turnPotential τ H (bondWeight ρ κ t) (turnPhase ρ κ t + α) / (1 + ρ ^ 2)) d t ∧ 0 ≤ d := by
    intro t ht
    have ht0 := hpos t ht
    have hw := hwpos t ht
    have hQ := slopeQuad_pos ρ t
    have dw := hasDerivAt_bondWeight (ρ := ρ) (κ := κ) ht0.ne'
    have dφ := (hasDerivAt_turnPhase hρ ht0 (ht.2.trans_lt hκ)).add_const α
    have hφ := turnPhase_deriv_pos hρ ht0 (ht.2.trans_lt hκ)
    have dC := (dw.const_add 1).sqrt (by positivity)
    have hC0 : 0 < √(1 + bondWeight ρ κ t) := by positivity
    have hC1 : 1 < √(1 + bondWeight ρ κ t) := lt_sqrt_of_sq_lt (by linarith)
    have hC2 : √(1 + bondWeight ρ κ t) ^ 2 = 1 + bondWeight ρ κ t := sq_sqrt (by positivity)
    obtain ⟨y, hy, hyle⟩ := exists_hasDerivAt_sq_mul_cot
      (((dC.sub_const H).mul (dC.add_const (τ * H))).div dC hC0.ne') dφ hφ
      (fun hs => by rw [Pi.div_apply, Pi.mul_apply, h0 t ht hs, sub_self, zero_mul, zero_div])
    have d1 := ((hasDerivAt_log ht0.ne').const_mul ρ).add (dw.div (hasDerivAt_id t) ht0.ne')
    have d2 := (((dw.log hw.ne').const_mul (ρ / 2)).add (dw.const_mul (ρ / (1 + ρ ^ 2)))).sub
      (((dw.const_add 1).log (by positivity)).const_mul (l / (2 * ρ)))
    have d3 := (hasDerivAt_log_slopeQuad ρ t).const_mul (ρ / 2 - l / (2 * ρ))
    refine ⟨_, ((d1.sub d3).sub d2).sub (hy.div_const (1 + ρ ^ 2)), ?_⟩
    set w := bondWeight ρ κ t with hwdef
    set C := √(1 + w) with hCdef
    have hwC : w = C ^ 2 - 1 := by rw [hC2]; ring
    have hI := turn_identity (H := H) (τ := τ) (l := l) hρ ht0 hQ hC1
    have hnn := mul_nonneg (a := (t ^ 2 * C ^ 2 + (1 + ρ ^ 2) * (C ^ 2 - 1))
      / (2 * ρ * t * slopeQuad ρ t * C ^ 2))
      (by rw [hC2, add_sub_cancel_left]; exact hφ.le) (hl C hC1
      (2 * t * ρ * C ^ 2 / (t ^ 2 * C ^ 2 + (1 + ρ ^ 2) * (C ^ 2 - 1))))
    rw [← hI] at hnn
    have hy1 : y ≤ ((C ^ 2 + τ * H ^ 2) / C ^ 2 * (((1 + ρ ^ 2) * (C ^ 2 - 1) - t ^ 2 * C ^ 2)
          / (t * slopeQuad ρ t) / (2 * C))) ^ 2
          / ((t ^ 2 * C ^ 2 + (1 + ρ ^ 2) * (C ^ 2 - 1)) / (2 * ρ * t * slopeQuad ρ t * C ^ 2))
        - ((C - H) * (C + τ * H) / C) ^ 2
          * ((t ^ 2 * C ^ 2 + (1 + ρ ^ 2) * (C ^ 2 - 1))
            / (2 * ρ * t * slopeQuad ρ t * C ^ 2)) := by
      refine hyle.trans_eq ?_
      simp only [Pi.div_apply, Pi.mul_apply, ← hwdef, ← hCdef]
      rw [hwC, add_sub_cancel]
      congr 3
      field_simp
      ring
    have hy2 := div_le_div_of_nonneg_right hy1 (by positivity : 0 ≤ 1 + ρ ^ 2)
    have h1 : ρ * t⁻¹ + (((1 + ρ ^ 2) * w - t ^ 2 * (1 + w)) / (t * slopeQuad ρ t) * id t - w * 1)
          / id t ^ 2 - (ρ / 2 - l / (2 * ρ)) * (2 * (t - ρ) / slopeQuad ρ t)
        = (1 + ρ ^ 2 + 2 * (C ^ 2 - 1)) * (ρ / t - 1) / slopeQuad ρ t
          + l / (2 * ρ) * (2 * (t - ρ) / slopeQuad ρ t) := by
      rw [← hwC, id_eq]
      field_simp
      unfold slopeQuad
      ring
    have h2 : ρ / 2 * (((1 + ρ ^ 2) * w - t ^ 2 * (1 + w)) / (t * slopeQuad ρ t) / w)
          + ρ / (1 + ρ ^ 2) * (((1 + ρ ^ 2) * w - t ^ 2 * (1 + w)) / (t * slopeQuad ρ t))
          - l / (2 * ρ) * (((1 + ρ ^ 2) * w - t ^ 2 * (1 + w)) / (t * slopeQuad ρ t) / (1 + w))
        = (ρ / 2 / (C ^ 2 - 1) + ρ / (1 + ρ ^ 2) - l / (2 * ρ) / C ^ 2)
        * (((1 + ρ ^ 2) * (C ^ 2 - 1) - t ^ 2 * C ^ 2) / (t * slopeQuad ρ t)) := by
      rw [hC2, add_sub_cancel_left]
      ring
    rw [h1, h2]
    linarith
  choose! d hd hd0 using hder
  have key := apply_le_apply_of_hasDerivAt_nonneg hpe hd hd0
  have he := hp.trans_le hpe
  rw [log_div he.ne' hp.ne', sub_div]
  linarith

/-- The boundary function depends on the phase only modulo `2π`. -/
theorem turnPotential_add_two_pi (τ H w α : ℝ) :
    turnPotential τ H w (α + 2 * π) = turnPotential τ H w α := by
  rw [turnPotential, turnPotential, cos_add_two_pi, sin_add_two_pi]

namespace IsSlopeCycle

variable {N : ℕ} [NeZero N] {ρ Θ : ℝ} {p e w : ZMod N → ℝ}

/-- The phases of the bonds add up to the total angle. -/
theorem sum_turnPhase (h : IsSlopeCycle ρ Θ p e w) :
    ∑ i, (turnPhase ρ (bondConstant ρ p w i) (e i) - turnPhase ρ (bondConstant ρ p w i) (p i))
      = Θ := by
  have h1 : ∀ i, turnPhase ρ (bondConstant ρ p w i) (e i)
      - turnPhase ρ (bondConstant ρ p w i) (p i)
      = (arctan (e i - ρ) - arctan (p i - ρ))
        + (1 / (2 * ρ) * (log (slopeQuad ρ (e i)) - log (slopeQuad ρ (p i)))
          + 1 / (2 * ρ) * (log (1 + w (i + 1)) - log (1 + w i))) := fun i => by
    rw [turnPhase, turnPhase, h.bondWeight_start, h.bondWeight_end]
    ring
  rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, sum_add_distrib, h.sum_angle, ← mul_sum,
    ← mul_sum, h.sum_log, sum_sub_distrib, sum_cyclic_succ fun i => log (1 + w i)]
  ring

/-- **The inequality for one turn**: `∑ (w i / p i - w (i+1) / e i) ≤ ρ ∑ log (e i / p i)` for a
slope cycle with the total angle `2π` and `ρ ≤ 1`, for any number of bonds. -/
theorem sum_le_of_two_pi (h : IsSlopeCycle ρ (2 * π) p e w) (hρ1 : ρ ≤ 1) :
    ∑ i, (w i / p i - w (i + 1) / e i) ≤ ρ * ∑ i, log (e i / p i) := by
  have hρ := h.rho_pos
  set κ := bondConstant ρ p w with hκ
  have hw : ∀ i, ∀ t ∈ Icc (p i) (e i), 0 < bondWeight ρ (κ i) t := fun i t ht =>
    bondWeight_pos ((h.p_pos i).trans_le ht.1) (ht.2.trans_lt (h.lt_bondConstant i))
  have hφd : ∀ i, ∀ t ∈ Icc (p i) (e i), HasDerivAt (turnPhase ρ (κ i))
      ((t ^ 2 * (1 + bondWeight ρ (κ i) t) + (1 + ρ ^ 2) * bondWeight ρ (κ i) t)
        / (2 * ρ * t * slopeQuad ρ t * (1 + bondWeight ρ (κ i) t))) t := fun i t ht =>
    hasDerivAt_turnPhase hρ ((h.p_pos i).trans_le ht.1) (ht.2.trans_lt (h.lt_bondConstant i))
  have hφc : ∀ i, ContinuousOn (turnPhase ρ (κ i)) (Icc (p i) (e i)) := fun i t ht =>
    (hφd i t ht).continuousAt.continuousWithinAt
  have hφm : ∀ i, StrictMonoOn (turnPhase ρ (κ i)) (Icc (p i) (e i)) := fun i =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hφc i) fun t ht => by
      have ht' := interior_subset ht
      rw [(hφd i t ht').deriv]
      exact turnPhase_deriv_pos hρ ((h.p_pos i).trans_le ht'.1)
        (ht'.2.trans_lt (h.lt_bondConstant i))
  have hwc : ∀ i, ContinuousOn (bondWeight ρ (κ i)) (Icc (p i) (e i)) := fun i t ht =>
    (hasDerivAt_bondWeight ((h.p_pos i).trans_le ht.1).ne').continuousAt.continuousWithinAt
  set Φ : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n,
    (turnPhase ρ (κ k) (e k) - turnPhase ρ (κ k) (p k)) with hΦ
  have hΦs : ∀ n, Φ (n + 1) = Φ n + (turnPhase ρ (κ n) (e n) - turnPhase ρ (κ n) (p n)) :=
    fun n => sum_range_succ _ _
  have hΦ0 : Φ 0 = 0 := sum_range_zero _
  have hΦN : Φ N = 2 * π := by
    have h1 := sum_range_cyclic (fun i : ZMod N => turnPhase ρ (κ i) (e i)
      - turnPhase ρ (κ i) (p i)) 0
    simp only [zero_add] at h1
    rw [hΦ]
    exact h1.trans h.sum_turnPhase
  have hΦm : Monotone Φ := monotone_nat_of_le_succ fun n => by
    rw [hΦs]
    have := (hφm n).monotoneOn (left_mem_Icc.2 (h.lt n).le) (right_mem_Icc.2 (h.lt n).le)
      (h.lt n).le
    linarith
  obtain ⟨W, hWc, hWN, hW⟩ := exists_continuous_glue (p := fun n => p n) (e := fun n => e n)
    (v := fun n => w n) (Φ := Φ) (φ := fun n => turnPhase ρ (κ n))
    (g := fun n => bondWeight ρ (κ n)) (fun n => (h.lt n).le) (fun n => hφc n) (fun n => hφm n)
    (fun n => hwc n) (fun n => h.bondWeight_start n)
    (fun n => by rw [h.bondWeight_end, Nat.cast_succ]) hΦs N
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hW0 : W 0 = W (2 * π) := by
    have h1 := hW 0 hN (p (0 : ℕ)) (left_mem_Icc.2 (h.lt _).le)
    rw [hΦ0, sub_self, add_zero] at h1
    rw [h1, hWN _ hΦN.le, h.bondWeight_start, Nat.cast_zero, ZMod.natCast_self]
  obtain ⟨s₀, h₀, hs⟩ := exists_antipodal hWc hW0
  obtain ⟨τ, hτ, hcomp⟩ := exists_clock_comparison (pow_pos hρ 2) (pow_le_one₀ hρ.le hρ1)
  set H := √(1 + max h₀ 0) with hH
  obtain ⟨l, hl⟩ := hcomp H (one_le_sqrt.2 (by linarith [le_max_right h₀ 0]))
  set F : ℝ → ℝ := fun x => ρ / 2 * log x + ρ / (1 + ρ ^ 2) * x - l / (2 * ρ) * log (1 + x)
    with hF
  set B : ℕ → ℝ := fun n => turnPotential τ H (w n) (Φ n - s₀) / (1 + ρ ^ 2) with hB
  have hbond : ∀ n ∈ Finset.range N, B (n + 1) - B n ≤ ρ * log (e n / p n)
      - (w n / p n - w (n + 1) / e n) - (ρ / 2 - l / (2 * ρ)) * (log (slopeQuad ρ (e n))
        - log (slopeQuad ρ (p n))) - (F (w (n + 1)) - F (w n)) := fun n hn => by
    have hn := Finset.mem_range.1 hn
    have h1 := bond_le_of_turn (α := Φ n - turnPhase ρ (κ n) (p n) - s₀) hρ (h.p_pos n)
      (h.lt n).le (h.lt_bondConstant n) hl fun t ht hsin => by
        have h2 := (hφm n).monotoneOn (left_mem_Icc.2 (h.lt n).le) ht ht.1
        have h3 := (hφm n).monotoneOn ht (right_mem_Icc.2 (h.lt n).le) ht.2
        have h4 := hΦm (Nat.zero_le n)
        have h5 := hΦm (Nat.succ_le_of_lt hn)
        rw [Nat.succ_eq_add_one, hΦs, hΦN] at h5
        rw [hΦ0] at h4
        have h6 := hs (Φ n + (turnPhase ρ (κ n) t - turnPhase ρ (κ n) (p n)))
          ⟨by linarith, by linarith⟩ (by rw [← hsin]; congr 1; ring)
        rw [hW n hn t ht] at h6
        rw [h6, hH, max_eq_left]
        rw [← h6]
        exact (hw n t ht).le
    rw [h.bondWeight_start, h.bondWeight_end] at h1
    have e1 : turnPhase ρ (κ n) (p n) + (Φ n - turnPhase ρ (κ n) (p n) - s₀) = Φ n - s₀ := by ring
    have e2 : turnPhase ρ (κ n) (e n) + (Φ n - turnPhase ρ (κ n) (p n) - s₀)
        = Φ (n + 1) - s₀ := by
      rw [hΦs]
      ring
    rw [e1, e2, sub_div] at h1
    simp only [hB, hF, Nat.cast_succ]
    linarith
  have hsum := Finset.sum_le_sum hbond
  have hB0 : B N = B 0 := by
    simp only [hB]
    rw [hΦN, hΦ0, ZMod.natCast_self, Nat.cast_zero, sub_eq_neg_add, turnPotential_add_two_pi,
      zero_sub]
  rw [Finset.sum_range_sub, hB0, sub_self] at hsum
  have h7 := sum_range_cyclic (fun i : ZMod N => ρ * log (e i / p i)
      - (w i / p i - w (i + 1) / e i) - (ρ / 2 - l / (2 * ρ)) * (log (slopeQuad ρ (e i))
        - log (slopeQuad ρ (p i))) - (F (w (i + 1)) - F (w i))) 0
  simp only [zero_add] at h7
  rw [h7, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h.sum_log,
    sum_sub_distrib (f := fun i => F (w (i + 1))), sum_cyclic_succ fun i => F (w i)] at hsum
  linarith

end IsSlopeCycle

end PhysicsMath.Mathematics
