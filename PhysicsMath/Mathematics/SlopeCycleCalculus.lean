module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PhysicsMath.Mathematics.SlopeCycle

/-!
# Lower bounds for a slope cycle from functions of the weight

On a bond of a slope cycle the slope `t` runs from `p i` to `e i`, and the conservation law gives
every slope a weight `w(t) = t (κ - t) / Q(t)`. Sums over the bonds become integrals over `t`, and a
pointwise inequality between the integrands gives an inequality between the sums. A term
`S'(w) dw` may be added, because `w` returns to its initial value after one turn.

Pure mathematics; no physical assumption is used.

## Main definitions
- `bondWeight ρ κ t = t (κ - t) / Q(t)`
- `bondConstant ρ p w i`: the value of `κ` on the bond `i`

## Main results
- `IsSlopeCycle.angle_le`: **`Θ ≤ ρ ∑ log (e i / p i)`**
- `hasDerivAt_bondWeight`
- `bond_le_of_certificate`, `IsSlopeCycle.le_of_certificate`: **the certificate**
-/

@[expose] public section

open Finset Real Set

namespace PhysicsMath.Mathematics

/-- A function with a nonnegative derivative on a closed interval grows from end to end. -/
theorem apply_le_apply_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {p e : ℝ} (hpe : p ≤ e)
    (hf : ∀ t ∈ Icc p e, HasDerivAt f (f' t) t) (h0 : ∀ t ∈ Icc p e, 0 ≤ f' t) : f p ≤ f e := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc p e)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    (left_mem_Icc.2 hpe) (right_mem_Icc.2 hpe) hpe
  · exact (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · rw [(hf t (interior_subset ht)).deriv]
    exact h0 t (interior_subset ht)

theorem hasDerivAt_slopeQuad (ρ t : ℝ) : HasDerivAt (slopeQuad ρ) (2 * (t - ρ)) t := by
  have h := (((hasDerivAt_id t).sub_const ρ).pow 2).add_const 1
  refine h.congr_deriv ?_
  simp only [id_eq]
  push_cast
  ring

theorem hasDerivAt_arctan_sub (ρ t : ℝ) :
    HasDerivAt (fun t => arctan (t - ρ)) (1 / slopeQuad ρ t) t := by
  refine ((hasDerivAt_id t).sub_const ρ).arctan.congr_deriv ?_
  rw [slopeQuad, mul_one, id_eq, add_comm]

theorem hasDerivAt_log_slopeQuad (ρ t : ℝ) :
    HasDerivAt (fun t => log (slopeQuad ρ t)) (2 * (t - ρ) / slopeQuad ρ t) t :=
  (hasDerivAt_slopeQuad ρ t).log (slopeQuad_pos ρ t).ne'

/-- The weight that belongs to the slope `t` on a bond with the constant `κ`. -/
noncomputable def bondWeight (ρ κ t : ℝ) : ℝ := t * (κ - t) / slopeQuad ρ t

theorem bondWeight_pos {ρ κ t : ℝ} (ht : 0 < t) (hκ : t < κ) : 0 < bondWeight ρ κ t :=
  div_pos (mul_pos ht (sub_pos.2 hκ)) (slopeQuad_pos ρ t)

/-- **The change of the weight along a bond.** -/
theorem hasDerivAt_bondWeight {ρ κ t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (bondWeight ρ κ) (((1 + ρ ^ 2) * bondWeight ρ κ t
      - t ^ 2 * (1 + bondWeight ρ κ t)) / (t * slopeQuad ρ t)) t := by
  have hQ := (slopeQuad_pos ρ t).ne'
  have h := ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub κ)).div
    (hasDerivAt_slopeQuad ρ t) hQ
  refine h.congr_deriv ?_
  simp only [id_eq, bondWeight, Pi.mul_apply]
  field_simp
  unfold slopeQuad
  ring

/-- **The certificate on one bond.** Let `S` be a function with the derivative `s` along the
weights of the bond. If at every slope `t` of the bond, with its weight `w`,
`C + (1 + ρ²) + 2 w + μ ρ ≤ t (μ + s (1 + w)) + (ρ (1 + ρ² + 2 w) - s (1 + ρ²) w) / t`,
then the contribution of the bond to `ρ A - Λ` is bounded from below. -/
theorem bond_le_of_certificate {ρ κ p e C μ : ℝ} {S s : ℝ → ℝ} (hp : 0 < p) (hpe : p ≤ e)
    (hS : ∀ t ∈ Icc p e, HasDerivAt S (s (bondWeight ρ κ t)) (bondWeight ρ κ t))
    (h : ∀ t ∈ Icc p e, C + (1 + ρ ^ 2) + 2 * bondWeight ρ κ t + μ * ρ
      ≤ t * (μ + s (bondWeight ρ κ t) * (1 + bondWeight ρ κ t))
        + (ρ * (1 + ρ ^ 2 + 2 * bondWeight ρ κ t)
          - s (bondWeight ρ κ t) * ((1 + ρ ^ 2) * bondWeight ρ κ t)) / t) :
    C * (arctan (e - ρ) - arctan (p - ρ))
        + (ρ - μ) / 2 * (log (slopeQuad ρ e) - log (slopeQuad ρ p))
        + (S (bondWeight ρ κ e) - S (bondWeight ρ κ p))
      ≤ ρ * log (e / p) - (bondWeight ρ κ p / p - bondWeight ρ κ e / e) := by
  have hpos : ∀ t ∈ Icc p e, 0 < t := fun t ht => hp.trans_le ht.1
  have key := apply_le_apply_of_hasDerivAt_nonneg (f := fun t => ρ * log t
      + bondWeight ρ κ t / t - C * arctan (t - ρ) - (ρ - μ) / 2 * log (slopeQuad ρ t)
      - S (bondWeight ρ κ t)) hpe
    (fun t ht => ((((((hasDerivAt_log (hpos t ht).ne').const_mul ρ).add
      ((hasDerivAt_bondWeight (hpos t ht).ne').div (hasDerivAt_id t) (hpos t ht).ne')).sub
      ((hasDerivAt_arctan_sub ρ t).const_mul C)).sub
      ((hasDerivAt_log_slopeQuad ρ t).const_mul ((ρ - μ) / 2))).sub
      ((hS t ht).comp t (hasDerivAt_bondWeight (hpos t ht).ne'))))
    (fun t ht => by
      have ht0 := hpos t ht
      have hQ := slopeQuad_pos ρ t
      have h1 := h t ht
      set w := bondWeight ρ κ t
      have h2 : 0 ≤ (t * (μ + s w * (1 + w)) + (ρ * (1 + ρ ^ 2 + 2 * w)
          - s w * ((1 + ρ ^ 2) * w)) / t - (C + (1 + ρ ^ 2) + 2 * w + μ * ρ)) / slopeQuad ρ t :=
        div_nonneg (sub_nonneg.2 h1) hQ.le
      refine h2.trans_eq ?_
      simp only [id_eq]
      field_simp
      unfold slopeQuad
      ring)
  have he := hp.trans_le hpe
  rw [log_div he.ne' hp.ne']
  linarith

variable {N : ℕ} [NeZero N] {ρ Θ : ℝ} {p e w : ZMod N → ℝ}

/-- The value of `κ` on the bond `i`. -/
noncomputable def bondConstant (ρ : ℝ) (p w : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  p i + w i * slopeQuad ρ (p i) / p i

namespace IsSlopeCycle

theorem e_pos (h : IsSlopeCycle ρ Θ p e w) (i : ZMod N) : 0 < e i := (h.p_pos i).trans (h.lt i)

theorem bondConstant_eq (h : IsSlopeCycle ρ Θ p e w) (i : ZMod N) :
    bondConstant ρ p w i = e i + w (i + 1) * slopeQuad ρ (e i) / e i := by
  rw [bondConstant]
  linarith [h.bond i]

theorem lt_bondConstant (h : IsSlopeCycle ρ Θ p e w) (i : ZMod N) :
    e i < bondConstant ρ p w i := by
  rw [h.bondConstant_eq]
  exact lt_add_of_pos_right _
    (div_pos (mul_pos (h.w_pos _) (slopeQuad_pos _ _)) (h.e_pos i))

/-- At the start of a bond the weight is the weight of the site. -/
theorem bondWeight_start (h : IsSlopeCycle ρ Θ p e w) (i : ZMod N) :
    bondWeight ρ (bondConstant ρ p w i) (p i) = w i := by
  have h1 := h.p_pos i
  have h2 := slopeQuad_pos ρ (p i)
  rw [bondWeight, bondConstant]
  field_simp
  ring

/-- At the end of a bond the weight is the weight of the next site. -/
theorem bondWeight_end (h : IsSlopeCycle ρ Θ p e w) (i : ZMod N) :
    bondWeight ρ (bondConstant ρ p w i) (e i) = w (i + 1) := by
  have h1 := h.e_pos i
  have h2 := slopeQuad_pos ρ (e i)
  rw [bondWeight, h.bondConstant_eq]
  field_simp
  ring

/-- **The certificate for the whole cycle.** -/
theorem le_of_certificate (h : IsSlopeCycle ρ Θ p e w) {C μ : ℝ} {S s : ℝ → ℝ}
    (hS : ∀ i, ∀ t ∈ Icc (p i) (e i), HasDerivAt S (s (bondWeight ρ (bondConstant ρ p w i) t))
      (bondWeight ρ (bondConstant ρ p w i) t))
    (hc : ∀ i, ∀ t ∈ Icc (p i) (e i),
      C + (1 + ρ ^ 2) + 2 * bondWeight ρ (bondConstant ρ p w i) t + μ * ρ
      ≤ t * (μ + s (bondWeight ρ (bondConstant ρ p w i) t)
          * (1 + bondWeight ρ (bondConstant ρ p w i) t))
        + (ρ * (1 + ρ ^ 2 + 2 * bondWeight ρ (bondConstant ρ p w i) t)
          - s (bondWeight ρ (bondConstant ρ p w i) t)
            * ((1 + ρ ^ 2) * bondWeight ρ (bondConstant ρ p w i) t)) / t) :
    C * Θ ≤ ρ * ∑ i, log (e i / p i) - ∑ i, (w i / p i - w (i + 1) / e i) := by
  have key := sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    bond_le_of_certificate (h.p_pos i) (h.lt i).le (hS i) (hc i)
  simp only [h.bondWeight_start, h.bondWeight_end] at key
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h.sum_angle, ← mul_sum, h.sum_log, mul_zero,
    add_zero, sum_sub_distrib, sum_cyclic_succ fun i => S (w i), sub_self, add_zero,
    sum_sub_distrib, ← mul_sum] at key
  exact key

/-- **The total angle is at most `ρ` times the affinity**: on every bond
`log (e/p) ≥ φ/ρ - s/ρ²`, where the numbers `s` add up to zero. -/
theorem angle_le (h : IsSlopeCycle ρ Θ p e w) : Θ ≤ ρ * ∑ i, log (e i / p i) := by
  have hρ := h.rho_pos
  have key : ∀ i, (arctan (e i - ρ) - arctan (p i - ρ))
      - 1 / (2 * ρ) * (log (slopeQuad ρ (e i)) - log (slopeQuad ρ (p i)))
      ≤ ρ * log (e i / p i) := fun i => by
    have hpos : ∀ t ∈ Icc (p i) (e i), 0 < t := fun t ht => (h.p_pos i).trans_le ht.1
    have h1 := apply_le_apply_of_hasDerivAt_nonneg (f := fun t => ρ * log t - arctan (t - ρ)
        + 1 / (2 * ρ) * log (slopeQuad ρ t)) (h.lt i).le
      (fun t ht => (((hasDerivAt_log (hpos t ht).ne').const_mul ρ).sub
        (hasDerivAt_arctan_sub ρ t)).add ((hasDerivAt_log_slopeQuad ρ t).const_mul _))
      (fun t ht => by
        have ht0 := hpos t ht
        have hQ := slopeQuad_pos ρ t
        have h2 : 0 ≤ (1 + ρ ^ 2) * (t - ρ) ^ 2 / (ρ * t * slopeQuad ρ t) := by positivity
        refine h2.trans_eq ?_
        field_simp
        unfold slopeQuad
        ring)
    rw [log_div (h.e_pos i).ne' (h.p_pos i).ne']
    linarith
  have h1 := sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rwa [sum_sub_distrib, h.sum_angle, ← mul_sum, h.sum_log, mul_zero, sub_zero, ← mul_sum] at h1

end IsSlopeCycle

end PhysicsMath.Mathematics
