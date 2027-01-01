module

public import PhysicsMath.Mathematics.CurrentCertificate
public import PhysicsMath.Mathematics.SlopeCycleCalculus

/-!
# The product inequality for a slope cycle

For a slope cycle with `ρ ≤ 1` whose slope does not increase at the sites, `p (i+1) ≤ e i`, the
total angle `Θ` obeys `Θ² ≤ ρ Λ A`, where `A = ∑ log (e i / p i)` and
`Λ = ∑ (w i / p i - w (i+1) / e i)`. The number of bonds and the number of turns are arbitrary.

The inequality is equivalent to `0 ≤ c² A - 2 c Θ + ρ Λ` for `c = Θ/A`, and `c ≤ ρ` by
`IsSlopeCycle.angle_le`. The right-hand side is a sum over the bonds of integrals of `turnCost`. By
`CurrentCertificate.lean` each of these is at least the decrease of the function `V` along the bond.
At the sites `V` does not decrease, because it is a decreasing function of the slope. Pure
mathematics; no physical assumption is used.

## Main results
- `bond_le_of_current`: the inequality on one bond
- `IsCyclicWave.startSlope_succ_lt`: the slopes of a cyclic wave decrease at the sites
- `IsSlopeCycle.sq_angle_le`: **`Θ² ≤ ρ Λ A`**
-/

@[expose] public section

open Finset Real Set

namespace PhysicsMath.Mathematics

/-- `V` decreases with the slope. -/
theorem turnValue_le {ρ w₀ : ℝ} (hρ : 0 < ρ) (h0 : 0 < w₀) (w : ℝ) {t t' : ℝ} (h : t ≤ t') :
    turnValue ρ w₀ w t' ≤ turnValue ρ w₀ w t := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hρ.le)
    (excess_nonneg (w := w) h0)
  unfold turnValue
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

/-- **The inequality on one bond** with the constant `κ`. -/
theorem bond_le_of_current {ρ κ p e s w₀ μ : ℝ} (h0 : 0 < w₀) (hp : 0 < p)
    (hpe : p ≤ e) (hκ : e < κ)
    (h : ∀ w t : ℝ, 0 < w → 0 < t → 0 ≤ turnCost ρ s μ w t
      + turnValueDeriv ρ w₀ w t * ((1 + ρ ^ 2) * w / t - t * (1 + w))
      - ρ * excess w₀ w / (1 + ρ ^ 2) * slopeQuad ρ t) :
    turnValue ρ w₀ (bondWeight ρ κ p) p - turnValue ρ w₀ (bondWeight ρ κ e) e
      ≤ (s * ρ) ^ 2 * log (e / p) - 2 * (s * ρ) * (arctan (e - ρ) - arctan (p - ρ))
        + ρ * (bondWeight ρ κ p / p - bondWeight ρ κ e / e)
        + ((1 - μ) / 2 - (s * ρ) ^ 2) * (log (slopeQuad ρ e) - log (slopeQuad ρ p))
        + (bondWeight ρ κ e - bondWeight ρ κ p)
        - (s * ρ) ^ 2 * (log (bondWeight ρ κ e) - log (bondWeight ρ κ p)) := by
  have hpos : ∀ t ∈ Icc p e, 0 < t := fun t ht => hp.trans_le ht.1
  have key := apply_le_apply_of_hasDerivAt_nonneg (f := fun t => (s * ρ) ^ 2 * log t
      - 2 * (s * ρ) * arctan (t - ρ) - ρ * (bondWeight ρ κ t / t)
      + ((1 - μ) / 2 - (s * ρ) ^ 2) * log (slopeQuad ρ t) + bondWeight ρ κ t
      - (s * ρ) ^ 2 * log (bondWeight ρ κ t) + turnValue ρ w₀ (bondWeight ρ κ t) t) hpe
    (fun t ht => by
      have ht0 := hpos t ht
      have hw := bondWeight_pos (ρ := ρ) ht0 (ht.2.trans_lt hκ)
      have dw := hasDerivAt_bondWeight (ρ := ρ) (κ := κ) ht0.ne'
      have dV := ((((dw.log hw.ne').const_mul (ρ ^ 2 * w₀)).sub dw).add
        ((((hasDerivAt_id t).const_sub ρ).const_mul ρ).mul
          ((hasDerivAt_excess h0 hw).comp t dw))).div_const (1 + ρ ^ 2)
      exact (((((((hasDerivAt_log ht0.ne').const_mul ((s * ρ) ^ 2)).sub
        ((hasDerivAt_arctan_sub ρ t).const_mul (2 * (s * ρ)))).sub
        ((dw.div (hasDerivAt_id t) ht0.ne').const_mul ρ)).add
        ((hasDerivAt_log_slopeQuad ρ t).const_mul ((1 - μ) / 2 - (s * ρ) ^ 2))).add dw).sub
        ((dw.log hw.ne').const_mul ((s * ρ) ^ 2))).add dV)
    (fun t ht => by
      have ht0 := hpos t ht
      have hw := bondWeight_pos (ρ := ρ) ht0 (ht.2.trans_lt hκ)
      have hQ := slopeQuad_pos ρ t
      refine (div_nonneg (h _ t hw ht0) hQ.le).trans_eq ?_
      simp only [id_eq, turnCost, turnValueDeriv, Function.comp_apply]
      generalize bondWeight ρ κ t = w at *
      generalize excess w₀ w = G
      generalize max (w - w₀) 0 = g
      field_simp
      unfold slopeQuad
      ring)
  have he := hp.trans_le hpe
  rw [log_div he.ne' hp.ne']
  linarith

/-- **The slopes of a cyclic wave decrease at the sites.** -/
theorem IsCyclicWave.startSlope_succ_lt {N : ℕ} [NeZero N] {F G m : ZMod N → ℝ} {J : ℝ} {lam : ℂ}
    {u : ZMod N → ℂ} (h : IsCyclicWave F G m J lam u) (i : ZMod N) :
    startSlope lam u (i + 1) < endSlope lam u i := by
  have h1 := h.slope_balance i
  have h2 := (h.ratio_eq i).2
  have h3 := mul_pos h.im_pos (h.m_pos (i + 1))
  have h4 : 0 < G i * ((bondRatio u i).im / Complex.normSq (bondRatio u i)) :=
    mul_pos (h.G_pos i) (div_pos (h.bondRatio_im_pos i) (h.normSq_bondRatio_pos i))
  refine lt_of_mul_lt_mul_left ?_ h4.le
  rw [← h1]
  exact mul_lt_mul_of_pos_right (by linarith) (h.startSlope_pos (i + 1))

namespace IsSlopeCycle

variable {N : ℕ} [NeZero N] {ρ Θ : ℝ} {p e w : ZMod N → ℝ}

/-- **The product inequality**: if `ρ ≤ 1` and the slope does not increase at the sites, the total
angle satisfies `Θ² ≤ ρ Λ A`, for any number of bonds and turns. -/
theorem sq_angle_le (h : IsSlopeCycle ρ Θ p e w) (hρ1 : ρ ≤ 1)
    (hm : ∀ i, p (i + 1) ≤ e i) :
    Θ ^ 2 ≤ ρ * (∑ i, (w i / p i - w (i + 1) / e i)) * ∑ i, log (e i / p i) := by
  have hρ := h.rho_pos
  have hΘ : 0 < Θ := h.sum_angle ▸
    sum_pos (fun i _ => sub_pos.2 (arctan_strictMono (by linarith [h.lt i]))) univ_nonempty
  have hA := h.angle_le
  set A := ∑ i, log (e i / p i) with hAdef
  have hA0 : 0 < A := pos_of_mul_pos_right (hΘ.trans_le hA) hρ.le
  have hs : 0 < Θ / (ρ * A) := by positivity
  obtain ⟨w₀, κ, h0, hκ, h1, h2, h3⟩ := exists_turn_parameters hρ hρ1 hs
    ((div_le_one (by positivity)).2 hA)
  have hc : Θ / (ρ * A) * ρ = Θ / A := by field_simp
  have key := sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    bond_le_of_current h0 (h.p_pos i) (h.lt i).le (h.lt_bondConstant i)
      fun _ _ hw ht => turnCost_add_nonneg hρ h0 hκ h1 h2 h3 hw ht
  simp only [h.bondWeight_start, h.bondWeight_end, hc] at key
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, h.sum_angle,
    h.sum_log, sum_sub_distrib (f := fun i => w (i + 1)),
    sum_sub_distrib (f := fun i => log (w (i + 1))), sum_cyclic_succ w,
    sum_cyclic_succ fun i => log (w i), ← hAdef] at key
  have h4 : ∑ i, turnValue ρ w₀ (w (i + 1)) (e i) ≤ ∑ i, turnValue ρ w₀ (w i) (p i) := by
    rw [← sum_cyclic_succ fun i => turnValue ρ w₀ (w i) (p i)]
    exact sum_le_sum fun i _ => turnValue_le hρ h0 _ (hm i)
  have h5 : (Θ / A) ^ 2 * A - 2 * (Θ / A) * Θ = -(Θ ^ 2 / A) := by
    field_simp
    ring
  rw [← div_le_iff₀ hA0]
  linarith

end IsSlopeCycle

end PhysicsMath.Mathematics
