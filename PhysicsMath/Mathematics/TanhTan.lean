module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PhysicsMath.Mathematics.HyperbolicBounds

/-!
# An angle and a hyperbolic angle

If `tan θ ≤ tanh X` with `0 < θ < π/2`, then `(sin θ / θ)² X coth X ≥ 1`. With equality in the
condition this is the inequality of Cauchy and Schwarz for `θ = ∫ ds`, `X = ∫ ds / cos 2s` and
`sin θ cos θ = ∫ cos 2s ds`; the function `X coth X` grows. Pure mathematics; no physical assumption
is used.

## Main results
- `mul_tanh_le_mul_tanh`: `tanh x / x` decreases
- `sq_mul_tanh_le`: **`θ² tanh X ≤ sin² θ X`**
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Mathematics

/-- `tanh x / x` decreases for `x > 0`. -/
theorem mul_tanh_le_mul_tanh {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : a * tanh b ≤ b * tanh a := by
  have hd : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => sinh x / (x * cosh x))
      ((cosh x * (x * cosh x) - sinh x * (1 * cosh x + x * sinh x)) / (x * cosh x) ^ 2) x :=
    fun x hx => (hasDerivAt_sinh x).div ((hasDerivAt_id x).mul (hasDerivAt_cosh x))
      (mul_ne_zero hx (cosh_pos x).ne')
  have h1 : AntitoneOn (fun x => sinh x / (x * cosh x)) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun x hx => (hd x (ha.trans_le hx.1).ne').continuousAt.continuousWithinAt)
      (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Icc] at hx
      exact (hd x (ha.trans hx.1).ne').differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      have hx0 := ha.trans hx.1
      rw [(hd x hx0.ne').deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have h2 : x ≤ sinh x := self_le_sinh_iff.2 hx0.le
      have h3 := mul_le_mul h2 (one_le_cosh x) zero_le_one (hx0.le.trans h2)
      have h4 := cosh_sq x
      nlinarith
  have h2 := h1 (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hb := ha.trans_le hab
  have := cosh_pos a
  have := cosh_pos b
  beta_reduce at h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The integral form of the inequality of Cauchy and Schwarz, for every multiplier `c`. -/
private theorem two_mul_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 4) (c : ℝ) :
    2 * c * θ ≤ c ^ 2 * artanh (tan θ) + sin θ * cos θ := by
  have hπ := pi_pos
  have hcos : ∀ s ∈ Icc 0 θ, 0 < cos s := fun s hs =>
    cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcos2 : ∀ s ∈ Icc 0 θ, 0 < cos (2 * s) := fun s hs =>
    cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsum : ∀ s, cos s ^ 2 - sin s ^ 2 = cos (2 * s) := fun s => (cos_two_mul' s).symm
  have htan : ∀ s ∈ Icc 0 θ, 0 ≤ tan s ∧ tan s < 1 := fun s hs => by
    refine ⟨tan_nonneg_of_nonneg_of_le_pi_div_two hs.1 (by linarith [hs.2]), ?_⟩
    rw [← tan_pi_div_four]
    exact tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [hs.1]) (by linarith) (by linarith [hs.2])
  set f : ℝ → ℝ := fun s =>
    c ^ 2 * (1 / 2 * (log (1 + tan s) - log (1 - tan s))) + sin s * cos s - 2 * c * s with hf
  have hd : ∀ s ∈ Icc 0 θ, HasDerivAt f ((c - cos (2 * s)) ^ 2 / cos (2 * s)) s := fun s hs => by
    have h2 := (hcos s hs).ne'
    have h3 := (hcos2 s hs).ne'
    obtain ⟨h4, h5⟩ := htan s hs
    have h6 : 1 + tan s ≠ 0 := by positivity
    have h7 : 1 - tan s ≠ 0 := (sub_pos.2 h5).ne'
    have h8 := hasDerivAt_tan h2
    have h9 := ((((((h8.const_add 1).log h6).sub ((h8.const_sub 1).log h7)).const_mul
      (1 / 2)).const_mul (c ^ 2)).add ((hasDerivAt_sin s).mul (hasDerivAt_cos s))).sub
      ((hasDerivAt_id s).const_mul (2 * c))
    refine h9.congr_deriv ?_
    have e1 : 1 / cos s ^ 2 / (1 + tan s) - -(1 / cos s ^ 2) / (1 - tan s)
        = 2 / cos (2 * s) := by
      have h10 : (1 + tan s) * (1 - tan s) * cos s ^ 2 = cos (2 * s) := by
        rw [← hsum, tan_eq_sin_div_cos]
        field_simp
        ring
      rw [← h10]
      field_simp
      ring
    rw [e1]
    field_simp
    rw [← hsum]
    ring
  have h2 : MonotoneOn f (Icc 0 θ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    rw [(hd s (interior_subset hs)).deriv]
    exact div_nonneg (sq_nonneg _) (hcos2 s (interior_subset hs)).le
  have h3 := h2 (left_mem_Icc.2 h0) (right_mem_Icc.2 h0) h0
  obtain ⟨h4, h5⟩ := htan θ (right_mem_Icc.2 h0)
  simp only [hf, tan_zero, add_zero, sub_zero, log_one, sub_self, mul_zero, sin_zero, zero_mul]
    at h3
  rw [artanh_eq_half_log ⟨by linarith, h5.le⟩, log_div (by positivity) (sub_pos.2 h5).ne']
  linarith

/-- **If `tan θ ≤ tanh X`, then `θ² tanh X ≤ sin² θ X`.** -/
theorem sq_mul_tanh_le {θ X : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) (h : tan θ ≤ tanh X) :
    θ ^ 2 * tanh X ≤ sin θ ^ 2 * X := by
  have hπ := pi_pos
  have ht := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have ht1 : tan θ < 1 := h.trans_lt (tanh_lt_one X)
  have hs := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have h2 : θ < π / 4 := by
    by_contra! h3
    have h4 : tan (π / 4) ≤ tan θ := by
      rcases h3.eq_or_lt with h5 | h5
      · rw [h5]
      · exact (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) h1 h5).le
    rw [tan_pi_div_four] at h4
    linarith
  set Y := artanh (tan θ) with hY
  have hYt : tanh Y = tan θ := tanh_artanh ⟨by linarith, ht1⟩
  have hY0 : 0 < Y := artanh_pos ⟨ht, ht1⟩
  have hYX : Y ≤ X := by
    rw [← strictMono_tanh'.le_iff_le, hYt]
    exact h
  have h3 : θ ^ 2 ≤ Y * (sin θ * cos θ) := by
    have h4 := two_mul_le h0.le h2 (sin θ * cos θ / θ)
    have hsc : 0 < sin θ * cos θ := mul_pos hs hc
    have e1 : 2 * (sin θ * cos θ / θ) * θ = 2 * (sin θ * cos θ) := by field_simp
    have e2 : (sin θ * cos θ / θ) ^ 2 * Y = sin θ * cos θ * (Y * (sin θ * cos θ) / θ ^ 2) := by
      field_simp
    rw [e1, ← hY, e2] at h4
    have h5 : 1 ≤ Y * (sin θ * cos θ) / θ ^ 2 := le_of_mul_le_mul_left (by linarith) hsc
    rwa [one_le_div (by positivity)] at h5
  have h4 := mul_tanh_le_mul_tanh hY0 hYX
  rw [hYt] at h4
  have hT : 0 < tanh X := ht.trans_le h
  calc θ ^ 2 * tanh X ≤ Y * (sin θ * cos θ) * tanh X := mul_le_mul_of_nonneg_right h3 hT.le
    _ = sin θ * cos θ * (Y * tanh X) := by ring
    _ ≤ sin θ * cos θ * (X * tan θ) := mul_le_mul_of_nonneg_left h4 (mul_pos hs hc).le
    _ = sin θ ^ 2 * X := by
      rw [tan_eq_sin_div_cos]
      field_simp

end PhysicsMath.Mathematics
