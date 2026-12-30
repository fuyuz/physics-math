module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The time of escape from a repelling fixed point

An orbit that starts at `x` near a fixed point `p` of a map `g` with `|g' p| > 1` needs
`-log |x - p| / log |g' p|` steps, up to a relative error that tends to `0`, to leave a fixed
neighbourhood of `p`. The leading behaviour depends only on the derivative at `p`, not on the
neighbourhood. Pure mathematics; no physical assumption is used.

## Main definitions
- `escapeTime g p δ x`: the first `n` with `δ < |g^[n] x - p|`

## Main results
- `exists_radius_tendsto_escapeTime`: the asymptotics for all small neighbourhoods
- `tendsto_escapeTime_of_le`: a larger neighbourhood that is reached in a bounded number of
  further steps gives the same asymptotics
-/

@[expose] public section

open Filter Function Real Set
open scoped Topology

namespace PhysicsMath.Mathematics

variable {g : ℝ → ℝ} {p Λ δ x : ℝ}

/-- The number of steps after which the orbit of `x` has left the neighbourhood of radius `δ` of
`p`. It is `0` also if the orbit never leaves. -/
noncomputable def escapeTime (g : ℝ → ℝ) (p δ x : ℝ) : ℕ := sInf {n | δ < |g^[n] x - p|}

theorem lt_abs_iterate_escapeTime (h : ∃ n, δ < |g^[n] x - p|) :
    δ < |g^[escapeTime g p δ x] x - p| :=
  Nat.sInf_mem (s := {n | δ < |g^[n] x - p|}) h

theorem escapeTime_le {n : ℕ} (h : δ < |g^[n] x - p|) : escapeTime g p δ x ≤ n := Nat.sInf_le h

theorem abs_iterate_le_of_lt_escapeTime {n : ℕ} (h : n < escapeTime g p δ x) :
    |g^[n] x - p| ≤ δ :=
  not_lt.1 (Nat.notMem_of_lt_sInf h)

private theorem pow_mul_le_iterate {c r : ℝ} (hc : 0 ≤ c)
    (hg : ∀ y, |y - p| ≤ r → c * |y - p| ≤ |g y - p|) {n : ℕ}
    (h : ∀ k < n, |g^[k] x - p| ≤ r) : c ^ n * |x - p| ≤ |g^[n] x - p| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih fun k hk => h k (hk.trans n.lt_succ_self)) hc).trans
      (hg _ (h n n.lt_succ_self))

private theorem iterate_le_pow_mul {c r : ℝ} (hc : 0 ≤ c)
    (hg : ∀ y, |y - p| ≤ r → |g y - p| ≤ c * |y - p|) {n : ℕ}
    (h : ∀ k < n, |g^[k] x - p| ≤ r) : |g^[n] x - p| ≤ c ^ n * |x - p| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact (hg _ (h n n.lt_succ_self)).trans
      (mul_le_mul_of_nonneg_left (ih fun k hk => h k (hk.trans n.lt_succ_self)) hc)

/-- An orbit that expands by the factor `c` within the radius `r` leaves the radius `δ ≤ r` after
at most `K` steps if it starts farther than `ρ` from `p`, where `δ < c^K ρ`. -/
private theorem exists_le_lt_iterate {c r ρ : ℝ} (hc : 0 ≤ c)
    (hg : ∀ y, |y - p| ≤ r → c * |y - p| ≤ |g y - p|) (hδ : δ ≤ r) {K : ℕ} (hK : δ < c ^ K * ρ)
    {y : ℝ} (hy : ρ ≤ |y - p|) : ∃ k ≤ K, δ < |g^[k] y - p| := by
  by_contra! h
  have h1 := pow_mul_le_iterate (x := y) hc hg (n := K) fun k hk => (h k hk.le).trans hδ
  exact absurd ((h1.trans (h K le_rfl)).trans_lt hK)
    (not_lt.2 (mul_le_mul_of_nonneg_left hy (pow_nonneg hc K)))

private theorem eventually_bounds (hp : g p = p) (hg : HasDerivAt g Λ p) {c C : ℝ}
    (hc : c < |Λ|) (hC : |Λ| < C) :
    ∃ r > 0, ∀ y, |y - p| ≤ r → c * |y - p| ≤ |g y - p| ∧ |g y - p| ≤ C * |y - p| := by
  have h := (hasDerivAt_iff_isLittleO.1 hg).def
    (show 0 < min (|Λ| - c) (C - |Λ|) from lt_min (sub_pos.2 hc) (sub_pos.2 hC))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨r / 2, half_pos hr, fun y hy => ?_⟩
  have h1 := hball (show dist y p < r by rw [Real.dist_eq]; linarith)
  rw [hp, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at h1
  have h2 := abs_sub_abs_le_abs_sub (g y - p) ((y - p) * Λ)
  have h3 := abs_sub_abs_le_abs_sub ((y - p) * Λ) (g y - p)
  rw [abs_sub_comm ((y - p) * Λ)] at h3
  rw [abs_mul] at h2 h3
  have h4 := mul_le_mul_of_nonneg_right (min_le_left (|Λ| - c) (C - |Λ|)) (abs_nonneg (y - p))
  have h5 := mul_le_mul_of_nonneg_right (min_le_right (|Λ| - c) (C - |Λ|)) (abs_nonneg (y - p))
  constructor <;> linarith

private theorem tendsto_neg_log_abs_sub (p : ℝ) :
    Tendsto (fun x => -log |x - p|) (𝓝[≠] p) atTop := by
  refine tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp ?_)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun x => |x - p|) (𝓝 p) (𝓝 |p - p|) :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).tendsto p
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact abs_pos.2 (sub_ne_zero.2 hx)

/-- **The escape time from a repelling fixed point**: for all small radii `δ`, every orbit that
starts at `x ≠ p` near `p` leaves the neighbourhood, and the number of steps divided by
`-log |x - p|` tends to `1 / log |g' p|`. -/
theorem exists_radius_tendsto_escapeTime (hp : g p = p) (hg : HasDerivAt g Λ p) (hΛ : 1 < |Λ|) :
    ∃ r > 0, ∀ δ ∈ Ioc 0 r,
      (∀ x, x ≠ p → |x - p| ≤ δ → ∃ n, δ < |g^[n] x - p|)
        ∧ Tendsto (fun x => escapeTime g p δ x / -log |x - p|) (𝓝[≠] p)
          (𝓝 (log |Λ|)⁻¹) := by
  obtain ⟨c₀, hc₀, hc₀Λ⟩ := exists_between hΛ
  have hc₀0 : 0 ≤ c₀ := zero_le_one.trans hc₀.le
  obtain ⟨r, hr, hbound⟩ := eventually_bounds hp hg hc₀Λ (lt_add_one _)
  refine ⟨r, hr, fun δ ⟨hδ, hδr⟩ => ?_⟩
  have hexp : ∀ y, |y - p| ≤ r → c₀ * |y - p| ≤ |g y - p| := fun y hy => (hbound y hy).1
  have hesc : ∀ x, x ≠ p → ∃ n, δ < |g^[n] x - p| := fun x hx => by
    have hx0 : 0 < |x - p| := abs_pos.2 (sub_ne_zero.2 hx)
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (δ / |x - p|) hc₀
    obtain ⟨k, -, hk⟩ := exists_le_lt_iterate hc₀0 hexp hδr ((div_lt_iff₀ hx0).1 hK) le_rfl
    exact ⟨k, hk⟩
  refine ⟨fun x hx _ => hesc x hx, ?_⟩
  have hL := tendsto_neg_log_abs_sub p
  have hlog : ContinuousAt (fun e => (log (|Λ| + e))⁻¹) 0 :=
    ((continuousAt_const.add continuousAt_id).log (by simpa using (zero_lt_one.trans hΛ).ne')).inv₀
      (by simpa using (log_pos hΛ).ne')
  -- the estimates with the factors `|Λ| ∓ e`
  have key : ∀ e, 0 < e → 1 < |Λ| - e →
      ∃ C D : ℝ, ∀ᶠ x in 𝓝[≠] p,
        (C + -log |x - p|) / log (|Λ| + e) ≤ escapeTime g p δ x
          ∧ (escapeTime g p δ x : ℝ) ≤ D + (C + -log |x - p|) / log (|Λ| - e) := by
    intro e he he1
    obtain ⟨r', hr', hbound'⟩ := eventually_bounds hp hg (c := |Λ| - e) (C := |Λ| + e)
      (by linarith) (by linarith)
    set s := min r' δ with hs
    have hs0 : 0 < s := lt_min hr' hδ
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (δ / s) hc₀
    refine ⟨log s, 1 + K, ?_⟩
    have hnear : ∀ᶠ x in 𝓝[≠] p, |x - p| < s := by
      refine mem_nhdsWithin_of_mem_nhds ?_
      filter_upwards [Metric.ball_mem_nhds p hs0] with x hx
      rwa [Metric.mem_ball, Real.dist_eq] at hx
    filter_upwards [hnear, self_mem_nhdsWithin] with x hxs hx
    have hx0 : 0 < |x - p| := abs_pos.2 (sub_ne_zero.2 hx)
    have hN := lt_abs_iterate_escapeTime (hesc x hx)
    have hMex : ∃ n, s < |g^[n] x - p| :=
      (hesc x hx).imp fun n hn => (min_le_right _ _).trans_lt hn
    set M := escapeTime g p s x with hM
    have hMs : s < |g^[M] x - p| := lt_abs_iterate_escapeTime hMex
    have hbefore : ∀ k < M, |g^[k] x - p| ≤ s := fun k hk =>
      abs_iterate_le_of_lt_escapeTime hk
    have hbr : ∀ y, |y - p| ≤ s → |y - p| ≤ r' := fun y hy => hy.trans (min_le_left _ _)
    have hMN : M ≤ escapeTime g p δ x := escapeTime_le ((min_le_right _ _).trans_lt hN)
    have hNM : escapeTime g p δ x ≤ M + K := by
      obtain ⟨k, hk, h⟩ := exists_le_lt_iterate hc₀0 hexp hδr ((div_lt_iff₀ hs0).1 hK) hMs.le
      rw [← iterate_add_apply] at h
      exact (escapeTime_le h).trans (by lia)
    have hM0 : M ≠ 0 := fun h => by
      rw [h, iterate_zero_apply] at hMs
      exact absurd hMs (not_lt.2 hxs.le)
    have hup : s < (|Λ| + e) ^ M * |x - p| :=
      hMs.trans_le (iterate_le_pow_mul (by positivity)
        (fun y hy => (hbound' y (hbr y hy)).2) hbefore)
    have hlow : (|Λ| - e) ^ (M - 1) * |x - p| ≤ s :=
      (pow_mul_le_iterate (zero_le_one.trans he1.le) (fun y hy => (hbound' y (hbr y hy)).1)
        fun k hk => hbefore k (by lia)).trans (hbefore _ (by lia))
    have h1 := log_lt_log hs0 hup
    have h2 := log_le_log (mul_pos (pow_pos (by linarith) _) hx0) hlow
    rw [log_mul (pow_pos (by linarith) _).ne' hx0.ne', log_pow] at h1 h2
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hM0), Nat.cast_one] at h2
    have hl1 : 0 < log (|Λ| - e) := log_pos he1
    have hl2 : 0 < log (|Λ| + e) := log_pos (by linarith)
    constructor
    · refine le_trans ?_ (Nat.cast_le.2 hMN)
      rw [div_le_iff₀ hl2]; linarith
    · have h3 : (M : ℝ) - 1 ≤ (log s + -log |x - p|) / log (|Λ| - e) := by
        rw [le_div_iff₀ hl1]; linarith
      have h4 : (escapeTime g p δ x : ℝ) ≤ M + K := by exact_mod_cast hNM
      linarith
  -- the limit
  have hsmall : ∀ a b, a < (log |Λ|)⁻¹ → (log |Λ|)⁻¹ < b →
      ∃ e, 0 < e ∧ 1 < |Λ| - e ∧ a < (log (|Λ| + e))⁻¹ ∧ (log (|Λ| - e))⁻¹ < b := by
    intro a b ha hb
    have h0 : (log (|Λ| + 0))⁻¹ = (log |Λ|)⁻¹ := by rw [add_zero]
    have hm : Tendsto (fun e => (log (|Λ| - e))⁻¹) (𝓝 0) (𝓝 (log |Λ|)⁻¹) := by
      have h := hlog.tendsto.comp (show Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) by
        simpa using (continuous_neg (G := ℝ)).tendsto 0)
      simpa [comp_def, ← sub_eq_add_neg] using h
    have hpl := hlog.tendsto
    rw [h0] at hpl
    have h1 : ∀ᶠ e in 𝓝 (0 : ℝ), 1 < |Λ| - e := by
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < |Λ| - 1 by linarith)] with e he
      linarith
    have h := (h1.and ((hpl.eventually (lt_mem_nhds ha)).and
      (hm.eventually (gt_mem_nhds hb)))).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨e, ⟨h1, h2, h3⟩, he⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨e, he, h1, h2, h3⟩
  have hlim : ∀ C D l : ℝ,
      Tendsto (fun x => (D + (C + -log |x - p|) / l) / -log |x - p|) (𝓝[≠] p) (𝓝 l⁻¹) := by
    intro C D l
    have h := (((tendsto_const_nhds (x := D + C / l)).div_atTop hL).add
      (tendsto_const_nhds (x := l⁻¹)))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with x hx
    have : log |x - p| ≠ 0 := neg_ne_zero.1 hx.ne'
    field_simp
    ring
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨e, he, he1, h1, -⟩ := hsmall a ((log |Λ|)⁻¹ + 1) ha (lt_add_one _)
    obtain ⟨C, D, h⟩ := key e he he1
    filter_upwards [h, (hlim C 0 _).eventually (lt_mem_nhds h1),
      hL.eventually_gt_atTop 0] with x hx h2 hx0
    rw [zero_add] at h2
    exact h2.trans_le (div_le_div_of_nonneg_right hx.1 hx0.le)
  · obtain ⟨e, he, he1, -, h1⟩ := hsmall ((log |Λ|)⁻¹ - 1) b (sub_one_lt _) hb
    obtain ⟨C, D, h⟩ := key e he he1
    filter_upwards [h, (hlim C D _).eventually (gt_mem_nhds h1),
      hL.eventually_gt_atTop 0] with x hx h2 hx0
    exact (div_le_div_of_nonneg_right hx.2 hx0.le).trans_lt h2

/-- **The neighbourhood does not matter**: if, after leaving the radius `δ₀`, every orbit leaves
the radius `δ ≥ δ₀` within `K` further steps, both radii give the same asymptotics. -/
theorem tendsto_escapeTime_of_le {δ₀ l : ℝ} {K : ℕ} (hδ : δ₀ ≤ δ)
    (h : ∀ᶠ x in 𝓝[≠] p, ∃ k ≤ K, δ < |g^[k + escapeTime g p δ₀ x] x - p|)
    (h₀ : Tendsto (fun x => escapeTime g p δ₀ x / -log |x - p|) (𝓝[≠] p) (𝓝 l)) :
    Tendsto (fun x => escapeTime g p δ x / -log |x - p|) (𝓝[≠] p) (𝓝 l) := by
  have hL := tendsto_neg_log_abs_sub p
  have h₁ := h₀.add ((tendsto_const_nhds (x := (K : ℝ))).div_atTop hL)
  rw [add_zero] at h₁
  have hbounds : ∀ᶠ x in 𝓝[≠] p, escapeTime g p δ₀ x ≤ escapeTime g p δ x
      ∧ escapeTime g p δ x ≤ escapeTime g p δ₀ x + K := by
    filter_upwards [h] with x ⟨k, hk, hx⟩
    exact ⟨escapeTime_le (hδ.trans_lt (lt_abs_iterate_escapeTime ⟨_, hx⟩)),
      (escapeTime_le hx).trans (by lia)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ h₁ ?_ ?_
  · filter_upwards [hbounds, hL.eventually_gt_atTop 0] with x hx hx0
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 hx.1) hx0.le
  · filter_upwards [hbounds, hL.eventually_gt_atTop 0] with x hx hx0
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hx.2) hx0.le

end PhysicsMath.Mathematics
