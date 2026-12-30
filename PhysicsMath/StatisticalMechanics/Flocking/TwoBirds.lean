module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.StatisticalMechanics.Flocking.CuckerSmaleExistence

/-!
# Two birds on a line: when the flock breaks up

For two birds of Cucker and Smale on a line the difference `r` of the positions obeys
`r'' = -K ψ(|r|) r'`, so `r' + K ∫₀^r ψ` is constant. If the birds start apart, `r(0) ≥ 0`, and
move apart, `r'(0) > 0`, then they stay at a bounded distance exactly if
`r'(0) < K ∫_{r(0)}^∞ ψ`. For `ψ(r) = (1 + r²)^(-β)` with `β > 1/2` the integral is finite, so two
birds that are too fast lose each other: the condition `β ≤ 1/2` for unconditional flocking cannot
be dropped.

## Physical assumptions
Those of `CuckerSmale.lean`, for two birds on a line.

## Main results
- `relative_add_integral_eq`: the conserved quantity
- `bounded_iff`: **the distance stays bounded exactly if `r'(0) < K ∫_{r(0)}^R ψ` for some `R`**
- `exists_flock_unbounded`: for `β > 1/2` some flocks of two break up

## References
- F. Cucker, S. Smale, *Emergent Behavior in Flocks*, IEEE Trans. Autom. Control **52**, 852 (2007)
-/

@[expose] public section

open Finset Set Real MeasureTheory

namespace PhysicsMath.StatisticalMechanics.Flocking

variable {K : ℝ} {ψ : ℝ → ℝ} {x v : ℝ → Fin 2 → ℝ}

/-- The difference of the positions of two birds changes with the difference of the velocities,
and this is damped. -/
theorem IsCuckerSmale.hasDerivWithinAt_relative (h : IsCuckerSmale K ψ x v) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => x s 1 - x s 0) (v t 1 - v t 0) (Ici 0) t
      ∧ HasDerivWithinAt (fun s => v s 1 - v s 0)
        (-(K * ψ |x t 1 - x t 0|) * (v t 1 - v t 0)) (Ici 0) t := by
  refine ⟨(h.position t ht 1).sub (h.position t ht 0),
    ((h.velocity t ht 1).sub (h.velocity t ht 0)).congr_deriv ?_⟩
  simp only [alignment, Fin.sum_univ_two, sub_self,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, Real.norm_eq_abs, abs_sub_comm (x t 0)]
  ring

/-- **The conserved quantity** `r' + K ∫₀^r ψ(|s|) ds`. -/
theorem IsCuckerSmale.relative_add_integral_eq (h : IsCuckerSmale K ψ x v) (hψ : Continuous ψ)
    {t : ℝ} (ht : 0 ≤ t) :
    v t 1 - v t 0 + K * (∫ s in (0 : ℝ)..(x t 1 - x t 0), ψ |s|)
      = v 0 1 - v 0 0 + K * ∫ s in (0 : ℝ)..(x 0 1 - x 0 0), ψ |s| := by
  have hφ : Continuous fun s : ℝ => ψ |s| := hψ.comp continuous_abs
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun u => v u 1 - v u 0
      + K * ∫ y in (0 : ℝ)..(x u 1 - x u 0), ψ |y|) 0 (Ici 0) s := fun s hs => by
    have hr := h.hasDerivWithinAt_relative hs
    refine (hr.2.add ((((hφ.integral_hasStrictDerivAt 0 _).hasDerivAt).comp_hasDerivWithinAt s
      hr.1).const_mul K)).congr_deriv ?_
    ring
  exact constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t (right_mem_Icc.2 ht)

/-- Birds that move apart never stop doing so. -/
theorem IsCuckerSmale.relative_velocity_pos (h : IsCuckerSmale K ψ x v) (hK : 0 ≤ K) {M : ℝ}
    (hψM : ∀ r, 0 ≤ r → ψ r ≤ M) (h0 : 0 < v 0 1 - v 0 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < v t 1 - v t 0 := by
  set w : ℝ → ℝ := fun s => v s 1 - v s 0 with hw
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun u => w u ^ 2 * exp (2 * (K * M) * u))
      (2 * w s * (-(K * ψ |x s 1 - x s 0|) * w s) * exp (2 * (K * M) * s)
        + w s ^ 2 * (exp (2 * (K * M) * s) * (2 * (K * M)))) (Ici 0) s := fun s hs => by
    have he : HasDerivAt (fun u => exp (2 * (K * M) * u))
        (exp (2 * (K * M) * s) * (2 * (K * M))) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * (K * M))).exp
    exact (((h.hasDerivWithinAt_relative hs).2.fun_pow 2).mul
      he.hasDerivWithinAt).congr_deriv (by simp [hw])
  have mono : MonotoneOn (fun u => w u ^ 2 * exp (2 * (K * M) * u)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset) fun s _ => ?_
    have h1 : 0 ≤ 2 * K * (w s ^ 2 * exp (2 * (K * M) * s)) * (M - ψ |x s 1 - x s 0|) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hK)
        (mul_nonneg (sq_nonneg _) (exp_pos _).le))
        (sub_nonneg.2 (hψM _ (abs_nonneg _)))
    refine h1.trans_eq ?_
    ring
  have hne : ∀ s, 0 ≤ s → w s ≠ 0 := fun s hs c => by
    have h1 := mono self_mem_Ici hs hs
    simp only [c, zero_pow two_ne_zero, zero_mul, mul_zero, exp_zero, mul_one] at h1
    exact (pow_pos h0 2).not_ge h1
  by_contra hc
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht (f := w)
    (fun s hs => ((h.hasDerivWithinAt_relative hs.1).2.continuousWithinAt).mono
      Icc_subset_Ici_self) ⟨not_lt.1 hc, h0.le⟩
  exact hne s hs.1 hs0

/-- If the integral of the weight never reaches the initial velocity, the distance of two birds
grows without limit. -/
private theorem unbounded_of_integral_le {r w : ℝ → ℝ} {r₀ : ℝ} (hK : 0 < K) (hψ0 : ∀ r, 0 < ψ r)
    (hψ : AntitoneOn ψ (Ici 0)) (hr0 : 0 ≤ r₀) (hr00 : r 0 = r₀)
    (hrd : ∀ t, 0 ≤ t → HasDerivWithinAt r (w t) (Ici 0) t)
    (hi : ∀ a b : ℝ, IntervalIntegrable ψ volume a b)
    (vel : ∀ t, 0 ≤ t → w t = w 0 - K * ∫ s in r₀..r t, ψ s)
    (hc : ∀ R, K * ∫ s in r₀..R, ψ s ≤ w 0) {M : ℝ} (hM : ∀ t, 0 ≤ t → r t ≤ M) : False := by
  have hrc : ContinuousOn r (Ici 0) := fun t ht => (hrd t ht).continuousWithinAt
  have hMr : r₀ ≤ M := hr00 ▸ hM 0 le_rfl
  -- the velocity stays above a positive bound, so the distance grows without limit
  set c := K * ψ (M + 1) with hcdef
  have hc0 : 0 < c := mul_pos hK (hψ0 _)
  have low : ∀ t, 0 ≤ t → c ≤ w t := by
    intro t ht
    have htM : r t ≤ M := hM t ht
    have h1 := mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right zero_le_one)
        intervalIntegrable_const (hi M (M + 1)) (f := fun _ => ψ (M + 1)) fun s hs =>
          hψ (mem_Ici.2 (hr0.trans (hMr.trans hs.1)))
            (mem_Ici.2 (by linarith)) hs.2) hK.le
    rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul, ← hcdef] at h1
    have h2 : ∫ s in M..(M + 1), ψ s ≤ ∫ s in r t..(M + 1), ψ s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi (r t) M) (hi M (M + 1))]
      exact le_add_of_nonneg_left
        (intervalIntegral.integral_nonneg htM fun s _ => (hψ0 _).le)
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hi r₀ (r t))
      (hi (r t) (M + 1))
    have h4 := mul_le_mul_of_nonneg_left h2 hK.le
    have h5 : K * ∫ s in r₀..(M + 1), ψ s ≤ w 0 := hc (M + 1)
    rw [← h3, mul_add] at h5
    rw [vel t ht]
    linarith
  set T := (M - r₀ + 1) / c with hT
  have hT0 : 0 ≤ T := div_nonneg (by linarith) hc0.le
  have grow : c * (T - 0) ≤ r T - r 0 :=
    (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv hrc
      (fun t ht => ((hrd t (interior_subset ht)).hasDerivAt
        (mem_interior_iff_mem_nhds.1 ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [((hrd t (interior_subset ht)).hasDerivAt
          (mem_interior_iff_mem_nhds.1 ht)).deriv]
        exact low t (interior_subset ht)) 0 self_mem_Ici T hT0 hT0
  rw [sub_zero, hT, mul_div_cancel₀ _ hc0.ne', hr00] at grow
  have h1 : r T ≤ M := hM T hT0
  linarith

/-- **Two birds on a line stay together exactly if they are slow enough**: with `r(0) ≥ 0` and
`r'(0) > 0` the distance `r` stays bounded if and only if `r'(0) < K ∫_{r(0)}^R ψ` for some `R`,
that is, if `r'(0) < K ∫_{r(0)}^∞ ψ`. -/
theorem IsCuckerSmale.bounded_iff (h : IsCuckerSmale K ψ x v) (hK : 0 < K) (hψc : Continuous ψ)
    (hψ0 : ∀ r, 0 < ψ r) (hψ : AntitoneOn ψ (Ici 0)) (hr0 : 0 ≤ x 0 1 - x 0 0)
    (hv0 : 0 < v 0 1 - v 0 0) :
    (∃ M, ∀ t, 0 ≤ t → x t 1 - x t 0 ≤ M)
      ↔ ∃ R, v 0 1 - v 0 0 < K * ∫ s in (x 0 1 - x 0 0)..R, ψ s := by
  set r : ℝ → ℝ := fun t => x t 1 - x t 0 with hr
  set w : ℝ → ℝ := fun t => v t 1 - v t 0 with hw
  set r₀ := r 0
  have hwpos : ∀ t, 0 ≤ t → 0 < w t := fun t ht =>
    h.relative_velocity_pos hK.le (M := ψ 0) (fun s hs => hψ self_mem_Ici hs hs) hv0 ht
  have hrd : ∀ t, 0 ≤ t → HasDerivWithinAt r (w t) (Ici 0) t := fun t ht =>
    (h.hasDerivWithinAt_relative ht).1
  have hrc : ContinuousOn r (Ici 0) := fun t ht => (hrd t ht).continuousWithinAt
  have hmono : MonotoneOn r (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hrc
      (fun t ht => (hrd t (interior_subset ht)).mono interior_subset)
      fun t ht => (hwpos t (interior_subset ht)).le
  have hge : ∀ t, 0 ≤ t → r₀ ≤ r t := fun t ht => hmono self_mem_Ici ht ht
  have hi : ∀ a b : ℝ, IntervalIntegrable ψ volume a b := fun a b => hψc.intervalIntegrable a b
  -- on the positive half line the conserved quantity gives the velocity
  have vel : ∀ t, 0 ≤ t → w t = w 0 - K * ∫ s in r₀..r t, ψ s := by
    intro t ht
    have e := h.relative_add_integral_eq hψc ht
    have hφ : ∀ a b : ℝ, IntervalIntegrable (fun s => ψ |s|) volume a b := fun a b =>
      (hψc.comp continuous_abs).intervalIntegrable a b
    have h1 := intervalIntegral.integral_interval_sub_left (hφ 0 (r t)) (hφ 0 r₀)
    have h2 : ∫ s in r₀..r t, ψ |s| = ∫ s in r₀..r t, ψ s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (hge t ht)] at hs
      rw [abs_of_nonneg (hr0.trans hs.1)]
    rw [← h2, ← h1, mul_sub]
    simp only [hw, hr] at e ⊢
    linarith
  constructor
  · rintro ⟨M, hM⟩
    by_contra hc
    simp only [not_exists, not_lt] at hc
    exact unbounded_of_integral_le (r := r) (w := w) hK hψ0 hψ hr0 rfl hrd hi vel hc hM
  · rintro ⟨R, hR⟩
    refine ⟨R, fun t ht => ?_⟩
    change r t ≤ R
    by_contra hc
    rw [not_le] at hc
    have h1 : ∫ s in r₀..R, ψ s ≤ ∫ s in r₀..r t, ψ s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi r₀ R) (hi R (r t))]
      exact le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg hc.le fun s _ => (hψ0 _).le)
    have h2 := mul_le_mul_of_nonneg_left h1 hK.le
    have h3 := vel t ht
    have h4 := hwpos t ht
    change w 0 < K * ∫ s in r₀..R, ψ s at hR
    linarith

/-- For `β > 1/2` the integral of the weight of Cucker and Smale is bounded. -/
theorem integral_communicationWeight_le {β : ℝ} (hβ : 1 / 2 < β) {R : ℝ} (hR : 0 ≤ R) :
    ∫ s in (0 : ℝ)..R, communicationWeight β s ≤ 2 ^ β / (2 * β - 1) := by
  have hβ0 : 0 ≤ β := by linarith
  have hle : ∀ s ∈ Icc 0 R, communicationWeight β s ≤ 2 ^ β * (1 + s) ^ (-(2 * β)) := by
    intro s hs
    have h1 : 0 < 1 + s := by linarith [hs.1]
    have h2 : (1 + s) ^ 2 / 2 ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg (s - 1)]
    refine (rpow_le_rpow_of_nonpos (by positivity) h2 (neg_nonpos.2 hβ0)).trans_eq ?_
    rw [div_rpow (sq_nonneg _) zero_le_two, rpow_neg zero_le_two, div_inv_eq_mul, mul_comm,
      ← rpow_natCast (1 + s) 2, ← rpow_mul h1.le]
    congr 2
    push_cast
    ring
  have hcont : ContinuousOn (fun s : ℝ => 2 ^ β * (1 + s) ^ (-(2 * β))) (uIcc 0 R) := by
    rw [uIcc_of_le hR]
    exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
      fun s hs => Or.inl (show (0 : ℝ) < 1 + s by linarith [hs.1]).ne')
  refine (intervalIntegral.integral_mono_on hR
    ((continuous_communicationWeight β).intervalIntegrable _ _) hcont.intervalIntegrable
    hle).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun s : ℝ => s ^ (-(2 * β))), add_zero,
    integral_rpow (Or.inr ⟨by linarith, by
      rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 + R)]
      exact fun c => by linarith [c.1]⟩), one_rpow, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg zero_le_two _)
  have h1 : 0 ≤ (1 + R) ^ (-(2 * β) + 1) := rpow_nonneg (by linarith) _
  have h2 : -(2 * β) + 1 = -(2 * β - 1) := by ring
  rw [h2] at h1 ⊢
  rw [inv_neg, mul_neg, ← neg_mul, neg_sub]
  exact mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) (by linarith)

/-- **For `β > 1/2` flocks can break up**: two birds that start at the same place with a large
enough velocity difference get arbitrarily far apart. -/
theorem exists_flock_unbounded (hK : 0 < K) {β : ℝ} (hβ : 1 / 2 < β) :
    ∃ x v : ℝ → Fin 2 → ℝ, IsCuckerSmale K (communicationWeight β) x v
      ∧ ∀ M, ∃ t, 0 ≤ t ∧ M < x t 1 - x t 0 := by
  have hβ0 : 0 ≤ β := by linarith
  set w₀ := K * (2 ^ β / (2 * β - 1)) + 1 with hw₀
  have hw0 : 0 < w₀ := by
    have : 0 < 2 * β - 1 := by linarith
    positivity
  obtain ⟨x, v, hx, hv, h⟩ := exists_isCuckerSmale_communicationWeight (ι := Fin 2) (E := ℝ)
    hK.le hβ0 (fun _ => 0) ![0, w₀]
  refine ⟨x, v, h, fun M => ?_⟩
  have hb := h.bounded_iff hK (continuous_communicationWeight β) (communicationWeight_pos β)
    (antitoneOn_communicationWeight hβ0) (by simp [hx]) (by simpa [hv] using hw0)
  have hn : ¬ ∃ M, ∀ t, 0 ≤ t → x t 1 - x t 0 ≤ M := by
    rw [hb]
    rintro ⟨R, hR⟩
    simp only [hx, hv, sub_self, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] at hR
    have hle : ∫ s in (0 : ℝ)..R, communicationWeight β s ≤ 2 ^ β / (2 * β - 1) := by
      rcases le_total 0 R with h0 | h0
      · exact integral_communicationWeight_le hβ h0
      · rw [intervalIntegral.integral_symm]
        refine (neg_nonpos.2 (intervalIntegral.integral_nonneg h0 fun s _ =>
          (communicationWeight_pos β s).le)).trans (div_nonneg (rpow_nonneg zero_le_two _)
            (by linarith))
    have := mul_le_mul_of_nonneg_left hle hK.le
    linarith
  simp only [not_exists, not_forall, not_le, exists_prop] at hn
  exact hn M

end PhysicsMath.StatisticalMechanics.Flocking
