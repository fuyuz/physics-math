module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import PhysicsMath.Mathematics.MacdonaldImaginary

/-!
# The modified Bessel equation of order zero

`K₀(x) = ∫₀^∞ e^{-x cosh t} dt` is positive, `x K₀'(x) → -1` at zero, it decays exponentially, and
it is, up to a factor, the only solution of `f'' + f'/x - f = 0` on `(0, ∞)` that tends to zero.

## Main results
- `macdonaldIm_zero_pos`, `tendsto_mul_macdonaldMoment_one`, `macdonaldIm_zero_le`
- `eq_const_mul_macdonald_of_tendsto`
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.Mathematics

private theorem integrableOn_cosh_exp {x : ℝ} (hx : 0 < x) (n : ℕ) :
    IntegrableOn (fun t => cosh t ^ n * exp (-(x * cosh t))) (Ioi 0) := by
  refine (integrableOn_macdonald 0 n hx).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [zero_mul, cos_zero, mul_one]

private theorem macdonaldMoment_zero_eq (n : ℕ) (x : ℝ) :
    macdonaldMoment 0 n x = ∫ t in Ioi 0, cosh t ^ n * exp (-(x * cosh t)) := by
  simp only [macdonaldMoment, zero_mul, cos_zero, mul_one]

theorem macdonaldIm_zero_pos {x : ℝ} (hx : 0 < x) : 0 < macdonaldIm 0 x := by
  have hi := integrableOn_cosh_exp hx 0
  simp only [pow_zero, one_mul] at hi
  rw [macdonaldIm, macdonaldMoment_zero_eq]
  simp only [pow_zero, one_mul]
  have : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioi]
    exact ENNReal.top_ne_zero⟩
  exact integral_exp_pos hi

/-- `K₀` decays exponentially. -/
theorem macdonaldIm_zero_le {x : ℝ} (hx : 1 ≤ x) :
    macdonaldIm 0 x ≤ macdonaldIm 0 1 * exp (-(x - 1)) := by
  have h := norm_macdonaldMoment_le 0 0 hx
  refine (le_norm_self _).trans (h.trans_eq ?_)
  rw [macdonaldIm, macdonaldMoment_zero_eq]

/-- **The singularity at zero**: `x K₁(x) → 1`, where `K₁ = -K₀'`. -/
theorem tendsto_mul_macdonaldMoment_one :
    Tendsto (fun x => x * macdonaldMoment 0 1 x) (𝓝[>] 0) (𝓝 1) := by
  have key : ∀ x : ℝ, 0 < x → exp (-x) ≤ x * macdonaldMoment 0 1 x ∧
      x * macdonaldMoment 0 1 x ≤ exp (-x) + x := by
    intro x hx
    -- `cosh t = sinh t + e^(-t)`
    have hF : ∀ t : ℝ, HasDerivAt (fun t => -(exp (-(x * cosh t))) / x)
        (sinh t * exp (-(x * cosh t))) t := by
      intro t
      refine ((((hasDerivAt_cosh t).const_mul x).neg.exp).neg.div_const x).congr_deriv ?_
      simp only [Pi.neg_apply]
      have := hx.ne'
      field_simp
    have hlim : Tendsto (fun t => -(exp (-(x * cosh t))) / x) atTop (𝓝 0) := by
      have h1 : Tendsto cosh atTop atTop := by
        refine tendsto_atTop_mono (fun t => ?_) (tendsto_exp_atTop.atTop_div_const two_pos)
        rw [cosh_eq]
        have := exp_pos (-t)
        linarith
      have h2 : Tendsto (fun t => exp (-(x * cosh t))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp (h1.const_mul_atTop hx)
      simpa using h2.neg.div_const x
    have hs : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ sinh t * exp (-(x * cosh t)) := fun t ht =>
      mul_nonneg (sinh_nonneg_iff.2 (le_of_lt ht)) (exp_pos _).le
    have hsi := integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hF t) hs hlim
    have hsv : ∫ t in Ioi 0, sinh t * exp (-(x * cosh t)) = exp (-x) / x := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hF t) hs hlim, cosh_zero, mul_one]
      ring
    have hc := integrableOn_cosh_exp hx 1
    simp only [pow_one] at hc
    have hrest : IntegrableOn (fun t => exp (-t) * exp (-(x * cosh t))) (Ioi 0) := by
      refine (hc.sub hsi).congr_fun (fun t _ => ?_) measurableSet_Ioi
      rw [Pi.sub_apply, ← sub_mul, cosh_sub_sinh]
    have hsum : macdonaldMoment 0 1 x = exp (-x) / x
        + ∫ t in Ioi 0, exp (-t) * exp (-(x * cosh t)) := by
      rw [macdonaldMoment_zero_eq, ← hsv, ← integral_add hsi hrest]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have e : sinh t + exp (-t) = cosh t := by
        rw [← cosh_sub_sinh]
        ring
      rw [pow_one, ← add_mul, e]
    have h0 : 0 ≤ ∫ t in Ioi 0, exp (-t) * exp (-(x * cosh t)) :=
      setIntegral_nonneg measurableSet_Ioi fun t _ => (mul_pos (exp_pos _) (exp_pos _)).le
    have h1 : ∫ t in Ioi 0, exp (-t) * exp (-(x * cosh t)) ≤ 1 := by
      refine (setIntegral_mono_on hrest (integrableOn_exp_neg_Ioi 0) measurableSet_Ioi
        fun t _ => ?_).trans_eq (by rw [integral_exp_neg_Ioi_zero])
      refine mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.2 ?_)
      exact neg_nonpos.2 (mul_nonneg hx.le (cosh_pos t).le)
    have e : x * macdonaldMoment 0 1 x
        = exp (-x) + x * ∫ t in Ioi 0, exp (-t) * exp (-(x * cosh t)) := by
      rw [hsum, mul_add, mul_div_cancel₀ _ hx.ne']
    rw [e]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hx.le h0),
      add_le_add le_rfl (mul_le_of_le_one_right hx.le h1)⟩
  have hl : Tendsto (fun x : ℝ => exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt (fun x : ℝ => exp (-x)) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun x : ℝ => exp (-x) + x) (𝓝[>] 0) (𝓝 1) := by
    simpa using hl.add (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with x hx
  exacts [(key x hx).1, (key x hx).2]

/-- A solution that vanishes at `1` and at infinity has no positive values beyond `1`. -/
private theorem le_zero_of_tendsto {g g' : ℝ → ℝ} (hg : ∀ x, 0 < x → HasDerivAt g (g' x) x)
    (hg' : ∀ x, 0 < x → HasDerivAt g' (g x - g' x / x) x) (h1 : g 1 = 0)
    (hlim : Tendsto g atTop (𝓝 0)) {x : ℝ} (hx : 1 ≤ x) : g x ≤ 0 := by
  by_contra h
  rw [not_le] at h
  have hx1 : 1 < x := hx.lt_of_ne fun e => by
    rw [← e, h1] at h
    exact lt_irrefl _ h
  obtain ⟨b, hb, hbx⟩ := ((hlim.eventually_lt_const h).and (eventually_gt_atTop x)).exists
  have hc : ContinuousOn g (Icc 1 b) := fun y hy =>
    (hg y (one_pos.trans_le hy.1)).continuousAt.continuousWithinAt
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (hx1.trans hbx).le) hc
  have hxm : g x ≤ g m := hmax ⟨hx, hbx.le⟩
  have hm1 : 1 < m := hm.1.lt_of_ne fun e => by
    rw [← e, h1] at hxm
    exact absurd (h.trans_le hxm) (lt_irrefl _)
  have hmb : m < b := hm.2.lt_of_ne fun e => by
    rw [e] at hxm
    exact absurd (hb.trans_le hxm) (lt_irrefl _)
  have hm0 : 0 < m := one_pos.trans hm1
  have hloc : IsLocalMax g m := hmax.isLocalMax (Icc_mem_nhds hm1 hmb)
  have hd0 : g' m = 0 := hloc.hasDerivAt_eq_zero (hg m hm0)
  have hderiv : deriv g =ᶠ[𝓝 m] g' := by
    filter_upwards [Ioi_mem_nhds hm0] with y hy using (hg y hy).deriv
  have h2 : deriv (deriv g) m = g m := by
    rw [hderiv.deriv_eq, (hg' m hm0).deriv, hd0, zero_div, sub_zero]
  have hgm : 0 < g m := h.trans_le hxm
  have hmin : IsLocalMin g m := isLocalMin_of_deriv_deriv_pos (h2 ▸ hgm)
    (by rw [(hg m hm0).deriv, hd0]) (hg m hm0).continuousAt
  have hconst : g =ᶠ[𝓝 m] fun _ => g m := by
    filter_upwards [hloc, hmin] with y hy hy' using le_antisymm hy hy'
  have h3 : deriv (deriv g) m = 0 := by
    have : deriv g =ᶠ[𝓝 m] fun _ => 0 := by
      filter_upwards [hconst.eventuallyEq_nhds] with y hy
      rw [hy.deriv_eq, deriv_const]
    rw [this.deriv_eq, deriv_const]
  rw [h2] at h3
  exact hgm.ne' h3

/-- **The only solution that vanishes at infinity** is a multiple of `K₀`. -/
theorem eq_const_mul_macdonald_of_tendsto {f f' : ℝ → ℝ}
    (hf : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 < x → HasDerivAt f' (f x - f' x / x) x) (hlim : Tendsto f atTop (𝓝 0)) :
    ∀ x, 0 < x → f x = f 1 / macdonaldIm 0 1 * macdonaldIm 0 x := by
  set c := f 1 / macdonaldIm 0 1 with hc
  set g : ℝ → ℝ := fun x => f x - c * macdonaldIm 0 x with hg
  set g' : ℝ → ℝ := fun x => f' x - c * -macdonaldMoment 0 1 x with hg'
  have hgd : ∀ x, 0 < x → HasDerivAt g (g' x) x := fun x hx =>
    (hf x hx).sub ((hasDerivAt_macdonaldIm 0 hx).const_mul c)
  have hgd' : ∀ x, 0 < x → HasDerivAt g' (g x - g' x / x) x := by
    intro x hx
    refine ((hf' x hx).sub ((hasDerivAt_macdonaldMoment 0 1 hx).neg.const_mul c)).congr_deriv ?_
    have h := macdonaldIm_ode 0 hx
    rw [zero_pow two_ne_zero, zero_div, zero_sub] at h
    have h2 : macdonaldMoment 0 2 x = macdonaldIm 0 x + macdonaldMoment 0 1 x / x := by
      rw [neg_div] at h
      linear_combination h
    simp only [hg, hg']
    rw [h2]
    ring
  have hg1 : g 1 = 0 := by
    simp only [hg, hc]
    rw [div_mul_cancel₀ _ (macdonaldIm_zero_pos one_pos).ne', sub_self]
  have hglim : Tendsto g atTop (𝓝 0) := by
    simpa using hlim.sub ((tendsto_macdonaldIm_atTop 0).const_mul c)
  have hright : ∀ x, 1 ≤ x → g x = 0 := by
    intro x hx
    refine le_antisymm (le_zero_of_tendsto hgd hgd' hg1 hglim hx) (neg_nonpos.1 ?_)
    refine le_zero_of_tendsto (g := fun x => -g x) (g' := fun x => -g' x)
      (fun y hy => (hgd y hy).neg) (fun y hy => (hgd' y hy).neg.congr_deriv (by ring))
      (by rw [hg1, neg_zero]) (by simpa using hglim.neg) hx
  have hg'1 : g' 1 = 0 := by
    have h1 := (hgd 1 one_pos).hasDerivWithinAt (s := Ici 1)
    have h2 : HasDerivWithinAt g 0 (Ici 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (0 : ℝ)).congr (fun y hy => hright y hy) hg1
    exact (uniqueDiffOn_Ici (1 : ℝ) 1 self_mem_Ici).eq_deriv _ h1 h2
  -- towards zero: the energy `g² + g'²` grows at most exponentially
  have hleft : ∀ x, 0 < x → x ≤ 1 → g x = 0 := by
    intro a ha ha1
    set K : ℝ := 2 + 2 / a with hK
    set W : ℝ → ℝ := fun x => (g x ^ 2 + g' x ^ 2) * exp (K * x) with hW
    have hWd : ∀ x ∈ Icc a 1, HasDerivAt W
        ((2 * g x * g' x + 2 * g' x * (g x - g' x / x)
          + K * (g x ^ 2 + g' x ^ 2)) * exp (K * x)) x := by
      intro x hx
      have hx0 : 0 < x := ha.trans_le hx.1
      refine ((((hgd x hx0).pow 2).add ((hgd' x hx0).pow 2)).mul
        ((hasDerivAt_id' x).const_mul K).exp).congr_deriv ?_
      simp only [Pi.add_apply, Pi.pow_apply]
      push_cast
      ring
    have hmono : MonotoneOn W (Icc a 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a 1)
        (fun x hx => (hWd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hWd x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
      have hx' := interior_subset hx
      have hx0 : 0 < x := ha.trans_le hx'.1
      refine mul_nonneg ?_ (exp_pos _).le
      have h1 : g' x ^ 2 / x ≤ g' x ^ 2 / a :=
        div_le_div_of_nonneg_left (sq_nonneg _) ha hx'.1
      have h2 : 2 * g' x * (g x - g' x / x) = 2 * g x * g' x - 2 * (g' x ^ 2 / x) := by ring
      have h3 : K * (g x ^ 2 + g' x ^ 2)
          = 2 * g x ^ 2 + 2 * g' x ^ 2 + 2 * (g x ^ 2 / a) + 2 * (g' x ^ 2 / a) := by
        rw [hK]
        ring
      have h4 : 0 ≤ g x ^ 2 / a := div_nonneg (sq_nonneg _) ha.le
      nlinarith [sq_nonneg (g x + g' x)]
    have h := hmono (left_mem_Icc.2 ha1) (right_mem_Icc.2 ha1) ha1
    have h1 : W 1 = 0 := by simp only [hW, hg1, hg'1]; ring
    rw [h1] at h
    have h2 : g a ^ 2 + g' a ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_left h (exp_pos _)
    have h3 : g a ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (g' a)]) (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.1 h3
  intro x hx
  have : g x = 0 := (le_total x 1).elim (hleft x hx) (hright x)
  exact sub_eq_zero.1 this

end PhysicsMath.Mathematics
