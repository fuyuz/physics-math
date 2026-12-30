module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Relativity.BlackHoles.Horizons.EddingtonFinkelstein

/-!
# Nothing escapes a black hole

In Eddington–Finkelstein coordinates a causal curve towards the future with the velocity `u` has
`2 u^v u^r ≤ f u^v u^v`. So where `f ≤ 0` the radius cannot increase, and a curve that starts at or
below a radius `r_h` with `f(r_h) ≤ 0` never gets above it. Inside a Schwarzschild black hole the
proper time of every curve is at most `π r_s / 2` (in units of length, `c τ`).

The direction towards the future is that of the null vector `-∂_r`: a causal vector `u` is future
directed if `g(u, -∂_r) = u^v ≥ 0` and, where `u^v = 0` (then `u` is a multiple of `∂_r`), if it
points inwards, `u^r ≤ 0`. Where `f > 0` this is the direction in which `x⁰ = v - r_*(r)` increases
(`future_iff_of_pos`).

## Physical assumptions
- Signals move on causal curves: matter and light do not move faster than light.

## Inputs
The form of the metric (`eddingtonMatrix`) and the time orientation, by which the region `f < 0`
is a black hole and not a white hole. No field equation is used.

## Main definitions
- `IsFutureCausalEddingtonOn`

## Main results
- `future_iff_of_pos`
- `IsFutureCausalEddingtonOn.radius_le_of_nonpos`: **nothing escapes**
- `IsFutureCausalEddingtonOn.antitoneOn_radius`
- `IsFutureCausalEddingtonOn.properTime_le`: **the end is near**, `c τ ≤ π r_s / 2`

## References
- D. Finkelstein, *Past-Future Asymmetry of the Gravitational Field of a Point Particle*,
  Phys. Rev. 110, 965 (1958)
-/

@[expose] public section

open scoped Matrix ContDiff Topology
open Set MeasureTheory

namespace PhysicsMath.Relativity.BlackHoles

variable {f : ℝ → ℝ} {x v : ℝ → Fin 4 → ℝ} {l₁ l₂ rh rs : ℝ}

/-- The curve `x` with velocity `v` is **causal and future directed** on `s` in
Eddington–Finkelstein coordinates: it stays in the chart, `g(v, v) ≥ 0`, `v^v ≥ 0`, and `v^r ≤ 0`
where `v^v = 0`. -/
def IsFutureCausalEddingtonOn (f : ℝ → ℝ) (x v : ℝ → Fin 4 → ℝ) (s : Set ℝ) : Prop :=
  ∀ l ∈ s, x l ∈ eddingtonDomain ∧ HasDerivAt x (v l) l ∧
    0 ≤ v l ⬝ᵥ (eddingtonMatrix f (x l) *ᵥ v l) ∧ 0 ≤ v l 0 ∧ (v l 0 = 0 → v l 1 ≤ 0)

/-- The norm `g(u, u) = f u^v u^v - 2 u^v u^r - r² (u^θ u^θ + sin² θ u^φ u^φ)`. -/
theorem eddington_norm (f : ℝ → ℝ) (y u : Fin 4 → ℝ) :
    u ⬝ᵥ (eddingtonMatrix f y *ᵥ u)
      = f (y 1) * u 0 ^ 2 - 2 * u 0 * u 1
        - (y 1) ^ 2 * (u 2 ^ 2 + Real.sin (y 2) ^ 2 * u 3 ^ 2) := by
  simp [eddingtonMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

/-- **The time orientation outside the horizon**: for a causal vector where `f > 0`, the condition
for the future is that `u^t = u^v - u^r / f` is not negative. -/
theorem future_iff_of_pos {y u : Fin 4 → ℝ} (hf : 0 < f (y 1))
    (h : 0 ≤ u ⬝ᵥ (eddingtonMatrix f y *ᵥ u)) :
    (0 ≤ u 0 ∧ (u 0 = 0 → u 1 ≤ 0)) ↔ 0 ≤ u 0 - u 1 / f (y 1) := by
  rw [eddington_norm] at h
  have h' : 2 * u 0 * u 1 ≤ f (y 1) * u 0 ^ 2 := by
    have : 0 ≤ (y 1) ^ 2 * (u 2 ^ 2 + Real.sin (y 2) ^ 2 * u 3 ^ 2) := by positivity
    linarith
  rw [sub_nonneg, div_le_iff₀ hf]
  rcases lt_trichotomy (u 0) 0 with h0 | h0 | h0
  · refine ⟨fun hc => absurd hc.1 (not_le.2 h0), fun hc => ?_⟩
    exfalso
    have h1 : f (y 1) * u 0 ≤ 2 * u 1 := by
      by_contra hn
      nlinarith [mul_neg_of_neg_of_pos h0 (sub_pos.2 (not_le.1 hn))]
    nlinarith [mul_neg_of_neg_of_pos h0 hf]
  · simp [h0]
  · have h1 : 2 * u 1 ≤ f (y 1) * u 0 := by
      refine le_of_mul_le_mul_left ?_ h0
      linarith
    exact ⟨fun _ => by nlinarith [mul_pos h0 hf], fun _ => ⟨h0.le, fun h => absurd h h0.ne'⟩⟩

namespace IsFutureCausalEddingtonOn

variable {s : Set ℝ} {l : ℝ}

/-- **The causal condition**, `2 u^v u^r ≤ f u^v u^v`. -/
theorem two_mul_le (h : IsFutureCausalEddingtonOn f x v s) (hl : l ∈ s) :
    2 * v l 0 * v l 1 ≤ f (x l 1) * v l 0 ^ 2 := by
  have h1 := (h l hl).2.2.1
  rw [eddington_norm] at h1
  have : 0 ≤ (x l 1) ^ 2 * (v l 2 ^ 2 + Real.sin (x l 2) ^ 2 * v l 3 ^ 2) := by positivity
  linarith

/-- The radial velocity is at most `f u^v / 2`, the velocity of outgoing radial light. -/
theorem radial_le (h : IsFutureCausalEddingtonOn f x v s) (hl : l ∈ s) :
    v l 1 ≤ f (x l 1) * v l 0 / 2 := by
  rcases (h l hl).2.2.2.1.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, zero_div]
    exact (h l hl).2.2.2.2 h0.symm
  · refine le_of_mul_le_mul_left ?_ h0
    linear_combination (1 / 2 : ℝ) * h.two_mul_le hl

private theorem hasDerivAt_coord (h : IsFutureCausalEddingtonOn f x v s) (hl : l ∈ s)
    (i : Fin 4) : HasDerivAt (fun m => x m i) (v l i) l :=
  hasDerivAt_pi.1 (h l hl).2.1 i

private theorem continuousOn_coord (h : IsFutureCausalEddingtonOn f x v s) (i : Fin 4) :
    ContinuousOn (fun l => x l i) s := fun _ hl =>
  (h.hasDerivAt_coord hl i).continuousAt.continuousWithinAt

/-- **Nothing escapes**: a causal curve towards the future that starts at or below a radius `r_h`
with `f(r_h) ≤ 0` stays at or below `r_h`. -/
theorem radius_le_of_nonpos (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (h : IsFutureCausalEddingtonOn f x v (Icc l₁ l₂)) (hfh : f rh ≤ 0) (h0 : x l₁ 1 ≤ rh)
    (hl : l ∈ Icc l₁ l₂) : x l 1 ≤ rh := by
  by_contra hn
  rw [not_le] at hn
  have h1mem : l₁ ∈ Icc l₁ l₂ := left_mem_Icc.2 (hl.1.trans hl.2)
  have hrh : 0 < rh := (h l₁ h1mem).1.1.trans_le h0
  have hsub : Icc l₁ l ⊆ Icc l₁ l₂ := Icc_subset_Icc_right hl.2
  have hcont := (h.continuousOn_coord 1).mono hsub
  -- the last parameter value before `l` at which the radius is at most `r_h`
  set S : Set ℝ := Icc l₁ l ∩ (fun m => x m 1) ⁻¹' Iic rh with hS
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hSne : S.Nonempty := ⟨l₁, left_mem_Icc.2 hl.1, h0⟩
  set a := sSup S with ha
  have haS : a ∈ S := hSc.sSup_mem hSne
  have hal : a ≤ l := haS.1.2
  have habove : ∀ m ∈ Ioc a l, rh < x m 1 := fun m hm => by
    by_contra hm'
    exact absurd (le_csSup hSc.bddAbove ⟨⟨haS.1.1.trans hm.1.le, hm.2⟩, not_lt.1 hm'⟩)
      (not_le.2 hm.1)
  -- a bound `f(r) ≤ C (r - r_h)` for the radii that occur
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hIcc : Icc rh M ⊆ Ioi 0 := fun r hr => hrh.trans_le hr.1
  have hfd : ContinuousOn (deriv f) (Ioi 0) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hf).2.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn (hfd.mono hIcc)).bddAbove
  have hbound : ∀ r ∈ Icc rh M, f r ≤ C * (r - rh) := fun r hr => by
    have hmvt := (convex_Icc rh M).image_sub_le_mul_sub_of_deriv_le
      (hf.continuousOn.mono hIcc)
      ((hf.differentiableOn (by simp)).mono (interior_subset.trans hIcc))
      (C := C) (fun t ht => hC ⟨t, interior_subset ht, rfl⟩)
      rh (left_mem_Icc.2 (hr.1.trans hr.2)) r hr hr.1
    linarith
  -- `(r - r_h) e^(-C v / 2)` does not increase after `a`
  set w : ℝ → ℝ := fun m => (x m 1 - rh) * Real.exp (-(C / 2) * x m 0) with hw
  have hsub' : Icc a l ⊆ Icc l₁ l₂ := (Icc_subset_Icc_left haS.1.1).trans hsub
  have hwd : ∀ m ∈ Icc a l, HasDerivAt w
      ((v m 1 - C / 2 * v m 0 * (x m 1 - rh)) * Real.exp (-(C / 2) * x m 0)) m := fun m hm => by
    refine (((h.hasDerivAt_coord (hsub' hm) 1).sub_const rh).fun_mul
      ((h.hasDerivAt_coord (hsub' hm) 0).const_mul (-(C / 2))).exp).congr_deriv ?_
    ring
  have hanti : AntitoneOn w (Icc a l) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun m hm => (hwd m hm).continuousAt.continuousWithinAt)
      (fun m hm => (hwd m (interior_subset hm)).hasDerivWithinAt) fun m hm => ?_
    rw [interior_Icc] at hm
    have hm' := Ioo_subset_Icc_self hm
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hr : x m 1 ∈ Icc rh M :=
      ⟨(habove m (Ioo_subset_Ioc_self hm)).le, hM ⟨m, ⟨haS.1.1.trans hm'.1, hm'.2⟩, rfl⟩⟩
    have h1 := h.radial_le (hsub' hm')
    have h2 := mul_le_mul_of_nonneg_right (hbound _ hr) (h m (hsub' hm')).2.2.2.1
    linarith
  have hfin := hanti (left_mem_Icc.2 hal) (right_mem_Icc.2 hal) hal
  have hwa : w a ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 haS.2) (Real.exp_pos _).le
  exact absurd (hfin.trans hwa) (not_le.2 (mul_pos (sub_pos.2 hn) (Real.exp_pos _)))

/-- **Inside the horizon the radius cannot increase**: if `f ≤ 0` on `(0, r_h]`, it decreases
monotonically along a causal curve towards the future that starts at or below `r_h`. -/
theorem antitoneOn_radius (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (h : IsFutureCausalEddingtonOn f x v (Icc l₁ l₂)) (hfh : ∀ r ∈ Ioc 0 rh, f r ≤ 0)
    (h0 : x l₁ 1 ≤ rh) : AntitoneOn (fun l => x l 1) (Icc l₁ l₂) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (h.continuousOn_coord 1)
    (fun l hl => (h.hasDerivAt_coord (interior_subset hl) 1).hasDerivWithinAt) fun l hl => ?_
  have hl' := interior_subset hl
  have h1mem : l₁ ∈ Icc l₁ l₂ := left_mem_Icc.2 (hl'.1.trans hl'.2)
  have hrh : 0 < rh := (h l₁ h1mem).1.1.trans_le h0
  have hr : x l 1 ≤ rh := h.radius_le_of_nonpos hf (hfh rh ⟨hrh, le_rfl⟩) h0 hl'
  have h1 := h.radial_le hl'
  have h2 := mul_nonpos_of_nonpos_of_nonneg (hfh _ ⟨(h l hl').1.1, hr⟩) (h l hl').2.2.2.1
  linarith

/-- `r_s arcsin √(r/r_s) - √(r (r_s - r))` is an antiderivative of `√(r / (r_s - r))`, the
least rate at which the proper time passes as the radius decreases. -/
private theorem hasDerivAt_infallTime {r : ℝ} (hr : r ∈ Ioo 0 rs) :
    HasDerivAt (fun r => rs * Real.arcsin √(r / rs) - √(r * (rs - r))) √(r / (rs - r)) r := by
  have hrs : 0 < rs := hr.1.trans hr.2
  have h0 : 0 < r := hr.1
  have h1 : 0 < rs - r := sub_pos.2 hr.2
  have hq : r / rs < 1 := (div_lt_one hrs).2 hr.2
  have hq0 : 0 < r / rs := div_pos h0 hrs
  have hs1 : √(r / rs) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact hq
  have hd1 := ((Real.hasDerivAt_arcsin (x := √(r / rs))
    (by linarith [Real.sqrt_nonneg (r / rs)]) hs1.ne).comp r
    (((hasDerivAt_id r).div_const rs).sqrt hq0.ne')).const_mul rs
  have hd2 := ((hasDerivAt_id r).fun_mul ((hasDerivAt_id r).const_sub rs)).sqrt
    (mul_pos h0 h1).ne'
  refine (hd1.sub hd2).congr_deriv ?_
  simp only [id_eq]
  have e1 : 1 - √(r / rs) ^ 2 = (rs - r) / rs := by
    rw [Real.sq_sqrt hq0.le]
    field_simp
  have hsr := Real.sqrt_pos.2 h0
  have hsd := Real.sqrt_pos.2 h1
  have hss := Real.sqrt_pos.2 hrs
  rw [e1, Real.sqrt_div h1.le, Real.sqrt_div h0.le, Real.sqrt_mul h0.le,
    Real.sqrt_div h0.le]
  field_simp
  rw [Real.sq_sqrt hrs.le, Real.sq_sqrt h0.le]
  ring

/-- The proper time along a causal curve depends measurably on the parameter. -/
private theorem aestronglyMeasurable_sqrt_norm
    (h : IsFutureCausalEddingtonOn f x v (Icc l₁ l₂)) (hfm : Measurable f) :
    AEStronglyMeasurable (fun l => √(v l ⬝ᵥ (eddingtonMatrix f (x l) *ᵥ v l)))
      (volume.restrict (Ioc l₁ l₂)) := by
  have hsub : Ioc l₁ l₂ ⊆ Icc l₁ l₂ := Ioc_subset_Icc_self
  have hx : ∀ i, AEMeasurable (fun l => x l i) (volume.restrict (Ioc l₁ l₂)) := fun i =>
    ((h.continuousOn_coord i).mono hsub).aemeasurable measurableSet_Ioc
  have hv : ∀ i, AEMeasurable (fun l => v l i) (volume.restrict (Ioc l₁ l₂)) := fun i => by
    refine (measurable_deriv fun l => x l i).aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl'
    exact (h.hasDerivAt_coord (hsub hl') i).deriv
  have h1 := hx 1
  have h2 := hx 2
  have hmeas : AEMeasurable (fun l => √(f (x l 1) * v l 0 ^ 2 - 2 * v l 0 * v l 1
      - (x l 1) ^ 2 * (v l 2 ^ 2 + Real.sin (x l 2) ^ 2 * v l 3 ^ 2)))
      (volume.restrict (Ioc l₁ l₂)) :=
    ((((hfm.comp_aemeasurable h1).mul ((hv 0).pow_const 2)).sub
      (((hv 0).const_mul 2).mul (hv 1))).sub ((h1.pow_const 2).mul
        (((hv 2).pow_const 2).add ((Real.measurable_sin.comp_aemeasurable h2).pow_const 2
          |>.mul ((hv 3).pow_const 2))))).sqrt
  refine hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun l => ?_)
  simp only [eddington_norm]

/-- Inside a Schwarzschild black hole the proper time passes at most at the rate
`-√(r / (r_s - r)) dr`. -/
private theorem sqrt_norm_le
    (h : IsFutureCausalEddingtonOn (fun r => 1 - rs / r) x v s) (hl : l ∈ s) (hr : x l 1 < rs) :
    √(v l ⬝ᵥ (eddingtonMatrix (fun r => 1 - rs / r) (x l) *ᵥ v l))
      ≤ -(√(x l 1 / (rs - x l 1)) * v l 1) := by
  have h0 : 0 < x l 1 := (h l hl).1.1
  have h1 : 0 < rs - x l 1 := sub_pos.2 hr
  have hfneg : 1 - rs / x l 1 < 0 := sub_neg.2 ((one_lt_div h0).2 hr)
  have hv1 : v l 1 ≤ 0 := by
    have h1 := h.radial_le hl
    have h2 := mul_nonpos_of_nonpos_of_nonneg hfneg.le (h l hl).2.2.2.1
    linarith
  have hF0 : 0 ≤ -(√(x l 1 / (rs - x l 1)) * v l 1) :=
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hv1)
  refine Real.sqrt_le_iff.2 ⟨hF0, ?_⟩
  have hsq : (-(√(x l 1 / (rs - x l 1)) * v l 1)) ^ 2
      = v l 1 ^ 2 / -(1 - rs / x l 1) := by
    simp only [neg_sq, mul_pow, Real.sq_sqrt (div_nonneg h0.le h1.le)]
    have h2 : -(1 - rs / x l 1) = (rs - x l 1) / x l 1 := by
      field_simp
      ring
    rw [h2, div_div_eq_mul_div]
    ring
  rw [hsq, le_div_iff₀ (neg_pos.2 hfneg), eddington_norm]
  have h2 : 0 ≤ (x l 1) ^ 2 * (v l 2 ^ 2 + Real.sin (x l 2) ^ 2 * v l 3 ^ 2) := by positivity
  nlinarith [sq_nonneg ((1 - rs / x l 1) * v l 0 - v l 1),
    mul_nonneg h2 (neg_nonneg.2 hfneg.le)]

/-- **The end is near**: inside a Schwarzschild black hole, `f = 1 - r_s/r`, the proper time
`c τ = ∫ √(g(u, u))` of a causal curve towards the future is at most `π r_s / 2`. -/
theorem properTime_le (h : IsFutureCausalEddingtonOn (fun r => 1 - rs / r) x v (Icc l₁ l₂))
    (hl : l₁ ≤ l₂) (hin : x l₁ 1 < rs) :
    IntervalIntegrable (fun l => √(v l ⬝ᵥ (eddingtonMatrix (fun r => 1 - rs / r) (x l) *ᵥ v l)))
        volume l₁ l₂
      ∧ ∫ l in l₁..l₂, √(v l ⬝ᵥ (eddingtonMatrix (fun r => 1 - rs / r) (x l) *ᵥ v l))
        ≤ Real.pi * rs / 2 := by
  set f : ℝ → ℝ := fun r => 1 - rs / r with hf
  have hfs : ContDiffOn ℝ ∞ f (Ioi 0) :=
    contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id fun r hr => ne_of_gt hr)
  have h1mem : l₁ ∈ Icc l₁ l₂ := left_mem_Icc.2 hl
  have hr1 : 0 < x l₁ 1 := (h l₁ h1mem).1.1
  have hrs : 0 < rs := hr1.trans hin
  have hf1 : f (x l₁ 1) ≤ 0 := by
    rw [hf]
    exact sub_nonpos.2 ((one_le_div hr1).2 hin.le)
  have hr : ∀ l ∈ Icc l₁ l₂, x l 1 ∈ Ioo 0 rs := fun l hl' =>
    ⟨(h l hl').1.1, (h.radius_le_of_nonpos hfs hf1 le_rfl hl').trans_lt hin⟩
  -- the antiderivative of `√(r / (r_s - r))`
  set G : ℝ → ℝ := fun r => rs * Real.arcsin √(r / rs) - √(r * (rs - r)) with hG
  have hGc : Continuous G := by
    rw [hG]
    fun_prop
  have hGd : ∀ r ∈ Ioo 0 rs, HasDerivAt G √(r / (rs - r)) r := fun r hr =>
    hasDerivAt_infallTime hr
  have hGmono : MonotoneOn G (Icc 0 rs) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hGc.continuousOn
      (f' := fun r => √(r / (rs - r))) (fun r hr => ?_) fun r _ => Real.sqrt_nonneg _
    rw [interior_Icc] at hr ⊢
    exact (hGd r hr).hasDerivWithinAt
  set F : ℝ → ℝ := fun l => -G (x l 1) with hF
  set F' : ℝ → ℝ := fun l => -(√(x l 1 / (rs - x l 1)) * v l 1) with hF'
  set φ : ℝ → ℝ := fun l => √(v l ⬝ᵥ (eddingtonMatrix f (x l) *ᵥ v l)) with hφ
  have hFd : ∀ l ∈ Icc l₁ l₂, HasDerivAt F (F' l) l := fun l hl' => by
    have h1 : HasDerivAt (fun m => G (x m 1)) (√(x l 1 / (rs - x l 1)) * v l 1) l :=
      HasDerivAt.comp (h₂ := G) l (hGd _ (hr l hl')) (h.hasDerivAt_coord hl' 1)
    exact h1.fun_neg
  have hfneg : ∀ l ∈ Icc l₁ l₂, f (x l 1) < 0 := fun l hl' => by
    rw [hf]
    exact sub_neg.2 ((one_lt_div (hr l hl').1).2 (hr l hl').2)
  have hv1 : ∀ l ∈ Icc l₁ l₂, v l 1 ≤ 0 := fun l hl' => by
    have h1 := h.radial_le hl'
    have h2 := mul_nonpos_of_nonpos_of_nonneg (hfneg l hl').le (h l hl').2.2.2.1
    linarith
  -- the pointwise inequality
  have hle : ∀ l ∈ Icc l₁ l₂, φ l ≤ F' l := fun l hl' =>
    h.sqrt_norm_le hl' (hr l hl').2
  have hFc : ContinuousOn F (Icc l₁ l₂) := fun l hl' => (hFd l hl').continuousAt.continuousWithinAt
  have hF'int : IntegrableOn F' (Ioc l₁ l₂) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hFc
      (fun l hl' => hFd l (Ioo_subset_Icc_self hl'))
      fun l hl' => (Real.sqrt_nonneg _).trans (hle l (Ioo_subset_Icc_self hl'))
  have hF'i : IntervalIntegrable F' volume l₁ l₂ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).2 hF'int
  have hφm : AEStronglyMeasurable φ (volume.restrict (Ioc l₁ l₂)) :=
    h.aestronglyMeasurable_sqrt_norm (measurable_const.sub (measurable_const.div measurable_id))
  have hφi : IntervalIntegrable φ volume l₁ l₂ := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).2 (hF'int.mono' hφm ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl'
    rw [Real.norm_of_nonneg (by exact Real.sqrt_nonneg _)]
    exact hle l (Ioc_subset_Icc_self hl')
  refine ⟨hφi, ?_⟩
  refine (intervalIntegral.integral_mono_on hl hφi hF'i hle).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun l hl' => hFd l (uIcc_of_le hl ▸ hl')) hF'i]
  have h0 : G 0 = 0 := by simp [hG]
  have h2 := hr l₂ (right_mem_Icc.2 hl)
  have hlow : 0 ≤ G (x l₂ 1) := h0 ▸
    hGmono (left_mem_Icc.2 hrs.le) (Ioo_subset_Icc_self h2) h2.1.le
  have hup : G (x l₁ 1) ≤ Real.pi * rs / 2 := by
    have h3 := mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two √(x l₁ 1 / rs)) hrs.le
    have h4 := Real.sqrt_nonneg (x l₁ 1 * (rs - x l₁ 1))
    simp only [hG]
    linarith
  simp only [hF]
  linarith

end IsFutureCausalEddingtonOn

end PhysicsMath.Relativity.BlackHoles
