module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.PlaneDerivativesAt

/-!
# Characteristics: smooth solutions cease to exist

For a `C¹` density the conservation law `∂ₜu + ∂ₓ j(u) = 0` reads `∂ₜu + c(u) ∂ₓu = 0` with
`c = j'`. The density is constant along the straight lines `x₀ + c(u(0, x₀)) t`. Where faster
characteristics start behind slower ones, two lines that carry different values meet, so a smooth
solution cannot exist up to that time: a shock forms.

## Physical assumptions
The conservation law of `ConservationLaw.lean`, in the form `∂ₜu + c(u) ∂ₓu = 0` with a given
velocity `c` of class `C¹`. The density is `C¹` on `[0, T) × ℝ`.

## Main results
- `eq_along_characteristic`: `u(t, x₀ + c(u₀(x₀)) t) = u₀(x₀)`
- `time_le_of_crossing`: characteristics with `x₁ < x₂` and speeds `c₁ > c₂` limit the time of
  existence to `(x₂ - x₁)/(c₁ - c₂)`
- `time_le_of_deriv_neg`: if `(c ∘ u₀)'(x₀) < 0`, then `T ≤ -1/(c ∘ u₀)'(x₀)`

The example at the end shows that the bound is attained.

## Not covered
Existence of the smooth solution up to the first time at which characteristics meet, and the
continuation after that time (see `RankineHugoniot.lean` for solutions with jumps).

## References
- P. D. Lax, *Hyperbolic systems of conservation laws II*, Commun. Pure Appl. Math. **10**, 537
  (1957)
-/

@[expose] public section

open Set Filter Real PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.FluidDynamics.Shocks

variable {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ}

/-- **The density is constant along characteristics.** -/
theorem eq_along_characteristic (hc : ContDiff ℝ 1 c)
    (hu : ContDiffOn ℝ 1 ↿u (Ico 0 T ×ˢ univ))
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s => u s x) t + c (u t x) * deriv (u t) x = 0)
    (x₀ : ℝ) {t₁ : ℝ} (ht₁ : t₁ ∈ Ico 0 T) : u t₁ (x₀ + c (u 0 x₀) * t₁) = u 0 x₀ := by
  set c₀ := c (u 0 x₀) with hc₀
  set γ : ℝ → ℝ := fun t => x₀ + c₀ * t with hγ
  set S : Set (ℝ × ℝ) := Ico 0 T ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := UniqueDiffOn.prod (uniqueDiffOn_Ico 0 T) uniqueDiffOn_univ
  have hγc : Continuous fun t => (t, γ t) := by rw [hγ]; fun_prop
  have hmaps : MapsTo (fun t => (t, γ t)) (Icc 0 t₁) S := fun t ht =>
    ⟨⟨ht.1, ht.2.trans_lt ht₁.2⟩, mem_univ _⟩
  have hucurve : ContinuousOn (fun t => u t (γ t)) (Icc 0 t₁) :=
    hu.continuousOn.comp hγc.continuousOn hmaps
  -- Bounds on `∂ₓu` along the line and on the difference quotients of `c`.
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₁)).exists_bound_of_continuousOn
    (f := fun t => fderivWithin ℝ ↿u S (t, γ t) (0, 1))
    (((hu.continuousOn_fderivWithin hSu le_rfl).clm_apply continuousOn_const).comp
      hγc.continuousOn hmaps)
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₁)).exists_bound_of_continuousOn hucurve
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (f := deriv c) (hc.continuous_deriv le_rfl).continuousOn
  have hmem : ∀ t ∈ Icc 0 t₁, u t (γ t) ∈ Icc (-R) R := fun t ht => abs_le.1 (hR t ht)
  have h0mem : u 0 x₀ ∈ Icc (-R) R := by
    simpa [hγ] using hmem 0 (left_mem_Icc.2 ht₁.1)
  set w : ℝ → ℝ := fun t => u t (γ t) - u 0 x₀ with hw
  set K := L * M with hK
  have hderiv : ∀ t ∈ Ioo 0 t₁, ∃ w', HasDerivAt w w' t ∧ |w'| ≤ K * |w t| := by
    intro t ht
    have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans ht₁.2⟩
    have hSn : S ∈ 𝓝 (t, γ t) := prod_mem_nhds (Ico_mem_nhds htT.1 htT.2) univ_mem
    have hd : DifferentiableAt ℝ ↿u (t, γ t) :=
      (hu.contDiffAt hSn).differentiableAt one_ne_zero
    have hγd : HasDerivAt γ c₀ t := by
      exact (((hasDerivAt_id t).const_mul c₀).const_add x₀).congr_deriv (mul_one _)
    have hux : deriv (u t) (γ t) = fderivWithin ℝ ↿u S (t, γ t) (0, 1) := by
      rw [fderivWithin_of_mem_nhds hSn]
      exact (hd.hasFDerivAt.comp_hasDerivAt (f := fun y => (t, y)) (γ t)
        ((hasDerivAt_const (γ t) t).prodMk (hasDerivAt_id (γ t)))).deriv
    refine ⟨(c₀ - c (u t (γ t))) * deriv (u t) (γ t), ?_, ?_⟩
    · refine ((hasDerivAt_along_curve hd hγd).sub_const (u 0 x₀)).congr_deriv ?_
      have := hpde t htT (γ t)
      linear_combination this
    · have htI : t ∈ Icc 0 t₁ := Ioo_subset_Icc_self ht
      have hlip : ‖c (u 0 x₀) - c (u t (γ t))‖ ≤ L * ‖u 0 x₀ - u t (γ t)‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le
          (fun z _ => hc.differentiable one_ne_zero z) hL (convex_Icc _ _) (hmem t htI) h0mem
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (u 0 x₀)] at hlip
      rw [abs_mul, hux]
      refine (mul_le_mul hlip (hM t htI) (norm_nonneg _)
        ((abs_nonneg _).trans hlip)).trans_eq ?_
      rw [hK]
      ring
  -- Gronwall: `w² exp (-2Kt)` does not increase and vanishes at `t = 0`.
  set g : ℝ → ℝ := fun t => w t ^ 2 * exp (-(2 * K) * t) with hg
  have hgc : ContinuousOn g (Icc 0 t₁) :=
    ((hucurve.sub continuousOn_const).pow 2).mul (by fun_prop)
  have hanti : AntitoneOn g (Icc 0 t₁) := by
    have key : ∀ t ∈ Ioo 0 t₁, ∃ g', HasDerivAt g g' t ∧ g' ≤ 0 := by
      intro t ht
      obtain ⟨w', hw', hle⟩ := hderiv t ht
      refine ⟨_, (hw'.fun_pow 2).fun_mul (((hasDerivAt_id t).const_mul (-(2 * K))).exp), ?_⟩
      have h1 : w t * w' ≤ K * w t ^ 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, ← sq_abs (w t), sq, ← mul_assoc, mul_comm K, mul_assoc]
        exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-(2 * K) * t)).le
      simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      linarith
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hgc ?_ ?_
    · rw [interior_Icc]
      intro t ht
      obtain ⟨g', h, -⟩ := key t ht
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨g', h, h'⟩ := key t ht
      rwa [h.deriv]
  have h0 : g 0 = 0 := by simp [hg, hw, hγ]
  have h1 : g t₁ ≤ 0 := h0 ▸ hanti (left_mem_Icc.2 ht₁.1) (right_mem_Icc.2 ht₁.1) ht₁.1
  have h2 : w t₁ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_left h1 (exp_pos _)) (sq_nonneg _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- **Crossing characteristics**: if the characteristic that starts at `x₁ < x₂` is faster than the
one that starts at `x₂`, a smooth solution exists at most up to the time at which the two lines
meet. -/
theorem time_le_of_crossing (hc : ContDiff ℝ 1 c)
    (hu : ContDiffOn ℝ 1 ↿u (Ico 0 T ×ˢ univ))
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s => u s x) t + c (u t x) * deriv (u t) x = 0)
    {x₁ x₂ : ℝ} (hx : x₁ < x₂) (hv : c (u 0 x₂) < c (u 0 x₁)) :
    T ≤ (x₂ - x₁) / (c (u 0 x₁) - c (u 0 x₂)) := by
  set s := (x₂ - x₁) / (c (u 0 x₁) - c (u 0 x₂)) with hs
  have hs0 : 0 < s := div_pos (sub_pos.2 hx) (sub_pos.2 hv)
  by_contra hT
  have hsT : s ∈ Ico 0 T := ⟨hs0.le, not_le.1 hT⟩
  have hmeet : x₁ + c (u 0 x₁) * s = x₂ + c (u 0 x₂) * s := by
    have h : s * (c (u 0 x₁) - c (u 0 x₂)) = x₂ - x₁ := div_mul_cancel₀ _ (sub_pos.2 hv).ne'
    linear_combination h
  have h1 := eq_along_characteristic hc hu hpde x₁ hsT
  have h2 := eq_along_characteristic hc hu hpde x₂ hsT
  rw [hmeet, h2] at h1
  rw [h1] at hv
  exact lt_irrefl _ hv

/-- **Shocks form**: if the velocity of the characteristics decreases somewhere,
`(c ∘ u₀)'(x₀) < 0`, then no `C¹` solution exists for longer than `-1/(c ∘ u₀)'(x₀)`. -/
theorem time_le_of_deriv_neg (hc : ContDiff ℝ 1 c)
    (hu : ContDiffOn ℝ 1 ↿u (Ico 0 T ×ˢ univ))
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s => u s x) t + c (u t x) * deriv (u t) x = 0)
    {x₀ : ℝ} (hd : deriv (fun x => c (u 0 x)) x₀ < 0) :
    T ≤ -1 / deriv (fun x => c (u 0 x)) x₀ := by
  set φ : ℝ → ℝ := fun x => c (u 0 x) with hφ
  have hslope : Tendsto (slope φ x₀) (𝓝[>] x₀) (𝓝 (deriv φ x₀)) :=
    (differentiableAt_of_deriv_ne_zero hd.ne).hasDerivAt.tendsto_slope.mono_left
      (nhdsGT_le_nhdsNE x₀)
  have hlim : Tendsto (fun x => -(slope φ x₀ x)⁻¹) (𝓝[>] x₀) (𝓝 (-1 / deriv φ x₀)) := by
    rw [neg_div, one_div]
    exact (hslope.inv₀ hd.ne).neg
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, hslope.eventually_lt_const hd]
    with x (hx : x₀ < x) hneg
  rw [slope_def_field] at hneg ⊢
  have hv : φ x < φ x₀ := by
    have := (div_lt_iff₀ (sub_pos.2 hx)).1 hneg
    linarith
  refine (time_le_of_crossing hc hu hpde hx hv).trans_eq ?_
  rw [inv_div, ← div_neg, neg_sub]

/-- The bound is attained: `u = x/(t - 1)` solves `∂ₜu + u ∂ₓu = 0` for `0 ≤ t < 1`, with the
initial density `-x`, whose derivative is `-1`. -/
example : ContDiffOn ℝ 1 ↿(fun t x : ℝ => x / (t - 1)) (Ico 0 1 ×ˢ univ)
    ∧ (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ,
      deriv (fun s => x / (s - 1)) t + x / (t - 1) * deriv (fun y => y / (t - 1)) x = 0)
    ∧ deriv (fun x : ℝ => x / (0 - 1)) 0 = -1 := by
  refine ⟨?_, fun t ht x => ?_, ?_⟩
  · refine contDiffOn_snd.div (contDiffOn_fst.sub contDiffOn_const) fun p hp => ?_
    exact sub_ne_zero.2 hp.1.2.ne
  · have h : t - 1 ≠ 0 := sub_ne_zero.2 ht.2.ne
    have h1 := (hasDerivAt_const t x).fun_div ((hasDerivAt_id t).sub_const 1) h
    have h2 : HasDerivAt (fun y => y / (t - 1)) (1 / (t - 1)) x := (hasDerivAt_id x).div_const _
    simp only [id] at h1
    rw [h1.deriv, h2.deriv]
    field_simp
    ring
  · have h : HasDerivAt (fun x : ℝ => x / (0 - 1)) (1 / (0 - 1)) 0 :=
      (hasDerivAt_id 0).div_const _
    rw [h.deriv]
    norm_num

end PhysicsMath.FluidDynamics.Shocks
