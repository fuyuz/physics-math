module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-parameter semigroups in Banach algebras

Pure analysis; no physical assumption is used.

## Main results
- `exists_eq_exp_of_semigroup`: a semigroup `S (s + t) = S s * S t` that is continuous at `0` with
  value `1` is `S t = exp (t L)`
- `tendsto_pow_exp`: **product formula**: `F ^ n → exp (t L)` if `F = 1 + h L + o(h)` and
  `n h → t`
- `tendsto_clm_of_apply`: on a finite-dimensional space, pointwise convergence of linear maps is
  convergence in norm
- `le_deriv_of_nonneg_on_Ici`: a function that starts at `0` and is nonnegative afterwards has a
  nonnegative derivative

## References
- K.-J. Engel, R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations* (2000), Ch. I
-/

@[expose] public section

open NormedSpace Set Filter
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

section Semigroup

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
/-- A semigroup that is continuous at `0` is bounded on bounded sets of times. -/
private theorem exists_bound_of_semigroup {S : ℝ≥0 → 𝔸}
    (hadd : ∀ s t, S (s + t) = S s * S t) (hc : Tendsto S (𝓝 0) (𝓝 1)) (T : ℝ≥0) :
    ∃ B, ∀ x ≤ T, ‖S x‖ ≤ B := by
  set M : ℝ := ‖(1 : 𝔸)‖ + 1 with hM
  have hM1 : 1 ≤ M := le_add_of_nonneg_left (norm_nonneg _)
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ≥0), ‖S x‖ ≤ M :=
    hc.norm.eventually_le_const (lt_add_one _)
  obtain ⟨δ, hδ, h⟩ := NNReal.nhds_zero_basis.eventually_iff.mp hev
  obtain ⟨d, hd0, hdδ⟩ := exists_between hδ
  have key : ∀ n : ℕ, ∀ x : ℝ≥0, x ≤ n • d → ‖S x‖ ≤ M ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [zero_nsmul] at hx
      rw [nonpos_iff_eq_zero.mp hx, zero_add, pow_one]
      exact h (mem_Iio.mpr hδ)
    | succ n ih =>
      intro x hx
      rcases le_total x d with hxd | hxd
      · exact (h (mem_Iio.mpr (hxd.trans_lt hdδ))).trans (le_self_pow₀ hM1 (by omega))
      · have hx' : x - d ≤ n • d := by
          rw [tsub_le_iff_right, ← succ_nsmul]
          exact hx
        rw [← add_tsub_cancel_of_le hxd, hadd, pow_succ' M (n + 1)]
        exact (norm_mul_le _ _).trans
          (mul_le_mul (h (mem_Iio.mpr hdδ)) (ih _ hx') (norm_nonneg _) (by positivity))
  obtain ⟨n, hn⟩ := Archimedean.arch T hd0
  exact ⟨_, fun x hx => key n x (hx.trans hn)⟩

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
/-- A semigroup that is continuous at `0` is continuous. -/
private theorem continuous_of_semigroup {S : ℝ≥0 → 𝔸}
    (hadd : ∀ s t, S (s + t) = S s * S t) (hc : Tendsto S (𝓝 0) (𝓝 1)) : Continuous S := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨B, hB⟩ := exists_bound_of_semigroup hadd hc (t + 1)
  have h1 : Tendsto (fun u => S (u - min u t)) (𝓝 t) (𝓝 1) := by
    refine hc.comp ?_
    have : Continuous fun u : ℝ≥0 => u - min u t := by fun_prop
    simpa using this.tendsto t
  have h2 : Tendsto (fun u => S (t - min u t)) (𝓝 t) (𝓝 1) := by
    refine hc.comp ?_
    have : Continuous fun u : ℝ≥0 => t - min u t := by fun_prop
    simpa using this.tendsto t
  have h3 : Tendsto (fun u => S u - S t) (𝓝 t) (𝓝 0) := by
    have h4 : Tendsto (fun u => B * ‖S (u - min u t) - S (t - min u t)‖) (𝓝 t) (𝓝 0) := by
      simpa using ((h1.sub h2).norm).const_mul B
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [eventually_le_nhds (lt_add_one t)] with u hu
    have e : S u - S t = S (min u t) * (S (u - min u t) - S (t - min u t)) := by
      rw [mul_sub, ← hadd, ← hadd, add_tsub_cancel_of_le (min_le_left _ _),
        add_tsub_cancel_of_le (min_le_right _ _)]
    rw [e]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hB _ ((min_le_left _ _).trans hu)) (norm_nonneg _))
  exact tendsto_sub_nhds_zero_iff.mp h3

/-- **A norm-continuous semigroup is an exponential**: if `S (s + t) = S s * S t` for all times
`s, t ≥ 0` and `S t → 1` for `t → 0`, then `S t = exp (t L)` for some `L`. -/
theorem exists_eq_exp_of_semigroup {S : ℝ≥0 → 𝔸}
    (hadd : ∀ s t, S (s + t) = S s * S t) (hc : Tendsto S (𝓝 0) (𝓝 1)) :
    ∃ L : 𝔸, ∀ t : ℝ≥0, S t = exp ((t : ℝ) • L) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have h0 : S 0 = 1 := tendsto_nhds_unique (tendsto_pure_nhds S 0) (hc.mono_left (pure_le_nhds 0))
  set T : ℝ → 𝔸 := fun s => S s.toNNReal with hT
  have hTc : Continuous T := (continuous_of_semigroup hadd hc).comp continuous_real_toNNReal
  have hTadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t := fun s t hs ht => by
    simp only [hT, Real.toNNReal_add hs ht, hadd]
  have hT0 : T 0 = 1 := by simp [hT, h0]
  set V : ℝ → 𝔸 := fun a => ∫ s in (0 : ℝ)..a, T s with hV
  have hVd : ∀ a, HasDerivAt V (T a) a := fun a =>
    intervalIntegral.integral_hasDerivAt_right (hTc.intervalIntegrable _ _)
      (hTc.stronglyMeasurableAtFilter _ _) hTc.continuousAt
  -- `V a` is invertible for a small `a > 0`
  obtain ⟨a, hau, ha⟩ : ∃ a : ℝ, IsUnit (V a) ∧ 0 < a := by
    have h1 : Tendsto (fun a : ℝ => a⁻¹ • V a) (𝓝[>] 0) (𝓝 1) := by
      have h := ((hasDerivAt_iff_tendsto_slope_zero.mp (hVd 0)).mono_left
        (nhdsWithin_mono _ fun x hx => ne_of_gt (mem_Ioi.mp hx)))
      simpa [hV, hT0] using h
    have h2 := h1.eventually (Units.isOpen.mem_nhds isUnit_one)
    obtain ⟨a, h3, ha⟩ := (h2.and self_mem_nhdsWithin).exists
    have ha' : (0 : ℝ) < a := ha
    refine ⟨a, ?_, ha'⟩
    have h4 : V a = algebraMap ℝ 𝔸 a * (a⁻¹ • V a) := by
      rw [← Algebra.smul_def, smul_inv_smul₀ ha'.ne']
    rw [h4]
    exact ((isUnit_iff_ne_zero.mpr ha'.ne').map (algebraMap ℝ 𝔸)).mul h3
  obtain ⟨u, hu⟩ := hau
  set L : 𝔸 := (T a - 1) * ↑u⁻¹ with hL
  have hshift : ∀ t : ℝ, 0 ≤ t → T t = (V (t + a) - V t) * ↑u⁻¹ := fun t ht => by
    have h1 : T t * V a = V (t + a) - V t := by
      have h2 : T t * V a = ∫ s in (0 : ℝ)..a, T (t + s) := by
        rw [hV]
        refine ((ContinuousLinearMap.mul ℝ 𝔸 (T t)).intervalIntegral_comp_comm
          (hTc.intervalIntegrable _ _)).symm.trans ?_
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ha.le] at hs
        exact (hTadd t s ht hs.1).symm
      rw [h2, intervalIntegral.integral_comp_add_left, add_zero, hV]
      exact (intervalIntegral.integral_interval_sub_left (hTc.intervalIntegrable _ _)
        (hTc.intervalIntegrable _ _)).symm
    rw [← h1, ← hu, Units.mul_inv_cancel_right]
  have hTd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt T (T t * L) (Ici 0) t := fun t ht => by
    have h1 : HasDerivAt (fun x => (V (x + a) - V x) * (↑u⁻¹ : 𝔸))
        ((T (t + a) - T t) * ↑u⁻¹) t :=
      (((hVd (t + a)).comp_add_const t a).sub (hVd t)).mul_const _
    have h2 : (T (t + a) - T t) * (↑u⁻¹ : 𝔸) = T t * L := by
      rw [hTadd t a ht ha.le, hL, ← mul_assoc, mul_sub, mul_one]
    rw [h2] at h1
    exact h1.hasDerivWithinAt.congr hshift (hshift t ht)
  refine ⟨L, fun t => ?_⟩
  set g : ℝ → 𝔸 := fun s => T s * exp (s • -L) with hg
  have hgd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) s := fun s hs => by
    have h := (hTd s hs).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-L) s).hasDerivWithinAt
    refine h.congr_deriv ?_
    noncomm_ring
  have hgc : ContinuousOn g (Icc 0 (t : ℝ)) := fun s hs =>
    ((hgd s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  have h := constant_of_has_deriv_right_zero hgc
    (fun s hs => (hgd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) (t : ℝ) ⟨t.2, le_rfl⟩
  have h1 : S t * exp ((t : ℝ) • -L) = 1 := by
    simpa [hg, hT, h0] using h
  have h2 : exp ((t : ℝ) • -L) * exp ((t : ℝ) • L) = 1 := by
    rw [← exp_add_of_commute, smul_neg, neg_add_cancel, exp_zero]
    rw [smul_neg]
    exact (Commute.refl _).neg_left
  calc S t = S t * (exp ((t : ℝ) • -L) * exp ((t : ℝ) • L)) := by rw [h2, mul_one]
    _ = exp ((t : ℝ) • L) := by rw [← mul_assoc, h1, one_mul]

end Semigroup

section Product

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private theorem norm_one_add_mul_le {x y : 𝔸} {c : ℝ} (hx : ‖x‖ ≤ c) :
    ‖(1 + x) * y‖ ≤ (1 + c) * ‖y‖ := by
  rw [add_mul, one_mul, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))))

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
/-- The difference of the `n`-th powers of two elements close to `1`. -/
private theorem norm_pow_sub_pow_le {x y : 𝔸} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) (n : ℕ) :
    ‖(1 + x) ^ n - (1 + y) ^ n‖ ≤ n * (1 + c) ^ n * (‖x - y‖ * ‖(1 : 𝔸)‖) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans hx
  have hpow : ∀ n : ℕ, ‖(1 + y) ^ n‖ ≤ (1 + c) ^ n * ‖(1 : 𝔸)‖ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ' (1 + c), mul_assoc]
      exact (norm_one_add_mul_le hy).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (1 + x) ^ (n + 1) - (1 + y) ^ (n + 1)
        = (1 + x) * ((1 + x) ^ n - (1 + y) ^ n) + (x - y) * (1 + y) ^ n := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    have h1 : ‖(1 + x) * ((1 + x) ^ n - (1 + y) ^ n)‖
        ≤ (1 + c) * (n * (1 + c) ^ n * (‖x - y‖ * ‖(1 : 𝔸)‖)) :=
      (norm_one_add_mul_le hx).trans (mul_le_mul_of_nonneg_left ih (by positivity))
    have h2 : ‖(x - y) * (1 + y) ^ n‖ ≤ (1 + c) ^ (n + 1) * (‖x - y‖ * ‖(1 : 𝔸)‖) := by
      refine (norm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_left (hpow n) (norm_nonneg _)).trans ?_)
      rw [show ‖x - y‖ * ((1 + c) ^ n * ‖(1 : 𝔸)‖) = (1 + c) ^ n * (‖x - y‖ * ‖(1 : 𝔸)‖) by ring]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right hc) n.le_succ) (by positivity)
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast
    ring

/-- **Product formula**: if `F a = 1 + h a • L + o(h a)` with `h a → 0` from above, and
`n a * h a → t`, then `F a ^ n a → exp (t L)`. -/
theorem tendsto_pow_exp {α : Type*} {l : Filter α} {F : α → 𝔸} {h : α → ℝ} {n : α → ℕ} {L : 𝔸}
    {t : ℝ} (hh : Tendsto h l (𝓝[>] 0)) (hn : Tendsto (fun a => n a * h a) l (𝓝 t))
    (hF : Tendsto (fun a => (h a)⁻¹ • (F a - 1)) l (𝓝 L)) :
    Tendsto (fun a => F a ^ n a) l (𝓝 (exp (t • L))) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hexp : Tendsto (fun a => (h a)⁻¹ • (exp (h a • L) - 1)) l (𝓝 L) := by
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) L (0 : ℝ)).tendsto_slope_zero
    have h2 := h1.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt (mem_Ioi.mp hx))
    simpa [Function.comp_def] using h2.comp hh
  have hpos : ∀ᶠ a in l, 0 < h a := hh.eventually self_mem_nhdsWithin
  set C : ℝ := ‖L‖ + 1 with hC
  have hbound : ∀ G : α → 𝔸, Tendsto (fun a => (h a)⁻¹ • (G a - 1)) l (𝓝 L) →
      ∀ᶠ a in l, ‖G a - 1‖ ≤ C * h a := fun G hG => by
    filter_upwards [hpos, hG.norm.eventually_le_const (lt_add_one ‖L‖)] with a ha h1
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha, mul_comm (h a)] at h1
  have hsmall : Tendsto (fun a => (h a)⁻¹ • (F a - exp (h a • L))) l (𝓝 0) := by
    have := hF.sub hexp
    rw [sub_self] at this
    refine this.congr fun a => ?_
    rw [← smul_sub, sub_sub_sub_cancel_right]
  have hlim : Tendsto (fun a => Real.exp (C * (n a * h a))
      * ((n a * h a) * ‖(h a)⁻¹ • (F a - exp (h a • L))‖ * ‖(1 : 𝔸)‖)) l (𝓝 0) := by
    have h1 := (Real.continuous_exp.tendsto _).comp (hn.const_mul C)
    have h2 := (hn.mul hsmall.norm).mul_const ‖(1 : 𝔸)‖
    simpa using h1.mul h2
  have hdiff : Tendsto (fun a => F a ^ n a - exp (h a • L) ^ n a) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hpos, hbound F hF, hbound _ hexp] with a ha h1 h2
    have h3 := norm_pow_sub_pow_le h1 h2 (n a)
    simp only [add_sub_cancel, sub_sub_sub_cancel_right] at h3
    refine h3.trans ?_
    have h4 : (1 + C * h a) ^ n a ≤ Real.exp (C * (n a * h a)) := by
      rw [show C * (n a * h a) = n a * (C * h a) by ring,
        Real.exp_natCast_mul, add_comm]
      exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    have h5 : (n a : ℝ) * ‖F a - exp (h a • L)‖
        = (n a * h a) * ‖(h a)⁻¹ • (F a - exp (h a • L))‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le]
      field_simp
    calc (n a : ℝ) * (1 + C * h a) ^ n a * (‖F a - exp (h a • L)‖ * ‖(1 : 𝔸)‖)
        = (1 + C * h a) ^ n a * ((n a * ‖F a - exp (h a • L)‖) * ‖(1 : 𝔸)‖) := by ring
      _ ≤ _ := by
          rw [h5]
          exact mul_le_mul_of_nonneg_right h4 (by rw [← h5]; positivity)
  have hmain : Tendsto (fun a => exp (h a • L) ^ n a) l (𝓝 (exp (t • L))) := by
    have h1 : Continuous fun s : ℝ => exp (s • L) := by
      have := NormedSpace.exp_continuous (𝔸 := 𝔸)
      fun_prop
    refine ((h1.tendsto t).comp hn).congr fun a => ?_
    rw [Function.comp_apply, mul_smul, Nat.cast_smul_eq_nsmul ℝ, exp_nsmul]
  have := hdiff.add hmain
  rw [zero_add] at this
  exact this.congr fun a => sub_add_cancel _ _

end Product

/-- On a finite-dimensional space, linear maps that converge at every vector converge in norm. -/
theorem tendsto_clm_of_apply {𝕜 E F α : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {l : Filter α} {f : α → E →L[𝕜] F} {g : E →L[𝕜] F}
    (h : ∀ x, Tendsto (fun a => f a x) l (𝓝 (g x))) : Tendsto f l (𝓝 g) := by
  set b := Module.finBasis 𝕜 E
  have key : ∀ T : E →L[𝕜] F,
      T = ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (T (b i)) := fun T => by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, ← map_smul, ← map_sum,
      b.sum_repr]
  rw [key g, show f = fun a => ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight
    (f a (b i)) from funext fun a => key (f a)]
  refine tendsto_finsetSum _ fun i _ => ?_
  exact ((ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 E F
    (LinearMap.toContinuousLinearMap (b.coord i))).continuous.tendsto _).comp (h (b i))

/-- A function that vanishes at `0` and is nonnegative for later times has a nonnegative
derivative at `0`. -/
theorem le_deriv_of_nonneg_on_Ici {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivWithinAt g g' (Ici 0) 0)
    (h0 : g 0 = 0) (h : ∀ t, 0 ≤ t → 0 ≤ g t) : 0 ≤ g' := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hg
  refine ge_of_tendsto hg ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact div_nonneg (h t ht.le) ht.le

end PhysicsMath.Mathematics
