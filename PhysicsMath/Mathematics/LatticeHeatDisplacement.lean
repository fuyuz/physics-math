module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.WienerIntegral

/-!
# The integral `∫ (1 - e^{-c λ(q)})/λ(q) dq` with `λ(q) = 4 sin²(q/2)`

The integral over one period of `(1 - e^{-cλ})/λ`, for the symbol `λ` of the second difference on
the integers, grows like `√c`: divided by `√c` its mean tends to `1/√π`. Also the limit of the
sums over the points `2πj/(2M+1)`, and `∫₀^∞ (1 - e^{-s²})/s² ds = √π`. Pure mathematics; no
physical assumption is used.

## Main definitions
- `latticeKernel c q`: `∫₀^c e^{-uλ(q)} du`, which is `(1 - e^{-cλ})/λ` where `λ ≠ 0`
- `latticeDisplacement c`: its mean over `(-π, π)`

## Main results
- `tendsto_latticeKernel_sum`: the sums over the lattice momenta tend to the mean
- `integral_one_sub_exp_neg_sq_div_sq`: `∫₀^∞ (1 - e^{-s²})/s² ds = √π`
- `tendsto_latticeDisplacement_div_sqrt`: `latticeDisplacement c / √c → 1/√π`
-/

@[expose] public section

open MeasureTheory Set Filter Real Finset intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `∫₀^c e^{-4u sin²(q/2)} du`, the continuous form of `(1 - e^{-cλ})/λ`. -/
noncomputable def latticeKernel (c q : ℝ) : ℝ :=
  ∫ u in 0..c, exp (-(4 * sin (q / 2) ^ 2) * u)

/-- The mean of `latticeKernel c` over one period. -/
noncomputable def latticeDisplacement (c : ℝ) : ℝ :=
  (∫ q in -π..π, latticeKernel c q) / (2 * π)

theorem latticeKernel_eq_div (c : ℝ) {q : ℝ} (hq : sin (q / 2) ≠ 0) :
    latticeKernel c q = (1 - exp (-(4 * sin (q / 2) ^ 2) * c)) / (4 * sin (q / 2) ^ 2) := by
  set l := 4 * sin (q / 2) ^ 2 with hl
  have hl0 : l ≠ 0 := mul_ne_zero four_ne_zero (pow_ne_zero 2 hq)
  have h : ∀ u, HasDerivAt (fun u => -exp (-l * u) / l) (exp (-l * u)) u := fun u => by
    refine ((((hasDerivAt_id' u).const_mul (-l)).exp.fun_neg).div_const l).congr_deriv ?_
    field_simp
  rw [latticeKernel, integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, exp_zero]
  ring

theorem latticeKernel_zero (c : ℝ) : latticeKernel c 0 = c := by
  simp [latticeKernel]

theorem latticeKernel_neg (c q : ℝ) : latticeKernel c (-q) = latticeKernel c q := by
  simp [latticeKernel, neg_div]

theorem continuous_latticeKernel (c : ℝ) : Continuous (latticeKernel c) := by
  unfold latticeKernel
  exact continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 c

theorem latticeDisplacement_eq (c : ℝ) :
    latticeDisplacement c = (∫ q in 0..π, latticeKernel c q) / π := by
  have hc := continuous_latticeKernel c
  have h : ∫ q in -π..0, latticeKernel c q = ∫ q in 0..π, latticeKernel c q := by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := π) (latticeKernel c)
    simp only [latticeKernel_neg, neg_zero] at h1
    exact h1.symm
  rw [latticeDisplacement, ← integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), h]
  ring

/-- **The sums over the lattice momenta** `2πj/N`, `N = 2M+1`, `|j| ≤ M`, tend to the mean. -/
theorem tendsto_latticeKernel_sum (c : ℝ) :
    Tendsto (fun M : ℕ => (c + 2 * ∑ j ∈ range M,
        latticeKernel c (2 * π * (j + 1) / (2 * M + 1))) / (2 * M + 1)) atTop
      (𝓝 (latticeDisplacement c)) := by
  set F := latticeKernel c with hF
  set τ : ℕ → ℕ → ℝ := fun N k => 2 * π * (k + 1) / (2 * N + 1) with hτ
  have hmem : ∀ N k, k < N → τ N k ∈ Icc (partitionPoint π N k) (partitionPoint π N (k + 1)) := by
    intro N k hk
    have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le k).trans_lt hk
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hπ := pi_pos
    simp only [hτ, partitionPoint, Set.mem_Icc]
    push_cast
    constructor
    · rw [div_le_div_iff₀ hN (by positivity)]
      have := mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ 2 * N by linarith) hπ.le
      linear_combination this
    · rw [div_le_div_iff₀ (by positivity) hN]
      have : 0 ≤ π * (k + 1) := by positivity
      linear_combination this
  have h := tendsto_sum_mul_integral_partition (g := F) (h := fun _ => 1)
    (continuous_latticeKernel c) continuous_const pi_pos.le hmem
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h
  have h' : Tendsto (fun M : ℕ => ∑ k ∈ range M, F (τ M k) * (π / M)) atTop
      (𝓝 (∫ s in 0..π, F s)) := by
    refine (tendsto_add_atTop_iff_nat 1).1 (h.congr fun n => Finset.sum_congr rfl fun k _ => ?_)
    congr 1
    unfold partitionPoint
    push_cast
    ring
  have hodd : Tendsto (fun M : ℕ => (2 * M + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hfrac : Tendsto (fun M : ℕ => 2 * (M : ℝ) / (2 * M + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun M : ℕ => 1 - (2 * M + 1 : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hodd.inv_tendsto_atTop
    rw [sub_zero] at h1
    refine h1.congr fun M => ?_
    have : (2 * M + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hlim : Tendsto (fun M : ℕ => c / (2 * M + 1)
      + (2 * (M : ℝ) / (2 * M + 1)) * (∑ k ∈ range M, F (τ M k) * (π / M)) / π) atTop
      (𝓝 (0 + 1 * (∫ s in 0..π, F s) / π)) :=
    (tendsto_const_nhds.div_atTop hodd).add ((hfrac.mul h').div_const π)
  rw [zero_add, one_mul, ← latticeDisplacement_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have : (2 * M + 1 : ℝ) ≠ 0 := by positivity
  have := pi_ne_zero
  rw [← Finset.sum_mul, add_div]
  congr 1
  change 2 * (M : ℝ) / (2 * M + 1) * ((∑ k ∈ range M, F (τ M k)) * (π / M)) / π
    = 2 * (∑ j ∈ range M, F (τ M j)) / (2 * M + 1)
  field_simp

/-! ### The growth like `√c` -/

private theorem one_sub_exp_neg_div_le {h : ℝ} (hh : 0 < h) : (1 - exp (-h)) / h ≤ min 1 h⁻¹ := by
  refine le_min ?_ ?_
  · rw [div_le_one hh]
    linarith [add_one_le_exp (-h)]
  · rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_pos.2 hh).le (by linarith [exp_pos (-h)])

private theorem min_one_le_of_quadratic {s : ℝ} (hs : 0 < s) :
    min 1 (4 * s ^ 2 / π ^ 2)⁻¹ ≤ (1 + π ^ 2 / 4) * (1 + s ^ 2)⁻¹ := by
  have hπ := pi_pos
  have h1 : (0 : ℝ) < 1 + s ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h1, inv_div]
  rcases le_total (s ^ 2) (π ^ 2 / 4) with h | h
  · refine (mul_le_of_le_one_left h1.le (min_le_left _ _)).trans ?_
    linarith
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) h1.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h2 : π ^ 2 ≤ 4 * s ^ 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ π ^ 2 / 4 by positivity)
    have h4 : π ^ 2 * (1 + s ^ 2) = π ^ 2 + π ^ 2 * s ^ 2 := by ring
    have h5 : (1 + π ^ 2 / 4) * (4 * s ^ 2) = 4 * s ^ 2 + π ^ 2 * s ^ 2 := by ring
    linarith

/-- `∫₀^∞ (1 - e^{-s²})/s² ds = √π`. -/
theorem integral_one_sub_exp_neg_sq_div_sq :
    ∫ s in Ioi (0 : ℝ), (1 - exp (-s ^ 2)) / s ^ 2 = √π := by
  set G : ℝ → ℝ := fun s => -((1 - exp (-s ^ 2)) / s) with hG
  set g : ℝ → ℝ := fun s => (1 - exp (-s ^ 2)) / s ^ 2 with hg
  have hbound : ∀ s : ℝ, 0 < s → 0 ≤ g s ∧ g s ≤ min 1 (s ^ 2)⁻¹ := by
    intro s hs
    have h2 : (0 : ℝ) < s ^ 2 := pow_pos hs 2
    exact ⟨div_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 h2.le))) h2.le,
      one_sub_exp_neg_div_le h2⟩
  have hgint : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono' (g := fun s => 2 * (1 + s ^ 2)⁻¹)
      (integrable_inv_one_add_sq.const_mul 2).integrableOn
      (by fun_prop : Measurable g).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have h2 : (0 : ℝ) < s ^ 2 := pow_pos hs 2
    have h1 : (0 : ℝ) < 1 + s ^ 2 := by positivity
    rw [Real.norm_of_nonneg (hbound s hs).1, ← div_eq_mul_inv, le_div_iff₀ h1]
    have ha := mul_le_mul_of_nonneg_right ((hbound s hs).2.trans (min_le_left _ _))
      (show (0 : ℝ) ≤ 1 by norm_num)
    have hb : g s * s ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right ((hbound s hs).2.trans (min_le_right _ _)) h2.le
      rwa [inv_mul_cancel₀ h2.ne'] at this
    rw [mul_add]
    linarith
  have hexp : IntegrableOn (fun s : ℝ => 2 * exp (-s ^ 2)) (Ioi 0) := by
    have := (integrable_exp_neg_mul_sq one_pos).const_mul 2
    simpa using this.integrableOn
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt G (g s - 2 * exp (-s ^ 2)) s := by
    intro s (hs : 0 < s)
    have h1 : HasDerivAt (fun s : ℝ => 1 - exp (-s ^ 2)) (2 * s * exp (-s ^ 2)) s := by
      refine (((hasDerivAt_pow 2 s).fun_neg.exp).const_sub 1).congr_deriv ?_
      push_cast
      ring
    refine ((h1.fun_div (hasDerivAt_id' s) hs.ne').fun_neg).congr_deriv ?_
    have := hs.ne'
    simp only [hg]
    field_simp
    ring
  have hG0 : ContinuousWithinAt G (Ici 0) 0 := by
    have h0 : G 0 = 0 := by simp [hG]
    rw [ContinuousWithinAt, h0]
    refine squeeze_zero_norm' (a := fun s => s) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
      rcases hs.eq_or_lt with rfl | hs'
      · simp [h0]
      have h2 : (0 : ℝ) < s ^ 2 := pow_pos hs' 2
      have h3 : G s = -(g s * s) := by
        simp only [hG, hg]
        have := hs'.ne'
        field_simp
      rw [h3, norm_neg, Real.norm_of_nonneg (mul_nonneg (hbound s hs').1 hs)]
      exact mul_le_of_le_one_left hs ((hbound s hs').2.trans (min_le_left _ _))
    · exact tendsto_id.mono_left nhdsWithin_le_nhds
  have hGtop : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s : ℝ => s⁻¹) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with s hs
    have h1 : 0 ≤ 1 - exp (-s ^ 2) :=
      sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg s)))
    simp only [hG]
    rw [norm_neg, Real.norm_of_nonneg (div_nonneg h1 hs.le), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_pos.2 hs).le (by linarith [exp_pos (-s ^ 2)])
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto hG0 hderiv (hgint.sub hexp) hGtop
  have h0 : G 0 = 0 := by simp [hG]
  rw [h0, sub_zero, MeasureTheory.integral_sub hgint hexp,
    MeasureTheory.integral_const_mul] at hmain
  have hgauss : ∫ s in Ioi (0 : ℝ), exp (-s ^ 2) = √π / 2 := by
    have := integral_gaussian_Ioi 1
    simpa using this
  rw [hgauss] at hmain
  linarith

/-- **The mean grows like `√(c/π)`.** -/
theorem tendsto_latticeDisplacement_div_sqrt :
    Tendsto (fun c => latticeDisplacement c / √c) atTop (𝓝 (√π)⁻¹) := by
  have hπ := pi_pos
  -- after the substitution `q = s/√c`
  set F : ℝ → ℝ → ℝ := fun c s =>
    (Ioc 0 (π * √c)).indicator (fun s => latticeKernel c (s / √c) / c) s with hF
  have hlim : Tendsto (fun c => ∫ s in Ioi (0 : ℝ), F c s) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), (1 - exp (-s ^ 2)) / s ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => (1 + π ^ 2 / 4) * (1 + s ^ 2)⁻¹) (Eventually.of_forall fun c => ?_) ?_
      (integrable_inv_one_add_sq.const_mul _).integrableOn ?_
    · exact ((((continuous_latticeKernel c).comp (continuous_id.div_const _)).div_const
        c).aestronglyMeasurable).indicator measurableSet_Ioc
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      simp only [hF, indicator_apply]
      split_ifs with h
      swap
      · rw [norm_zero]
        positivity
      have hsc : 0 < √c := sqrt_pos.2 hc
      set θ := s / √c / 2 with hθ
      have hθ0 : 0 < θ := by positivity
      have hθ2 : θ ≤ π / 2 := by
        rw [hθ]
        exact div_le_div_of_nonneg_right ((div_le_iff₀ hsc).2 h.2) two_pos.le
      have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
      have hj : 2 / π * θ ≤ sin θ := mul_le_sin hθ0.le hθ2
      set H := 4 * sin θ ^ 2 * c with hH
      have hH0 : 0 < H := by positivity
      have hsq : 4 * s ^ 2 / π ^ 2 ≤ H := by
        have h1 : (2 / π * θ) ^ 2 ≤ sin θ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hj 2
        have h2 : 4 * (2 / π * θ) ^ 2 * c = 4 * s ^ 2 / π ^ 2 := by
          have h3 : θ ^ 2 = s ^ 2 / (4 * c) := by
            rw [hθ, div_pow, div_pow, sq_sqrt hc.le]
            ring
          rw [mul_pow, h3]
          field_simp
          ring
        rw [← h2, hH]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hc.le
      have hval : latticeKernel c (s / √c) / c = (1 - exp (-H)) / H := by
        rw [latticeKernel_eq_div c (by rw [← hθ]; exact hsin.ne'), ← hθ, div_div, hH,
          neg_mul]
      have hnn : 0 ≤ (1 - exp (-H)) / H :=
        div_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 hH0.le))) hH0.le
      rw [hval, Real.norm_of_nonneg hnn]
      refine (one_sub_exp_neg_div_le hH0).trans ((min_le_min le_rfl ?_).trans
        (min_one_le_of_quadratic hs))
      exact inv_anti₀ (by positivity) hsq
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hsqrt : Tendsto (fun c : ℝ => √c) atTop atTop := tendsto_sqrt_atTop
      have hθ : Tendsto (fun c : ℝ => s / √c / 2) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := s)).div_atTop hsqrt
        simpa using this.div_const 2
      -- `4 c sin²(s/(2√c)) → s²`
      have hsinc : Tendsto (fun c : ℝ => sinc (s / √c / 2)) atTop (𝓝 1) := by
        have := (continuous_sinc.tendsto 0).comp hθ
        rwa [sinc_zero] at this
      have hH : Tendsto (fun c : ℝ => 4 * sin (s / √c / 2) ^ 2 * c) atTop (𝓝 (s ^ 2)) := by
        have h1 := (hsinc.pow 2).const_mul (s ^ 2)
        rw [one_pow, mul_one] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
        have hsc : 0 < √c := sqrt_pos.2 hc
        have hθ0 : s / √c / 2 ≠ 0 := by positivity
        have h2 : (s / √c / 2) ^ 2 = s ^ 2 / (4 * c) := by
          rw [div_pow, div_pow, sq_sqrt hc.le]
          ring
        rw [sinc_of_ne_zero hθ0, div_pow, h2]
        have := hs.ne'
        have := hc.ne'
        field_simp
      have hlim : Tendsto (fun c : ℝ => (1 - exp (-(4 * sin (s / √c / 2) ^ 2 * c)))
          / (4 * sin (s / √c / 2) ^ 2 * c)) atTop (𝓝 ((1 - exp (-s ^ 2)) / s ^ 2)) :=
        (tendsto_const_nhds.sub hH.neg.rexp).div hH (pow_pos hs 2).ne'
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        (hsqrt.const_mul_atTop hπ).eventually_ge_atTop s] with c hc hsc
      have hsc0 : 0 < √c := sqrt_pos.2 hc
      have hsin : 0 < sin (s / √c / 2) := by
        refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
        have : s / √c ≤ π := (div_le_iff₀ hsc0).2 hsc
        linarith
      simp only [hF]
      rw [indicator_of_mem (Set.mem_Ioc.2 ⟨hs, hsc⟩), latticeKernel_eq_div c hsin.ne', neg_mul]
      exact (div_div _ _ _).symm
  rw [integral_one_sub_exp_neg_sq_div_sq] at hlim
  have hval : √π / π = (√π)⁻¹ := sqrt_div_self
  have h := hlim.div_const π
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  have hsc : 0 < √c := sqrt_pos.2 hc
  have h1 : ∫ s in Ioi (0 : ℝ), F c s
      = (∫ q in 0..π, latticeKernel c q) / √c := by
    simp only [hF]
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_div,
      intervalIntegral.integral_comp_div (latticeKernel c) hsc.ne', zero_div,
      mul_div_cancel_right₀ _ hsc.ne', smul_eq_mul, div_eq_div_iff hc.ne' hsc.ne']
    rw [mul_right_comm, mul_self_sqrt hc.le, mul_comm]
  rw [h1, latticeDisplacement_eq]
  ring

end PhysicsMath.Mathematics
