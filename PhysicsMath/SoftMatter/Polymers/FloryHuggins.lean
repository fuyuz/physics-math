module

public import PhysicsMath.Mathematics.CommonTangent
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Polymer solutions: the theory of Flory and Huggins

A solution of polymers of `M` segments, on a lattice with volume fraction `φ` of polymer, has per
site and over `T` the free energy
`f(φ) = (φ/M) log φ + (1-φ) log (1-φ) + χ φ (1-φ)`: the entropy of mixing, smaller for long chains
since only their centres move freely, and a contact energy `χ`. The mixture stays homogeneous while
`f` is convex, and separates into a dilute and a concentrated phase for
`χ > χ_c = (1 + 1/√M)²/2`.

## Physical assumptions
- The free energy `f` is an **input**, the mean-field approximation of the lattice model. It is not
  derived from a partition function, and fluctuations are neglected.
- Coexisting phases of one solution minimize `∑ v_i f(φ_i)` at fixed total amounts `∑ v_i = 1`,
  `∑ v_i φ_i = φ`; interfaces cost nothing in a large system.

## Main definitions
- `floryHuggins`, `criticalChi`, `criticalFraction`

## Main results
- `convexOn_floryHuggins_iff`: `f` is convex exactly for `χ ≤ χ_c`
- `floryHuggins_le_mixture`: then the homogeneous mixture has the lowest free energy
- `exists_separation_lower`: for `χ > χ_c` separation lowers it at `φ_c = 1/(1 + √M)`
- `exists_coexisting_phases`: **the common tangent**: two phases `φ₁ < φ_c < φ₂` with equal
  chemical potentials and osmotic pressure
- `le_mixture_of_coexisting`: no mixture of phases has a lower free energy

## Not covered
Spatially varying concentrations and interfaces, spinodal decomposition and other dynamics,
polydispersity, fluctuations and the critical exponents.

## References
- P. J. Flory, *Thermodynamics of high polymer solutions*, J. Chem. Phys. **10**, 51 (1942)
- M. L. Huggins, *Solutions of long chain compounds*, J. Chem. Phys. **9**, 440 (1941)
-/

@[expose] public section

open Real Set Finset PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.SoftMatter.Polymers

/-- **The free energy of Flory and Huggins** per lattice site, over `T`. -/
noncomputable def floryHuggins (M χ φ : ℝ) : ℝ :=
  φ / M * log φ + (1 - φ) * log (1 - φ) + χ * (φ * (1 - φ))

/-- The critical interaction `χ_c = (1 + 1/√M)²/2`. -/
noncomputable def criticalChi (M : ℝ) : ℝ := (1 + (√M)⁻¹) ^ 2 / 2

/-- The critical volume fraction `φ_c = 1/(1 + √M)`. -/
noncomputable def criticalFraction (M : ℝ) : ℝ := (1 + √M)⁻¹

/-- The derivative `f'(φ)`, the exchange chemical potential over `T`. -/
noncomputable def floryHugginsSlope (M χ φ : ℝ) : ℝ :=
  (log φ + 1) / M - (log (1 - φ) + 1) + χ * (1 - 2 * φ)

variable {M χ φ : ℝ}

theorem criticalFraction_mem (hM : 0 < M) : criticalFraction M ∈ Ioo (0 : ℝ) 1 := by
  have h := sqrt_pos.2 hM
  exact ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

theorem continuous_floryHuggins (M χ : ℝ) : Continuous (floryHuggins M χ) := by
  have h : floryHuggins M χ = fun φ => φ * log φ / M + (1 - φ) * log (1 - φ)
      + χ * (φ * (1 - φ)) := by
    funext φ
    rw [floryHuggins]
    ring
  rw [h]
  have h1 := continuous_mul_log
  have h2 : Continuous fun φ : ℝ => (1 - φ) * log (1 - φ) :=
    h1.comp (continuous_const.sub continuous_id)
  fun_prop

theorem hasDerivAt_floryHuggins (h0 : φ ≠ 0) (h1 : φ ≠ 1) :
    HasDerivAt (floryHuggins M χ) (floryHugginsSlope M χ φ) φ := by
  have h2 : (1 : ℝ) - φ ≠ 0 := sub_ne_zero.2 h1.symm
  have hs : HasDerivAt (fun x : ℝ => 1 - x) (-1) φ := (hasDerivAt_id' φ).const_sub 1
  have h := ((((hasDerivAt_id' φ).div_const M).mul (hasDerivAt_log h0)).add
    (hs.mul (hs.log h2))).add (((hasDerivAt_id' φ).mul hs).const_mul χ)
  refine h.congr_deriv ?_
  rw [floryHugginsSlope]
  field_simp
  ring

private theorem hasDerivAt_floryHugginsSlope (h0 : φ ≠ 0) (h1 : φ ≠ 1) :
    HasDerivAt (floryHugginsSlope M χ) (1 / (M * φ) + 1 / (1 - φ) - 2 * χ) φ := by
  have h2 : (1 : ℝ) - φ ≠ 0 := sub_ne_zero.2 h1.symm
  have hs : HasDerivAt (fun x : ℝ => 1 - x) (-1) φ := (hasDerivAt_id' φ).const_sub 1
  have h := ((((hasDerivAt_log h0).add_const 1).div_const M).sub
    ((hs.log h2).add_const 1)).add ((((hasDerivAt_id' φ).const_mul 2).const_sub 1).const_mul χ)
  refine h.congr_deriv ?_
  rw [one_div, mul_inv]
  ring

/-- `1/(Mφ) + 1/(1-φ)` is smallest at `φ_c`, where it is `2 χ_c`. -/
private theorem curvature_eq (hM : 0 < M) (h : φ ∈ Ioo (0 : ℝ) 1) :
    1 / (M * φ) + 1 / (1 - φ)
      = 2 * criticalChi M + ((1 + √M) * φ - 1) ^ 2 / (M * φ * (1 - φ)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ M = s ^ 2 :=
    ⟨√M, sqrt_pos.2 hM, (sq_sqrt hM.le).symm⟩
  have h0 := h.1.ne'
  have h1 := (sub_pos.2 h.2).ne'
  rw [criticalChi, sqrt_sq hs.le]
  field_simp
  ring

/-- **The mixture is convex exactly up to the critical interaction.** -/
theorem convexOn_floryHuggins (hM : 0 < M) (h : χ ≤ criticalChi M) :
    ConvexOn ℝ (Icc 0 1) (floryHuggins M χ) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (continuous_floryHuggins M χ).continuousOn (f' := floryHugginsSlope M χ)
    (f'' := fun φ => 1 / (M * φ) + 1 / (1 - φ) - 2 * χ) ?_ ?_ ?_
  all_goals
    rw [interior_Icc]
    intro x hx
  · exact (hasDerivAt_floryHuggins hx.1.ne' hx.2.ne).hasDerivWithinAt
  · exact (hasDerivAt_floryHugginsSlope hx.1.ne' hx.2.ne).hasDerivWithinAt
  · have h1 : 0 ≤ ((1 + √M) * x - 1) ^ 2 / (M * x * (1 - x)) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hM.le hx.1.le) (sub_nonneg.2 hx.2.le))
    rw [curvature_eq hM hx]
    linarith

/-- Above `χ_c` the free energy is strictly concave around `φ_c`. -/
private theorem exists_strictConcaveOn (hM : 0 < M) (h : criticalChi M < χ) :
    ∃ δ > 0, Icc (criticalFraction M - δ) (criticalFraction M + δ) ⊆ Ioo 0 1 ∧
      StrictConcaveOn ℝ (Icc (criticalFraction M - δ) (criticalFraction M + δ))
        (floryHuggins M χ) := by
  set c := criticalFraction M with hc
  have hcm := criticalFraction_mem hM
  have hgc : ContinuousAt (fun x => 1 / (M * x) + 1 / (1 - x) - 2 * χ) c := by
    refine ((continuousAt_const.div (by fun_prop) (mul_pos hM hcm.1).ne').add
      (continuousAt_const.div (by fun_prop) (sub_pos.2 hcm.2).ne')).sub continuousAt_const
  have hneg : 1 / (M * c) + 1 / (1 - c) - 2 * χ < 0 := by
    have h1 : (1 + √M) * c - 1 = 0 := by
      rw [hc, criticalFraction, mul_inv_cancel₀ (by positivity), sub_self]
    rw [curvature_eq hM hcm, h1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
    linarith
  have hev : ∀ᶠ x in 𝓝 c, 1 / (M * x) + 1 / (1 - x) - 2 * χ < 0 ∧ x ∈ Ioo (0 : ℝ) 1 :=
    (hgc.eventually_lt_const hneg).and (Ioo_mem_nhds hcm.1 hcm.2)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hsub : ∀ x ∈ Icc (c - ε / 2) (c + ε / 2),
      1 / (M * x) + 1 / (1 - x) - 2 * χ < 0 ∧ x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨ε / 2, by positivity, fun x hx => (hsub x hx).2, ?_⟩
  refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
    (continuous_floryHuggins M χ).continuousOn fun x hx => ?_
  obtain ⟨hn, hx01⟩ := hsub x (interior_subset hx)
  have hd : deriv (floryHuggins M χ) =ᶠ[𝓝 x] floryHugginsSlope M χ := by
    filter_upwards [Ioo_mem_nhds hx01.1 hx01.2] with y hy
    exact (hasDerivAt_floryHuggins hy.1.ne' hy.2.ne).deriv
  rw [Function.iterate_succ_apply, Function.iterate_one, hd.deriv_eq,
    (hasDerivAt_floryHugginsSlope hx01.1.ne' hx01.2.ne).deriv]
  exact hn

/-- **Above `χ_c` the homogeneous mixture of the critical composition is unstable**: separating it
into equal volumes of two other compositions lowers the free energy. -/
theorem exists_separation_lower (hM : 0 < M) (h : criticalChi M < χ) :
    ∃ φ₁ ∈ Icc (0 : ℝ) 1, ∃ φ₂ ∈ Icc (0 : ℝ) 1, (φ₁ + φ₂) / 2 = criticalFraction M ∧
      (floryHuggins M χ φ₁ + floryHuggins M χ φ₂) / 2 < floryHuggins M χ (criticalFraction M) := by
  obtain ⟨δ, hδ, hsub, hconc⟩ := exists_strictConcaveOn hM h
  set c := criticalFraction M
  have h1 : c - δ ∈ Icc (c - δ) (c + δ) := ⟨le_rfl, by linarith⟩
  have h2 : c + δ ∈ Icc (c - δ) (c + δ) := ⟨by linarith, le_rfl⟩
  refine ⟨c - δ, Ioo_subset_Icc_self (hsub h1), c + δ, Ioo_subset_Icc_self (hsub h2), by ring, ?_⟩
  have h3 := hconc.2 h1 h2 (by linarith : c - δ ≠ c + δ) 
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h4 : (1 / 2 : ℝ) • (c - δ) + (1 / 2 : ℝ) • (c + δ) = c := by
    simp only [smul_eq_mul]
    ring
  rw [h4] at h3
  simp only [smul_eq_mul] at h3
  linarith

/-- `f` is convex on `[0, 1]` exactly for `χ ≤ χ_c`. -/
theorem convexOn_floryHuggins_iff (hM : 0 < M) :
    ConvexOn ℝ (Icc 0 1) (floryHuggins M χ) ↔ χ ≤ criticalChi M := by
  refine ⟨fun hconv => not_lt.1 fun h => ?_, convexOn_floryHuggins hM⟩
  obtain ⟨φ₁, h1, φ₂, h2, hm, hlt⟩ := exists_separation_lower hM h
  have h3 := hconv.2 h1 h2 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h4 : (1 / 2 : ℝ) • φ₁ + (1 / 2 : ℝ) • φ₂ = criticalFraction M := by
    rw [← hm, smul_eq_mul, smul_eq_mul]
    ring
  rw [h4] at h3
  simp only [smul_eq_mul] at h3
  linarith

/-- **For `χ ≤ χ_c` the homogeneous mixture has the lowest free energy**: no mixture of phases with
the volume fractions `v i` and the same amount of polymer has less. -/
theorem floryHuggins_le_mixture (hM : 0 < M) (h : χ ≤ criticalChi M) {ι : Type*}
    (t : Finset ι) {v x : ι → ℝ} (hv : ∀ i ∈ t, 0 ≤ v i) (hv1 : ∑ i ∈ t, v i = 1)
    (hx : ∀ i ∈ t, x i ∈ Icc (0 : ℝ) 1) :
    floryHuggins M χ (∑ i ∈ t, v i * x i) ≤ ∑ i ∈ t, v i * floryHuggins M χ (x i) := by
  simpa only [smul_eq_mul] using (convexOn_floryHuggins hM h).map_sum_le hv hv1 hx

private theorem exists_below_zero (hM : 0 < M) (χ s : ℝ) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ x ∈ Ioc 0 c, floryHuggins M χ x - s * x < floryHuggins M χ 0 := by
  set x := min c (exp (-(M * (|χ| + |s| + 1)))) with hx
  have hx0 : 0 < x := lt_min hc (exp_pos _)
  have hx1 : x < 1 := (min_le_left _ _).trans_lt hc1
  have hlog : log x ≤ -(M * (|χ| + |s| + 1)) := by
    have h := log_le_log hx0 (min_le_right c (exp (-(M * (|χ| + |s| + 1)))))
    rwa [log_exp] at h
  have h1 : log x / M ≤ -(|χ| + |s| + 1) := by
    rw [div_le_iff₀ hM]
    linarith
  refine ⟨x, ⟨hx0, min_le_left _ _⟩, ?_⟩
  have h2 : (1 - x) * log (1 - x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (log_nonpos (by linarith) (by linarith))
  have h3 : χ * (x * (1 - x)) ≤ |χ| * x :=
    (mul_le_mul_of_nonneg_right (le_abs_self χ) (mul_nonneg hx0.le (by linarith))).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hx0.le (by linarith)) (abs_nonneg _))
  have h4 : -(s * x) ≤ |s| * x := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_abs s) hx0.le
  have h5 := mul_le_mul_of_nonneg_left h1 hx0.le
  have h6 : x / M * log x = x * (log x / M) := by ring
  have h0 : floryHuggins M χ 0 = 0 := by simp [floryHuggins]
  rw [h0, floryHuggins, h6]
  linarith

private theorem exists_below_one (hM : 0 < M) (χ s : ℝ) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ x ∈ Ico c 1, floryHuggins M χ x - s * x < floryHuggins M χ 1 - s := by
  set y := min (1 - c) (exp (-(|χ| + |s| + 1))) with hy
  have hy0 : 0 < y := lt_min (by linarith) (exp_pos _)
  have hy1 : y < 1 := (min_le_left _ _).trans_lt (by linarith)
  have hlog : log y ≤ -(|χ| + |s| + 1) := by
    have h := log_le_log hy0 (min_le_right (1 - c) (exp (-(|χ| + |s| + 1))))
    rwa [log_exp] at h
  refine ⟨1 - y, ⟨by linarith [min_le_left (1 - c) (exp (-(|χ| + |s| + 1)))], by linarith⟩, ?_⟩
  have h2 : (1 - y) / M * log (1 - y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) hM.le)
      (log_nonpos (by linarith) (by linarith))
  have h3 : χ * ((1 - y) * y) ≤ |χ| * y :=
    (mul_le_mul_of_nonneg_right (le_abs_self χ) (mul_nonneg (by linarith) hy0.le)).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hy0.le (by linarith)) (abs_nonneg _))
  have h4 : s * y ≤ |s| * y := mul_le_mul_of_nonneg_right (le_abs_self s) hy0.le
  have h5 := mul_le_mul_of_nonneg_left hlog hy0.le
  have h0 : floryHuggins M χ 1 = 0 := by simp [floryHuggins]
  rw [h0, floryHuggins, sub_sub_cancel]
  linarith

/-- **The common tangent**: for `χ > χ_c` there are a dilute phase `φ₁` and a concentrated phase
`φ₂` with the same chemical potential `μ`, whose common tangent lies below `f`. -/
theorem exists_coexisting_phases (hM : 0 < M) (h : criticalChi M < χ) :
    ∃ μ φ₁ φ₂, φ₁ ∈ Ioo 0 (criticalFraction M) ∧ φ₂ ∈ Ioo (criticalFraction M) 1 ∧
      floryHugginsSlope M χ φ₁ = μ ∧ floryHugginsSlope M χ φ₂ = μ ∧
      floryHuggins M χ φ₂ = floryHuggins M χ φ₁ + μ * (φ₂ - φ₁) ∧
      ∀ φ ∈ Icc (0 : ℝ) 1, floryHuggins M χ φ₁ + μ * (φ - φ₁) ≤ floryHuggins M χ φ := by
  have hc := criticalFraction_mem hM
  obtain ⟨δ, hδ, hsub, hconc⟩ := exists_strictConcaveOn hM h
  set c := criticalFraction M
  obtain ⟨μ, a, b, ha, hb, hle, hab⟩ := exists_common_tangent
    (continuous_floryHuggins M χ).continuousOn hc
    (fun s => exists_below_zero hM χ s hc.1 hc.2) (fun s => exists_below_one hM χ s hc.1 hc.2)
    (fun s hmin => by
      have h1 : c - δ ∈ Icc (c - δ) (c + δ) := ⟨le_rfl, by linarith⟩
      have h2 : c + δ ∈ Icc (c - δ) (c + δ) := ⟨by linarith, le_rfl⟩
      have h3 := hconc.2 h1 h2 (by linarith : c - δ ≠ c + δ)
        (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      have h4 : (1 / 2 : ℝ) • (c - δ) + (1 / 2 : ℝ) • (c + δ) = c := by
        simp only [smul_eq_mul]
        ring
      rw [h4] at h3
      simp only [smul_eq_mul] at h3
      have h5 := isMinOn_iff.1 hmin _ (Ioo_subset_Icc_self (hsub h1))
      have h6 := isMinOn_iff.1 hmin _ (Ioo_subset_Icc_self (hsub h2))
      linarith)
  -- at an interior point of contact the slopes agree
  have hslope : ∀ x ∈ Ioo (0 : ℝ) 1, floryHuggins M χ x = floryHuggins M χ a + μ * (x - a) →
      floryHugginsSlope M χ x = μ := by
    intro x hx heq
    have hmin : IsLocalMin (fun y => floryHuggins M χ y - μ * y) x := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have h1 := hle y (Ioo_subset_Icc_self hy)
      rw [heq]
      linarith
    have hd := (hasDerivAt_floryHuggins (M := M) (χ := χ) hx.1.ne' hx.2.ne).sub
      ((hasDerivAt_id' x).const_mul μ)
    rw [mul_one] at hd
    exact sub_eq_zero.1 (hmin.hasDerivAt_eq_zero hd)
  exact ⟨μ, a, b, ha, hb, hslope a ⟨ha.1, ha.2.trans hc.2⟩ (by rw [sub_self, mul_zero, add_zero]),
    hslope b ⟨hc.1.trans hb.1, hb.2⟩ hab, hab, hle⟩

/-- **The lever rule is optimal**: if the line through `φ₁` with slope `μ` lies below `f`, every
mixture of phases costs at least the value of that line at the mean composition; two phases on the
line attain it. -/
theorem le_mixture_of_coexisting {μ φ₁ : ℝ}
    (hle : ∀ φ ∈ Icc (0 : ℝ) 1, floryHuggins M χ φ₁ + μ * (φ - φ₁) ≤ floryHuggins M χ φ)
    {ι : Type*} (t : Finset ι) {v x : ι → ℝ} (hv : ∀ i ∈ t, 0 ≤ v i) (hv1 : ∑ i ∈ t, v i = 1)
    (hx : ∀ i ∈ t, x i ∈ Icc (0 : ℝ) 1) :
    floryHuggins M χ φ₁ + μ * (∑ i ∈ t, v i * x i - φ₁)
      ≤ ∑ i ∈ t, v i * floryHuggins M χ (x i) := by
  refine le_of_eq_of_le ?_ (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hle _ (hx i hi))
    (hv i hi))
  have h : ∀ i, v i * (floryHuggins M χ φ₁ + μ * (x i - φ₁))
      = v i * (floryHuggins M χ φ₁ - μ * φ₁) + μ * (v i * x i) := fun i => by ring
  simp only [h]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, hv1]
  ring

end PhysicsMath.SoftMatter.Polymers
