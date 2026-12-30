module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.ElectronScattering

/-!
# The golden rule for a window of `Q²`

Two particles without mass in the centre of momentum frame, the squared amplitude a function of the
momentum and the angle of one final particle, restricted to `Q² = 2|k||p|(1 - cos θ) ∈ [a, b]`
with `0 < a < b ≤ s`. The golden rule then gives `σ = ∫_a^b F(√s/2, 1 - 2Q²/s) dQ² / (16 π s²)`.
Away from the conservation of the energy the window depends on the momentum `r` of the final
particle; it keeps `r` away from `0` and the angle away from the forward direction.

## Physical assumptions
The golden rule `IsCrossSection`.

## Main results
- `isCrossSection_transfer_window_iff`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open MeasureTheory Set Filter Real PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Topology RealInnerProductSpace

variable {a b κ : ℝ} {F : ℝ → ℝ → ℝ}

/-- The squared amplitude divided by `4 r²`, restricted to the window, as a function of the
momentum `r` and the cosine `z` of the angle. -/
private noncomputable def windowKernel (a b κ : ℝ) (F : ℝ → ℝ → ℝ) (r z : ℝ) : ℝ :=
  (Icc a b).indicator (fun _ => F r z / (4 * r ^ 2)) (2 * κ * r * (1 - z))

private theorem measurable_windowKernel (hFm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (windowKernel a b κ F)) := by
  have : Function.uncurry (windowKernel a b κ F)
      = {x : ℝ × ℝ | 2 * κ * x.1 * (1 - x.2) ∈ Icc a b}.indicator
        (fun x => F x.1 x.2 / (4 * x.1 ^ 2)) := by
    funext ⟨r, z⟩
    simp only [windowKernel, Function.uncurry_apply_pair, indicator_apply, Set.mem_ofPred_eq]
  rw [this]
  refine Measurable.indicator ?_ (measurableSet_Icc.preimage (by fun_prop))
  exact hFm.div (by fun_prop)

/-- On the window the momentum is bounded from below and the angle stays away from the forward
direction. -/
private theorem window_bounds (hκ : 0 < κ) {r z : ℝ} (hr : 0 < r)
    (hz : z ∈ Icc (-1 : ℝ) 1) (hw : 2 * κ * r * (1 - z) ∈ Icc a b) :
    a / (4 * κ) ≤ r ∧ ∀ ρ, r ≤ ρ → z ≤ 1 - a / (2 * κ * ρ) := by
  have h1 : 1 - z ≤ 2 := by linarith [hz.1]
  have h2 : 0 ≤ 1 - z := by linarith [hz.2]
  refine ⟨?_, fun ρ hρ => ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    calc a ≤ 2 * κ * r * (1 - z) := hw.1
      _ ≤ 2 * κ * r * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r * (4 * κ) := by ring
  · have hρ0 : 0 < ρ := hr.trans_le hρ
    have : a / (2 * κ * ρ) ≤ 1 - z := by
      rw [div_le_iff₀ (by positivity)]
      calc a ≤ 2 * κ * r * (1 - z) := hw.1
        _ ≤ 2 * κ * ρ * (1 - z) := by gcongr
        _ = (1 - z) * (2 * κ * ρ) := by ring
    linarith

/-- The bound on the kernel that the golden rule asks for. -/
private theorem windowKernel_bound (hκ : 0 < κ) (ha : 0 < a)
    (hF : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Iio 1)) (ρ : ℝ) :
    ∃ C, ∀ r z, 0 < r → r ≤ ρ → z ∈ Icc (-1 : ℝ) 1 →
      r ^ 2 * |windowKernel a b κ F r z| ≤ C := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · exact ⟨0, fun r z hr hrρ _ => absurd (hr.trans_le (hrρ.trans hρ)) (lt_irrefl 0)⟩
  set K : Set (ℝ × ℝ) := Icc (a / (4 * κ)) ρ ×ˢ Icc (-1) (1 - a / (2 * κ * ρ))
  have hK : K ⊆ Ioi 0 ×ˢ Iio 1 := prod_mono
    (fun r hr => lt_of_lt_of_le (div_pos ha (by positivity)) hr.1)
    (fun z hz => lt_of_le_of_lt hz.2 (sub_lt_self _ (div_pos ha (by positivity))))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_bound_of_continuousOn
    (hF.mono hK)
  refine ⟨max (C / 4) 0, fun r z hr hrρ hz => ?_⟩
  simp only [windowKernel, indicator_apply]
  split_ifs with hw
  swap
  · rw [abs_zero, mul_zero]
    exact le_max_right _ _
  have h := window_bounds hκ hr hz hw
  have h' := hC (r, z) ⟨⟨h.1, hrρ⟩, hz.1, h.2 ρ hrρ⟩
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs] at h'
  refine le_max_of_le_left ?_
  rw [abs_div, abs_of_nonneg (show 0 ≤ 4 * r ^ 2 by positivity)]
  have : r ^ 2 * (|F r z| / (4 * r ^ 2)) = |F r z| / 4 := by
    have := hr.ne'
    field_simp
  rw [this]
  linarith

/-- The smallest cosine in the window. -/
private noncomputable def windowLow (b κ r : ℝ) : ℝ := max (-1) (1 - b / (2 * κ * r))

/-- The largest cosine in the window. -/
private noncomputable def windowHigh (a κ r : ℝ) : ℝ := 1 - a / (2 * κ * r)

private theorem windowLow_le_high (hκ : 0 < κ) (ha : 0 < a) (hab : a < b) {r : ℝ}
    (hr : a < 4 * κ * r) :
    windowLow b κ r ≤ windowHigh a κ r ∧ windowHigh a κ r ≤ 1 := by
  have hr0 : 0 < r := pos_of_mul_pos_right (ha.trans hr) (by positivity)
  have h2 : 0 < 2 * κ * r := by positivity
  refine ⟨max_le ?_ ?_, sub_le_self _ (div_nonneg ha.le h2.le)⟩
  · have : a / (2 * κ * r) ≤ 2 := by
      rw [div_le_iff₀ h2]
      linarith
    simp only [windowHigh]
    linarith
  · exact sub_le_sub_left (div_le_div_of_nonneg_right hab.le h2.le) 1

/-- The integral over the angle is that over the window. -/
private theorem integral_windowKernel (hκ : 0 < κ) (ha : 0 < a) (hab : a < b) {r : ℝ}
    (hr : a < 4 * κ * r) :
    r ^ 2 * ∫ z in (-1 : ℝ)..1, windowKernel a b κ F r z
      = (∫ z in windowLow b κ r..windowHigh a κ r, F r z) / 4 := by
  have hr0 : 0 < r := pos_of_mul_pos_right (ha.trans hr) (by positivity)
  have h2 : 0 < 2 * κ * r := by positivity
  obtain ⟨h1, h1'⟩ := windowLow_le_high hκ ha hab hr
  have hset : ∀ z, 2 * κ * r * (1 - z) ∈ Icc a b
      ↔ z ∈ Icc (1 - b / (2 * κ * r)) (windowHigh a κ r) := by
    intro z
    simp only [windowHigh, mem_Icc]
    rw [sub_le_comm, le_sub_comm, div_le_iff₀' h2, le_div_iff₀' h2, and_comm]
  have hg : windowKernel a b κ F r
      = (Icc (1 - b / (2 * κ * r)) (windowHigh a κ r)).indicator
        (fun z => F r z / (4 * r ^ 2)) := by
    funext z
    simp only [windowKernel, indicator_apply, hset]
  have hinter : Icc (-1 : ℝ) 1 ∩ Icc (1 - b / (2 * κ * r)) (windowHigh a κ r)
      = Icc (windowLow b κ r) (windowHigh a κ r) := by
    rw [Icc_inter_Icc]
    exact congrArg₂ Icc rfl (min_eq_right h1')
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le h1,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, hg,
    setIntegral_indicator measurableSet_Icc, hinter, integral_div]
  have := hr0.ne'
  field_simp

/-- The integrated kernel is continuous at the momentum `κ` of energy conservation. -/
private theorem continuousAt_integral_windowKernel (hκ0 : 0 < κ) (ha : 0 < a) (hab : a < b)
    (haκ : a < 4 * κ * κ) (hF : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Iio 1)) :
    ContinuousAt (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, windowKernel a b κ F r z) κ := by
  set z0 : ℝ := 1 - a / (4 * κ * κ) with hz0
  have hz01 : z0 < 1 := sub_lt_self _ (div_pos ha (by positivity))
  set G : ℝ → ℝ → ℝ := fun r z => F (max r (κ / 2)) (min z z0) with hG
  have hGc : Continuous (Function.uncurry G) := by
    have : Function.uncurry G = Function.uncurry F ∘ fun x => (max x.1 (κ / 2), min x.2 z0) := rfl
    rw [this]
    refine hF.comp_continuous (by fun_prop) fun x => ?_
    exact ⟨lt_of_lt_of_le (half_pos hκ0) (le_max_right _ _),
      lt_of_le_of_lt (min_le_right _ _) hz01⟩
  have hloc : ContinuousAt (windowLow b κ) κ ∧ ContinuousAt (windowHigh a κ) κ := by
    have h0 : 2 * κ * κ ≠ 0 := by positivity
    constructor
    · exact continuousAt_const.max (continuousAt_const.sub
        (continuousAt_const.div (by fun_prop) h0))
    · exact continuousAt_const.sub (continuousAt_const.div (by fun_prop) h0)
  have hprim : Continuous fun x : ℝ × ℝ => ∫ z in (0 : ℝ)..x.2, G x.1 z :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) hGc
  have h1 : ContinuousAt (fun r => ((∫ z in (0 : ℝ)..windowHigh a κ r, G r z)
      - ∫ z in (0 : ℝ)..windowLow b κ r, G r z) / 4) κ :=
    ((hprim.continuousAt.comp (continuousAt_id.prodMk hloc.2)).sub
      (hprim.continuousAt.comp (continuousAt_id.prodMk hloc.1))).div_const 4
  refine h1.congr ?_
  have hev : ∀ᶠ r in 𝓝 κ, κ / 2 < r ∧ r < 2 * κ ∧ a < 4 * κ * r := by
    refine (eventually_gt_nhds (half_lt_self hκ0)).and
      ((eventually_lt_nhds (by linarith)).and ?_)
    exact (continuous_const.mul continuous_id).continuousAt.eventually (eventually_gt_nhds haκ)
  filter_upwards [hev] with r ⟨hr1, hr2, hr3⟩
  have hr0 : 0 < r := (half_pos hκ0).trans hr1
  have hGc' : Continuous (G r) := hGc.comp (by fun_prop : Continuous fun z : ℝ => (r, z))
  rw [integral_windowKernel hκ0 ha hab hr3, intervalIntegral.integral_interval_sub_left
    (hGc'.intervalIntegrable _ _) (hGc'.intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le (windowLow_le_high hκ0 ha hab hr3).1] at hz
  have hhiz : windowHigh a κ r ≤ z0 := by
    refine sub_le_sub_left (div_le_div_of_nonneg_left ha.le (by positivity) ?_) 1
    calc 2 * κ * r ≤ 2 * κ * (2 * κ) := by gcongr
      _ = 4 * κ * κ := by ring
  simp only [hG, max_eq_left hr1.le, min_eq_left (hz.2.trans hhiz)]

/-- At the momentum of energy conservation the integral over the angle is one over `Q²`. -/
private theorem integral_windowKernel_eq {s : ℝ} (hs : 0 < s) (hκ0 : 0 < κ) (hsκ : s = 4 * κ ^ 2)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ s) :
    (∫ z in (-1 : ℝ)..1, windowKernel a b κ F κ z) / (32 * π)
      = (∫ Q2 in a..b, F κ (1 - 2 * Q2 / s)) / (16 * π * s ^ 2) := by
  have haκ : a < 4 * κ * κ := by
    refine (hab.trans_le hb).trans_eq ?_
    rw [hsκ]
    ring
  have h1 := integral_windowKernel (F := F) hκ0 ha hab haκ
  have hlo : windowLow b κ κ = 1 - 2 * b / s := by
    have e : b / (2 * κ * κ) = 2 * b / s := by
      rw [hsκ]
      field_simp
      ring
    have : 2 * b / s ≤ 2 := by
      rw [div_le_iff₀ hs]
      linarith
    simp only [windowLow, e]
    exact max_eq_right (by linarith)
  have hhi : windowHigh a κ κ = 1 - 2 * a / s := by
    simp only [windowHigh]
    rw [hsκ]
    field_simp
    ring
  have hsub : ∫ Q2 in a..b, F κ (1 - 2 * Q2 / s)
      = s / 2 * ∫ z in (1 - 2 * b / s)..(1 - 2 * a / s), F κ z := by
    have e : ∀ Q2 : ℝ, 1 - 2 * Q2 / s = 1 - (2 / s) * Q2 := fun Q2 => by ring
    simp only [e]
    rw [intervalIntegral.integral_comp_sub_mul (F κ) (div_ne_zero two_ne_zero hs.ne'),
      smul_eq_mul, inv_div]
  rw [hsub, ← hlo, ← hhi]
  have e2 : ∫ z in (-1 : ℝ)..1, windowKernel a b κ F κ z
      = (∫ z in windowLow b κ κ..windowHigh a κ κ, F κ z) / s := by
    have hs4 : s / 4 = κ ^ 2 := by
      rw [hsκ]
      ring
    have h3 : (s / 4) * ∫ z in (-1 : ℝ)..1, windowKernel a b κ F κ z
        = (∫ z in windowLow b κ κ..windowHigh a κ κ, F κ z) / 4 := by
      rw [hs4]
      exact h1
    have := hs.ne'
    field_simp
    field_simp at h3
    linear_combination h3
  rw [e2]
  have := hs.ne'
  field_simp
  ring

/-- **The golden rule for a window of `Q²`**: if the squared amplitude is `F(|p|, cos θ)` for
`Q² = 2|k||p|(1 - cos θ) ∈ [a, b]` and zero otherwise, then
`σ = ∫_a^b F(√s/2, 1 - 2Q²/s) dQ² / (16 π s²)`. -/
theorem isCrossSection_transfer_window_iff {s σ a b : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ s) {k : Momentum} (hk : ‖k‖ = √s / 2)
    {W : Momentum → Momentum → ℝ} {F : ℝ → ℝ → ℝ} (hFm : Measurable (Function.uncurry F))
    (hF : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Iio 1))
    (hW : ∀ p : Momentum, p ≠ 0 → W p (-p) = (Icc a b).indicator
      (fun _ => F ‖p‖ (⟪k, p⟫ / (‖k‖ * ‖p‖)))
      (2 * ‖k‖ * ‖p‖ * (1 - ⟪k, p⟫ / (‖k‖ * ‖p‖)))) :
    IsCrossSection s 0 0 W σ
      ↔ σ = (∫ Q2 in a..b, F (√s / 2) (1 - 2 * Q2 / s)) / (16 * π * s ^ 2) := by
  set κ := √s / 2 with hκ
  have hκ0 : 0 < κ := div_pos (sqrt_pos.2 hs) two_pos
  have hsκ : s = 4 * κ ^ 2 := by
    rw [hκ, div_pow, sq_sqrt hs.le]
    ring
  have haκ : a < 4 * κ * κ := by
    refine (hab.trans_le hb).trans_eq ?_
    rw [hsκ]
    ring
  set u : Momentum := ‖k‖⁻¹ • k with hu
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 (hk ▸ hκ0))
  have hd : ∀ p : Momentum, p ≠ 0 → W p (-p) / (4 * ‖p‖ * ‖p‖)
      = windowKernel a b κ F ‖p‖ (⟪u, p⟫ / ‖p‖) := by
    intro p hp
    have hc : ⟪u, p⟫ / ‖p‖ = ⟪k, p⟫ / (‖k‖ * ‖p‖) := by
      rw [hu, real_inner_smul_left]
      ring
    rw [hW p hp, hc]
    simp only [windowKernel, indicator_apply, ← hk]
    split_ifs
    · ring
    · rw [zero_div]
  rw [isCrossSection_massless_angle_iff hs hu1 (g := windowKernel a b κ F)
    (measurable_windowKernel hFm) (windowKernel_bound hκ0 ha hF) hd
    (continuousAt_integral_windowKernel hκ0 ha hab haκ hF),
    integral_windowKernel_eq hs hκ0 hsκ ha hab hb]

end PhysicsMath.ParticlePhysics.Partons
