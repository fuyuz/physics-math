module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import PhysicsMath.Mathematics.PathSpeed
public import PhysicsMath.Mathematics.SphereZonal

/-!
# Integrals of powers of `1/(1 - n·v)` over the unit sphere of `ℝ³`

For a vector `v` with `|v| < 1` this file computes `∮ (1 - n·v)^(-k) dn` for `k = 2, 3` by
Archimedes' theorem, and from these, by differentiating with respect to `v`, the integrals with up
to three further factors `n·a`. Pure mathematics; no physical assumption is used.

## Main results
- `integral_sphere_doppler_sq`: `∮ κ^-2 = 4π/(1 - v²)`
- `integral_sphere_doppler_cube`: `∮ κ^-3 = 4π/(1 - v²)²`
- `hasDerivAt_integral_sphere_doppler`: `∂_v ∮ f κ^-k = k ∮ f n κ^-(k+1)`
- `integral_sphere_doppler_one_three` … `integral_sphere_doppler_three_five`: the moments
-/

@[expose] public section

open MeasureTheory Set Metric Filter Matrix
open scoped Topology Real

namespace PhysicsMath.Mathematics

variable {v : Space3}

theorem dotProduct_self_lt_one (hv : radius v < 1) : v ⬝ᵥ v < 1 := by
  rw [← radiusSq_eq_dotProduct, ← radius_sq]
  nlinarith [radius_nonneg v]

/-- On unit vectors `1 - n·v` stays above `1 - |v|`. -/
theorem one_sub_radius_le_one_sub_dotProduct {n : Space3} (hn : n ⬝ᵥ n = 1) (v : Space3) :
    1 - radius v ≤ 1 - n ⬝ᵥ v := by
  have h := dotProduct_le_radius_mul n v
  have h1 : radius n = 1 := by
    rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
  rw [h1, one_mul] at h
  linarith

/-- The integral of a zonal function of `n·v`, for a function that is given on `[-|v|, |v|]`. -/
private theorem integral_sphere_inv_pow (hv : radius v < 1) (k : ℕ) :
    ∫ n, (1 - n ⬝ᵥ v)⁻¹ ^ k ∂sphereMeasure 3
      = 2 * π * ∫ z in (-1 : ℝ)..1, (1 - radius v * z)⁻¹ ^ k := by
  set β := radius v with hβ
  have hβ0 : 0 ≤ β := radius_nonneg v
  obtain ⟨a, ha, hva⟩ : ∃ a : Space3, a ⬝ᵥ a = 1 ∧ v = β • a := by
    rcases eq_or_ne v 0 with h0 | h0
    · refine ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
      rw [hβ, h0, radius_zero, zero_smul]
    · have hpos := radius_pos h0
      refine ⟨β⁻¹ • v, ?_, (smul_inv_smul₀ hpos.ne' v).symm⟩
      rw [smul_dotProduct, dotProduct_smul, ← radiusSq_eq_dotProduct, ← radius_sq, ← hβ,
        smul_eq_mul, smul_eq_mul]
      field_simp
      exact div_self hpos.ne'
  set f : ℝ → ℝ := fun z => (max (1 - β) (1 - β * z))⁻¹ ^ k with hf
  have hfc : Continuous f :=
    ((continuous_const.max (by fun_prop)).inv₀ fun z =>
      ((sub_pos.2 hv).trans_le (le_max_left _ _)).ne').pow k
  have hfz : ∀ z ∈ Icc (-1 : ℝ) 1, f z = (1 - β * z)⁻¹ ^ k := fun z hz => by
    have := mul_le_of_le_one_right hβ0 hz.2
    simp only [hf]
    rw [max_eq_right (by linarith)]
  have h1 : ∀ᵐ n ∂sphereMeasure 3, (1 - n ⬝ᵥ v)⁻¹ ^ k = f (n ⬝ᵥ a) := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have h2 := abs_dotProduct_le_radius_mul n a
    have h3 : ∀ u : Space3, u ⬝ᵥ u = 1 → radius u = 1 := fun u hu => by
      rw [radius, radiusSq_eq_dotProduct, hu, Real.sqrt_one]
    rw [h3 n hn, h3 a ha, one_mul] at h2
    rw [hfz _ (abs_le.1 h2)]
    conv_lhs => rw [hva]
    rw [dotProduct_smul, smul_eq_mul]
  rw [integral_congr_ae h1, integral_sphere_zonal ha hfc]
  refine congrArg _ (intervalIntegral.integral_congr fun z hz => hfz z ?_)
  rwa [uIcc_of_le (by norm_num)] at hz

private theorem one_sub_mul_ne_zero {β z : ℝ} (h0 : 0 ≤ β) (h1 : β < 1)
    (hz : z ∈ uIcc (-1 : ℝ) 1) : 1 - β * z ≠ 0 := by
  rw [uIcc_of_le (by norm_num)] at hz
  have := mul_le_of_le_one_right h0 hz.2
  exact (by linarith : (0 : ℝ) < 1 - β * z).ne'

/-- `∮ (1 - n·v)^-2 dn = 4π/(1 - v²)`. -/
theorem integral_sphere_doppler_sq (hv : radius v < 1) :
    ∫ n, (1 - n ⬝ᵥ v)⁻¹ ^ 2 ∂sphereMeasure 3 = 4 * π / (1 - v ⬝ᵥ v) := by
  have h0 := radius_nonneg v
  have hvv : v ⬝ᵥ v = radius v ^ 2 := by rw [radius_sq, radiusSq_eq_dotProduct]
  have h2 : 1 - radius v ^ 2 ≠ 0 := by
    have := dotProduct_self_lt_one hv
    rw [hvv] at this
    exact (sub_pos.2 this).ne'
  rw [integral_sphere_inv_pow hv, hvv]
  set β := radius v
  have hd : ∀ z ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun z => z / (1 - β * z)) ((1 - β * z)⁻¹ ^ 2) z := fun z hz => by
    have hz0 := one_sub_mul_ne_zero h0 hv hz
    have h := (hasDerivAt_id' z).div (((hasDerivAt_id' z).const_mul β).const_sub 1) hz0
    refine h.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · have h1 : 1 - β ≠ 0 := (sub_pos.2 hv).ne'
    have h3 : 1 + β ≠ 0 := by positivity
    rw [mul_one, mul_neg, mul_one, sub_neg_eq_add]
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop)
      fun z hz => one_sub_mul_ne_zero h0 hv hz) 2)

/-- `∮ (1 - n·v)^-3 dn = 4π/(1 - v²)²`. -/
theorem integral_sphere_doppler_cube (hv : radius v < 1) :
    ∫ n, (1 - n ⬝ᵥ v)⁻¹ ^ 3 ∂sphereMeasure 3 = 4 * π / (1 - v ⬝ᵥ v) ^ 2 := by
  have h0 := radius_nonneg v
  have hvv : v ⬝ᵥ v = radius v ^ 2 := by rw [radius_sq, radiusSq_eq_dotProduct]
  have h2 : 1 - radius v ^ 2 ≠ 0 := by
    have := dotProduct_self_lt_one hv
    rw [hvv] at this
    exact (sub_pos.2 this).ne'
  rw [integral_sphere_inv_pow hv, hvv]
  set β := radius v
  have hd : ∀ z ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun z => z * (2 - β * z) / (2 * (1 - β * z) ^ 2)) ((1 - β * z)⁻¹ ^ 3) z :=
    fun z hz => by
    have hz0 := one_sub_mul_ne_zero h0 hv hz
    have h1 := ((hasDerivAt_id' z).const_mul β).const_sub 1
    have h := ((hasDerivAt_id' z).mul (((hasDerivAt_id' z).const_mul β).const_sub 2)).div
      ((h1.pow 2).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hz0))
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply]
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · have h1 : 1 - β ≠ 0 := (sub_pos.2 hv).ne'
    have h3 : 1 + β ≠ 0 := by positivity
    simp only [mul_one, mul_neg, sub_neg_eq_add]
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop)
      fun z hz => one_sub_mul_ne_zero h0 hv hz) 3)

/-! ### Derivatives with respect to the velocity -/

/-- A continuous function times a power of `1/(1 - n·v)` is integrable over the sphere. -/
theorem integrable_sphere_doppler (hv : radius v < 1) {f : Space3 → ℝ} (hf : Continuous f)
    (k : ℕ) : Integrable (fun n => f n * (1 - n ⬝ᵥ v)⁻¹ ^ k) (sphereMeasure 3) := by
  have hpos := sub_pos.2 hv
  have hc : Continuous fun n : Space3 => f n * (max (1 - radius v) (1 - n ⬝ᵥ v))⁻¹ ^ k := by
    refine hf.mul (((continuous_const.max (continuous_const.sub
      (continuous_id.dotProduct continuous_const))).inv₀ fun n => ?_).pow k)
    exact (hpos.trans_le (le_max_left _ _)).ne'
  refine (integrable_sphereMeasure_of_continuous hc).congr ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
  rw [max_eq_right (one_sub_radius_le_one_sub_dotProduct hn v)]

/-- `∂_v ∮ f κ^-k = k ∮ f n κ^-(k+1)`, in the direction `e`. -/
theorem hasDerivAt_integral_sphere_doppler (hv : radius v < 1) {f : Space3 → ℝ}
    (hf : Continuous f) (k : ℕ) (e : Space3) :
    HasDerivAt (fun t : ℝ => ∫ n, f n * (1 - n ⬝ᵥ (v + t • e))⁻¹ ^ k ∂sphereMeasure 3)
      (k * ∫ n, f n * (n ⬝ᵥ e) * (1 - n ⬝ᵥ v)⁻¹ ^ (k + 1) ∂sphereMeasure 3) 0 := by
  set δ := (1 - radius v) / 2 with hδ
  have hδ0 : 0 < δ := by
    have := sub_pos.2 hv
    positivity
  set ε := δ / (radius e + 1) with hε
  have he0 := radius_nonneg e
  have hε0 : 0 < ε := by positivity
  have hsmall : ∀ t ∈ ball (0 : ℝ) ε, radius (v + t • e) ≤ 1 - δ := by
    intro t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    have h1 := radius_add_le v (t • e)
    rw [radius_smul] at h1
    have h2 : |t| * radius e ≤ ε * (radius e + 1) :=
      mul_le_mul ht.le (le_add_of_nonneg_right zero_le_one) he0 hε0.le
    have h3 : ε * (radius e + 1) = δ := div_mul_cancel₀ _ (by positivity)
    have h4 : radius v = 1 - 2 * δ := by rw [hδ]; ring
    linarith
  have hlow : ∀ t ∈ ball (0 : ℝ) ε, ∀ n : Space3, n ⬝ᵥ n = 1 → δ ≤ 1 - n ⬝ᵥ (v + t • e) := by
    intro t ht n hn
    have h1 := one_sub_radius_le_one_sub_dotProduct hn (v + t • e)
    have h2 := hsmall t ht
    linarith
  set F : ℝ → Space3 → ℝ := fun t n => f n * (1 - n ⬝ᵥ (v + t • e))⁻¹ ^ k with hF
  set F' : ℝ → Space3 → ℝ := fun t n =>
    k * (f n * (n ⬝ᵥ e) * (1 - n ⬝ᵥ (v + t • e))⁻¹ ^ (k + 1)) with hF'
  have hmeas : ∀ (w : Space3) (g : Space3 → ℝ) (m : ℕ), Continuous g →
      AEStronglyMeasurable (fun n => g n * (1 - n ⬝ᵥ w)⁻¹ ^ m) (sphereMeasure 3) := by
    intro w g m hg
    exact hg.aestronglyMeasurable.mul ((measurable_const.sub
      (continuous_id.dotProduct continuous_const).measurable).inv.pow_const m).aestronglyMeasurable
  have hg : Continuous fun n : Space3 => f n * (n ⬝ᵥ e) :=
    hf.mul (continuous_id.dotProduct continuous_const)
  have hint : Integrable (F 0) (sphereMeasure 3) := by
    simpa [hF] using integrable_sphere_doppler hv hf k
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sphereMeasure 3) (F := F)
    (F' := F') (x₀ := 0) (s := ball 0 ε)
    (bound := fun n => k * (|f n * (n ⬝ᵥ e)| * δ⁻¹ ^ (k + 1)))
    (ball_mem_nhds _ hε0) (Eventually.of_forall fun t => hmeas _ f k hf) hint
    ((hmeas _ _ (k + 1) hg).const_mul (k : ℝ)) ?_ ?_ ?_).2
  · refine h.congr_deriv ?_
    simp only [hF', zero_smul, add_zero]
    exact integral_const_mul _ _
  · filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn t ht
    have h1 := hlow t ht n hn
    have h2 : 0 < 1 - n ⬝ᵥ (v + t • e) := hδ0.trans_le h1
    rw [hF']
    dsimp only
    rw [norm_mul, Real.norm_natCast, norm_mul, Real.norm_eq_abs, norm_pow, norm_inv,
      Real.norm_of_nonneg h2.le]
    gcongr
  · exact (integrable_sphereMeasure_of_continuous
      ((continuous_abs.comp hg).mul continuous_const)).const_mul _
  · filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn t ht
    have h2 : 0 < 1 - n ⬝ᵥ (v + t • e) := hδ0.trans_le (hlow t ht n hn)
    have h3 : HasDerivAt (fun t : ℝ => 1 - n ⬝ᵥ (v + t • e)) (-(n ⬝ᵥ e)) t := by
      have e1 : (fun t : ℝ => 1 - n ⬝ᵥ (v + t • e)) = fun t => 1 - (n ⬝ᵥ v + t * (n ⬝ᵥ e)) := by
        funext t
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [e1]
      simpa using (((hasDerivAt_id' t).mul_const (n ⬝ᵥ e)).const_add (n ⬝ᵥ v)).const_sub 1
    have h4 := ((h3.inv h2.ne').pow k).const_mul (f n)
    refine h4.congr_deriv ?_
    simp only [hF', Pi.inv_apply]
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      have h5 := h2.ne'
      generalize 1 - n ⬝ᵥ (v + t • e) = x at h5 ⊢
      field_simp
      have h6 : x ^ 2 * x⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ h5, one_pow]
      linear_combination (-(f n * x⁻¹ ^ m * (n ⬝ᵥ e))) * h6

/-! ### Moments -/

/-- If `∮ f κ^-k` is `G v` for all `|v| < 1`, then `∮ f (n·e) κ^-(k+1)` is the derivative of `G`
in the direction `e`, divided by `k`. -/
private theorem integral_sphere_doppler_step {f : Space3 → ℝ} (hf : Continuous f) {k : ℕ}
    (hk : k ≠ 0) {G : Space3 → ℝ}
    (hG : ∀ w : Space3, radius w < 1 → ∫ n, f n * (1 - n ⬝ᵥ w)⁻¹ ^ k ∂sphereMeasure 3 = G w)
    (hv : radius v < 1) (e : Space3) {G' : ℝ} (hG' : HasDerivAt (fun t : ℝ => G (v + t • e)) G' 0) :
    ∫ n, f n * (n ⬝ᵥ e) * (1 - n ⬝ᵥ v)⁻¹ ^ (k + 1) ∂sphereMeasure 3 = G' / k := by
  have h1 := hasDerivAt_integral_sphere_doppler hv hf k e
  have hopen : ∀ᶠ t : ℝ in 𝓝 0, radius (v + t • e) < 1 := by
    have hc : Continuous fun t : ℝ => radius (v + t • e) :=
      continuous_radius.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact hc.continuousAt.eventually_lt_const (by simpa using hv)
  have h2 := hG'.congr_of_eventuallyEq (hopen.mono fun t ht => hG _ ht)
  have h3 := h1.unique h2
  rw [eq_div_iff (Nat.cast_ne_zero.2 hk), mul_comm]
  exact h3

/-- The derivative of `a·w` along `w = v + t e`. -/
private theorem hasDerivAt_dotProduct_line (a v e : Space3) :
    HasDerivAt (fun t : ℝ => a ⬝ᵥ (v + t • e)) (a ⬝ᵥ e) 0 := by
  have h : (fun t : ℝ => a ⬝ᵥ (v + t • e)) = fun t => a ⬝ᵥ v + t * (a ⬝ᵥ e) := by
    funext t
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [h]
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (a ⬝ᵥ e)).const_add (a ⬝ᵥ v)

/-- The derivative of `(1 - w·w)^-m` along `w = v + t e`. -/
private theorem hasDerivAt_inv_one_sub_pow (hv : radius v < 1) (e : Space3) (m : ℕ) :
    HasDerivAt (fun t : ℝ => (1 - (v + t • e) ⬝ᵥ (v + t • e))⁻¹ ^ m)
      (2 * m * (v ⬝ᵥ e) * (1 - v ⬝ᵥ v)⁻¹ ^ (m + 1)) 0 := by
  have h0 : (1 : ℝ) - v ⬝ᵥ v ≠ 0 := (sub_pos.2 (dotProduct_self_lt_one hv)).ne'
  have hl : HasDerivAt (fun t : ℝ => v + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add v
  have h1 := (hl.dotProduct_fin hl).const_sub 1
  have e0 : v + (0 : ℝ) • e = v := by simp
  have h2 := (h1.inv (by rw [e0]; exact h0)).pow m
  refine h2.congr_deriv ?_
  simp only [Pi.inv_apply, e0, dotProduct_comm e v]
  cases m with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    generalize 1 - v ⬝ᵥ v = x at h0 ⊢
    field_simp
    have h6 : x ^ 2 * x⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
    linear_combination (-(2 * (v ⬝ᵥ e) * x⁻¹ ^ k)) * h6

/-- `∮ (n·a) κ^-3 = 4π (v·a)/(1 - v²)²`. -/
theorem integral_sphere_doppler_one_three (hv : radius v < 1) (a : Space3) :
    ∫ n, (n ⬝ᵥ a) * (1 - n ⬝ᵥ v)⁻¹ ^ 3 ∂sphereMeasure 3
      = 4 * π * (v ⬝ᵥ a) * (1 - v ⬝ᵥ v)⁻¹ ^ 2 := by
  have h := integral_sphere_doppler_step (f := fun _ => 1) continuous_const (k := 2) two_ne_zero
    (G := fun w => 4 * π * (1 - w ⬝ᵥ w)⁻¹ ^ 1) (fun w hw => by
      simp only [one_mul, pow_one, ← div_eq_mul_inv]
      exact integral_sphere_doppler_sq hw) hv a
    ((hasDerivAt_inv_one_sub_pow hv a 1).const_mul (4 * π))
  simp only [one_mul] at h
  rw [h]
  push_cast
  ring

/-- `∮ (n·a) κ^-4 = (16π/3) (v·a)/(1 - v²)³`. -/
theorem integral_sphere_doppler_one_four (hv : radius v < 1) (a : Space3) :
    ∫ n, (n ⬝ᵥ a) * (1 - n ⬝ᵥ v)⁻¹ ^ 4 ∂sphereMeasure 3
      = 16 * π / 3 * (v ⬝ᵥ a) * (1 - v ⬝ᵥ v)⁻¹ ^ 3 := by
  have h := integral_sphere_doppler_step (f := fun _ => 1) continuous_const (k := 3)
    three_ne_zero (G := fun w => 4 * π * (1 - w ⬝ᵥ w)⁻¹ ^ 2) (fun w hw => by
      simp only [one_mul, inv_pow (1 - w ⬝ᵥ w), ← div_eq_mul_inv]
      exact integral_sphere_doppler_cube hw) hv a
    ((hasDerivAt_inv_one_sub_pow hv a 2).const_mul (4 * π))
  simp only [one_mul] at h
  rw [h]
  push_cast
  ring

/-- `∮ (n·a)(n·b) κ^-4 = (4π/3) [a·b/(1 - v²)² + 4 (v·a)(v·b)/(1 - v²)³]`. -/
theorem integral_sphere_doppler_two_four (hv : radius v < 1) (a b : Space3) :
    ∫ n, (n ⬝ᵥ a) * (n ⬝ᵥ b) * (1 - n ⬝ᵥ v)⁻¹ ^ 4 ∂sphereMeasure 3
      = 4 * π / 3 * ((a ⬝ᵥ b) * (1 - v ⬝ᵥ v)⁻¹ ^ 2
          + 4 * (v ⬝ᵥ a) * (v ⬝ᵥ b) * (1 - v ⬝ᵥ v)⁻¹ ^ 3) := by
  have hd := ((hasDerivAt_dotProduct_line a v b).fun_mul
    (hasDerivAt_inv_one_sub_pow hv b 2)).const_mul (4 * π)
  have h := integral_sphere_doppler_step (f := fun n => n ⬝ᵥ a)
    (continuous_id.dotProduct continuous_const) (k := 3) three_ne_zero
    (G := fun w => 4 * π * (a ⬝ᵥ w * (1 - w ⬝ᵥ w)⁻¹ ^ 2)) (fun w hw => by
      rw [integral_sphere_doppler_one_three hw, dotProduct_comm w]
      ring) hv b hd
  rw [h]
  simp only [zero_smul, add_zero]
  rw [dotProduct_comm v a]
  push_cast
  ring

/-- `∮ (n·a)(n·b) κ^-5 = (4π/3) [a·b/(1 - v²)³ + 6 (v·a)(v·b)/(1 - v²)⁴]`. -/
theorem integral_sphere_doppler_two_five (hv : radius v < 1) (a b : Space3) :
    ∫ n, (n ⬝ᵥ a) * (n ⬝ᵥ b) * (1 - n ⬝ᵥ v)⁻¹ ^ 5 ∂sphereMeasure 3
      = 4 * π / 3 * ((a ⬝ᵥ b) * (1 - v ⬝ᵥ v)⁻¹ ^ 3
          + 6 * (v ⬝ᵥ a) * (v ⬝ᵥ b) * (1 - v ⬝ᵥ v)⁻¹ ^ 4) := by
  have hd := ((hasDerivAt_dotProduct_line a v b).fun_mul
    (hasDerivAt_inv_one_sub_pow hv b 3)).const_mul (16 * π / 3)
  have h := integral_sphere_doppler_step (f := fun n => n ⬝ᵥ a)
    (continuous_id.dotProduct continuous_const) (k := 4) four_ne_zero
    (G := fun w => 16 * π / 3 * (a ⬝ᵥ w * (1 - w ⬝ᵥ w)⁻¹ ^ 3)) (fun w hw => by
      rw [integral_sphere_doppler_one_four hw, dotProduct_comm w]
      ring) hv b hd
  rw [h]
  simp only [zero_smul, add_zero]
  rw [dotProduct_comm v a]
  push_cast
  ring

/-- `∮ (n·a)² (n·b) κ^-5`. -/
theorem integral_sphere_doppler_three_five (hv : radius v < 1) (a b : Space3) :
    ∫ n, (n ⬝ᵥ a) * (n ⬝ᵥ a) * (n ⬝ᵥ b) * (1 - n ⬝ᵥ v)⁻¹ ^ 5 ∂sphereMeasure 3
      = 4 * π / 3 * (((a ⬝ᵥ a) * (v ⬝ᵥ b) + 2 * (a ⬝ᵥ b) * (v ⬝ᵥ a)) * (1 - v ⬝ᵥ v)⁻¹ ^ 3
          + 6 * (v ⬝ᵥ a) ^ 2 * (v ⬝ᵥ b) * (1 - v ⬝ᵥ v)⁻¹ ^ 4) := by
  have h1 := hasDerivAt_dotProduct_line a v b
  have hd := (((hasDerivAt_inv_one_sub_pow hv b 2).const_mul (a ⬝ᵥ a)).fun_add
    (((h1.fun_mul h1).fun_mul (hasDerivAt_inv_one_sub_pow hv b 3)).const_mul 4)).const_mul
      (4 * π / 3)
  have h := integral_sphere_doppler_step (f := fun n => (n ⬝ᵥ a) * (n ⬝ᵥ a))
    ((continuous_id.dotProduct continuous_const).mul
      (continuous_id.dotProduct continuous_const)) (k := 4) four_ne_zero
    (G := fun w => 4 * π / 3 * ((a ⬝ᵥ a) * (1 - w ⬝ᵥ w)⁻¹ ^ 2
      + 4 * (a ⬝ᵥ w * (a ⬝ᵥ w) * (1 - w ⬝ᵥ w)⁻¹ ^ 3))) (fun w hw => by
      rw [integral_sphere_doppler_two_four hw, dotProduct_comm w a]
      ring) hv b hd
  rw [h]
  simp only [zero_smul, add_zero]
  rw [dotProduct_comm v a]
  push_cast
  ring

end PhysicsMath.Mathematics
