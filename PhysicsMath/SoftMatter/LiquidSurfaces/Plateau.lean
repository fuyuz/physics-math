module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The instability of a cylinder of liquid (Plateau and Rayleigh)

A cylinder of liquid of the radius `R` is deformed to the radius `r(z) = R' (1 + δ cos kz)` with
the volume per length kept. For small `δ` the area per length changes by
`πR δ² ((kR)² - 1)/2`: it falls for wavelengths longer than the circumference, `kR < 1`, where the
cylinder breaks up into drops, and rises for `kR > 1`. At the border `kR = 1`, where the second
order vanishes, the area still falls.

## Physical assumptions
The energy of the liquid is its surface tension times its area (**an input**); only the
axially symmetric deformations of one wavelength are compared. The statement is about the energy:
the growth rate of the modes, which needs the motion of the liquid, is not studied.

## Main definitions
- `perturbedRadius`, `areaPerLength`, `volumePerLength`

## Main results
- `volumePerLength_perturbedRadius`: the volume is kept
- `tendsto_areaPerLength`: **the second order** `πR ((kR)² - 1)/2`
- `areaPerLength_lt_of_le_one`: **instability** for `kR ≤ 1`, for every `0 < |δ| < 1`
- `eventually_lt_areaPerLength`: stability against small deformations for `kR > 1`

## References
- Lord Rayleigh, *On the Instability of Jets*, Proc. Lond. Math. Soc. **s1-10**, 4 (1878)
-/

@[expose] public section

open Real Filter intervalIntegral MeasureTheory
open scoped Topology

namespace PhysicsMath.SoftMatter.LiquidSurfaces

variable {R k δ : ℝ}

/-- The radius `R (1 + δ cos kz)/√(1 + δ²/2)` of the deformed cylinder. -/
noncomputable def perturbedRadius (R k δ z : ℝ) : ℝ :=
  R / √(1 + δ ^ 2 / 2) * (1 + δ * cos (k * z))

/-- The volume per length of a body of revolution with a radius of the period `2π/k`. -/
noncomputable def volumePerLength (k : ℝ) (r : ℝ → ℝ) : ℝ :=
  k / (2 * π) * ∫ z in (0 : ℝ)..(2 * π / k), π * r z ^ 2

/-- The area per length of a surface of revolution with a radius of the period `2π/k`. -/
noncomputable def areaPerLength (k : ℝ) (r : ℝ → ℝ) : ℝ :=
  k / (2 * π) * ∫ z in (0 : ℝ)..(2 * π / k), 2 * π * r z * √(1 + deriv r z ^ 2)

/-- The mean over a period in terms of the phase. -/
private theorem mean_eq (hk : k ≠ 0) (f : ℝ → ℝ) :
    k / (2 * π) * ∫ z in (0 : ℝ)..(2 * π / k), f (k * z)
      = (∫ θ in (0 : ℝ)..(2 * π), f θ) / (2 * π) := by
  rw [intervalIntegral.integral_comp_mul_left f hk, mul_zero, mul_div_cancel₀ _ hk,
    smul_eq_mul]
  field_simp

private theorem integral_one_add_mul_cos (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), (1 + c * cos θ) = 2 * π := by
  have i : IntervalIntegrable (fun θ => c * cos θ) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const i,
    intervalIntegral.integral_const_mul, integral_cos, sin_two_pi, sin_zero]
  simp

private theorem integral_cos_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * π), cos θ ^ 2 = π := by
  rw [integral_cos_sq]
  simp

/-- **The volume is kept**: the deformed cylinder has the volume `πR²` per length. -/
theorem volumePerLength_perturbedRadius (R δ : ℝ) (hk : k ≠ 0) :
    volumePerLength k (perturbedRadius R k δ) = π * R ^ 2 := by
  have h1 : 0 < 1 + δ ^ 2 / 2 := by positivity
  have h2 : ∫ θ in (0 : ℝ)..(2 * π), (1 + δ * cos θ) ^ 2 = 2 * π * (1 + δ ^ 2 / 2) := by
    have e : ∀ θ : ℝ, (1 + δ * cos θ) ^ 2
        = 2 * (1 + δ * cos θ) - 1 + δ ^ 2 * cos θ ^ 2 := fun θ => by ring
    have i1 : IntervalIntegrable (fun θ => 2 * (1 + δ * cos θ)) volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun θ => δ ^ 2 * cos θ ^ 2) volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    simp only [e]
    rw [intervalIntegral.integral_add (i1.sub intervalIntegrable_const) i2,
      intervalIntegral.integral_sub i1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one_add_mul_cos, integral_cos_sq_two_pi, intervalIntegral.integral_const]
    rw [sub_zero, smul_eq_mul]
    ring
  have h3 : volumePerLength k (perturbedRadius R k δ)
      = (∫ θ in (0 : ℝ)..(2 * π), π * (R / √(1 + δ ^ 2 / 2) * (1 + δ * cos θ)) ^ 2)
        / (2 * π) :=
    mean_eq hk fun θ => π * (R / √(1 + δ ^ 2 / 2) * (1 + δ * cos θ)) ^ 2
  simp only [mul_pow, intervalIntegral.integral_const_mul] at h3
  rw [h3, h2, div_pow, sq_sqrt h1.le]
  have := pi_ne_zero
  field_simp

private theorem deriv_perturbedRadius (R k δ z : ℝ) :
    deriv (perturbedRadius R k δ) z = -(R / √(1 + δ ^ 2 / 2) * δ * k * sin (k * z)) := by
  refine HasDerivAt.deriv ?_
  refine (((((hasDerivAt_id' z).const_mul k).cos.const_mul δ).const_add 1).const_mul
    (R / √(1 + δ ^ 2 / 2))).congr_deriv ?_
  ring

private theorem areaPerLength_eq (R δ : ℝ) (hk : k ≠ 0) :
    areaPerLength k (perturbedRadius R k δ)
      = R / √(1 + δ ^ 2 / 2) * ∫ θ in (0 : ℝ)..(2 * π), (1 + δ * cos θ)
        * √(1 + (R / √(1 + δ ^ 2 / 2) * δ * k) ^ 2 * sin θ ^ 2) := by
  set a := R / √(1 + δ ^ 2 / 2) with ha
  have h : areaPerLength k (perturbedRadius R k δ)
      = (∫ θ in (0 : ℝ)..(2 * π),
        2 * π * a * ((1 + δ * cos θ) * √(1 + (a * δ * k) ^ 2 * sin θ ^ 2))) / (2 * π) := by
    rw [← mean_eq hk fun θ =>
      2 * π * a * ((1 + δ * cos θ) * √(1 + (a * δ * k) ^ 2 * sin θ ^ 2))]
    refine congrArg _ (integral_congr fun z _ => ?_)
    rw [deriv_perturbedRadius, perturbedRadius, ← ha, neg_sq, mul_pow (a * δ * k)]
    ring
  rw [h, intervalIntegral.integral_const_mul]
  have := pi_ne_zero
  field_simp

/-- The integrals of `(1 + δ cos θ) sin²θ` and `(1 + δ cos θ) sin⁴θ` over a period. -/
private theorem integral_weighted_sin (δ A B : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), (1 + δ * cos θ) * (1 + A * sin θ ^ 2 - B * sin θ ^ 4)
      = 2 * π * (1 + A / 2 - B * (3 / 8)) := by
  have e : ∀ θ : ℝ, (1 + δ * cos θ) * (1 + A * sin θ ^ 2 - B * sin θ ^ 4)
      = 1 + A * sin θ ^ 2 - B * sin θ ^ 4 + δ * cos θ
        + δ * A * (sin θ ^ 2 * cos θ) - δ * B * (sin θ ^ 4 * cos θ) := fun θ => by ring
  have hs2 : ∫ θ in (0 : ℝ)..(2 * π), sin θ ^ 2 = π := by
    rw [integral_sin_sq]
    simp
  have hs4 : ∫ θ in (0 : ℝ)..(2 * π), sin θ ^ 4 = 3 * π / 4 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, integral_sin_pow, hs2]
    simp
    ring
  have hsc : ∀ n : ℕ, ∫ θ in (0 : ℝ)..(2 * π), sin θ ^ n * cos θ = 0 := fun n => by
    have hd : ∀ θ : ℝ, HasDerivAt (fun θ => sin θ ^ (n + 1) / (n + 1)) (sin θ ^ n * cos θ) θ :=
      fun θ => by
        refine (((hasDerivAt_sin θ).fun_pow (n + 1)).div_const _).congr_deriv ?_
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp
    rw [integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      (Continuous.intervalIntegrable (by fun_prop) _ _), sin_two_pi, sin_zero, sub_self]
  have i : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 (2 * π) :=
    fun hf => hf.intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2 * π) := intervalIntegrable_const
  have i2 : IntervalIntegrable (fun θ => A * sin θ ^ 2) volume 0 (2 * π) := i (by fun_prop)
  have i3 : IntervalIntegrable (fun θ => B * sin θ ^ 4) volume 0 (2 * π) := i (by fun_prop)
  have i4 : IntervalIntegrable (fun θ => δ * cos θ) volume 0 (2 * π) := i (by fun_prop)
  have i5 : IntervalIntegrable (fun θ => δ * A * (sin θ ^ 2 * cos θ)) volume 0 (2 * π) :=
    i (by fun_prop)
  have i6 : IntervalIntegrable (fun θ => δ * B * (sin θ ^ 4 * cos θ)) volume 0 (2 * π) :=
    i (by fun_prop)
  simp only [e]
  rw [intervalIntegral.integral_sub ((((i1.add i2).sub i3).add i4).add i5) i6,
    intervalIntegral.integral_add (((i1.add i2).sub i3).add i4) i5,
    intervalIntegral.integral_add ((i1.add i2).sub i3) i4,
    intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hs2, hs4, hsc, hsc,
    integral_cos, sin_two_pi, sin_zero, sub_zero, sub_self, smul_eq_mul]
  ring

private theorem sqrt_one_add_le {y : ℝ} (hy : 0 ≤ y) : √(1 + y) ≤ 1 + y / 2 := by
  rw [sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg y]

private theorem le_sqrt_one_add {y : ℝ} (hy : 0 ≤ y) : 1 + y / 2 - y ^ 2 / 8 ≤ √(1 + y) := by
  rcases le_or_gt (1 + y / 2 - y ^ 2 / 8) 0 with h | h
  · exact h.trans (sqrt_nonneg _)
  refine le_sqrt_of_sq_le ?_
  have h1 : y < 6 := by nlinarith
  have h2 : 0 ≤ y ^ 3 * (8 - y) := mul_nonneg (pow_nonneg hy 3) (by linarith)
  linear_combination h2 / 64

/-- The area lies between these bounds. -/
private theorem areaPerLength_bounds (hR : 0 < R) (hk : 0 < k) (hδ : |δ| ≤ 1) :
    let a := R / √(1 + δ ^ 2 / 2)
    let y := (a * δ * k) ^ 2
    2 * π * a * (1 + y / 4 - y ^ 2 / 8 * (3 / 8)) ≤ areaPerLength k (perturbedRadius R k δ)
      ∧ areaPerLength k (perturbedRadius R k δ) ≤ 2 * π * a * (1 + y / 4) := by
  intro a y
  have ha : 0 ≤ a := div_nonneg hR.le (sqrt_nonneg _)
  have hy : 0 ≤ y := sq_nonneg _
  have hw : ∀ θ, 0 ≤ 1 + δ * cos θ := fun θ => by
    have h1 : |δ * cos θ| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ)).trans hδ
    linarith [(abs_le.1 h1).1]
  have hint : IntervalIntegrable (fun θ => (1 + δ * cos θ) * √(1 + y * sin θ ^ 2)) volume 0
      (2 * π) := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [areaPerLength_eq R δ hk.ne']
  change 2 * π * a * _ ≤ a * _ ∧ a * _ ≤ 2 * π * a * _
  constructor
  · have h := integral_mono_on (μ := volume) two_pi_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _) hint fun θ _ =>
      show (1 + δ * cos θ) * (1 + y / 2 * sin θ ^ 2 - y ^ 2 / 8 * sin θ ^ 4)
          ≤ (1 + δ * cos θ) * √(1 + y * sin θ ^ 2) by
        refine mul_le_mul_of_nonneg_left ?_ (hw θ)
        refine le_of_eq_of_le ?_ (le_sqrt_one_add (mul_nonneg hy (sq_nonneg _)))
        ring
    rw [integral_weighted_sin] at h
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h ha)
    ring
  · have h := integral_mono_on (μ := volume) two_pi_pos.le hint
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ =>
      show (1 + δ * cos θ) * √(1 + y * sin θ ^ 2)
          ≤ (1 + δ * cos θ) * (1 + y / 2 * sin θ ^ 2 - 0 * sin θ ^ 4) by
        refine mul_le_mul_of_nonneg_left ?_ (hw θ)
        refine (sqrt_one_add_le (mul_nonneg hy (sq_nonneg _))).trans_eq ?_
        ring
    rw [integral_weighted_sin] at h
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left h ha) ?_
    ring

/-- **The second order of the area**: `(A(δ) - 2πR)/δ² → πR ((kR)² - 1)/2`. -/
theorem tendsto_areaPerLength (hR : 0 < R) (hk : 0 < k) :
    Tendsto (fun δ => (areaPerLength k (perturbedRadius R k δ) - 2 * π * R) / δ ^ 2) (𝓝[≠] 0)
      (𝓝 (π * R * ((k * R) ^ 2 - 1) / 2)) := by
  set s : ℝ → ℝ := fun δ => √(1 + δ ^ 2 / 2) with hs
  have hs0 : ∀ δ, 0 < s δ := fun δ => sqrt_pos.2 (by positivity)
  have hsc : Continuous s := by fun_prop
  have hs1 : s 0 = 1 := by simp [hs]
  -- `(a - R)/δ²` without the removable singularity
  set g : ℝ → ℝ := fun δ => -(R / (2 * s δ * (1 + s δ))) with hg
  have hag : ∀ δ, R / s δ - R = g δ * δ ^ 2 := fun δ => by
    have h1 : s δ ^ 2 = 1 + δ ^ 2 / 2 := sq_sqrt (by positivity)
    have h2 := (hs0 δ).ne'
    have h3 : 1 + s δ ≠ 0 := by linarith [hs0 δ]
    have h4 : δ ^ 2 = 2 * (s δ ^ 2 - 1) := by linarith
    rw [hg, h4]
    field_simp
    ring
  set U : ℝ → ℝ := fun δ => 2 * π * (g δ + (R / s δ) ^ 3 * k ^ 2 / 4) with hU
  set L : ℝ → ℝ := fun δ => U δ - 2 * π * (R / s δ) ^ 5 * k ^ 4 * (3 / 64) * δ ^ 2 with hL
  have hac : ContinuousAt (fun δ => R / s δ) 0 :=
    continuousAt_const.div hsc.continuousAt (hs0 0).ne'
  have hgc : ContinuousAt g 0 := by
    refine (continuousAt_const.div ((continuousAt_const.mul hsc.continuousAt).mul
      (continuousAt_const.add hsc.continuousAt)) ?_).neg
    simp only [Pi.mul_apply, Pi.add_apply, hs1]
    norm_num
  have hUc : ContinuousAt U 0 :=
    continuousAt_const.mul (hgc.add (((hac.pow 3).mul continuousAt_const).div_const 4))
  have hLc : ContinuousAt L 0 :=
    hUc.sub ((((continuousAt_const.mul (hac.pow 5)).mul continuousAt_const).mul
      continuousAt_const).mul (continuousAt_id.pow 2))
  have hU0 : U 0 = π * R * ((k * R) ^ 2 - 1) / 2 := by
    simp only [hU, hg, hs1, div_one]
    ring
  have hL0 : L 0 = π * R * ((k * R) ^ 2 - 1) / 2 := by
    rw [← hU0]
    simp [hL]
  have h1 : Tendsto L (𝓝[≠] 0) (𝓝 (π * R * ((k * R) ^ 2 - 1) / 2)) :=
    hL0 ▸ hLc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto U (𝓝[≠] 0) (𝓝 (π * R * ((k * R) ^ 2 - 1) / 2)) :=
    hU0 ▸ hUc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), L δ ≤ (areaPerLength k (perturbedRadius R k δ)
        - 2 * π * R) / δ ^ 2
      ∧ (areaPerLength k (perturbedRadius R k δ) - 2 * π * R) / δ ^ 2 ≤ U δ := by
    have h3 : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), |δ| ≤ 1 := by
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with δ hδ
      simpa using hδ
    filter_upwards [h3, self_mem_nhdsWithin] with δ hδ (hδ0 : δ ≠ 0)
    have hd : 0 < δ ^ 2 := by positivity
    have hb := areaPerLength_bounds hR hk hδ
    rw [le_div_iff₀ hd, div_le_iff₀ hd]
    have ha : R / s δ = R + g δ * δ ^ 2 := by linarith [hag δ]
    constructor
    · refine le_trans (le_of_eq ?_) (sub_le_sub_right hb.1 _)
      change L δ * δ ^ 2 = 2 * π * (R / s δ) * (1 + (R / s δ * δ * k) ^ 2 / 4
        - ((R / s δ * δ * k) ^ 2) ^ 2 / 8 * (3 / 8)) - 2 * π * R
      simp only [hL, hU]
      linear_combination -(2 * π) * ha
    · refine (sub_le_sub_right hb.2 _).trans (le_of_eq ?_)
      change 2 * π * (R / s δ) * (1 + (R / s δ * δ * k) ^ 2 / 4) - 2 * π * R = U δ * δ ^ 2
      simp only [hU]
      linear_combination (2 * π) * ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (hev.mono fun _ h => h.1)
    (hev.mono fun _ h => h.2)

/-- **The instability**: for `kR ≤ 1` every deformation with `0 < |δ| ≤ 1` has a smaller area
than the cylinder. -/
theorem areaPerLength_lt_of_le_one (hR : 0 < R) (hk : 0 < k) (hkR : k * R ≤ 1) (hδ0 : δ ≠ 0)
    (hδ : |δ| ≤ 1) : areaPerLength k (perturbedRadius R k δ) < 2 * π * R := by
  refine (areaPerLength_bounds hR hk hδ).2.trans_lt ?_
  set s := √(1 + δ ^ 2 / 2) with hs
  have hs0 : 0 < s := sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 1 + δ ^ 2 / 2 := sq_sqrt (by positivity)
  have hδ2 : δ ^ 2 = 2 * (s ^ 2 - 1) := by linarith
  have hs1 : 1 < s := by
    have : 1 < s ^ 2 := by
      have : 0 < δ ^ 2 := by positivity
      linarith
    exact (one_lt_sq_iff₀ hs0.le).1 this
  have h1 : (R / s * δ * k) ^ 2 ≤ δ ^ 2 / s ^ 2 := by
    have h2 : (R / s * δ * k) ^ 2 = (k * R) ^ 2 * (δ ^ 2 / s ^ 2) := by ring
    rw [h2]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (mul_pos hk hR).le hkR)
  have h3 : R / s * (1 + δ ^ 2 / s ^ 2 / 4) < R := by
    have h4 : R / s * (1 + δ ^ 2 / s ^ 2 / 4) = R * ((3 * s ^ 2 - 1) / (2 * s ^ 3)) := by
      rw [hδ2]
      field_simp
      ring
    rw [h4]
    refine mul_lt_of_lt_one_right hR ((div_lt_one (by positivity)).2 ?_)
    have : 0 < (s - 1) ^ 2 * (2 * s + 1) := mul_pos (pow_pos (sub_pos.2 hs1) 2) (by linarith)
    linear_combination this
  calc 2 * π * (R / s) * (1 + (R / s * δ * k) ^ 2 / 4)
      ≤ 2 * π * (R / s) * (1 + δ ^ 2 / s ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * π * (R / s * (1 + δ ^ 2 / s ^ 2 / 4)) := by ring
    _ < 2 * π * R := mul_lt_mul_of_pos_left h3 two_pi_pos

/-- For `kR > 1` small deformations increase the area. -/
theorem eventually_lt_areaPerLength (hR : 0 < R) (hk : 0 < k) (hkR : 1 < k * R) :
    ∀ᶠ δ in 𝓝[≠] (0 : ℝ), 2 * π * R < areaPerLength k (perturbedRadius R k δ) := by
  have h : 0 < π * R * ((k * R) ^ 2 - 1) / 2 :=
    div_pos (mul_pos (mul_pos pi_pos hR) (sub_pos.2 (one_lt_pow₀ hkR two_ne_zero))) two_pos
  filter_upwards [(tendsto_areaPerLength hR hk).eventually_const_lt h, self_mem_nhdsWithin]
    with δ hδ (hδ0 : δ ≠ 0)
  have hd : 0 < δ ^ 2 := by positivity
  rw [lt_div_iff₀ hd, zero_mul, sub_pos] at hδ
  exact hδ

end PhysicsMath.SoftMatter.LiquidSurfaces
