module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Relativity.Cosmology.Horizons.ParticleHorizon

/-!
# The horizon in a dust universe and the event horizon of de Sitter space

In a flat universe of dust the particle horizon at redshift `z` is seen today under the angle
`1/(√(1+z) - 1)`, about `1.8°` for `z = 1100`: regions of the sky that are farther apart had no
common past when the light left them, although they are observed to be equally hot. In de Sitter
space there is an event horizon: light sent at `t` never reaches comoving points farther than
`1/(H a(t))`.

The angle is the comoving length of the horizon divided by the comoving distance of the source, as
in the flat comoving space. The comoving distance that light covers is the conformal time
(`radial_null_distance_eq`).

## Physical assumptions
- Signals move on causal curves, light on null curves.

## Inputs
The scale factors `(x⁰)^(2/3)` (dust, `satisfiesEinsteinEquation_dust`) and `e^(H x⁰)` (de Sitter,
`satisfiesEinsteinEquation_exponential_iff`).

## Main results
- `horizon_angle_dust`: `1/(√(1+z) - 1)`
- `horizon_angle_dust_1100`: between `1.77°` and `1.79°`
- `setIntegral_inv_exponentialScaleFactor`: `∫_t^∞ dx⁰/a = 1/(H a(t))`
- `norm_sub_lt_eventHorizon`, `abs_radial_distance_lt_eventHorizon`

## References
- A. H. Guth, *Inflationary universe: A possible solution to the horizon and flatness problems*,
  Phys. Rev. D 23, 347 (1981)
- R. M. Wald, *General Relativity*, §5.3
-/

@[expose] public section

open Set Real MeasureTheory

namespace PhysicsMath.Relativity.Cosmology

variable {H k t te t₀ z : ℝ} {x v : ℝ → Fin 4 → ℝ} {l₁ l₂ : ℝ}

/-! ### Dust -/

/-- The conformal time of the dust universe is `3 (t₀^(1/3) - t_e^(1/3))`. -/
theorem integral_inv_dustScaleFactor (hte : 0 < te) (h : te ≤ t₀) :
    ∫ x in te..t₀, ((powerScaleFactor (2 / 3)).toFun x)⁻¹
      = 3 * (t₀ ^ (1 / 3 : ℝ) - te ^ (1 / 3 : ℝ)) := by
  have heq : EqOn (fun x => ((powerScaleFactor (2 / 3)).toFun x)⁻¹)
      (fun x => x ^ (-(2 / 3) : ℝ)) (uIcc te t₀) := fun x hx => by
    rw [uIcc_of_le h] at hx
    exact (rpow_neg (hte.le.trans hx.1) _).symm
  rw [intervalIntegral.integral_congr heq, integral_rpow (Or.inl (by norm_num)),
    show (-(2 / 3) : ℝ) + 1 = 1 / 3 by norm_num]
  ring

/-- **The angle of the horizon** in a dust universe: for light emitted at `t_e` with the redshift
`z`, `a(t₀) = (1 + z) a(t_e)`, the particle horizon at `t_e` divided by the comoving distance
`∫_{t_e}^{t₀} dx⁰/a` of the source is `1/(√(1+z) - 1)`. -/
theorem horizon_angle_dust (hte : 0 < te) (ht₀ : 0 < t₀) (hz : 0 < z)
    (hred : (powerScaleFactor (2 / 3)).toFun t₀
      = (1 + z) * (powerScaleFactor (2 / 3)).toFun te) :
    particleHorizon (powerScaleFactor (2 / 3)) 0 te
        / ∫ x in te..t₀, ((powerScaleFactor (2 / 3)).toFun x)⁻¹
      = 1 / (√(1 + z) - 1) := by
  have hsq : ∀ s : ℝ, 0 < s → s ^ (2 / 3 : ℝ) = (s ^ (1 / 3 : ℝ)) ^ 2 := fun s hs => by
    rw [← rpow_natCast, ← rpow_mul hs.le]
    norm_num
  change t₀ ^ (2 / 3 : ℝ) = (1 + z) * te ^ (2 / 3 : ℝ) at hred
  rw [hsq t₀ ht₀, hsq te hte] at hred
  have hroot : t₀ ^ (1 / 3 : ℝ) = √(1 + z) * te ^ (1 / 3 : ℝ) := by
    refine (sq_eq_sq₀ (rpow_nonneg ht₀.le _)
      (mul_nonneg (sqrt_nonneg _) (rpow_nonneg hte.le _))).1 ?_
    rw [hred, mul_pow, sq_sqrt (by linarith)]
  have h1 : 1 < √(1 + z) := by
    rw [lt_sqrt zero_le_one]
    linarith
  have hu := rpow_pos_of_pos hte (1 / 3 : ℝ)
  have hle : te ≤ t₀ := by
    refine (rpow_le_rpow_iff hte.le ht₀.le (by norm_num : (0 : ℝ) < 1 / 3)).1 ?_
    rw [hroot]
    exact le_mul_of_one_le_left hu.le h1.le
  rw [particleHorizon_powerScaleFactor (by norm_num) hte.le, integral_inv_dustScaleFactor hte hle,
    hroot, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
  have h2 : √(1 + z) - 1 ≠ 0 := (sub_pos.2 h1).ne'
  have h3 := hu.ne'
  rw [show 3 * (√(1 + z) * te ^ (1 / 3 : ℝ) - te ^ (1 / 3 : ℝ))
    = 3 * te ^ (1 / 3 : ℝ) * (√(1 + z) - 1) by ring]
  field_simp

/-- For `z = 1100`, the redshift of the microwave background, the angle is about `1.8°`. -/
theorem horizon_angle_dust_1100 :
    1.77 < 1 / (√(1 + 1100) - 1) * (180 / π) ∧ 1 / (√(1 + 1100) - 1) * (180 / π) < 1.79 := by
  have h1 : (3318 / 100 : ℝ) < √(1 + 1100) := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have h2 : √(1 + 1100) < (3319 / 100 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  have h3 : (31415 / 10000 : ℝ) < π := lt_of_eq_of_lt (by norm_num) pi_gt_d4
  have h4 : π < (31416 / 10000 : ℝ) := lt_of_lt_of_eq pi_lt_d4 (by norm_num)
  have e1 : (1.77 : ℝ) = 177 / 100 := by norm_num
  have e2 : (1.79 : ℝ) = 179 / 100 := by norm_num
  set r := √(1 + 1100)
  have hd : 0 < r - 1 := by linarith
  have hp : 0 < (r - 1) * π := mul_pos hd pi_pos
  rw [div_mul_div_comm, one_mul, lt_div_iff₀ hp, div_lt_iff₀ hp, e1, e2]
  constructor <;> nlinarith

/-! ### The event horizon of de Sitter space -/

private theorem inv_exponentialScaleFactor (H s : ℝ) :
    ((exponentialScaleFactor H).toFun s)⁻¹ = exp (-H * s) := by
  rw [neg_mul, exp_neg]
  rfl

/-- **The event horizon**: `∫_t^∞ dx⁰/a = 1/(H a(t))` for `a = e^(H x⁰)` with `H > 0`. -/
theorem setIntegral_inv_exponentialScaleFactor (hH : 0 < H) (t : ℝ) :
    ∫ s in Ioi t, ((exponentialScaleFactor H).toFun s)⁻¹
      = 1 / (H * (exponentialScaleFactor H).toFun t) := by
  simp only [inv_exponentialScaleFactor]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hH), neg_div_neg_eq, one_div, mul_inv,
    inv_exponentialScaleFactor, div_eq_inv_mul]

/-- The conformal time between two finite times is smaller than `1/(H a(t))`. -/
theorem integral_inv_exponentialScaleFactor_lt (hH : 0 < H) (t t' : ℝ) :
    ∫ s in t..t', ((exponentialScaleFactor H).toFun s)⁻¹
      < 1 / (H * (exponentialScaleFactor H).toFun t) := by
  have hint : ∀ c, IntegrableOn (fun s => ((exponentialScaleFactor H).toFun s)⁻¹) (Ioi c) :=
    fun c => by
      simp only [inv_exponentialScaleFactor]
      exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hH) c
  have h := intervalIntegral.integral_Ioi_sub_Ioi' (hint t) (hint t')
  rw [← h, setIntegral_inv_exponentialScaleFactor hH, setIntegral_inv_exponentialScaleFactor hH]
  exact sub_lt_self _
    (div_pos one_pos (mul_pos hH ((exponentialScaleFactor H).pos t' (mem_univ _))))

/-- **Light sent at `t` never reaches comoving points farther than `1/(H a(t))`**: along every
causal curve of the flat de Sitter universe that starts at the time `t`, the comoving distance stays
smaller. -/
theorem norm_sub_lt_eventHorizon (hH : 0 < H)
    (h : IsFutureCausalOn (exponentialScaleFactor H) 0 x v (Icc l₁ l₂)) (hl : l₁ ≤ l₂)
    (ht : x l₁ 0 = t) :
    ‖comovingPosition (x l₂) - comovingPosition (x l₁)‖
      < 1 / (H * (exponentialScaleFactor H).toFun t) := by
  refine (norm_comovingPosition_sub_le h hl).trans_lt ?_
  rw [ht]
  exact integral_inv_exponentialScaleFactor_lt hH _ _

/-- The event horizon for the radial distance, for any spatial curvature. -/
theorem abs_radial_distance_lt_eventHorizon (hH : 0 < H)
    (h : IsFutureCausalOn (exponentialScaleFactor H) k x v (Icc l₁ l₂)) (hl : l₁ ≤ l₂)
    (ht : x l₁ 0 = t) :
    |∫ r in x l₁ 1..x l₂ 1, (√(1 - k * r ^ 2))⁻¹|
      < 1 / (H * (exponentialScaleFactor H).toFun t) := by
  refine (abs_radial_distance_le h hl).trans_lt ?_
  rw [ht]
  exact integral_inv_exponentialScaleFactor_lt hH _ _

end PhysicsMath.Relativity.Cosmology
