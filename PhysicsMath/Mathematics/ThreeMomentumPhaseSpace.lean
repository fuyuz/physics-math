module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Mathematics.SphereArchimedes

/-!
# Integrals over one and two vectors of three dimensions

Integrals of radial functions over `ℝ³`, and the reduction of an integral over two vectors `p, q`
of `ℝ³` that depends on `√(|p|² + m₁²)`, `√(|q|² + m₂²)` and `√(|p + q|² + m₃²)` to three
one-dimensional integrals. Pure mathematics; no physical assumption is used.

## Main definitions
- `shellEnergy m r = √(r² + m²)` and `shellRadius m e = √(e² - m²)`
- `energyTriangle m₁ m₂ m₃`: the values `(e₁, e₂, e₃)` whose radii satisfy the triangle
  inequality

## Main results
- `lintegral_eq_lintegral_polar`: polar coordinates in `ℝ³`
- `lintegral_norm_three`: `∫ Φ(|p|) d³p = 4π ∫ r² Φ(r) dr`
- `lintegral_radius_energy`: `∫₀^∞ r/√(r²+m²) H(√(r²+m²)) dr = ∫_m^∞ H(e) de`
- `lintegral_norm_norm_add`: `∫ g(|q|, |p + q|) d³q` in terms of the cosine of the angle
- `lintegral_three_shells`: **`∫∫ F/(8 e₁e₂e₃) d³p d³q = π² ∫_D F de₁de₂de₃`**
- `lintegral_total_energy`: the total of the three energies as a variable
- `setLIntegral_energyTriangle_zero`: without masses `D` is Dalitz's triangle `eᵢ ≤ T/2`,
  `T = e₁ + e₂ + e₃`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Real
open scoped ENNReal

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- `√(r² + m²)`. -/
noncomputable def shellEnergy (m r : ℝ) : ℝ := √(r ^ 2 + m ^ 2)

/-- `√(e² - m²)`, the inverse of `shellEnergy m`. -/
noncomputable def shellRadius (m e : ℝ) : ℝ := √(e ^ 2 - m ^ 2)

@[fun_prop]
theorem continuous_shellEnergy (m : ℝ) : Continuous (shellEnergy m) := by
  unfold shellEnergy
  fun_prop

@[fun_prop]
theorem continuous_shellRadius (m : ℝ) : Continuous (shellRadius m) := by
  unfold shellRadius
  fun_prop

theorem shellEnergy_nonneg (m r : ℝ) : 0 ≤ shellEnergy m r := sqrt_nonneg _

theorem shellEnergy_sq (m r : ℝ) : shellEnergy m r ^ 2 = r ^ 2 + m ^ 2 :=
  sq_sqrt (by positivity)

theorem le_shellEnergy (m r : ℝ) : r ≤ shellEnergy m r :=
  le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem shellEnergy_pos (m : ℝ) {r : ℝ} (hr : 0 < r) : 0 < shellEnergy m r :=
  hr.trans_le (le_shellEnergy m r)

theorem shellEnergy_zero_left {r : ℝ} (hr : 0 ≤ r) : shellEnergy 0 r = r := by
  rw [shellEnergy, zero_pow two_ne_zero, add_zero, sqrt_sq hr]

theorem shellRadius_shellEnergy (m : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    shellRadius m (shellEnergy m r) = r := by
  rw [shellRadius, shellEnergy_sq, add_sub_cancel_right, sqrt_sq hr]

theorem shellEnergy_shellRadius {m e : ℝ} (hm : 0 ≤ m) (he : m ≤ e) :
    shellEnergy m (shellRadius m e) = e := by
  rw [shellEnergy, shellRadius, sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ hm he 2)),
    sub_add_cancel, sqrt_sq (hm.trans he)]

theorem hasDerivAt_shellEnergy (m : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (shellEnergy m) (r / shellEnergy m r) r := by
  have h := ((hasDerivAt_pow 2 r).add_const (m ^ 2)).sqrt (by positivity)
  refine h.congr_deriv ?_
  rw [shellEnergy]
  norm_num
  rw [mul_div_mul_left _ _ two_ne_zero]

/-! ### Polar coordinates -/

theorem norm_toLp_smul {n : Space3} (hn : n ⬝ᵥ n = 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖(WithLp.toLp 2 (r • n) : V)‖ = r := by
  have h : ‖(WithLp.toLp 2 n : V)‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_toLp_toLp, star_trivial, hn, sqrt_one]
  rw [WithLp.toLp_smul, norm_smul, h, mul_one, Real.norm_of_nonneg hr]

/-- **Polar coordinates**: `d³p = r² dr dn`. -/
theorem lintegral_eq_lintegral_polar {G : V → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G p = ∫⁻ n, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 2) * G (WithLp.toLp 2 (r • n)) ∂volume ∂sphereMeasure 3 := by
  have h2 : Measurable fun z : Space3 => G (WithLp.toLp 2 z) :=
    hG.comp (PiLp.continuous_toLp 2 _).measurable
  rw [← lintegral_eq_lintegral_sphereMeasure h2]
  exact ((PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hG).symm

/-- `∫ Φ(|p|) d³p = 4π ∫₀^∞ r² Φ(r) dr`. -/
theorem lintegral_norm_three {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ p : V, Φ ‖p‖
      = ENNReal.ofReal (4 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * Φ r := by
  rw [lintegral_eq_lintegral_polar (G := fun p : V => Φ ‖p‖) (hΦ.comp measurable_norm)]
  have h : ∀ᵐ n ∂sphereMeasure 3, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 2) * Φ ‖(WithLp.toLp 2 (r • n) : V)‖
      = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * Φ r := by
    filter_upwards [ae_dotProduct_self_eq_one] with n hn
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [norm_toLp_smul hn (le_of_lt hr)]
  rw [lintegral_congr_ae h, lintegral_const, sphereMeasure_three_univ, mul_comm]

/-- The substitution `e = √(r² + m²)`, for which `r dr = e de`. -/
theorem lintegral_radius_energy {m : ℝ} (hm : 0 ≤ m) (H : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / shellEnergy m r) * H (shellEnergy m r)
      = ∫⁻ e in Ioi m, H e := by
  have himage : shellEnergy m '' Ioi 0 = Ioi m := by
    apply Subset.antisymm
    · rintro _ ⟨r, hr, rfl⟩
      have h : m ^ 2 < shellEnergy m r ^ 2 := by
        rw [shellEnergy_sq]
        exact lt_add_of_pos_left _ (pow_pos hr 2)
      exact (pow_lt_pow_iff_left₀ hm (shellEnergy_nonneg _ _) two_ne_zero).1 h
    · intro e he
      have h : 0 < shellRadius m e :=
        sqrt_pos.2 (sub_pos.2 (pow_lt_pow_left₀ he hm two_ne_zero))
      exact ⟨shellRadius m e, h, shellEnergy_shellRadius hm (le_of_lt he)⟩
  have hmono : InjOn (shellEnergy m) (Ioi 0) := fun a ha b hb h => by
    rw [← shellRadius_shellEnergy m (le_of_lt ha), h, shellRadius_shellEnergy m (le_of_lt hb)]
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r hr => (hasDerivAt_shellEnergy m hr).hasDerivWithinAt) hmono]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [abs_of_nonneg (div_nonneg (le_of_lt hr) (shellEnergy_nonneg _ _))]

/-- The integral of a nonnegative continuous function over an interval, as an interval
integral. -/
theorem setLIntegral_ofReal_Icc {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hf.continuousOn.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ h0))]

/-! ### Two vectors -/

/-- `√(a² + b² + 2ab z)`, the length of the sum of two vectors of lengths `a`, `b` whose angle has
the cosine `z`. -/
noncomputable def thirdSide (a b z : ℝ) : ℝ := √(a ^ 2 + b ^ 2 + 2 * a * b * z)

/-- `∫ g(|q|, |p + q|) d³q = 2π ∫₀^∞ r² ∫_{-1}^{1} g(r, √(|p|² + r² + 2|p|r z)) dz dr`. -/
theorem lintegral_norm_norm_add {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (p : V) :
    ∫⁻ q : V, g ‖q‖ ‖p + q‖
      = ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2)
        * ∫⁻ z in Ioo (-1 : ℝ) 1, g r (thirdSide ‖p‖ r z) := by
  set a := ‖p‖ with ha
  set e : V := WithLp.toLp 2 ![0, 0, 1] with he
  have hen : ‖e‖ = 1 := by
    simp [he, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have ha0 : 0 ≤ a := norm_nonneg _
  set φ := (ℝ ∙ (a • e - p))ᗮ.reflection with hφ
  have hφe : φ (a • e) = p :=
    Submodule.reflection_sub (by rw [norm_smul, hen, mul_one, Real.norm_of_nonneg ha0])
  have hg' : ∀ f₁ f₂ : V → ℝ, Measurable f₁ → Measurable f₂ →
      Measurable fun q => g (f₁ q) (f₂ q) := fun f₁ f₂ h₁ h₂ => hg.comp (h₁.prodMk h₂)
  have hrot : ∫⁻ q : V, g ‖q‖ ‖p + q‖ = ∫⁻ q : V, g ‖q‖ ‖a • e + q‖ := by
    rw [← φ.measurePreserving.lintegral_comp (hg' (fun q => ‖q‖) (fun q => ‖p + q‖)
      (by fun_prop) (by fun_prop))]
    refine lintegral_congr fun q => ?_
    rw [← hφe, ← map_add, φ.norm_map, φ.norm_map]
  have hside : ∀ n : Space3, n ⬝ᵥ n = 1 → ∀ r : ℝ, 0 ≤ r →
      ‖a • e + WithLp.toLp 2 (r • n)‖ = thirdSide a r (n 2) := by
    intro n hn r hr
    have h1 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hn
    rw [EuclideanSpace.norm_eq, thirdSide, Fin.sum_univ_three]
    congr 1
    simp only [he, PiLp.add_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, zero_add, mul_one]
    linear_combination r ^ 2 * h1
  set I : ℝ → ℝ≥0∞ := fun z => ∫⁻ r in Ioi (0 : ℝ),
    ENNReal.ofReal (r ^ 2) * g r (thirdSide a r z) with hI
  have hside' : Measurable fun x : ℝ × ℝ => thirdSide a x.2 x.1 :=
    Continuous.measurable (by unfold thirdSide; fun_prop)
  have hJ : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (x.2 ^ 2) * g x.2 (thirdSide a x.2 x.1) :=
    (by fun_prop : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (x.2 ^ 2)).mul
      (hg.comp (measurable_snd.prodMk hside'))
  have hIm : Measurable I := hJ.lintegral_prod_right'
  have h1 : ∫⁻ q : V, g ‖q‖ ‖a • e + q‖ = ∫⁻ n, I (n 2) ∂sphereMeasure 3 := by
    rw [lintegral_eq_lintegral_polar (hg' (fun q => ‖q‖) (fun q => ‖a • e + q‖) (by fun_prop)
      (by fun_prop))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one] with n hn
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [norm_toLp_smul hn (le_of_lt hr), hside n hn r (le_of_lt hr)]
  have h2 : ∫⁻ n, I (n 2) ∂sphereMeasure 3
      = ENNReal.ofReal (2 * π) * ∫⁻ z in Ioo (-1 : ℝ) 1, I z := by
    rw [lintegral_sphereMeasure_three (F := fun n => I (n 2)) (hIm.comp (measurable_pi_apply 2))]
    have h3 : ∀ φ z : ℝ, I (spherePoint z φ 2) = I z := fun φ z => by simp [spherePoint]
    simp only [h3]
    rw [setLIntegral_const, volume_Ioo, mul_comm]
    congr 2
    ring
  have h4 : ∫⁻ z in Ioo (-1 : ℝ) 1, I z = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2)
      * ∫⁻ z in Ioo (-1 : ℝ) 1, g r (thirdSide a r z) := by
    rw [hI, lintegral_lintegral_swap hJ.aemeasurable]
    exact lintegral_congr fun r => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hrot, h1, h2, h4]

/-- The substitution `s = √(a² + b² + 2ab z + m²)`, for which `s ds = ab dz`. -/
theorem lintegral_thirdSide (m : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (H : ℝ → ℝ≥0∞) :
    ∫⁻ z in Ioo (-1 : ℝ) 1, H (shellEnergy m (thirdSide a b z))
      = ∫⁻ s in Ioo (shellEnergy m (a - b)) (shellEnergy m (a + b)),
          ENNReal.ofReal (s / (a * b)) * H s := by
  set S : ℝ → ℝ := fun z => √(a ^ 2 + b ^ 2 + 2 * a * b * z + m ^ 2) with hS
  have hab : 0 < a * b := mul_pos ha hb
  have hin : ∀ z : ℝ, -1 < z → 0 < a ^ 2 + b ^ 2 + 2 * a * b * z + m ^ 2 := fun z hz => by
    have h1 : 0 < 2 * a * b * (z + 1) := by
      have : 0 < z + 1 := by linarith
      positivity
    nlinarith [sq_nonneg (a - b), sq_nonneg m]
  have hSE : ∀ z ∈ Ioo (-1 : ℝ) 1, shellEnergy m (thirdSide a b z) = S z := by
    intro z hz
    rw [shellEnergy, thirdSide, sq_sqrt]
    nlinarith [hin z hz.1, sq_nonneg (a - b), mul_pos hab (show 0 < z + 1 by linarith [hz.1])]
  have hmono : StrictMonoOn S (Icc (-1) 1) := fun x hx y _ hxy => by
    have h1 : a ^ 2 + b ^ 2 + 2 * a * b * x + m ^ 2
        < a ^ 2 + b ^ 2 + 2 * a * b * y + m ^ 2 := by
      have := mul_lt_mul_of_pos_left hxy (mul_pos (mul_pos two_pos ha) hb)
      linarith
    refine sqrt_lt_sqrt ?_ h1
    nlinarith [sq_nonneg (a - b), sq_nonneg m, mul_nonneg hab.le (show 0 ≤ x + 1 by
      linarith [hx.1])]
  have hcont : ContinuousOn S (Icc (-1) 1) := by
    rw [hS]
    fun_prop
  have h1 : S (-1) = shellEnergy m (a - b) := by
    simp only [hS, shellEnergy]
    congr 1
    ring
  have h2 : S 1 = shellEnergy m (a + b) := by
    simp only [hS, shellEnergy]
    congr 1
    ring
  have himage : S '' Ioo (-1) 1 = Ioo (shellEnergy m (a - b)) (shellEnergy m (a + b)) := by
    rw [← h1, ← h2]
    refine Subset.antisymm ?_ (intermediate_value_Ioo (by norm_num) hcont)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hmono (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self hz) hz.1,
      hmono (Ioo_subset_Icc_self hz) (right_mem_Icc.2 (by norm_num)) hz.2⟩
  have hderiv : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt S (a * b / S z) z := by
    intro z hz
    have h := ((((hasDerivAt_id z).const_mul (2 * a * b)).const_add (a ^ 2 + b ^ 2)).add_const
      (m ^ 2)).sqrt (hin z hz.1).ne'
    refine h.congr_deriv ?_
    simp only [hS, id_eq, mul_one]
    ring
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun z hz => (hderiv z hz).hasDerivWithinAt) (hmono.injOn.mono Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have hSz : 0 < S z := sqrt_pos.2 (hin z hz.1)
  rw [hSE z hz, abs_of_pos (div_pos hab hSz), ← mul_assoc,
    ← ENNReal.ofReal_mul (div_pos hab hSz).le, div_mul_div_cancel₀ hSz.ne', div_self hab.ne',
    ENNReal.ofReal_one, one_mul]

/-! ### Three energies -/

/-- The values `(e₁, e₂, e₃)` of `eᵢ ≥ mᵢ` for which three vectors of the lengths
`√(eᵢ² - mᵢ²)` can add up to zero. -/
def energyTriangle (m₁ m₂ m₃ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {e | m₁ ≤ e.1 ∧ m₂ ≤ e.2.1 ∧ m₃ ≤ e.2.2 ∧
    |shellRadius m₁ e.1 - shellRadius m₂ e.2.1| ≤ shellRadius m₃ e.2.2 ∧
    shellRadius m₃ e.2.2 ≤ shellRadius m₁ e.1 + shellRadius m₂ e.2.1}

theorem measurableSet_energyTriangle (m₁ m₂ m₃ : ℝ) :
    MeasurableSet (energyTriangle m₁ m₂ m₃) := by
  refine IsClosed.measurableSet ?_
  simp only [energyTriangle, Set.ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))) <;>
    refine isClosed_le ?_ ?_ <;> fun_prop

/-- For given `e₁`, `e₂` the third energy runs through an interval. -/
theorem mem_energyTriangle_iff {m₁ m₂ m₃ e₁ e₂ e₃ : ℝ} (hm₃ : 0 ≤ m₃) (h₁ : m₁ ≤ e₁)
    (h₂ : m₂ ≤ e₂) :
    (e₁, e₂, e₃) ∈ energyTriangle m₁ m₂ m₃ ↔
      e₃ ∈ Icc (shellEnergy m₃ (shellRadius m₁ e₁ - shellRadius m₂ e₂))
        (shellEnergy m₃ (shellRadius m₁ e₁ + shellRadius m₂ e₂)) := by
  set a := shellRadius m₁ e₁ with ha
  set b := shellRadius m₂ e₂ with hb
  have ha0 : 0 ≤ a := sqrt_nonneg _
  have hb0 : 0 ≤ b := sqrt_nonneg _
  have key : ∀ c, 0 ≤ c → (|a - b| ≤ c ∧ c ≤ a + b ↔
      shellEnergy m₃ c ∈ Icc (shellEnergy m₃ (a - b)) (shellEnergy m₃ (a + b))) := by
    intro c hc
    have hle : ∀ x y : ℝ, shellEnergy m₃ x ≤ shellEnergy m₃ y ↔ |x| ≤ |y| := by
      intro x y
      rw [shellEnergy, shellEnergy, sqrt_le_sqrt_iff (by positivity), add_le_add_iff_right,
        sq_le_sq]
    rw [mem_Icc, hle, hle, abs_of_nonneg hc, abs_of_nonneg (add_nonneg ha0 hb0)]
  constructor
  · rintro ⟨-, -, h3, h4⟩
    have h3' : m₃ ≤ e₃ := h3
    have := (key (shellRadius m₃ e₃) (sqrt_nonneg _)).1 h4
    rwa [shellEnergy_shellRadius hm₃ h3'] at this
  · intro h
    have h3 : m₃ ≤ e₃ := by
      refine le_trans ?_ h.1
      exact le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    refine ⟨h₁, h₂, h3, (key (shellRadius m₃ e₃) (sqrt_nonneg _)).2 ?_⟩
    rwa [shellEnergy_shellRadius hm₃ h3]

/-- The integral over the triangle as three integrals one after the other. -/
theorem setLIntegral_energyTriangle {m₁ m₂ m₃ : ℝ} (hm₃ : 0 ≤ m₃) {F : ℝ × ℝ × ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ e in energyTriangle m₁ m₂ m₃, F e
      = ∫⁻ e₁ in Ioi m₁, ∫⁻ e₂ in Ioi m₂,
          ∫⁻ e₃ in Ioo (shellEnergy m₃ (shellRadius m₁ e₁ - shellRadius m₂ e₂))
            (shellEnergy m₃ (shellRadius m₁ e₁ + shellRadius m₂ e₂)), F (e₁, e₂, e₃) := by
  have hD := measurableSet_energyTriangle m₁ m₂ m₃
  have hFD : Measurable ((energyTriangle m₁ m₂ m₃).indicator F) := hF.indicator hD
  have hzero : ∀ e : ℝ × ℝ × ℝ, e.1 < m₁ ∨ e.2.1 < m₂ →
      (energyTriangle m₁ m₂ m₃).indicator F e = 0 := by
    intro e he
    refine indicator_of_notMem (fun h => ?_) _
    rcases he with he | he
    · exact absurd h.1 (not_le.2 he)
    · exact absurd h.2.1 (not_le.2 he)
  have hres : ∀ (c : ℝ) (f : ℝ → ℝ≥0∞), (∀ x < c, f x = 0) →
      ∫⁻ x, f x = ∫⁻ x in Ioi c, f x := by
    intro c f hf
    rw [restrict_Ioi_eq_restrict_Ici, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun x => ?_
    by_cases hx : c ≤ x
    · rw [indicator_of_mem (mem_Ici.2 hx)]
    · rw [indicator_of_notMem (notMem_Ici.2 (not_le.1 hx)), hf x (not_le.1 hx)]
  rw [← lintegral_indicator hD, Measure.volume_eq_prod, lintegral_prod _ hFD.aemeasurable,
    hres m₁]
  swap
  · intro x hx
    simp only [hzero (x, _) (Or.inl hx), lintegral_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi fun e₁ h₁ => ?_
  have hF1 : Measurable fun y : ℝ × ℝ => (energyTriangle m₁ m₂ m₃).indicator F (e₁, y) :=
    hFD.comp measurable_prodMk_left
  rw [Measure.volume_eq_prod, lintegral_prod _ hF1.aemeasurable, hres m₂]
  swap
  · intro x hx
    simp only [hzero (e₁, x, _) (Or.inr hx), lintegral_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi fun e₂ h₂ => ?_
  rw [restrict_Ioo_eq_restrict_Icc, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun e₃ => ?_
  have h := mem_energyTriangle_iff (m₃ := m₃) (e₃ := e₃) hm₃ (le_of_lt h₁) (le_of_lt h₂)
  by_cases hm : (e₁, e₂, e₃) ∈ energyTriangle m₁ m₂ m₃
  · rw [indicator_of_mem hm, indicator_of_mem (h.1 hm)]
  · rw [indicator_of_notMem hm, indicator_of_notMem (mt h.2 hm)]

/-- **The integral over two vectors with three shell energies**:
`∫∫ F(e₁, e₂, e₃)/(8 e₁e₂e₃) d³p d³q = π² ∫_D F de₁ de₂ de₃`, where `e₁ = √(|p|² + m₁²)`,
`e₂ = √(|q|² + m₂²)`, `e₃ = √(|p + q|² + m₃²)` and `D` is `energyTriangle`. -/
theorem lintegral_three_shells {m₁ m₂ m₃ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₃ : 0 ≤ m₃)
    {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : V × V, F (shellEnergy m₁ ‖x.1‖, shellEnergy m₂ ‖x.2‖, shellEnergy m₃ ‖x.1 + x.2‖)
        * ENNReal.ofReal (8 * shellEnergy m₁ ‖x.1‖ * shellEnergy m₂ ‖x.2‖
          * shellEnergy m₃ ‖x.1 + x.2‖)⁻¹
      = ENNReal.ofReal (π ^ 2) * ∫⁻ e in energyTriangle m₁ m₂ m₃, F e := by
  set G : ℝ × ℝ × ℝ → ℝ≥0∞ := fun e => F e * ENNReal.ofReal (8 * e.1 * e.2.1 * e.2.2)⁻¹
    with hG
  have hGm : Measurable G := hF.mul (by fun_prop)
  set K : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞ := fun e₁ e₂ a b =>
    ∫⁻ e₃ in Ioo (shellEnergy m₃ (a - b)) (shellEnergy m₃ (a + b)), F (e₁, e₂, e₃) with hK
  set L : ℝ → ℝ≥0∞ := fun e₁ =>
    ∫⁻ e₂ in Ioi m₂, K e₁ e₂ (shellRadius m₁ e₁) (shellRadius m₂ e₂) with hL
  -- the integral over the second vector
  have inner : ∀ p : V, p ≠ 0 →
      ∫⁻ q : V, G (shellEnergy m₁ ‖p‖, shellEnergy m₂ ‖q‖, shellEnergy m₃ ‖p + q‖)
        = ENNReal.ofReal (π / (4 * (shellEnergy m₁ ‖p‖ * ‖p‖)))
          * L (shellEnergy m₁ ‖p‖) := by
    intro p hp
    have ha : 0 < ‖p‖ := norm_pos_iff.2 hp
    set e₁ := shellEnergy m₁ ‖p‖ with he₁
    have he₁0 : 0 < e₁ := shellEnergy_pos _ ha
    have hg : Measurable (Function.uncurry fun r s : ℝ =>
        G (e₁, shellEnergy m₂ r, shellEnergy m₃ s)) := hGm.comp (by fun_prop)
    rw [lintegral_norm_norm_add (g := fun r s => G (e₁, shellEnergy m₂ r, shellEnergy m₃ s)) hg p]
    have step : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2)
        * ∫⁻ z in Ioo (-1 : ℝ) 1, G (e₁, shellEnergy m₂ r, shellEnergy m₃ (thirdSide ‖p‖ r z))
        = ENNReal.ofReal (1 / (8 * (e₁ * ‖p‖))) * (ENNReal.ofReal (r / shellEnergy m₂ r)
          * K e₁ (shellEnergy m₂ r) ‖p‖ (shellRadius m₂ (shellEnergy m₂ r))) := by
      intro r hr
      have hr0 : 0 < r := hr
      set e₂ := shellEnergy m₂ r with he₂
      have he₂0 : 0 < e₂ := shellEnergy_pos _ hr0
      rw [lintegral_thirdSide m₃ ha hr0 (fun s => G (e₁, e₂, s)),
        shellRadius_shellEnergy m₂ hr0.le]
      have h1 : ∀ s ∈ Ioo (shellEnergy m₃ (‖p‖ - r)) (shellEnergy m₃ (‖p‖ + r)),
          ENNReal.ofReal (s / (‖p‖ * r)) * G (e₁, e₂, s)
            = ENNReal.ofReal (1 / (8 * e₁ * e₂ * (‖p‖ * r))) * F (e₁, e₂, s) := by
        intro s hs
        have hs0 : 0 < s := (shellEnergy_nonneg _ _).trans_lt hs.1
        rw [hG]
        simp only
        rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), mul_comm]
        congr 2
        field_simp
      rw [setLIntegral_congr_fun measurableSet_Ioo h1,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hK]
      simp only
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← mul_assoc (ENNReal.ofReal (1 / (8 * (e₁ * ‖p‖)))), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    rw [setLIntegral_congr_fun measurableSet_Ioi step,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_radius_energy hm₂ (fun e₂ => K e₁ e₂ ‖p‖ (shellRadius m₂ e₂)), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    have hrad : shellRadius m₁ e₁ = ‖p‖ := shellRadius_shellEnergy m₁ ha.le
    simp only [hL, hrad]
    congr 2
    field_simp
    ring
  -- measurability of the remaining function
  have hKm : Measurable fun x : ℝ × ℝ =>
      K x.1 x.2 (shellRadius m₁ x.1) (shellRadius m₂ x.2) := by
    have h : Measurable fun y : (ℝ × ℝ) × ℝ =>
        (Ioo (shellEnergy m₃ (shellRadius m₁ y.1.1 - shellRadius m₂ y.1.2))
          (shellEnergy m₃ (shellRadius m₁ y.1.1 + shellRadius m₂ y.1.2))).indicator
          (fun e₃ => F (y.1.1, y.1.2, e₃)) y.2 := by
      have hset : MeasurableSet {y : (ℝ × ℝ) × ℝ | y.2 ∈ Ioo
          (shellEnergy m₃ (shellRadius m₁ y.1.1 - shellRadius m₂ y.1.2))
          (shellEnergy m₃ (shellRadius m₁ y.1.1 + shellRadius m₂ y.1.2))} :=
        (measurableSet_lt (by fun_prop) measurable_snd).inter
          (measurableSet_lt measurable_snd (by fun_prop))
      exact Measurable.ite hset (hF.comp (by fun_prop)) measurable_const
    have h2 := h.lintegral_prod_right' (ν := volume)
    simpa only [hK, lintegral_indicator measurableSet_Ioo] using h2
  have hLm : Measurable L := hKm.lintegral_prod_right' (ν := volume.restrict (Ioi m₂))
  set Φ : ℝ → ℝ≥0∞ := fun a =>
    ENNReal.ofReal (π / (4 * (shellEnergy m₁ a * a))) * L (shellEnergy m₁ a) with hΦ
  have hΦm : Measurable Φ := by
    refine (by fun_prop : Measurable fun a => ENNReal.ofReal
      (π / (4 * (shellEnergy m₁ a * a)))).mul (hLm.comp (continuous_shellEnergy m₁).measurable)
  have houter : ∫⁻ x : V × V,
        G (shellEnergy m₁ ‖x.1‖, shellEnergy m₂ ‖x.2‖, shellEnergy m₃ ‖x.1 + x.2‖)
      = ∫⁻ p : V, Φ ‖p‖ := by
    have hm : Measurable fun x : V × V =>
        G (shellEnergy m₁ ‖x.1‖, shellEnergy m₂ ‖x.2‖, shellEnergy m₃ ‖x.1 + x.2‖) :=
      hGm.comp (Continuous.measurable (by fun_prop))
    rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : V)] with p hp
    exact inner p hp
  rw [houter, lintegral_norm_three hΦm, setLIntegral_energyTriangle hm₃ hF]
  have step : ∀ a ∈ Ioi (0 : ℝ), ENNReal.ofReal (a ^ 2) * Φ a
      = ENNReal.ofReal (π / 4) * (ENNReal.ofReal (a / shellEnergy m₁ a)
        * L (shellEnergy m₁ a)) := by
    intro a ha
    have ha0 : 0 < a := ha
    have he := shellEnergy_pos m₁ ha0
    rw [hΦ]
    simp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← mul_assoc (ENNReal.ofReal (π / 4)), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi step,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_radius_energy hm₁ L, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- Without masses and at the total `T = a + b + c`, the triangle inequality says that each value
is at most `T/2`. -/
theorem mem_energyTriangle_zero_iff (a b T : ℝ) :
    ((b, a, T - a - b) ∈ energyTriangle 0 0 0) ↔
      (a ∈ Icc 0 (T / 2) ∧ b ∈ Icc (T / 2 - a) (T / 2)) := by
  have h : ∀ x : ℝ, 0 ≤ x → shellRadius 0 x = x := fun x hx => by
    rw [shellRadius, zero_pow two_ne_zero, sub_zero, sqrt_sq hx]
  constructor
  · rintro ⟨hb, ha, hc, h1, h2⟩
    have hb' : 0 ≤ b := hb
    have ha' : 0 ≤ a := ha
    have hc' : 0 ≤ T - a - b := hc
    simp only [h b hb', h a ha', h (T - a - b) hc'] at h1 h2
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    exact ⟨⟨ha', by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨ha, ha'⟩, hb, hb'⟩
    have hb0 : 0 ≤ b := by linarith
    have hc : 0 ≤ T - a - b := by linarith
    refine ⟨hb0, ha, hc, ?_⟩
    simp only [h b hb0, h a ha, h (T - a - b) hc]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-- An integral over three energies can be taken over their total `T` and two of them. -/
theorem lintegral_total_energy {G : ℝ × ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ e, G e = ∫⁻ T, ∫⁻ a, ∫⁻ b, G (b, a, T - a - b) := by
  have h1 : ∫⁻ e, G e = ∫⁻ a, ∫⁻ b, ∫⁻ c, G (b, a, c) := by
    have h2 : ∫⁻ e, G e = ∫⁻ b, ∫⁻ a, ∫⁻ c, G (b, a, c) := by
      rw [Measure.volume_eq_prod, lintegral_prod _ hG.aemeasurable]
      refine lintegral_congr fun b => ?_
      have hm : Measurable fun y : ℝ × ℝ => G (b, y) := hG.comp measurable_prodMk_left
      rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
    rw [h2]
    have h3 : Measurable fun y : (ℝ × ℝ) × ℝ => G (y.1.1, y.1.2, y.2) := hG.comp (by fun_prop)
    exact lintegral_lintegral_swap h3.lintegral_prod_right'.aemeasurable
  have h4 : ∀ a b : ℝ, ∫⁻ c, G (b, a, c) = ∫⁻ T, G (b, a, T - a - b) := by
    intro a b
    simp only [sub_sub]
    exact (lintegral_sub_right_eq_self (fun c => G (b, a, c)) (a + b)).symm
  have h6 : ∀ a : ℝ, ∫⁻ b, ∫⁻ T, G (b, a, T - a - b) = ∫⁻ T, ∫⁻ b, G (b, a, T - a - b) := by
    intro a
    have hm : Measurable fun y : ℝ × ℝ => G (y.1, a, y.2 - a - y.1) := hG.comp (by fun_prop)
    exact lintegral_lintegral_swap hm.aemeasurable
  have hm : Measurable fun y : (ℝ × ℝ) × ℝ => G (y.2, y.1.1, y.1.2 - y.1.1 - y.2) :=
    hG.comp (by fun_prop)
  rw [h1]
  simp only [h4, h6]
  exact lintegral_lintegral_swap hm.lintegral_prod_right'.aemeasurable

/-- A region of the energies of total at most `E`, given by intervals for the total `T` and two
of the energies, as an iterated integral. -/
theorem setLIntegral_total_energy {D : Set (ℝ × ℝ × ℝ)} (hD : MeasurableSet D)
    {I : Set ℝ} {J : ℝ → Set ℝ} {K : ℝ → ℝ → Set ℝ} (hI : MeasurableSet I)
    (hJ : ∀ T, MeasurableSet (J T)) (hK : ∀ T a, MeasurableSet (K T a))
    (hmem : ∀ T a b, (b, a, T - a - b) ∈ D ↔ T ∈ I ∧ a ∈ J T ∧ b ∈ K T a)
    {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ e in D, F e = ∫⁻ T in I, ∫⁻ a in J T, ∫⁻ b in K T a, F (b, a, T - a - b) := by
  rw [← lintegral_indicator hD, lintegral_total_energy (hF.indicator hD),
    ← lintegral_indicator hI]
  refine lintegral_congr fun T => ?_
  by_cases hT : T ∈ I
  · rw [indicator_of_mem hT, ← lintegral_indicator (hJ T)]
    refine lintegral_congr fun a => ?_
    by_cases ha : a ∈ J T
    · rw [indicator_of_mem ha, ← lintegral_indicator (hK T a)]
      refine lintegral_congr fun b => ?_
      by_cases hb : b ∈ K T a
      · rw [indicator_of_mem hb, indicator_of_mem ((hmem T a b).2 ⟨hT, ha, hb⟩)]
      · rw [indicator_of_notMem hb]
        exact indicator_of_notMem (fun h => hb ((hmem T a b).1 h).2.2) F
    · rw [indicator_of_notMem ha]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun b => ?_)
      exact indicator_of_notMem (fun h => ha ((hmem T a b).1 h).2.1) F
  · rw [indicator_of_notMem hT]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun a => ?_)
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun b => ?_)
    exact indicator_of_notMem (fun h => hT ((hmem T a b).1 h).1) F

/-- **Dalitz's triangle**: without masses the integral over the energies of total at most `E` can
be taken over the total `T` and two energies with `a ≤ T/2`, `T/2 - a ≤ b ≤ T/2`. -/
theorem setLIntegral_energyTriangle_zero {E : ℝ} {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ e in energyTriangle 0 0 0 ∩ {e | e.1 + e.2.1 + e.2.2 ≤ E}, F e
      = ∫⁻ T in Icc 0 E, ∫⁻ a in Icc 0 (T / 2), ∫⁻ b in Icc (T / 2 - a) (T / 2),
          F (b, a, T - a - b) := by
  refine setLIntegral_total_energy ((measurableSet_energyTriangle 0 0 0).inter
    (measurableSet_le (by fun_prop) measurable_const)) measurableSet_Icc
    (fun _ => measurableSet_Icc) (fun _ _ => measurableSet_Icc) (fun T a b => ?_) hF
  have h : b + a + (T - a - b) = T := by ring
  rw [mem_inter_iff, mem_energyTriangle_zero_iff,
    show (b, a, T - a - b) ∈ {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} ↔ T ≤ E by
      rw [mem_ofPred_eq, h]]
  constructor
  · rintro ⟨⟨ha, hb⟩, hE⟩
    exact ⟨⟨by linarith [ha.1, ha.2], hE⟩, ha, hb⟩
  · rintro ⟨hT, ha, hb⟩
    exact ⟨⟨ha, hb⟩, hT.2⟩

/-- With one mass, at the total `T`: `a` runs from `m` to `(T² + m²)/(2T)`, and `b` through an
interval of the length `√(a² - m²)`. -/
theorem mem_energyTriangle_one_mass_iff {m : ℝ} (hm : 0 < m) (a b T : ℝ) :
    ((b, a, T - a - b) ∈ energyTriangle 0 m 0) ↔
      (m ≤ T ∧ a ∈ Icc m ((T ^ 2 + m ^ 2) / (2 * T)) ∧
        b ∈ Icc ((T - a - shellRadius m a) / 2) ((T - a + shellRadius m a) / 2)) := by
  have h : ∀ x : ℝ, 0 ≤ x → shellRadius 0 x = x := fun x hx => by
    rw [shellRadius, zero_pow two_ne_zero, sub_zero, sqrt_sq hx]
  set r := shellRadius m a with hr
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr2 : m ≤ a → r ^ 2 = a ^ 2 - m ^ 2 := fun ha => by
    rw [hr, shellRadius, sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ hm.le ha 2))]
  constructor
  · rintro ⟨hb, ha, hc, h1, h2⟩
    have hb' : 0 ≤ b := hb
    have ha' : m ≤ a := ha
    have hc' : 0 ≤ T - a - b := hc
    simp only [h b hb', h (T - a - b) hc', ← hr] at h1 h2
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    have hrT : r ≤ T - a := by linarith
    have hT : m ≤ T := by linarith
    have hT0 : 0 < T := hm.trans_le hT
    refine ⟨hT, ⟨ha', ?_⟩, by linarith, by linarith⟩
    rw [le_div_iff₀ (mul_pos two_pos hT0)]
    have h5 := pow_le_pow_left₀ hr0 hrT 2
    rw [hr2 ha'] at h5
    nlinarith
  · rintro ⟨hT, ⟨ha, ha'⟩, hb, hb'⟩
    have hT0 : 0 < T := hm.trans_le hT
    rw [le_div_iff₀ (mul_pos two_pos hT0)] at ha'
    have haT : a ≤ T := by nlinarith
    have hrT : r ≤ T - a := by
      refine (pow_le_pow_iff_left₀ hr0 (sub_nonneg.2 haT) two_ne_zero).1 ?_
      rw [hr2 ha]
      nlinarith
    have hb0 : 0 ≤ b := by linarith
    have hc : 0 ≤ T - a - b := by linarith
    refine ⟨hb0, ha, hc, ?_⟩
    simp only [h b hb0, h (T - a - b) hc, ← hr]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

end PhysicsMath.Mathematics
