module

public import PhysicsMath.CondensedMatter.Micromagnetism.Skyrmion

/-!
# The charge of a rotationally symmetric skyrmion

For the rotationally symmetric fields

  `m = (sin θ(r) cos(nφ + φ₀), sin θ(r) sin(nφ + φ₀), cos θ(r))`

with `θ(0)` and `θ(∞)` in `πℤ` the charge is `Q = (n/2)(cos θ(0) - cos θ(∞))`, an integer, for
every `φ₀`.

## Physical assumptions
None: these are properties of fields of unit vectors.

Sufficient conditions for smoothness are used: `θ` is twice continuously differentiable and
constant near `0` and beyond a radius `R`.

Not covered: that the charge of every smooth field that is uniform far away is an integer, and
profiles that are not constant near the centre.

## Main definitions
- `radialField θ n φ₀`, `IsSkyrmionProfile θ`

## Main results
- `charge_radialField`, `exists_int_charge_radialField`
-/

@[expose] public section

open Real Matrix MeasureTheory Filter Set Metric PhysicsMath.Mathematics
open scoped Topology ContDiff

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-! ### Rotationally symmetric fields -/

/-- A profile that is twice continuously differentiable, equals a multiple `θ₀` of `π` near the
centre and a multiple `θ_∞` of `π` beyond the radius `R`. -/
structure IsSkyrmionProfile (θ : ℝ → ℝ) (θ₀ θinf δ R : ℝ) : Prop where
  /-- The profile is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 θ
  /-- The radius of the core is positive. -/
  δ_pos : 0 < δ
  /-- Near the centre the profile is constant. -/
  eq_zero : ∀ r ≤ δ, θ r = θ₀
  /-- Beyond `R` the profile is constant. -/
  eq_inf : ∀ r, R ≤ r → θ r = θinf
  /-- The value at the centre is a multiple of `π`. -/
  sin_zero : sin θ₀ = 0
  /-- The value far away is a multiple of `π`. -/
  sin_inf : sin θinf = 0

/-- The factor `e^{iφ₀} ((x₁ + i x₂)/r)ⁿ = e^{i(nφ + φ₀)}`. -/
noncomputable def phaseFactor (n : ℤ) (φ₀ : ℝ) (x : Fin 2 → ℝ) : ℂ :=
  Complex.exp (φ₀ * Complex.I) * (planeComplex x / radius x) ^ n

/-- The field `(sin θ(r) cos(nφ + φ₀), sin θ(r) sin(nφ + φ₀), cos θ(r))`. -/
noncomputable def radialField (θ : ℝ → ℝ) (n : ℤ) (φ₀ : ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![sin (θ (radius x)) * (phaseFactor n φ₀ x).re, sin (θ (radius x)) * (phaseFactor n φ₀ x).im,
    cos (θ (radius x))]

/-- At the point with the polar coordinates `(r, φ)` the field is the one of the description. -/
theorem radialField_polar (θ : ℝ → ℝ) (n : ℤ) (φ₀ φ : ℝ) {r : ℝ} (hr : 0 < r) :
    radialField θ n φ₀ ![r * cos φ, r * sin φ]
      = ![sin (θ r) * cos (n * φ + φ₀), sin (θ r) * sin (n * φ + φ₀), cos (θ r)] := by
  have h1 : radius ![r * cos φ, r * sin φ] = r := by
    rw [radius, radiusSq, Fin.sum_univ_two]
    simp only [cons_val]
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hr.le]
  have h2 : phaseFactor n φ₀ ![r * cos φ, r * sin φ]
      = Complex.exp ((n * φ + φ₀ : ℝ) * Complex.I) := by
    have h3 : planeComplex ![r * cos φ, r * sin φ] / (r : ℂ) = Complex.exp (φ * Complex.I) := by
      rw [div_eq_iff (Complex.ofReal_ne_zero.2 hr.ne')]
      apply Complex.ext <;>
        simp only [planeComplex, cons_val, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_zero,
          sub_zero, zero_add] <;>
        ring
    rw [phaseFactor, h1, h3, ← Complex.exp_intCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [radialField, h1, h2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private theorem radius_pos_of_ne {x : Fin 2 → ℝ} (hx : x ≠ 0) : 0 < radius x := by
  rw [radius_eq_norm, norm_pos_iff]
  exact (WithLp.toLp_eq_zero 2).not.2 hx

private theorem continuous_radius_two : Continuous (radius : (Fin 2 → ℝ) → ℝ) := by
  unfold radius radiusSq
  fun_prop

private theorem norm_phaseFactor {x : Fin 2 → ℝ} (hx : x ≠ 0) (n : ℤ) (φ₀ : ℝ) :
    ‖phaseFactor n φ₀ x‖ = 1 := by
  have hr := radius_pos_of_ne hx
  have h1 : ‖planeComplex x‖ = radius x := by
    rw [Complex.norm_def, planeComplex, Complex.normSq_mk, radius, radiusSq, Fin.sum_univ_two,
      sq, sq]
  rw [phaseFactor, norm_mul, norm_zpow, norm_div, Complex.norm_real, h1,
    Real.norm_of_nonneg hr.le, div_self hr.ne', _root_.one_zpow, mul_one,
    Complex.norm_exp_ofReal_mul_I]

private theorem radialField_eq_of_lt {θ : ℝ → ℝ} {θ₀ θinf δ R : ℝ}
    (h : IsSkyrmionProfile θ θ₀ θinf δ R) (n : ℤ) (φ₀ : ℝ) {x : Fin 2 → ℝ} (hx : radius x ≤ δ) :
    radialField θ n φ₀ x = ![0, 0, cos θ₀] := by
  rw [radialField, h.eq_zero _ hx, h.sin_zero, zero_mul, zero_mul]

theorem radialField_dotProduct_self {θ : ℝ → ℝ} {θ₀ θinf δ R : ℝ}
    (h : IsSkyrmionProfile θ θ₀ θinf δ R) (n : ℤ) (φ₀ : ℝ) (x : Fin 2 → ℝ) :
    radialField θ n φ₀ x ⬝ᵥ radialField θ n φ₀ x = 1 := by
  by_cases hx : x = 0
  · have h0 : radius x ≤ δ := by
      rw [hx, radius_zero]
      exact h.δ_pos.le
    rw [radialField_eq_of_lt h n φ₀ h0]
    have := sin_sq_add_cos_sq θ₀
    rw [h.sin_zero] at this
    simp only [dotProduct, Fin.sum_univ_three, cons_val]
    linear_combination this
  · have h1 := Complex.sq_norm (phaseFactor n φ₀ x)
    rw [norm_phaseFactor hx n φ₀, one_pow, Complex.normSq_apply] at h1
    simp only [radialField, dotProduct, Fin.sum_univ_three, cons_val]
    linear_combination (-(sin (θ (radius x)) ^ 2)) * h1 + sin_sq_add_cos_sq (θ (radius x))

private theorem contDiffAt_radius {x : Fin 2 → ℝ} (hx : x ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n (radius : (Fin 2 → ℝ) → ℝ) x := by
  have h : ContDiff ℝ n (radiusSq : (Fin 2 → ℝ) → ℝ) := by
    unfold radiusSq
    fun_prop
  exact h.contDiffAt.sqrt (radiusSq_pos hx).ne'

private theorem contDiff_planeComplex {n : ℕ∞ω} : ContDiff ℝ n planeComplex := by
  have e : planeComplex = fun x => ((x 0 : ℝ) : ℂ) + (x 1 : ℝ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [planeComplex]
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1)).mul contDiff_const)

private theorem contDiffAt_phaseFactor {x : Fin 2 → ℝ} (hx : x ≠ 0) (n : ℤ) (φ₀ : ℝ)
    {k : ℕ∞ω} : ContDiffAt ℝ k (phaseFactor n φ₀) x := by
  have hr := radius_pos_of_ne hx
  have hu : ContDiffAt ℝ k (fun x => planeComplex x / radius x) x := by
    simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
    exact contDiff_planeComplex.contDiffAt.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x ((contDiffAt_radius hx).inv hr.ne'))
  have hu0 : planeComplex x / radius x ≠ 0 := by
    refine div_ne_zero (fun h => hx ?_) (Complex.ofReal_ne_zero.2 hr.ne')
    funext i
    fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  have hz : ContDiffAt ℝ k (fun w : ℂ => w ^ n) (planeComplex x / radius x) := by
    rcases n with m | m
    · simp only [Int.ofNat_eq_natCast, zpow_natCast]
      exact contDiffAt_id.pow m
    · simp only [zpow_negSucc]
      exact (contDiffAt_id.pow (m + 1)).inv (pow_ne_zero _ hu0)
  exact contDiffAt_const.mul (ContDiffAt.comp (g := fun w : ℂ => w ^ n) x hz hu)

theorem contDiff_radialField {θ : ℝ → ℝ} {θ₀ θinf δ R : ℝ}
    (h : IsSkyrmionProfile θ θ₀ θinf δ R) (n : ℤ) (φ₀ : ℝ) :
    ContDiff ℝ 2 (radialField θ n φ₀) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x = 0
  · have he : radialField θ n φ₀ =ᶠ[𝓝 x] fun _ => ![0, 0, cos θ₀] := by
      have h0 : ∀ᶠ y in 𝓝 x, radius y < δ := by
        refine continuous_radius_two.continuousAt.eventually_lt_const ?_
        rw [hx, radius_zero]
        exact h.δ_pos
      filter_upwards [h0] with y hy using radialField_eq_of_lt h n φ₀ hy.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  have hθ : ContDiffAt ℝ 2 (fun x => θ (radius x)) x :=
    h.contDiff.contDiffAt.comp x (contDiffAt_radius hx)
  have hp := contDiffAt_phaseFactor hx n φ₀ (k := 2)
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i <;> simp only [radialField, Fin.reduceFinMk, cons_val]
  · exact hθ.sin.mul (Complex.reCLM.contDiff.contDiffAt.comp x hp)
  · exact hθ.sin.mul (Complex.imCLM.contDiff.contDiffAt.comp x hp)
  · exact hθ.cos

/-- **The derivatives of a rotationally symmetric field** along a coordinate line: `dΦ` is the
rate of the polar angle of the position. -/
private theorem partialDeriv_radialField {θ : ℝ → ℝ} {θ₀ θinf δ R : ℝ}
    (h : IsSkyrmionProfile θ θ₀ θinf δ R) (n : ℤ) (φ₀ : ℝ) {x : Fin 2 → ℝ} (hx : x ≠ 0)
    (i : Fin 2) (dΦ : ℝ)
    (hdΦ : planeComplex (Pi.single i 1) / radius x
        - planeComplex x * (x i / radius x : ℝ) / (radius x : ℂ) ^ 2
      = dΦ * Complex.I * (planeComplex x / radius x)) :
    partialDeriv i (radialField θ n φ₀) x
      = ![cos (θ (radius x)) * (deriv θ (radius x) * (x i / radius x))
              * (phaseFactor n φ₀ x).re
            - sin (θ (radius x)) * (n * dΦ) * (phaseFactor n φ₀ x).im,
          cos (θ (radius x)) * (deriv θ (radius x) * (x i / radius x))
              * (phaseFactor n φ₀ x).im
            + sin (θ (radius x)) * (n * dΦ) * (phaseFactor n φ₀ x).re,
          -(sin (θ (radius x))) * (deriv θ (radius x) * (x i / radius x))] := by
  set r := radius x with hr
  have hr0 : 0 < r := radius_pos_of_ne hx
  set E := phaseFactor n φ₀ x with hE
  have hu0 : planeComplex x / r ≠ 0 := by
    refine div_ne_zero (fun h0 => hx ?_) (Complex.ofReal_ne_zero.2 hr0.ne')
    funext i
    fin_cases i
    · exact congrArg Complex.re h0
    · exact congrArg Complex.im h0
  have h0 : HasDerivAt (fun t : ℝ => x + t • Pi.single i 1) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hx0 : x + (0 : ℝ) • Pi.single i 1 = x := by rw [zero_smul, add_zero]
  have hrad : HasDerivAt (fun t : ℝ => radius (x + t • Pi.single i 1)) (x i / r) 0 := by
    have h1 := HasDerivAt.radius h0 (by rwa [hx0])
    rw [hx0] at h1
    simpa [← hr] using h1
  have hrad0 : radius (x + (0 : ℝ) • Pi.single i 1) = r := by rw [hx0]
  have hz : HasDerivAt (fun t : ℝ => planeComplex (x + t • Pi.single i 1))
      (planeComplex (Pi.single i 1)) 0 := by
    have e : (fun t : ℝ => planeComplex (x + t • Pi.single i 1))
        = fun t : ℝ => planeComplex x + (t : ℂ) * planeComplex (Pi.single i 1) := by
      funext t
      apply Complex.ext <;> simp [planeComplex]
    rw [e]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (planeComplex (Pi.single i 1))).const_add (planeComplex x)
  have hrc : HasDerivAt (fun t : ℝ => (radius (x + t • Pi.single i 1) : ℂ)) (x i / r : ℝ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hrad
  have hquot : HasDerivAt (fun t : ℝ => planeComplex (x + t • Pi.single i 1)
        / (radius (x + t • Pi.single i 1) : ℂ)) (dΦ * Complex.I * (planeComplex x / r)) 0 := by
    refine (hz.div hrc (by rw [hrad0]; exact Complex.ofReal_ne_zero.2 hr0.ne')).congr_deriv ?_
    rw [hx0, ← hr, ← hdΦ]
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
    field_simp
  have hph : HasDerivAt (fun t : ℝ => phaseFactor n φ₀ (x + t • Pi.single i 1))
      (n * dΦ * Complex.I * E) 0 := by
    have h1 := ((hasDerivAt_zpow n (planeComplex x / r) (Or.inl hu0)).comp_of_eq (0 : ℝ) hquot
      (by simp [← hr])).const_mul (Complex.exp (φ₀ * Complex.I))
    refine h1.congr_deriv ?_
    rw [hE, phaseFactor, ← hr]
    have h2 : (planeComplex x / r) ^ (n - 1) * (planeComplex x / r)
        = (planeComplex x / r) ^ n := by
      rw [← zpow_add_one₀ hu0, sub_add_cancel]
    rw [← h2]
    ring
  have hθ : HasDerivAt (fun t : ℝ => θ (radius (x + t • Pi.single i 1)))
      (deriv θ r * (x i / r)) 0 :=
    (h.contDiff.differentiable two_ne_zero r).hasDerivAt.comp_of_eq 0 hrad hrad0.symm
  have hre : HasDerivAt (fun t : ℝ => (phaseFactor n φ₀ (x + t • Pi.single i 1)).re)
      (-(n * dΦ * E.im)) 0 := by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hph).congr_deriv ?_
    simp [Complex.mul_re]
  have him : HasDerivAt (fun t : ℝ => (phaseFactor n φ₀ (x + t • Pi.single i 1)).im)
      (n * dΦ * E.re) 0 := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hph).congr_deriv ?_
    simp [Complex.mul_im]
  have hline : HasDerivAt (fun t : ℝ => radialField θ n φ₀ (x + t • Pi.single i 1))
      ![cos (θ r) * (deriv θ r * (x i / r)) * E.re - sin (θ r) * (n * dΦ) * E.im,
        cos (θ r) * (deriv θ r * (x i / r)) * E.im + sin (θ r) * (n * dΦ) * E.re,
        -(sin (θ r)) * (deriv θ r * (x i / r))] 0 := by
    refine hasDerivAt_pi.2 fun j => ?_
    fin_cases j <;> simp only [radialField, Fin.reduceFinMk, cons_val]
    · refine (hθ.sin.mul hre).congr_deriv ?_
      rw [hrad0, hx0, ← hE]
      ring
    · refine (hθ.sin.mul him).congr_deriv ?_
      rw [hrad0, hx0, ← hE]
      ring
    · refine hθ.cos.congr_deriv ?_
      rw [hrad0]
  exact (((contDiff_radialField h n φ₀).differentiable two_ne_zero x).hasFDerivAt.hasLineDerivAt
    (Pi.single i 1)).unique hline

/-- The density of a rotationally symmetric field: `ρ = n sin θ θ' / r`. -/
private theorem chargeDensity_radialField {θ : ℝ → ℝ} {θ₀ θinf δ R : ℝ}
    (h : IsSkyrmionProfile θ θ₀ θinf δ R) (n : ℤ) (φ₀ : ℝ) {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    chargeDensity (radialField θ n φ₀) x
      = n * sin (θ (radius x)) * deriv θ (radius x) / radius x := by
  set r := radius x with hr
  have hr0 : 0 < r := radius_pos_of_ne hx
  have hr2 : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [hr, radius_sq, radiusSq, Fin.sum_univ_two]
  set E := phaseFactor n φ₀ x with hE
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have d0 := partialDeriv_radialField h n φ₀ hx 0 (-(x 1) / r ^ 2) (by
    have hrr : (r : ℂ) ^ 2 = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 := by exact_mod_cast hr2
    have hz : planeComplex x = x 0 + x 1 * Complex.I := by
      apply Complex.ext <;> simp [planeComplex]
    have h1 : planeComplex (Pi.single 0 1) = 1 := by
      apply Complex.ext <;> simp [planeComplex]
    rw [← hr, h1, hz]
    push_cast
    field_simp
    linear_combination hrr + (x 1 : ℂ) ^ 2 * Complex.I_sq)
  have d1 := partialDeriv_radialField h n φ₀ hx 1 (x 0 / r ^ 2) (by
    have hrr : (r : ℂ) ^ 2 = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 := by exact_mod_cast hr2
    have hz : planeComplex x = x 0 + x 1 * Complex.I := by
      apply Complex.ext <;> simp [planeComplex]
    have h1 : planeComplex (Pi.single 1 1) = Complex.I := by
      apply Complex.ext <;> simp [planeComplex]
    rw [← hr, h1, hz]
    push_cast
    field_simp
    linear_combination Complex.I * hrr - (x 0 : ℂ) * (x 1 : ℂ) * Complex.I_sq)
  have hE1 : E.re ^ 2 + E.im ^ 2 = 1 := by
    have h1 := norm_phaseFactor hx n φ₀
    rw [← hE] at h1
    have h2 := Complex.sq_norm E
    rw [h1, one_pow, Complex.normSq_apply] at h2
    linear_combination -h2
  have hm : radialField θ n φ₀ x = ![sin (θ r) * E.re, sin (θ r) * E.im, cos (θ r)] := rfl
  rw [chargeDensity, areaDensity, d0, d1, hm, ← hr, ← hE]
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val]
  have hsc := sin_sq_add_cos_sq (θ r)
  have key2 : (x 0 / r) * (x 0 / r ^ 2) - (x 1 / r) * (-(x 1) / r ^ 2) = 1 / r := by
    field_simp
    linear_combination -hr2
  linear_combination (n * sin (θ r) * deriv θ r / r) * ((E.re ^ 2 + E.im ^ 2) * hsc + hE1)
    + (n * sin (θ r) * deriv θ r * (E.re ^ 2 + E.im ^ 2)
      * (sin (θ r) ^ 2 + cos (θ r) ^ 2)) * key2

/-- **The charge** of the rotationally symmetric field is `(n/2)(cos θ(0) - cos θ(∞))`. -/
theorem charge_radialField {θ : ℝ → ℝ} {θ₀ θinf δ R : ℝ}
    (h : IsSkyrmionProfile θ θ₀ θinf δ R) (n : ℤ) (φ₀ : ℝ) :
    Integrable (chargeDensity (radialField θ n φ₀)) ∧
      charge (radialField θ n φ₀) = n / 2 * (cos θ₀ - cos θinf) := by
  set f : ℝ → ℝ := fun r => n * sin (θ r) * deriv θ r / r with hf
  have hae : chargeDensity (radialField θ n φ₀) =ᵐ[volume] fun x => f (radius x) := by
    have h0 : ∀ᵐ x : Fin 2 → ℝ, x ≠ 0 := by
      simp [ae_iff]
    filter_upwards [h0] with x hx using chargeDensity_radialField h n φ₀ hx
  have hθ' : Continuous (deriv θ) := h.contDiff.continuous_deriv (by norm_num)
  have hc : Continuous fun r => n * sin (θ r) * deriv θ r :=
    (continuous_const.mul (continuous_sin.comp h.contDiff.continuous)).mul hθ'
  have hzero : ∀ r, R < r → deriv θ r = 0 := fun r hr => by
    have e : θ =ᶠ[𝓝 r] fun _ => θinf := by
      filter_upwards [Ioi_mem_nhds hr] with s hs using h.eq_inf s hs.le
    rw [e.deriv_eq, deriv_const]
  have hint : ∫ r in Ioi (0 : ℝ), r • f r = n * (cos θ₀ - cos θinf) := by
    have e : EqOn (fun r => r • f r) (fun r => n * sin (θ r) * deriv θ r) (Ioi 0) := fun r hr => by
      simp only [smul_eq_mul, hf]
      rw [mul_div_cancel₀]
      exact ne_of_gt hr
    have hd : ∀ r, HasDerivAt (fun r => -(n * cos (θ r))) (n * sin (θ r) * deriv θ r) r :=
      fun r => by
        refine (((h.contDiff.differentiable two_ne_zero r).hasDerivAt.cos.const_mul
          (n : ℝ)).neg).congr_deriv ?_
        ring
    have hR : ∫ r in Ioi R, n * sin (θ r) * deriv θ r = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr => by rw [hzero r hr, mul_zero]
    have hiR : IntegrableOn (fun r => n * sin (θ r) * deriv θ r) (Ioi R) :=
      integrableOn_zero.congr_fun (fun r hr => by rw [hzero r hr, mul_zero]) measurableSet_Ioi
    rw [setIntegral_congr_fun measurableSet_Ioi e,
      ← intervalIntegral.integral_interval_add_Ioi' (hc.intervalIntegrable 0 R) hiR, hR, add_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
        (hc.intervalIntegrable 0 R), h.eq_inf R le_rfl, h.eq_zero 0 h.δ_pos.le]
    ring
  have hval : ∫ x, chargeDensity (radialField θ n φ₀) x = 2 * π * (n * (cos θ₀ - cos θinf)) := by
    rw [integral_congr_ae hae, integral_comp_radius_fin_two f, hint, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · have hcd : ContDiff ℝ 1 (radialField θ n φ₀) :=
      (contDiff_radialField h n φ₀).of_le one_le_two
    refine (continuous_chargeDensity hcd).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Fin 2 → ℝ) (max R 0 + 1)) fun x hx => ?_)
    rw [mem_closedBall_zero_iff, not_le] at hx
    have hrx : R < radius x := by
      have h1 : ‖x‖ ≤ radius x := by
        refine (pi_norm_le_iff_of_nonneg (radius_nonneg x)).2 fun i => ?_
        rw [Real.norm_eq_abs]
        exact abs_apply_le_radius x i
      linarith [le_max_left R 0]
    have hx0 : x ≠ 0 := by
      intro e
      rw [e, radius_zero] at hrx
      have h1 : ‖(0 : Fin 2 → ℝ)‖ = 0 := norm_zero
      rw [e, h1] at hx
      linarith [le_max_right R 0]
    rw [chargeDensity_radialField h n φ₀ hx0, hzero _ hrx, mul_zero, zero_div]
  · rw [charge, hval]
    field_simp
    ring

/-- The charge is an integer. -/
theorem exists_int_charge_radialField {θ : ℝ → ℝ} {θ₀ θinf δ R : ℝ}
    (h : IsSkyrmionProfile θ θ₀ θinf δ R) (n : ℤ) (φ₀ : ℝ) :
    ∃ k : ℤ, charge (radialField θ n φ₀) = k := by
  have key : ∀ t, sin t = 0 → ∃ j : ℤ, cos t = 1 - 2 * j := fun t ht => by
    rcases sin_eq_zero_iff_cos_eq.1 ht with h1 | h1
    · exact ⟨0, by rw [h1]; simp⟩
    · exact ⟨1, by rw [h1]; norm_num⟩
  obtain ⟨j, hj⟩ := key _ h.sin_zero
  obtain ⟨l, hl⟩ := key _ h.sin_inf
  refine ⟨n * (l - j), ?_⟩
  rw [(charge_radialField h n φ₀).2, hj, hl]
  push_cast
  ring

end PhysicsMath.CondensedMatter.Micromagnetism
