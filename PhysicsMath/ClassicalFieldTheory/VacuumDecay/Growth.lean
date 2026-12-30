module

public import PhysicsMath.ClassicalFieldTheory.VacuumDecay.Bounce

/-!
# The bubble after its creation

If `φ_b(r)` solves the equation of the bounce in four dimensions, then
`φ(t, x) = φ_b(√(|x|² - t²))` solves the field equation `∂_t²φ - Δφ + U'(φ) = 0` outside the light
cone, `|x| > |t|`, in three dimensions (`c = 1`). The field is the same for all observers in
uniform motion. The wall, the surface `|x|² - t² = R₀²`, has the radius `R(t) = √(R₀² + t²)`; its
speed increases towards that of light, and its energy `4π R² σ/√(1 - R'²)` equals the energy
`(4π/3) ε R³` that the change of the vacuum has set free, if `R₀ = 3σ/ε`.

## Physical assumptions
The field equation is that of the Lorentzian action of the field (see `Bounce.lean`). That the
bubble appears at rest with the profile of the bounce is the semiclassical picture of Coleman and
is not derived here. The energy of the wall is that of the thin-wall approximation.

## Main definitions
- `bubbleField φ_b t x`, `wallRadius R₀ t`

## Main results
- `bubbleField_fieldEquation`: the field equation outside the light cone
- `bubbleField_boost`: invariance under a boost
- `deriv_wallRadius`, `strictMonoOn_wallSpeed`, `wallSpeed_lt_one`, `tendsto_wallSpeed`
- `wall_energy_eq`: all the energy that is set free is in the wall

## Not covered
The field inside the light cone, `|x| ≤ |t|`.

## References
- S. Coleman, *Fate of the false vacuum: Semiclassical theory*, Phys. Rev. D **15**, 2929 (1977),
  doi 10.1103/PhysRevD.15.2929
-/

@[expose] public section

open Filter Set Real PhysicsMath.Mathematics
open scoped Topology ContDiff

namespace PhysicsMath.ClassicalFieldTheory.VacuumDecay

variable {U φ : ℝ → ℝ} {φp t R₀ σ ε : ℝ} {x : Fin 3 → ℝ}

/-- The field `φ(t, x) = φ_b(√(|x|² - t²))` of a bubble. -/
noncomputable def bubbleField (φ : ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ := φ (√(radiusSq x - t ^ 2))

/-- The second time derivative `φ'' t²/s² - φ' (1/s + t²/s³)` with `s = √(|x|² - t²)`. -/
private theorem deriv_deriv_bubbleField_time (hφ : ContDiff ℝ 2 φ) (h : t ^ 2 < radiusSq x) :
    deriv (deriv fun s => bubbleField φ s x) t
      = deriv (deriv φ) (√(radiusSq x - t ^ 2)) * (t ^ 2 / √(radiusSq x - t ^ 2) ^ 2)
        - deriv φ (√(radiusSq x - t ^ 2))
          * (1 / √(radiusSq x - t ^ 2) + t ^ 2 / √(radiusSq x - t ^ 2) ^ 3) := by
  set c := radiusSq x with hc
  have hS : ∀ s : ℝ, s ^ 2 < c → HasDerivAt (fun s => √(c - s ^ 2)) (-s / √(c - s ^ 2)) s := by
    intro s hs
    have h0 : c - s ^ 2 ≠ 0 := (sub_pos.2 hs).ne'
    refine (((hasDerivAt_pow 2 s).const_sub c).sqrt h0).congr_deriv ?_
    have := (sqrt_pos.2 (sub_pos.2 hs)).ne'
    push_cast
    field_simp
  have hd1 : ∀ᶠ s in 𝓝 t, deriv (fun s => bubbleField φ s x) s
      = deriv φ (√(c - s ^ 2)) * (-s / √(c - s ^ 2)) := by
    have : ∀ᶠ s in 𝓝 t, s ^ 2 < c :=
      (continuous_pow 2).continuousAt.eventually (gt_mem_nhds h)
    filter_upwards [this] with s hs
    exact ((hφ.differentiable two_ne_zero _).hasDerivAt.comp s (hS s hs)).deriv
  rw [EventuallyEq.deriv_eq hd1]
  have hpos : 0 < √(c - t ^ 2) := sqrt_pos.2 (sub_pos.2 h)
  have h2 := (hφ.differentiable_deriv_two _).hasDerivAt.comp t (hS t h)
  have h3 := h2.mul ((hasDerivAt_neg t).fun_div (hS t h) hpos.ne')
  refine (h3.congr_deriv ?_).deriv
  have := hpos.ne'
  simp only [Function.comp_apply]
  field_simp
  ring

/-- `∂_i ∂_i φ = φ'' x_i²/s² + φ' (1/s - x_i²/s³)`. -/
private theorem partialDeriv_partialDeriv_bubbleField (hφ : ContDiff ℝ 2 φ)
    (h : t ^ 2 < radiusSq x) (i : Fin 3) :
    partialDeriv i (partialDeriv i (bubbleField φ t)) x
      = deriv (deriv φ) (√(radiusSq x - t ^ 2)) * (x i ^ 2 / √(radiusSq x - t ^ 2) ^ 2)
        + deriv φ (√(radiusSq x - t ^ 2))
          * (1 / √(radiusSq x - t ^ 2) - x i ^ 2 / √(radiusSq x - t ^ 2) ^ 3) := by
  set S : (Fin 3 → ℝ) → ℝ := fun y => √(radiusSq y - t ^ 2) with hS
  have hSd : ∀ y : Fin 3 → ℝ, t ^ 2 < radiusSq y → DifferentiableAt ℝ S y ∧
      partialDeriv i S y = y i / S y := by
    intro y hy
    have h0 : radiusSq y - t ^ 2 ≠ 0 := (sub_pos.2 hy).ne'
    have hr : DifferentiableAt ℝ (radiusSq (d := 3)) y :=
      (contDiff_radiusSq (n := 1)).differentiable one_ne_zero y
    have hd := ((hasDerivAt_sqrt h0).comp_hasFDerivAt y (hr.hasFDerivAt.sub_const (t ^ 2)))
    refine ⟨hd.differentiableAt, ?_⟩
    have e : partialDeriv i S y = (1 / (2 * √(radiusSq y - t ^ 2)))
        * partialDeriv i radiusSq y := by
      rw [partialDeriv, show S = (fun s => √s) ∘ fun y => radiusSq y - t ^ 2 from rfl, hd.fderiv]
      rfl
    have := (sqrt_pos.2 (sub_pos.2 hy)).ne'
    rw [e, partialDeriv_radiusSq, hS]
    field_simp
  have hev : ∀ᶠ y in 𝓝 x, t ^ 2 < radiusSq y :=
    continuous_radiusSq.continuousAt.eventually (lt_mem_nhds h)
  have h1 : partialDeriv i (bubbleField φ t) =ᶠ[𝓝 x] fun y => deriv φ (S y) * (y i / S y) := by
    filter_upwards [hev] with y hy
    obtain ⟨hd, he⟩ := hSd y hy
    have hc := (hφ.differentiable two_ne_zero (S y)).hasDerivAt.comp_hasFDerivAt y hd.hasFDerivAt
    rw [partialDeriv, show bubbleField φ t = φ ∘ S from rfl, hc.fderiv, ← he]
    rfl
  obtain ⟨hd, he⟩ := hSd x h
  have hpos : 0 < S x := sqrt_pos.2 (sub_pos.2 h)
  have hc := (hφ.differentiable_deriv_two (S x)).hasDerivAt.comp_hasFDerivAt x hd.hasFDerivAt
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt (x := x)
  have hq := hp.mul ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hd.hasFDerivAt)
  have h2 := (hc.mul hq).fderiv
  have e : (fun y => deriv φ (S y) * (y i / S y))
      = (deriv φ ∘ S) * (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
        * ((fun r => r⁻¹) ∘ S)) := by
    funext y
    simp [div_eq_mul_inv]
  rw [partialDeriv, h1.fderiv_eq, e, h2]
  change _ = deriv (deriv φ) (S x) * (x i ^ 2 / S x ^ 2)
    + deriv φ (S x) * (1 / S x - x i ^ 2 / S x ^ 3)
  have he' : fderiv ℝ S x (Pi.single i 1) = x i / S x := he
  have := hpos.ne'
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, he', Pi.mul_apply,
    Function.comp_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
  field_simp
  ring

/-- **The bubble solves the field equation** `∂_t²φ - Δφ + U'(φ) = 0` outside the light cone, if
its profile solves the equation of the bounce in four dimensions. -/
theorem bubbleField_fieldEquation (hφ : ContDiff ℝ 2 φ)
    (heq : ∀ r, 0 < r → deriv (deriv φ) r + 3 / r * deriv φ r = deriv U (φ r))
    (h : t ^ 2 < radiusSq x) :
    deriv (deriv fun s => bubbleField φ s x) t
      - (∑ i, partialDeriv i (partialDeriv i (bubbleField φ t)) x)
      + deriv U (bubbleField φ t x) = 0 := by
  have hpos : 0 < √(radiusSq x - t ^ 2) := sqrt_pos.2 (sub_pos.2 h)
  have hs : √(radiusSq x - t ^ 2) ^ 2 = radiusSq x - t ^ 2 := sq_sqrt (sub_pos.2 h).le
  have hsum : radiusSq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [radiusSq, Fin.sum_univ_three]
  rw [deriv_deriv_bubbleField_time hφ h]
  simp only [partialDeriv_partialDeriv_bubbleField hφ h, Fin.sum_univ_three]
  rw [bubbleField, ← heq _ hpos]
  set s := √(radiusSq x - t ^ 2) with hsdef
  have := hpos.ne'
  field_simp
  linear_combination (deriv (deriv φ) s * s - deriv φ s) * (hs + hsum)

/-- The equation of the bounce in four dimensions gives a solution of the field equation. -/
theorem IsBounce.bubbleField_fieldEquation (hb : IsBounce 4 U φp φ) (h : t ^ 2 < radiusSq x) :
    deriv (deriv fun s => bubbleField φ s x) t
      - (∑ i, partialDeriv i (partialDeriv i (bubbleField φ t)) x)
      + deriv U (bubbleField φ t x) = 0 := by
  refine VacuumDecay.bubbleField_fieldEquation hb.contDiff (fun r hr => ?_) h
  have := hb.eq r hr
  norm_num at this
  exact this

/-- **The bubble is the same for all observers in uniform motion**: the field does not change under
a boost. -/
theorem bubbleField_boost (φ : ℝ → ℝ) (η t : ℝ) (x : Fin 3 → ℝ) :
    bubbleField φ (cosh η * t + sinh η * x 0)
        ![cosh η * x 0 + sinh η * t, x 1, x 2]
      = bubbleField φ t x := by
  unfold bubbleField radiusSq
  congr 2
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  linear_combination (x 0 ^ 2 - t ^ 2) * cosh_sq_sub_sinh_sq η

/-! ### The wall -/

/-- The radius `√(R₀² + t²)` of the wall at the time `t`. -/
noncomputable def wallRadius (R₀ t : ℝ) : ℝ := √(R₀ ^ 2 + t ^ 2)

/-- On the wall the field has the value of the profile at `R₀`. -/
theorem bubbleField_wall (hR : 0 ≤ R₀) (hx : radius x = wallRadius R₀ t) :
    bubbleField φ t x = φ R₀ := by
  rw [bubbleField, ← radius_sq, hx, wallRadius, sq_sqrt (by positivity), add_sub_cancel_right,
    sqrt_sq hR]

private theorem wallRadius_pos (hR : R₀ ≠ 0) (t : ℝ) : 0 < wallRadius R₀ t :=
  sqrt_pos.2 (by positivity)

/-- The speed of the wall is `t/R(t)`. -/
theorem deriv_wallRadius (hR : R₀ ≠ 0) (t : ℝ) :
    deriv (wallRadius R₀) t = t / wallRadius R₀ t := by
  have h0 : R₀ ^ 2 + t ^ 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_pow 2 t).const_add (R₀ ^ 2)).sqrt h0
  refine (h.congr_deriv ?_).deriv
  have := (wallRadius_pos hR t).ne'
  rw [wallRadius] at this ⊢
  push_cast
  field_simp

/-- `1 - R'² = (R₀/R)²`. -/
private theorem one_sub_wallSpeed_sq (hR : R₀ ≠ 0) (t : ℝ) :
    1 - deriv (wallRadius R₀) t ^ 2 = (R₀ / wallRadius R₀ t) ^ 2 := by
  have h := (wallRadius_pos hR t).ne'
  have hs : wallRadius R₀ t ^ 2 = R₀ ^ 2 + t ^ 2 := sq_sqrt (by positivity)
  rw [deriv_wallRadius hR, div_pow, div_pow]
  field_simp
  linear_combination hs

/-- The wall is slower than light. -/
theorem wallSpeed_lt_one (hR : R₀ ≠ 0) (t : ℝ) : |deriv (wallRadius R₀) t| < 1 := by
  have h := one_sub_wallSpeed_sq hR t
  have h0 : 0 < (R₀ / wallRadius R₀ t) ^ 2 := by
    have := div_ne_zero hR (wallRadius_pos hR t).ne'
    positivity
  rw [← sq_lt_one_iff_abs_lt_one]
  linarith

/-- The speed of the wall increases. -/
theorem strictMonoOn_wallSpeed (hR : R₀ ≠ 0) : StrictMonoOn (deriv (wallRadius R₀)) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  have h : deriv (wallRadius R₀) a ^ 2 < deriv (wallRadius R₀) b ^ 2 := by
    have ha' := one_sub_wallSpeed_sq hR a
    have hb' := one_sub_wallSpeed_sq hR b
    have hlt : wallRadius R₀ a < wallRadius R₀ b :=
      sqrt_lt_sqrt (by positivity) (by nlinarith)
    have : (R₀ / wallRadius R₀ b) ^ 2 < (R₀ / wallRadius R₀ a) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_lt_div_of_pos_left (by positivity) (pow_pos (wallRadius_pos hR a) 2)
        (pow_lt_pow_left₀ hlt (wallRadius_pos hR a).le two_ne_zero)
    linarith
  have h0 : 0 ≤ deriv (wallRadius R₀) b := by
    rw [deriv_wallRadius hR]
    exact div_nonneg hb (wallRadius_pos hR b).le
  exact (abs_lt_of_sq_lt_sq' h h0).2

/-- **The speed of the wall tends to that of light.** -/
theorem tendsto_wallSpeed (hR : R₀ ≠ 0) : Tendsto (deriv (wallRadius R₀)) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => (√(R₀ ^ 2 * (t ^ 2)⁻¹ + 1))⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
    have h2 := (((h1.const_mul (R₀ ^ 2)).add_const 1).sqrt).inv₀ (by simp)
    simpa using h2
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have e : R₀ ^ 2 * (t ^ 2)⁻¹ + 1 = (R₀ ^ 2 + t ^ 2) / t ^ 2 := by
    have := ht.ne'
    field_simp
  rw [deriv_wallRadius hR, wallRadius, e, sqrt_div (by positivity), sqrt_sq ht.le, inv_div]

/-- **All of the energy that is set free is in the wall**: with `R₀ = 3σ/ε` the energy
`4π R² σ/√(1 - R'²)` of the wall is `(4π/3) ε R³` at all times, so the total energy of the bubble
stays zero. -/
theorem wall_energy_eq (hσ : 0 < σ) (hε : 0 < ε) (t : ℝ) :
    4 * π * wallRadius (3 * σ / ε) t ^ 2 * σ / √(1 - deriv (wallRadius (3 * σ / ε)) t ^ 2)
      = 4 * π / 3 * ε * wallRadius (3 * σ / ε) t ^ 3 := by
  have hR : (0 : ℝ) < 3 * σ / ε := by positivity
  have hw := wallRadius_pos hR.ne' t
  rw [one_sub_wallSpeed_sq hR.ne', sqrt_sq (div_pos hR hw).le]
  have := hσ.ne'
  have := hε.ne'
  have := hw.ne'
  field_simp

end PhysicsMath.ClassicalFieldTheory.VacuumDecay
