module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import PhysicsMath.Mathematics.PhaseLift
public import PhysicsMath.Mathematics.SecondOrderLinear

/-!
# Prüfer's angle

For a solution of `u'' = q u` that does not vanish identically, and a scale `s > 0`, the point
`(s u', u)` turns around the origin: `u = ρ sin θ`, `s u' = ρ cos θ`. The angle is
`θ(x) = ∫₀ˣ s (u'² - q u²)/(u² + s² u'²)`, and `θ' = cos² θ / s - s q sin² θ`. Pure analysis;
no physical assumption is used.

## Main definitions
- `prueferRate q s u v`, `prueferAngle q s u v`

## Main results
- `exists_polar_prueferAngle`: it is the angle of `(s u', u)`
- `hasDerivAt_prueferAngle`, `rate_eq_cos_sin`: the equation of the angle
- `le_of_angle_equations`: a comparison theorem
- `lt_of_sin_eq_zero`, `ncard_sin_eq_zero`: an angle that crosses the multiples of `π` upwards
  counts them
- `tendsto_zero_of_tendsto_sin`, `hasDerivAt_of_sin_sub_eq`: an angle from its sine

## References
- H. Prüfer, *Neue Herleitung der Sturm-Liouvilleschen Reihenentwicklung stetiger Funktionen*,
  Math. Ann. **95**, 499 (1926)
-/

@[expose] public section

open Set Real

namespace PhysicsMath.Mathematics

/-- The angular velocity `s (u'² - q u²)/(u² + s² u'²)` of the point `(s u', u)`. -/
noncomputable def prueferRate (q : ℝ → ℝ) (s : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  s * (v x ^ 2 - q x * u x ^ 2) / (u x ^ 2 + s ^ 2 * v x ^ 2)

/-- **Prüfer's angle**, with the value `0` at `x = 0`. -/
noncomputable def prueferAngle (q : ℝ → ℝ) (s : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, prueferRate q s u v t

variable {q u v : ℝ → ℝ} {s : ℝ}

/-- A solution with `u'(0) = 1` never vanishes together with its derivative. -/
theorem sq_add_sq_pos_of_secondOrder (h : IsSecondOrderSolution q u v) (hq : Continuous q)
    (h1 : v 0 = 1) (hs : 0 < s) (x : ℝ) : 0 < u x ^ 2 + s ^ 2 * v x ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun e => ?_
  have hu : u x = 0 := by
    have : u x ^ 2 = 0 := le_antisymm (by linarith [mul_nonneg (sq_nonneg s) (sq_nonneg (v x))])
      (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hv : v x = 0 := by
    have : s ^ 2 * v x ^ 2 = 0 := by
      linarith [sq_nonneg (u x), mul_nonneg (sq_nonneg s) (sq_nonneg (v x))]
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hs.ne'))
  have := (h.ext (isSecondOrderSolution_zero q) (isRegularCoefficient_of_continuous hq) (x₀ := x)
    hu hv).2
  rw [this] at h1
  exact zero_ne_one h1

theorem continuous_prueferRate (h : IsSecondOrderSolution q u v) (hq : Continuous q)
    (h1 : v 0 = 1) (hs : 0 < s) : Continuous (prueferRate q s u v) :=
  (continuous_const.mul ((h.continuous_deriv.pow 2).sub (hq.mul (h.continuous.pow 2)))).div
    ((h.continuous.pow 2).add (continuous_const.mul (h.continuous_deriv.pow 2)))
    fun x => (sq_add_sq_pos_of_secondOrder h hq h1 hs x).ne'

theorem hasDerivAt_prueferAngle (h : IsSecondOrderSolution q u v) (hq : Continuous q)
    (h1 : v 0 = 1) (hs : 0 < s) (x : ℝ) :
    HasDerivAt (prueferAngle q s u v) (prueferRate q s u v x) x :=
  ((continuous_prueferRate h hq h1 hs).integral_hasStrictDerivAt 0 x).hasDerivAt

/-- **The polar form**: `u = ρ sin θ` and `s u' = ρ cos θ` with `ρ > 0`. -/
theorem exists_polar_prueferAngle (h : IsSecondOrderSolution q u v) (hq : Continuous q)
    (h0 : u 0 = 0) (h1 : v 0 = 1) (hs : 0 < s) (x : ℝ) :
    ∃ ρ, 0 < ρ ∧ u x = ρ * sin (prueferAngle q s u v x)
      ∧ s * v x = ρ * cos (prueferAngle q s u v x) := by
  set g : ℝ → ℂ := fun t => (s * v t : ℝ) + (u t : ℝ) * Complex.I with hg
  set g' : ℝ → ℂ := fun t => (s * (q t * u t) : ℝ) + (v t : ℝ) * Complex.I
  have hd : ∀ t, HasDerivAt g (g' t) t := fun t =>
    (((h.hasDerivAt_deriv hq t).const_mul s).ofReal_comp).add
      ((h.hasDerivAt t).ofReal_comp.mul_const Complex.I)
  have hg' : Continuous g' :=
    (Complex.continuous_ofReal.comp (continuous_const.mul (hq.mul h.continuous))).add
      ((Complex.continuous_ofReal.comp h.continuous_deriv).mul continuous_const)
  have hn : ∀ t, Complex.normSq (g t) = u t ^ 2 + s ^ 2 * v t ^ 2 := fun t => by
    rw [hg, Complex.normSq_add_mul_I]
    ring
  have hg0 : ∀ t, g t ≠ 0 := fun t e => by
    have := sq_add_sq_pos_of_secondOrder h hq h1 hs t
    rw [← hn, e, map_zero] at this
    exact lt_irrefl _ this
  obtain ⟨φ, hφ, hpol⟩ := exists_hasDerivAt_phase hd hg' hg0
  have him : ∀ t, (g' t / g t).im = prueferRate q s u v t := fun t => by
    rw [Complex.div_im, hn, prueferRate]
    simp only [g', hg, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hθ : prueferAngle q s u v x = φ x - φ 0 := by
    rw [prueferAngle]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hφ t).congr_deriv (him t))
      ((continuous_prueferRate h hq h1 hs).intervalIntegrable _ _)
  have hg00 : g 0 = (s : ℂ) := by simp [hg, h0, h1]
  have hφ0 : Complex.exp ((φ 0 : ℂ) * Complex.I) = 1 := by
    have := hpol 0
    rw [hg00, Complex.norm_of_nonneg hs.le] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (Complex.ofReal_ne_zero.2 hs.ne')
  have key : g x = (‖g x‖ : ℂ) * Complex.exp ((prueferAngle q s u v x : ℝ) * Complex.I) := by
    rw [hθ, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hφ0, div_one]
    exact hpol x
  refine ⟨‖g x‖, norm_pos_iff.2 (hg0 x), ?_, ?_⟩
  · have := congrArg Complex.im key
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
    simpa [hg] using this
  · have := congrArg Complex.re key
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    simpa [hg] using this

/-- `tan θ = u/(s u')`, in the form without quotients. -/
theorem sin_prueferAngle_mul (h : IsSecondOrderSolution q u v) (hq : Continuous q) (h0 : u 0 = 0)
    (h1 : v 0 = 1) (hs : 0 < s) (x : ℝ) :
    sin (prueferAngle q s u v x) * (s * v x) = cos (prueferAngle q s u v x) * u x := by
  obtain ⟨ρ, -, hu, hv⟩ := exists_polar_prueferAngle h hq h0 h1 hs x
  rw [hv]
  conv_rhs => rw [hu]
  ring

/-- The angle has the right quadrant: `(u, s u')` is a positive multiple of
`(sin θ, cos θ)`. -/
theorem sin_cos_prueferAngle_pos (h : IsSecondOrderSolution q u v) (hq : Continuous q)
    (h0 : u 0 = 0) (h1 : v 0 = 1) (hs : 0 < s) (x : ℝ) :
    0 < sin (prueferAngle q s u v x) * u x + cos (prueferAngle q s u v x) * (s * v x) := by
  obtain ⟨ρ, hρ, hu, hv⟩ := exists_polar_prueferAngle h hq h0 h1 hs x
  have e : sin (prueferAngle q s u v x) * u x + cos (prueferAngle q s u v x) * (s * v x) = ρ := by
    rw [hv]
    conv_lhs => arg 1; rw [hu]
    linear_combination ρ * sin_sq_add_cos_sq (prueferAngle q s u v x)
  rwa [e]

/-- **The equation of the angle**: `θ' = cos² θ / s - s q sin² θ`. -/
theorem rate_eq_cos_sin (h : IsSecondOrderSolution q u v) (hq : Continuous q) (h0 : u 0 = 0)
    (h1 : v 0 = 1) (hs : 0 < s) (x : ℝ) :
    prueferRate q s u v x = s⁻¹ * cos (prueferAngle q s u v x) ^ 2
      + -(s * q x) * sin (prueferAngle q s u v x) ^ 2 := by
  obtain ⟨ρ, hρ, hu, hv⟩ := exists_polar_prueferAngle h hq h0 h1 hs x
  have hv' : v x = ρ * cos (prueferAngle q s u v x) / s := by
    rw [← hv, mul_div_cancel_left₀ _ hs.ne']
  have hd : u x ^ 2 + s ^ 2 * v x ^ 2 = ρ ^ 2 := by
    rw [← mul_pow, hv]
    conv_lhs => arg 1; rw [hu]
    linear_combination ρ ^ 2 * sin_sq_add_cos_sq (prueferAngle q s u v x)
  rw [prueferRate, hd, hv']
  conv_lhs => arg 1; arg 2; arg 2; rw [hu]
  field_simp
  ring

/-- **Comparison**: for `θ' = α cos² θ + β sin² θ` with an ordered start, a larger `β` keeps
the angle larger. -/
theorem le_of_angle_equations {f₁ f₂ β₁ β₂ : ℝ → ℝ} {α b c : ℝ}
    (h₁ : ∀ x, HasDerivAt f₁ (α * cos (f₁ x) ^ 2 + β₁ x * sin (f₁ x) ^ 2) x)
    (h₂ : ∀ x, HasDerivAt f₂ (α * cos (f₂ x) ^ 2 + β₂ x * sin (f₂ x) ^ 2) x)
    (hβ₁ : Continuous β₁) (hle : ∀ x ∈ Ioo b c, β₁ x ≤ β₂ x) (h0 : f₁ b ≤ f₂ b) :
    ∀ x ∈ Icc b c, f₁ x ≤ f₂ x := by
  have hc₁ : Continuous f₁ := continuous_iff_continuousAt.2 fun x => (h₁ x).continuousAt
  have hc₂ : Continuous f₂ := continuous_iff_continuousAt.2 fun x => (h₂ x).continuousAt
  set w : ℝ → ℝ := fun x => f₂ x - f₁ x with hw
  set d : ℝ → ℝ := fun x => (β₁ x - α) * sin (f₂ x + f₁ x) * sinc (w x) with hd
  have hdc : Continuous d :=
    ((hβ₁.sub continuous_const).mul (continuous_sin.comp (hc₂.add hc₁))).mul
      (continuous_sinc.comp (hc₂.sub hc₁))
  set D : ℝ → ℝ := fun x => ∫ t in b..x, d t
  have hD : ∀ x, HasDerivAt D (d x) x := fun x => (hdc.integral_hasStrictDerivAt b x).hasDerivAt
  set z : ℝ → ℝ := fun x => w x * exp (-D x)
  have key : ∀ x, HasDerivAt z ((β₂ x - β₁ x) * sin (f₂ x) ^ 2 * exp (-D x)) x := by
    intro x
    refine (((h₂ x).sub (h₁ x)).mul (hD x).neg.exp).congr_deriv ?_
    have hsinc : w x * sinc (w x) = sin (w x) := by
      by_cases h : w x = 0
      · simp [h]
      · rw [sinc_of_ne_zero h, mul_div_cancel₀ _ h]
    have hsq : sin (f₂ x) ^ 2 - sin (f₁ x) ^ 2 = sin (f₂ x + f₁ x) * sin (f₂ x - f₁ x) := by
      rw [sin_add, sin_sub]
      linear_combination sin (f₁ x) ^ 2 * sin_sq_add_cos_sq (f₂ x)
        - sin (f₂ x) ^ 2 * sin_sq_add_cos_sq (f₁ x)
    have hdw : d x * w x = (β₁ x - α) * (sin (f₂ x) ^ 2 - sin (f₁ x) ^ 2) := by
      rw [hsq, show f₂ x - f₁ x = w x from rfl, ← hsinc]
      simp only [hd]
      ring
    simp only [Pi.sub_apply, Pi.neg_apply]
    rw [cos_sq' (f₁ x), cos_sq' (f₂ x), show f₂ x - f₁ x = w x from rfl]
    linear_combination -exp (-D x) * hdw
  have mono : MonotoneOn z (Icc b c) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b c)
      (fun x _ => (key x).continuousAt.continuousWithinAt)
      (fun x _ => (key x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 (hle x hx)) (sq_nonneg _)) (exp_pos _).le
  intro x hx
  have h := mono ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
  have zb : 0 ≤ z b := mul_nonneg (sub_nonneg.2 h0) (exp_pos _).le
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left (zb.trans h) (exp_pos _))

/-- An angle whose sine tends to zero and that stays within a quarter turn tends to zero. -/
theorem tendsto_zero_of_tendsto_sin {X : Type*} {l : Filter X} {f : X → ℝ}
    (h : ∀ᶠ x in l, |f x| ≤ π / 2) (hs : Filter.Tendsto (fun x => sin (f x)) l (nhds 0)) :
    Filter.Tendsto f l (nhds 0) := by
  have harc := (continuous_arcsin.tendsto 0).comp hs
  rw [arcsin_zero] at harc
  refine harc.congr' (h.mono fun x hx => ?_)
  exact arcsin_sin (abs_le.1 hx).1 (abs_le.1 hx).2

/-- **A derivative from the sine of the difference**: if `f` is continuous at `x`,
`sin (f y - f x) = (y - x) G y` near `x` and `G` is continuous at `x`, then `f' x = G x`. -/
theorem hasDerivAt_of_sin_sub_eq {f G : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x)
    (hG : ContinuousAt G x) (h : ∀ᶠ y in nhds x, sin (f y - f x) = (y - x) * G y) :
    HasDerivAt f (G x) x := by
  have hF : HasDerivAt (fun y => (y - x) * G y) (G x) x := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hG.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x)
    rw [slope_def_field, sub_self, zero_mul, sub_zero,
      mul_div_cancel_left₀ _ (sub_ne_zero.2 hy)]
  have harc : HasDerivAt (fun y => arcsin ((y - x) * G y)) (G x) x := by
    have h1 : HasDerivAt arcsin 1 ((x - x) * G x) := by
      rw [sub_self, zero_mul]
      simpa using hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    exact (h1.comp x hF).congr_deriv (one_mul _)
  refine (harc.const_add (f x)).congr_of_eventuallyEq ?_
  have near : ∀ᶠ y in nhds x, f y - f x ∈ Ioo (-(π / 2)) (π / 2) := by
    refine (hf.sub (continuousAt_const (y := f x))).eventually_mem (Ioo_mem_nhds ?_ ?_) <;>
      simp [pi_pos]
  filter_upwards [near, h] with y hy e
  rw [← e, arcsin_sin hy.1.le hy.2.le, add_sub_cancel]

/-! ### Counting the zeros -/

/-- A rate `α cos² θ + β sin² θ` with `α > 0` is positive where `sin θ = 0`. -/
theorem pos_of_sin_eq_zero {x α β : ℝ} (hα : 0 < α) (h : sin x = 0) :
    0 < α * cos x ^ 2 + β * sin x ^ 2 := by
  simpa [cos_sq', h] using hα

/-- `⌊θ/π⌋ π ≤ θ` for `θ ≥ 0`. -/
theorem natFloor_div_pi_mul_le {θ : ℝ} (hθ : 0 ≤ θ) : (⌊θ / π⌋₊ : ℝ) * π ≤ θ :=
  (le_div_iff₀ pi_pos).1 (Nat.floor_le (div_nonneg hθ pi_pos.le))

/-- `θ < (⌊θ/π⌋ + 1) π`. -/
theorem lt_natFloor_div_pi_add_one_mul (θ : ℝ) : θ < (⌊θ / π⌋₊ + 1) * π :=
  (div_lt_iff₀ pi_pos).1 (Nat.lt_floor_add_one _)

variable {f f' : ℝ → ℝ} {a : ℝ}

/-- An angle that increases whenever it is a multiple of `π` never returns below that
multiple. -/
theorem lt_of_sin_eq_zero (hf : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Icc 0 a, sin (f x) = 0 → 0 < f' x) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ a) (h : sin (f x) = 0) : f x < f y := by
  by_contra hle
  rw [not_lt] at hle
  have hc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hd := hpos x ⟨hx, hxy.le.trans hy⟩ h
  have hright : ∀ᶠ t in nhdsWithin x (Ioi x), f x < f t := by
    have h1 := ((hasDerivAt_iff_tendsto_slope.1 (hf x)).mono_left
      (nhdsWithin_mono x (show Ioi x ⊆ {x}ᶜ from fun t ht => ne_of_gt ht))).eventually_const_lt hd
    filter_upwards [h1, self_mem_nhdsWithin] with t ht (hxt : x < t)
    rw [slope_def_field] at ht
    have := (div_pos_iff_of_pos_right (sub_pos.2 hxt)).1 ht
    linarith
  obtain ⟨p, hfp, hp⟩ := (hright.and (Ioo_mem_nhdsGT hxy)).exists
  set S := Icc p y ∩ {t | f t ≤ f x} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le hc continuous_const)
  have hSne : S.Nonempty := ⟨y, ⟨hp.2.le, le_rfl⟩, hle⟩
  have hSb : BddBelow S := ⟨p, fun t ht => ht.1.1⟩
  obtain ⟨⟨hpt, hty⟩, hft⟩ := hSc.csInf_mem hSne hSb
  set t := sInf S
  have hpt' : p < t := lt_of_le_of_ne hpt fun e => not_le.2 hfp (e ▸ hft)
  have before : ∀ r ∈ Ico p t, f x < f r := fun r hr => by
    by_contra hr'
    rw [not_lt] at hr'
    exact not_le.2 hr.2 (csInf_le hSb ⟨⟨hr.1, hr.2.le.trans hty⟩, hr'⟩)
  have hval : f t = f x := by
    refine le_antisymm hft ?_
    have : t ∈ closure (Ico p t) := by
      rw [closure_Ico hpt'.ne]
      exact ⟨hpt'.le, le_rfl⟩
    exact le_on_closure (fun r hr => (before r hr).le) continuousOn_const hc.continuousOn this
  have hd' := hpos t ⟨hx.trans (hp.1.le.trans hpt), hty.trans hy⟩ (by rw [hval, h])
  have hleft : f' t ≤ 0 := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 (hf t)).mono_left
      (nhdsWithin_mono t (show Iio t ⊆ {t}ᶜ from fun r hr => ne_of_lt hr))
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT hpt'] with r hr
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (by linarith [before r ⟨hr.1.le, hr.2⟩])
      (sub_nonpos.2 hr.2.le)
  exact not_le.2 hd' hleft

/-- **The number of zeros** of `sin f` in `(0, a]` is the integer part of `f a / π`. -/
theorem ncard_sin_eq_zero (hf : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Icc 0 a, sin (f x) = 0 → 0 < f' x) (h0 : f 0 = 0) (ha : 0 < a) :
    0 < f a ∧ {x | x ∈ Ioc 0 a ∧ sin (f x) = 0}.Finite
      ∧ {x | x ∈ Ioc 0 a ∧ sin (f x) = 0}.ncard = ⌊f a / π⌋₊ := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hs0 : sin (f 0) = 0 := by rw [h0, sin_zero]
  have hfpos : ∀ x ∈ Ioc 0 a, 0 < f x := fun x hx => by
    have := lt_of_sin_eq_zero hf hpos le_rfl hx.1 hx.2 hs0
    rwa [h0] at this
  have hfa := hfpos a ⟨ha, le_rfl⟩
  refine ⟨hfa, ?_⟩
  set Z := {x | x ∈ Ioc 0 a ∧ sin (f x) = 0}
  have hlev : ∀ x ∈ Z, ∃ j : ℕ, (j : ℝ) * π = f x := fun x hx => by
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hx.2
    have h1 : (0 : ℝ) < n := pos_of_mul_pos_left (hn ▸ hfpos x hx.1) pi_pos.le
    have h2 : 0 ≤ n := by exact_mod_cast h1.le
    lift n to ℕ using h2
    exact ⟨n, by simpa using hn⟩
  have hfloor : ∀ x ∈ Z, (⌊f x / π⌋₊ : ℝ) * π = f x := fun x hx => by
    obtain ⟨j, hj⟩ := hlev x hx
    rw [← hj, mul_div_cancel_right₀ _ pi_pos.ne', Nat.floor_natCast]
  have hmaps : MapsTo (fun x => ⌊f x / π⌋₊) Z (Ioc 0 ⌊f a / π⌋₊) := by
    intro x hx
    have hfx := hfpos x hx.1
    refine ⟨?_, ?_⟩
    · have h1 := hfloor x hx
      rw [← h1] at hfx
      exact_mod_cast pos_of_mul_pos_left hfx pi_pos.le
    · refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ pi_pos.le)
      rcases hx.1.2.eq_or_lt with h | h
      · rw [h]
      · exact (lt_of_sin_eq_zero hf hpos hx.1.1.le h le_rfl hx.2).le
  have hinj : InjOn (fun x => ⌊f x / π⌋₊) Z := by
    intro x hx y hy e
    have hxy : f x = f y := by rw [← hfloor x hx, ← hfloor y hy]; simp only [e]
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (lt_of_sin_eq_zero hf hpos hx.1.1.le h hy.1.2 hx.2).ne
    · exact h
    · exact absurd hxy.symm (lt_of_sin_eq_zero hf hpos hy.1.1.le h hx.1.2 hy.2).ne
  have hsurj : SurjOn (fun x => ⌊f x / π⌋₊) Z (Ioc 0 ⌊f a / π⌋₊) := by
    intro j hj
    have h1 : (j : ℝ) * π ≤ f a := by
      have h2 : (j : ℝ) ≤ f a / π :=
        (Nat.cast_le.2 hj.2).trans (Nat.floor_le (div_nonneg hfa.le pi_pos.le))
      exact (le_div_iff₀ pi_pos).1 h2
    have h2 : (0 : ℝ) < j * π := mul_pos (Nat.cast_pos.2 hj.1) pi_pos
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc ha.le hc.continuousOn
      ⟨by rw [h0]; exact h2.le, h1⟩
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun e => by
      rw [← e, h0] at hfx
      exact h2.ne hfx
    refine ⟨x, ⟨⟨hx0, hx.2⟩, by rw [hfx, sin_nat_mul_pi]⟩, ?_⟩
    simp only [hfx, mul_div_cancel_right₀ _ pi_pos.ne', Nat.floor_natCast]
  have hb : BijOn (fun x => ⌊f x / π⌋₊) Z (Ioc 0 ⌊f a / π⌋₊) := ⟨hmaps, hinj, hsurj⟩
  refine ⟨Finite.of_injOn hmaps hinj (finite_Ioc _ _), ?_⟩
  rw [hb.ncard_eq, ← Finset.coe_Ioc, ncard_coe_finset, Nat.card_Ioc, Nat.sub_zero]

end PhysicsMath.Mathematics
