module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PhysicsMath.Mathematics.PlaneDerivatives
public import PhysicsMath.Mathematics.PositivePartRpow

/-!
# A gas in a porous medium: Barenblatt's solution

The density of a gas in a porous medium obeys, in suitable units, `∂_t u = ∂_x² (u^m)` with
`m > 1`. From a point source it spreads as
`u = t^{-α} (C - k x² t^{-2α})₊^{1/(m-1)}`, `α = 1/(m+1)`, `k = (m-1)/(2m(m+1))`. Its mass is
constant, and unlike a solution of the heat equation it vanishes outside an interval: it has a
sharp front at `|x| = √(C/k) t^α`. It solves the equation where it is positive, and as a weak
solution across the front.

## Physical assumptions
The equation `∂_t u = ∂_x² (u^m)` is the input, not a postulate. It follows from the
conservation of mass `∂_t (φ ρ) + ∂_x (ρ v) = 0` with the porosity `φ`, the law of Darcy
`v = -(κ/μ) ∂_x p` and an equation of state `p ∝ ρ^γ`, with `m = γ + 1` after a rescaling; one
space dimension.

## Main definitions
- `barenblatt`, `IsWeakPorousSolution`

## Main results
- `barenblatt_eq`: the equation holds where the solution is positive
- `isWeakPorousSolution_barenblatt`: and as a weak solution everywhere
- `integral_barenblatt`, `integral_barenblatt_pos`: the mass is constant
- `barenblatt_pos_iff`: the front

## Not covered
Uniqueness, other initial data, more than one space dimension. That the solution tends to a point
source as `t → 0` is not proved either.

## References
- R. E. Pattle, *Diffusion from an instantaneous point source with a concentration-dependent
  coefficient*, Q. J. Mech. Appl. Math. **12**, 407 (1959)
-/

@[expose] public section

open MeasureTheory Set Real Filter intervalIntegral PhysicsMath.Mathematics
open scoped Topology ContDiff

namespace PhysicsMath.FluidDynamics.PorousMedia

/-- The constant `k = (m-1)/(2m(m+1))`. -/
noncomputable def barenblattK (m : ℝ) : ℝ := (m - 1) / (2 * m * (m + 1))

/-- The profile `(C - k ξ²)₊^{1/(m-1)}`. -/
noncomputable def barenblattProfile (m C ξ : ℝ) : ℝ :=
  max (C - barenblattK m * ξ ^ 2) 0 ^ (m - 1)⁻¹

/-- **Barenblatt's solution** `t^{-α} (C - k x² t^{-2α})₊^{1/(m-1)}`, `α = 1/(m+1)`. -/
noncomputable def barenblatt (m C t x : ℝ) : ℝ :=
  t ^ (-(m + 1)⁻¹) * barenblattProfile m C (t ^ (-(m + 1)⁻¹) * x)

/-- A **weak solution** of `∂_t u = ∂_x² (u^m)` for `t > 0`: `u` and `u^m` are locally
integrable, and the equation holds after multiplication with any twice continuously
differentiable function of compact support in `t > 0` and integration by parts. -/
structure IsWeakPorousSolution (m : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  locallyIntegrable : LocallyIntegrableOn (Function.uncurry u) (Ioi 0 ×ˢ univ)
  locallyIntegrable_rpow :
    LocallyIntegrableOn (fun p : ℝ × ℝ => u p.1 p.2 ^ m) (Ioi 0 ×ˢ univ)
  weak : ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ 2 (Function.uncurry φ) →
    HasCompactSupport (Function.uncurry φ) →
    tsupport (Function.uncurry φ) ⊆ Ioi 0 ×ˢ univ →
    ∫ t, ∫ x, (u t x * deriv (fun s => φ s x) t + u t x ^ m * deriv (deriv (φ t)) x) = 0

variable {m C t x : ℝ}

theorem barenblattK_pos (hm : 1 < m) : 0 < barenblattK m :=
  div_pos (sub_pos.2 hm) (mul_pos (mul_pos two_pos (one_pos.trans hm)) (by linarith))

theorem barenblattProfile_nonneg (m C ξ : ℝ) : 0 ≤ barenblattProfile m C ξ :=
  rpow_nonneg (le_max_right _ _) _

theorem continuous_barenblattProfile (hm : 1 < m) : Continuous (barenblattProfile m C) :=
  ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).max
    continuous_const).rpow_const fun _ => Or.inr (inv_nonneg.2 (sub_pos.2 hm).le)

theorem barenblattProfile_pos_iff (hm : 1 < m) (ξ : ℝ) :
    0 < barenblattProfile m C ξ ↔ barenblattK m * ξ ^ 2 < C := by
  have e : (m - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.2 hm).ne'
  constructor
  · intro h
    by_contra hc
    rw [barenblattProfile, max_eq_right (sub_nonpos.2 (not_lt.1 hc)), zero_rpow e] at h
    exact lt_irrefl _ h
  · intro h
    exact rpow_pos_of_pos (lt_max_of_lt_left (sub_pos.2 h)) _

/-- **The front**: the gas has reached exactly the points with `|x| < √(C/k) t^{1/(m+1)}`. -/
theorem barenblatt_pos_iff (hm : 1 < m) (ht : 0 < t) (x : ℝ) :
    0 < barenblatt m C t x ↔ |x| < √(C / barenblattK m) * t ^ (m + 1)⁻¹ := by
  have k0 := barenblattK_pos hm
  have ha : 0 < t ^ (-(m + 1)⁻¹) := rpow_pos_of_pos ht _
  rw [barenblatt, mul_pos_iff_of_pos_left ha, barenblattProfile_pos_iff hm, rpow_neg ht.le]
  set b := t ^ (m + 1)⁻¹ with hb
  have b0 : 0 < b := rpow_pos_of_pos ht _
  have e : √(C / barenblattK m) * b = √(C / barenblattK m * b ^ 2) := by
    rw [sqrt_mul' _ (sq_nonneg b), sqrt_sq b0.le]
  rw [e, lt_sqrt (abs_nonneg x), sq_abs, mul_pow, inv_pow, div_mul_eq_mul_div,
    lt_div_iff₀ k0, inv_mul_eq_div, mul_div_assoc', div_lt_iff₀ (pow_pos b0 2), mul_comm]

/-! ### The flux -/

private theorem barenblatt_rpow (ht : 0 < t) (x : ℝ) :
    barenblatt m C t x ^ m = (t ^ (-(m + 1)⁻¹)) ^ m
      * max (C - barenblattK m * (t ^ (-(m + 1)⁻¹) * x) ^ 2) 0 ^ ((m - 1)⁻¹ * m) := by
  rw [barenblatt, barenblattProfile, mul_rpow (rpow_nonneg ht.le _)
    (rpow_nonneg (le_max_right _ _) _), ← rpow_mul (le_max_right _ _)]

/-- **The flux** of the solution, everywhere, also at the front:
`∂_x (u^m) = -x u/((m+1) t)`. -/
theorem hasDerivAt_barenblatt_rpow (hm : 1 < m) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => barenblatt m C t y ^ m)
      (-((m + 1)⁻¹ / t) * (x * barenblatt m C t x)) x := by
  have m1 : m - 1 ≠ 0 := (sub_pos.2 hm).ne'
  have m0 : m ≠ 0 := (one_pos.trans hm).ne'
  have m2 : m + 1 ≠ 0 := by positivity
  set a := t ^ (-(m + 1)⁻¹) with ha
  have a0 : 0 < a := rpow_pos_of_pos ht _
  have hp : 1 < (m - 1)⁻¹ * m := by
    rw [inv_mul_eq_div, one_lt_div (sub_pos.2 hm)]
    linarith
  have inner : HasDerivAt (fun y => C - barenblattK m * (a * y) ^ 2)
      (-(barenblattK m * (2 * (a * x) * a))) x := by
    have := ((((hasDerivAt_id' x).const_mul a).fun_pow 2).const_mul (barenblattK m)).const_sub C
    refine this.congr_deriv ?_
    push_cast
    ring
  have hd := ((hasDerivAt_max_zero_rpow hp _).comp x inner).const_mul (a ^ m)
  have e : (fun y => barenblatt m C t y ^ m)
      = fun y => a ^ m * max (C - barenblattK m * (a * y) ^ 2) 0 ^ ((m - 1)⁻¹ * m) :=
    funext fun y => barenblatt_rpow ht y
  rw [e]
  refine hd.congr_deriv ?_
  have ex : (m - 1)⁻¹ * m - 1 = (m - 1)⁻¹ := by
    field_simp
    ring
  -- `a^(m+1) = 1/t`
  have am : a ^ m * a * a = a / t := by
    have h1 : a ^ m * a = t⁻¹ := by
      rw [← rpow_add_one a0.ne', ha, ← rpow_mul ht.le, neg_mul, inv_mul_cancel₀ m2,
        rpow_neg_one]
    rw [h1, inv_mul_eq_div]
  rw [ex, barenblatt, barenblattProfile, ← ha]
  have coef : (m - 1)⁻¹ * m * (barenblattK m * 2) = (m + 1)⁻¹ := by
    rw [barenblattK]
    field_simp
  linear_combination (-(max (C - barenblattK m * (a * x) ^ 2) 0 ^ (m - 1)⁻¹
      * x * (m - 1)⁻¹ * m * barenblattK m * 2)) * am
    - (x * max (C - barenblattK m * (a * x) ^ 2) 0 ^ (m - 1)⁻¹ * a / t) * coef

/-- **The equation holds where the solution is positive**, `∂_t u = ∂_x² (u^m)`. -/
theorem barenblatt_eq (hm : 1 < m) (ht : 0 < t)
    (hx : barenblattK m * (t ^ (-(m + 1)⁻¹) * x) ^ 2 < C) :
    deriv (fun s => barenblatt m C s x) t = deriv (deriv fun y => barenblatt m C t y ^ m) x := by
  set α := (m + 1)⁻¹ with hα
  set k := barenblattK m with hk
  set q := (m - 1)⁻¹ with hq
  have pos : ∀ {ξ : ℝ}, k * ξ ^ 2 < C →
      HasDerivAt (barenblattProfile m C) (-(2 * k * ξ) * q * (C - k * ξ ^ 2) ^ (q - 1)) ξ := by
    intro ξ h
    have inner : HasDerivAt (fun ξ => C - k * ξ ^ 2) (-(2 * k * ξ)) ξ := by
      refine (((hasDerivAt_id' ξ).fun_pow 2).const_mul k |>.const_sub C).congr_deriv ?_
      push_cast
      ring
    refine (inner.rpow_const (p := q) (Or.inl (sub_pos.2 h).ne')).congr_of_eventuallyEq ?_
    have c : Continuous fun ξ : ℝ => C - k * ξ ^ 2 := by fun_prop
    filter_upwards [(isOpen_lt continuous_const c).mem_nhds (sub_pos.2 h)] with η hη
    rw [barenblattProfile, ← hk, max_eq_left (le_of_lt hη), ← hq]
  set F' := -(2 * k * (t ^ (-α) * x)) * q * (C - k * (t ^ (-α) * x) ^ 2) ^ (q - 1) with hF'
  have dF := pos hx
  rw [← hF'] at dF
  -- the derivative in time
  have dt : HasDerivAt (fun s => barenblatt m C s x)
      (-(α / t) * (barenblatt m C t x + t ^ (-α) * (t ^ (-α) * x) * F')) t := by
    have da : HasDerivAt (fun s => s ^ (-α)) (-α * (t ^ (-α) / t)) t := by
      refine (hasDerivAt_rpow_const (Or.inl ht.ne')).congr_deriv ?_
      rw [rpow_sub_one ht.ne']
    refine (da.mul (dF.comp t (da.mul_const x))).congr_deriv ?_
    rw [barenblatt, ← hα]
    simp only [Function.comp_apply]
    ring
  -- the derivative of the flux
  have dx : HasDerivAt (fun y => barenblatt m C t y)
      (t ^ (-α) * (F' * t ^ (-α))) x := by
    have inner : HasDerivAt (fun y => t ^ (-α) * y) (t ^ (-α)) x := by
      simpa using (hasDerivAt_id' x).const_mul (t ^ (-α))
    exact (dF.comp x inner).const_mul (t ^ (-α))
  have flux : deriv (fun y => barenblatt m C t y ^ m)
      = fun y => -(α / t) * (y * barenblatt m C t y) :=
    funext fun y => (hasDerivAt_barenblatt_rpow hm ht y).deriv
  have dxx := ((hasDerivAt_id' x).mul dx).const_mul (-(α / t))
  rw [dt.deriv, flux, show deriv (fun y => -(α / t) * (y * barenblatt m C t y)) x = _
    from dxx.deriv]
  ring

/-! ### The weak solution and the mass -/

private theorem barenblattProfile_eq_zero (hm : 1 < m) {ξ : ℝ}
    (hξ : ξ ∉ Ioc (-√(C / barenblattK m)) (√(C / barenblattK m))) :
    barenblattProfile m C ξ = 0 := by
  have k0 := barenblattK_pos hm
  refine le_antisymm (not_lt.1 fun h => hξ ?_) (barenblattProfile_nonneg _ _ _)
  rw [barenblattProfile_pos_iff hm, mul_comm, ← lt_div_iff₀ k0] at h
  have := (lt_sqrt (abs_nonneg ξ)).2 (by rwa [sq_abs])
  exact ⟨(abs_lt.1 this).1, (abs_lt.1 this).2.le⟩

/-- An integral with the factor `F` is an integral over the support of `F`. -/
private theorem integral_profile_mul (hm : 1 < m) (g : ℝ → ℝ) :
    ∫ ξ, barenblattProfile m C ξ * g ξ
      = ∫ ξ in (-√(C / barenblattK m))..√(C / barenblattK m),
          barenblattProfile m C ξ * g ξ := by
  rw [intervalIntegral.integral_of_le (neg_le_self (sqrt_nonneg _))]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_).symm
  rw [barenblattProfile_eq_zero hm hξ, zero_mul]

/-- The substitution `x = t^α ξ`. -/
private theorem integral_barenblatt_mul (ht : 0 < t) (g : ℝ → ℝ) :
    ∫ x, barenblatt m C t x * g x
      = ∫ ξ, barenblattProfile m C ξ * g (t ^ (m + 1)⁻¹ * ξ) := by
  set b := t ^ (m + 1)⁻¹ with hb
  have b0 : 0 < b := rpow_pos_of_pos ht _
  have e : (fun x => barenblatt m C t x * g x)
      = fun x => b⁻¹ * (barenblattProfile m C (b⁻¹ * x) * g (b * (b⁻¹ * x))) := by
    funext y
    rw [barenblatt, rpow_neg ht.le, ← hb, mul_inv_cancel_left₀ b0.ne', mul_assoc]
  rw [e, MeasureTheory.integral_const_mul,
    Measure.integral_comp_mul_left (fun ξ => barenblattProfile m C ξ * g (b * ξ)) b⁻¹,
    inv_inv, abs_of_pos b0, smul_eq_mul, inv_mul_cancel_left₀ b0.ne']

/-- **The mass is constant**: it is the integral of the profile at all times. -/
theorem integral_barenblatt (ht : 0 < t) :
    ∫ x, barenblatt m C t x = ∫ ξ, barenblattProfile m C ξ := by
  simpa using integral_barenblatt_mul (m := m) (C := C) ht fun _ => 1

theorem integral_barenblatt_pos (hm : 1 < m) (hC : 0 < C) (ht : 0 < t) :
    0 < ∫ x, barenblatt m C t x := by
  have R0 : 0 < √(C / barenblattK m) := sqrt_pos.2 (div_pos hC (barenblattK_pos hm))
  have e := integral_profile_mul (C := C) hm fun _ => 1
  simp only [mul_one] at e
  rw [integral_barenblatt ht, e]
  refine integral_pos (neg_lt_self R0) (continuous_barenblattProfile hm).continuousOn
    (fun _ _ => barenblattProfile_nonneg _ _ _) ⟨0, ⟨(neg_neg_of_pos R0).le, R0.le⟩, ?_⟩
  rw [barenblattProfile_pos_iff hm]
  simpa using hC

/-- A test function and its derivatives vanish for small and for large times. -/
private theorem exists_time_support {φ : ℝ → ℝ → ℝ}
    (hc : HasCompactSupport (Function.uncurry φ))
    (hs : tsupport (Function.uncurry φ) ⊆ Ioi 0 ×ˢ univ) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ t ∉ Icc a b, ∀ x, (t, x) ∉ tsupport (Function.uncurry φ) := by
  set K := Prod.fst '' tsupport (Function.uncurry φ) with hK
  have Kc : IsCompact K := hc.isCompact.image continuous_fst
  have Kpos : ∀ t ∈ K, 0 < t := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hs hp).1
  have out : ∀ t ∉ K, ∀ x, (t, x) ∉ tsupport (Function.uncurry φ) := fun t ht x h =>
    ht ⟨(t, x), h, rfl⟩
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, 1, one_pos, le_rfl, fun t _ => out t (by simp [h])⟩
  · obtain ⟨a, ha, hmin⟩ := Kc.exists_isLeast h
    obtain ⟨b, hb, hmax⟩ := Kc.exists_isGreatest h
    exact ⟨a, b, Kpos a ha, hmin hb, fun t ht => out t fun hk => ht ⟨hmin hk, hmax hk⟩⟩

/-! #### Test functions in the co-moving variable `ξ = x t^{-α}` -/

/-- `∫ u φ dx` after the substitution `x = t^α ξ`. -/
private noncomputable def testMass (m C : ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ in (-√(C / barenblattK m))..√(C / barenblattK m),
    barenblattProfile m C ξ * φ t (t ^ (m + 1)⁻¹ * ξ)

/-- The integrand of the derivative of `testMass`. -/
private noncomputable def testRate (m C : ℝ) (φ : ℝ → ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  barenblattProfile m C ξ * (fderiv ℝ (Function.uncurry φ) (t, t ^ (m + 1)⁻¹ * ξ) (1, 0)
    + (m + 1)⁻¹ * t ^ ((m + 1)⁻¹ - 1) * ξ
      * fderiv ℝ (Function.uncurry φ) (t, t ^ (m + 1)⁻¹ * ξ) (0, 1))

variable {φ : ℝ → ℝ → ℝ} {a b : ℝ}

/-- Outside the times `[a, b]` the test function and its derivatives vanish. -/
private theorem test_eq_zero (hout : ∀ t ∉ Icc a b, ∀ x, (t, x) ∉ tsupport (Function.uncurry φ))
    {t : ℝ} (ht : t ∉ Icc a b) (x : ℝ) :
    φ t x = 0 ∧ fderiv ℝ (Function.uncurry φ) (t, x) = 0 :=
  ⟨(image_eq_zero_of_notMem_tsupport (hout t ht x) : Function.uncurry φ (t, x) = 0),
    fderiv_of_notMem_tsupport ℝ (hout t ht x)⟩

private theorem hasDerivAt_test_time (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (t x : ℝ) :
    HasDerivAt (fun s => φ s x) (fderiv ℝ (Function.uncurry φ) (t, x) (1, 0)) t :=
  (hφ.differentiable two_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t (f := fun s => (s, x))
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private theorem hasDerivAt_test_space (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (t x : ℝ) :
    HasDerivAt (φ t) (fderiv ℝ (Function.uncurry φ) (t, x) (0, 1)) x :=
  (hφ.differentiable two_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x (f := fun y => (t, y))
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))

private theorem continuous_testRate (hm : 1 < m) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (a0 : 0 < a) (hout : ∀ t ∉ Icc a b, ∀ x, (t, x) ∉ tsupport (Function.uncurry φ)) :
    Continuous (Function.uncurry (testRate m C φ)) := by
  set α := (m + 1)⁻¹ with hα
  have α0 : 0 ≤ α := inv_nonneg.2 (by linarith)
  have cΦ' : Continuous (fderiv ℝ (Function.uncurry φ)) := hφ.continuous_fderiv two_ne_zero
  have ca : Continuous fun t : ℝ => t ^ α := continuous_id.rpow_const fun _ => Or.inr α0
  have path : Continuous fun p : ℝ × ℝ => (p.1, p.1 ^ α * p.2) :=
    continuous_fst.prodMk ((ca.comp continuous_fst).mul continuous_snd)
  refine ((continuous_barenblattProfile hm).comp continuous_snd).mul
    (((cΦ'.clm_apply continuous_const).comp path).add ?_)
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases lt_or_ge p.1 a with h | h
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with q hq
    rw [← hα, (test_eq_zero hout (fun h => (not_le.2 hq) h.1) _).2, _root_.zero_apply,
      mul_zero]
  · have p0 : p.1 ≠ 0 := (a0.trans_le h).ne'
    have c1 : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ (α - 1)) p :=
      continuousAt_fst.rpow_const (Or.inl p0)
    exact ((continuousAt_const.mul c1).mul continuousAt_snd).mul
      ((cΦ'.clm_apply continuous_const).comp path).continuousAt

private theorem hasDerivAt_testMass (hm : 1 < m) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (a0 : 0 < a) (hout : ∀ t ∉ Icc a b, ∀ x, (t, x) ∉ tsupport (Function.uncurry φ)) (t : ℝ) :
    HasDerivAt (testMass m C φ)
      (∫ ξ in (-√(C / barenblattK m))..√(C / barenblattK m), testRate m C φ t ξ) t := by
  have cF := continuous_barenblattProfile (C := C) hm
  refine hasDerivAt_intervalIntegral_of_continuous
    (F := fun t ξ => barenblattProfile m C ξ * φ t (t ^ (m + 1)⁻¹ * ξ)) (F' := testRate m C φ)
    (fun s => cF.mul (hφ.continuous.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))))
    (continuous_testRate hm hφ a0 hout) (fun s ξ => ?_) t
  refine HasDerivAt.const_mul (barenblattProfile m C ξ) ?_
  set α := (m + 1)⁻¹ with hα
  rcases lt_or_ge s a with h | h
  · have e : (fun r => φ r (r ^ α * ξ)) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with r hr
      exact (test_eq_zero hout (fun h => (not_le.2 hr) h.1) _).1
    have z := (test_eq_zero hout (fun h' => (not_le.2 h) h'.1) (s ^ α * ξ)).2
    rw [z]
    simp only [_root_.zero_apply, mul_zero, add_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq e
  · have s0 : s ≠ 0 := (a0.trans_le h).ne'
    have inner : HasDerivAt (fun r => (r, r ^ α * ξ)) (1, α * s ^ (α - 1) * ξ) s :=
      (hasDerivAt_id' s).prodMk ((hasDerivAt_rpow_const (Or.inl s0)).mul_const ξ)
    refine ((hφ.differentiable two_ne_zero (s, s ^ α * ξ)).hasFDerivAt.comp_hasDerivAt s
      (f := fun r => (r, r ^ α * ξ)) inner).congr_deriv ?_
    have split : ((1 : ℝ), α * s ^ (α - 1) * ξ)
        = (1, 0) + (α * s ^ (α - 1) * ξ) • ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [split, map_add, map_smul, smul_eq_mul]

/-- At a time `t > 0` the integral over `x` in the weak equation is the derivative of
`testMass`: integration by parts with the flux. -/
private theorem integral_weak_slice (hm : 1 < m) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hc : HasCompactSupport (Function.uncurry φ)) {t : ℝ} (ht : 0 < t) :
    ∫ x, (barenblatt m C t x * deriv (fun s => φ s x) t
        + barenblatt m C t x ^ m * deriv (deriv (φ t)) x)
      = ∫ ξ in (-√(C / barenblattK m))..√(C / barenblattK m), testRate m C φ t ξ := by
  set α := (m + 1)⁻¹ with hα
  set Φt : ℝ → ℝ := fun x => fderiv ℝ (Function.uncurry φ) (t, x) (1, 0) with hΦt
  set Φx : ℝ → ℝ := fun x => fderiv ℝ (Function.uncurry φ) (t, x) (0, 1) with hΦx
  have cΦ' : Continuous (fderiv ℝ (Function.uncurry φ)) := hφ.continuous_fderiv two_ne_zero
  have cF := continuous_barenblattProfile (C := C) hm
  have t0 : 0 < t := ht
  have hφt : ContDiff ℝ 2 (φ t) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hφx : ContDiff ℝ 1 (deriv (φ t)) := hφt.deriv' (n := 1)
  have φc : HasCompactSupport (φ t) := by
    refine HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_snd) ?_
    intro x hx
    exact ⟨(t, x), subset_tsupport _ hx, rfl⟩
  set u := barenblatt m C t with hu
  have cu : Continuous u :=
    continuous_const.mul (cF.comp (continuous_const.mul continuous_id))
  have cum : Continuous fun x => u x ^ m :=
    cu.rpow_const fun _ => Or.inr (one_pos.trans hm).le
  have ct : Continuous fun x => Φt x :=
    (cΦ'.clm_apply continuous_const).comp (Continuous.prodMk_right t)
  have cx : Continuous (deriv (φ t)) := hφx.continuous
  have cxx : Continuous (deriv (deriv (φ t))) := hφx.continuous_deriv le_rfl
  have tc : HasCompactSupport fun x => Φt x := by
    refine HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_snd) ?_
    intro x hx
    refine ⟨(t, x), by_contra fun h => hx ?_, rfl⟩
    simp [hΦt, fderiv_of_notMem_tsupport ℝ h]
  have i1 : Integrable fun x => u x * Φt x :=
    (cu.mul ct).integrable_of_hasCompactSupport tc.mul_left
  have i2 : Integrable fun x => u x ^ m * deriv (deriv (φ t)) x :=
    (cum.mul cxx).integrable_of_hasCompactSupport φc.deriv.deriv.mul_left
  have i3 : Integrable fun x => u x * (x * deriv (φ t) x) :=
    (cu.mul (continuous_id.mul cx)).integrable_of_hasCompactSupport
      (φc.deriv.mul_left.mul_left)
  -- integration by parts with the flux
  have parts : ∫ x, u x ^ m * deriv (deriv (φ t)) x
      = α / t * ∫ x, u x * (x * deriv (φ t) x) := by
    have i4 : Integrable fun x => -(α / t) * (x * u x) * deriv (φ t) x :=
      ((continuous_const.mul (continuous_id.mul cu)).mul cx).integrable_of_hasCompactSupport
        φc.deriv.mul_left
    have h := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun x => u x ^ m) (u' := fun x => -(α / t) * (x * u x))
      (v := deriv (φ t)) (v' := deriv (deriv (φ t)))
      (fun x _ => hasDerivAt_barenblatt_rpow hm t0 x)
      (fun x _ => (hφx.differentiable one_ne_zero x).hasDerivAt) i2 i4
      ((cum.mul cx).integrable_of_hasCompactSupport φc.deriv.mul_left)
    rw [h, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have e1 : ∀ x, deriv (fun s => φ s x) t = Φt x := fun x => (hasDerivAt_test_time hφ t x).deriv
  have e2 : deriv (φ t) = fun x => Φx x := funext fun x => (hasDerivAt_test_space hφ t x).deriv
  simp only [e1]
  rw [MeasureTheory.integral_add i1 i2, parts, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add i1 (i3.const_mul _)]
  have e3 : (fun x => u x * Φt x + α / t * (u x * (x * deriv (φ t) x)))
      = fun x => u x * (Φt x + α / t * (x * Φx x)) := by
    funext x
    rw [e2]
    ring
  rw [e3, hu, integral_barenblatt_mul t0, integral_profile_mul hm]
  refine integral_congr fun ξ _ => ?_
  simp only [testRate, hΦt, hΦx, ← hα, rpow_sub_one t0.ne']
  ring

/-- **Barenblatt's solution is a weak solution** of the equation for `t > 0`, across its
front. -/
theorem isWeakPorousSolution_barenblatt (hm : 1 < m) :
    IsWeakPorousSolution m (barenblatt m C) := by
  have cont : ContinuousOn (Function.uncurry (barenblatt m C)) (Ioi 0 ×ˢ univ) := by
    have ca : ContinuousOn (fun p : ℝ × ℝ => p.1 ^ (-(m + 1)⁻¹)) (Ioi 0 ×ˢ univ) :=
      continuousOn_fst.rpow_const fun p hp => Or.inl (ne_of_gt hp.1)
    exact ca.mul ((continuous_barenblattProfile hm).comp_continuousOn (ca.mul continuousOn_snd))
  have meas : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  refine ⟨cont.locallyIntegrableOn meas,
    (cont.rpow_const fun _ _ => Or.inr (one_pos.trans hm).le).locallyIntegrableOn meas,
    fun φ hφ hc hs => ?_⟩
  obtain ⟨a, b, a0, ab, hout⟩ := exists_time_support hc hs
  set R := √(C / barenblattK m) with hR
  -- at every time the integral over `x` is the derivative of `testMass`
  have inner : ∀ t, ∫ x, (barenblatt m C t x * deriv (fun s => φ s x) t
      + barenblatt m C t x ^ m * deriv (deriv (φ t)) x) = ∫ ξ in (-R)..R, testRate m C φ t ξ := by
    intro t
    by_cases ht : t ∈ Icc a b
    · exact integral_weak_slice hm hφ hc (a0.trans_le ht.1)
    have z := test_eq_zero hout ht
    have e1 : ∀ x, deriv (fun s => φ s x) t = 0 := fun x => by
      rw [(hasDerivAt_test_time hφ t x).deriv, (z x).2, _root_.zero_apply]
    have e2 : φ t = fun _ => 0 := funext fun x => (z x).1
    have e3 : ∀ ξ, testRate m C φ t ξ = 0 := fun ξ => by
      simp only [testRate, (z _).2, _root_.zero_apply, mul_zero, add_zero]
    simp only [e1, e2, e3, deriv_const', mul_zero, add_zero, MeasureTheory.integral_zero,
      intervalIntegral.integral_zero]
  simp only [inner]
  -- integrate the derivative of `testMass` in time
  have G0 : ∀ t ∉ Icc a b, testMass m C φ t = 0 := fun t ht => by
    simp only [testMass, (test_eq_zero hout ht _).1, mul_zero, intervalIntegral.integral_zero]
  have G'0 : ∀ t ∉ Ioc (a / 2) (b + 1), (∫ ξ in (-R)..R, testRate m C φ t ξ) = 0 := by
    intro t ht
    have h : t ∉ Icc a b := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
    have e : ∀ ξ, testRate m C φ t ξ = 0 := fun ξ => by
      simp only [testRate, (test_eq_zero hout h _).2, _root_.zero_apply, mul_zero, add_zero]
    simp only [e, intervalIntegral.integral_zero]
  have cI : Continuous fun t => ∫ ξ in (-R)..R, testRate m C φ t ξ :=
    continuous_parametric_intervalIntegral_of_continuous' (continuous_testRate hm hφ a0 hout) _ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero G'0,
    ← intervalIntegral.integral_of_le (by linarith),
    integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_testMass hm hφ a0 hout t)
      (cI.intervalIntegrable _ _),
    G0 _ (fun h => by linarith [h.2]), G0 _ (fun h => by linarith [h.1]), sub_zero]

end PhysicsMath.FluidDynamics.PorousMedia
