module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.DerivativeBoundFromZero

/-!
# A homogeneous axion field in an expanding universe

With the scale factor `a ∝ t^p`, so `H = p/t`, a homogeneous scalar field of mass `m` at small
amplitude obeys `φ̈ + 3 H φ̇ + m² φ = 0`. For `u = t^{3p/2} φ` this is
`ü + (m² - (3p/2)(3p/2 - 1)/t²) u = 0`.

While `m t ≪ 1` the field stays where it started. What happens later is in `Dilution.lean`.

The axion is a **hypothetical** particle; none has been observed.

## Physical assumptions
A spatially homogeneous field in a universe with `a ∝ t^p`, `p > 0`, the **quadratic** potential
`m² φ²/2` with a mass that does not depend on the time (inputs), and no back-reaction of the field
on the expansion. The equation is that of a scalar field in the metric of
`Relativity/Cosmology/FLRW.lean`; it is taken as an input here.

## Main definitions
- `IsHomogeneousField p m φ φ'`
- `fieldEnergy m φ φ'`, `fieldPressure m φ φ'`

## Main results
- `IsHomogeneousField.rescaled`: the equation of `u`
- `dust_solution`, `isHomogeneousField_dust`: for `p = 2/3` the field is `φ₀ sin (m t)/(m t)`
- `abs_sub_le_of_starts_at_rest`: `|φ(t) - φ₀| ≤ m² t² |φ₀|/(2 (3p + 1))`

## Not covered
Existence of the solution that starts at rest for `p ≠ 2/3`; the anharmonic part of the potential.

## References
- J. Preskill, M. B. Wise, F. Wilczek, *Cosmology of the invisible axion*, Phys. Lett. B **120**,
  127 (1983), doi 10.1016/0370-2693(83)90637-8
- L. F. Abbott, P. Sikivie, *A cosmological bound on the invisible axion*, Phys. Lett. B **120**,
  133 (1983), doi 10.1016/0370-2693(83)90638-X
- M. Dine, W. Fischler, *The not-so-harmless axion*, Phys. Lett. B **120**, 137 (1983),
  doi 10.1016/0370-2693(83)90639-1
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.ParticlePhysics.Axions

variable {p m t φ₀ : ℝ} {φ φ' : ℝ → ℝ}

/-- `φ̈ + (3p/t) φ̇ + m² φ = 0` for `t > 0`, with `φ' = φ̇`. -/
structure IsHomogeneousField (p m : ℝ) (φ φ' : ℝ → ℝ) : Prop where
  /-- The velocity of the field. -/
  velocity : ∀ t, 0 < t → HasDerivAt φ (φ' t) t
  /-- The field equation with the friction of the expansion, `H = p/t`. -/
  equation : ∀ t, 0 < t → HasDerivAt φ' (-(3 * (p / t) * φ' t) - m ^ 2 * φ t) t

/-- The energy density `(φ̇² + m² φ²)/2`. -/
noncomputable def fieldEnergy (m : ℝ) (φ φ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (φ' t ^ 2 + m ^ 2 * φ t ^ 2) / 2

/-- The pressure `(φ̇² - m² φ²)/2`. -/
noncomputable def fieldPressure (m : ℝ) (φ φ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (φ' t ^ 2 - m ^ 2 * φ t ^ 2) / 2

/-- `u = t^{3p/2} φ`. -/
noncomputable def rescaledField (p : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := t ^ (3 * p / 2) * φ t

/-- `u̇ = t^{3p/2} (φ̇ + (3p/2) φ/t)`. -/
noncomputable def rescaledVelocity (p : ℝ) (φ φ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (3 * p / 2) * (φ' t + 3 * p / 2 / t * φ t)

/-- **The equation of `u = t^{3p/2} φ`**: `ü + (m² - ν(ν - 1)/t²) u = 0`, `ν = 3p/2`. -/
theorem IsHomogeneousField.rescaled (h : IsHomogeneousField p m φ φ') (ht : 0 < t) :
    HasDerivAt (rescaledField p φ) (rescaledVelocity p φ φ' t) t
      ∧ HasDerivAt (rescaledVelocity p φ φ')
        (-((m ^ 2 - 3 * p / 2 * (3 * p / 2 - 1) / t ^ 2) * rescaledField p φ t)) t := by
  have hpow := hasDerivAt_rpow_const (x := t) (p := 3 * p / 2) (Or.inl ht.ne')
  have h1 : t ^ (3 * p / 2 - 1) = t ^ (3 * p / 2) / t := rpow_sub_one ht.ne' _
  constructor
  · refine (hpow.mul (h.velocity t ht)).congr_deriv ?_
    rw [rescaledVelocity, h1]
    ring
  · have hq := (hasDerivAt_const t (3 * p / 2)).fun_div (hasDerivAt_id' t) ht.ne'
    refine (hpow.mul ((h.equation t ht).add (hq.mul (h.velocity t ht)))).congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, rescaledField, h1]
    field_simp
    ring

/-! ### Dust -/

/-- The amplitude of `cos (m t)` in `u`. -/
noncomputable def cosAmp (p m : ℝ) (φ φ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  rescaledField p φ t * cos (m * t) - rescaledVelocity p φ φ' t / m * sin (m * t)

/-- The amplitude of `sin (m t)` in `u`. -/
noncomputable def sinAmp (p m : ℝ) (φ φ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  rescaledField p φ t * sin (m * t) + rescaledVelocity p φ φ' t / m * cos (m * t)

/-- `u = C cos (m t) + S sin (m t)` with amplitudes that depend on `t`. -/
theorem rescaledField_eq (t : ℝ) :
    rescaledField p φ t = cosAmp p m φ φ' t * cos (m * t) + sinAmp p m φ φ' t * sin (m * t) := by
  rw [cosAmp, sinAmp]
  linear_combination (-rescaledField p φ t) * sin_sq_add_cos_sq (m * t)

/-- `u̇/m = -C sin (m t) + S cos (m t)`. -/
theorem rescaledVelocity_eq (t : ℝ) :
    rescaledVelocity p φ φ' t / m
      = -(cosAmp p m φ φ' t * sin (m * t)) + sinAmp p m φ φ' t * cos (m * t) := by
  rw [cosAmp, sinAmp]
  linear_combination (-(rescaledVelocity p φ φ' t / m)) * sin_sq_add_cos_sq (m * t)

/-- The amplitudes change only through the term `ν(ν - 1)/t²`. -/
theorem hasDerivAt_amps (h : IsHomogeneousField p m φ φ') (hm : m ≠ 0) (ht : 0 < t) :
    HasDerivAt (cosAmp p m φ φ') (-(sin (m * t) / m
        * (3 * p / 2 * (3 * p / 2 - 1) / t ^ 2 * rescaledField p φ t))) t
      ∧ HasDerivAt (sinAmp p m φ φ') (cos (m * t) / m
        * (3 * p / 2 * (3 * p / 2 - 1) / t ^ 2 * rescaledField p φ t)) t := by
  obtain ⟨hu, hw⟩ := h.rescaled ht
  have hmt : HasDerivAt (fun t => m * t) m t := by
    simpa using (hasDerivAt_id' t).const_mul m
  constructor
  · refine ((hu.mul hmt.cos).sub ((hw.div_const m).mul hmt.sin)).congr_deriv ?_
    field_simp
    ring
  · refine ((hu.mul hmt.sin).add ((hw.div_const m).mul hmt.cos)).congr_deriv ?_
    field_simp
    ring

/-- **Dust** (`p = 2/3`): the solution that has a finite value `φ₀` at `t = 0` is exactly
`φ₀ sin (m t)/(m t)`. -/
theorem dust_solution (h : IsHomogeneousField (2 / 3) m φ φ') (hm : m ≠ 0)
    (h0 : Tendsto φ (𝓝[>] 0) (𝓝 φ₀)) (ht : 0 < t) : φ t = φ₀ * (sin (m * t) / (m * t)) := by
  have hν : 3 * (2 / 3 : ℝ) / 2 = 1 := by norm_num
  have hu : ∀ s, rescaledField (2 / 3) φ s = s * φ s := fun s => by
    rw [rescaledField, hν, rpow_one]
  have const : ∀ F : ℝ → ℝ, (∀ s, 0 < s → HasDerivAt F 0 s) → ∀ s ∈ Ioi (0 : ℝ),
      F s = F t := fun F hF s hs =>
    (isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hF x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hF x hx).deriv) hs ht)
  have hC := const (cosAmp (2 / 3) m φ φ') fun s hs => by
    refine (hasDerivAt_amps h hm hs).1.congr_deriv ?_
    rw [hν, sub_self]
    ring
  have hS := const (sinAmp (2 / 3) m φ φ') fun s hs => by
    refine (hasDerivAt_amps h hm hs).2.congr_deriv ?_
    rw [hν, sub_self]
    ring
  set C := cosAmp (2 / 3) m φ φ' t with hCdef
  set S := sinAmp (2 / 3) m φ φ' t with hSdef
  have hsol : ∀ s, 0 < s → s * φ s = C * cos (m * s) + S * sin (m * s) := fun s hs => by
    rw [← hu, rescaledField_eq (m := m) (φ' := φ'), hC s hs, hS s hs]
  have hC0 : C = 0 := by
    have h1 : Tendsto (fun s => s * φ s) (𝓝[>] 0) (𝓝 (0 * φ₀)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul h0
    have h2 : Tendsto (fun s => C * cos (m * s) + S * sin (m * s)) (𝓝[>] 0) (𝓝 C) := by
      have hc : Continuous fun s => C * cos (m * s) + S * sin (m * s) := by fun_prop
      exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto' 0 C (by simp))
    rw [zero_mul] at h1
    exact tendsto_nhds_unique h2 (h1.congr' (eventually_nhdsWithin_of_forall hsol))
  have hSm : S * m = φ₀ := by
    have h1 : Tendsto (fun s => S * (sin (m * s) / s)) (𝓝[>] 0) (𝓝 (S * m)) := by
      have hd : HasDerivAt (fun s => sin (m * s)) m 0 := by
        have := ((hasDerivAt_id' (0 : ℝ)).const_mul m).sin
        simpa using this
      have h := hd.tendsto_slope_zero_right
      simp only [zero_add, mul_zero, sin_zero, sub_zero, smul_eq_mul, inv_mul_eq_div] at h
      exact h.const_mul S
    refine tendsto_nhds_unique h1 (h0.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_))
    have hs' : s ≠ 0 := ne_of_gt hs
    have := hsol s hs
    rw [hC0, zero_mul, zero_add] at this
    field_simp
    linear_combination this
  have h1 := hsol t ht
  rw [hC0, zero_mul, zero_add] at h1
  have := ht.ne'
  rw [← hSm]
  field_simp
  linear_combination h1

/-- The function `φ₀ sin (m t)/(m t)` solves the equation for `p = 2/3`, and has the value `φ₀`
at `t = 0`. -/
theorem isHomogeneousField_dust (hm : m ≠ 0) (φ₀ : ℝ) :
    IsHomogeneousField (2 / 3) m (fun t => φ₀ * (sin (m * t) / (m * t)))
        (fun t => φ₀ / m * (m * cos (m * t) / t - sin (m * t) / t ^ 2))
      ∧ Tendsto (fun t => φ₀ * (sin (m * t) / (m * t))) (𝓝[>] 0) (𝓝 φ₀) := by
  have hmt : ∀ t : ℝ, HasDerivAt (fun t => m * t) m t := fun t => by
    simpa using (hasDerivAt_id' t).const_mul m
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
  · have := ht.ne'
    refine (((hmt t).sin.fun_div (hmt t) (mul_ne_zero hm this)).const_mul φ₀).congr_deriv ?_
    field_simp
  · have := ht.ne'
    have h1 := (((hmt t).cos.const_mul m).fun_div (hasDerivAt_id' t) this).sub
      ((hmt t).sin.fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 this))
    refine (h1.const_mul (φ₀ / m)).congr_deriv ?_
    push_cast
    field_simp
    ring
  · have hd : HasDerivAt (fun s => sin (m * s)) m 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).const_mul m).sin
      simpa using this
    have h := hd.tendsto_slope_zero_right
    simp only [zero_add, mul_zero, sin_zero, sub_zero, smul_eq_mul, inv_mul_eq_div] at h
    have h' := (h.div_const m).const_mul φ₀
    rw [div_self hm, mul_one] at h'
    refine h'.congr fun s => ?_
    rw [div_div, mul_comm s]

/-! ### The field that starts at rest -/

/-- The energy does not grow. -/
private theorem energy_le_initial (h : IsHomogeneousField p m φ φ') (hp : 0 ≤ p)
    (h0 : Tendsto φ (𝓝[>] 0) (𝓝 φ₀)) (h0' : Tendsto φ' (𝓝[>] 0) (𝓝 0)) (ht : 0 < t) :
    φ' t ^ 2 + m ^ 2 * φ t ^ 2 ≤ m ^ 2 * φ₀ ^ 2 := by
  have hd : ∀ s, 0 < s → HasDerivAt (fun s => -(φ' s ^ 2 + m ^ 2 * φ s ^ 2))
      (6 * (p / s) * φ' s ^ 2) s := fun s hs => by
    refine (((h.equation s hs).fun_pow 2).add
      (((h.velocity s hs).fun_pow 2).const_mul (m ^ 2))).neg.congr_deriv ?_
    push_cast
    ring
  have hlim : Tendsto (fun s => -(φ' s ^ 2 + m ^ 2 * φ s ^ 2)) (𝓝[>] 0)
      (𝓝 (-(0 ^ 2 + m ^ 2 * φ₀ ^ 2))) := ((h0'.pow 2).add ((h0.pow 2).const_mul _)).neg
  have h1 := le_of_tendsto_zero_of_deriv_nonneg hd (fun s hs =>
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hp hs.le)) (sq_nonneg _)) hlim ht
  linarith

/-- **While `m t ≪ 1` the field stays where it is**: a solution that starts at rest at `φ₀` obeys
`|φ(t) - φ₀| ≤ m² t² |φ₀|/(2 (3p + 1))`. -/
theorem abs_sub_le_of_starts_at_rest (h : IsHomogeneousField p m φ φ') (hp : 0 < p) (hm : m ≠ 0)
    (h0 : Tendsto φ (𝓝[>] 0) (𝓝 φ₀)) (h0' : Tendsto φ' (𝓝[>] 0) (𝓝 0)) (ht : 0 < t) :
    |φ t - φ₀| ≤ m ^ 2 * t ^ 2 * |φ₀| / (2 * (3 * p + 1)) := by
  have h3 : 0 < 3 * p + 1 := by linarith
  have hbound : ∀ s, 0 < s → |φ s| ≤ |φ₀| := fun s hs => by
    have h1 := energy_le_initial h hp.le h0 h0' hs
    refine sq_le_sq.1 (le_of_mul_le_mul_left ?_ (pow_two_pos_of_ne_zero hm))
    linarith [sq_nonneg (φ' s)]
  have hv : ∀ s, 0 < s → |φ' s| ≤ m ^ 2 * |φ₀| / (3 * p + 1) * s := by
    intro s hs
    have hF : ∀ x, 0 < x → HasDerivAt (fun x => x ^ (3 * p) * φ' x)
        (-(m ^ 2 * (x ^ (3 * p) * φ x))) x := fun x hx => by
      refine ((hasDerivAt_rpow_const (p := 3 * p) (Or.inl hx.ne')).mul
        (h.equation x hx)).congr_deriv ?_
      rw [rpow_sub_one hx.ne']
      ring
    have hG : ∀ x, 0 < x → HasDerivAt
        (fun x => m ^ 2 * |φ₀| / (3 * p + 1) * x ^ (3 * p + 1))
        (m ^ 2 * |φ₀| * x ^ (3 * p)) x := fun x hx => by
      refine ((hasDerivAt_rpow_const (p := 3 * p + 1) (Or.inl hx.ne')).const_mul
        (m ^ 2 * |φ₀| / (3 * p + 1))).congr_deriv ?_
      rw [add_sub_cancel_right]
      field_simp
    have hzero : ∀ q : ℝ, 0 < q → Tendsto (fun x : ℝ => x ^ q) (𝓝[>] 0) (𝓝 0) := fun q hq =>
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_rpow_const hq.le).tendsto' 0 0 (zero_rpow hq.ne'))
    have hFlim := (hzero (3 * p) (by linarith)).mul h0'
    have hGlim := (hzero _ h3).const_mul (m ^ 2 * |φ₀| / (3 * p + 1))
    rw [mul_zero] at hFlim hGlim
    have h1 := abs_sub_le_of_abs_deriv_le hF hG (fun x hx => by
      have hx' := rpow_nonneg hx.le (3 * p)
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg m), abs_of_nonneg hx',
        mul_assoc, mul_comm |φ₀|]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound x hx) hx')
        (sq_nonneg m)) hFlim hGlim hs
    have hs' := rpow_pos_of_pos hs (3 * p)
    rw [sub_zero, sub_zero, abs_mul, abs_of_pos hs', rpow_add_one hs.ne'] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) hs'
    ring
  have hG : ∀ s, 0 < s → HasDerivAt
      (fun s => m ^ 2 * |φ₀| / (3 * p + 1) * (s ^ 2 / 2))
      (m ^ 2 * |φ₀| / (3 * p + 1) * s) s := fun s _ => by
    refine (((hasDerivAt_pow 2 s).div_const 2).const_mul _).congr_deriv ?_
    push_cast
    ring
  have hGlim : Tendsto (fun s : ℝ => m ^ 2 * |φ₀| / (3 * p + 1) * (s ^ 2 / 2)) (𝓝[>] 0)
      (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : Continuous fun s : ℝ => m ^ 2 * |φ₀| / (3 * p + 1) * (s ^ 2 / 2) := by fun_prop
    exact hc.tendsto' 0 0 (by simp)
  refine (abs_sub_le_of_abs_deriv_le h.velocity hG hv h0 hGlim ht).trans_eq ?_
  field_simp
  ring

end PhysicsMath.ParticlePhysics.Axions
