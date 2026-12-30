module

public import PhysicsMath.ClassicalFieldTheory.Solitons.ScalarField
public import PhysicsMath.CondensedMatter.Ferroelectrics.Landau
public import PhysicsMath.Mathematics.Tanhc

/-!
# A wall between two ferroelectric domains

With the energy `κ P'²/2 + F(P) - F(P_s)` per volume, `F = α P²/2 + b P⁴/4`, `α < 0`, a wall from
`-P_s` to `P_s` costs at least `(2√2/3) √(κ b) P_s³` per area, the bound of Bogomolny; the profile
`P_s tanh (x/ξ)` with `ξ = √(2κ/(-α))` reaches it.

## Physical assumptions
- Landau's free energy with the gradient term `κ P'²/2` (Ginzburg), an input that describes the
  crystal; mean field, a flat wall, `P` parallel to the wall (no depolarizing field).

## Main definitions
- `spontaneousPolarization α b`, `wallPotential κ α b`, `wallEnergy κ α b P`, `wallProfile κ α b`

## Main results
- `landauEnergy_sub_min`: `F(P) - F(P_s) = b (P² - P_s²)²/4`
- `le_wallEnergy`, `wallEnergy_wallProfile`: the least energy of a wall

## References
- V. L. Ginzburg, *Phase transitions in ferroelectrics: some historical remarks*,
  Phys. Usp. **44**, 1037 (2001), doi 10.1070/PU2001v044n10ABEH001021
-/

@[expose] public section

open Real Set Filter MeasureTheory PhysicsMath.ClassicalFieldTheory.Solitons PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.Ferroelectrics

variable {κ α b : ℝ} {P : ℝ → ℝ}

/-- The spontaneous polarization `P_s = √(-α/b)`. -/
noncomputable def spontaneousPolarization (α b : ℝ) : ℝ := √(-α / b)

/-- The free energy above that of the domains, divided by `κ`: `(b/(4κ)) (P² - P_s²)²`. -/
noncomputable def wallPotential (κ α b P : ℝ) : ℝ :=
  b / (4 * κ) * (P ^ 2 - spontaneousPolarization α b ^ 2) ^ 2

/-- The energy per area `∫ (κ P'²/2 + F(P) - F(P_s))` of a profile `P`. -/
noncomputable def wallEnergy (κ α b : ℝ) (P : ℝ → ℝ) : ℝ :=
  ∫ x, (κ * deriv P x ^ 2 / 2 + b / 4 * (P x ^ 2 - spontaneousPolarization α b ^ 2) ^ 2)

/-- The profile `P_s tanh (x/ξ)`, `ξ = √(2κ/(-α))`. -/
noncomputable def wallProfile (κ α b : ℝ) (x : ℝ) : ℝ :=
  spontaneousPolarization α b * tanh (x / √(2 * κ / -α))

/-- The potential of the wall is Landau's free energy above its minimum. -/
theorem landauEnergy_sub_min (hα : α < 0) (hb : 0 < b) (P : ℝ) :
    landauEnergy α b 0 P - landauEnergy α b 0 (spontaneousPolarization α b)
      = b / 4 * (P ^ 2 - spontaneousPolarization α b ^ 2) ^ 2 := by
  have h : spontaneousPolarization α b ^ 2 = -α / b :=
    sq_sqrt (div_nonneg (neg_nonneg.mpr hα.le) hb.le)
  have h4 : spontaneousPolarization α b ^ 4 = (-α / b) ^ 2 := by
    rw [← h]
    ring
  simp only [landauEnergy, zero_mul, sub_zero]
  rw [h4, h]
  field_simp
  ring

/-- `W(y) = √(b/(2κ)) (P_s² y - y³/3)`, with `W'²/2` the potential. -/
private noncomputable def superPotential (κ α b y : ℝ) : ℝ :=
  √(b / (2 * κ)) * (spontaneousPolarization α b ^ 2 * y - y ^ 3 / 3)

private theorem deriv_superPotential :
    deriv (superPotential κ α b)
      = fun y => √(b / (2 * κ)) * (spontaneousPolarization α b ^ 2 - y ^ 2) := by
  funext y
  refine HasDerivAt.deriv ?_
  have h := (((hasDerivAt_id y).const_mul (spontaneousPolarization α b ^ 2)).sub
    ((hasDerivAt_pow 3 y).div_const 3)).const_mul (√(b / (2 * κ)))
  refine h.congr_deriv ?_
  push_cast
  ring

private theorem sq_deriv_superPotential (hκ : 0 < κ) (hb : 0 < b) :
    (fun y => deriv (superPotential κ α b) y ^ 2 / 2) = wallPotential κ α b := by
  funext y
  rw [deriv_superPotential, wallPotential, mul_pow,
    sq_sqrt (div_nonneg hb.le (by positivity))]
  field_simp
  ring

private theorem contDiff_superPotential : ContDiff ℝ 1 (superPotential κ α b) := by
  unfold superPotential
  fun_prop

private theorem wallEnergy_eq_mul (hκ : 0 < κ) :
    wallEnergy κ α b P = κ * fieldEnergy (wallPotential κ α b) P 0 := by
  rw [wallEnergy, fieldEnergy, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [energyDensity, wallPotential, Pi.zero_apply]
  field_simp
  ring

private theorem mul_superPotential_sub (hκ : 0 < κ) (hb : 0 < b) :
    κ * (superPotential κ α b (spontaneousPolarization α b)
        - superPotential κ α b (-spontaneousPolarization α b))
      = 2 * √2 / 3 * √(κ * b) * spontaneousPolarization α b ^ 3 := by
  have h : κ * √(b / (2 * κ)) = √(κ * b) / √2 := by
    rw [sqrt_div hb.le, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_mul hκ.le]
    have h1 : √κ ≠ 0 := (sqrt_pos.mpr hκ).ne'
    have h2 : √κ ^ 2 = κ := sq_sqrt hκ.le
    field_simp
    linear_combination -h2
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have e : κ * (superPotential κ α b (spontaneousPolarization α b)
        - superPotential κ α b (-spontaneousPolarization α b))
      = κ * √(b / (2 * κ)) * (4 / 3 * spontaneousPolarization α b ^ 3) := by
    unfold superPotential
    ring
  rw [e, h]
  have h3 : (√2 : ℝ) ≠ 0 := by positivity
  have e2 : (4 / 3 : ℝ) / √2 = 2 * √2 / 3 := by
    rw [div_eq_iff h3]
    linear_combination (-(2 / 3)) * h2
  rw [← e2]
  ring

/-- **The bound of Bogomolny for a wall**: every profile of finite energy from `-P_s` to `P_s`
costs at least `(2√2/3) √(κ b) P_s³` per area. -/
theorem le_wallEnergy (hκ : 0 < κ) (hb : 0 < b)
    (h : IsFieldConfiguration (wallPotential κ α b) P 0 (-spontaneousPolarization α b)
      (spontaneousPolarization α b)) :
    2 * √2 / 3 * √(κ * b) * spontaneousPolarization α b ^ 3 ≤ wallEnergy κ α b P := by
  rw [← sq_deriv_superPotential (α := α) hκ hb] at h
  have h1 := abs_sub_le_fieldEnergy contDiff_superPotential h
  rw [sq_deriv_superPotential hκ hb] at h1
  rw [wallEnergy_eq_mul hκ, ← mul_superPotential_sub hκ hb]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hκ.le

private theorem hasDerivAt_wallProfile (hκ : 0 < κ) (hα : α < 0) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (wallProfile κ α b)
      (√(b / (2 * κ)) * (spontaneousPolarization α b ^ 2 - wallProfile κ α b x ^ 2)) x := by
  have h := ((hasDerivAt_tanh_one_sub_sq (x / √(2 * κ / -α))).comp x
    ((hasDerivAt_id x).div_const (√(2 * κ / -α)))).const_mul (spontaneousPolarization α b)
  refine h.congr_deriv ?_
  have hα' : 0 < -α := neg_pos.mpr hα
  have e : spontaneousPolarization α b * √(b / (2 * κ)) = (√(2 * κ / -α))⁻¹ := by
    rw [spontaneousPolarization, ← sqrt_mul (div_nonneg hα'.le hb.le), ← sqrt_inv, inv_div]
    congr 1
    field_simp
  rw [wallProfile, one_div, ← e]
  ring

/-- **The wall**: the profile `P_s tanh (x/ξ)` is a configuration from `-P_s` to `P_s` with the
least energy `(2√2/3) √(κ b) P_s³`. -/
theorem wallEnergy_wallProfile (hκ : 0 < κ) (hα : α < 0) (hb : 0 < b) :
    IsFieldConfiguration (wallPotential κ α b) (wallProfile κ α b) 0
        (-spontaneousPolarization α b) (spontaneousPolarization α b) ∧
      wallEnergy κ α b (wallProfile κ α b)
        = 2 * √2 / 3 * √(κ * b) * spontaneousPolarization α b ^ 3 := by
  set Ps := spontaneousPolarization α b with hPs
  set ξ := √(2 * κ / -α) with hξ
  have hξ0 : 0 < ξ := sqrt_pos.mpr (div_pos (by positivity) (neg_pos.mpr hα))
  have hd := hasDerivAt_wallProfile hκ hα hb
  have hc : Continuous (wallProfile κ α b) :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hderiv : deriv (wallProfile κ α b)
      = fun x => √(b / (2 * κ)) * (Ps ^ 2 - wallProfile κ α b x ^ 2) :=
    funext fun x => (hd x).deriv
  have hcd : ContDiff ℝ 1 (wallProfile κ α b) := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt,
      hderiv ▸ continuous_const.mul (continuous_const.sub (hc.pow 2))⟩
  have htop : Tendsto (wallProfile κ α b) atTop (𝓝 Ps) := by
    have h := (tendsto_tanh_atTop.comp
      ((tendsto_id (α := ℝ)).atTop_div_const hξ0)).const_mul Ps
    rwa [mul_one] at h
  have hodd : ∀ x, wallProfile κ α b (-x) = -wallProfile κ α b x := fun x => by
    rw [wallProfile, wallProfile, neg_div, tanh_neg, mul_neg]
  have hbot : Tendsto (wallProfile κ α b) atBot (𝓝 (-Ps)) := by
    have h := (htop.comp tendsto_neg_atBot_atTop).neg
    refine h.congr fun x => ?_
    rw [Function.comp_apply, hodd, neg_neg]
  -- the energy density is `W'(P) P'`, which is integrable
  have hsq : √(b / (2 * κ)) ^ 2 = b / (2 * κ) := sq_sqrt (div_nonneg hb.le (by positivity))
  have hdens : energyDensity (wallPotential κ α b) (wallProfile κ α b) 0
      = fun x => deriv (wallProfile κ α b) x ^ 2 := by
    funext x
    rw [energyDensity, hderiv]
    simp only [Pi.zero_apply, wallPotential, ← hPs, mul_pow, hsq]
    ring
  have hle : ∀ x, wallProfile κ α b x ^ 2 ≤ Ps ^ 2 := fun x => by
    rw [wallProfile, ← hPs, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (((sq_lt_one_iff_abs_lt_one _).mpr (abs_tanh_lt_one _)).le)
  have hint' : Integrable (deriv (wallProfile κ α b)) := by
    have h1 : IntegrableOn (deriv (wallProfile κ α b)) (Ioi 0) := by
      refine integrableOn_Ioi_deriv_of_nonneg' (g := wallProfile κ α b)
        (fun x _ => (hd x).differentiableAt.hasDerivAt) (fun x _ => ?_) htop
      rw [hderiv]
      exact mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (hle x))
    -- the derivative is even
    have h2 : IntegrableOn (deriv (wallProfile κ α b)) (Iic 0) := by
      rw [integrableOn_Iic_iff_integrableOn_Iio]
      have h := h1.comp_neg
      rw [neg_Ioi, neg_zero] at h
      refine h.congr_fun (fun x _ => ?_) measurableSet_Iio
      simp only [hderiv, hodd, neg_sq]
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact h2.union h1
  have hint : Integrable (energyDensity (wallPotential κ α b) (wallProfile κ α b) 0) := by
    rw [hdens]
    have hbd : ∀ x, ‖deriv (wallProfile κ α b) x‖ ≤ √(b / (2 * κ)) * Ps ^ 2 := fun x => by
      rw [hderiv, norm_mul, norm_of_nonneg (sqrt_nonneg _),
        norm_of_nonneg (sub_nonneg.mpr (hle x))]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sqrt_nonneg _)
    refine (hint'.bdd_mul hint'.aestronglyMeasurable (Eventually.of_forall hbd)).congr
      (Eventually.of_forall fun x => ?_)
    exact (sq _).symm
  have hcfg : IsFieldConfiguration (wallPotential κ α b) (wallProfile κ α b) 0 (-Ps) Ps :=
    ⟨hcd, continuous_const, hbot, htop, hint⟩
  refine ⟨hcfg, ?_⟩
  have h' := hcfg
  rw [← sq_deriv_superPotential (α := α) hκ hb] at h'
  have h1 := (fieldEnergy_eq_mul_sub_iff contDiff_superPotential h' (one_pow 2)).mpr
    ⟨rfl, fun x => by rw [hderiv, deriv_superPotential, one_mul]⟩
  rw [sq_deriv_superPotential hκ hb, one_mul] at h1
  rw [wallEnergy_eq_mul hκ, h1]
  exact mul_superPotential_sub hκ hb

end PhysicsMath.CondensedMatter.Ferroelectrics
