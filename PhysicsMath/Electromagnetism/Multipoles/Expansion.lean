module

public import PhysicsMath.Electromagnetism.Electrostatics.Spherical
public import PhysicsMath.Mathematics.LegendreGenerating
public import PhysicsMath.Mathematics.NewtonPotential
public import PhysicsMath.Mathematics.PathSpeed

/-!
# The multipole expansion

A charge distribution inside the ball of radius `s` has outside of it the potential
`φ(x) = (1/4π) ∑_l ∫ (|y|^l/r^{l+1}) P_l(cos θ) ρ(y) dy`, `r = |x|`, with the angle `θ` between
`x` and `y`. The first terms are
`φ = (1/4π) [q/r + n·p/r² + n·Qn/(2r³)] + R`, `n = x/r`, with the charge `q`, the dipole moment
`p`, the quadrupole moment `Q_ij = ∫ (3 y_i y_j - |y|² δ_ij) ρ`, and a remainder
`|R| ≤ (1/4π) s³/(r³(r - s)) ∫|ρ|`. The first moment that does not vanish does not depend on the
origin.

## Physical assumptions
- **Poisson's equation** for the static potential, through its solution `newtonPotential ρ`
  (`Electrostatics/Poisson.lean`).
- The charge density `ρ` is integrable and vanishes for `|y| > s`.

Heaviside–Lorentz units.

## Main definitions
- `multipoleTerm ρ x l`
- `totalCharge ρ`, `dipoleMoment ρ`, `quadrupoleMoment ρ`

## Main results
- `hasSum_inv_radius_sub`, `hasSum_multipoleTerm`
- `abs_newtonPotential_sub_sum_le`, `abs_newtonPotential_sub_quadrupole_le`
- `dipoleMoment_shift`, `quadrupoleMoment_shift`
- `dipoleMoment_radial`, `quadrupoleMoment_radial`; all higher multipoles of a spherical
  distribution vanish as well: `Electrostatics.potential_outside`

## References
- J. D. Jackson, *Classical Electrodynamics*, §4.1
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §40, §41
-/

@[expose] public section

open MeasureTheory Matrix PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped Real

namespace PhysicsMath.Electromagnetism.Multipoles

variable {ρ : Space → ℝ} {s : ℝ} {x y : Space}

/-- The cosine of the angle between two vectors; `0` if one of them vanishes. -/
noncomputable def cosAngle (x y : Space) : ℝ :=
  x ⬝ᵥ y / (radius x * radius y)

theorem abs_cosAngle_le_one (x y : Space) : |cosAngle x y| ≤ 1 := by
  rw [cosAngle, abs_div, abs_of_nonneg (mul_nonneg (radius_nonneg x) (radius_nonneg y))]
  refine div_le_one_of_le₀ ?_ (mul_nonneg (radius_nonneg x) (radius_nonneg y))
  exact abs_dotProduct_le_radius_mul x y

theorem radius_mul_cosAngle (hx : x ≠ 0) (y : Space) :
    radius y * cosAngle x y = x ⬝ᵥ y / radius x := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [cosAngle]
  · have h1 := (radius_pos hx).ne'
    have h2 := (radius_pos hy).ne'
    rw [cosAngle]
    field_simp

/-- **The expansion of the Coulomb kernel**: for `|y| < |x|`,
`1/|x - y| = ∑ (|y|^l/|x|^{l+1}) P_l(cos θ)`. -/
theorem hasSum_inv_radius_sub (h : radius y < radius x) :
    HasSum (fun l => radius y ^ l / radius x ^ (l + 1) * (legendrePoly l).eval (cosAngle x y))
      (radius (x - y))⁻¹ := by
  have hr : 0 < radius x := (radius_nonneg y).trans_lt h
  have hx : x ≠ 0 := fun h0 => by
    rw [h0, radius_zero] at hr
    exact lt_irrefl _ hr
  set t := radius y / radius x with ht
  have ht1 : |t| < 1 := by
    rw [abs_of_nonneg (div_nonneg (radius_nonneg y) hr.le), div_lt_one hr]
    exact h
  have hg := (hasSum_legendrePoly_mul_pow (abs_cosAngle_le_one x y) ht1).mul_left (radius x)⁻¹
  have e : radius (x - y) = radius x * √(1 - 2 * cosAngle x y * t + t ^ 2) := by
    have h1 : radiusSq (x - y)
        = radius x ^ 2 * (1 - 2 * cosAngle x y * t + t ^ 2) := by
      have h2 : radiusSq (x - y) = radius x ^ 2 - 2 * (x ⬝ᵥ y) + radius y ^ 2 := by
        rw [radius_sq, radius_sq]
        simp only [radiusSq, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h3 : x ⬝ᵥ y = cosAngle x y * radius y * radius x := by
        rw [mul_comm (cosAngle x y), radius_mul_cosAngle hx, div_mul_cancel₀ _ hr.ne']
      rw [h2, h3, ht]
      field_simp
    rw [radius, h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
  rw [e, mul_inv]
  refine hg.congr_fun fun l => ?_
  rw [ht, div_pow, pow_succ]
  field_simp

/-- The term of order `l` of the multipole expansion of the potential. -/
noncomputable def multipoleTerm (ρ : Space → ℝ) (x : Space) (l : ℕ) : ℝ :=
  (4 * π)⁻¹ * ∫ y, radius y ^ l / radius x ^ (l + 1)
    * (legendrePoly l).eval (cosAngle x y) * ρ y

private theorem measurable_term (x : Space) (l : ℕ) : Measurable fun y : Space =>
    radius y ^ l / radius x ^ (l + 1) * (legendrePoly l).eval (cosAngle x y) := by
  have hr : Measurable fun y : Space => radius y := continuous_radius.measurable
  have hc : Measurable fun y => cosAngle x y := by
    unfold cosAngle
    exact (by fun_prop : Continuous fun y : Space => x ⬝ᵥ y).measurable.div (hr.const_mul _)
  exact ((hr.pow_const _).div_const _).mul
    ((legendrePoly l).continuous.measurable.comp hc)

private theorem norm_term_le (hs : ∀ y, s < radius y → ρ y = 0) (x y : Space) (l : ℕ) :
    ‖radius y ^ l / radius x ^ (l + 1) * (legendrePoly l).eval (cosAngle x y) * ρ y‖
      ≤ s ^ l / radius x ^ (l + 1) * |ρ y| := by
  rcases lt_or_ge s (radius y) with h | h
  · rw [hs y h, mul_zero, norm_zero, abs_zero, mul_zero]
  · have hr := radius_nonneg x
    have hy := radius_nonneg y
    rw [norm_mul, norm_mul, Real.norm_eq_abs (ρ y),
      Real.norm_of_nonneg (div_nonneg (pow_nonneg hy _) (pow_nonneg hr _))]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (mul_le_of_le_one_right (div_nonneg (pow_nonneg hy _) (pow_nonneg hr _))
      (abs_eval_legendrePoly_le_one (abs_cosAngle_le_one x y) l)).trans ?_
    gcongr

/-- **The multipole series**: outside the ball that contains the charge,
`φ = ∑ multipoleTerm`. -/
theorem hasSum_multipoleTerm (hρ : Integrable ρ) (hs : ∀ y, s < radius y → ρ y = 0)
    (hs0 : 0 ≤ s) (hx : s < radius x) :
    HasSum (multipoleTerm ρ x) (newtonPotential ρ x) := by
  have hr : 0 < radius x := hs0.trans_lt hx
  have hq : s / radius x < 1 := (div_lt_one hr).2 hx
  set F : ℕ → Space → ℝ := fun l y =>
    radius y ^ l / radius x ^ (l + 1) * (legendrePoly l).eval (cosAngle x y) * ρ y with hF
  have hb : ∀ l y, ‖F l y‖ ≤ s ^ l / radius x ^ (l + 1) * |ρ y| := fun l y =>
    norm_term_le hs x y l
  have hsum : ∀ c : ℝ, Summable fun l : ℕ => s ^ l / radius x ^ (l + 1) * c := fun c => by
    refine (((summable_geometric_of_lt_one (div_nonneg hs0 hr.le) hq).mul_right
      (radius x)⁻¹).mul_right c).congr fun l => ?_
    rw [div_pow, pow_succ]
    field_simp
  have h : HasSum (fun l => ∫ y, F l y) (∫ y, (radius (x - y))⁻¹ * ρ y) := by
    refine hasSum_integral_of_dominated_convergence
      (fun l y => s ^ l / radius x ^ (l + 1) * |ρ y|)
      (fun l => (measurable_term x l).aestronglyMeasurable.mul hρ.aestronglyMeasurable)
      (fun l => ae_of_all _ (hb l)) (ae_of_all _ fun y => hsum _) ?_ (ae_of_all _ fun y => ?_)
    · simp only [tsum_mul_right]
      exact hρ.abs.const_mul _
    · rcases lt_or_ge s (radius y) with h | h
      · simpa only [hF, hs y h, mul_zero] using hasSum_zero
      · exact (hasSum_inv_radius_sub (h.trans_lt hx)).mul_right _
  have e : newtonPotential ρ x = (4 * π)⁻¹ * ∫ y, (radius (x - y))⁻¹ * ρ y := by
    rw [newtonPotential, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [newtonKernel]
    ring
  rw [e]
  exact h.mul_left _

/-- **The remainder** after the terms of order below `N`:
`|φ - ∑_{l<N}| ≤ (1/4π) s^N/(r^N (r - s)) ∫|ρ|`. -/
theorem abs_newtonPotential_sub_sum_le (hρ : Integrable ρ) (hs : ∀ y, s < radius y → ρ y = 0)
    (hs0 : 0 ≤ s) (hx : s < radius x) (N : ℕ) :
    |newtonPotential ρ x - ∑ l ∈ Finset.range N, multipoleTerm ρ x l|
      ≤ (4 * π)⁻¹ * (s ^ N / (radius x ^ N * (radius x - s))) * ∫ y, |ρ y| := by
  have hr : 0 < radius x := hs0.trans_lt hx
  have hq : s / radius x < 1 := (div_lt_one hr).2 hx
  have h := (hasSum_nat_add_iff' N).2 (hasSum_multipoleTerm hρ hs hs0 hx)
  set c := (4 * π)⁻¹ * (∫ y, |ρ y|) * (s ^ N / radius x ^ (N + 1)) with hc
  have hg : HasSum (fun l => c * (s / radius x) ^ l) (c * (1 - s / radius x)⁻¹) :=
    (hasSum_geometric_of_lt_one (div_nonneg hs0 hr.le) hq).mul_left c
  have hb : ∀ l, ‖multipoleTerm ρ x (l + N)‖ ≤ c * (s / radius x) ^ l := by
    intro l
    have hi : ‖∫ y, radius y ^ (l + N) / radius x ^ (l + N + 1)
        * (legendrePoly (l + N)).eval (cosAngle x y) * ρ y‖
        ≤ s ^ (l + N) / radius x ^ (l + N + 1) * ∫ y, |ρ y| := by
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (hρ.abs.const_mul _)
        (ae_of_all _ fun y => norm_term_le hs x y _)
    rw [multipoleTerm, norm_mul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
    rw [hc, div_pow, pow_add, show l + N + 1 = N + 1 + l by omega, pow_add (radius x)]
    field_simp
  have hn := tsum_of_norm_bounded hg hb
  rw [h.tsum_eq, Real.norm_eq_abs] at hn
  refine hn.trans_eq ?_
  have : radius x - s ≠ 0 := (sub_pos.2 hx).ne'
  rw [hc, pow_succ]
  field_simp

/-- The total charge `q = ∫ρ`. -/
noncomputable def totalCharge (ρ : Space → ℝ) : ℝ :=
  ∫ y, ρ y

/-- The dipole moment `p_i = ∫ y_i ρ`. -/
noncomputable def dipoleMoment (ρ : Space → ℝ) : Space :=
  fun i => ∫ y, y i * ρ y

/-- The quadrupole moment `Q_ij = ∫ (3 y_i y_j - |y|² δ_ij) ρ`. -/
noncomputable def quadrupoleMoment (ρ : Space → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∫ y, (3 * y i * y j - radiusSq y * if i = j then 1 else 0) * ρ y

/-- A continuous function times a charge density of bounded extent is integrable. -/
theorem integrable_mul_density (hρ : Integrable ρ) (hs : ∀ y, s < radius y → ρ y = 0)
    {f : Space → ℝ} (hf : Continuous f) : Integrable fun y => f y * ρ y := by
  have hK : IsCompact (Metric.closedBall (0 : Space) s) := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.mono' (hρ.norm.const_mul C)
    (hf.aestronglyMeasurable.mul hρ.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [norm_mul]
  rcases lt_or_ge s (radius y) with h | h
  · simp [hs y h]
  · refine mul_le_mul_of_nonneg_right (hC y ?_) (norm_nonneg _)
    rw [mem_closedBall_zero_iff]
    exact (norm_le_radius y).trans h

theorem multipoleTerm_zero (ρ : Space → ℝ) (x : Space) :
    multipoleTerm ρ x 0 = totalCharge ρ / (4 * π * radius x) := by
  simp only [multipoleTerm, legendrePoly_zero, Polynomial.eval_one, pow_zero, zero_add, pow_one,
    mul_one]
  rw [integral_const_mul, totalCharge]
  ring

theorem multipoleTerm_one (hρ : Integrable ρ) (hs : ∀ y, s < radius y → ρ y = 0) (hx : x ≠ 0) :
    multipoleTerm ρ x 1 = x ⬝ᵥ dipoleMoment ρ / (4 * π * radius x ^ 3) := by
  have hr := (radius_pos hx).ne'
  have e : ∀ y : Space, radius y ^ 1 / radius x ^ (1 + 1)
      * (legendrePoly 1).eval (cosAngle x y) * ρ y
      = (radius x ^ 3)⁻¹ * ∑ i, x i * (y i * ρ y) := fun y => by
    have h : ∑ i, x i * (y i * ρ y) = (x ⬝ᵥ y) * ρ y := by
      rw [dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h, eval_legendrePoly_one, pow_one,
      show radius y / radius x ^ (1 + 1) * cosAngle x y
        = radius y * cosAngle x y / radius x ^ 2 by ring, radius_mul_cosAngle hx]
    field_simp
  have hi : ∀ i : Fin 3, Integrable fun y => x i * (y i * ρ y) := fun i =>
    (integrable_mul_density hρ hs (continuous_apply i)).const_mul _
  simp only [multipoleTerm, e]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul, dotProduct, dipoleMoment]
  field_simp

theorem multipoleTerm_two (hρ : Integrable ρ) (hs : ∀ y, s < radius y → ρ y = 0) (hx : x ≠ 0) :
    multipoleTerm ρ x 2 = x ⬝ᵥ quadrupoleMoment ρ *ᵥ x / (8 * π * radius x ^ 5) := by
  have hr := (radius_pos hx).ne'
  set g : Fin 3 → Fin 3 → Space → ℝ := fun i j y =>
    (3 * y i * y j - radiusSq y * if i = j then 1 else 0) * ρ y with hg
  have hgi : ∀ i j, Integrable (g i j) := fun i j => by
    have hc : Continuous fun y : Space => radiusSq y := by
      unfold radiusSq
      fun_prop
    exact integrable_mul_density hρ hs
      (f := fun y => 3 * y i * y j - radiusSq y * if i = j then 1 else 0) (by fun_prop)
  have e : ∀ y : Space, radius y ^ 2 / radius x ^ (2 + 1)
      * (legendrePoly 2).eval (cosAngle x y) * ρ y
      = (2 * radius x ^ 5)⁻¹ * ∑ i, ∑ j, x i * x j * g i j y := fun y => by
    have h : ∑ i, ∑ j, x i * x j * g i j y
        = (3 * (x ⬝ᵥ y) ^ 2 - radius y ^ 2 * radius x ^ 2) * ρ y := by
      rw [radius_sq, radius_sq]
      simp only [hg, dotProduct, radiusSq, Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte]
      ring
    have hc : radius y ^ 2 * cosAngle x y ^ 2 = (x ⬝ᵥ y) ^ 2 / radius x ^ 2 := by
      rw [← mul_pow, radius_mul_cosAngle hx, div_pow]
    rw [h, eval_legendrePoly_two,
      show radius y ^ 2 / radius x ^ (2 + 1) * ((3 * cosAngle x y ^ 2 - 1) / 2)
        = (3 * (radius y ^ 2 * cosAngle x y ^ 2) - radius y ^ 2) / (2 * radius x ^ 3) by ring, hc]
    field_simp
  have hi : ∀ i j, Integrable fun y => x i * x j * g i j y := fun i j => (hgi i j).const_mul _
  simp only [multipoleTerm, e]
  rw [integral_const_mul,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  have hQ : x ⬝ᵥ quadrupoleMoment ρ *ᵥ x = ∑ i, ∑ j, x i * x j * ∫ y, g i j y := by
    simp only [dotProduct, mulVec, Finset.mul_sum, quadrupoleMoment, hg]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [integral_finsetSum _ fun j _ => hi _ j, integral_const_mul, hQ]
  field_simp
  ring

/-- **Monopole, dipole, quadrupole**: outside the ball that contains the charge
`φ = (1/4π)[q/r + n·p/r² + n·Qn/(2r³)] + R` with `|R| ≤ (1/4π) s³/(r³(r - s)) ∫|ρ|`. -/
theorem abs_newtonPotential_sub_quadrupole_le (hρ : Integrable ρ)
    (hs : ∀ y, s < radius y → ρ y = 0) (hs0 : 0 ≤ s) (hx : s < radius x) :
    |newtonPotential ρ x - (totalCharge ρ / (4 * π * radius x)
        + x ⬝ᵥ dipoleMoment ρ / (4 * π * radius x ^ 3)
        + x ⬝ᵥ quadrupoleMoment ρ *ᵥ x / (8 * π * radius x ^ 5))|
      ≤ (4 * π)⁻¹ * (s ^ 3 / (radius x ^ 3 * (radius x - s))) * ∫ y, |ρ y| := by
  have hx0 : x ≠ 0 := fun h => by
    rw [h, radius_zero] at hx
    exact absurd (hs0.trans_lt hx) (lt_irrefl _)
  have h := abs_newtonPotential_sub_sum_le hρ hs hs0 hx 3
  rwa [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, multipoleTerm_zero,
    multipoleTerm_one hρ hs hx0, multipoleTerm_two hρ hs hx0] at h

/-! ### The choice of the origin -/

private theorem integral_mul_shift (f : Space → ℝ) (a : Space) :
    ∫ y, f y * ρ (y + a) = ∫ y, f (y - a) * ρ y := by
  have h := integral_add_right_eq_self (μ := volume) (fun y => f (y - a) * ρ y) a
  simpa only [add_sub_cancel_right] using h

/-- The total charge does not depend on the origin. -/
theorem totalCharge_shift (a : Space) : totalCharge (fun y => ρ (y + a)) = totalCharge ρ :=
  integral_add_right_eq_self ρ a

/-- **The dipole moment** with respect to the origin `a` is `p - qa`. -/
theorem dipoleMoment_shift (hρ : Integrable ρ) (hs : ∀ y, s < radius y → ρ y = 0) (a : Space) :
    dipoleMoment (fun y => ρ (y + a)) = dipoleMoment ρ - totalCharge ρ • a := by
  funext i
  rw [dipoleMoment, integral_mul_shift (fun y => y i)]
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (integrable_mul_density hρ hs (continuous_apply i)) (hρ.const_mul _),
    integral_const_mul]
  simp only [dipoleMoment, totalCharge, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **The quadrupole moment** does not depend on the origin if the charge and the dipole moment
vanish. -/
theorem quadrupoleMoment_shift (hρ : Integrable ρ) (hs : ∀ y, s < radius y → ρ y = 0)
    (hq : totalCharge ρ = 0) (hp : dipoleMoment ρ = 0) (a : Space) :
    quadrupoleMoment (fun y => ρ (y + a)) = quadrupoleMoment ρ := by
  have hc : Continuous fun y : Space => radiusSq y := by
    unfold radiusSq
    fun_prop
  have hm : ∀ k, ∫ y, y k * ρ y = 0 := fun k => congrFun hp k
  have h0 : ∫ y, ρ y = 0 := hq
  funext i j
  set δ : ℝ := if i = j then 1 else 0 with hδ
  have e : ∀ y : Space, (3 * (y - a) i * (y - a) j - radiusSq (y - a) * δ) * ρ y
      = (3 * y i * y j - radiusSq y * δ) * ρ y
        - 3 * a j * (y i * ρ y) - 3 * a i * (y j * ρ y)
        + ∑ k, 2 * δ * a k * (y k * ρ y)
        + (3 * a i * a j - radiusSq a * δ) * ρ y := fun y => by
    simp only [radiusSq, Fin.sum_univ_three, Pi.sub_apply]
    ring
  have i1 : Integrable fun y => (3 * y i * y j - radiusSq y * δ) * ρ y :=
    integrable_mul_density hρ hs (f := fun y => 3 * y i * y j - radiusSq y * δ) (by fun_prop)
  have im : ∀ (k : Fin 3) (c : ℝ), Integrable fun y => c * (y k * ρ y) := fun k c =>
    (integrable_mul_density hρ hs (continuous_apply k)).const_mul c
  have i2 := i1.sub (im i (3 * a j))
  have i3 := i2.sub (im j (3 * a i))
  have i4 : Integrable fun y => ∑ k, 2 * δ * a k * (y k * ρ y) :=
    integrable_finsetSum _ fun k _ => im k _
  have i5 := i3.add i4
  have key : ∫ y, (3 * (y - a) i * (y - a) j - radiusSq (y - a) * δ) * ρ y
      = ∫ y, (3 * y i * y j - radiusSq y * δ) * ρ y := by
    simp only [e]
    rw [integral_add (by exact i5) (hρ.const_mul _), integral_add (by exact i3) i4,
      integral_sub (by exact i2) (im j _), integral_sub i1 (im i _),
      integral_finsetSum _ fun k _ => im k _]
    simp only [integral_const_mul, hm, h0, mul_zero, sub_zero, Finset.sum_const_zero, add_zero]
  rw [quadrupoleMoment, integral_mul_shift (fun y => 3 * y i * y j - radiusSq y * δ)]
  exact key

/-! ### Spherical distributions -/

/-- A spherically symmetric distribution has no dipole moment. -/
theorem dipoleMoment_radial (hρ : IsRadial ρ) : dipoleMoment ρ = 0 := by
  funext i
  have e : ∀ y : Space, ρ (-y) = ρ y := fun y => hρ _ _ (radius_neg y)
  have h := integral_neg_eq_self (fun y : Space => y i * ρ y) volume
  simp only [Pi.neg_apply, neg_mul, e, integral_neg] at h
  rw [dipoleMoment, Pi.zero_apply]
  linarith

/-- A spherically symmetric distribution has no quadrupole moment. -/
theorem quadrupoleMoment_radial (hρ : IsRadial ρ) (hi : Integrable ρ)
    (hs : ∀ y, s < radius y → ρ y = 0) : quadrupoleMoment ρ = 0 := by
  have hc : Continuous fun y : Space => radiusSq y := by
    unfold radiusSq
    fun_prop
  have off : ∀ i j : Fin 3, i ≠ j → ∫ y, y i * y j * ρ y = 0 := by
    intro i j hij
    set e : Space → Space := fun y k => (if k = i then -1 else 1) * y k with he
    have hmp : MeasurePreserving e := by
      refine volume_preserving_pi (f := fun k (u : ℝ) => (if k = i then -1 else 1) * u) fun k => ?_
      split_ifs
      · simpa only [neg_one_mul] using Measure.measurePreserving_neg (volume : Measure ℝ)
      · simp only [one_mul]
        exact MeasurePreserving.id _
    have hinv : Function.Involutive e := fun y => by
      funext k
      simp only [he]
      split_ifs <;> ring
    have hemb : MeasurableEmbedding e :=
      (MeasurableEquiv.ofInvolutive e hinv hmp.measurable).measurableEmbedding
    have hr : ∀ y, ρ (e y) = ρ y := fun y => hρ _ _ <| congrArg Real.sqrt <|
      Finset.sum_congr rfl fun k _ => by
        simp only [he]
        split_ifs <;> ring
    have h := hmp.integral_comp hemb fun y => y i * y j * ρ y
    have e1 : ∀ y : Space, e y i * e y j * ρ (e y) = -(y i * y j * ρ y) := fun y => by
      rw [hr]
      simp only [he, ↓reduceIte, hij.symm]
      ring
    simp only [e1, integral_neg] at h
    linarith
  have diag : ∀ i j : Fin 3, ∫ y, y i * y i * ρ y = ∫ y, y j * y j * ρ y := by
    intro i j
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap i j)
    have h := hmp.integral_comp' fun y => y j * y j * ρ y
    have e : ∀ (y : Space) (k : Fin 3),
        MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap i j) y k
          = y (Equiv.swap i j k) := fun y k => by
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin 3 => ℝ) (Equiv.swap i j) y
        (Equiv.swap i j k)
      rwa [Equiv.swap_apply_self] at h
    have hr : ∀ y : Space,
        ρ (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap i j) y) = ρ y :=
      fun y => hρ _ _ <| congrArg Real.sqrt <| by
        simp only [radiusSq, e]
        exact Equiv.sum_comp (Equiv.swap i j) fun k => y k ^ 2
    simp only [hr, e, Equiv.swap_apply_right] at h
    exact h
  have hi2 : ∀ i j : Fin 3, Integrable fun y => y i * y j * ρ y := fun i j =>
    integrable_mul_density hi hs (f := fun y => y i * y j) (by fun_prop)
  funext i j
  rw [quadrupoleMoment, Matrix.zero_apply]
  by_cases h : i = j
  · subst h
    have e : ∀ y : Space, (3 * y i * y i - radiusSq y) * ρ y
        = 3 * (y i * y i * ρ y) - ∑ k, y k * y k * ρ y := fun y => by
      simp only [radiusSq, Fin.sum_univ_three]
      ring
    simp only [↓reduceIte, mul_one]
    simp only [e]
    rw [integral_sub ((hi2 i i).const_mul 3) (integrable_finsetSum _ fun k _ => hi2 k k),
      integral_const_mul, integral_finsetSum _ fun k _ => hi2 k k]
    simp only [fun k => diag k i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, sub_self]
  · have e : ∀ y : Space, (3 * y i * y j - radiusSq y * if i = j then 1 else 0) * ρ y
        = 3 * (y i * y j * ρ y) := fun y => by
      rw [ite_eq_right h]
      ring
    simp only [e, integral_const_mul, off i j h, mul_zero]

end PhysicsMath.Electromagnetism.Multipoles
