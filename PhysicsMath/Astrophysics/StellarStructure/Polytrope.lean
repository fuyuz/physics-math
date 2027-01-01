module

public import PhysicsMath.Astrophysics.StellarStructure.Basic
public import PhysicsMath.Astrophysics.StellarStructure.LaneEmden

/-!
# Polytropes

A star with the equation of state `P = K ρ^{1+1/n}` and `n > 0`. With `ρ = ρ_c θⁿ`, `r = a ξ` and
`a² = (n+1) K ρ_c^{1/n-1}/(4πG)`, a solution `θ` of the equation of Lane and Emden gives a star in
equilibrium. So one solution gives the stars for all central densities `ρ_c`:

- `R = a ξ₁` and `M = -4π ρ_c a³ ξ₁² θ'(ξ₁)`, where `ξ₁` is the first zero of `θ`;
- for `n = 3` the mass does not depend on `ρ_c`;
- for `n = 3/2` the product `M R³` does not depend on `ρ_c`: heavier stars are smaller. This is the
  equation of state of cold nonrelativistic electrons (see `ElectronPressure.lean`), and `n = 3`
  that of ultrarelativistic ones.

## Physical assumptions
- Hydrostatic equilibrium, `Star.IsInEquilibrium` (see `Hydrostatics.lean`).

## Inputs
The equation of state `P = K ρ^{1+1/n}`, the parameter `ρ_c` and a solution of the equation of
Lane and Emden that reaches zero. `ρ_c` is the central density if `θ(0) = 1`, the usual
normalization, which `LaneEmdenSolution` does not ask for (the solution `θ = 0` is allowed).

## Main definitions
- `LaneEmdenSolution n`: a solution with a surface
- `LaneEmdenSolution.star`: the polytrope built from it

## Main results
- `LaneEmdenSolution.isInEquilibrium_star`, `pressure_star_eq`, `antitoneOn_density_star`
- `LaneEmdenSolution.totalMass_star`, `totalMass_star_three`, `totalMass_mul_R_pow_star`

## Not covered
The existence of solutions for general `n`; only the index `n = 1` has an example here
(`Examples/PolytropeOne.lean`).

## References
- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, ch. IV
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace PhysicsMath.Astrophysics.StellarStructure

/-- A solution of the equation of Lane and Emden up to the radius `ξ₁` where it vanishes. The
usual normalization `θ(0) = 1` is not asked for, so `ρ_c` is the central density only if it holds;
theorems that need a star with matter assume `0 < θ(0)`. -/
structure LaneEmdenSolution (n : ℝ) where
  /-- The dimensionless radius `ξ₁` of the surface. -/
  ξ₁ : ℝ
  ξ₁_pos : 0 < ξ₁
  /-- The function `θ`, with `ρ = ρ_c θⁿ`. -/
  θ : ℝ → ℝ
  /-- `w = ξ² θ'`. -/
  w : ℝ → ℝ
  continuousOn_θ : ContinuousOn θ (Icc 0 ξ₁)
  continuousOn_w : ContinuousOn w (Icc 0 ξ₁)
  θ_nonneg : ∀ ξ ∈ Icc 0 ξ₁, 0 ≤ θ ξ
  θ_surface : θ ξ₁ = 0
  /-- No mass at the centre. -/
  w_zero : w 0 = 0
  solves : IsLaneEmden n θ w (Ioo 0 ξ₁)

namespace LaneEmdenSolution

variable {n K G ρc : ℝ} (S : LaneEmdenSolution n)

/-- The unit of length `a = √((n+1) K ρ_c^{1/n-1}/(4πG))`. -/
noncomputable def lengthUnit (n K G ρc : ℝ) : ℝ := √((n + 1) * K * ρc ^ (1 / n - 1) / (4 * π * G))

theorem lengthUnit_pos (hn : 0 < n) (hK : 0 < K) (hG : 0 < G) (hρ : 0 < ρc) :
    0 < lengthUnit n K G ρc := by
  refine Real.sqrt_pos.2 ?_
  positivity

theorem lengthUnit_sq (hn : 0 < n) (hK : 0 < K) (hG : 0 < G) (hρ : 0 < ρc) :
    lengthUnit n K G ρc ^ 2 = (n + 1) * K * ρc ^ (1 / n - 1) / (4 * π * G) :=
  Real.sq_sqrt (by positivity)

theorem mapsTo_div {a : ℝ} (ha : 0 < a) :
    MapsTo (fun r => r / a) (Icc 0 (a * S.ξ₁)) (Icc 0 S.ξ₁) := fun _ hr =>
  ⟨div_nonneg hr.1 ha.le, (div_le_iff₀' ha).2 hr.2⟩

/-- The **polytrope** with the constant `K` and the density `ρ_c θⁿ`; `ρ_c` is the central density
if `θ(0) = 1`. -/
noncomputable def star (hn : 0 < n) (hK : 0 < K) (hG : 0 < G) (hρ : 0 < ρc) : Star where
  R := lengthUnit n K G ρc * S.ξ₁
  R_pos := mul_pos (lengthUnit_pos hn hK hG hρ) S.ξ₁_pos
  density r := ρc * S.θ (r / lengthUnit n K G ρc) ^ n
  pressure r := K * ρc ^ (1 + 1 / n) * S.θ (r / lengthUnit n K G ρc) ^ (n + 1)
  continuousOn_density := continuousOn_const.mul
    ((S.continuousOn_θ.comp (by fun_prop) (S.mapsTo_div (lengthUnit_pos hn hK hG hρ))).rpow_const
      fun _ _ => Or.inr hn.le)
  density_nonneg r hr := mul_nonneg hρ.le (Real.rpow_nonneg
    (S.θ_nonneg _ (S.mapsTo_div (lengthUnit_pos hn hK hG hρ) hr)) _)
  continuousOn_pressure := continuousOn_const.mul
    ((S.continuousOn_θ.comp (by fun_prop) (S.mapsTo_div (lengthUnit_pos hn hK hG hρ))).rpow_const
      fun _ _ => Or.inr (by linarith))
  pressure_surface := by
    rw [mul_div_cancel_left₀ _ (lengthUnit_pos hn hK hG hρ).ne', S.θ_surface,
      Real.zero_rpow (by linarith), mul_zero]

variable (hn : 0 < n) (hK : 0 < K) (hG : 0 < G) (hρ : 0 < ρc)

/-- The polytrope obeys its equation of state `P = K ρ^{1+1/n}`. -/
theorem pressure_star_eq {r : ℝ} (hr : r ∈ Icc 0 (S.star hn hK hG hρ).R) :
    (S.star hn hK hG hρ).pressure r = K * (S.star hn hK hG hρ).density r ^ (1 + 1 / n) := by
  have hθ := S.θ_nonneg _ (S.mapsTo_div (lengthUnit_pos hn hK hG hρ) hr)
  have e : n * (1 + 1 / n) = n + 1 := by
    have := hn.ne'
    field_simp
  simp only [star]
  rw [Real.mul_rpow hρ.le (Real.rpow_nonneg hθ _), ← Real.rpow_mul hθ, e, mul_assoc]

/-- The mass of the polytrope: `m(r) = -4π ρ_c a³ w(r/a)`. -/
theorem mass_star {r : ℝ} (hr : r ∈ Icc 0 (S.star hn hK hG hρ).R) :
    (S.star hn hK hG hρ).mass r
      = -(4 * π * ρc * lengthUnit n K G ρc ^ 3 * S.w (r / lengthUnit n K G ρc)) := by
  set a := lengthUnit n K G ρc with haa
  have ha : 0 < a := lengthUnit_pos hn hK hG hρ
  have hmaps : MapsTo (fun r => r / a) (Icc 0 r) (Icc 0 S.ξ₁) :=
    (S.mapsTo_div ha).mono_left (Icc_subset_Icc le_rfl hr.2)
  have hρc := (S.star hn hK hG hρ).continuousOn_density.mono (Icc_subset_Icc le_rfl hr.2)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
    (f := fun t => -(4 * π * ρc * a ^ 3 * S.w (t / a)))
    (f' := fun t => 4 * π * t ^ 2 * (S.star hn hK hG hρ).density t)
    ((continuousOn_const.mul (S.continuousOn_w.comp (by fun_prop) hmaps)).neg)
    (fun t ht => by
      have hta : t / a ∈ Ioo 0 S.ξ₁ :=
        ⟨div_pos ht.1 ha, (div_lt_iff₀' ha).2 (ht.2.trans_le hr.2)⟩
      refine (((S.solves _ hta).2.comp t ((hasDerivAt_id t).div_const a)).const_mul
        (4 * π * ρc * a ^ 3)).neg.congr_deriv ?_
      simp only [star, ← haa]
      field_simp)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hr.1]
      exact (by fun_prop : Continuous fun t : ℝ => 4 * π * t ^ 2).continuousOn.mul hρc)
  rw [Star.mass, h]
  simp [S.w_zero]

/-- **The polytrope is in hydrostatic equilibrium.** -/
theorem isInEquilibrium_star : (S.star hn hK hG hρ).IsInEquilibrium G := by
  intro r hr
  have hm := S.mass_star hn hK hG hρ (Ioo_subset_Icc_self hr)
  set a := lengthUnit n K G ρc with haa
  have ha : 0 < a := lengthUnit_pos hn hK hG hρ
  have hr2 : r < a * S.ξ₁ := hr.2
  have hra : r / a ∈ Ioo 0 S.ξ₁ := ⟨div_pos hr.1 ha, (div_lt_iff₀' ha).2 hr2⟩
  have h := ((((S.solves _ hra).1.comp r ((hasDerivAt_id r).div_const a)).rpow_const
    (p := n + 1) (Or.inr (by linarith))).const_mul (K * ρc ^ (1 + 1 / n)))
  refine h.congr_deriv ?_
  have hsq : a ^ 2 * (4 * π * G) = (n + 1) * K * ρc ^ (1 / n - 1) := by
    have := Real.pi_pos.ne'
    have := hG.ne'
    rw [haa, lengthUnit_sq hn hK hG hρ]
    field_simp
  have hpow : ρc ^ (1 + 1 / n) = ρc ^ 2 * ρc ^ (1 / n - 1) := by
    rw [← Real.rpow_natCast ρc 2, ← Real.rpow_add hρ]
    push_cast
    ring_nf
  rw [hm]
  simp only [star, ← haa, Function.comp_apply, id_eq, add_sub_cancel_right, hpow]
  have hr0 := hr.1.ne'
  have ha0 := ha.ne'
  generalize ρc ^ (1 / n - 1) = q at hsq ⊢
  field_simp
  linear_combination -(S.w (r / a) * S.θ (r / a) ^ n) * hsq

/-- The density of a polytrope does not increase outwards. -/
theorem antitoneOn_density_star :
    AntitoneOn (S.star hn hK hG hρ).density (Icc 0 (S.star hn hK hG hρ).R) := by
  have hw : ∀ ξ ∈ Icc 0 S.ξ₁, S.w ξ ≤ 0 := by
    have h : AntitoneOn S.w (Icc 0 S.ξ₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) S.continuousOn_w
        (f' := fun ξ => -(ξ ^ 2 * S.θ ξ ^ n)) (fun ξ hξ => ?_) fun ξ hξ => ?_
      · rw [interior_Icc] at hξ ⊢
        exact (S.solves ξ hξ).2.hasDerivWithinAt
      · rw [interior_Icc] at hξ
        have := S.θ_nonneg ξ (Ioo_subset_Icc_self hξ)
        exact neg_nonpos.2 (by positivity)
    intro ξ hξ
    exact (h (left_mem_Icc.2 S.ξ₁_pos.le) hξ hξ.1).trans_eq S.w_zero
  have hθ : AntitoneOn S.θ (Icc 0 S.ξ₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) S.continuousOn_θ
      (f' := fun ξ => S.w ξ / ξ ^ 2) (fun ξ hξ => ?_) fun ξ hξ => ?_
    · rw [interior_Icc] at hξ ⊢
      exact (S.solves ξ hξ).1.hasDerivWithinAt
    · rw [interior_Icc] at hξ
      exact div_nonpos_of_nonpos_of_nonneg (hw ξ (Ioo_subset_Icc_self hξ)) (sq_nonneg _)
  intro r hr t ht hrt
  have ha := lengthUnit_pos hn hK hG hρ
  have h := hθ (S.mapsTo_div ha hr) (S.mapsTo_div ha ht) (div_le_div_of_nonneg_right hrt ha.le)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (S.θ_nonneg _ (S.mapsTo_div ha ht)) h hn.le) hρ.le

/-! ### Mass and radius -/

/-- The radius is `a ξ₁`, the mass `-4π ρ_c a³ w(ξ₁)`. -/
theorem totalMass_star : (S.star hn hK hG hρ).totalMass
    = -(4 * π * ρc * lengthUnit n K G ρc ^ 3 * S.w S.ξ₁) := by
  have h := S.mass_star hn hK hG hρ (right_mem_Icc.2 (S.star hn hK hG hρ).R_pos.le)
  have e : (S.star hn hK hG hρ).R / lengthUnit n K G ρc = S.ξ₁ :=
    mul_div_cancel_left₀ _ (lengthUnit_pos hn hK hG hρ).ne'
  rw [Star.totalMass, h, e]

/-- **For `n = 3` the mass does not depend on the central density**:
`M = -4π (K/(πG))^{3/2} w(ξ₁)`. -/
theorem totalMass_star_three (S : LaneEmdenSolution 3) :
    (S.star three_pos hK hG hρ).totalMass = -(4 * π * √(K / (π * G)) ^ 3 * S.w S.ξ₁) := by
  have ha : lengthUnit 3 K G ρc = √(K / (π * G)) * ρc ^ (-(1 / 3) : ℝ) := by
    have h : ρc ^ (1 / 3 - 1 : ℝ) = (ρc ^ (-(1 / 3) : ℝ)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hρ.le]
      norm_num
    have e : (3 + 1) * K * ρc ^ (1 / 3 - 1 : ℝ) / (4 * π * G)
        = K / (π * G) * (ρc ^ (-(1 / 3) : ℝ)) ^ 2 := by
      rw [h]
      have := Real.pi_pos.ne'
      have := hG.ne'
      field_simp
      ring
    rw [lengthUnit, e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h1 : (ρc ^ (-(1 / 3) : ℝ)) ^ 3 = ρc⁻¹ := by
    rw [← Real.rpow_mul_natCast hρ.le, ← Real.rpow_neg_one]
    norm_num
  rw [S.totalMass_star, ha, mul_pow, h1]
  have := hρ.ne'
  field_simp

/-- **For `n = 3/2`, `M R³` does not depend on the central density**, so `R ∝ M^{-1/3}`. -/
theorem totalMass_mul_R_pow_star (S : LaneEmdenSolution (3 / 2)) :
    (S.star (by norm_num) hK hG hρ).totalMass * (S.star (by norm_num) hK hG hρ).R ^ 3
      = -(4 * π * (5 * K / (8 * π * G)) ^ 3 * S.ξ₁ ^ 3 * S.w S.ξ₁) := by
  set a := lengthUnit (3 / 2) K G ρc with haa
  have h1 : (ρc ^ (-(1 / 3) : ℝ)) ^ 3 = ρc⁻¹ := by
    rw [← Real.rpow_mul_natCast hρ.le, ← Real.rpow_neg_one]
    norm_num
  have h : (0 : ℝ) < 3 / 2 := by norm_num
  have ha : a ^ 2 = 5 * K / (8 * π * G) * ρc ^ (-(1 / 3) : ℝ) := by
    rw [haa, lengthUnit_sq h hK hG hρ, show (1 / (3 / 2) - 1 : ℝ) = -(1 / 3) by norm_num]
    ring
  have ha6 : a ^ 6 = (5 * K / (8 * π * G)) ^ 3 * ρc⁻¹ := by
    rw [show a ^ 6 = (a ^ 2) ^ 3 by ring, ha, mul_pow, h1]
  have hR : (S.star h hK hG hρ).R = a * S.ξ₁ := rfl
  rw [S.totalMass_star, ← haa, hR]
  have e : -(4 * π * ρc * a ^ 3 * S.w S.ξ₁) * (a * S.ξ₁) ^ 3
      = -(4 * π * ρc * a ^ 6 * S.ξ₁ ^ 3 * S.w S.ξ₁) := by ring
  rw [e, ha6]
  have := hρ.ne'
  field_simp

end LaneEmdenSolution

end PhysicsMath.Astrophysics.StellarStructure
