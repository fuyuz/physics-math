module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.ConstantOnClosedInterval

/-!
# The meniscus at a wall, and the rise in a capillary tube

The surface `z(x)` of a liquid next to a vertical plane wall at `x = 0` balances the pressure of
Laplace against that of gravity, `σ z''/(1 + z'²)^{3/2} = ρ g z`, and is flat far away. Then
`1 - 1/√(1 + z'²) = z²/(2ℓ²)` with the capillary length `ℓ = √(σ/(ρg))`, and for the contact angle
`θ ≤ π/2` the liquid rises at the wall to `z(0) = √(2(1 - sin θ)) ℓ`. In a narrow tube of the
radius `r` the energy `-2πrσ cos θ · h + πr²ρg h²/2` of a column of the height `h` is least for
the height of Jurin `h = 2σ cos θ/(ρgr)`.

## Physical assumptions
- Surface tension and hydrostatic pressure for a surface that is a graph (**inputs**), and the
  contact angle `θ` at the wall, `z'(0) = -cot θ`.
- For the tube: the column is a cylinder with the tube wetted up to the height `h`; the volume of
  the meniscus is neglected (an **approximation** for `r ≪ ℓ`).

## Main definitions
- `IsMeniscus`, `capillaryEnergy`

## Main results
- `IsMeniscus.first_integral`
- `IsMeniscus.sq_height`, `IsMeniscus.height`: **the rise at the wall**
- `isMeniscus_flat`: the flat surface for `θ = π/2`
- `capillaryEnergy_min`: **the law of Jurin**

## Not covered
The existence of the meniscus for other angles.

## References
- T. Young, *An essay on the cohesion of fluids*, Phil. Trans. R. Soc. Lond. **95**, 65 (1805)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.SoftMatter.LiquidSurfaces

variable {ℓ θ x : ℝ} {z z' : ℝ → ℝ}

/-- **The meniscus at a wall** with the capillary length `ℓ` and the contact angle `θ`:
`z''/(1 + z'²)^{3/2} = z/ℓ²` for `x > 0`, the slope `-cot θ` at the wall, and `z → 0` far away. -/
structure IsMeniscus (ℓ θ : ℝ) (z z' : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn z (Ici 0)
  continuousOn_deriv : ContinuousOn z' (Ici 0)
  hasDerivAt : ∀ x, 0 < x → HasDerivAt z (z' x) x
  equation : ∀ x, 0 < x → HasDerivAt z' (z x / ℓ ^ 2 * ((1 + z' x ^ 2) * √(1 + z' x ^ 2))) x
  angle : z' 0 = -(cos θ / sin θ)
  far : Tendsto z atTop (𝓝 0)

/-- **The first integral** of the meniscus: `z²/(2ℓ²) + 1/√(1 + z'²) = 1`. -/
theorem IsMeniscus.first_integral (h : IsMeniscus ℓ θ z z') (hx : 0 ≤ x) :
    z x ^ 2 / (2 * ℓ ^ 2) + (√(1 + z' x ^ 2))⁻¹ = 1 := by
  set F : ℝ → ℝ := fun x => z x ^ 2 / (2 * ℓ ^ 2) + (√(1 + z' x ^ 2))⁻¹ with hF
  have hpos : ∀ x, 0 < 1 + z' x ^ 2 := fun x => by positivity
  have hFc : ContinuousOn F (Ici 0) :=
    ((h.continuousOn.pow 2).div_const _).add
      (((continuousOn_const.add (h.continuousOn_deriv.pow 2)).sqrt).inv₀
        fun x _ => (sqrt_pos.2 (hpos x)).ne')
  have hconst : ∀ x, 0 ≤ x → F x = F 0 := fun x hx => by
    refine eq_left_of_hasDerivAt_zero (b := x) (hFc.mono Icc_subset_Ici_self)
      (fun y hy => ?_) ⟨hx, le_rfl⟩
    have h1 := (((h.equation y hy.1).fun_pow 2).const_add 1).sqrt (hpos y).ne'
    refine ((((h.hasDerivAt y hy.1).fun_pow 2).div_const (2 * ℓ ^ 2)).fun_add
      (h1.fun_inv (sqrt_pos.2 (hpos y)).ne')).congr_deriv ?_
    have h2 := (sqrt_pos.2 (hpos y)).ne'
    have h3 : √(1 + z' y ^ 2) ^ 2 = 1 + z' y ^ 2 := sq_sqrt (hpos y).le
    push_cast
    rw [← h3, sqrt_sq (sqrt_nonneg _)]
    ring_nf
    field_simp
    ring
  -- far away the slope is small again and again, so the constant is one
  have hF0 : F 0 = 1 := by
    have hmvt : ∀ n : ℕ, ∃ y ∈ Ioo ((n : ℝ) + 1) (n + 2), z' y = z (n + 2) - z (n + 1) := by
      intro n
      have h0 : (0 : ℝ) < n + 1 := by positivity
      obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope z z' (show (n : ℝ) + 1 < n + 2 by linarith)
        (h.continuousOn.mono fun w hw => h0.le.trans hw.1)
        fun w hw => h.hasDerivAt w (h0.trans hw.1)
      refine ⟨y, hy, ?_⟩
      rw [he, show (n : ℝ) + 2 - (n + 1) = 1 by ring, div_one]
    choose y hy hy' using hmvt
    have hn : ∀ a : ℝ, Tendsto (fun n : ℕ => (n : ℝ) + a) atTop atTop := fun a =>
      tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop
    have hytop : Tendsto y atTop atTop :=
      tendsto_atTop_mono (fun n => (hy n).1.le) (hn 1)
    have hz' : Tendsto (fun n => z' (y n)) atTop (𝓝 0) := by
      simp only [hy']
      simpa using (h.far.comp (hn 2)).sub (h.far.comp (hn 1))
    have hsqrt : Tendsto (fun n => (√(1 + z' (y n) ^ 2))⁻¹) atTop (𝓝 1) := by
      have := (((hz'.pow 2).const_add 1).sqrt).inv₀ (by norm_num)
      simpa using this
    have hlim : Tendsto (fun n => F (y n)) atTop (𝓝 1) := by
      have := (((h.far.comp hytop).pow 2).div_const (2 * ℓ ^ 2)).add hsqrt
      simpa using this
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [hytop.eventually_ge_atTop 0] with n hn0 using (hconst _ hn0).symm
  exact (hconst x hx).trans hF0

private theorem inv_sqrt_one_add_cot_sq (hθ : θ ∈ Ioo 0 π) :
    (√(1 + (-(cos θ / sin θ)) ^ 2))⁻¹ = sin θ := by
  have hs : 0 < sin θ := sin_pos_of_mem_Ioo hθ
  have h : 1 + (-(cos θ / sin θ)) ^ 2 = (sin θ)⁻¹ ^ 2 := by
    have := hs.ne'
    field_simp
    linear_combination sin_sq_add_cos_sq θ
  rw [h, sqrt_sq (inv_nonneg.2 hs.le), inv_inv]

/-- The height at the wall: `z(0)² = 2(1 - sin θ) ℓ²`. -/
theorem IsMeniscus.sq_height (h : IsMeniscus ℓ θ z z') (hℓ : ℓ ≠ 0) (hθ : θ ∈ Ioo 0 π) :
    z 0 ^ 2 = 2 * (1 - sin θ) * ℓ ^ 2 := by
  have h1 := h.first_integral le_rfl
  rw [h.angle, inv_sqrt_one_add_cot_sq hθ] at h1
  field_simp at h1
  linear_combination h1

/-- **The rise at a wall** that the liquid wets, `θ ≤ π/2`: `z(0) = √(2(1 - sin θ)) ℓ`. -/
theorem IsMeniscus.height (h : IsMeniscus ℓ θ z z') (hℓ : 0 < ℓ) (hθ : θ ∈ Ioc 0 (π / 2)) :
    z 0 = √(2 * (1 - sin θ)) * ℓ := by
  have hθ' : θ ∈ Ioo 0 π := ⟨hθ.1, hθ.2.trans_lt (half_lt_self pi_pos)⟩
  have hsq := h.sq_height hℓ.ne' hθ'
  have hs1 : 0 ≤ 2 * (1 - sin θ) := mul_nonneg zero_le_two (sub_nonneg.2 (sin_le_one θ))
  have hnonneg : 0 ≤ z 0 := by
    by_contra hneg
    rw [not_le] at hneg
    -- then `θ < π/2`, so the surface goes further down, and has a negative minimum
    have hθ2 : θ < π / 2 := by
      refine lt_of_le_of_ne hθ.2 fun h2 => ?_
      rw [h2, sin_pi_div_two, sub_self, mul_zero, zero_mul] at hsq
      exact hneg.ne (pow_eq_zero_iff two_ne_zero |>.1 hsq)
    have hslope : z' 0 < 0 := by
      rw [h.angle, neg_lt_zero]
      exact div_pos (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ2⟩)
        (sin_pos_of_mem_Ioo hθ')
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ y ∈ Ico 0 δ, z' y < 0 := by
      have h1 := (h.continuousOn_deriv 0 self_mem_Ici).eventually_lt_const hslope
      obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h1
      exact ⟨δ, hδ, fun y hy => hsub hy⟩
    have hdown : z (δ / 2) < z 0 := by
      have h2 : (0 : ℝ) < δ / 2 := half_pos hδ
      obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope z z' h2
        (h.continuousOn.mono Icc_subset_Ici_self) fun w hw => h.hasDerivAt w hw.1
      have h3 := hδ' y ⟨hy.1.le, hy.2.trans (half_lt_self hδ)⟩
      rw [he, sub_zero, div_lt_iff₀ h2, zero_mul] at h3
      linarith
    obtain ⟨R, hR⟩ := (h.far.eventually_const_lt (hdown.trans hneg)).exists_forall_of_atTop
    set b := max R δ with hb
    have hδb : δ / 2 ∈ Icc 0 b :=
      ⟨(half_pos hδ).le, (half_lt_self hδ).le.trans (le_max_right _ _)⟩
    obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_, hδb⟩
      (h.continuousOn.mono Icc_subset_Ici_self)
    have hcz : z c ≤ z (δ / 2) := hmin hδb
    have hc0 : 0 < c := by
      refine lt_of_le_of_ne hc.1 fun h0 => ?_
      rw [← h0] at hcz
      exact hcz.not_gt hdown
    have hcb : c < b := by
      refine lt_of_le_of_ne hc.2 fun h0 => ?_
      rw [h0] at hcz
      exact hcz.not_gt (hR b (le_max_left _ _))
    have hcrit : z' c = 0 :=
      (hmin.isLocalMin (Icc_mem_nhds hc0 hcb)).hasDerivAt_eq_zero (h.hasDerivAt c hc0)
    have h4 := h.first_integral hc0.le
    rw [hcrit, zero_pow two_ne_zero, add_zero, sqrt_one, inv_one] at h4
    have h5 : z c ^ 2 = 0 := by
      have h6 : z c ^ 2 / (2 * ℓ ^ 2) = 0 := by linarith
      exact (div_eq_zero_iff.1 h6).resolve_right (by positivity)
    rw [pow_eq_zero_iff two_ne_zero] at h5
    exact (hcz.trans_lt (hdown.trans hneg)).ne h5
  rw [← sqrt_sq hnonneg, hsq, sqrt_mul hs1, sqrt_sq hℓ.le]

/-- The flat surface is the meniscus for the contact angle `π/2`. -/
theorem isMeniscus_flat (ℓ : ℝ) : IsMeniscus ℓ (π / 2) (fun _ => 0) (fun _ => 0) :=
  ⟨continuousOn_const, continuousOn_const, fun x _ => hasDerivAt_const x 0,
    fun x _ => (hasDerivAt_const x (0 : ℝ)).congr_deriv (by rw [zero_div, zero_mul]),
    by rw [cos_pi_div_two, zero_div, neg_zero], tendsto_const_nhds⟩

/-! ### The capillary tube -/

/-- The energy of a column of liquid of the height `h` in a tube of the radius `r`: the gain
`2πrh σ cos θ` from wetting the wall and the potential energy `πr² ρg h²/2`. -/
noncomputable def capillaryEnergy (σ ρ g r θ h : ℝ) : ℝ :=
  -(2 * π * r * σ * cos θ) * h + π * r ^ 2 * ρ * g / 2 * h ^ 2

/-- **The law of Jurin**: the energy is least, and only there, at the height
`2σ cos θ/(ρ g r)`. -/
theorem capillaryEnergy_min {σ ρ g r : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hr : 0 < r) (θ h : ℝ) :
    capillaryEnergy σ ρ g r θ (2 * σ * cos θ / (ρ * g * r)) ≤ capillaryEnergy σ ρ g r θ h
      ∧ (capillaryEnergy σ ρ g r θ h
          = capillaryEnergy σ ρ g r θ (2 * σ * cos θ / (ρ * g * r))
        ↔ h = 2 * σ * cos θ / (ρ * g * r)) := by
  set h0 := 2 * σ * cos θ / (ρ * g * r) with hh0
  have hk : 0 < π * r ^ 2 * ρ * g / 2 := by
    have := pi_pos
    positivity
  have h1 : capillaryEnergy σ ρ g r θ h
      = capillaryEnergy σ ρ g r θ h0 + π * r ^ 2 * ρ * g / 2 * (h - h0) ^ 2 := by
    have := hρ.ne'
    have := hg.ne'
    have := hr.ne'
    simp only [capillaryEnergy, hh0]
    field_simp
    ring
  rw [h1]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hk.le (sq_nonneg _)), ?_⟩
  rw [add_eq_left, mul_eq_zero, or_iff_right hk.ne', pow_eq_zero_iff two_ne_zero, sub_eq_zero]

end PhysicsMath.SoftMatter.LiquidSurfaces
