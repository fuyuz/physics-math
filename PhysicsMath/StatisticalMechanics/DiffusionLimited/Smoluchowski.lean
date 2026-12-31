module

public import PhysicsMath.Mathematics.ErrorFunctionCalculus
public import PhysicsMath.Mathematics.RadialLaplacianPointwise
public import PhysicsMath.StatisticalMechanics.DiffusionLimited.Debye

/-!
# Reactions limited by diffusion: Smoluchowski

Particles with the density `c₀` far away react on contact with a ball of the radius `a`. In the
stationary state `c = c₀(1 - a/r)`, and the rate is `4πDa c₀`: proportional to the radius of the
ball, not to its surface. If the density is `c₀` everywhere outside at the start, then
`c = c₀(1 - (a/r)(1 - erf((r - a)/√(4Dt))))`, and the rate is `4πDa c₀(1 + a/√(πDt))`. A ball
that reacts with a finite rate `k_a` (Collins and Kimball): `c₀/k = 1/(4πDa) + 1/k_a`.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **The equation of diffusion** outside the ball, with particles that do not act on each other; the
  ball at rest (for two diffusing partners, `D` and `a` are the sums).
- **The absorbing ball** (`c(a) = 0`), an **input**, or the boundary condition `k = k_a c(a)`.

## Main definitions
- `smoluchowskiDensity`, `transientDensity`

## Main results
- `laplacian_smoluchowskiDensity`: the stationary density is harmonic in `ℝ³`
- `isRadialProfile_smoluchowskiDensity`, `IsRadialProfile.smoluchowski`: **the rate `4πDac₀`**,
  existence and uniqueness
- `IsRadialProfile.collins_kimball`, `isRadialProfile_collinsKimball`: **the resistances add**
- `hasDerivAt_transientDensity_time`: the equation of diffusion in `ℝ³`
- `transientDensity_surface`, `tendsto_transientDensity_initial`,
  `tendsto_transientDensity_far`: the conditions
- `hasDerivAt_transientDensity_surface_flux`: **the time-dependent rate**

## Not covered
The uniqueness of the time-dependent solution.

## References
- M. v. Smoluchowski, *Versuch einer mathematischen Theorie der Koagulationskinetik kolloider
  Lösungen*, Z. Phys. Chem. **92U**, 129 (1918), doi 10.1515/zpch-1918-9209
- F. C. Collins, G. E. Kimball, *Diffusion-controlled reaction rates*, J. Colloid Sci. **4**, 425
  (1949), doi 10.1016/0095-8522(49)90023-9
-/

@[expose] public section

open Real Set Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.DiffusionLimited

variable {D a c₀ k ka t r : ℝ} {c c' : ℝ → ℝ} {x : Fin 3 → ℝ}

/-! ### The stationary state -/

/-- **The stationary density** `c₀(1 - a/r)` around an absorbing ball. -/
noncomputable def smoluchowskiDensity (a c₀ r : ℝ) : ℝ := c₀ * (1 - a / r)

private theorem hasDerivAt_smoluchowskiDensity (a c₀ : ℝ) (hr : r ≠ 0) :
    HasDerivAt (smoluchowskiDensity a c₀) (c₀ * a / r ^ 2) r := by
  refine ((((hasDerivAt_const r a).div (hasDerivAt_id r) hr).const_sub 1).const_mul
    c₀).congr_deriv ?_
  simp only [id_eq]
  ring

/-- **The stationary density is harmonic** in `ℝ³` away from the centre. -/
theorem laplacian_smoluchowskiDensity (hx : x ≠ 0) (a c₀ : ℝ) :
    laplacian (fun y => smoluchowskiDensity a c₀ (radius y)) x = 0 := by
  have hr : radius x ≠ 0 := (radius_pos hx).ne'
  have h2 : HasDerivAt (fun r => c₀ * a / r ^ 2) (-(2 * c₀ * a) / radius x ^ 3) (radius x) := by
    refine (((hasDerivAt_const (radius x) (c₀ * a)).div ((hasDerivAt_id (radius x)).pow 2)
      (pow_ne_zero 2 hr))).congr_deriv ?_
    simp only [Pi.pow_apply, id_eq]
    field_simp
    ring
  rw [laplacian_comp_radius (u' := fun r => c₀ * a / r ^ 2) hx _ h2]
  · push_cast
    field_simp
    ring
  · filter_upwards [isOpen_ne.mem_nhds hr] with s hs using hasDerivAt_smoluchowskiDensity a c₀ hs

/-- **Existence**: the density `c₀(1 - a/r)` is stationary with the flux `4πDac₀`. -/
theorem isRadialProfile_smoluchowskiDensity (ha : 0 < a) (D c₀ : ℝ) :
    IsRadialProfile D a c₀ (4 * π * D * a * c₀) (fun _ => 0) (fun _ => 0)
      (smoluchowskiDensity a c₀) (fun r => c₀ * a / r ^ 2) where
  continuousOn_potential := continuousOn_const
  continuousOn_density := fun r hr => (hasDerivAt_smoluchowskiDensity a c₀
    (ha.trans_le hr).ne').continuousAt.continuousWithinAt
  hasDerivAt_potential := fun r _ => hasDerivAt_const r 0
  hasDerivAt_density := fun r hr => hasDerivAt_smoluchowskiDensity a c₀ (ha.trans hr).ne'
  flux := fun r hr => by
    have : r ≠ 0 := (ha.trans hr).ne'
    field_simp
    ring
  potential_far := tendsto_const_nhds
  far := by
    have h : Tendsto (fun r : ℝ => c₀ * (1 - a / r)) atTop (𝓝 (c₀ * (1 - 0))) :=
      ((tendsto_const_nhds.div_atTop tendsto_id).const_sub 1).const_mul c₀
    rwa [sub_zero, mul_one] at h

/-- **Smoluchowski's rate**: without a force, the stationary rate of an absorbing ball is
`4πDac₀`, and the density is `c₀(1 - a/r)`. -/
theorem IsRadialProfile.smoluchowski (h : IsRadialProfile D a c₀ k (fun _ => 0) (fun _ => 0) c c')
    (ha : 0 < a) (hD : D ≠ 0) (hb : c a = 0) :
    k = 4 * π * D * a * c₀ ∧ EqOn c (smoluchowskiDensity a c₀) (Ici a) := by
  have hk : k = 4 * π * D * a * c₀ := by
    rw [h.rate_eq_of_absorbing ha hD hb, integral_sinkWeight_zero ha, div_inv_eq_mul]
    ring
  refine ⟨hk, fun r hr => ?_⟩
  have e := h.mul_exp_sub_eq ha hD hr
  have hI : ∫ s in a..r, sinkWeight (fun _ => 0) s = a⁻¹ - r⁻¹ := by
    have hint := integrableOn_sinkWeight (U := fun _ => 0) ha continuousOn_const
      tendsto_const_nhds
    rw [← integral_sinkWeight_zero ha, ← integral_sinkWeight_zero (ha.trans_le hr),
      ← intervalIntegral.integral_Ioi_sub_Ioi hint hr]
  rw [exp_zero, mul_one, mul_one, hb, sub_zero, hI, hk] at e
  have := pi_ne_zero
  have : r ≠ 0 := (ha.trans_le hr).ne'
  have := ha.ne'
  rw [e, smoluchowskiDensity]
  field_simp

/-- **Collins and Kimball**: for a ball that takes particles with the rate `k = k_a c(a)`, the
resistances of the diffusion and of the reaction add, `c₀/k = 1/(4πDa) + 1/k_a`. -/
theorem IsRadialProfile.collins_kimball
    (h : IsRadialProfile D a c₀ k (fun _ => 0) (fun _ => 0) c c') (ha : 0 < a) (hD : D ≠ 0)
    (hka : ka ≠ 0) (hk : k ≠ 0) (hb : k = ka * c a) :
    c₀ / k = 1 / (4 * π * D * a) + 1 / ka := by
  have := pi_ne_zero
  rw [h.rate_mul_eq ha hD hka hk hb, integral_sinkWeight_zero ha, exp_zero]
  field_simp
  ring

/-- **Existence for Collins and Kimball**: `c = c₀(1 - A a/r)` with `A = k_a/(k_a + 4πDa)` is
stationary and meets the boundary condition `k = k_a c(a)`. -/
theorem isRadialProfile_collinsKimball (ha : 0 < a) (h : ka + 4 * π * D * a ≠ 0) (c₀ : ℝ) :
    ∃ c c' : ℝ → ℝ, IsRadialProfile D a c₀ (4 * π * D * a * ka * c₀ / (ka + 4 * π * D * a))
        (fun _ => 0) (fun _ => 0) c c'
      ∧ 4 * π * D * a * ka * c₀ / (ka + 4 * π * D * a) = ka * c a := by
  set A := ka / (ka + 4 * π * D * a) with hA
  have hpos := isRadialProfile_smoluchowskiDensity ha D (A * c₀)
  have e : 4 * π * D * a * (A * c₀) = 4 * π * D * a * ka * c₀ / (ka + 4 * π * D * a) := by
    rw [hA]
    ring
  refine ⟨fun r => smoluchowskiDensity a (A * c₀) r + (1 - A) * c₀,
    fun r => A * c₀ * a / r ^ 2, ?_, ?_⟩
  · exact
      { continuousOn_potential := continuousOn_const
        continuousOn_density := hpos.continuousOn_density.add continuousOn_const
        hasDerivAt_potential := hpos.hasDerivAt_potential
        hasDerivAt_density := fun r hr => (hpos.hasDerivAt_density r hr).add_const _
        flux := fun r hr => by
          have := hpos.flux r hr
          simp only [mul_zero, add_zero] at this ⊢
          rw [this, e]
        potential_far := tendsto_const_nhds
        far := by
          have := hpos.far.add_const ((1 - A) * c₀)
          rwa [show A * c₀ + (1 - A) * c₀ = c₀ by ring] at this }
  · simp only [smoluchowskiDensity, div_self ha.ne', sub_self, mul_zero, zero_add]
    rw [hA]
    field_simp
    ring

/-! ### The approach to the stationary state -/

/-- **The density after the start** `c = c₀` outside the absorbing ball:
`c₀(1 - (a/r)(1 - erf((r - a)/√(4Dt))))`. -/
noncomputable def transientDensity (D a c₀ t r : ℝ) : ℝ :=
  c₀ * (1 - a / r * (1 - erf ((r - a) / √(4 * D * t))))

/-- The radial derivative of `transientDensity`. -/
noncomputable def transientDensityDeriv (D a c₀ t r : ℝ) : ℝ :=
  c₀ * (a / r ^ 2 * (1 - erf ((r - a) / √(4 * D * t)))
    + a / r * (2 / √π * exp (-((r - a) / √(4 * D * t)) ^ 2) / √(4 * D * t)))

private theorem hasDerivAt_erf_radius (D a t r : ℝ) :
    HasDerivAt (fun r => erf ((r - a) / √(4 * D * t)))
      (2 / √π * exp (-((r - a) / √(4 * D * t)) ^ 2) / √(4 * D * t)) r := by
  refine ((hasDerivAt_erf _).comp r
    (((hasDerivAt_id r).sub_const a).div_const (√(4 * D * t)))).congr_deriv ?_
  simp only [id_eq]
  ring

/-- The radial derivative of the density. -/
theorem hasDerivAt_transientDensity_space (D a c₀ t : ℝ) (hr : r ≠ 0) :
    HasDerivAt (transientDensity D a c₀ t) (transientDensityDeriv D a c₀ t r) r := by
  refine (((((hasDerivAt_const r a).div (hasDerivAt_id r) hr).mul
    ((hasDerivAt_erf_radius D a t r).const_sub 1)).const_sub 1).const_mul c₀).congr_deriv ?_
  simp only [Pi.div_apply, id_eq, transientDensityDeriv]
  ring

private theorem hasDerivAt_transientDensityDeriv (D a c₀ t : ℝ) (hr : r ≠ 0) :
    HasDerivAt (transientDensityDeriv D a c₀ t)
      (c₀ * (-(2 * a) / r ^ 3 * (1 - erf ((r - a) / √(4 * D * t)))
        - 2 * a / r ^ 2 * (2 / √π * exp (-((r - a) / √(4 * D * t)) ^ 2) / √(4 * D * t))
        - a / r * (2 / √π * exp (-((r - a) / √(4 * D * t)) ^ 2) / √(4 * D * t))
          * (2 * ((r - a) / √(4 * D * t)) / √(4 * D * t)))) r := by
  have h1 := (hasDerivAt_const r a).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr)
  have h2 := (hasDerivAt_const r a).div (hasDerivAt_id r) hr
  have h3 := ((((((hasDerivAt_id r).sub_const a).div_const (√(4 * D * t))).pow 2).neg.exp.const_mul
    (2 / √π)).div_const (√(4 * D * t)))
  refine (((h1.mul ((hasDerivAt_erf_radius D a t r).const_sub 1)).add
    (h2.mul h3)).const_mul c₀).congr_deriv ?_
  simp only [Pi.div_apply, Pi.pow_apply, Pi.neg_apply, id_eq]
  generalize exp (-((r - a) / √(4 * D * t)) ^ 2) = E
  generalize erf ((r - a) / √(4 * D * t)) = F
  generalize √(4 * D * t) = s
  push_cast
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [div_zero, mul_zero, sub_zero, add_zero, neg_zero]
    field_simp
    ring
  · field_simp
    ring

/-- **The density obeys the equation of diffusion** `∂_t c = D Δc` in `ℝ³`. -/
theorem hasDerivAt_transientDensity_time (hD : 0 < D) (ht : 0 < t) (hx : x ≠ 0) (a c₀ : ℝ) :
    HasDerivAt (fun τ => transientDensity D a c₀ τ (radius x))
      (D * laplacian (fun y => transientDensity D a c₀ t (radius y)) x) t := by
  have hr : radius x ≠ 0 := (radius_pos hx).ne'
  rw [laplacian_comp_radius (u' := transientDensityDeriv D a c₀ t) hx
    (by filter_upwards [isOpen_ne.mem_nhds hr] with s hs
          using hasDerivAt_transientDensity_space D a c₀ t hs)
    (hasDerivAt_transientDensityDeriv D a c₀ t hr)]
  refine ((((((hasDerivAt_erf _).comp t (hasDerivAt_div_sqrt_time hD ht (radius x - a))).const_sub
    1).const_mul (a / radius x)).const_sub 1).const_mul c₀).congr_deriv ?_
  have h4 : 0 < 4 * D * t := by positivity
  have e : √(4 * D * t) ^ 2 = 4 * D * t := sq_sqrt h4.le
  have hs : √(4 * D * t) ≠ 0 := (sqrt_pos.2 h4).ne'
  simp only [transientDensityDeriv]
  generalize exp (-((radius x - a) / √(4 * D * t)) ^ 2) = E
  generalize erf ((radius x - a) / √(4 * D * t)) = F
  generalize √(4 * D * t) = s at e hs ⊢
  have hD' : D = s ^ 2 / (4 * t) := by
    rw [e]
    field_simp
  rw [hD']
  have := ht.ne'
  push_cast
  field_simp
  ring

/-- The density vanishes at the surface of the ball. -/
theorem transientDensity_surface (ha : a ≠ 0) (D c₀ t : ℝ) :
    transientDensity D a c₀ t a = 0 := by
  rw [transientDensity, sub_self, zero_div, erf_zero, sub_zero, div_self ha, one_mul, sub_self,
    mul_zero]

/-- At early times the density outside the ball is `c₀`. -/
theorem tendsto_transientDensity_initial (hD : 0 < D) (hr : a < r) (c₀ : ℝ) :
    Tendsto (fun t => transientDensity D a c₀ t r) (𝓝[>] 0) (𝓝 c₀) := by
  have h2 : Tendsto (fun t => transientDensity D a c₀ t r) (𝓝[>] 0)
      (𝓝 (c₀ * (1 - a / r * (1 - 1)))) :=
    (((tendsto_erf_div_sqrt_time hD (sub_pos.2 hr)).const_sub 1 |>.const_mul
      (a / r)).const_sub 1).const_mul c₀
  rwa [sub_self, mul_zero, sub_zero, mul_one] at h2

/-- Far away the density is `c₀`. -/
theorem tendsto_transientDensity_far (hD : 0 < D) (ht : 0 < t) (a c₀ : ℝ) :
    Tendsto (transientDensity D a c₀ t) atTop (𝓝 c₀) := by
  have hs : 0 < √(4 * D * t) := sqrt_pos.2 (by positivity)
  have h1 : Tendsto (fun r => (r - a) / √(4 * D * t)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-a) tendsto_id).atTop_div_const hs
  have h2 : Tendsto (transientDensity D a c₀ t) atTop (𝓝 (c₀ * (1 - 0 * (1 - 1)))) :=
    (((tendsto_const_nhds.div_atTop tendsto_id).mul
      ((tendsto_erf_atTop.comp h1).const_sub 1)).const_sub 1).const_mul c₀
  rwa [zero_mul, sub_zero, mul_one] at h2

/-- At long times the density tends to the stationary one. -/
theorem tendsto_transientDensity_stationary (hD : 0 < D) (a c₀ r : ℝ) :
    Tendsto (fun t => transientDensity D a c₀ t r) atTop (𝓝 (smoluchowskiDensity a c₀ r)) := by
  have h1 : Tendsto (fun t => (r - a) / √(4 * D * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp
      (tendsto_id.const_mul_atTop (mul_pos four_pos hD)))
  have h2 : Tendsto (fun t => transientDensity D a c₀ t r) atTop
      (𝓝 (c₀ * (1 - a / r * (1 - erf 0)))) :=
    ((((continuous_erf.tendsto 0).comp h1).const_sub 1 |>.const_mul (a / r)).const_sub
      1).const_mul c₀
  rwa [erf_zero, sub_zero, mul_one] at h2

/-- **The time-dependent rate**: the flux `4πa² D ∂_r c` into the ball is
`4πDac₀(1 + a/√(πDt))`. -/
theorem hasDerivAt_transientDensity_surface_flux (hD : 0 < D) (ht : 0 < t) (ha : a ≠ 0)
    (c₀ : ℝ) :
    ∃ d, HasDerivAt (transientDensity D a c₀ t) d a
      ∧ 4 * π * a ^ 2 * D * d = 4 * π * D * a * c₀ * (1 + a / √(π * D * t)) := by
  refine ⟨_, hasDerivAt_transientDensity_space D a c₀ t ha, ?_⟩
  have e : √(4 * D * t) = 2 * √(D * t) := by
    rw [mul_assoc, sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  have e' : √(π * D * t) = √π * √(D * t) := by rw [mul_assoc, sqrt_mul pi_pos.le]
  have h1 : √(D * t) ≠ 0 := (sqrt_pos.2 (mul_pos hD ht)).ne'
  have h2 : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  rw [transientDensityDeriv, sub_self, zero_div, erf_zero, e, e']
  simp only [sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, exp_zero]
  field_simp

end PhysicsMath.StatisticalMechanics.DiffusionLimited
