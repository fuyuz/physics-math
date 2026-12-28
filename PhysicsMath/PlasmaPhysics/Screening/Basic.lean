module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Electromagnetism.Electrostatics.Spherical
public import PhysicsMath.Mathematics.RadialLaplacianPointwise

/-!
# Debye screening

Charges that can move are pushed by the potential of a charge into a cloud that shields it. In
thermal equilibrium at the temperature `T` the density of the species `s` in a potential `φ` is
`n_s e^{-q_s φ/T}`. For small `q_s φ/T` Poisson's equation becomes
`Δφ = φ/λ²`, `1/λ² = ∑_s n_s q_s²/T`,
and a point charge `q` has the potential `q e^{-r/λ}/(4πr)`: the charge is screened completely
beyond the **Debye length** `λ`.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Boltzmann distribution in the mean potential**: the density of each species is
  `n_s e^{-q_s φ/T}` with the potential `φ` of all charges together. This mean-field approximation
  neglects the correlations between the particles; it is good if many particles are in a sphere of
  radius `λ`.
- Poisson's equation `-Δφ = ρ` of electrostatics (Heaviside–Lorentz units, `k_B = 1`).
- **Linearization** for `|q_s φ| ≪ T`; near the point charge it fails.

## Main definitions
- `mobileChargeDensity n q T φ`: `∑_s n_s q_s e^{-q_s φ/T}`
- `debyeInvSq n q T`: `1/λ² = ∑_s n_s q_s²/T`
- `debyePotential q lam x`: `q e^{-|x|/λ}/(4π|x|)`
- `sphereFlux E r`: the flux of `E` through the sphere of radius `r` around the origin

## Main results
- `hasDerivAt_mobileChargeDensity`, `mobileChargeDensity_zero`: **the linearization**
- `laplacian_debyePotential`: `Δφ = φ/λ²` away from the charge
- `tendsto_sphereFlux_debyePotential`: the flux of `-∇φ` through a small sphere tends to `q`
- `exists_eq_debyePotential_of_isRadial`: **every radial solution that vanishes at infinity is one
  of these**
- `integral_induced_charge`: **the induced charge is `-q`**

## Not covered
- Correlations between the particles, strongly coupled and quantum plasmas, moving charges.
- The nonlinear equation of Poisson and Boltzmann.

## References
- P. Debye, E. Hückel, *Zur Theorie der Elektrolyte. I*, Phys. Z. **24**, 185 (1923)
-/

@[expose] public section

open MeasureTheory Filter Set Metric PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology Real

namespace PhysicsMath.PlasmaPhysics

/-! ### The linearization -/

variable {ι : Type*} [Fintype ι]

/-- The charge density `∑_s n_s q_s e^{-q_s φ/T}` of the mobile charges in the potential `φ`. -/
noncomputable def mobileChargeDensity (n q : ι → ℝ) (T φ : ℝ) : ℝ :=
  ∑ s, n s * q s * Real.exp (-(q s * φ / T))

/-- The inverse square `1/λ² = ∑_s n_s q_s²/T` of the Debye length. -/
noncomputable def debyeInvSq (n q : ι → ℝ) (T : ℝ) : ℝ :=
  (∑ s, n s * q s ^ 2) / T

/-- A neutral plasma has no charge density where there is no potential. -/
theorem mobileChargeDensity_zero {n q : ι → ℝ} (T : ℝ) (h : ∑ s, n s * q s = 0) :
    mobileChargeDensity n q T 0 = 0 := by
  simp [mobileChargeDensity, h]

/-- **The linearized charge density**: the derivative at `φ = 0` is `-1/λ²`. -/
theorem hasDerivAt_mobileChargeDensity (n q : ι → ℝ) (T : ℝ) :
    HasDerivAt (mobileChargeDensity n q T) (-debyeInvSq n q T) 0 := by
  have h : ∀ s ∈ Finset.univ, HasDerivAt (fun φ => n s * q s * Real.exp (-(q s * φ / T)))
      (n s * q s * -(q s / T)) 0 := by
    intro s _
    have h1 : HasDerivAt (fun φ : ℝ => -(q s * φ / T)) (-(q s / T)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (q s)).div_const T).fun_neg
    simpa using h1.exp.const_mul (n s * q s)
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  rw [debyeInvSq, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-! ### The screened potential of a point charge -/

/-- The **screened Coulomb potential** `q e^{-r/λ}/(4πr)` of a point charge. -/
noncomputable def debyePotential (q lam : ℝ) (x : Space) : ℝ :=
  q * Real.exp (-radius x / lam) / (4 * π * radius x)

variable {q lam r : ℝ} {x : Space}

/-- The radial profile `A e^{-r/λ}/r` and its two derivatives. -/
private theorem hasDerivAt_profile (A lam : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r => A * (Real.exp (-r / lam) / r))
        (-(A * Real.exp (-r / lam) * (1 / (lam * r) + 1 / r ^ 2))) r ∧
      HasDerivAt (fun r => -(A * Real.exp (-r / lam) * (1 / (lam * r) + 1 / r ^ 2)))
        (A * Real.exp (-r / lam) * (1 / (lam ^ 2 * r) + 2 / (lam * r ^ 2) + 2 / r ^ 3)) r := by
  have he : HasDerivAt (fun r => Real.exp (-r / lam)) (Real.exp (-r / lam) * (-1 / lam)) r :=
    ((hasDerivAt_neg' r).div_const lam).exp
  have h1 : HasDerivAt (fun r : ℝ => r⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have h2 : HasDerivAt (fun r : ℝ => (r ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
    simpa using (hasDerivAt_pow 2 r).fun_inv (pow_ne_zero 2 hr)
  constructor
  · refine ((he.mul h1).const_mul A).congr_deriv ?_
    ring
  · have h3 : (fun r : ℝ => -(A * Real.exp (-r / lam) * (1 / (lam * r) + 1 / r ^ 2)))
        = fun r : ℝ => -(A * Real.exp (-r / lam) * (lam⁻¹ * r⁻¹ + (r ^ 2)⁻¹)) := by
      funext s
      rw [one_div, one_div, mul_inv]
    rw [h3]
    refine (((he.const_mul A).mul ((h1.const_mul lam⁻¹).add h2)).fun_neg).congr_deriv ?_
    have h4 : -(2 * r) / (r ^ 2) ^ 2 = -2 * r⁻¹ ^ 3 := by field_simp
    rw [h4]
    simp only [Pi.add_apply, div_eq_mul_inv, mul_inv, ← inv_pow]
    ring

private theorem debyePotential_eq (q lam : ℝ) :
    debyePotential q lam
      = fun x => (fun r => q / (4 * π) * (Real.exp (-r / lam) / r)) (radius x) := by
  funext x
  simp only [debyePotential]
  ring

/-- **The screened potential solves `Δφ = φ/λ²`** away from the charge. -/
theorem laplacian_debyePotential (q lam : ℝ) (hx : x ≠ 0) :
    laplacian (debyePotential q lam) x = debyePotential q lam x / lam ^ 2 := by
  have hr := radius_pos hx
  rw [debyePotential_eq, laplacian_comp_radius (u := fun r => q / (4 * π)
      * (Real.exp (-r / lam) / r)) hx
    ((eventually_ne_nhds hr.ne').mono fun s hs => (hasDerivAt_profile _ lam hs).1)
    (hasDerivAt_profile _ lam hr.ne').2]
  have := hr.ne'
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
    ring
  · field_simp
    ring

/-! ### The flux -/

/-- The **flux** of the field `E` outwards through the sphere of radius `r` around the origin. -/
noncomputable def sphereFlux (E : Space → Space) (r : ℝ) : ℝ :=
  ∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    (∑ i, E (r • WithLp.ofLp n.1) i * n.1 i) * r ^ 2 ∂(volume.toSphere)

/-- The flux of `-∇u(|x|)` is `-4π r² u'(r)`. -/
theorem sphereFlux_negGrad_radial {u : ℝ → ℝ} {a : ℝ} (hr : 0 < r) (hu : HasDerivAt u a r) :
    sphereFlux (negGrad fun x => u (radius x)) r = -(4 * π * r ^ 2 * a) := by
  have h : ∀ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∑ i, negGrad (fun x => u (radius x)) (r • WithLp.ofLp n.1) i * n.1 i) * r ^ 2
        = -a * r ^ 2 := by
    intro n
    have hn : radius (WithLp.ofLp n.1) = 1 := by
      rw [radius_eq_norm, WithLp.toLp_ofLp]
      exact mem_sphere_zero_iff_norm.1 n.2
    have hrn : radius (r • WithLp.ofLp n.1) = r := by
      rw [radius_smul, hn, mul_one, abs_of_pos hr]
    have h0 : r • WithLp.ofLp n.1 ≠ 0 := fun h0 => hr.ne' (by rw [← hrn, h0, radius_zero])
    have hsq : ∑ i, n.1 i ^ 2 = 1 := by
      have h1 := radius_sq (WithLp.ofLp n.1)
      rw [hn, one_pow] at h1
      exact h1.symm
    have hg : ∀ i, negGrad (fun x => u (radius x)) (r • WithLp.ofLp n.1) i * n.1 i
        = -a * n.1 i ^ 2 := by
      intro i
      rw [negGrad, partialDeriv_comp_radius h0 (by rwa [hrn]), hrn, Pi.smul_apply, smul_eq_mul]
      field_simp
    simp only [hg, ← Finset.mul_sum, hsq, mul_one]
  have harea : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ = 4 * π := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_def,
      EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
    push_cast
    ring
  rw [sphereFlux, integral_congr_ae (ae_of_all _ h), integral_const, harea, smul_eq_mul]
  ring

/-- **The charge at the origin is `q`**: the flux of `-∇φ` through a small sphere tends to `q`. -/
theorem tendsto_sphereFlux_debyePotential (q lam : ℝ) :
    Tendsto (sphereFlux (negGrad (debyePotential q lam))) (𝓝[>] 0) (𝓝 q) := by
  have h : ∀ r : ℝ, 0 < r → sphereFlux (negGrad (debyePotential q lam)) r
      = q * Real.exp (-r / lam) * (r / lam + 1) := by
    intro r hr
    rw [debyePotential_eq, sphereFlux_negGrad_radial (u := fun r => q / (4 * π)
      * (Real.exp (-r / lam) / r)) hr (hasDerivAt_profile _ lam hr.ne').1]
    have := hr.ne'
    have := Real.pi_pos.ne'
    field_simp
  have hc : Continuous fun r : ℝ => q * Real.exp (-r / lam) * (r / lam + 1) := by fun_prop
  have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one, zero_add] at h0
  exact h0.congr' (eventually_nhdsWithin_of_forall fun r hr => (h r hr).symm)

/-! ### All radial solutions -/

/-- A solution of `w'' = κ² w` on `r > 0` with `w(r)/r → 0` is a multiple of `e^{-κr}`. -/
private theorem eq_mul_exp_of_deriv_deriv {w w' : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt w (w' r) r)
    (hw' : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt w' (κ ^ 2 * w r) r)
    (hlim : Tendsto (fun r => w r / r) atTop (𝓝 0)) :
    ∃ A, ∀ r ∈ Ioi (0 : ℝ), w r = A * Real.exp (-(κ * r)) := by
  have he : ∀ c r : ℝ, HasDerivAt (fun r => Real.exp (c * r)) (Real.exp (c * r) * c) r :=
    fun c r => by simpa using ((hasDerivAt_id' r).const_mul c).exp
  -- two first integrals
  have hconst : ∀ f : ℝ → ℝ, (∀ r ∈ Ioi (0 : ℝ), HasDerivAt f 0 r) →
      ∃ C, ∀ r ∈ Ioi (0 : ℝ), f r = C := fun f hf =>
    isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr => (hf r hr).differentiableAt.differentiableWithinAt) fun r hr => (hf r hr).deriv
  obtain ⟨C, hC⟩ := hconst (fun r => (w' r + κ * w r) * Real.exp (-κ * r)) fun r hr => by
    refine (((hw' r hr).add ((hw r hr).const_mul κ)).mul (he (-κ) r)).congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  obtain ⟨D, hD⟩ := hconst (fun r => (w' r - κ * w r) * Real.exp (κ * r)) fun r hr => by
    refine (((hw' r hr).sub ((hw r hr).const_mul κ)).mul (he κ r)).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have h1 : ∀ r : ℝ, Real.exp (κ * r) * Real.exp (-(κ * r)) = 1 := fun r => by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsol : ∀ r ∈ Ioi (0 : ℝ),
      2 * κ * w r = C * Real.exp (κ * r) - D * Real.exp (-(κ * r)) := by
    intro r hr
    have a := hC r hr
    have b := hD r hr
    simp only [neg_mul] at a
    linear_combination Real.exp (κ * r) * a - Real.exp (-(κ * r)) * b
      - (w' r + κ * w r - (w' r - κ * w r)) * h1 r
  -- the growing exponential is excluded
  have hC0 : C = 0 := by
    have hg : Tendsto (fun r => Real.exp (κ * r) / r) atTop atTop := by
      have h := tendsto_exp_mul_div_rpow_atTop 1 κ hκ
      simpa using h
    have hz : Tendsto (fun r => C / r * Real.exp (κ * r)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun r : ℝ => D * Real.exp (-(κ * r)) / r) atTop (𝓝 0) :=
        ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hκ)).const_mul D).div_atTop tendsto_id
      have h3 := (hlim.const_mul (2 * κ)).add h2
      rw [mul_zero, add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [← mul_div_assoc, hsol r hr]
      ring
    by_contra hC0
    have h4 := (tendsto_norm_atTop_atTop.comp hg).const_mul_atTop (norm_pos_iff.2 hC0)
    refine not_tendsto_atTop_of_tendsto_nhds (a := 0) ?_ h4
    have h5 := hz.norm
    rw [norm_zero] at h5
    refine h5.congr fun r => ?_
    rw [Function.comp_apply, ← norm_mul]
    congr 1
    ring
  refine ⟨-D / (2 * κ), fun r hr => ?_⟩
  have := hsol r hr
  rw [hC0, zero_mul, zero_sub] at this
  field_simp
  linear_combination this

/-- **Every radial solution of `Δφ = φ/λ²` that tends to zero at infinity** is the screened
potential of a point charge. -/
theorem exists_eq_debyePotential_of_isRadial {φ : Space → ℝ} (hlam : 0 < lam) (hrad : IsRadial φ)
    (hφ : ContDiffOn ℝ 2 φ {0}ᶜ) (heq : ∀ x ≠ 0, laplacian φ x = φ x / lam ^ 2)
    (hlim : Tendsto φ (cocompact Space) (𝓝 0)) :
    ∃ q, ∀ x ≠ 0, φ x = debyePotential q lam x := by
  set u : ℝ → ℝ := fun r => φ (Pi.single 0 r) with hu
  have hφu : ∀ x, φ x = u (radius x) := fun x =>
    hrad _ _ (radius_single _ (radius_nonneg x)).symm
  have hsingle : ∀ r : ℝ, 0 < r → (Pi.single 0 r : Space) ≠ 0 := fun r hr h => by
    have := radius_single r hr.le
    rw [h, radius_zero] at this
    exact hr.ne this
  have huC : ContDiffOn ℝ 2 u (Ioi 0) :=
    hφ.comp (contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 0).contDiffOn
      fun r hr => hsingle r hr
  have hu1 : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt u (deriv u r) r := fun r hr =>
    ((huC.differentiableOn two_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  have hu2 : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (deriv u) (deriv (deriv u) r) r := fun r hr =>
    (((huC.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  -- the radial equation
  have hode : ∀ r ∈ Ioi (0 : ℝ), deriv (deriv u) r + 2 * deriv u r / r = u r / lam ^ 2 := by
    intro r hr
    have h1 := heq _ (hsingle r hr)
    have h2 : φ = fun x => u (radius x) := funext hφu
    have h3 := radius_single r (le_of_lt hr)
    conv_lhs at h1 => rw [h2]
    rw [laplacian_comp_radius (hsingle r hr) (u' := deriv u) (a := deriv (deriv u) r)
      (by
        rw [h3]
        filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs using hu1 s hs)
      (by rw [h3]; exact hu2 r hr), h3, hφu, h3] at h1
    norm_num at h1
    exact h1
  have hw : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r => r * u r) (u r + r * deriv u r) r :=
    fun r hr => ((hasDerivAt_id' r).mul (hu1 r hr)).congr_deriv (by ring)
  have hw' : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r => u r + r * deriv u r)
      ((1 / lam) ^ 2 * (r * u r)) r := by
    intro r hr
    refine ((hu1 r hr).add ((hasDerivAt_id' r).mul (hu2 r hr))).congr_deriv ?_
    have hr0 : r ≠ 0 := ne_of_gt hr
    have h := hode r hr
    have h' : deriv (deriv u) r = u r / lam ^ 2 - 2 * deriv u r / r := by linear_combination h
    rw [h']
    field_simp
    ring
  have hulim : Tendsto (fun r => r * u r / r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (Pi.single 0 r : Space)) atTop (cocompact Space) := by
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : Space) ?_
      refine tendsto_atTop_mono' _ ?_ tendsto_id
      filter_upwards [eventually_ge_atTop 0] with r hr
      rw [dist_zero_right, Pi.norm_single, Real.norm_of_nonneg hr, id]
    refine (hlim.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [mul_div_cancel_left₀ _ hr.ne', Function.comp_apply]
  obtain ⟨A, hA⟩ := eq_mul_exp_of_deriv_deriv (one_div_pos.2 hlam) hw hw' hulim
  refine ⟨4 * π * A, fun x hx => ?_⟩
  have hr := radius_pos hx
  have h := hA (radius x) hr
  have he : -(1 / lam * radius x) = -(radius x / lam) := by ring
  rw [he] at h
  rw [hφu, debyePotential, neg_div]
  have := hr.ne'
  have := Real.pi_pos.ne'
  field_simp
  linear_combination h

/-! ### The induced charge -/

/-- **The charge is screened completely**: the induced charge density `-φ/λ²` is integrable and its
integral is `-q`. -/
theorem integral_induced_charge (q : ℝ) (hlam : 0 < lam) :
    Integrable (fun x => -(debyePotential q lam x / lam ^ 2)) ∧
      ∫ x, -(debyePotential q lam x / lam ^ 2) = -q := by
  set g : ℝ → ℝ := fun r => -(q * Real.exp (-r / lam) / (4 * π * r) / lam ^ 2) with hg
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : Space → EuclideanSpace ℝ (Fin 3)) :=
    (MeasurableEquiv.toLp 2 Space).measurableEmbedding
  have h1 : (fun x : Space => -(debyePotential q lam x / lam ^ 2))
      = (fun y : EuclideanSpace ℝ (Fin 3) => g ‖y‖) ∘ WithLp.toLp 2 := by
    funext x
    simp only [hg, Function.comp_apply, debyePotential, radius_eq_norm]
  -- the radial integrand
  have h3 : EqOn (fun r => r ^ 2 • g r) (fun r => -(q / (4 * π * lam ^ 2))
      * (r ^ ((2 : ℝ) - 1) * Real.exp (-(lam⁻¹ * r)))) (Ioi 0) := by
    intro r (hr : 0 < r)
    have h4 : -(lam⁻¹ * r) = -r / lam := by ring
    have h5 : (2 : ℝ) - 1 = 1 := by norm_num
    have := hr.ne'
    simp only [hg, smul_eq_mul, h4, h5, Real.rpow_one]
    field_simp
  have h6 : ∫ r in Ioi (0 : ℝ), r ^ ((2 : ℝ) - 1) * Real.exp (-(lam⁻¹ * r)) = lam ^ 2 := by
    have h8 : Real.Gamma 2 = 1 := by norm_num
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos (inv_pos.2 hlam), h8, one_div, inv_inv,
      Real.rpow_two, mul_one]
  have h2 : ∫ r in Ioi (0 : ℝ), r ^ 2 • g r = -(q / (4 * π)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi h3, integral_const_mul, h6]
    field_simp
  have hint : Integrable fun y : EuclideanSpace ℝ (Fin 3) => g ‖y‖ := by
    refine (integrable_fun_norm_addHaar volume (f := g)).2 ?_
    rw [finrank_euclideanSpace_fin]
    have h7 : IntegrableOn (fun r => r ^ ((2 : ℝ) - 1) * Real.exp (-(lam⁻¹ * r))) (Ioi 0) :=
      Integrable.of_integral_ne_zero (by rw [h6]; positivity)
    exact IntegrableOn.congr_fun (Integrable.const_mul h7 _) h3.symm measurableSet_Ioi
  refine ⟨h1 ▸ (hmp.integrable_comp_emb hemb).2 hint, ?_⟩
  rw [h1]
  simp only [Function.comp_def]
  rw [hmp.integral_comp hemb fun y => g ‖y‖, integral_fun_norm_addHaar,
    finrank_euclideanSpace_fin, measureReal_def, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [show (3 - 1) = 2 from rfl, h2, nsmul_eq_mul, smul_eq_mul]
  have := Real.pi_pos.ne'
  push_cast
  field_simp

end PhysicsMath.PlasmaPhysics
