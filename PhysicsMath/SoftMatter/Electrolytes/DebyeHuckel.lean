module

public import PhysicsMath.Mathematics.DecayingExponential
public import PhysicsMath.Mathematics.RadialIntegralThree
public import PhysicsMath.PlasmaPhysics.Screening.Basic

/-!
# An ion and its cloud: Debye and Hückel

A spherical ion of the radius `a` and the charge `q` in a solution of the permittivity `ε` that
contains mobile ions of the densities `n_i` and the charges `q_i`. In the linearized theory the
mean potential obeys `Δφ = κ² φ` outside the ion, `κ² = ∑ n_i q_i²/(εT)`. The only spherical
solution that vanishes far away and has the flux `q/ε` out of the surface of the ion is
`φ = q e^{-κ(r-a)}/(4πε(1 + κa) r)`. The cloud around the ion has the charge `-q`, and at the ion
it produces the potential `-qκ/(4πε(1 + κa))`.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Poisson and Boltzmann**: each kind of ion has the density `n_i e^{-q_i φ/T}` in the mean
  potential `φ` (a mean field **approximation** that neglects the correlations between the ions),
  in a solvent that acts only through its permittivity `ε`. Heaviside–Lorentz units, `k_B = 1`.
- **Linearization** (Debye and Hückel, an **approximation** for `|q_i φ| ≪ T`), with the
  neutrality `∑ n_i q_i = 0`.
- The other ions do not come closer to the centre than `a`, and the charge of the ion is spread
  spherically.

## Main definitions
- `inverseDebyeSq`: `κ²`
- `ionPotential`: `q e^{-κ(r-a)}/(4πε(1 + κa) r)`
- `IsIonPotential`: the boundary value problem
- `ionCloud`, `cloudPotential`

## Main results
- `hasDerivAt_mobileChargeDensity_inverseDebyeSq`: the linearization
- `isIonPotential_ionPotential`, `IsIonPotential.eqOn_ionPotential`: **existence and uniqueness**
- `integral_ionCloud`: **the charge of the cloud is `-q`**
- `cloudPotential_ionCloud`: **the potential of the cloud at the ion**

## Not covered
The nonlinear equation around a sphere, and correlations.

## References
- P. Debye, E. Hückel, *Zur Theorie der Elektrolyte. I*, Phys. Z. **24**, 185 (1923)
-/

@[expose] public section

open MeasureTheory Filter Set Metric Real PhysicsMath.Mathematics PhysicsMath.PlasmaPhysics
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology

namespace PhysicsMath.SoftMatter.Electrolytes

variable {ι : Type*} [Fintype ι] {n q : ι → ℝ} {T ε κ a Q r : ℝ} {x : Space} {φ : Space → ℝ}

/-- The square `κ² = ∑ n_i q_i²/(εT)` of the inverse of the screening length. -/
noncomputable def inverseDebyeSq (n q : ι → ℝ) (T ε : ℝ) : ℝ :=
  debyeInvSq n q T / ε

theorem inverseDebyeSq_eq (n q : ι → ℝ) (T ε : ℝ) :
    inverseDebyeSq n q T ε = (∑ i, n i * q i ^ 2) / (ε * T) := by
  rw [inverseDebyeSq, debyeInvSq, div_div, mul_comm]

/-- **The linearization**: the charge density of the ions in the potential `φ` has the derivative
`-εκ²` at `φ = 0`, so Poisson's equation `-εΔφ = ρ` becomes `Δφ = κ² φ`. -/
theorem hasDerivAt_mobileChargeDensity_inverseDebyeSq (n q : ι → ℝ) (T : ℝ) (hε : ε ≠ 0) :
    HasDerivAt (mobileChargeDensity n q T) (-(ε * inverseDebyeSq n q T ε)) 0 := by
  rw [inverseDebyeSq, mul_div_cancel₀ _ hε]
  exact hasDerivAt_mobileChargeDensity n q T

/-- The potential `Q e^{-κ(r-a)}/(4πε(1 + κa) r)` of an ion with its cloud. -/
noncomputable def ionPotential (Q κ ε a : ℝ) (x : Space) : ℝ :=
  Q * exp (-(κ * (radius x - a))) / (4 * π * ε * (1 + κ * a) * radius x)

/-- The radial profile of `ionPotential`. -/
private theorem hasDerivAt_ionProfile (Q κ ε a : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r => Q * exp (-(κ * (r - a))) / (4 * π * ε * (1 + κ * a) * r))
      (-(Q / (4 * π * ε * (1 + κ * a)) * exp (-(κ * (r - a))) * (κ * r + 1) / r ^ 2)) r := by
  have h : HasDerivAt (fun r => exp (-(κ * (r - a)))) (-κ * exp (-(κ * (r - a)))) r := by
    refine (((hasDerivAt_id' r).sub_const a).const_mul κ).fun_neg.exp.congr_deriv ?_
    ring
  have h2 := (h.fun_div (hasDerivAt_id' r) hr).const_mul (Q / (4 * π * ε * (1 + κ * a)))
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · dsimp only
    rw [div_mul_eq_div_div]
    ring
  · ring

private theorem ionPotential_eq_debyePotential (Q κ ε a : ℝ) :
    ionPotential Q κ ε a = debyePotential (Q * exp (κ * a) / (ε * (1 + κ * a))) κ⁻¹ := by
  funext x
  have h : -radius x / κ⁻¹ = -(κ * radius x) := by
    rw [div_inv_eq_mul, neg_mul, mul_comm]
  have h2 : exp (-(κ * (radius x - a))) = exp (κ * a) * exp (-(κ * radius x)) := by
    rw [← exp_add]
    ring_nf
  rw [ionPotential, debyePotential, h, h2]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The ion potential solves `Δφ = κ² φ` away from the centre. -/
theorem laplacian_ionPotential (Q κ ε a : ℝ) (hx : x ≠ 0) :
    laplacian (ionPotential Q κ ε a) x = κ ^ 2 * ionPotential Q κ ε a x := by
  rw [ionPotential_eq_debyePotential Q κ ε a, laplacian_debyePotential _ _ hx, inv_pow,
    div_inv_eq_mul, mul_comm]

/-- **The potential around an ion** of the charge `Q` and the radius `a`: spherical, a solution of
`Δφ = κ² φ` outside the ion that vanishes far away, with the flux `Q/ε` out of its surface. -/
structure IsIonPotential (Q κ ε a : ℝ) (φ : Space → ℝ) : Prop where
  radial : IsRadial φ
  smooth : ContDiffOn ℝ 2 φ {x | a < radius x}
  equation : ∀ x, a < radius x → laplacian φ x = κ ^ 2 * φ x
  vanishes : Tendsto φ (cocompact Space) (𝓝 0)
  flux : Tendsto (PlasmaPhysics.sphereFlux (negGrad φ)) (𝓝[>] a) (𝓝 (Q / ε))

/-- The flux of the field of the ion potential through the sphere of radius `r`. -/
private theorem sphereFlux_ionPotential (hr : 0 < r) (Q κ ε a : ℝ) (h : 1 + κ * a ≠ 0)
    (hε : ε ≠ 0) :
    PlasmaPhysics.sphereFlux (negGrad (ionPotential Q κ ε a)) r
      = Q / (ε * (1 + κ * a)) * exp (-(κ * (r - a))) * (κ * r + 1) := by
  refine (sphereFlux_negGrad_radial
    (u := fun r => Q * exp (-(κ * (r - a))) / (4 * π * ε * (1 + κ * a) * r)) hr
    (hasDerivAt_ionProfile Q κ ε a hr.ne')).trans ?_
  have := pi_ne_zero
  have := hr.ne'
  field_simp

/-- **Existence**: `ionPotential` is the potential around the ion. -/
theorem isIonPotential_ionPotential (hκ : 0 < κ) (hε : 0 < ε) (ha : 0 ≤ a) (Q : ℝ) :
    IsIonPotential Q κ ε a (ionPotential Q κ ε a) := by
  have h1 : 0 < 1 + κ * a := by positivity
  have hne : ∀ x : Space, a < radius x → x ≠ 0 := fun x hx h0 => by
    rw [h0, radius_zero] at hx
    exact hx.not_ge ha
  refine ⟨fun x y h => by simp only [ionPotential, h], ?_,
    fun x hx => laplacian_ionPotential _ _ _ _ (hne x hx), ?_, ?_⟩
  · intro x hx
    have hx0 := hne x hx
    have hr : ContDiffAt ℝ 2 (radius : Space → ℝ) x := by
      have h2 : (radius : Space → ℝ) = fun y => √(radiusSq y) := rfl
      rw [h2]
      exact contDiff_radiusSq.contDiffAt.sqrt (radiusSq_pos hx0).ne'
    have hden : 4 * π * ε * (1 + κ * a) * radius x ≠ 0 := by
      have := radius_pos hx0
      positivity
    unfold ionPotential
    exact ((contDiffAt_const.mul
      (contDiffAt_const.mul (hr.sub contDiffAt_const)).neg.exp).div
      (contDiffAt_const.mul hr) hden).contDiffWithinAt
  · have h2 : Tendsto (fun r : ℝ => Q * exp (-(κ * (r - a)))
        / (4 * π * ε * (1 + κ * a) * r)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun r : ℝ => Q * exp (-(κ * (r - a)))) atTop (𝓝 (Q * 0)) :=
        (tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_right _ (-a)
          tendsto_id).const_mul_atTop hκ)).const_mul Q
      exact h3.div_atTop (tendsto_id.const_mul_atTop (by positivity))
    exact h2.comp tendsto_radius_cocompact
  · have h2 : Tendsto (fun r => Q / (ε * (1 + κ * a)) * exp (-(κ * (r - a))) * (κ * r + 1))
        (𝓝[>] a) (𝓝 (Q / (ε * (1 + κ * a)) * exp (-(κ * (a - a))) * (κ * a + 1))) :=
      (Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds
    have h3 : Q / (ε * (1 + κ * a)) * exp (-(κ * (a - a))) * (κ * a + 1) = Q / ε := by
      rw [sub_self, mul_zero, neg_zero, exp_zero, add_comm (κ * a)]
      have := h1.ne'
      field_simp
    rw [h3] at h2
    refine h2.congr' (eventually_nhdsWithin_of_forall fun r (hr : a < r) => ?_)
    exact (sphereFlux_ionPotential (ha.trans_lt hr) Q κ ε a h1.ne' hε.ne').symm

/-- **Uniqueness**: every potential around the ion is `ionPotential` outside the ion. -/
theorem IsIonPotential.eqOn_ionPotential (h : IsIonPotential Q κ ε a φ) (hκ : 0 < κ) (hε : 0 < ε)
    (ha : 0 ≤ a) : EqOn φ (ionPotential Q κ ε a) {x | a < radius x} := by
  set u : ℝ → ℝ := fun r => φ (Pi.single 0 r) with hu
  have hφu : ∀ x, φ x = u (radius x) := fun x =>
    h.radial _ _ (radius_single _ (radius_nonneg x)).symm
  have hsingle : ∀ r, a < r → a < radius (Pi.single 0 r : Space) := fun r hr => by
    rwa [radius_single r (ha.trans_lt hr).le]
  have hne : ∀ r, a < r → (Pi.single 0 r : Space) ≠ 0 := fun r hr h0 => by
    have := radius_single r (ha.trans_lt hr).le
    rw [h0, radius_zero] at this
    exact (ha.trans_lt hr).ne this
  have huC : ContDiffOn ℝ 2 u (Ioi a) :=
    h.smooth.comp (contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 0).contDiffOn
      fun r hr => hsingle r hr
  have hu1 : ∀ r ∈ Ioi a, HasDerivAt u (deriv u r) r := fun r hr =>
    ((huC.differentiableOn two_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  have hu2 : ∀ r ∈ Ioi a, HasDerivAt (deriv u) (deriv (deriv u) r) r := fun r hr =>
    (((huC.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  have hfun : φ = fun x => u (radius x) := funext hφu
  -- the radial equation
  have hode : ∀ r ∈ Ioi a, deriv (deriv u) r + 2 * deriv u r / r = κ ^ 2 * u r := by
    intro r hr
    have h1 := h.equation _ (hsingle r hr)
    have h3 := radius_single r (ha.trans_lt hr).le
    conv_lhs at h1 => rw [hfun]
    rw [laplacian_comp_radius (hne r hr) (u' := deriv u) (a := deriv (deriv u) r)
      (by
        rw [h3]
        filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs using hu1 s hs)
      (by rw [h3]; exact hu2 r hr), h3, hφu, h3] at h1
    norm_num at h1
    exact h1
  have hw : ∀ r ∈ Ioi a, HasDerivAt (fun r => r * u r) (u r + r * deriv u r) r :=
    fun r hr => ((hasDerivAt_id' r).mul (hu1 r hr)).congr_deriv (by ring)
  have hw' : ∀ r ∈ Ioi a, HasDerivAt (fun r => u r + r * deriv u r) (κ ^ 2 * (r * u r)) r := by
    intro r hr
    refine ((hu1 r hr).add ((hasDerivAt_id' r).mul (hu2 r hr))).congr_deriv ?_
    have hr0 : r ≠ 0 := (ha.trans_lt hr).ne'
    have h' : deriv (deriv u) r = κ ^ 2 * u r - 2 * deriv u r / r := by
      linear_combination hode r hr
    rw [h']
    field_simp
    ring
  have hulim : Tendsto (fun r => r * u r / r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (Pi.single 0 r : Space)) atTop (cocompact Space) := by
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : Space) ?_
      refine tendsto_atTop_mono' _ ?_ tendsto_id
      filter_upwards [eventually_ge_atTop 0] with r hr
      rw [dist_zero_right, Pi.norm_single, Real.norm_of_nonneg hr, id]
    refine (h.vanishes.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [mul_div_cancel_left₀ _ hr.ne', Function.comp_apply]
  obtain ⟨A, hA⟩ := exists_eq_mul_exp_neg_of_deriv_deriv hκ hw hw' hulim
  have huA : ∀ r ∈ Ioi a, u r = A * exp (-(κ * r)) / r := fun r hr => by
    rw [eq_div_iff (ha.trans_lt hr).ne', mul_comm]
    exact hA r hr
  -- the flux fixes the constant
  have hflux : ∀ r ∈ Ioi a,
      PlasmaPhysics.sphereFlux (negGrad φ) r = 4 * π * A * exp (-(κ * r)) * (κ * r + 1) := by
    intro r hr
    have hr0 : 0 < r := ha.trans_lt hr
    have hd : HasDerivAt u (-(A * exp (-(κ * r)) * (κ * r + 1) / r ^ 2)) r := by
      have h1 : HasDerivAt (fun r => A * exp (-(κ * r)))
          (-(A * κ * exp (-(κ * r)))) r := by
        refine (((hasDerivAt_id' r).const_mul κ).fun_neg.exp.const_mul A).congr_deriv ?_
        ring
      refine ((h1.fun_div (hasDerivAt_id' r) hr0.ne').congr_of_eventuallyEq ?_).congr_deriv
        (by ring)
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs using huA s hs
    conv_lhs => rw [hfun]
    rw [sphereFlux_negGrad_radial hr0 hd]
    have := hr0.ne'
    field_simp
  have h1 : Tendsto (PlasmaPhysics.sphereFlux (negGrad φ)) (𝓝[>] a)
      (𝓝 (4 * π * A * exp (-(κ * a)) * (κ * a + 1))) := by
    have h2 : Tendsto (fun r => 4 * π * A * exp (-(κ * r)) * (κ * r + 1)) (𝓝[>] a)
        (𝓝 (4 * π * A * exp (-(κ * a)) * (κ * a + 1))) :=
      (Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds
    exact h2.congr' (eventually_nhdsWithin_of_forall fun r hr => (hflux r hr).symm)
  have h2 := tendsto_nhds_unique h1 h.flux
  have h1a : 0 < 1 + κ * a := by positivity
  have hAval : A = Q * exp (κ * a) / (4 * π * ε * (1 + κ * a)) := by
    have h3 : exp (κ * a) * exp (-(κ * a)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    have h4 : Q = 4 * π * A * exp (-(κ * a)) * (κ * a + 1) * ε := by
      rw [h2, div_mul_cancel₀ _ hε.ne']
    have := pi_ne_zero
    have := hε.ne'
    have := h1a.ne'
    rw [eq_div_iff (by positivity), h4]
    linear_combination (-(4 * π * A * ε * (1 + κ * a))) * h3
  intro x (hx : a < radius x)
  rw [hφu, huA _ hx, hAval, ionPotential]
  have h3 : exp (-(κ * (radius x - a))) = exp (κ * a) * exp (-(κ * radius x)) := by
    rw [← exp_add]
    ring_nf
  have := (ha.trans_lt hx).ne'
  rw [h3]
  field_simp

/-! ### The cloud -/

/-- The charge density `-εκ² φ` of the cloud around the ion, outside the ion. -/
noncomputable def ionCloud (Q κ ε a : ℝ) (x : Space) : ℝ :=
  if a < radius x then -(ε * κ ^ 2 * ionPotential Q κ ε a x) else 0

/-- The potential that a charge density produces at the centre in a medium of the permittivity
`ε`, `∫ ρ(x)/(4πε|x|) d³x`. -/
noncomputable def cloudPotential (ε : ℝ) (ρ : Space → ℝ) : ℝ :=
  ∫ x, ρ x / (4 * π * ε * radius x)

private theorem integral_Ioi_exp (hκ : 0 < κ) (a : ℝ) :
    IntegrableOn (fun r => exp (-(κ * (r - a)))) (Ioi a)
      ∧ ∫ r in Ioi a, exp (-(κ * (r - a))) = κ⁻¹ := by
  have hd : ∀ r ∈ Ici a, HasDerivAt (fun r => -(exp (-(κ * (r - a))) / κ))
      (exp (-(κ * (r - a)))) r := fun r _ => by
    refine ((((hasDerivAt_id' r).sub_const a).const_mul κ).fun_neg.exp.div_const
      κ).fun_neg.congr_deriv ?_
    field_simp
  have hlim : Tendsto (fun r => -(exp (-(κ * (r - a))) / κ)) atTop (𝓝 (-(0 / κ))) :=
    ((tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_right _ (-a)
      tendsto_id).const_mul_atTop hκ)).div_const κ).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun r _ => (exp_pos _).le) hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun r _ => (exp_pos _).le) hlim, sub_self,
    mul_zero, neg_zero, exp_zero]
  ring

private theorem integral_Ioi_mul_exp (hκ : 0 < κ) (ha : 0 ≤ a) :
    ∫ r in Ioi a, r * exp (-(κ * (r - a))) = (1 + κ * a) / κ ^ 2 := by
  have hd : ∀ r ∈ Ici a, HasDerivAt (fun r => -(exp (-(κ * (r - a))) * (1 + κ * r) / κ ^ 2))
      (r * exp (-(κ * (r - a)))) r := fun r _ => by
    refine (((((hasDerivAt_id' r).sub_const a).const_mul κ).fun_neg.exp.fun_mul
      (((hasDerivAt_id' r).const_mul κ).const_add 1)).div_const _).fun_neg.congr_deriv ?_
    field_simp
    ring
  have hlim : Tendsto (fun r => -(exp (-(κ * (r - a))) * (1 + κ * r) / κ ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => exp (-s)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
    have h1 : Tendsto (fun s : ℝ => s ^ 1 * exp (-s)) atTop (𝓝 0) :=
      tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := (h1.add (h0.const_mul (1 + κ * a))).div_const (κ ^ 2)
    simp only [mul_zero, add_zero, zero_div, pow_one] at h2
    have h3 := (h2.comp ((tendsto_atTop_add_const_right _ (-a)
      tendsto_id).const_mul_atTop hκ)).neg
    rw [neg_zero] at h3
    refine h3.congr fun r => ?_
    simp only [Function.comp_apply, id, ← sub_eq_add_neg]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun r hr => mul_nonneg (ha.trans (le_of_lt hr)) (exp_pos _).le) hlim, sub_self, mul_zero,
    neg_zero, exp_zero]
  ring

private theorem integral_radial_outside (ha : 0 ≤ a) (f : ℝ → ℝ) :
    ∫ x : Space, (if a < radius x then f (radius x) else 0)
      = 4 * π * ∫ r in Ioi a, r ^ 2 * f r := by
  have h := integral_comp_radius_fin_three (fun r => if a < r then f r else 0)
  rw [smul_eq_mul] at h
  have h1 : ∀ r : ℝ, r ^ 2 • (if a < r then f r else 0)
      = (Ioi a).indicator (fun r => r ^ 2 * f r) r := fun r => by
    simp only [indicator_apply, mem_Ioi, smul_eq_mul, mul_ite, mul_zero]
  simp only [h1] at h
  rw [h, setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right (Ioi_subset_Ioi ha)]

/-- **The charge of the cloud is `-Q`**: the ion is screened completely. -/
theorem integral_ionCloud (hκ : 0 < κ) (hε : ε ≠ 0) (ha : 0 ≤ a) (Q : ℝ) :
    ∫ x, ionCloud Q κ ε a x = -Q := by
  have h1 : 0 < 1 + κ * a := by positivity
  set f : ℝ → ℝ := fun r => -(ε * κ ^ 2
    * (Q * exp (-(κ * (r - a))) / (4 * π * ε * (1 + κ * a) * r))) with hf
  have h : ionCloud Q κ ε a = fun x => if a < radius x then f (radius x) else 0 := rfl
  rw [h, integral_radial_outside ha]
  have h2 : ∀ r ∈ Ioi a, r ^ 2 * f r
      = -(κ ^ 2 * Q / (4 * π * (1 + κ * a))) * (r * exp (-(κ * (r - a)))) := fun r hr => by
    have := (ha.trans_lt hr).ne'
    have := pi_ne_zero
    simp only [hf]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul, integral_Ioi_mul_exp hκ ha]
  have := pi_ne_zero
  have := hκ.ne'
  have := h1.ne'
  field_simp

/-- **The potential of the cloud at the ion** is `-Qκ/(4πε(1 + κa))`. -/
theorem cloudPotential_ionCloud (hκ : 0 < κ) (hε : ε ≠ 0) (ha : 0 ≤ a) (Q : ℝ) :
    cloudPotential ε (ionCloud Q κ ε a) = -(Q * κ) / (4 * π * ε * (1 + κ * a)) := by
  have h1 : 0 < 1 + κ * a := by positivity
  set f : ℝ → ℝ := fun r => -(ε * κ ^ 2
    * (Q * exp (-(κ * (r - a))) / (4 * π * ε * (1 + κ * a) * r))) / (4 * π * ε * r) with hf
  have h : (fun x => ionCloud Q κ ε a x / (4 * π * ε * radius x))
      = fun x => if a < radius x then f (radius x) else 0 := by
    funext x
    simp only [ionCloud, ionPotential, hf]
    split_ifs
    · rfl
    · rw [zero_div]
  rw [cloudPotential, h, integral_radial_outside ha]
  have h2 : ∀ r ∈ Ioi a, r ^ 2 * f r
      = -(κ ^ 2 * Q / (16 * π ^ 2 * ε * (1 + κ * a))) * exp (-(κ * (r - a))) := fun r hr => by
    have := (ha.trans_lt hr).ne'
    have := pi_ne_zero
    simp only [hf]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul, (integral_Ioi_exp hκ a).2]
  have := pi_ne_zero
  have := hκ.ne'
  have := h1.ne'
  field_simp
  ring

/-- The potential of the cloud is the value of the potential at the surface of the ion minus that
of the bare charge. -/
theorem cloudPotential_ionCloud_eq_sub (hκ : 0 < κ) (hε : ε ≠ 0) (ha : 0 < a) (Q : ℝ)
    (hx : radius x = a) :
    cloudPotential ε (ionCloud Q κ ε a) = ionPotential Q κ ε a x - Q / (4 * π * ε * a) := by
  have h1 : 0 < 1 + κ * a := by positivity
  rw [cloudPotential_ionCloud hκ hε ha.le, ionPotential, hx, sub_self, mul_zero, neg_zero,
    exp_zero, mul_one]
  have := pi_ne_zero
  have := h1.ne'
  have := ha.ne'
  field_simp
  ring

end PhysicsMath.SoftMatter.Electrolytes
