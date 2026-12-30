module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.ClassicalFieldTheory.Solitons.Derrick
public import PhysicsMath.Mathematics.RadialIntegrals
public import PhysicsMath.Mathematics.RadialLaplacianPointwise

/-!
# The bounce of Coleman

A real field with the Euclidean action `∫ (|∇φ|²/2 + U(φ)) d^dx` and a **false vacuum** `φ₊` with
`U(φ₊) = 0`. A bounce is a solution `φ(r)` of the Euclidean field equation that depends on the
radius only, `φ'' + ((d - 1)/r) φ' = U'(φ)`, with `φ'(0) = 0` and `φ → φ₊` for `r → ∞`, and that
is not the vacuum itself.

## Physical assumptions
The Euclidean action is an input that describes the system. That in the semiclassical
approximation the false vacuum decays at a rate per volume `∼ e^{-S/ħ}`, where `S` is the action of
the bounce, is **not** derived here: it is the physical reason to study the bounce, and no theorem
in this file uses it. What is proved is about the bounce and its action.

## Main definitions
- `IsBounce d U φ₊ φ`: the equation, the boundary conditions, and `φ` is not the vacuum
- `IsFiniteActionBounce d U φ₊ φ`: moreover the two parts of the action converge
- `radialField`, `bounceAction`

## Main results
- `IsBounce.antitoneOn_friction`: `φ'²/2 - U(φ)` decreases, as for a particle in the potential
  `-U` with friction
- `IsBounce.potential_start_neg`: `U(φ(0)) < 0` for `d ≥ 2`
- `IsFiniteActionBounce.virial`: `(d - 2) K + d V = 0`
- `IsFiniteActionBounce.bounceAction_eq`, `bounceAction_pos`: `S = 2K/d > 0`
- `IsFiniteActionBounce.bounceAction_scale_lt`: for `d ≥ 3` the action of `φ(x/l)` has a strict
  maximum at `l = 1`: the bounce is not a minimum of the action

The field of Fubini in `Fubini.lean` is an example.

## Not covered
The rate of decay from quantum field theory and its prefactor, and that the bounce with the
symmetry `O(d)` has the least action among all solutions (Coleman, Glaser and Martin).

## References
- S. Coleman, *Fate of the false vacuum: Semiclassical theory*, Phys. Rev. D **15**, 2929 (1977),
  doi 10.1103/PhysRevD.15.2929
- S. Coleman, V. Glaser, A. Martin, *Action minima among solutions to a class of Euclidean scalar
  field equations*, Commun. Math. Phys. **58**, 211 (1978), doi 10.1007/BF01609421
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics PhysicsMath.ClassicalFieldTheory.Solitons
open scoped Topology ContDiff

namespace PhysicsMath.ClassicalFieldTheory.VacuumDecay

variable {d : ℕ} {U φ : ℝ → ℝ} {φp : ℝ}

/-- A **bounce** in `d` dimensions for the potential `U` with the false vacuum `φp`. -/
structure IsBounce (d : ℕ) (U : ℝ → ℝ) (φp : ℝ) (φ : ℝ → ℝ) : Prop where
  differentiable_potential : Differentiable ℝ U
  /-- The potential is normalized to zero in the false vacuum. -/
  potential_vacuum : U φp = 0
  contDiff : ContDiff ℝ 2 φ
  /-- The Euclidean field equation for a field that depends on the radius only. -/
  eq : ∀ r, 0 < r → deriv (deriv φ) r + (d - 1) / r * deriv φ r = deriv U (φ r)
  /-- The field is regular in the centre. -/
  deriv_zero : deriv φ 0 = 0
  /-- Far away the field is in the false vacuum. -/
  tendsto : Tendsto φ atTop (𝓝 φp)
  /-- The bounce is not the false vacuum itself. -/
  nontrivial : ∃ r, 0 ≤ r ∧ φ r ≠ φp

/-- A bounce whose kinetic and potential terms have finite integrals. -/
structure IsFiniteActionBounce (d : ℕ) (U : ℝ → ℝ) (φp : ℝ) (φ : ℝ → ℝ) : Prop
    extends IsBounce d U φp φ where
  integrable_kinetic : IntegrableOn (fun r => r ^ (d - 1) * deriv φ r ^ 2) (Ioi 0)
  integrable_potential : IntegrableOn (fun r => r ^ (d - 1) * U (φ r)) (Ioi 0)

/-- The field `x ↦ φ(|x|)` on `ℝ^d`. -/
noncomputable def radialField (d : ℕ) (φ : ℝ → ℝ) (x : Fin d → ℝ) : Fin 1 → ℝ :=
  fun _ => φ (radius x)

/-- The **Euclidean action** `∫ (|∇φ|²/2 + U(φ)) d^dx` of the field `φ(|x|)`. It is meaningful if
both terms are integrable. -/
noncomputable def bounceAction (d : ℕ) (U φ : ℝ → ℝ) : ℝ :=
  gradientEnergy (radialField d φ) + potentialEnergy (fun y => U (y 0)) (radialField d φ)

namespace IsBounce

variable (h : IsBounce d U φp φ)
include h

theorem differentiable : Differentiable ℝ φ := h.contDiff.differentiable two_ne_zero

theorem differentiable_deriv : Differentiable ℝ (deriv φ) :=
  h.contDiff.differentiable_deriv_two

theorem continuous_deriv : Continuous (deriv φ) := h.differentiable_deriv.continuous

/-- `(φ'²/2 - U(φ))' = -((d - 1)/r) φ'²`. -/
theorem hasDerivAt_friction {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => deriv φ r ^ 2 / 2 - U (φ r)) (-((d - 1) / r * deriv φ r ^ 2)) r := by
  refine ((((h.differentiable_deriv r).hasDerivAt.fun_pow 2).div_const 2).sub
    ((h.differentiable_potential (φ r)).hasDerivAt.comp r (h.differentiable r).hasDerivAt)
    ).congr_deriv ?_
  push_cast
  linear_combination (deriv φ r) * h.eq r hr

theorem continuous_friction : Continuous fun r => deriv φ r ^ 2 / 2 - U (φ r) :=
  ((h.continuous_deriv.pow 2).div_const 2).sub
    (h.differentiable_potential.continuous.comp h.differentiable.continuous)

/-- **The motion with friction**: `φ'²/2 - U(φ)` decreases along `r ≥ 0`. -/
theorem antitoneOn_friction (hd : 1 ≤ d) :
    AntitoneOn (fun r => deriv φ r ^ 2 / 2 - U (φ r)) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => -((d - 1) / r * deriv φ r ^ 2))
    (convex_Ici 0) h.continuous_friction.continuousOn (fun r hr => ?_) fun r hr => ?_
  · rw [interior_Ici] at hr
    exact (h.hasDerivAt_friction hr).hasDerivWithinAt
  · rw [interior_Ici] at hr
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact neg_nonpos.2 (mul_nonneg (div_nonneg (sub_nonneg.2 hd') hr.out.le) (sq_nonneg _))

/-- `φ'²/2 - U(φ) ≥ 0`: the particle never has less than the energy that it needs to come to rest
on the hill of the false vacuum. -/
theorem friction_nonneg (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ deriv φ r ^ 2 / 2 - U (φ r) := by
  have hlim : Tendsto (fun s => -U (φ s)) atTop (𝓝 0) := by
    have := ((h.differentiable_potential.continuous.tendsto φp).comp h.tendsto).neg
    rwa [h.potential_vacuum, neg_zero] at this
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop r] with s hs
  refine le_trans ?_ (h.antitoneOn_friction hd hr (hr.trans hs : (0 : ℝ) ≤ s) hs)
  exact le_sub_iff_add_le.2 (by
    rw [neg_add_cancel]
    positivity)

/-- A field whose derivative vanishes for `r > 0` is the vacuum. -/
theorem exists_deriv_ne_zero : ∃ r, 0 < r ∧ deriv φ r ≠ 0 := by
  by_contra hc
  push Not at hc
  have hconst : ∀ r, 0 ≤ r → φ r = φ 0 := by
    intro r hr
    refine constant_of_has_deriv_right_zero (b := r) h.differentiable.continuous.continuousOn
      (fun s hs => ?_) r ⟨hr, le_rfl⟩
    have h0 : deriv φ s = 0 := by
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0, h.deriv_zero]
      · exact hc s h0
    exact h0 ▸ (h.differentiable s).hasDerivAt.hasDerivWithinAt
  have hp : φ 0 = φp := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h.tendsto
    filter_upwards [eventually_ge_atTop 0] with r hr
    exact (hconst r hr).symm
  obtain ⟨r, hr, hne⟩ := h.nontrivial
  exact hne ((hconst r hr).trans hp)

/-- **The bounce starts on the other side of the barrier**: `U(φ(0)) < 0` in two or more
dimensions. -/
theorem potential_start_neg (hd : 2 ≤ d) : U (φ 0) < 0 := by
  have h1 : 1 ≤ d := one_le_two.trans hd
  have h0 := h.friction_nonneg h1 le_rfl
  rw [h.deriv_zero] at h0
  refine lt_of_le_of_ne (by linarith) fun hU => ?_
  have hz : ∀ r, 0 ≤ r → deriv φ r ^ 2 / 2 - U (φ r) = 0 := by
    intro r hr
    refine le_antisymm ?_ (h.friction_nonneg h1 hr)
    refine (h.antitoneOn_friction h1 self_mem_Ici hr hr).trans_eq ?_
    simp [h.deriv_zero, hU]
  obtain ⟨r, hr, hne⟩ := h.exists_deriv_ne_zero
  have hd0 : HasDerivAt (fun r => deriv φ r ^ 2 / 2 - U (φ r)) 0 r := by
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with s hs
    exact hz s hs.le
  have := (h.hasDerivAt_friction hr).unique hd0
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (d - 1) / r * deriv φ r ^ 2 :=
    mul_pos (div_pos (by linarith) hr) (by positivity)
  linarith

end IsBounce

/-! ### The action -/

private theorem hasFDerivAt_radialField (hφ : Differentiable ℝ φ) {x : Fin d → ℝ} (hx : x ≠ 0) :
    HasFDerivAt (radialField d φ) (ContinuousLinearMap.pi fun _ : Fin 1 =>
      fderiv ℝ (fun y => φ (radius y)) x) x :=
  hasFDerivAt_pi.2 fun _ =>
    ((hφ (radius x)).hasDerivAt.comp_hasFDerivAt x
      (hasFDerivAt_radius hx)).differentiableAt.hasFDerivAt

private theorem gradientDensity_radialField (hφ : Differentiable ℝ φ) {x : Fin d → ℝ}
    (hx : x ≠ 0) : gradientDensity (radialField d φ) x = deriv φ (radius x) ^ 2 := by
  have h : ∀ i a, partialDeriv i (radialField d φ) x a
      = deriv φ (radius x) * (x i / radius x) := by
    intro i a
    rw [partialDeriv, (hasFDerivAt_radialField hφ hx).fderiv]
    exact partialDeriv_comp_radius hx (hφ (radius x)).hasDerivAt i
  have hr := (radius_pos hx).ne'
  simp only [gradientDensity, h, Fin.sum_univ_one, mul_pow, div_pow, ← Finset.mul_sum,
    ← Finset.sum_div]
  rw [show ∑ i, x i ^ 2 = radius x ^ 2 from (radius_sq x).symm, div_self (pow_ne_zero 2 hr),
    mul_one]

/-- The area `d ω_d` of the unit sphere. -/
private noncomputable def sphereArea (d : ℕ) : ℝ :=
  d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)

private theorem sphereArea_pos [NeZero d] : 0 < sphereArea d :=
  mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)))
    (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne)

/-- `K = (d ω_d/2) ∫_0^∞ r^(d-1) φ'² dr`, with the volume `ω_d` of the unit ball. -/
theorem gradientEnergy_radialField [NeZero d] (hφ : Differentiable ℝ φ) :
    gradientEnergy (radialField d φ)
      = d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2
        * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * deriv φ r ^ 2 := by
  have hae : gradientDensity (radialField d φ)
      =ᵐ[volume] fun x => deriv φ (radius x) ^ 2 := by
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Fin d → ℝ))] with x hx
    exact gradientDensity_radialField hφ hx
  rw [gradientEnergy, integral_congr_ae hae, integral_comp_radius fun r => deriv φ r ^ 2]
  simp only [smul_eq_mul]
  ring

private theorem potentialEnergy_radialField [NeZero d] :
    potentialEnergy (fun y => U (y 0)) (radialField d φ)
      = sphereArea d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * U (φ r) := by
  rw [potentialEnergy, sphereArea]
  exact integral_comp_radius fun r => U (φ r)

namespace IsFiniteActionBounce

variable (h : IsFiniteActionBounce d U φp φ)
include h

/-- The virial theorem for the radial integrals. -/
private theorem radial_virial (hd : 1 ≤ d) :
    ((d : ℝ) - 2) / 2 * (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * deriv φ r ^ 2)
      + d * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * U (φ r) = 0 := by
  have hb := h.toIsBounce
  set G : ℝ → ℝ := fun r => r ^ d * (deriv φ r ^ 2 / 2 - U (φ r)) with hG
  set G' : ℝ → ℝ := fun r => -(((d : ℝ) - 2) / 2 * (r ^ (d - 1) * deriv φ r ^ 2)
    + d * (r ^ (d - 1) * U (φ r))) with hG'
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt G (G' r) r := by
    intro r (hr : 0 < r)
    refine ((hasDerivAt_pow d r).mul (hb.hasDerivAt_friction hr)).congr_deriv ?_
    have hpow : r ^ d = r ^ (d - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hd]
    simp only [hG']
    rw [hpow]
    field_simp
    ring
  have hint : IntegrableOn G' (Ioi 0) :=
    ((h.integrable_kinetic.const_mul _).add (h.integrable_potential.const_mul _)).neg
  have hHint : IntegrableOn (fun r => r ^ (d - 1) * (deriv φ r ^ 2 / 2 - U (φ r))) (Ioi 0) := by
    refine Integrable.congr ((h.integrable_kinetic.div_const 2).sub h.integrable_potential)
      (Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply]
    ring
  have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := (0 : ℝ)) hderiv hint
  have hzero : limUnder atTop G = 0 := by
    by_contra h0
    set L := limUnder atTop G with hL
    have hev : ∀ᶠ r in atTop, |L| / 2 ≤ |G r| :=
      (hlim.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.2 h0)))).mono fun r hr => hr.le
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
    refine not_integrableOn_Ioi_inv (a := R) ?_
    have hc : 0 < |L| / 2 := half_pos (abs_pos.2 h0)
    refine (((hHint.mono_set (Ioi_subset_Ioi (zero_le_one.trans (hR R le_rfl).2))).norm.const_mul
      (|L| / 2)⁻¹)).mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : R < r) => ?_)
    obtain ⟨h1, hr1⟩ := hR r hr.le
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have e : ‖r ^ (d - 1) * (deriv φ r ^ 2 / 2 - U (φ r))‖ = |G r| * r⁻¹ := by
      have hpow : r ^ d = r ^ (d - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hd]
      have e' : G r = r * (r ^ (d - 1) * (deriv φ r ^ 2 / 2 - U (φ r))) := by
        rw [hG]
        dsimp only
        rw [hpow]
        ring
      rw [e', Real.norm_eq_abs, abs_mul r, abs_of_pos hr0]
      field_simp
    rw [Real.norm_of_nonneg (inv_nonneg.2 hr0.le), e, le_inv_mul_iff₀ hc]
    exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hr0.le)
  have hG0 : G 0 = 0 := by
    simp only [hG, zero_pow (Nat.one_le_iff_ne_zero.1 hd), zero_mul]
  have hGc : ContinuousWithinAt G (Ici 0) 0 :=
    ((continuous_pow d).mul hb.continuous_friction).continuousWithinAt
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto hGc hderiv hint (hzero ▸ hlim)
  rw [hG0, sub_zero] at hI
  simp only [hG'] at hI
  rw [integral_neg, neg_eq_zero,
    integral_add (h.integrable_kinetic.const_mul _) (h.integrable_potential.const_mul _),
    integral_const_mul, integral_const_mul] at hI
  exact hI

/-- **The virial theorem** `(d - 2) K + d V = 0` of a bounce, with `K = ∫ |∇φ|²/2` and
`V = ∫ U(φ)`. -/
theorem virial (hd : 1 ≤ d) :
    ((d : ℝ) - 2) * gradientEnergy (radialField d φ)
      + d * potentialEnergy (fun y => U (y 0)) (radialField d φ) = 0 := by
  have : NeZero d := ⟨Nat.one_le_iff_ne_zero.1 hd⟩
  rw [gradientEnergy_radialField h.toIsBounce.differentiable, potentialEnergy_radialField,
    ← sphereArea]
  linear_combination sphereArea d * h.radial_virial hd

/-- **The action of a bounce is `2K/d`.** -/
theorem bounceAction_eq (hd : 1 ≤ d) :
    bounceAction d U φ = 2 / d * gradientEnergy (radialField d φ) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hd)
  have hv := h.virial hd
  rw [bounceAction]
  field_simp
  linear_combination hv

theorem gradientEnergy_pos (hd : 1 ≤ d) : 0 < gradientEnergy (radialField d φ) := by
  have : NeZero d := ⟨Nat.one_le_iff_ne_zero.1 hd⟩
  have hb := h.toIsBounce
  rw [gradientEnergy_radialField hb.differentiable, ← sphereArea]
  refine mul_pos (half_pos sphereArea_pos) ?_
  obtain ⟨r, hr, hne⟩ := hb.exists_deriv_ne_zero
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun r : ℝ => r ^ (d - 1) * deriv φ r ^ 2 :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) => by
      exact mul_nonneg (pow_nonneg hs.le _) (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 => ?_
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn h.integrable_kinetic).1 h0.symm
  have hc : Continuous fun r : ℝ => r ^ (d - 1) * deriv φ r ^ 2 :=
    (continuous_pow _).mul (hb.continuous_deriv.pow 2)
  have := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hc.continuousOn continuousOn_const hr
  exact (mul_ne_zero (pow_ne_zero _ hr.ne') (pow_ne_zero _ hne)) this

/-- **The action of a bounce is positive.** -/
theorem bounceAction_pos (hd : 1 ≤ d) : 0 < bounceAction d U φ := by
  rw [h.bounceAction_eq hd]
  exact mul_pos (div_pos two_pos (Nat.cast_pos.2 hd)) (h.gradientEnergy_pos hd)

omit h in
/-- The action of the rescaled field `φ(x/l)` is `l^(d-2) K + l^d V`. -/
theorem action_comp_inv_smul (hd : 2 ≤ d) {l : ℝ} (hl : 0 < l) :
    gradientEnergy (fun x => radialField d φ (l⁻¹ • x))
        + potentialEnergy (fun y => U (y 0)) (fun x => radialField d φ (l⁻¹ • x))
      = l ^ (d - 2) * gradientEnergy (radialField d φ)
        + l ^ d * potentialEnergy (fun y => U (y 0)) (radialField d φ) := by
  rw [gradientEnergy_comp_smul (inv_pos.2 hl), potentialEnergy_comp_smul (inv_pos.2 hl)]
  have h1 : l⁻¹ ^ 2 / l⁻¹ ^ d = l ^ (d - 2) := by
    rw [pow_sub₀ l hl.ne' hd, inv_pow, inv_pow, div_inv_eq_mul, mul_comm]
  rw [h1, inv_pow, inv_inv]

/-- **The bounce is not a minimum of the action**: in three or more dimensions the action of
`φ(x/l)` is, for every `l ≠ 1`, strictly less than the action of the bounce. -/
theorem bounceAction_scale_lt (hd : 3 ≤ d) {l : ℝ} (hl : 0 < l) (hl1 : l ≠ 1) :
    gradientEnergy (fun x => radialField d φ (l⁻¹ • x))
        + potentialEnergy (fun y => U (y 0)) (fun x => radialField d φ (l⁻¹ • x))
      < bounceAction d U φ := by
  have hd1 : 1 ≤ d := by omega
  have hK := h.gradientEnergy_pos hd1
  have hv := h.virial hd1
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hn : 1 ≤ n := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [action_comp_inv_smul (by omega) hl, bounceAction, Nat.add_sub_cancel]
  set K := gradientEnergy (radialField (n + 2) φ) with hKdef
  set V := potentialEnergy (fun y => U (y 0)) (radialField (n + 2) φ) with hVdef
  set g : ℝ → ℝ := fun s => (n + 2) * s ^ n - n * s ^ (n + 2) with hg
  have hd : ∀ s, HasDerivAt g (n * (n + 2) * s ^ (n - 1) * (1 - s ^ 2)) s := by
    intro s
    refine (((hasDerivAt_pow n s).const_mul ((n : ℝ) + 2)).sub
      ((hasDerivAt_pow (n + 2) s).const_mul (n : ℝ))).congr_deriv ?_
    have e : n + 2 - 1 = n - 1 + 2 := by omega
    rw [e, pow_add]
    push_cast
    ring
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hlt : g l < g 1 := by
    rcases lt_or_gt_of_ne hl1 with h1 | h1
    · refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hgc.continuousOn (fun s hs => ?_)
        ⟨hl.le, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h1
      rw [interior_Icc] at hs
      rw [(hd s).deriv]
      have h2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have := hs.1
      exact mul_pos (mul_pos (by positivity) (pow_pos this _)) h2
    · refine strictAntiOn_of_deriv_neg (convex_Ici 1) hgc.continuousOn (fun s hs => ?_)
        self_mem_Ici h1.le h1
      rw [interior_Ici] at hs
      have hs1 : 1 < s := hs
      rw [(hd s).deriv]
      have h2 : 1 - s ^ 2 < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (pow_pos (one_pos.trans hs1) _)) h2
  have hg1 : g 1 = 2 := by
    simp only [hg, one_pow, mul_one]
    ring
  have hV : (n + 2) * V = -(n * K) := by
    push_cast at hv
    linear_combination hv
  have e1 : (n + 2) * (l ^ n * K + l ^ (n + 2) * V) = g l * K := by
    simp only [hg]
    linear_combination l ^ (n + 2) * hV
  have e2 : (n + 2) * (K + V) = g 1 * K := by
    rw [hg1]
    linear_combination hV
  refine lt_of_mul_lt_mul_left ?_ (show (0 : ℝ) ≤ n + 2 by positivity)
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right hlt hK

end IsFiniteActionBounce

end PhysicsMath.ClassicalFieldTheory.VacuumDecay
