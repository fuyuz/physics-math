module

public import PhysicsMath.Mathematics.BoseMomentumIntegrals
public import PhysicsMath.Mathematics.SphereDoppler

/-!
# The normal density of a gas of excitations (Landau)

The excitations of a superfluid with the energy `ε(|p|)` form a gas of bosons. If the gas moves
with the velocity `w` relative to the superfluid, the state with momentum `p` is occupied by
`n(ε(|p|) - p·w)` excitations, `n(E) = 1/(e^{E/T} - 1)`. The momentum density of the gas is
`ρ_n w + o(w)` with Landau's **normal density**

`ρ_n = -(1/3) ∫ |p|² n'(ε(|p|)) d³p/(2πħ)³`.

The fluid therefore behaves as if a part `ρ_n` of its mass moved with the excitations. For phonons
`ε = c|p|` everything can be computed exactly for `|w| < c`: the momentum density is
`(4E/3c²) w/(1 - w²/c²)³`, where `E = π²T⁴/(30ħ³c³)` is the energy density at rest. Hence
`ρ_n = 4E/(3c²) = 2π²T⁴/(45ħ³c⁵)`, and with the entropy density `s = 4E/(3T)` one has
`sT = ρ_n c²`. Units with `k_B = 1`.

## Physical assumptions (inputs and approximations)
- The low states of the fluid are a gas of independent bosonic excitations with a given spectrum
  `ε(|p|)`, momentum `p` and number not conserved (Landau's picture, an input).
- The moving gas is in equilibrium in its own frame: the occupation is `n(ε - p·w)` (an input).
- For the phonons `ε = c|p|` with a constant speed of sound `c`, for all momenta.
No new postulate.

## Main definitions
- `momentumDensity ħ T ε w`, `normalDensity ħ T ε`, `energyDensity ħ T ε`,
  `entropyDensity ħ T ε`

## Main results
- `hasFDerivAt_momentumDensity`, `isLittleO_momentumDensity`: `j = ρ_n w + o(w)` if
  `ε(r) ≥ c r` with `c > 0` (a positive critical velocity)
- `normalDensity_pos`
- `momentumDensity_phonon`: the exact momentum density of moving phonons
- `energyDensity_phonon`, `normalDensity_phonon`, `entropyDensity_phonon`,
  `temperature_mul_entropyDensity_phonon`, `hasDerivAt_energyDensity_phonon`

## Not covered
Interactions of the excitations, their relaxation to equilibrium, rotons at a specific form of the
spectrum (the general theorem covers them).

## References
- L. Landau, *Theory of the Superfluidity of Helium II*, Phys. Rev. **60**, 356 (1941),
  doi 10.1103/PhysRev.60.356
-/

@[expose] public section

open MeasureTheory Set Real Filter Asymptotics PhysicsMath.Mathematics
open scoped Matrix Topology

namespace PhysicsMath.CondensedMatter.Superfluidity

variable {ħ T c : ℝ} {ε : ℝ → ℝ} {w : Fin 3 → ℝ}

/-- The **momentum density** of a gas of excitations with the spectrum `ε` that moves with the
velocity `w`: `∫ p n(ε(|p|) - p·w) d³p/(2πħ)³`. -/
noncomputable def momentumDensity (ħ T : ℝ) (ε : ℝ → ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ((2 * π * ħ) ^ 3)⁻¹ • ∫ p : Fin 3 → ℝ, bose ((ε (radius p) - p ⬝ᵥ w) / T) • p

/-- **Landau's normal density** `-(1/3) ∫ |p|² n'(ε(|p|)) d³p/(2πħ)³`. -/
noncomputable def normalDensity (ħ T : ℝ) (ε : ℝ → ℝ) : ℝ :=
  -(1 / 3) * ((2 * π * ħ) ^ 3)⁻¹
    * ∫ p : Fin 3 → ℝ, radius p ^ 2 * deriv (fun E => bose (E / T)) (ε (radius p))

/-- The **energy density** of the gas at rest, `∫ ε n(ε) d³p/(2πħ)³`. -/
noncomputable def energyDensity (ħ T : ℝ) (ε : ℝ → ℝ) : ℝ :=
  ((2 * π * ħ) ^ 3)⁻¹ * ∫ p : Fin 3 → ℝ, ε (radius p) * bose (ε (radius p) / T)

/-- The **entropy density** of the gas at rest: `E/T + log Z/V` with
`log Z/V = -∫ log(1 - e^{-ε/T}) d³p/(2πħ)³`. -/
noncomputable def entropyDensity (ħ T : ℝ) (ε : ℝ → ℝ) : ℝ :=
  ((2 * π * ħ) ^ 3)⁻¹ * (∫ p : Fin 3 → ℝ, -log (1 - exp (-(ε (radius p) / T))))
    + energyDensity ħ T ε / T

private theorem ae_ne_zero_fin_three : ∀ᵐ p : Fin 3 → ℝ, p ≠ 0 := by
  rw [ae_iff]
  simp

/-- The normal density in terms of `g = -n' T`. -/
theorem normalDensity_eq (hT : 0 < T) (hε : ∀ r, 0 < r → 0 < ε r) :
    normalDensity ħ T ε = ((2 * π * ħ) ^ 3)⁻¹
      * ((∫ p : Fin 3 → ℝ, radius p ^ 2 * boseSlope (ε (radius p) / T)) / (3 * T)) := by
  have h : ∫ p : Fin 3 → ℝ, radius p ^ 2 * deriv (fun E => bose (E / T)) (ε (radius p))
      = ∫ p : Fin 3 → ℝ, -T⁻¹ * (radius p ^ 2 * boseSlope (ε (radius p) / T)) := by
    refine integral_congr_ae (ae_ne_zero_fin_three.mono fun p hp => ?_)
    have h0 : ε (radius p) / T ≠ 0 := (div_pos (hε _ (radius_pos hp)) hT).ne'
    have h1 := (hasDerivAt_bose h0).comp (ε (radius p))
      ((hasDerivAt_id (ε (radius p))).div_const T)
    have hd : HasDerivAt (fun E => bose (E / T)) (-boseSlope (ε (radius p) / T) * (1 / T))
        (ε (radius p)) := h1
    simp only [hd.deriv]
    ring
  rw [normalDensity, h, integral_const_mul]
  ring

/-- A gas at rest has no momentum. -/
theorem momentumDensity_zero (ħ T : ℝ) (ε : ℝ → ℝ) : momentumDensity ħ T ε 0 = 0 := by
  have h := integral_neg_eq_self
    (fun p : Fin 3 → ℝ => bose (ε (radius p) / T) • p) volume
  simp only [radius_neg, smul_neg, integral_neg] at h
  simp only [momentumDensity, dotProduct_zero, sub_zero]
  rw [show ∫ p : Fin 3 → ℝ, bose (ε (radius p) / T) • p = 0 from ?_, smul_zero]
  ext i
  have := congrFun h i
  rw [Pi.neg_apply] at this
  exact CharZero.neg_eq_self_iff.1 this

/-- **The momentum density of a slowly moving gas** is `ρ_n w` to first order in `w`. The spectrum
has a positive critical velocity: `ε(r) ≥ c r`. -/
theorem hasFDerivAt_momentumDensity (hc : 0 < c) (hT : 0 < T) (hεc : Continuous ε)
    (hε : ∀ r, 0 ≤ r → c * r ≤ ε r) :
    HasFDerivAt (momentumDensity ħ T ε)
      (normalDensity ħ T ε • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) 0 := by
  have h := (hasFDerivAt_integral_bose_smul hc hT hεc hε).const_smul ((2 * π * ħ) ^ 3)⁻¹
  rw [smul_smul, ← normalDensity_eq hT fun r hr => (mul_pos hc hr).trans_le (hε r hr.le)] at h
  exact h

/-- `j = ρ_n w + o(w)`. -/
theorem isLittleO_momentumDensity (hc : 0 < c) (hT : 0 < T) (hεc : Continuous ε)
    (hε : ∀ r, 0 ≤ r → c * r ≤ ε r) :
    (fun w => momentumDensity ħ T ε w - normalDensity ħ T ε • w) =o[𝓝 0] fun w => w := by
  have h := hasFDerivAt_iff_isLittleO_nhds_zero.1
    (hasFDerivAt_momentumDensity (ħ := ħ) hc hT hεc hε)
  simpa [momentumDensity_zero] using h

/-- The normal density is positive. -/
theorem normalDensity_pos (hħ : 0 < ħ) (hc : 0 < c) (hT : 0 < T) (hεc : Continuous ε)
    (hε : ∀ r, 0 ≤ r → c * r ≤ ε r) : 0 < normalDensity ħ T ε := by
  have hpos : ∀ r, 0 < r → 0 < ε r := fun r hr => (mul_pos hc hr).trans_le (hε r hr.le)
  have hf : IntegrableOn (fun r => r ^ 2 * (r ^ 2 * boseSlope (ε r / T))) (Ioi 0) := by
    refine (integrableOn_pow_four_mul_boseSlope (div_pos hc hT)).mono'
      (((measurable_id.pow_const 2).mul ((measurable_id.pow_const 2).mul
        (measurable_boseSlope.comp (hεc.measurable.div_const T))))).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r (hr : 0 < r) => ?_)
    have h0 : 0 < c / T * r := mul_pos (div_pos hc hT) hr
    have h1 : c / T * r ≤ ε r / T := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hε _ hr.le) hT.le
    have hs := boseSlope_nonneg (h0.trans_le h1)
    rw [norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hs)),
      show r ^ 2 * (r ^ 2 * boseSlope (ε r / T)) = r ^ 4 * boseSlope (ε r / T) by ring]
    exact mul_le_mul_of_nonneg_left (antitoneOn_boseSlope h0 (h0.trans_le h1) h1)
      (pow_nonneg hr.le _)
  have hi := integrable_comp_radius_fin_three (w := fun r => r ^ 2 * boseSlope (ε r / T)) hf
  have hp : ∀ p : Fin 3 → ℝ, p ≠ 0 → 0 < radius p ^ 2 * boseSlope (ε (radius p) / T) := by
    intro p hp
    have h0 : 0 < ε (radius p) / T := div_pos (hpos _ (radius_pos hp)) hT
    exact mul_pos (pow_pos (radius_pos hp) 2)
      (mul_pos (bose_pos h0) (add_pos (bose_pos h0) one_pos))
  have hint : 0 < ∫ p : Fin 3 → ℝ, radius p ^ 2 * boseSlope (ε (radius p) / T) := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_ne_zero_fin_three.mono fun p h => (hp p h).le) hi]
    refine lt_of_lt_of_le ?_ (measure_mono (s := {(0 : Fin 3 → ℝ)}ᶜ) fun p h => (hp p h).ne')
    rw [measure_compl (measurableSet_singleton _) (by simp), measure_singleton, tsub_zero]
    exact NeZero.pos (volume (univ : Set (Fin 3 → ℝ)))
  rw [normalDensity_eq hT hpos]
  have := pi_pos
  positivity

/-! ### Phonons -/

/-- **The momentum density of moving phonons**, exactly:
`(4E/3c²) w/(1 - w²/c²)³ = (2π²T⁴/(45ħ³c⁵)) w/(1 - w²/c²)³`, for `|w| < c`. -/
theorem momentumDensity_phonon (hT : 0 < T) (ħ : ℝ) (hw : radius w < c) :
    momentumDensity ħ T (fun r => c * r) w
      = (2 * π ^ 2 * T ^ 4 / (45 * ħ ^ 3 * c ^ 5) / (1 - w ⬝ᵥ w / c ^ 2) ^ 3) • w := by
  have hc : 0 < c := (radius_nonneg w).trans_lt hw
  have hk : 0 < (c - radius w) / T := div_pos (sub_pos.2 hw) hT
  set v : Fin 3 → ℝ := c⁻¹ • w with hv
  have hvr : radius v < 1 := by
    rw [hv, radius_smul, abs_of_pos (inv_pos.2 hc), inv_mul_lt_one₀ hc]
    exact hw
  have hrad : Measurable fun p : Fin 3 → ℝ => radius p := by
    unfold radius radiusSq
    fun_prop
  set F : (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun p => bose ((c * radius p - p ⬝ᵥ w) / T) • p with hF
  have hFm : Measurable F := by
    refine (measurable_bose.comp ?_).smul measurable_id
    exact ((hrad.const_mul c).sub
      (continuous_id.dotProduct continuous_const).measurable).div_const T
  have hFi : Integrable F := by
    have h := integrable_comp_radius_fin_three
      (w := fun r => r * bose ((c - radius w) / T * r))
      ((integrableOn_cube_mul_bose hk).congr_fun (fun r _ => by ring) measurableSet_Ioi)
    refine h.mono' hFm.aestronglyMeasurable (ae_ne_zero_fin_three.mono fun p hp => ?_)
    have hr := radius_pos hp
    have h0 : 0 < (c - radius w) / T * radius p := mul_pos hk hr
    have h1 : (c - radius w) / T * radius p ≤ (c * radius p - p ⬝ᵥ w) / T := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hT.le
      rw [sub_mul, mul_comm (radius w)]
      exact sub_le_sub_left (dotProduct_le_radius_mul p w) _
    simp only [hF]
    rw [norm_smul, norm_of_nonneg (bose_pos (h0.trans_le h1)).le, mul_comm (radius p)]
    refine mul_le_mul (strictAntiOn_bose.antitoneOn h0 (h0.trans_le h1) h1) ?_ (norm_nonneg _)
      (bose_pos h0).le
    exact (pi_norm_le_iff_of_nonneg hr.le).2 fun i => abs_apply_le_radius p i
  funext i
  have hcomp : (∫ p, F p) i = ∫ p, F p i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).integral_comp_comm
      hFi).symm
  have hFii : Integrable fun p => F p i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).integrable_comp hFi
  have hsph : ∫ p, F p i = ∫ n, π ^ 4 * T ^ 4 / (15 * c ^ 4)
      * ((n ⬝ᵥ Pi.single i 1) * (1 - n ⬝ᵥ v)⁻¹ ^ 4) ∂sphereMeasure 3 := by
    rw [integral_eq_integral_sphere_Ioi hFii (measurable_pi_iff.1 hFm i)]
    refine integral_congr_ae ((ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => ?_)
    have hn1 : radius n = 1 := by
      rw [radius, radiusSq_eq_dotProduct_self, hn, sqrt_one]
    have hnv : 0 < 1 - n ⬝ᵥ v :=
      (sub_pos.2 hvr).trans_le (one_sub_radius_le_one_sub_dotProduct hn v)
    set k := c * (1 - n ⬝ᵥ v) / T with hkdef
    have hk0 : 0 < k := div_pos (mul_pos hc hnv) hT
    have hinner : ∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • n) i
        = ∫ r in Ioi (0 : ℝ), n i * (r ^ 3 * bose (k * r)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      have harg : (c * radius (r • n) - (r • n) ⬝ᵥ w) / T = k * r := by
        rw [radius_smul, hn1, mul_one, abs_of_pos hr, smul_dotProduct, smul_eq_mul, hkdef, hv,
          dotProduct_smul, smul_eq_mul]
        field_simp
      simp only [hF, Pi.smul_apply, smul_eq_mul, harg]
      ring
    simp only [hinner]
    rw [integral_const_mul, integral_cube_mul_bose hk0, dotProduct_single_one, hkdef]
    field_simp
  have hvv : v ⬝ᵥ v = w ⬝ᵥ w / c ^ 2 := by
    rw [hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  have hvi : v ⬝ᵥ Pi.single i 1 = w i / c := by
    rw [dotProduct_single_one, hv, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  rw [momentumDensity, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [show (∫ p : Fin 3 → ℝ, bose ((c * radius p - p ⬝ᵥ w) / T) • p) = ∫ p, F p from rfl, hcomp,
    hsph, integral_const_mul, integral_sphere_doppler_one_four hvr, hvv, hvi, inv_pow]
  have := pi_pos.ne'
  field_simp
  ring

/-- **The energy density of phonons** at rest, `π²T⁴/(30ħ³c³)`. -/
theorem energyDensity_phonon (hT : 0 < T) (hc : 0 < c) (ħ : ℝ) :
    energyDensity ħ T (fun r => c * r) = π ^ 2 * T ^ 4 / (30 * ħ ^ 3 * c ^ 3) := by
  have h : ∫ p : Fin 3 → ℝ, c * radius p * bose (c * radius p / T)
      = 4 * π * (c * (π ^ 4 / (15 * (c / T) ^ 4))) := by
    rw [integral_comp_radius_fin_three (fun r => c * r * bose (c * r / T)), smul_eq_mul,
      ← integral_cube_mul_bose (div_pos hc hT), ← integral_const_mul c]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [smul_eq_mul, div_mul_eq_mul_div]
    ring
  rw [energyDensity, h]
  have := pi_pos.ne'
  field_simp
  ring

/-- **The entropy density of phonons** is `s = 4E/(3T)`. -/
theorem entropyDensity_phonon (hT : 0 < T) (hc : 0 < c) (ħ : ℝ) :
    entropyDensity ħ T (fun r => c * r)
      = 4 * energyDensity ħ T (fun r => c * r) / (3 * T) := by
  have h : ∫ p : Fin 3 → ℝ, -log (1 - exp (-(c * radius p / T)))
      = 4 * π * (π ^ 4 / (45 * (c / T) ^ 3)) := by
    rw [integral_comp_radius_fin_three (fun r => -log (1 - exp (-(c * r / T)))), smul_eq_mul,
      ← integral_sq_mul_neg_log_bose (div_pos hc hT)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [smul_eq_mul, div_mul_eq_mul_div]
  rw [entropyDensity, h, energyDensity_phonon hT hc]
  have := pi_pos.ne'
  field_simp
  ring

/-- **The normal density of phonons** is `ρ_n = 4E/(3c²)`. -/
theorem normalDensity_phonon (hT : 0 < T) (hc : 0 < c) (ħ : ℝ) :
    normalDensity ħ T (fun r => c * r)
      = 4 * energyDensity ħ T (fun r => c * r) / (3 * c ^ 2) := by
  set A := 2 * π ^ 2 * T ^ 4 / (45 * ħ ^ 3 * c ^ 5) with hA
  have h1 := hasFDerivAt_momentumDensity (ħ := ħ) hc hT (continuous_const_mul c)
    fun r _ => le_rfl
  have h2 : HasFDerivAt (momentumDensity ħ T fun r => c * r)
      (A • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) 0 := by
    have hd : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => A / (1 - w ⬝ᵥ w / c ^ 2) ^ 3) 0 := by
      unfold dotProduct
      fun_prop (disch := simp)
    have h := hd.hasFDerivAt.smul (hasFDerivAt_id (0 : Fin 3 → ℝ))
    have h' : HasFDerivAt (fun w : Fin 3 → ℝ => (A / (1 - w ⬝ᵥ w / c ^ 2) ^ 3) • w)
        (A • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) 0 := by
      refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
      simp
    refine h'.congr_of_eventuallyEq ?_
    have hr : Continuous fun w : Fin 3 → ℝ => radius w := by
      unfold radius radiusSq
      fun_prop
    filter_upwards [(isOpen_lt hr continuous_const).mem_nhds
      (show radius (0 : Fin 3 → ℝ) < c by rwa [radius_zero])] with w hw
    exact momentumDensity_phonon hT ħ hw
  have h := congrFun (DFunLike.congr_fun (h1.unique h2) (Pi.single 0 1)) 0
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq,
    Pi.single_eq_same, smul_eq_mul, mul_one] at h
  rw [h, hA, energyDensity_phonon hT hc]
  field_simp
  ring

/-- **`sT = ρ_n c²`** for phonons. -/
theorem temperature_mul_entropyDensity_phonon (hT : 0 < T) (hc : 0 < c) (ħ : ℝ) :
    T * entropyDensity ħ T (fun r => c * r) = normalDensity ħ T (fun r => c * r) * c ^ 2 := by
  rw [entropyDensity_phonon hT hc, normalDensity_phonon hT hc]
  field_simp

/-- **The heat capacity of phonons** per volume is `∂E/∂T = 3s`. -/
theorem hasDerivAt_energyDensity_phonon (hT : 0 < T) (hc : 0 < c) (ħ : ℝ) :
    HasDerivAt (fun T => energyDensity ħ T fun r => c * r)
      (3 * entropyDensity ħ T fun r => c * r) T := by
  have h : HasDerivAt (fun T : ℝ => π ^ 2 * T ^ 4 / (30 * ħ ^ 3 * c ^ 3))
      (π ^ 2 * (4 * T ^ 3) / (30 * ħ ^ 3 * c ^ 3)) T := by
    simpa using ((hasDerivAt_pow 4 T).const_mul (π ^ 2)).div_const (30 * ħ ^ 3 * c ^ 3)
  have he : (fun T => energyDensity ħ T fun r => c * r)
      =ᶠ[𝓝 T] fun T => π ^ 2 * T ^ 4 / (30 * ħ ^ 3 * c ^ 3) := by
    filter_upwards [Ioi_mem_nhds hT] with S hS
    exact energyDensity_phonon hS hc ħ
  refine (h.congr_of_eventuallyEq he).congr_deriv ?_
  rw [entropyDensity_phonon hT hc, energyDensity_phonon hT hc]
  field_simp

end PhysicsMath.CondensedMatter.Superfluidity
