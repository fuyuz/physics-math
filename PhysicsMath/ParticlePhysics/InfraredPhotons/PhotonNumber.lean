module

public import PhysicsMath.Mathematics.HomogeneousPolarCoordinates
public import PhysicsMath.Mathematics.SphereDoppler
public import PhysicsMath.Mathematics.TransversePolarizations
public import PhysicsMath.ParticlePhysics.InfraredPhotons.Emission
public import PhysicsMath.ParticlePhysics.InfraredPhotons.SoftFactor
public import PhysicsMath.ParticlePhysics.RadiativeCorrections.FormFactors

/-!
# The number of photons of low energy

The number of photons with energies between `κ` and `E` that are emitted when an electron is
scattered is `(α/π) f(q²) log(E²/κ²)`. For small velocities it is
`(2α/3π) |𝐯' - 𝐯|² log(E/κ)`, which is the spectrum of Larmor's formula divided by the energy of
a photon.

## Physical assumptions
Those of `Emission.lean`; the density of the states of a photon is an input.

## Main definitions
- `transverseCurrent m p p' k`: the part of `𝐣` transverse to `𝐤`
- `softPhotonNumber e m p p' κ E`

## Main results
- `integral_softSpectrum`, `softPhotonNumber_eq`: **the number of photons**
- `tendsto_infraredFunction_div_velocity`: small velocities

## References
- F. Bloch, A. Nordsieck, *Note on the Radiation Field of the Electron*, Phys. Rev. 52, 54 (1937)
- S. Weinberg, *Infrared Photons and Gravitons*, Phys. Rev. 140, B516 (1965)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §6.1
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.InfraredPhotons

open Matrix Complex MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.RadiativeCorrections
open scoped Real Topology RealInnerProductSpace

/-! ### The number of photons -/

/-- The four-momentum of a photon with the momentum `k`. -/
noncomputable abbrev photonMomentum (k : Momentum) : FourVector := fourMomentum 0 k

/-- The part of the current `𝐣` that is transverse to `𝐤`. -/
noncomputable def transverseCurrent (m : ℝ) (p p' k : Momentum) : Momentum :=
  let j := softCurrent (fourMomentum m p) (fourMomentum m p') (photonMomentum k)
  let J : Momentum := !₂[j 1, j 2, j 3]
  J - (⟪k, J⟫ / ‖k‖ ^ 2) • k

theorem inner_transverseCurrent (m : ℝ) (p p' k : Momentum) :
    ⟪k, transverseCurrent m p p' k⟫ = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact inner_zero_left _
  rw [transverseCurrent, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hk)), sub_self]

private theorem photonMomentum_eq_smul {k : Momentum} (hk : k ≠ 0) :
    photonMomentum k = ‖k‖ • photonDirection (‖k‖⁻¹ • WithLp.ofLp k) := by
  have h := norm_ne_zero_iff.2 hk
  have h0 : photonMomentum k 0 = ‖k‖ := by
    change √(‖k‖ ^ 2 + 0 ^ 2) = ‖k‖
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
  funext μ
  fin_cases μ
  · simpa [photonDirection] using h0
  all_goals simp [photonDirection, photonMomentum, fourMomentum, mul_inv_cancel_left₀ h]

private theorem minkowski_photonMomentum_pos {m : ℝ} (hm : 0 < m) (p : Momentum) {k : Momentum}
    (hk : k ≠ 0) : 0 < minkowski (fourMomentum m p) (photonMomentum k) := by
  have h := isFuture_fourMomentum hm p
  have hk0 := norm_pos_iff.2 hk
  have hn : (‖k‖⁻¹ • WithLp.ofLp k) ⬝ᵥ (‖k‖⁻¹ • WithLp.ofLp k) = 1 := by
    have h2 : WithLp.ofLp k ⬝ᵥ WithLp.ofLp k = ‖k‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [dotProduct, sq]
    rw [smul_dotProduct, dotProduct_smul, h2, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [photonMomentum_eq_smul hk, map_smul, smul_eq_mul]
  exact mul_pos hk0 ((sub_pos.2 h).trans_le (le_minkowski_photonDirection _ hn))

/-- **The square of the transverse current** is `-j·j`. -/
theorem norm_sq_transverseCurrent {m : ℝ} (hm : 0 < m) (p p' k : Momentum) :
    ‖transverseCurrent m p p' k‖ ^ 2
      = -minkowski (softCurrent (fourMomentum m p) (fourMomentum m p') (photonMomentum k))
        (softCurrent (fourMomentum m p) (fourMomentum m p') (photonMomentum k)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have h0 : photonMomentum 0 = 0 := by
      funext μ
      fin_cases μ <;> simp [photonMomentum, fourMomentum, particleEnergy, shellEnergy]
    have hj : softCurrent (fourMomentum m p) (fourMomentum m p') (photonMomentum 0) = 0 := by
      simp [softCurrent, h0]
    have hJ : transverseCurrent m p p' 0 = 0 := by
      have e : (!₂[(0 : ℝ), 0, 0] : Momentum) = 0 := by
        ext i
        fin_cases i <;> rfl
      simp [transverseCurrent, hj, e]
    rw [hJ, hj]
    simp
  set j := softCurrent (fourMomentum m p) (fourMomentum m p') (photonMomentum k) with hj
  set J : Momentum := !₂[j 1, j 2, j 3] with hJ
  have hk0 := norm_ne_zero_iff.2 hk
  have hcons : ‖k‖ * j 0 = ⟪k, J⟫ := by
    have h := minkowski_softCurrent_self (minkowski_photonMomentum_pos hm p hk).ne'
      (minkowski_photonMomentum_pos hm p' hk).ne'
    rw [← hj, minkowski_apply] at h
    have h0 : photonMomentum k 0 = ‖k‖ := by
      change √(‖k‖ ^ 2 + 0 ^ 2) = ‖k‖
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
    have h1 : photonMomentum k 1 = k 0 := rfl
    have h2 : photonMomentum k 2 = k 1 := rfl
    have h3 : photonMomentum k 3 = k 2 := rfl
    rw [h0, h1, h2, h3] at h
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [hJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial]
    linear_combination h
  have hjj : minkowski j j = j 0 ^ 2 - ‖J‖ ^ 2 := by
    rw [minkowski_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [hJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hT : transverseCurrent m p p' k = J - (⟪k, J⟫ / ‖k‖ ^ 2) • k := rfl
  rw [hT, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right,
    real_inner_comm k J, hjj, ← hcons]
  field_simp
  ring

/-- **The number of photons** with energies between `κ` and `E` that are emitted in a scattering,
`e² ∫ d³k/((2π)³ 2ω) (-j·j)`. -/
noncomputable def softPhotonNumber (e m : ℝ) (p p' : Momentum) (κ E : ℝ) : ℝ :=
  e ^ 2 * ∫ k in {k : Momentum | κ < ‖k‖ ∧ ‖k‖ < E},
    ‖transverseCurrent m p p' k‖ ^ 2 / ((2 * π) ^ 3 * (2 * ‖k‖))

/-- **The spectrum of the soft photons**: for a weight `φ(ω)`,
`∫_{κ<ω<E} φ(ω) |j_⊥|² d³k/((2π)³ 2ω) = (f/2π²) ∫_κ^E φ(ω) dω/ω`. -/
theorem integral_softSpectrum {m : ℝ} (hm : 0 < m) (p p' : Momentum) {κ E : ℝ} (hκ : 0 < κ)
    (hE : κ ≤ E) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ k in {k : Momentum | κ < ‖k‖ ∧ ‖k‖ < E},
        φ ‖k‖ * (‖transverseCurrent m p p' k‖ ^ 2 / ((2 * π) ^ 3 * (2 * ‖k‖)))
      = infraredFunction m (momentumTransfer m p p') / (2 * π ^ 2)
        * ∫ r in κ..E, φ r / r := by
  set P := fourMomentum m p with hP
  set P' := fourMomentum m p' with hP'
  have hF : IsFuture P := isFuture_fourMomentum hm p
  have hF' : IsFuture P' := isFuture_fourMomentum hm p'
  -- the denominators, continuous everywhere
  set a : FourVector → Space3 → ℝ := fun Q y =>
    max (Q 0 - radius ![Q 1, Q 2, Q 3]) (minkowski Q (photonDirection y)) with ha
  set g : Space3 → ℝ := fun y =>
    2 * minkowski P P' * ((a P y)⁻¹ * (a P' y)⁻¹) - m ^ 2 * (a P y)⁻¹ ^ 2
      - m ^ 2 * (a P' y)⁻¹ ^ 2 with hg
  have hac : ∀ Q, IsFuture Q → Continuous fun y => (a Q y)⁻¹ := by
    intro Q hQ
    refine Continuous.inv₀ (continuous_const.max ?_) fun y =>
      ((sub_pos.2 hQ).trans_le (le_max_left _ _)).ne'
    simp only [minkowski_photonDirection, dotProduct, Fin.sum_univ_three]
    fun_prop
  have hgc : Continuous g :=
    ((continuous_const.mul ((hac P hF).mul (hac P' hF'))).sub
      (continuous_const.mul ((hac P hF).pow 2))).sub
      (continuous_const.mul ((hac P' hF').pow 2))
  have hgj : ∀ n : Space3, n ⬝ᵥ n = 1 → g n
      = -minkowski (softCurrent P P' (photonDirection n))
        (softCurrent P P' (photonDirection n)) := by
    intro n hn
    have e1 : ∀ Q : FourVector, a Q n = minkowski Q (photonDirection n) := fun Q =>
      max_eq_right (le_minkowski_photonDirection Q hn)
    have hPP : minkowski P P = m ^ 2 := minkowski_fourMomentum_self m p
    have hPP' : minkowski P' P' = m ^ 2 := minkowski_fourMomentum_self m p'
    simp only [hg, e1, softCurrent, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, minkowski_comm P' P, hPP, hPP']
    ring
  set w : ℝ → ℝ := (Ioo κ E).indicator fun r => φ r * (r ^ 3)⁻¹ * ((2 * π) ^ 3 * 2)⁻¹ with hw
  have hw2 : ∀ r, r ^ 2 * w r
      = (Ioo κ E).indicator (fun r => φ r / r * ((2 * π) ^ 3 * 2)⁻¹) r := by
    intro r
    by_cases hr : r ∈ Ioo κ E
    · have h0 := (hκ.trans hr.1).ne'
      rw [hw, indicator_of_mem hr, indicator_of_mem hr]
      field_simp
    · rw [hw, indicator_of_notMem hr, indicator_of_notMem hr, mul_zero]
  have hwi : IntegrableOn (fun r => r ^ 2 * w r) (Ioi 0) := by
    simp only [hw2]
    refine Integrable.integrableOn ((integrable_indicator_iff measurableSet_Ioo).2 ?_)
    refine (ContinuousOn.integrableOn_Icc (ContinuousOn.mul ?_ continuousOn_const)).mono_set
      Ioo_subset_Icc_self
    exact hφ.continuousOn.div continuousOn_id fun r hr => (hκ.trans_le hr.1).ne'
  have hwv : ∫ r in Ioi (0 : ℝ), r ^ 2 * w r
      = (∫ r in κ..E, φ r / r) * ((2 * π) ^ 3 * 2)⁻¹ := by
    have hsub : Ioo κ E ⊆ Ioi 0 := fun r hr => hκ.trans hr.1
    simp only [hw2]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hsub,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hE,
      intervalIntegral.integral_mul_const]
  have hpt : ∀ k : Momentum,
      {k : Momentum | κ < ‖k‖ ∧ ‖k‖ < E}.indicator
          (fun k => φ ‖k‖ * (‖transverseCurrent m p p' k‖ ^ 2 / ((2 * π) ^ 3 * (2 * ‖k‖)))) k
        = w (radius (WithLp.ofLp k))
          * g ((radius (WithLp.ofLp k))⁻¹ • WithLp.ofLp k) := by
    intro k
    have hr : radius (WithLp.ofLp k) = ‖k‖ := by rw [radius_eq_norm, WithLp.toLp_ofLp]
    rw [hr]
    by_cases hk : κ < ‖k‖ ∧ ‖k‖ < E
    · have hk0 : k ≠ 0 := norm_pos_iff.1 (hκ.trans hk.1)
      have h0 := (hκ.trans hk.1).ne'
      have hn : (‖k‖⁻¹ • WithLp.ofLp k) ⬝ᵥ (‖k‖⁻¹ • WithLp.ofLp k) = 1 := by
        have h2 : WithLp.ofLp k ⬝ᵥ WithLp.ofLp k = ‖k‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp only [dotProduct, sq]
        rw [smul_dotProduct, dotProduct_smul, h2, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [indicator_of_mem (show k ∈ {k : Momentum | κ < ‖k‖ ∧ ‖k‖ < E} from hk), hw,
        indicator_of_mem (show ‖k‖ ∈ Ioo κ E from hk), hgj _ hn,
        norm_sq_transverseCurrent hm, photonMomentum_eq_smul hk0, ← hP, ← hP',
        softCurrent_smul]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp
    · rw [indicator_of_notMem (show k ∉ {k : Momentum | κ < ‖k‖ ∧ ‖k‖ < E} from hk), hw,
        indicator_of_notMem (show ‖k‖ ∉ Ioo κ E from hk), zero_mul]
  have hset : MeasurableSet {k : Momentum | κ < ‖k‖ ∧ ‖k‖ < E} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hsphere : sphereIntegral g = 4 * π * (2 * infraredFunction m (momentumTransfer m p p')) := by
    have h1 : sphereIntegral g = ∫ n, g n ∂sphereMeasure 3 :=
      (integral_map measurable_ofLp_sphere.aemeasurable hgc.aestronglyMeasurable).symm
    have h2 := mean_neg_minkowski_softCurrent hm p p'
    rw [← hP, ← hP', inv_mul_eq_iff_eq_mul₀ (mul_ne_zero four_ne_zero Real.pi_ne_zero)] at h2
    rw [h1, ← h2]
    refine integral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    exact hgj n hn
  rw [← integral_indicator hset]
  simp only [hpt]
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      (fun y => w (radius y) * g ((radius y)⁻¹ • y)),
    integral_radial_mul_direction hgc hwi, hwv, hsphere]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **The number of photons of low energy** is `(α/π) f(q²) log(E²/κ²)`. -/
theorem softPhotonNumber_eq (e : ℝ) {m : ℝ} (hm : 0 < m) (p p' : Momentum) {κ E : ℝ}
    (hκ : 0 < κ) (hE : κ ≤ E) :
    softPhotonNumber e m p p' κ E
      = e ^ 2 / (4 * π) / π * infraredFunction m (momentumTransfer m p p')
        * Real.log (E ^ 2 / κ ^ 2) := by
  have h := integral_softSpectrum hm p p' hκ hE (φ := fun _ => 1) continuous_const
  simp only [one_mul, one_div] at h
  rw [softPhotonNumber, h, integral_inv_of_pos hκ (hκ.trans_le hE), ← div_pow, Real.log_pow,
    Nat.cast_ofNat]
  have := Real.pi_ne_zero
  field_simp
  ring

/-! ### Small velocities -/

/-- **For small velocities** `f ≈ |𝐩' - 𝐩|²/3m²`. With `softPhotonNumber_eq` the number of
photons is `(2α/3π) |𝐯' - 𝐯|² log(E/κ)`. -/
theorem tendsto_infraredFunction_div_velocity {m : ℝ} (hm : 0 < m) :
    Tendsto (fun x : Momentum × Momentum =>
        infraredFunction m (momentumTransfer m x.1 x.2) / (‖x.2 - x.1‖ ^ 2 / m ^ 2))
      (𝓝[{x | x.1 ≠ x.2}] 0) (𝓝 (1 / 3)) := by
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have hq : ∀ x : Momentum × Momentum, momentumTransfer m x.1 x.2
      = (particleEnergy m x.2 - particleEnergy m x.1) ^ 2 - ‖x.2 - x.1‖ ^ 2 := by
    intro x
    rw [momentumTransfer, minkowski_apply, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_three]
    simp only [fourMomentum, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hE : ∀ p : Momentum, m ≤ particleEnergy m p := fun p => by
    change m ≤ √(‖p‖ ^ 2 + m ^ 2)
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  -- `(E' - E)² ≤ |p' - p|² (|p| + |p'|)²/4m²`
  have hdE : ∀ x : Momentum × Momentum, (particleEnergy m x.2 - particleEnergy m x.1) ^ 2
      ≤ ‖x.2 - x.1‖ ^ 2 * ((‖x.2‖ + ‖x.1‖) / (2 * m)) ^ 2 := by
    intro x
    have hsq : ∀ p : Momentum, particleEnergy m p ^ 2 = ‖p‖ ^ 2 + m ^ 2 := fun p =>
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hs : 0 < particleEnergy m x.2 + particleEnergy m x.1 := by
      linarith [hE x.1, hE x.2]
    have e : (particleEnergy m x.2 - particleEnergy m x.1)
          * (particleEnergy m x.2 + particleEnergy m x.1)
        = (‖x.2‖ - ‖x.1‖) * (‖x.2‖ + ‖x.1‖) := by
      linear_combination hsq x.2 - hsq x.1
    have h1 : |particleEnergy m x.2 - particleEnergy m x.1|
        ≤ ‖x.2 - x.1‖ * ((‖x.2‖ + ‖x.1‖) / (2 * m)) := by
      have h2 : |particleEnergy m x.2 - particleEnergy m x.1| * (2 * m)
          ≤ ‖x.2 - x.1‖ * (‖x.2‖ + ‖x.1‖) := by
        refine (mul_le_mul_of_nonneg_left (show 2 * m
          ≤ particleEnergy m x.2 + particleEnergy m x.1 by linarith [hE x.1, hE x.2])
          (abs_nonneg _)).trans ?_
        rw [← abs_of_pos hs, ← abs_mul, e, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _) :
            (0 : ℝ) ≤ ‖x.2‖ + ‖x.1‖)]
        exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [mul_div_assoc', le_div_iff₀ (mul_pos two_pos hm)]
      exact h2
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs, mul_pow] at this
  set l := 𝓝[{x : Momentum × Momentum | x.1 ≠ x.2}] 0 with hl
  have hne : ∀ᶠ x in l, 0 < ‖x.2 - x.1‖ := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hx))
  set r : Momentum × Momentum → ℝ := fun x =>
    -momentumTransfer m x.1 x.2 / ‖x.2 - x.1‖ ^ 2 with hr
  have hr1 : Tendsto r l (𝓝 1) := by
    have hb : Tendsto (fun x : Momentum × Momentum => ((‖x.2‖ + ‖x.1‖) / (2 * m)) ^ 2) l
        (𝓝 0) := by
      have h : Continuous fun x : Momentum × Momentum => ((‖x.2‖ + ‖x.1‖) / (2 * m)) ^ 2 := by
        fun_prop
      have h0 := h.tendsto 0
      simp only [Prod.snd_zero, Prod.fst_zero, norm_zero, add_zero, zero_div,
        zero_pow two_ne_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hlow := hb.const_sub 1
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hne] with x hx
      rw [hr]
      dsimp only
      rw [le_div_iff₀ (pow_pos hx 2), hq]
      linear_combination hdE x
    · filter_upwards [hne] with x hx
      rw [hr]
      dsimp only
      rw [div_le_one (pow_pos hx 2), hq]
      linear_combination sq_nonneg (particleEnergy m x.2 - particleEnergy m x.1)
  have hq0 : Tendsto (fun x : Momentum × Momentum => momentumTransfer m x.1 x.2) l (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun x : Momentum × Momentum => momentumTransfer m x.1 x.2 := by
        have h : Continuous (particleEnergy m) := by
          unfold particleEnergy
          fun_prop
        simp only [hq]
        fun_prop
      have h0 := hc.tendsto 0
      simp only [Prod.fst_zero, Prod.snd_zero] at h0
      have e0 : momentumTransfer m 0 0 = 0 := by simp [momentumTransfer]
      rw [e0] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact momentumTransfer_neg hm.ne' hx
  have h := ((tendsto_infraredFunction_div hm).comp hq0).mul (hr1.div_const 3)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hne, self_mem_nhdsWithin] with x hx hx'
  have hq' := (momentumTransfer_neg hm.ne' hx').ne
  simp only [Function.comp_apply, hr]
  have := hm.ne'
  have := hx.ne'
  field_simp

end PhysicsMath.ParticlePhysics.InfraredPhotons
