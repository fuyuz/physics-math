module

public import PhysicsMath.Mathematics.HomogeneousPolarCoordinates
public import PhysicsMath.Mathematics.SphereDoppler
public import PhysicsMath.Mathematics.TransversePolarizations
public import PhysicsMath.ParticlePhysics.InfraredPhotons.SoftFactor
public import PhysicsMath.ParticlePhysics.RadiativeCorrections.FormFactors

/-!
# The emission of one photon of low energy

A photon with momentum `k` and polarization `ε` is emitted from the electron before or after a
scattering `ū' T u`. The two diagrams are a factor `p'·ε/p'·k - p·ε/p·k`, which is of degree
`-1` in `k` and independent of `T` and of the spin, times `ū' T u`, plus a remainder of degree
zero. The factor is `j·ε` with the current `j = p'/(p'·k) - p/(p·k)`, which is conserved, so the
sum over the polarizations is `-j·j ≥ 0`. Its mean over the directions of the photon gives the
function `f(q²)` of `SoftFactor.lean`, in every frame, so that the number of photons with
energies between `κ` and `E` is `(α/π) f log(E²/κ²)` per scattering. For small velocities it is
`(2α/3π) |𝐯' - 𝐯|² log(E/κ)`, which is the spectrum of Larmor's formula divided by the energy of
a photon.

## Physical assumptions
Feynman's rules for the two diagrams and for the density of the states of a photon are inputs.
Units `ħ = c = 1`, `α = e²/4π`.

## Main definitions
- `softCurrent P P' k`: `j`
- `softRemainder γ u' u T P P' k ε`
- `transverseCurrent m p p' k`: the part of `𝐣` transverse to `𝐤`
- `softPhotonNumber e m p p' κ E`

## Main results
- `emission_eq`: **the soft factor and the remainder**
- `sum_sq_softCurrent`: the sum over the polarizations
- `mean_neg_minkowski_softCurrent`: **the mean over the directions is `2f`**
- `softPhotonNumber_eq`: **the number of photons is `(α/π) f log(E²/κ²)`**
- `tendsto_infraredFunction_div_velocity`: small velocities

## References
- D. R. Yennie, S. C. Frautschi, H. Suura, *The infrared divergence phenomena and high-energy
  processes*, Ann. Phys. 13, 379 (1961)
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

/-! ### The soft factor -/

/-- **The current of the electron** that changes its momentum from `P` to `P'`,
`j = P'/(P'·k) - P/(P·k)`. -/
noncomputable def softCurrent (P P' k : FourVector) : FourVector :=
  (minkowski P' k)⁻¹ • P' - (minkowski P k)⁻¹ • P

theorem minkowski_softCurrent (P P' k ε : FourVector) :
    minkowski (softCurrent P P' k) ε
      = minkowski P' ε / minkowski P' k - minkowski P ε / minkowski P k := by
  simp only [softCurrent, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, div_eq_inv_mul]

/-- **The current is conserved**: `j·k = 0`. -/
theorem minkowski_softCurrent_self {P P' k : FourVector} (h : minkowski P k ≠ 0)
    (h' : minkowski P' k ≠ 0) : minkowski (softCurrent P P' k) k = 0 := by
  rw [minkowski_softCurrent, div_self h', div_self h, sub_self]

/-- `j` is of degree `-1` in `k`. -/
theorem softCurrent_smul (P P' k : FourVector) (c : ℝ) :
    softCurrent P P' (c • k) = c⁻¹ • softCurrent P P' k := by
  simp only [softCurrent, map_smul, smul_eq_mul, mul_inv, mul_smul, smul_sub]

/-- **The sum over the two polarizations** is `-j·j`. -/
theorem sum_sq_softCurrent {P P' k ε₁ ε₂ : FourVector} (hk : k ≠ 0) (hkk : minkowski k k = 0)
    (h11 : minkowski ε₁ ε₁ = -1) (h22 : minkowski ε₂ ε₂ = -1) (h12 : minkowski ε₁ ε₂ = 0)
    (h1 : minkowski ε₁ k = 0) (h2 : minkowski ε₂ k = 0) (h : minkowski P k ≠ 0)
    (h' : minkowski P' k ≠ 0) :
    minkowski (softCurrent P P' k) ε₁ ^ 2 + minkowski (softCurrent P P' k) ε₂ ^ 2
      = -minkowski (softCurrent P P' k) (softCurrent P P' k) := by
  set j := softCurrent P P' k with hj
  have hs := sum_sq_transverse hk hkk h11 h22 h12 h1 h2
    (ofRealCLM.toLinearMap ∘ₗ minkowski j) (by simp [hj, minkowski_softCurrent_self h h'])
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ofRealCLM_apply,
    normSq_ofReal, ← sq] at hs
  rw [hs, minkowski_eq_sum j j]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [minkowski_single_right]
  linear_combination (metricSign μ * j μ ^ 2) * metricSign_mul_self μ

/-! ### The two diagrams -/

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The part of the two diagrams that stays finite for `k → 0`,
`ū' ε̸ k̸ T u/(2p'·k) + ū' T k̸ ε̸ u/(2p·k)`. -/
noncomputable def softRemainder (γ : Fin 4 → Matrix n n ℂ) (u' u : n → ℂ) (T : Matrix n n ℂ)
    (P P' k ε : FourVector) : ℂ :=
  diracBar γ u' (slash γ ε * slash γ k * T) u / ((2 * minkowski P' k : ℝ) : ℂ)
    + diracBar γ u' (T * slash γ k * slash γ ε) u / ((2 * minkowski P k : ℝ) : ℂ)

omit [DecidableEq n] in
/-- **The remainder is of degree zero in `k`.** -/
theorem softRemainder_smul (u' u : n → ℂ) (T : Matrix n n ℂ) (P P' k ε : FourVector) {c : ℝ}
    (hc : c ≠ 0) :
    softRemainder γ u' u T P P' (c • k) ε = softRemainder γ u' u T P P' k ε := by
  have hs : slash γ (c • k) = (c : ℂ) • slash γ k := by
    rw [show slash γ (c • k) = c • slash γ k from map_smul (slashLinear γ) c k]
    exact (Complex.coe_smul c _).symm
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  simp only [softRemainder, hs, Matrix.mul_smul, Matrix.smul_mul, diracBar_smul, map_smul,
    smul_eq_mul]
  push_cast
  congr 1 <;>
  · rw [mul_left_comm (2 : ℂ), mul_div_mul_left _ _ hc']

/-- **The emission of one photon from the lines of the electron**: the soft factor `j·ε` times
the amplitude without the photon, plus a remainder of degree zero. -/
theorem emission_eq (h : IsGammaFamily γ) {m : ℝ} {P P' k ε : FourVector} {u u' : n → ℂ}
    (hu : slash γ P *ᵥ u = (m : ℂ) • u) (hu' : slash γ P' *ᵥ u' = (m : ℂ) • u')
    (T : Matrix n n ℂ) :
    diracBar γ u' (slash γ ε * (slash γ P' + slash γ k + (m : ℂ) • 1) * T) u
          / ((2 * minkowski P' k : ℝ) : ℂ)
        - diracBar γ u' (T * (slash γ P - slash γ k + (m : ℂ) • 1) * slash γ ε) u
          / ((2 * minkowski P k : ℝ) : ℂ)
      = (minkowski (softCurrent P P' k) ε : ℂ) * diracBar γ u' T u
        + softRemainder γ u' u T P P' k ε := by
  have hc := h.toIsClifford
  -- `ε̸ p̸' = -p̸' ε̸ + 2 ε·p'`, and `p̸'` acts on `ū'`
  have e1 : diracBar γ u' (slash γ ε * slash γ P' * T) u
      = ((2 * minkowski P' ε : ℝ) : ℂ) * diracBar γ u' T u
        - m * diracBar γ u' (slash γ ε * T) u := by
    have a : slash γ ε * slash γ P'
        = ((2 * minkowski P' ε : ℝ) : ℂ) • 1 - slash γ P' * slash γ ε := by
      rw [eq_sub_iff_add_eq, hc.slash_mul_slash_add, minkowski_comm]
    rw [a, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, diracBar_sub, diracBar_smul,
      Matrix.mul_assoc, diracBar_slash_mul h hu']
  have e2 : diracBar γ u' (T * slash γ P * slash γ ε) u
      = ((2 * minkowski P ε : ℝ) : ℂ) * diracBar γ u' T u
        - m * diracBar γ u' (T * slash γ ε) u := by
    have a : slash γ P * slash γ ε
        = ((2 * minkowski P ε : ℝ) : ℂ) • 1 - slash γ ε * slash γ P := by
      rw [eq_sub_iff_add_eq, hc.slash_mul_slash_add]
    rw [Matrix.mul_assoc, a, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, diracBar_sub,
      diracBar_smul, ← Matrix.mul_assoc, diracBar_mul_slash hu]
  rw [minkowski_softCurrent, softRemainder]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, diracBar_add, diracBar_sub, diracBar_smul, e1, e2]
  push_cast
  ring

/-! ### The mean over the directions of the photon -/

/-- The null vector `(1, n)` in the direction `n`. -/
def photonDirection (n : Space3) : FourVector := ![1, n 0, n 1, n 2]

private theorem minkowski_photonDirection (R : FourVector) (n : Space3) :
    minkowski R (photonDirection n) = R 0 - n ⬝ᵥ ![R 1, R 2, R 3] := by
  rw [minkowski_apply]
  simp only [photonDirection, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    dotProduct, Fin.sum_univ_three]
  ring

/-- A timelike vector that points to the future. -/
private def IsFuture (R : FourVector) : Prop := radius ![R 1, R 2, R 3] < R 0

private theorem isFuture_fourMomentum {m : ℝ} (hm : 0 < m) (p : Momentum) :
    IsFuture (fourMomentum m p) := by
  have h : radius ![fourMomentum m p 1, fourMomentum m p 2, fourMomentum m p 3] = ‖p‖ := by
    have e : (![fourMomentum m p 1, fourMomentum m p 2, fourMomentum m p 3] : Space3)
        = WithLp.ofLp p := by
      funext i
      fin_cases i <;> rfl
    rw [e, radius_eq_norm, WithLp.toLp_ofLp]
  have h0 : fourMomentum m p 0 = √(‖p‖ ^ 2 + m ^ 2) := rfl
  rw [IsFuture, h, h0, Real.lt_sqrt (norm_nonneg _)]
  exact lt_add_of_pos_right _ (pow_pos hm 2)

/-- On unit vectors `R·(1, n)` is at least `R⁰ - |𝐑|`. -/
private theorem le_minkowski_photonDirection (R : FourVector) {n : Space3} (hn : n ⬝ᵥ n = 1) :
    R 0 - radius ![R 1, R 2, R 3] ≤ minkowski R (photonDirection n) := by
  have h := dotProduct_le_radius_mul n ![R 1, R 2, R 3]
  have h1 : radius n = 1 := by
    rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
  rw [h1, one_mul] at h
  rw [minkowski_photonDirection]
  linarith

/-- `∮ dn/(R·(1, n))² = 4π/R²`. -/
private theorem integral_inv_sq_photonDirection {R : FourVector} (hR : IsFuture R) :
    ∫ n, (minkowski R (photonDirection n))⁻¹ ^ 2 ∂sphereMeasure 3 = 4 * π / minkowski R R := by
  set V : Space3 := ![R 1, R 2, R 3] with hV
  have h0 : 0 < R 0 := (radius_nonneg V).trans_lt hR
  have hv : radius ((R 0)⁻¹ • V) < 1 := by
    rw [radius_smul, abs_of_pos (inv_pos.2 h0), inv_mul_eq_div, div_lt_one h0]
    exact hR
  have e : ∀ n : Space3, (minkowski R (photonDirection n))⁻¹ ^ 2
      = (R 0)⁻¹ ^ 2 * (1 - n ⬝ᵥ ((R 0)⁻¹ • V))⁻¹ ^ 2 := by
    intro n
    rw [← mul_pow, ← mul_inv, dotProduct_smul, smul_eq_mul, mul_sub, mul_one,
      mul_inv_cancel_left₀ h0.ne', minkowski_photonDirection, ← hV]
  have hRR : minkowski R R = R 0 ^ 2 * (1 - ((R 0)⁻¹ • V) ⬝ᵥ ((R 0)⁻¹ • V)) := by
    have h : minkowski R R = R 0 ^ 2 - V ⬝ᵥ V := by
      rw [minkowski_apply]
      simp only [hV, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [h, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  simp only [e]
  rw [integral_const_mul, integral_sphere_doppler_sq hv, hRR, inv_pow, inv_mul_eq_div, div_div,
    mul_comm (1 - _)]

private theorem measurable_minkowski_photonDirection (R : FourVector) :
    Measurable fun n : Space3 => minkowski R (photonDirection n) := by
  simp only [minkowski_photonDirection, dotProduct, Fin.sum_univ_three]
  fun_prop

/-- **The mean of `-ω² j·j` over the directions of the photon is `2 f(q²)`**, in every frame. -/
theorem mean_neg_minkowski_softCurrent {m : ℝ} (hm : 0 < m) (p p' : Momentum) :
    (4 * π)⁻¹ * ∫ n, -minkowski
        (softCurrent (fourMomentum m p) (fourMomentum m p') (photonDirection n))
        (softCurrent (fourMomentum m p) (fourMomentum m p') (photonDirection n))
        ∂sphereMeasure 3
      = 2 * infraredFunction m (momentumTransfer m p p') := by
  set P := fourMomentum m p with hP
  set P' := fourMomentum m p' with hP'
  set q2 := momentumTransfer m p p' with hq2
  have hq : q2 ≤ 0 := momentumTransfer_nonpos m p p'
  have hPP : minkowski P P = m ^ 2 := minkowski_fourMomentum_self m p
  have hPP' : minkowski P' P' = m ^ 2 := minkowski_fourMomentum_self m p'
  have hcross : 2 * minkowski P P' = 2 * m ^ 2 - q2 := by
    have e : q2 = minkowski (P' - P) (P' - P) := rfl
    rw [e, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, hPP, hPP',
      minkowski_comm P' P]
    ring
  have hF : IsFuture P := isFuture_fourMomentum hm p
  have hF' : IsFuture P' := isFuture_fourMomentum hm p'
  set R : ℝ → FourVector := fun s => s • P + (1 - s) • P' with hR
  have hRF : ∀ s ∈ Icc (0 : ℝ) 1, IsFuture (R s) := by
    intro s hs
    have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    have e : (![R s 1, R s 2, R s 3] : Space3)
        = s • ![P 1, P 2, P 3] + (1 - s) • ![P' 1, P' 2, P' 3] := by
      funext i
      fin_cases i <;> rfl
    have e0 : R s 0 = s * P 0 + (1 - s) * P' 0 := rfl
    rw [IsFuture, e, e0]
    refine (radius_add_le _ _).trans_lt ?_
    rw [radius_smul, radius_smul, abs_of_nonneg hs.1, abs_of_nonneg h1s]
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]
      have h' : radius ![P' 1, P' 2, P' 3] < P' 0 := hF'
      simpa using h'
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hF h0)
      (mul_le_mul_of_nonneg_left (le_of_lt hF') h1s)
  have hRR : ∀ s, minkowski (R s) (R s) = m ^ 2 - q2 * (s * (1 - s)) := by
    intro s
    simp only [hR, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      minkowski_comm P' P, hPP, hPP']
    linear_combination (s * (1 - s)) * hcross
  have hRk : ∀ s n, minkowski (R s) (photonDirection n)
      = s * minkowski P (photonDirection n) + (1 - s) * minkowski P' (photonDirection n) := by
    intro s n
    simp only [hR, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  set δ : ℝ := min (P 0 - radius ![P 1, P 2, P 3]) (P' 0 - radius ![P' 1, P' 2, P' 3])
    with hδ
  have hδ0 : 0 < δ := lt_min (sub_pos.2 hF) (sub_pos.2 hF')
  have hae : ∀ᵐ n ∂sphereMeasure 3, δ ≤ minkowski P (photonDirection n)
      ∧ δ ≤ minkowski P' (photonDirection n) := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    exact ⟨(min_le_left _ _).trans (le_minkowski_photonDirection P hn),
      (min_le_right _ _).trans (le_minkowski_photonDirection P' hn)⟩
  have hbound : ∀ x : ℝ, δ ≤ x → ‖x⁻¹ ^ 2‖ ≤ δ⁻¹ ^ 2 := by
    intro x hx
    have hx0 := hδ0.trans_le hx
    rw [norm_pow, Real.norm_of_nonneg (inv_nonneg.2 hx0.le)]
    exact pow_le_pow_left₀ (inv_nonneg.2 hx0.le) (inv_anti₀ hδ0 hx) 2
  have hsq : ∀ Q : FourVector, (∀ᵐ n ∂sphereMeasure 3, δ ≤ minkowski Q (photonDirection n)) →
      Integrable (fun n => (minkowski Q (photonDirection n))⁻¹ ^ 2) (sphereMeasure 3) := by
    intro Q hQ
    refine Integrable.mono' (integrable_const (δ⁻¹ ^ 2))
      ((measurable_minkowski_photonDirection Q).inv.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hQ] with n hn
    exact hbound _ hn
  -- Feynman's parameter
  have hfeyn : ∀ a b : ℝ, 0 < a → 0 < b →
      ∫ s in (0 : ℝ)..1, (s * a + (1 - s) * b)⁻¹ ^ 2 = a⁻¹ * b⁻¹ := by
    intro a b ha hb
    have hpos : ∀ s ∈ uIcc (0 : ℝ) 1, 0 < s * a + (1 - s) * b := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hb
      exact add_pos_of_pos_of_nonneg (mul_pos h0 ha) (mul_nonneg (sub_nonneg.2 hs.2) hb.le)
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => s / (b * (s * a + (1 - s) * b)))
        ((s * a + (1 - s) * b)⁻¹ ^ 2) s := by
      intro s hs
      have h1 : HasDerivAt (fun s => s * a + (1 - s) * b) (a - b) s := by
        refine (((hasDerivAt_id s).mul_const a).add
          (((hasDerivAt_id s).const_sub 1).mul_const b)).congr_deriv ?_
        ring
      have hne := (hpos s hs).ne'
      refine ((hasDerivAt_id s).div (h1.const_mul b) (mul_ne_zero hb.ne' hne)).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    have hc : ContinuousOn (fun s => (s * a + (1 - s) * b)⁻¹ ^ 2) (uIcc 0 1) :=
      (ContinuousOn.inv₀ (by fun_prop) fun s hs => (hpos s hs).ne').pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    simp only [one_mul, sub_self, zero_mul, add_zero, zero_div, sub_zero]
    rw [one_div, mul_inv, mul_comm]
  have hmix : ∫ n, (minkowski P (photonDirection n))⁻¹ * (minkowski P' (photonDirection n))⁻¹
        ∂sphereMeasure 3
      = ∫ s in (0 : ℝ)..1, 4 * π / (m ^ 2 - q2 * (s * (1 - s))) := by
    have hint : Integrable (Function.uncurry fun (n : Space3) (s : ℝ) =>
        (minkowski (R s) (photonDirection n))⁻¹ ^ 2)
        ((sphereMeasure 3).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      have hm' : Measurable (Function.uncurry fun (n : Space3) (s : ℝ) =>
          (minkowski (R s) (photonDirection n))⁻¹ ^ 2) := by
        unfold Function.uncurry
        simp only [hRk]
        have a : Measurable fun z : Space3 × ℝ => minkowski P (photonDirection z.1) :=
          (measurable_minkowski_photonDirection P).comp measurable_fst
        have b : Measurable fun z : Space3 × ℝ => minkowski P' (photonDirection z.1) :=
          (measurable_minkowski_photonDirection P').comp measurable_fst
        exact (((measurable_snd.mul a).add ((measurable_const.sub measurable_snd).mul b)).inv
          ).pow_const 2
      refine Integrable.mono' (integrable_const (δ⁻¹ ^ 2)) hm'.aestronglyMeasurable ?_
      have h1 : ∀ᵐ z ∂(sphereMeasure 3).prod (volume.restrict (Ioc (0 : ℝ) 1)),
          δ ≤ minkowski P (photonDirection z.1) ∧ δ ≤ minkowski P' (photonDirection z.1) :=
        Measure.quasiMeasurePreserving_fst.ae hae
      have h2 : ∀ᵐ z ∂(sphereMeasure 3).prod (volume.restrict (Ioc (0 : ℝ) 1)),
          z.2 ∈ Ioc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [h1, h2] with z hz hs
      refine hbound _ ?_
      rw [hRk]
      have a := mul_le_mul_of_nonneg_left hz.1 hs.1.le
      have b := mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.2 hs.2)
      linear_combination a + b
    have e1 : ∫ n, (minkowski P (photonDirection n))⁻¹ * (minkowski P' (photonDirection n))⁻¹
          ∂sphereMeasure 3
        = ∫ n, (∫ s in Ioc (0 : ℝ) 1, (minkowski (R s) (photonDirection n))⁻¹ ^ 2)
          ∂sphereMeasure 3 := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with n hn
      rw [← intervalIntegral.integral_of_le zero_le_one]
      simp only [hRk]
      exact (hfeyn _ _ (hδ0.trans_le hn.1) (hδ0.trans_le hn.2)).symm
    rw [e1, integral_integral_swap hint, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [integral_inv_sq_photonDirection (hRF s (Ioc_subset_Icc_self hs)), hRR]
  have hjj : ∀ n, -minkowski (softCurrent P P' (photonDirection n))
        (softCurrent P P' (photonDirection n))
      = 2 * minkowski P P' * ((minkowski P (photonDirection n))⁻¹
          * (minkowski P' (photonDirection n))⁻¹)
        - m ^ 2 * (minkowski P (photonDirection n))⁻¹ ^ 2
        - m ^ 2 * (minkowski P' (photonDirection n))⁻¹ ^ 2 := by
    intro n
    simp only [softCurrent, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, minkowski_comm P' P, hPP, hPP']
    ring
  have hP2 := hsq P (hae.mono fun _ h => h.1)
  have hP'2 := hsq P' (hae.mono fun _ h => h.2)
  have hmixi : Integrable (fun n => (minkowski P (photonDirection n))⁻¹
      * (minkowski P' (photonDirection n))⁻¹) (sphereMeasure 3) := by
    refine Integrable.mono' (integrable_const (δ⁻¹ * δ⁻¹))
      ((measurable_minkowski_photonDirection P).inv.mul
        (measurable_minkowski_photonDirection P').inv).aestronglyMeasurable ?_
    filter_upwards [hae] with n hn
    have a := hδ0.trans_le hn.1
    have b := hδ0.trans_le hn.2
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 a.le),
      Real.norm_of_nonneg (inv_nonneg.2 b.le)]
    exact mul_le_mul (inv_anti₀ hδ0 hn.1) (inv_anti₀ hδ0 hn.2) (inv_nonneg.2 b.le)
      (inv_nonneg.2 hδ0.le)
  simp only [hjj]
  rw [integral_sub ((hmixi.const_mul (2 * minkowski P P')).sub' (hP2.const_mul (m ^ 2)))
      (hP'2.const_mul (m ^ 2)),
    integral_sub (hmixi.const_mul (2 * minkowski P P')) (hP2.const_mul (m ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_inv_sq_photonDirection hF, integral_inv_sq_photonDirection hF', hPP, hPP', hmix,
    hcross, infraredFunction]
  have hI : ∫ s in (0 : ℝ)..1, 4 * π / (m ^ 2 - q2 * (s * (1 - s)))
      = 4 * π * ∫ s in (0 : ℝ)..1, (m ^ 2 - q2 * (s * (1 - s)))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [div_eq_mul_inv]
  have hJ : ∫ s in (0 : ℝ)..1, (m ^ 2 - q2 / 2) / (m ^ 2 - q2 * (s * (1 - s)))
      = (m ^ 2 - q2 / 2) * ∫ s in (0 : ℝ)..1, (m ^ 2 - q2 * (s * (1 - s)))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [div_eq_mul_inv]
  rw [hI, hJ]
  have := Real.pi_ne_zero
  have := hm.ne'
  field_simp
  ring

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
