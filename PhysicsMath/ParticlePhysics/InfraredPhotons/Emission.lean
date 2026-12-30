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
energies between `κ` and `E` is `(α/π) f log(E²/κ²)` per scattering (`PhotonNumber.lean`).

## Physical assumptions
Feynman's rules for the two diagrams are inputs.
Units `ħ = c = 1`, `α = e²/4π`.

## Main definitions
- `softCurrent P P' k`: `j`
- `softRemainder γ u' u T P P' k ε`

## Main results
- `emission_eq`: **the soft factor and the remainder**
- `sum_sq_softCurrent`: the sum over the polarizations
- `mean_neg_minkowski_softCurrent`: **the mean over the directions is `2f`**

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

theorem minkowski_photonDirection (R : FourVector) (n : Space3) :
    minkowski R (photonDirection n) = R 0 - n ⬝ᵥ ![R 1, R 2, R 3] := by
  rw [minkowski_apply]
  simp only [photonDirection, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    dotProduct, Fin.sum_univ_three]
  ring

/-- A timelike vector that points to the future. -/
def IsFuture (R : FourVector) : Prop := radius ![R 1, R 2, R 3] < R 0

theorem isFuture_fourMomentum {m : ℝ} (hm : 0 < m) (p : Momentum) :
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
theorem le_minkowski_photonDirection (R : FourVector) {n : Space3} (hn : n ⬝ᵥ n = 1) :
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

end PhysicsMath.ParticlePhysics.InfraredPhotons
