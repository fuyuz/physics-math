module

public import PhysicsMath.Mathematics.ShiftedRadialLog
public import PhysicsMath.Mathematics.TwoDenominators
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Contractions
public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.LoopIntegrals
public import PhysicsMath.ParticlePhysics.VacuumPolarization.Loop

/-!
# The self-energy of the electron at one loop

An electron of momentum `p` emits a photon and absorbs it again. With Feynman's rules in
Feynman's gauge this adds to the operator `p̸ - m` of the Dirac equation the matrix `-Σ(p)` with

`Σ(p) = -i e² ∫d⁴k/(2π)⁴ γ^μ (k̸ + m) γ_μ [1/(D₁ D₃(M)) - 1/(D₁ D₃(Λ))]`,

`D₁ = k² - m² + iε`, `D₃(M) = (k - p)² - M² + iε`. Here `M` is the mass of the photon and `Λ` the
heavy mass of the regulator of Pauli and Villars. The integral is **first over `k⁰`, then over the
space part** of `k`. Both converge absolutely, for every real four-momentum `p`. The limit
`ε → 0+` is

`Σ(p) = (α/2π) ∫₀¹ dx (2m - x p̸) log(Δ_Λ/Δ_M)`, `Δ_M = (1-x) m² + x M² - x (1-x) p²`,

below the threshold `p² < (m + M)²` and on the mass shell `p² = m²`.

## Physical assumptions
The amplitude above (Feynman's rules of quantum electrodynamics), the regularization of Pauli and
Villars and the order of the integrals are inputs that describe the interaction; no postulate is
added. `ħ = c = 1`, signature `(+, -, -, -)`, `α = e²/4π`.

## Main definitions
- `selfEnergy γ e m M Λ ε p` (the iterated integral, a matrix) and `selfEnergyDelta m M p² x = Δ_M`,
  both defined in `LoopIntegrals.lean`
- `selfEnergyScalar`, `selfEnergyVector`, `selfEnergyLimit`: the limit `ε → 0+`,
  `Σ = A(p²) - B(p²) p̸`

## Main results
- `integrable_selfEnergy_energy`, `integrable_selfEnergy_space`: the two integrals converge
  absolutely
- `selfEnergy_eq`: the value at finite `ε`, with the complex logarithm
- `tendsto_selfEnergy_apply`: **the limit `ε → 0+`**

## Not covered
The derivation of the amplitude from the quantized fields; momenta above the threshold, where
`Σ` has an imaginary part.

## References
- R. P. Feynman, *Space-Time Approach to Quantum Electrodynamics*, Phys. Rev. 76, 769 (1949)
- W. Pauli, F. Villars, *On the Invariant Regularization in Relativistic Quantum Theory*,
  Rev. Mod. Phys. 21, 434 (1949)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ElectronSelfEnergy

open Matrix Complex MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.RadiativeCorrections
  PhysicsMath.ParticlePhysics.VacuumPolarization
open scoped Real Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-! ### The self-energy -/

private theorem selfEnergyIntegrand_apply (h : IsClifford γ) (m M Λ ε : ℝ) (p k : FourVector)
    (i j : n) :
    selfEnergyIntegrand γ m M Λ ε p k i j
      = linearNumerator (4 * m * (1 : Matrix n n ℂ) i j)
          (fun α => -2 * metricSign α * γ α i j) k * selfEnergyDenominators m M Λ ε p k := by
  have hs : slash γ k i j = ∑ α, (metricSign α : ℂ) * k α * γ α i j := by
    simp [slash, Matrix.sum_apply, Matrix.smul_apply]
  rw [selfEnergyIntegrand, gammaContract_add, gammaContract_smul, gammaContract_slash h,
    gammaContract_one h, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.smul_apply, hs, linearNumerator, smul_eq_mul, mul_comm]
  congr 1
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun α _ => by ring

/-- **The integral over the energy converges absolutely**, for every four-momentum `p`. -/
theorem integrable_selfEnergy_energy (h : IsClifford γ) (m M Λ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (p : FourVector) (k : Momentum) (i j : n) :
    Integrable fun t : ℝ => selfEnergyIntegrand γ m M Λ ε p (timeSpace t k) i j := by
  simp only [selfEnergyIntegrand_apply h, selfEnergyDenominators, mul_sub]
  exact (integrable_linear_energy _ _ m p hε M k).sub (integrable_linear_energy _ _ m p hε Λ k)

/-- **The integral over space converges absolutely**, for every four-momentum `p`. -/
theorem integrable_selfEnergy_space (h : IsClifford γ) (m M Λ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (p : FourVector) (i j : n) :
    Integrable fun k : Momentum =>
      ∫ t : ℝ, selfEnergyIntegrand γ m M Λ ε p (timeSpace t k) i j := by
  simp only [selfEnergyIntegrand_apply h]
  exact integrable_linear_space _ _ m M Λ p hε

/-- **The self-energy at finite `ε`**:
`Σ(p) = (α/2π) ∫₀¹ (2m - x p̸) [log(Δ_Λ - iε) - log(Δ_M - iε)] dx`. -/
theorem selfEnergy_eq (h : IsClifford γ) (e m M Λ : ℝ) {ε : ℝ} (hε : 0 < ε) (p : FourVector) :
    selfEnergy γ e m M Λ ε p
      = ((e ^ 2 / (4 * π) / (2 * π) : ℝ) : ℂ)
        • ((2 * (m : ℂ) * ∫ x in Ioc (0 : ℝ) 1,
              selfEnergyLogEps m M Λ ε (minkowski p p) x) • (1 : Matrix n n ℂ)
          - (∫ x in Ioc (0 : ℝ) 1,
              (x : ℂ) * selfEnergyLogEps m M Λ ε (minkowski p p) x) • slash γ p) := by
  ext i j
  set L := selfEnergyLogEps m M Λ ε (minkowski p p) with hL
  have hLc : Continuous L := continuous_selfEnergyLogEps m M Λ _ hε
  have hs : slash γ p i j = ∑ α, (metricSign α : ℂ) * p α * γ α i j := by
    simp [slash, Matrix.sum_apply, Matrix.smul_apply]
  have hN : ∀ x : ℝ, linearNumerator (4 * m * (1 : Matrix n n ℂ) i j)
      (fun α => -2 * metricSign α * γ α i j) (x • p) * L x
      = 4 * m * (1 : Matrix n n ℂ) i j * L x - 2 * slash γ p i j * ((x : ℂ) * L x) := by
    intro x
    have hsum : ∑ α, -2 * (metricSign α : ℂ) * γ α i j * (((x • p) α : ℝ) : ℂ)
        = -2 * x * slash γ p i j := by
      rw [hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ofReal_mul]
      ring
    rw [linearNumerator, hsum]
    ring
  have hi : ∫ x in Ioc (0 : ℝ) 1, linearNumerator (4 * m * (1 : Matrix n n ℂ) i j)
      (fun α => -2 * metricSign α * γ α i j) (x • p) * L x
      = 4 * m * (1 : Matrix n n ℂ) i j * (∫ x in Ioc (0 : ℝ) 1, L x)
        - 2 * slash γ p i j * ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) * L x := by
    have h1 : IntegrableOn L (Ioc 0 1) := hLc.integrableOn_Ioc
    have h2 : IntegrableOn (fun x : ℝ => (x : ℂ) * L x) (Ioc 0 1) :=
      (continuous_ofReal.mul hLc).integrableOn_Ioc
    simp only [hN]
    rw [integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]
  simp only [selfEnergy, Matrix.of_apply, selfEnergyIntegrand_apply h]
  rw [linear_loopIntegral _ _ m M Λ p hε, ← hL, hi]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  linear_combination (-(8 * (e : ℂ) ^ 2 * (2 * (m : ℂ) * (1 : Matrix n n ℂ) i j
    * (∫ x in Ioc (0 : ℝ) 1, L x)
    - slash γ p i j * ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) * L x))) * I_mul_I

/-! ### The limit `ε → 0+` -/

/-- `log(Δ_Λ/Δ_M)`. -/
noncomputable def selfEnergyLog (m M Λ p2 x : ℝ) : ℝ :=
  Real.log (selfEnergyDelta m Λ p2 x) - Real.log (selfEnergyDelta m M p2 x)

/-- The part of `Σ` that is a multiple of the unit matrix, `A(p²) = (α/2π) 2m ∫ log(Δ_Λ/Δ_M)`. -/
noncomputable def selfEnergyScalar (α m M Λ p2 : ℝ) : ℝ :=
  α / (2 * π) * (2 * m * ∫ x in (0 : ℝ)..1, selfEnergyLog m M Λ p2 x)

/-- The coefficient of `-p̸` in `Σ`, `B(p²) = (α/2π) ∫ x log(Δ_Λ/Δ_M)`. -/
noncomputable def selfEnergyVector (α m M Λ p2 : ℝ) : ℝ :=
  α / (2 * π) * ∫ x in (0 : ℝ)..1, x * selfEnergyLog m M Λ p2 x

/-- **The self-energy in the limit `ε → 0+`**, `Σ(p) = A(p²) - B(p²) p̸`. -/
noncomputable def selfEnergyLimit (γ : Fin 4 → Matrix n n ℂ) (α m M Λ : ℝ) (p : FourVector) :
    Matrix n n ℂ :=
  (selfEnergyScalar α m M Λ (minkowski p p) : ℂ) • (1 : Matrix n n ℂ)
    - (selfEnergyVector α m M Λ (minkowski p p) : ℂ) • slash γ p

/-- Below the threshold, and on the mass shell also for a massless photon, `Δ` is at least a
multiple of `(1 - x)²`. -/
theorem exists_mul_sq_le_selfEnergyDelta {m M p2 : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hp : p2 < (m + M) ^ 2 ∨ p2 = m ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc (0 : ℝ) 1, c * (1 - x) ^ 2 ≤ selfEnergyDelta m M p2 x := by
  rcases hM.eq_or_lt with rfl | hM'
  · have hp' : p2 ≤ m ^ 2 := by
      rcases hp with h | h
      · rw [add_zero] at h
        exact h.le
      · exact h.le
    refine ⟨m ^ 2, by positivity, fun x hx => ?_⟩
    have h := mul_le_mul_of_nonneg_left hp' (mul_nonneg hx.1 (sub_nonneg.2 hx.2))
    have e : selfEnergyDelta m 0 p2 x
        = m ^ 2 * (1 - x) ^ 2 + (x * (1 - x) * m ^ 2 - x * (1 - x) * p2) := by
      unfold selfEnergyDelta
      ring
    linarith
  · have hp' : p2 < (m + M) ^ 2 := by
      rcases hp with h | h
      · exact h
      · rw [h]
        exact pow_lt_pow_left₀ (by linarith) hm.le two_ne_zero
    have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < selfEnergyDelta m M p2 x := by
      intro x hx
      have e : selfEnergyDelta m M p2 x
          = ((1 - x) * m - x * M) ^ 2 + x * (1 - x) * ((m + M) ^ 2 - p2) := by
        unfold selfEnergyDelta
        ring
      rcases hx.1.eq_or_lt with rfl | h0
      · simp only [selfEnergyDelta, sub_zero, one_mul, zero_mul, add_zero]
        positivity
      rcases hx.2.eq_or_lt with rfl | h1
      · simp only [selfEnergyDelta, sub_self, zero_mul, zero_add, one_mul, mul_zero, sub_zero]
        positivity
      rw [e]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (mul_pos h0 (sub_pos.2 h1)) (sub_pos.2 hp'))
    obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      (continuous_selfEnergyDelta m M p2).continuousOn
    refine ⟨_, hpos y hy, fun x hx => ?_⟩
    have h1 : (1 - x) ^ 2 ≤ 1 :=
      pow_le_one₀ (sub_nonneg.2 hx.2) (by linarith [hx.1])
    exact (mul_le_of_le_one_right (hpos y hy).le h1).trans (hmin hx)

private theorem intervalIntegrable_log_one_sub :
    IntervalIntegrable (fun x : ℝ => Real.log (1 - x)) volume 0 1 := by
  have h : IntervalIntegrable Real.log volume 1 0 := intervalIntegral.intervalIntegrable_log'
  simpa using h.comp_sub_left 1

/-- `∫ log(Δ - iε) f → ∫ log Δ f` below the threshold. -/
private theorem tendsto_integral_log_delta {m M p2 : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hp : p2 < (m + M) ^ 2 ∨ p2 = m ^ 2) {f : ℝ → ℂ} (hf : Continuous f) :
    Tendsto (fun ε : ℝ => ∫ x in Ioc (0 : ℝ) 1,
        f x * Complex.log ((selfEnergyDelta m M p2 x : ℂ) - ε * I)) (𝓝[>] 0)
      (𝓝 (∫ x in Ioc (0 : ℝ) 1, f x * (Real.log (selfEnergyDelta m M p2 x) : ℂ))) ∧
    IntegrableOn (fun x => f x * (Real.log (selfEnergyDelta m M p2 x) : ℂ)) (Ioc 0 1) := by
  obtain ⟨c, hc, hlow⟩ := exists_mul_sq_le_selfEnergyDelta hm hM hp
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_selfEnergyDelta m M p2).continuousOn
  set bound : ℝ → ℝ := fun x =>
    F * (|Real.log c| + 2 * |Real.log (1 - x)| + |Real.log (D + 1)| + π) with hbound
  have hbi : IntegrableOn bound (Ioc 0 1) := by
    have h1 : IntegrableOn (fun x : ℝ => |Real.log (1 - x)|) (Ioc 0 1) := by
      have := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        intervalIntegrable_log_one_sub
      exact this.norm
    refine Integrable.const_mul ?_ _
    exact (((integrable_const _).add (h1.const_mul 2)).add (integrable_const _)).add
      (integrable_const _)
  have hae : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), x ∈ Ioo (0 : ℝ) 1 := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have key : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ r : ℝ, selfEnergyDelta m M p2 x ≤ r →
      r ≤ selfEnergyDelta m M p2 x + 1 → |Real.log r| ≤
        |Real.log c| + 2 * |Real.log (1 - x)| + |Real.log (D + 1)| := by
    intro x hx r h1 h2
    have hx' : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have h1x : 0 < 1 - x := sub_pos.2 hx.2
    have h2x : 0 < (1 - x) ^ 2 := pow_pos h1x 2
    have hr : 0 < r := (mul_pos hc h2x).trans_le ((hlow x hx').trans h1)
    have hD' : r ≤ D + 1 :=
      h2.trans (by linarith [(le_abs_self _).trans (hD x hx')])
    have hl := Real.log_le_log (mul_pos hc h2x) ((hlow x hx').trans h1)
    rw [Real.log_mul hc.ne' h2x.ne', Real.log_pow, Nat.cast_ofNat] at hl
    have hu := Real.log_le_log hr hD'
    have a1 := neg_abs_le (Real.log c)
    have a2 := neg_abs_le (Real.log (1 - x))
    have a3 := le_abs_self (Real.log (D + 1))
    have a4 := abs_nonneg (Real.log c)
    have a5 := abs_nonneg (Real.log (1 - x))
    have a6 := abs_nonneg (Real.log (D + 1))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0 (left_mem_Icc.2 zero_le_one))
  have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < selfEnergyDelta m M p2 x := fun x hx =>
    (mul_pos hc (pow_pos (sub_pos.2 hx.2) 2)).trans_le (hlow x (Ioo_subset_Icc_self hx))
  refine ⟨tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbi ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (hf.mul (Continuous.clog ?_ fun x => ofReal_sub_mul_I_mem_slitPlane _ hε)
      ).aestronglyMeasurable
    exact (continuous_ofReal.comp (continuous_selfEnergyDelta m M p2)).sub continuous_const
  · filter_upwards [self_mem_nhdsWithin,
      (Ioo_mem_nhdsGT zero_lt_one : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0)] with ε hε hε1
    filter_upwards [hae] with x hx
    have hΔ := hpos x hx
    set z : ℂ := (selfEnergyDelta m M p2 x : ℂ) - ε * I with hz
    have h1 : selfEnergyDelta m M p2 x ≤ ‖z‖ := by
      have := abs_re_le_norm z
      simpa [hz, abs_of_pos hΔ] using this
    have h2 : ‖z‖ ≤ selfEnergyDelta m M p2 x + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_real, norm_mul, norm_real, norm_I, mul_one, Real.norm_of_nonneg hΔ.le,
        Real.norm_of_nonneg (le_of_lt hε)]
      linarith [hε1.2]
    have hlog : ‖Complex.log z‖
        ≤ |Real.log c| + 2 * |Real.log (1 - x)| + |Real.log (D + 1)| + π := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [log_re, log_im]
      exact add_le_add (key x hx _ h1 h2) (abs_arg_le_pi z)
    rw [norm_mul]
    exact mul_le_mul (hF x (Ioo_subset_Icc_self hx)) hlog (norm_nonneg _) hF0
  · filter_upwards [hae] with x hx
    have hΔ := hpos x hx
    rw [ofReal_log hΔ.le]
    have h0 : Tendsto (fun ε : ℝ => (selfEnergyDelta m M p2 x : ℂ) - ε * I) (𝓝[>] 0)
        (𝓝 (selfEnergyDelta m M p2 x : ℂ)) := by
      have : Continuous fun ε : ℝ => (selfEnergyDelta m M p2 x : ℂ) - ε * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (h0.clog (ofReal_mem_slitPlane.2 hΔ)).const_mul _
  · refine hbi.mono' ?_ ?_
    · exact (hf.measurable.mul (continuous_selfEnergyDelta m M p2).measurable.log.complex_ofReal
        ).aestronglyMeasurable
    · filter_upwards [hae] with x hx
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      refine mul_le_mul (hF x (Ioo_subset_Icc_self hx)) ?_ (abs_nonneg _) hF0
      exact (key x hx _ le_rfl (by linarith)).trans (le_add_of_nonneg_right Real.pi_pos.le)

theorem belowThreshold_mono {m M Λ p2 : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hΛ : M ≤ Λ)
    (hp : p2 < (m + M) ^ 2 ∨ p2 = m ^ 2) : p2 < (m + Λ) ^ 2 ∨ p2 = m ^ 2 :=
  hp.imp_left fun h => h.trans_le (pow_le_pow_left₀ (by linarith) (by linarith) 2)

/-- `Δ` decreases when `p²` grows. -/
theorem selfEnergyDelta_anti (m M : ℝ) {p2 q2 x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h : p2 ≤ q2) :
    selfEnergyDelta m M q2 x ≤ selfEnergyDelta m M p2 x := by
  have := mul_le_mul_of_nonneg_left h (mul_nonneg hx.1 (sub_nonneg.2 hx.2))
  unfold selfEnergyDelta
  linarith

/-- `Δ` grows with the mass of the photon. -/
theorem selfEnergyDelta_mono_mass (m p2 : ℝ) {M Λ x : ℝ} (hM : 0 ≤ M) (hΛ : M ≤ Λ)
    (hx : 0 ≤ x) : selfEnergyDelta m M p2 x ≤ selfEnergyDelta m Λ p2 x := by
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hΛ 2) hx
  unfold selfEnergyDelta
  linarith

/-- For a massive photon `Δ > 0` on the whole interval, below the threshold and on the mass
shell. -/
theorem selfEnergyDelta_pos {m M p2 x : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hp : p2 < (m + M) ^ 2 ∨ p2 = m ^ 2) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < selfEnergyDelta m M p2 x := by
  rcases hx.2.eq_or_lt with rfl | h1
  · simpa [selfEnergyDelta] using pow_pos hM 2
  obtain ⟨c, hc, h⟩ := exists_mul_sq_le_selfEnergyDelta hm hM.le hp
  exact (mul_pos hc (pow_pos (sub_pos.2 h1) 2)).trans_le (h x hx)

/-- `Δ` grows without bound with the mass of the photon. -/
theorem tendsto_selfEnergyDelta_mass_atTop (m p2 : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun Λ => selfEnergyDelta m Λ p2 x) atTop atTop := by
  refine (tendsto_atTop_add_const_left atTop ((1 - x) * m ^ 2 - x * (1 - x) * p2)
    ((tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop hx)).congr fun Λ => ?_
  unfold selfEnergyDelta
  ring

/-- `log Δ`, times a continuous function, is integrable below the threshold. -/
theorem intervalIntegrable_mul_log_selfEnergyDelta {m M p2 : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hp : p2 < (m + M) ^ 2 ∨ p2 = m ^ 2) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => f x * Real.log (selfEnergyDelta m M p2 x)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have := (tendsto_integral_log_delta hm hM hp (continuous_ofReal.comp hf)).2.re
  simpa using this

/-- `log(Δ_Λ/Δ_M)`, times a continuous function, is integrable below the threshold. -/
theorem intervalIntegrable_selfEnergyLog {m M Λ p2 : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hΛ : M ≤ Λ)
    (hp : p2 < (m + M) ^ 2 ∨ p2 = m ^ 2) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => f x * selfEnergyLog m M Λ p2 x) volume 0 1 := by
  refine ((intervalIntegrable_mul_log_selfEnergyDelta hm (hM.trans hΛ)
    (belowThreshold_mono hm hM hΛ hp) hf).sub
      (intervalIntegrable_mul_log_selfEnergyDelta hm hM hp hf)).congr fun x _ => ?_
  simp only [selfEnergyLog, mul_sub]

/-- `∫ f [log(Δ_Λ - iε) - log(Δ_M - iε)] → ∫ f log(Δ_Λ/Δ_M)`. -/
theorem tendsto_integral_selfEnergyLogEps {m M Λ p2 : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hΛ : M ≤ Λ) (hp : p2 < (m + M) ^ 2 ∨ p2 = m ^ 2) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun ε => ∫ x in Ioc (0 : ℝ) 1, (f x : ℂ) * selfEnergyLogEps m M Λ ε p2 x)
      (𝓝[>] 0) (𝓝 ((∫ x in (0 : ℝ)..1, f x * selfEnergyLog m M Λ p2 x : ℝ) : ℂ)) := by
  have hpΛ := belowThreshold_mono hm hM hΛ hp
  have hfc : Continuous fun x => (f x : ℂ) := continuous_ofReal.comp hf
  have hM' := tendsto_integral_log_delta hm hM hp hfc
  have hΛ' := tendsto_integral_log_delta hm (hM.trans hΛ) hpΛ hfc
  have h := hΛ'.1.sub hM'.1
  rw [← integral_sub hΛ'.2 hM'.2] at h
  have e : (∫ x in Ioc (0 : ℝ) 1, ((f x : ℂ) * (Real.log (selfEnergyDelta m Λ p2 x) : ℂ)
        - (f x : ℂ) * (Real.log (selfEnergyDelta m M p2 x) : ℂ)))
      = ((∫ x in (0 : ℝ)..1, f x * selfEnergyLog m M Λ p2 x : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [selfEnergyLog]
    push_cast
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi : ∀ M' : ℝ, IntegrableOn (fun x => (f x : ℂ)
      * Complex.log ((selfEnergyDelta m M' p2 x : ℂ) - ε * I)) (Ioc 0 1) := fun M' =>
    (hfc.mul (Continuous.clog ((continuous_ofReal.comp
      (continuous_selfEnergyDelta m M' p2)).sub continuous_const)
        fun x => ofReal_sub_mul_I_mem_slitPlane _ hε)).integrableOn_Ioc
  rw [← integral_sub (hi Λ) (hi M)]
  simp only [selfEnergyLogEps, mul_sub]

/-- **The limit `ε → 0+`** of the self-energy below the threshold `p² < (m + M)²`, which for
`M = 0` is `p² < m²`, and also on the mass shell `p² = m²`. -/
theorem tendsto_selfEnergy_apply (h : IsClifford γ) (e : ℝ) {m M Λ : ℝ} (hm : 0 < m)
    (hM : 0 ≤ M) (hΛ : M ≤ Λ) {p : FourVector}
    (hp : minkowski p p < (m + M) ^ 2 ∨ minkowski p p = m ^ 2) (i j : n) :
    Tendsto (fun ε => selfEnergy γ e m M Λ ε p i j) (𝓝[>] 0)
      (𝓝 (selfEnergyLimit γ (e ^ 2 / (4 * π)) m M Λ p i j)) := by
  have h0 := tendsto_integral_selfEnergyLogEps hm hM hΛ hp (f := fun _ => 1) continuous_const
  have h1 := tendsto_integral_selfEnergyLogEps hm hM hΛ hp (f := fun x => x) continuous_id
  simp only [ofReal_one, one_mul] at h0
  have lim := (((h0.const_mul (2 * (m : ℂ))).mul_const ((1 : Matrix n n ℂ) i j)).sub
    (h1.mul_const (slash γ p i j))).const_mul ((e ^ 2 / (4 * π) / (2 * π) : ℝ) : ℂ)
  have hlim : selfEnergyLimit γ (e ^ 2 / (4 * π)) m M Λ p i j
      = ((e ^ 2 / (4 * π) / (2 * π) : ℝ) : ℂ)
        * (2 * m * ((∫ x in (0 : ℝ)..1, selfEnergyLog m M Λ (minkowski p p) x : ℝ) : ℂ)
            * (1 : Matrix n n ℂ) i j
          - ((∫ x in (0 : ℝ)..1, x * selfEnergyLog m M Λ (minkowski p p) x : ℝ) : ℂ)
            * slash γ p i j) := by
    simp only [selfEnergyLimit, selfEnergyScalar, selfEnergyVector, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, ofReal_mul, ofReal_ofNat]
    ring
  rw [hlim]
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [selfEnergy_eq h e m M Λ hε p]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]

end PhysicsMath.ParticlePhysics.ElectronSelfEnergy
