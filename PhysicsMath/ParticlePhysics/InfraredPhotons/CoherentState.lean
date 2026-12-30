module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import PhysicsMath.Mathematics.PhaseMultiplication
public import PhysicsMath.ParticlePhysics.InfraredPhotons.PhotonNumber
public import PhysicsMath.QuantumFieldTheory.FockSpace.Weyl

/-!
# The photons of low energy radiated by a classical current

For a current that jumps from the momentum `p` to `p'` the state of the photons with energies
between `κ` and `E` is the coherent state `W(J) Ω` with the amplitude
`J = e j_⊥/√((2π)³ 2ω)`, in all orders in `e`. The number of photons has a Poisson distribution
with the mean `‖J‖² = (α/π) f log(E²/κ²)`. So the probability of no photon,
`(κ/E)^((2α/π) f)`, vanishes for `κ → 0`, although the radiated energy, `(2α/π) f (E - κ)`, stays
finite.

The amplitudes are transverse vector fields of the momentum of the photon, `k·J(k) = 0`
(`inner_transverseCurrent`), a subspace of `L²(ℝ³, ℂ³)`; the Fock space is that over
`L²(ℝ³, ℂ³)`.

## Physical assumptions
The current of the electron is classical: it is not changed by the radiation. That the state after
the jump is `W(J) Ω` is an input. The energies are restricted to `κ < ω < E`.

## Main definitions
- `softAmplitude e m p p' κ E`: `J`
- `softState e m p p' κ E`: `W(J) Ω`

## Main results
- `norm_sq_softAmplitude`: **`‖J‖² = (α/π) f log(E²/κ²)`**
- `not_memLp_softAmplitude`: without a lower cutoff `J` is not square integrable
- `inner_softState_secondQuant`: the matrix element of `Γ(u)` for a phase `u`
- `inner_softState_secondQuant_const`: **the number of photons has a Poisson distribution**
- `norm_sq_inner_vacuum_softState`: the probability of no photon, and its limit
- `average_inner_softState_above`: the probability of no photon above `E'`
- `hasDerivAt_inner_softState_energy`: **the mean energy is finite**

## References
- F. Bloch, A. Nordsieck, *Note on the Radiation Field of the Electron*, Phys. Rev. 52, 54 (1937)
- D. R. Yennie, S. C. Frautschi, H. Suura, *The infrared divergence phenomena and high-energy
  processes*, Ann. Phys. 13, 379 (1961)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §6.1
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.InfraredPhotons

open Complex MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.RadiativeCorrections
  PhysicsMath.QuantumFieldTheory.FockSpace PhysicsMath.SpaceTime.Minkowski
open scoped Real Topology InnerProductSpace ENNReal

/-- A vector of `ℝ³` as a vector of `ℂ³`. -/
noncomputable def complexVector (v : Momentum) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i => (v i : ℂ)

theorem norm_complexVector (v : Momentum) : ‖complexVector v‖ = ‖v‖ := by
  simp only [complexVector, EuclideanSpace.norm_eq, norm_real]

/-- The momenta of the photons with energies between `κ` and `E`. -/
def shell (κ E : ℝ) : Set Momentum := {k | κ < ‖k‖ ∧ ‖k‖ < E}

theorem measurableSet_shell (κ E : ℝ) : MeasurableSet (shell κ E) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

/-- **The amplitude of the coherent state**, `J = e j_⊥/√((2π)³ 2ω)` for `κ < ω < E`. -/
noncomputable def softAmplitude (e m : ℝ) (p p' : Momentum) (κ E : ℝ) :
    Momentum → EuclideanSpace ℂ (Fin 3) :=
  (shell κ E).indicator fun k =>
    ((e / √((2 * π) ^ 3 * (2 * ‖k‖)) : ℝ) : ℂ) • complexVector (transverseCurrent m p p' k)

variable {e m κ E : ℝ} {p p' : Momentum}

theorem norm_sq_softAmplitude_apply (e m : ℝ) (p p' : Momentum) (κ E : ℝ) (k : Momentum) :
    ‖softAmplitude e m p p' κ E k‖ ^ 2 = (shell κ E).indicator (fun k => e ^ 2
      * (‖transverseCurrent m p p' k‖ ^ 2 / ((2 * π) ^ 3 * (2 * ‖k‖)))) k := by
  by_cases hk : k ∈ shell κ E
  · rw [softAmplitude, indicator_of_mem hk, indicator_of_mem hk, norm_smul, mul_pow, norm_real,
      Real.norm_eq_abs, sq_abs, norm_complexVector, div_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 * π) ^ 3 * (2 * ‖k‖))]
    ring
  · rw [softAmplitude, indicator_of_notMem hk, indicator_of_notMem hk, norm_zero,
      zero_pow two_ne_zero]

private theorem measurable_transverseCurrent (m : ℝ) (p p' : Momentum) :
    Measurable (transverseCurrent m p p') := by
  have h4 : Measurable fun k : Momentum => photonMomentum k := by
    refine measurable_pi_iff.2 fun μ => ?_
    fin_cases μ
    · change Measurable fun k : Momentum => √(‖k‖ ^ 2 + 0 ^ 2)
      fun_prop
    · change Measurable fun k : Momentum => k 0
      fun_prop
    · change Measurable fun k : Momentum => k 1
      fun_prop
    · change Measurable fun k : Momentum => k 2
      fun_prop
  have hP : ∀ Q : FourVector, Measurable fun k =>
      minkowski Q (photonMomentum k) := fun Q =>
    (LinearMap.continuous_of_finiteDimensional
      (minkowski Q)).measurable.comp h4
  have hj : Measurable fun k =>
      softCurrent (fourMomentum m p) (fourMomentum m p') (photonMomentum k) :=
    (((hP _).inv).smul_const _).sub (((hP _).inv).smul_const _)
  have hJ : Measurable fun k : Momentum => (!₂[
      softCurrent (fourMomentum m p) (fourMomentum m p') (photonMomentum k) 1,
      softCurrent (fourMomentum m p) (fourMomentum m p') (photonMomentum k) 2,
      softCurrent (fourMomentum m p) (fourMomentum m p') (photonMomentum k) 3] : Momentum) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
    fin_cases i
    exacts [(measurable_pi_apply 1).comp hj, (measurable_pi_apply 2).comp hj,
      (measurable_pi_apply 3).comp hj]
  exact hJ.sub (((Measurable.inner (𝕜 := ℝ) measurable_id hJ).div
    (measurable_norm.pow_const 2)).smul measurable_id)

theorem measurable_softAmplitude (e m : ℝ) (p p' : Momentum) (κ E : ℝ) :
    Measurable (softAmplitude e m p p' κ E) := by
  refine Measurable.indicator ?_ (measurableSet_shell κ E)
  have h : Measurable complexVector := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
    exact measurable_ofReal.comp
      ((measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable)
  have h0 : Measurable fun k : Momentum =>
      ((e / √((2 * π) ^ 3 * (2 * ‖k‖)) : ℝ) : ℂ) :=
    measurable_ofReal.comp (by fun_prop)
  exact h0.smul (h.comp (measurable_transverseCurrent m p p'))

private theorem integrable_softSpectrum (e : ℝ) (hm : 0 < m) (p p' : Momentum) (hκ : 0 < κ)
    (E : ℝ) : Integrable (fun k => ‖softAmplitude e m p p' κ E k‖ ^ 2) := by
  -- the current is bounded on the sphere of directions
  have hnum : ∀ k ∈ shell κ E, ‖transverseCurrent m p p' k‖
      ≤ (‖p'‖ / m ^ 2 * √(‖p'‖ ^ 2 + m ^ 2) * 2 + ‖p‖ / m ^ 2 * √(‖p‖ ^ 2 + m ^ 2) * 2) / κ := by
    intro k hk
    have hk0 : 0 < ‖k‖ := hκ.trans hk.1
    -- each of the two terms of the current
    have hden : ∀ q : Momentum, ‖k‖ * m ^ 2 / (2 * √(‖q‖ ^ 2 + m ^ 2))
        ≤ minkowski (fourMomentum m q) (photonMomentum k) := by
      intro q
      set ε := √(‖q‖ ^ 2 + m ^ 2) with hε
      have hε2 : ε ^ 2 = ‖q‖ ^ 2 + m ^ 2 :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hε0 : 0 < ε := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hm 2))
      have hqε : ‖q‖ ≤ ε := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      have h0 : particleEnergy 0 k = ‖k‖ := by
        change √(‖k‖ ^ 2 + 0 ^ 2) = ‖k‖
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
      rw [minkowski_fourMomentum, h0, show particleEnergy m q = ε from rfl,
        div_le_iff₀ (mul_pos two_pos hε0)]
      have hi := real_inner_le_norm q k
      have h1 : m ^ 2 ≤ (ε - ‖q‖) * (2 * ε) := by
        have h2 : (ε - ‖q‖) * (ε + ‖q‖) = m ^ 2 := by linear_combination hε2
        rw [← h2]
        exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hqε)
      have h3 := mul_le_mul_of_nonneg_left h1 hk0.le
      have h4 := mul_le_mul_of_nonneg_right hi (mul_pos two_pos hε0).le
      linear_combination h3 + h4
    have hterm : ∀ q : Momentum, ‖(minkowski (fourMomentum m q)
          (photonMomentum k))⁻¹ • q‖ ≤ ‖q‖ / m ^ 2 * √(‖q‖ ^ 2 + m ^ 2) * 2 / κ := by
      intro q
      have hε0 : 0 < √(‖q‖ ^ 2 + m ^ 2) :=
        Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hm 2))
      have hlow : 0 < ‖k‖ * m ^ 2 / (2 * √(‖q‖ ^ 2 + m ^ 2)) :=
        div_pos (mul_pos hk0 (pow_pos hm 2)) (mul_pos two_pos hε0)
      have hd := hlow.trans_le (hden q)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hd.le]
      refine (mul_le_mul_of_nonneg_right (inv_anti₀ hlow (hden q)) (norm_nonneg _)).trans ?_
      have e1 : (‖k‖ * m ^ 2 / (2 * √(‖q‖ ^ 2 + m ^ 2)))⁻¹ * ‖q‖
          = ‖q‖ / m ^ 2 * √(‖q‖ ^ 2 + m ^ 2) * 2 / ‖k‖ := by
        have := hm.ne'
        have := hk0.ne'
        field_simp
      rw [e1]
      exact div_le_div_of_nonneg_left (by positivity) hκ hk.1.le
    -- the transverse part is not longer
    set J : Momentum := (minkowski (fourMomentum m p')
          (photonMomentum k))⁻¹ • p'
        - (minkowski (fourMomentum m p) (photonMomentum k))⁻¹ • p
      with hJ
    have hJe : (!₂[softCurrent (fourMomentum m p) (fourMomentum m p') (photonMomentum k) 1,
        softCurrent (fourMomentum m p) (fourMomentum m p') (photonMomentum k) 2,
        softCurrent (fourMomentum m p) (fourMomentum m p') (photonMomentum k) 3] : Momentum)
          = J := by
      ext i
      fin_cases i <;> rfl
    have hT : transverseCurrent m p p' k = J - (inner ℝ k J / ‖k‖ ^ 2) • k := by
      rw [← hJe]
      rfl
    have hle : ‖transverseCurrent m p p' k‖ ≤ ‖J‖ := by
      have h0 := inner_transverseCurrent m p p' k
      have h1 : J = transverseCurrent m p p' k + (inner ℝ k J / ‖k‖ ^ 2) • k := by
        rw [hT, sub_add_cancel]
      have h2 : ‖J‖ ^ 2 = ‖transverseCurrent m p p' k‖ ^ 2
          + ‖(inner ℝ k J / ‖k‖ ^ 2) • k‖ ^ 2 := by
        have h3 := norm_add_sq_real (transverseCurrent m p p' k)
          ((inner ℝ k J / ‖k‖ ^ 2) • k)
        rw [← h1, inner_smul_right, real_inner_comm k (transverseCurrent m p p' k), h0,
          mul_zero, mul_zero, add_zero] at h3
        exact h3
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [h2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [add_div]
    exact hle.trans ((norm_sub_le _ _).trans (add_le_add (hterm p') (hterm p)))
  set C : ℝ := (‖p'‖ / m ^ 2 * √(‖p'‖ ^ 2 + m ^ 2) * 2
    + ‖p‖ / m ^ 2 * √(‖p‖ ^ 2 + m ^ 2) * 2) / κ with hC
  have hfin : volume (shell κ E) < ⊤ := by
    refine (measure_mono (show shell κ E ⊆ Metric.ball 0 E from fun k hk => ?_)).trans_lt
      measure_ball_lt_top
    rw [Metric.mem_ball, dist_zero_right]
    exact hk.2
  refine Integrable.mono' (g := (shell κ E).indicator fun _ => e ^ 2 * C ^ 2
    / ((2 * π) ^ 3 * (2 * κ)))
    ((integrable_indicator_iff (measurableSet_shell κ E)).2 (integrableOn_const hfin.ne))
    ((measurable_softAmplitude e m p p' κ E).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_softAmplitude_apply]
  by_cases hk : k ∈ shell κ E
  · rw [indicator_of_mem hk, indicator_of_mem hk, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div₀ (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) (hnum k hk) 2) (by positivity) ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk.1.le zero_le_two)
      (by positivity)
  · rw [indicator_of_notMem hk, indicator_of_notMem hk]

/-- With a lower cutoff the amplitude is square integrable. -/
theorem memLp_softAmplitude (e : ℝ) (hm : 0 < m) (p p' : Momentum) (hκ : 0 < κ) (E : ℝ) :
    MemLp (softAmplitude e m p p' κ E) 2 :=
  (memLp_two_iff_integrable_sq_norm
    (measurable_softAmplitude e m p p' κ E).aestronglyMeasurable).2
    (integrable_softSpectrum e hm p p' hκ E)

/-- The moments of the spectrum with a weight `φ(ω)`. -/
theorem integral_norm_sq_softAmplitude (e : ℝ) (hm : 0 < m) (p p' : Momentum) (hκ : 0 < κ)
    (hE : κ ≤ E) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ k, φ ‖k‖ * ‖softAmplitude e m p p' κ E k‖ ^ 2
      = e ^ 2 * (infraredFunction m (momentumTransfer m p p') / (2 * π ^ 2)
        * ∫ r in κ..E, φ r / r) := by
  have h : ∀ k, φ ‖k‖ * ‖softAmplitude e m p p' κ E k‖ ^ 2
      = (shell κ E).indicator (fun k => e ^ 2 * (φ ‖k‖
        * (‖transverseCurrent m p p' k‖ ^ 2 / ((2 * π) ^ 3 * (2 * ‖k‖))))) k := by
    intro k
    rw [norm_sq_softAmplitude_apply]
    by_cases hk : k ∈ shell κ E
    · rw [indicator_of_mem hk, indicator_of_mem hk]
      ring
    · rw [indicator_of_notMem hk, indicator_of_notMem hk, mul_zero]
  simp only [h]
  rw [integral_indicator (measurableSet_shell κ E), integral_const_mul, ← integral_softSpectrum
    hm p p' hκ hE hφ]
  rfl

/-- **`‖J‖² = (α/π) f log(E²/κ²)`.** -/
theorem norm_sq_softAmplitude (e : ℝ) (hm : 0 < m) (p p' : Momentum) (hκ : 0 < κ) (hE : κ ≤ E) :
    ‖(memLp_softAmplitude e hm p p' hκ E).toLp _‖ ^ 2
      = e ^ 2 / (4 * π) / π * infraredFunction m (momentumTransfer m p p')
        * Real.log (E ^ 2 / κ ^ 2) := by
  have h1 : ‖(memLp_softAmplitude e hm p p' hκ E).toLp _‖ ^ 2
      = ∫ k, (1 : ℝ) * ‖softAmplitude e m p p' κ E k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_softAmplitude e hm p p' hκ E).coeFn_toLp] with k hk
    rw [hk, real_inner_self_eq_norm_sq, one_mul]
  rw [h1, integral_norm_sq_softAmplitude e hm p p' hκ hE (φ := fun _ => 1) continuous_const]
  simp only [one_div]
  rw [integral_inv_of_pos hκ (hκ.trans_le hE), ← div_pow, Real.log_pow, Nat.cast_ofNat]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **Without a lower cutoff the amplitude is not square integrable**: the number of photons is
infinite. -/
theorem not_memLp_softAmplitude (he : e ≠ 0) (hm : 0 < m) (hpp : p ≠ p') (hE : 0 < E) :
    ¬ MemLp (softAmplitude e m p p' 0 E) 2 := by
  intro h
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  set C : ℝ := ∫ k, ‖softAmplitude e m p p' 0 E k‖ ^ 2 with hC
  have hf : 0 < infraredFunction m (momentumTransfer m p p') :=
    infraredFunction_pos hm (momentumTransfer_neg hm.ne' hpp)
  set a : ℝ := e ^ 2 * (infraredFunction m (momentumTransfer m p p') / (2 * π ^ 2)) with ha
  have ha0 : 0 < a := mul_pos (sq_pos_of_ne_zero he)
    (div_pos hf (mul_pos two_pos (pow_pos Real.pi_pos 2)))
  -- the part above `κ` is at most `C`, and grows like `log (E/κ)`
  have hle : ∀ κ ∈ Ioo (0 : ℝ) E, a * Real.log (E / κ) ≤ C := by
    intro κ hκ
    have h1 := integral_norm_sq_softAmplitude e hm p p' hκ.1 hκ.2.le (φ := fun _ => 1)
      continuous_const
    simp only [one_mul, one_div] at h1
    rw [integral_inv_of_pos hκ.1 hE, ← mul_assoc, ← ha] at h1
    rw [← h1]
    refine integral_mono (integrable_softSpectrum e hm p p' hκ.1 E) hi fun k => ?_
    dsimp only
    rw [norm_sq_softAmplitude_apply, norm_sq_softAmplitude_apply]
    refine indicator_le_indicator_of_subset (fun k hk => ?_) (fun k => ?_) k
    · exact ⟨hκ.1.trans hk.1, hk.2⟩
    · positivity
  have ht : Tendsto (fun κ => a * Real.log (E / κ)) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop ha0 (Real.tendsto_log_atTop.comp ?_)
    exact (tendsto_inv_nhdsGT_zero.const_mul_atTop hE).congr fun κ => (div_eq_mul_inv _ _).symm
  obtain ⟨κ, h1, h2⟩ := ((ht.eventually_gt_atTop C).and (Ioo_mem_nhdsGT hE)).exists
  exact (hle κ h2).not_gt h1

/-! ### The state -/

/-- The space of the states of one photon. -/
noncomputable abbrev PhotonSpace := Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure Momentum)

/-- **The state of the photons** after the jump of the current, `W(J) Ω`. -/
noncomputable def softState (e : ℝ) {m : ℝ} (hm : 0 < m) (p p' : Momentum) {κ : ℝ} (hκ : 0 < κ)
    (E : ℝ) : Fock PhotonSpace :=
  weyl ((memLp_softAmplitude e hm p p' hκ E).toLp _) (vacuum PhotonSpace)

/-- For a coherent state `⟨W(J)Ω, Γ(U) W(J)Ω⟩ = exp(⟪J, U J⟫ - ‖J‖²)`. -/
private theorem inner_coherent_secondQuant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (J : H) (U : H ≃ₗᵢ[ℂ] H) :
    ⟪weyl J (vacuum H), secondQuant U (weyl J (vacuum H))⟫_ℂ
      = Complex.exp (⟪J, U J⟫_ℂ - ((‖J‖ ^ 2 : ℝ) : ℂ)) := by
  have h : ∀ f : H, weyl f (vacuum H) = Complex.exp (-((‖f‖ : ℂ) ^ 2 / 2)) • expVec f := by
    intro f
    rw [vacuum, weyl_expVec, weylFactor, add_zero, inner_zero_right, sub_zero]
  rw [secondQuant_weyl, secondQuant_vacuum, h, h, U.norm_map, inner_smul_left, inner_smul_right,
    inner_expVec, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_div₀, map_pow, conj_ofReal, map_ofNat, ofReal_pow]
  ring

/-- **The matrix element of the second quantization of a phase** `u(k)`:
`exp ∫ (u - 1) |J|²`. -/
theorem inner_softState_secondQuant (e : ℝ) (hm : 0 < m) (p p' : Momentum) (hκ : 0 < κ) (E : ℝ)
    {u : Momentum → ℂ} (hu : Measurable u) (h : ∀ k, ‖u k‖ = 1) :
    ⟪softState e hm p p' hκ E, secondQuant (phaseMul u hu h) (softState e hm p p' hκ E)⟫_ℂ
      = Complex.exp (∫ k, (u k - 1) * ((‖softAmplitude e m p p' κ E k‖ ^ 2 : ℝ) : ℂ)) := by
  set J := (memLp_softAmplitude e hm p p' hκ E).toLp _ with hJ
  have hi := integrable_softSpectrum e hm p p' hκ E
  have hae := (memLp_softAmplitude e hm p p' hκ E).coeFn_toLp
  have h1 : ⟪J, phaseMul u hu h J⟫_ℂ
      = ∫ k, u k * ((‖softAmplitude e m p p' κ E k‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_phaseMul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with k hk
    rw [hJ, hk]
  have h2 : ((‖J‖ ^ 2 : ℝ) : ℂ) = ∫ k, ((‖softAmplitude e m p p' κ E k‖ ^ 2 : ℝ) : ℂ) := by
    rw [integral_complex_ofReal]
    congr 1
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae] with k hk
    rw [hJ, hk, real_inner_self_eq_norm_sq]
  have hi1 : Integrable fun k => u k * ((‖softAmplitude e m p p' κ E k‖ ^ 2 : ℝ) : ℂ) :=
    hi.ofReal.bdd_mul hu.aestronglyMeasurable (c := 1) (ae_of_all _ fun k => (h k).le)
  have hi2 : Integrable fun k => ((‖softAmplitude e m p p' κ E k‖ ^ 2 : ℝ) : ℂ) := hi.ofReal
  have h3 : ∫ k, (u k - 1) * ((‖softAmplitude e m p p' κ E k‖ ^ 2 : ℝ) : ℂ)
      = (∫ k, u k * ((‖softAmplitude e m p p' κ E k‖ ^ 2 : ℝ) : ℂ))
        - ∫ k, ((‖softAmplitude e m p p' κ E k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_sub hi1 hi2]
    simp only [sub_mul, one_mul]
  rw [softState, ← hJ, inner_coherent_secondQuant, h1, h2, h3]

private theorem norm_exp_phase (θ : ℝ) : ‖Complex.exp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I θ

/-- **The number of photons has a Poisson distribution** with the mean `‖J‖²`:
`⟨W(J)Ω, Γ(e^{iθ}) W(J)Ω⟩ = exp(‖J‖² (e^{iθ} - 1))`. -/
theorem inner_softState_secondQuant_const (e : ℝ) (hm : 0 < m) (p p' : Momentum) (hκ : 0 < κ)
    (hE : κ ≤ E) (θ : ℝ) :
    ⟪softState e hm p p' hκ E, secondQuant (phaseMul (fun _ => Complex.exp (θ * I))
        measurable_const fun _ => norm_exp_ofReal_mul_I θ) (softState e hm p p' hκ E)⟫_ℂ
      = Complex.exp (((e ^ 2 / (4 * π) / π * infraredFunction m (momentumTransfer m p p')
          * Real.log (E ^ 2 / κ ^ 2) : ℝ) : ℂ) * (Complex.exp (θ * I) - 1)) := by
  rw [inner_softState_secondQuant, integral_const_mul, integral_complex_ofReal, mul_comm]
  have h := integral_norm_sq_softAmplitude e hm p p' hκ hE (φ := fun _ => 1) continuous_const
  simp only [one_mul, one_div] at h
  rw [h, integral_inv_of_pos hκ (hκ.trans_le hE), ← div_pow, Real.log_pow, Nat.cast_ofNat]
  congr 3
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **The probability of no photon** is `(κ/E)^((2α/π) f)`. -/
theorem norm_sq_inner_vacuum_softState (e : ℝ) (hm : 0 < m) (p p' : Momentum) (hκ : 0 < κ)
    (hE : κ ≤ E) :
    ‖⟪vacuum PhotonSpace, softState e hm p p' hκ E⟫_ℂ‖ ^ 2
      = (κ / E) ^ (2 * (e ^ 2 / (4 * π)) / π
        * infraredFunction m (momentumTransfer m p p')) := by
  have hE0 := hκ.trans_le hE
  rw [softState, inner_vacuum_weyl_vacuum]
  have h : (-(((‖(memLp_softAmplitude e hm p p' hκ E).toLp _‖ : ℝ) : ℂ) ^ 2 / 2))
      = ((-(‖(memLp_softAmplitude e hm p p' hκ E).toLp _‖ ^ 2 / 2) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, norm_exp_ofReal, ← Real.exp_natCast_mul, norm_sq_softAmplitude e hm p p' hκ hE,
    Real.rpow_def_of_pos (div_pos hκ hE0), ← div_pow, Real.log_pow,
    Real.log_div hE0.ne' hκ.ne', Real.log_div hκ.ne' hE0.ne']
  congr 1
  push_cast
  ring

/-- **The probability of no photon vanishes** if the lower cutoff is removed. -/
theorem tendsto_rpow_noPhoton (he : e ≠ 0) (hm : 0 < m) (hpp : p ≠ p') :
    Tendsto (fun κ => (κ / E) ^ (2 * (e ^ 2 / (4 * π)) / π
      * infraredFunction m (momentumTransfer m p p'))) (𝓝[>] 0) (𝓝 0) := by
  set a := 2 * (e ^ 2 / (4 * π)) / π * infraredFunction m (momentumTransfer m p p') with ha
  have ha0 : 0 < a := by
    have hf := infraredFunction_pos hm (momentumTransfer_neg hm.ne' hpp)
    have he2 := sq_pos_of_ne_zero he
    have := Real.pi_pos
    exact mul_pos (by positivity) hf
  have h : Tendsto (fun κ : ℝ => κ / E) (𝓝 0) (𝓝 (0 / E)) := tendsto_id.div_const E
  rw [zero_div] at h
  have h2 := (h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).rpow_const (p := a) (Or.inr ha0.le)
  rwa [Real.zero_rpow ha0.ne'] at h2

/-- **The probability of no photon above the energy `E'`** is `(E'/E)^((2α/π) f)`: the average
over `θ` of the matrix element of the phase `e^{iθ}` on the photons above `E'`. -/
theorem average_inner_softState_above (e : ℝ) (hm : 0 < m) (p p' : Momentum) (hκ : 0 < κ)
    {E' : ℝ} (hκ' : κ ≤ E') (hE : E' ≤ E) (u : ℝ → Momentum → ℂ) (hu : ∀ θ, Measurable (u θ))
    (h1 : ∀ θ k, ‖u θ k‖ = 1)
    (hdef : ∀ θ k, u θ k = if E' < ‖k‖ then Complex.exp (θ * I) else 1) :
    Real.circleAverage (fun z : ℂ => Complex.exp ((e ^ 2 / (4 * π) / π
        * infraredFunction m (momentumTransfer m p p') * Real.log (E ^ 2 / E' ^ 2) : ℝ)
          * (z - 1))) 0 1
      = ((E' / E) ^ (2 * (e ^ 2 / (4 * π)) / π
        * infraredFunction m (momentumTransfer m p p')) : ℝ)
    ∧ ∀ θ, ⟪softState e hm p p' hκ E,
        secondQuant (phaseMul (u θ) (hu θ) (h1 θ)) (softState e hm p p' hκ E)⟫_ℂ
      = Complex.exp ((e ^ 2 / (4 * π) / π * infraredFunction m (momentumTransfer m p p')
          * Real.log (E ^ 2 / E' ^ 2) : ℝ) * (circleMap 0 1 θ - 1)) := by
  have hE'0 : 0 < E' := hκ.trans_le hκ'
  have hE0 : 0 < E := hE'0.trans_le hE
  set f := infraredFunction m (momentumTransfer m p p') with hf
  set lam : ℝ := e ^ 2 / (4 * π) / π * f * Real.log (E ^ 2 / E' ^ 2) with hlam
  constructor
  · have hd : DiffContOnCl ℂ (fun z : ℂ => Complex.exp ((lam : ℂ) * (z - 1)))
        (Metric.ball 0 |1|) :=
      Differentiable.diffContOnCl (by fun_prop)
    rw [hd.circleAverage, zero_sub, mul_neg_one, ← ofReal_neg, ← ofReal_exp]
    congr 1
    rw [Real.rpow_def_of_pos (div_pos hE'0 hE0), hlam, ← div_pow, Real.log_pow,
      Real.log_div hE0.ne' hE'0.ne', Real.log_div hE'0.ne' hE0.ne', Nat.cast_ofNat]
    congr 1
    ring
  · intro θ
    rw [inner_softState_secondQuant, circleMap_zero, ofReal_one, one_mul]
    congr 1
    have h : ∀ k, (u θ k - 1) * ((‖softAmplitude e m p p' κ E k‖ ^ 2 : ℝ) : ℂ)
        = (Complex.exp (θ * I) - 1) * ((‖softAmplitude e m p p' E' E k‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [hdef, norm_sq_softAmplitude_apply, norm_sq_softAmplitude_apply]
      by_cases hk : E' < ‖k‖
      · rw [ite_eq_left hk]
        have e1 : k ∈ shell κ E ↔ k ∈ shell E' E :=
          ⟨fun h => ⟨hk, h.2⟩, fun h => ⟨hκ'.trans_lt h.1, h.2⟩⟩
        congr 2
        by_cases h : k ∈ shell E' E
        · rw [indicator_of_mem (e1.2 h), indicator_of_mem h]
        · rw [indicator_of_notMem (mt e1.1 h), indicator_of_notMem h]
      · rw [ite_eq_right hk, sub_self, zero_mul,
          indicator_of_notMem (show k ∉ shell E' E from fun h => hk h.1), ofReal_zero, mul_zero]
    simp only [h]
    have h2 := integral_norm_sq_softAmplitude e hm p p' hE'0 hE (φ := fun _ => 1)
      continuous_const
    simp only [one_mul, one_div] at h2
    rw [integral_const_mul, integral_complex_ofReal, h2, mul_comm,
      integral_inv_of_pos hE'0 hE0, hlam, ← div_pow, Real.log_pow, Nat.cast_ofNat, ← hf]
    congr 2
    have := Real.pi_ne_zero
    field_simp
    ring

/-- **The mean energy of the photons is finite**, `(2α/π) f (E - κ)`: the derivative of the
matrix element of `Γ(e^{itω})` is `i` times it. -/
theorem hasDerivAt_inner_softState_energy (e : ℝ) (hm : 0 < m) (p p' : Momentum) (hκ : 0 < κ)
    (hE : κ ≤ E) (u : ℝ → Momentum → ℂ) (hu : ∀ t, Measurable (u t))
    (h1 : ∀ t k, ‖u t k‖ = 1) (hdef : ∀ t k, u t k = Complex.exp ((t * ‖k‖ : ℝ) * I)) :
    HasDerivAt (fun t => ⟪softState e hm p p' hκ E,
        secondQuant (phaseMul (u t) (hu t) (h1 t)) (softState e hm p p' hκ E)⟫_ℂ)
      (I * ((2 * (e ^ 2 / (4 * π)) / π * infraredFunction m (momentumTransfer m p p')
        * (E - κ) : ℝ) : ℂ)) 0 := by
  have hi := integrable_softSpectrum e hm p p' hκ E
  set w : Momentum → ℝ := fun k => ‖softAmplitude e m p p' κ E k‖ ^ 2 with hw
  have hwm : Measurable w := (measurable_softAmplitude e m p p' κ E).norm.pow_const 2
  -- the support is bounded
  have hsupp : ∀ k, ‖k‖ * w k ≤ E * w k := by
    intro k
    by_cases hk : k ∈ shell κ E
    · exact mul_le_mul_of_nonneg_right hk.2.le (sq_nonneg _)
    · have : w k = 0 := by
        rw [hw]
        dsimp only
        rw [norm_sq_softAmplitude_apply, indicator_of_notMem hk]
      rw [this, mul_zero, mul_zero]
  set F : ℝ → Momentum → ℂ := fun t k => (Complex.exp ((t * ‖k‖ : ℝ) * I) - 1) * (w k : ℂ)
    with hF
  set F' : ℝ → Momentum → ℂ := fun t k =>
    Complex.exp ((t * ‖k‖ : ℝ) * I) * ((‖k‖ : ℂ) * I) * (w k : ℂ) with hF'
  have hFm : ∀ t, AEStronglyMeasurable (F t) := fun t => by
    rw [hF]
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hF'm : AEStronglyMeasurable (F' 0) :=
    Measurable.aestronglyMeasurable (by rw [hF']; fun_prop)
  have hF0 : Integrable (F 0) := by
    have : F 0 = fun _ => 0 := by
      funext k
      simp [hF]
    rw [this]
    exact integrable_zero _ _ _
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F)
    (F' := F') (x₀ := 0) (s := univ) (bound := fun k => E * w k) univ_mem
    (Eventually.of_forall hFm) hF0 hF'm
    (ae_of_all _ fun k t _ => by
      rw [hF']
      dsimp only
      rw [norm_mul, norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_I, mul_one, one_mul,
        norm_real, norm_real, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (sq_nonneg _ : 0 ≤ w k)]
      exact hsupp k)
    (hi.const_mul E)
    (ae_of_all _ fun k t _ => by
      have h : HasDerivAt (fun t : ℝ => ((t * ‖k‖ : ℝ) : ℂ) * I) ((‖k‖ : ℂ) * I) t := by
        have := ((hasDerivAt_id t).mul_const ‖k‖).ofReal_comp.mul_const I
        simpa using this
      exact (h.cexp.sub_const 1).mul_const _)).2
  have h0 : ∫ k, F 0 k = 0 := by
    have : F 0 = fun _ => 0 := by
      funext k
      simp [hF]
    rw [this, integral_zero]
  have h1' : ∫ k, F' 0 k = I * ((2 * (e ^ 2 / (4 * π)) / π
      * infraredFunction m (momentumTransfer m p p') * (E - κ) : ℝ) : ℂ) := by
    have e1 : F' 0 = fun k => I * ((‖k‖ * w k : ℝ) : ℂ) := by
      funext k
      simp only [hF', zero_mul, ofReal_zero, Complex.exp_zero, one_mul, ofReal_mul]
      ring
    have h2 := integral_norm_sq_softAmplitude e hm p p' hκ hE (φ := fun r => r) continuous_id
    have h3 : ∫ r in κ..E, r / r = E - κ := by
      have : ∫ r in κ..E, r / r = ∫ _ in κ..E, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hE] at hr
        exact div_self (hκ.trans_le hr.1).ne'
      rw [this, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [e1, integral_const_mul, integral_complex_ofReal, h2, h3]
    congr 2
    have := Real.pi_ne_zero
    field_simp
    ring
  have hfun : (fun t => ⟪softState e hm p p' hκ E,
      secondQuant (phaseMul (u t) (hu t) (h1 t)) (softState e hm p p' hκ E)⟫_ℂ)
      = fun t => Complex.exp (∫ k, F t k) := by
    funext t
    rw [inner_softState_secondQuant]
    simp only [hdef, hF, hw]
  rw [hfun]
  have h := hder.cexp
  rwa [h0, Complex.exp_zero, one_mul, h1'] at h

end PhysicsMath.ParticlePhysics.InfraredPhotons
