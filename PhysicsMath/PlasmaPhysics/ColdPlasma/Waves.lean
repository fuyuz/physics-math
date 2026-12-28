module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Electromagnetism.Matter.Response
public import PhysicsMath.Mathematics.PlaneWaveDerivatives
public import PhysicsMath.PlasmaPhysics.ColdPlasma.Basic

/-!
# Electromagnetic waves in a cold plasma

A transverse plane wave with the wave vector `k` passes through a cold plasma only if
`ω² = ω_p² + k²`. Below the plasma frequency there is no such wave: the field decays
exponentially, and a plasma reflects radio waves.

## Physical assumptions
- `SolvesColdPlasma` (`Basic.lean`): the linearized equations of a cold electron plasma.

## Main results
- `solvesColdPlasma_planeWave_iff`: the equations for the amplitudes of a plane wave
- `exists_transverseWave_iff`: **the dispersion relation** `ω² = ω_p² + k²`
- `not_solvesColdPlasma_of_lt_plasmaFrequency`: no travelling transverse wave for `ω < ω_p`
- `solvesColdPlasma_evanescent`: the solution `E ∝ e^{-κx} cos ωt` with `κ = √(ω_p² - ω²)`
- `hasDerivAt_dispersionFrequency`, `groupVelocity_mul_phaseVelocity`, `abs_groupVelocity_lt_one`:
  the group velocity is `k/ω`, its product with the phase velocity is `1`, and it is below the
  speed of light
- `sq_eq_iff_drudePermittivity`: the relation is `k² = ω² ε(ω)` with the permittivity of free
  electrons without friction

## Not covered
- The reflection at the boundary of a plasma, a background magnetic field, collisions.

## References
- L. Tonks, I. Langmuir, *Oscillations in ionized gases*, Phys. Rev. **33**, 195 (1929)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.Electromagnetism.Matter

namespace PhysicsMath.PlasmaPhysics

variable {m e n₀ ω : ℝ} {k E₀ : Fin 3 → ℝ}

/-- **The amplitudes of a plane wave** `E = E₀ cos θ`, `B = B₀ cos θ`, `v = v₀ sin θ` with
`θ = k·x - ωt` and `ω ≠ 0`. -/
theorem solvesColdPlasma_planeWave_iff (hω : ω ≠ 0) (B₀ v₀ : Fin 3 → ℝ) :
    SolvesColdPlasma m e n₀ (fun x => Real.sin (wavePhase k ω x) • v₀)
        (fun x => Real.cos (wavePhase k ω x) • E₀)
        (fun x => Real.cos (wavePhase k ω x) • B₀) ↔
      (m * ω) • v₀ = e • E₀ ∧ k ⨯₃ B₀ + ω • E₀ = (e * n₀) • v₀ ∧ k ⨯₃ E₀ = ω • B₀ := by
  have hcos : ∀ x : Event, HasDerivAt Real.cos (-Real.sin (wavePhase k ω x)) (wavePhase k ω x) :=
    fun x => Real.hasDerivAt_cos _
  have hsin : ∀ x : Event, HasDerivAt Real.sin (Real.cos (wavePhase k ω x)) (wavePhase k ω x) :=
    fun x => Real.hasDerivAt_sin _
  have hc : ContDiff ℝ 1 fun x : Event => Real.cos (wavePhase k ω x) :=
    (wavePhase k ω).contDiff.cos
  have hs : ContDiff ℝ 1 fun x : Event => Real.sin (wavePhase k ω x) :=
    (wavePhase k ω).contDiff.sin
  have h1 : ∀ (x : Event) i, m * partialDeriv 0
        (fun y => (Real.sin (wavePhase k ω y) • v₀) i) x
      - -(e * (Real.cos (wavePhase k ω x) • E₀) i)
      = Real.cos (wavePhase k ω x) * (e • E₀ - (m * ω) • v₀) i := by
    intro x i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [partialDeriv_zero_wave (hsin x)]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ (x : Event) i, spatialCurl (fun x => Real.cos (wavePhase k ω x) • B₀) x i
      - partialDeriv 0 (fun y => (Real.cos (wavePhase k ω y) • E₀) i) x
      - -(e * n₀ * (Real.sin (wavePhase k ω x) • v₀) i)
      = Real.sin (wavePhase k ω x) * ((e * n₀) • v₀ - (k ⨯₃ B₀ + ω • E₀)) i := by
    intro x i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [spatialCurl_wave (hcos x), partialDeriv_zero_wave (hcos x)]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h3 : ∀ (x : Event) i, spatialCurl (fun x => Real.cos (wavePhase k ω x) • E₀) x i
      + partialDeriv 0 (fun y => (Real.cos (wavePhase k ω y) • B₀) i) x
      = Real.sin (wavePhase k ω x) * (ω • B₀ - k ⨯₃ E₀) i := by
    intro x i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [spatialCurl_wave (hcos x), partialDeriv_zero_wave (hcos x)]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hz := fun c => eq_zero_of_forall_sin_wavePhase (k := k) (ω := ω) (c := c) (Or.inr hω)
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
    · have h0 := h1 0 i
      rw [h.momentum, sub_self, map_zero, Real.cos_zero, one_mul] at h0
      exact (sub_eq_zero.1 h0.symm).symm
    · refine (sub_eq_zero.1 (hz _ fun x => ?_)).symm
      rw [← Pi.sub_apply, ← h2]
      exact sub_eq_zero.2 (h.ampere x i)
    · refine (sub_eq_zero.1 (hz _ fun x => ?_)).symm
      rw [← Pi.sub_apply, ← h3]
      exact h.faraday x i
  · rintro ⟨e1, e2, e3⟩
    refine ⟨hs.smul contDiff_const, hc.smul contDiff_const, hc.smul contDiff_const,
      fun x i => ?_, fun x i => ?_, fun x i => ?_, fun x => ?_⟩
    · exact sub_eq_zero.1 (by rw [h1, e1, sub_self, Pi.zero_apply, mul_zero])
    · exact sub_eq_zero.1 (by rw [h2, e2, sub_self, Pi.zero_apply, mul_zero])
    · rw [h3, e3, sub_self, Pi.zero_apply, mul_zero]
    · have hB : k ⬝ᵥ B₀ = 0 := by
        have h := dot_self_cross k E₀
        rw [e3, dotProduct_smul, smul_eq_mul] at h
        exact (mul_eq_zero.1 h).resolve_left hω
      rw [spatialDiv_wave (hcos x), hB, mul_zero]

/-- **The dispersion relation of electromagnetic waves in a plasma**: for a transverse amplitude
`E₀ ≠ 0` there is a plane wave with the wave vector `k` and the frequency `ω` iff
`ω² = ω_p² + k²`. -/
theorem exists_transverseWave_iff (hm : 0 < m) (hn : 0 ≤ n₀) (hω : ω ≠ 0) (hE : E₀ ≠ 0)
    (ht : k ⬝ᵥ E₀ = 0) :
    (∃ B₀ v₀ : Fin 3 → ℝ, SolvesColdPlasma m e n₀ (fun x => Real.sin (wavePhase k ω x) • v₀)
        (fun x => Real.cos (wavePhase k ω x) • E₀)
        (fun x => Real.cos (wavePhase k ω x) • B₀)) ↔
      ω ^ 2 = plasmaFrequency n₀ e m ^ 2 + k ⬝ᵥ k := by
  have hm0 := hm.ne'
  have hp : plasmaFrequency n₀ e m ^ 2 = n₀ * e ^ 2 / m :=
    plasmaFrequency_sq (div_nonneg (mul_nonneg hn (sq_nonneg e)) hm.le)
  -- `k × (k × E₀) = -k² E₀` for a transverse amplitude
  have hbac : k ⨯₃ (k ⨯₃ E₀) = -((k ⬝ᵥ k) • E₀) := by
    funext i
    have h : k 0 * E₀ 0 + k 1 * E₀ 1 + k 2 * E₀ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using ht
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]
    · linear_combination k 0 * h
    · linear_combination k 1 * h
    · linear_combination k 2 * h
  -- the combined amplitude equation
  have key : ∀ i, (k ⨯₃ (ω⁻¹ • (k ⨯₃ E₀)) + ω • E₀) i
        - ((e * n₀) • (e / (m * ω)) • E₀) i
      = (ω ^ 2 - (n₀ * e ^ 2 / m + k ⬝ᵥ k)) / ω * E₀ i := by
    intro i
    rw [map_smul, hbac]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    field_simp
    ring
  simp only [solvesColdPlasma_planeWave_iff hω, hp]
  constructor
  · rintro ⟨B₀, v₀, e1, e2, e3⟩
    have hv : v₀ = (e / (m * ω)) • E₀ := by
      funext i
      have h := congrFun e1 i
      simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
      field_simp
      linear_combination h
    have hB : B₀ = ω⁻¹ • (k ⨯₃ E₀) := by rw [e3, inv_smul_smul₀ hω]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hE
    have h := key i
    rw [← hv, ← hB, e2, sub_self] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_right hi
    exact sub_eq_zero.1 ((div_eq_zero_iff.1 h').resolve_right hω)
  · intro h
    refine ⟨ω⁻¹ • (k ⨯₃ E₀), (e / (m * ω)) • E₀, ?_, ?_, ?_⟩
    · rw [smul_smul]
      congr 1
      field_simp
    · funext i
      refine sub_eq_zero.1 ((key i).trans ?_)
      rw [h, sub_self, zero_div, zero_mul]
    · rw [smul_inv_smul₀ hω]

/-- **A plasma does not transmit waves below the plasma frequency**: for `0 < |ω| < ω_p` no
transverse plane wave solves the equations. -/
theorem not_solvesColdPlasma_of_lt_plasmaFrequency (hm : 0 < m) (hn : 0 ≤ n₀) (hω : ω ≠ 0)
    (hE : E₀ ≠ 0) (ht : k ⬝ᵥ E₀ = 0) (h : ω ^ 2 < plasmaFrequency n₀ e m ^ 2)
    (B₀ v₀ : Fin 3 → ℝ) :
    ¬SolvesColdPlasma m e n₀ (fun x => Real.sin (wavePhase k ω x) • v₀)
      (fun x => Real.cos (wavePhase k ω x) • E₀)
      (fun x => Real.cos (wavePhase k ω x) • B₀) := by
  intro hs
  have h1 := (exists_transverseWave_iff hm hn hω hE ht).1 ⟨B₀, v₀, hs⟩
  have h2 : 0 ≤ k ⬝ᵥ k := Finset.sum_nonneg fun i _ => mul_self_nonneg (k i)
  linarith

/-- The derivatives of a product `a(t) f(x₁)` of a function of the time and one of `x₁`. -/
private theorem partialDeriv_separated {a f : ℝ → ℝ} {a' f' : ℝ} {x : Event}
    (ha : HasDerivAt a a' (x 0)) (hf : HasDerivAt f f' (x 1)) (κ : Fin 4) :
    partialDeriv κ (fun y => a (y 0) * f (y 1)) x
      = a' * (Pi.single κ 1 : Event) 0 * f (x 1)
        + a (x 0) * (f' * (Pi.single κ 1 : Event) 1) := by
  have h0 : HasFDerivAt (fun y : Event => a (y 0))
      (a' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
    ha.comp_hasFDerivAt x (hasFDerivAt_apply 0 x)
  have h1 : HasFDerivAt (fun y : Event => f (y 1))
      (f' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x :=
    hf.comp_hasFDerivAt x (hasFDerivAt_apply 1 x)
  rw [partialDeriv, (h0.fun_mul h1).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- **The evanescent wave** below the plasma frequency: with `κ = √(ω_p² - ω²)`,
`E_y = e^{-κx} cos ωt`, `B_z = (κ/ω) e^{-κx} sin ωt` and `v_y = -(e/mω) e^{-κx} sin ωt` solve the
equations. -/
theorem solvesColdPlasma_evanescent (hm : 0 < m) (hn : 0 ≤ n₀) (hω : ω ≠ 0)
    (h : ω ^ 2 ≤ plasmaFrequency n₀ e m ^ 2) :
    let κ := √(plasmaFrequency n₀ e m ^ 2 - ω ^ 2)
    SolvesColdPlasma m e n₀
      (fun x => ![0, -(e / (m * ω)) * Real.sin (ω * x 0) * Real.exp (-κ * x 1), 0])
      (fun x => ![0, Real.cos (ω * x 0) * Real.exp (-κ * x 1), 0])
      (fun x => ![0, 0, κ / ω * Real.sin (ω * x 0) * Real.exp (-κ * x 1)]) := by
  intro κ
  have hκ : κ ^ 2 = n₀ * e ^ 2 / m - ω ^ 2 := by
    rw [Real.sq_sqrt (sub_nonneg.2 h),
      plasmaFrequency_sq (div_nonneg (mul_nonneg hn (sq_nonneg e)) hm.le)]
  have hm0 := hm.ne'
  have hexp : ∀ x : Event, HasDerivAt (fun s => Real.exp (-κ * s))
      (-κ * Real.exp (-κ * x 1)) (x 1) := fun x => by
    simpa [mul_comm] using ((hasDerivAt_id (x 1)).const_mul (-κ)).exp
  have hsin : ∀ (c : ℝ) (x : Event), HasDerivAt (fun s => c * Real.sin (ω * s))
      (c * (Real.cos (ω * x 0) * ω)) (x 0) := fun c x => by
    simpa using (((hasDerivAt_id (x 0)).const_mul ω).sin).const_mul c
  have hcos : ∀ x : Event, HasDerivAt (fun s => Real.cos (ω * s))
      (-Real.sin (ω * x 0) * ω) (x 0) := fun x => by
    simpa using ((hasDerivAt_id (x 0)).const_mul ω).cos
  have dsin : ∀ (c : ℝ) (x : Event) (κ' : Fin 4),
      partialDeriv κ' (fun y => c * Real.sin (ω * y 0) * Real.exp (-κ * y 1)) x
        = c * (Real.cos (ω * x 0) * ω) * (Pi.single κ' 1 : Event) 0 * Real.exp (-κ * x 1)
          + c * Real.sin (ω * x 0) * (-κ * Real.exp (-κ * x 1) * (Pi.single κ' 1 : Event) 1) :=
    fun c x κ' => partialDeriv_separated (hsin c x) (hexp x) κ'
  have dcos : ∀ (x : Event) (κ' : Fin 4),
      partialDeriv κ' (fun y => Real.cos (ω * y 0) * Real.exp (-κ * y 1)) x
        = -Real.sin (ω * x 0) * ω * (Pi.single κ' 1 : Event) 0 * Real.exp (-κ * x 1)
          + Real.cos (ω * x 0) * (-κ * Real.exp (-κ * x 1) * (Pi.single κ' 1 : Event) 1) :=
    fun x κ' => partialDeriv_separated (hcos x) (hexp x) κ'
  refine ⟨contDiff_pi.2 fun i => ?_, contDiff_pi.2 fun i => ?_, contDiff_pi.2 fun i => ?_,
    fun x i => ?_, fun x i => ?_, fun x i => ?_, fun x => ?_⟩
  · fin_cases i <;> simp <;> fun_prop
  · fin_cases i <;> simp <;> fun_prop
  · fin_cases i <;> simp <;> fun_prop
  · fin_cases i <;> simp only [Fin.reduceFinMk, Matrix.cons_val, partialDeriv_const, mul_zero,
      neg_zero]
    rw [dsin]
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero]
    field_simp
    ring
  · fin_cases i <;> simp only [spatialCurl, Fin.reduceFinMk, Matrix.cons_val, partialDeriv_const,
      dsin, dcos] <;> simp
    have hκ' : κ ^ 2 * m = n₀ * e ^ 2 - ω ^ 2 * m := by
      rw [hκ]
      field_simp
    field_simp
    linear_combination (Real.sin (ω * x 0)) * hκ'
  · fin_cases i <;> simp only [spatialCurl, Fin.reduceFinMk, Matrix.cons_val, partialDeriv_const,
      dsin, dcos] <;> simp
    field_simp
    ring
  · simp only [spatialDiv, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.reduceSucc, Matrix.cons_val, partialDeriv_const, dsin]
    simp

/-- The frequency `√(ω_p² + K²)` of the wave with the wave number `K`. -/
noncomputable def dispersionFrequency (ωp K : ℝ) : ℝ :=
  √(ωp ^ 2 + K ^ 2)

/-- **The group velocity** is `dω/dK = K/ω`. -/
theorem hasDerivAt_dispersionFrequency {ωp : ℝ} (hp : ωp ≠ 0) (K : ℝ) :
    HasDerivAt (dispersionFrequency ωp) (K / dispersionFrequency ωp K) K := by
  have h0 : 0 < ωp ^ 2 + K ^ 2 := by positivity
  have h := ((hasDerivAt_pow 2 K).const_add (ωp ^ 2)).sqrt h0.ne'
  refine h.congr_deriv ?_
  rw [dispersionFrequency]
  field_simp
  ring

/-- **The product of the group velocity and the phase velocity is `1`** (the square of the speed of
light). -/
theorem groupVelocity_mul_phaseVelocity {ωp K : ℝ} (hp : ωp ≠ 0) (hK : K ≠ 0) :
    deriv (dispersionFrequency ωp) K * (dispersionFrequency ωp K / K) = 1 := by
  have h : dispersionFrequency ωp K ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [(hasDerivAt_dispersionFrequency hp K).deriv]
  field_simp

/-- **The group velocity is below the speed of light.** -/
theorem abs_groupVelocity_lt_one {ωp : ℝ} (hp : ωp ≠ 0) (K : ℝ) :
    |deriv (dispersionFrequency ωp) K| < 1 := by
  have h0 : 0 < dispersionFrequency ωp K := Real.sqrt_pos.2 (by positivity)
  have h : |K| < dispersionFrequency ωp K := by
    rw [dispersionFrequency, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg K) (lt_add_of_pos_left _ (by positivity))
  rw [(hasDerivAt_dispersionFrequency hp K).deriv, abs_div, abs_of_pos h0, div_lt_one h0]
  exact h

/-- The dispersion relation is `k² = ω² ε(ω)`, with the permittivity `ε = 1 - ω_p²/ω²` of free
electrons without friction. -/
theorem sq_eq_iff_drudePermittivity (hm : 0 < m) (hn : 0 ≤ n₀) (hω : ω ≠ 0) (K : ℝ) :
    ω ^ 2 = plasmaFrequency n₀ e m ^ 2 + K ^ 2 ↔
      (K : ℂ) ^ 2 = ω ^ 2 * drudePermittivity n₀ e m 0 ω := by
  have hp : plasmaFrequency n₀ e m ^ 2 = n₀ * e ^ 2 / m :=
    plasmaFrequency_sq (div_nonneg (mul_nonneg hn (sq_nonneg e)) hm.le)
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
  have h : (ω : ℂ) ^ 2 * drudePermittivity n₀ e m 0 ω
      = ((ω ^ 2 - n₀ * e ^ 2 / m : ℝ) : ℂ) := by
    rw [drudePermittivity, drudeConductivity]
    push_cast
    field_simp
    ring_nf
  rw [h, hp, ← Complex.ofReal_pow, Complex.ofReal_inj]
  constructor <;> intro h <;> linarith

/-- The same permittivity is that of bound electrons with vanishing binding and friction. -/
theorem drudePermittivity_eq_lorentzPermittivity (hm : 0 < m) (hn : 0 ≤ n₀) (hω : ω ≠ 0) :
    drudePermittivity n₀ e m 0 ω = lorentzPermittivity (plasmaFrequency n₀ e m) 0 0 ω := by
  have hp : plasmaFrequency n₀ e m ^ 2 = n₀ * e ^ 2 / m :=
    plasmaFrequency_sq (div_nonneg (mul_nonneg hn (sq_nonneg e)) hm.le)
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
  have h : (plasmaFrequency n₀ e m : ℂ) ^ 2 = n₀ * e ^ 2 / m := by
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hp
  rw [drudePermittivity, drudeConductivity, lorentzPermittivity, h]
  push_cast
  field_simp
  ring_nf

end PhysicsMath.PlasmaPhysics
