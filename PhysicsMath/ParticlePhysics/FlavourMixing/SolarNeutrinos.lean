module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import PhysicsMath.ParticlePhysics.FlavourMixing.Matter
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.BerryPhase

/-!
# Solar neutrinos: adiabatic conversion in matter

Neutrinos from the centre of the sun cross matter whose density decreases slowly. With two flavours
the Hamiltonian at the position `s ∈ [0, 1]` is `matterHamiltonian (rotation θ) ![0, Δ] ![A s, 0]`,
and it is run through in the time `T`. For `Δ sin 2θ ≠ 0` its two levels are separated by a gap
`|Δ sin 2θ|`, and by the adiabatic theorem a neutrino stays in the level in which it is produced.
A neutrino produced as `ν_e` (flavour `0`) is detected as `ν_e` with the probability (Parke's
formula without crossing of the levels)
`P = (1 + cos 2θ₀ cos 2θ₁)/2 + (interference) + O(ħ/T)`,
with the mixing angles `θ₀`, `θ₁` in matter at the start and at the end. The interference term is at
most `|sin 2θ₀ sin 2θ₁|/2` and averages out.

In dense matter the electron neutrino is the heavier of the two states, and it arrives as the
heavier state in vacuum: `P → sin² θ`, which is below `1/2` for `|θ| < π/4`, while oscillations in
vacuum give on average at least `1/2`. A survival probability below `1/2` shows matter effects.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian
(`LinearResponse.IsVonNeumannEvolution`); its unitary propagator is used here, with the Born rule
`IsBornDistribution`. The Hamiltonian, with the potential `A` in matter, is an input that describes
the system, as are its values: `A` is twice continuously differentiable.

## Main definitions
- `solarHamiltonian`, `survivalProbability`
- `averagedSurvival θ₀ θ₁ = (1 + cos 2θ₀ cos 2θ₁)/2`, `interferenceBound`

## Main results
- `isGappedEigenvector_lowerState`, `isGappedEigenvector_upperState`: the two levels
- `born_eq_survivalProbability`: the Born rule
- `exists_abs_survivalProbability_sub_le`: **Parke's formula** with an error bound
- `exists_abs_survivalProbability_sub_le_vacuum`: detection in vacuum
- `tendsto_averagedSurvival_dense`, `tendsto_interferenceBound_dense`,
  `exists_abs_survivalProbability_sub_sin_sq_le`: production in dense matter
- `sin_sq_lt_half_le_averagedSurvival`: the comparison with oscillations in vacuum

## Not covered
Transitions between the levels beyond the adiabatic limit (the factor of Parke for a level
crossing), the profile of the density of the sun, the energy spectrum, more than two flavours.

## References
- S. J. Parke, *Nonadiabatic level crossing in resonant neutrino oscillations*, Phys. Rev. Lett.
  57, 1275 (1986)
- H. A. Bethe, *Possible explanation of the solar-neutrino puzzle*, Phys. Rev. Lett. 56, 1305
  (1986)
-/

@[expose] public section

open Matrix Complex Filter Set InnerProductSpace
open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.AdiabaticTheorem
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics
open scoped ComplexConjugate InnerProductSpace Topology

namespace PhysicsMath.ParticlePhysics.FlavourMixing

variable {Δ θ : ℝ} {A : ℝ → ℝ}

/-- The Hamiltonian of two flavours at the position `s` of the path, in matter with the potential
`A s` for the electron neutrino. -/
noncomputable def solarHamiltonian (Δ θ : ℝ) (A : ℝ → ℝ) (s : ℝ) :
    Observable (EuclideanSpace ℂ (Fin 2)) :=
  ⟨toEuclideanCLM (𝕜 := ℂ) (matterHamiltonian (rotation θ) ![0, Δ] ![A s, 0]),
    (show IsSelfAdjoint _ from isHermitian_matterHamiltonian _ _ _).map
      (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))⟩

/-- The probability that a neutrino produced as `ν_e` at `s = 0` is detected as `ν_e` at `s = 1`,
after the time `T`. -/
noncomputable def survivalProbability (ħ Δ θ : ℝ) (A : ℝ → ℝ) (T : ℝ) : ℝ :=
  ‖propagator ħ (slowHamiltonian (solarHamiltonian Δ θ A) T) T (EuclideanSpace.single 0 1) 0‖ ^ 2

/-- The probability without the interference of the two levels, `(1 + cos 2θ₀ cos 2θ₁)/2`, for
the mixing angles `θ₀` at production and `θ₁` at detection. -/
noncomputable def averagedSurvival (θ₀ θ₁ : ℝ) : ℝ :=
  (1 + Real.cos (2 * θ₀) * Real.cos (2 * θ₁)) / 2

/-- The bound `|sin 2θ₀ sin 2θ₁|/2` of the interference term. -/
noncomputable def interferenceBound (θ₀ θ₁ : ℝ) : ℝ :=
  |Real.sin (2 * θ₀) * Real.sin (2 * θ₁)| / 2

/-! ### The two levels -/

/-- The state of the lower level in matter with the mixing angle `φ`. -/
noncomputable def lowerState (φ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(Real.cos φ : ℂ), -(Real.sin φ : ℂ)]

/-- The state of the upper level in matter with the mixing angle `φ`. -/
noncomputable def upperState (φ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(Real.sin φ : ℂ), (Real.cos φ : ℂ)]

private theorem cos_sq_add_sin_sq_ofReal (φ : ℝ) :
    (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq φ

theorem norm_lowerState (φ : ℝ) : ‖lowerState φ‖ = 1 := by
  simp [lowerState, EuclideanSpace.norm_eq, Fin.sum_univ_two, -ofReal_cos, -ofReal_sin]

theorem norm_upperState (φ : ℝ) : ‖upperState φ‖ = 1 := by
  simp [upperState, EuclideanSpace.norm_eq, Fin.sum_univ_two, -ofReal_cos, -ofReal_sin]

private theorem eq_lower_add_upper (φ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    x = ⟪lowerState φ, x⟫_ℂ • lowerState φ + ⟪upperState φ, x⟫_ℂ • upperState φ := by
  have h := cos_sq_add_sin_sq_ofReal φ
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  fin_cases i <;>
    simp [lowerState, upperState, PiLp.inner_apply, Fin.sum_univ_two, -ofReal_cos, -ofReal_sin]
  · linear_combination (-(x 0)) * h
  · linear_combination (-(x 1)) * h

/-- The electron neutrino is `cos φ` times the lower plus `sin φ` times the upper state. -/
theorem single_zero_eq (φ : ℝ) : (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))
    = (Real.cos φ : ℂ) • lowerState φ + (Real.sin φ : ℂ) • upperState φ := by
  have h := eq_lower_add_upper φ (EuclideanSpace.single 0 1)
  simpa [lowerState, upperState, PiLp.inner_apply, Fin.sum_univ_two, -ofReal_cos,
    -ofReal_sin] using h

/-- The energies of the two levels in matter. -/
private theorem solarHamiltonian_apply (s : ℝ) :
    let φ := matterAngle Δ θ (A s)
    let W := matterSplitting Δ θ (A s)
    (solarHamiltonian Δ θ A s : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (lowerState φ)
        = (((A s + Δ - W) / 2 : ℝ) : ℂ) • lowerState φ ∧
      (solarHamiltonian Δ θ A s : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (upperState φ)
        = (((A s + Δ + W) / 2 : ℝ) : ℂ) • upperState φ := by
  intro φ W
  have hU : (rotation φ)ᴴ * rotation φ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 (rotation_mem_unitaryGroup φ)
  have h : matterHamiltonian (rotation θ) ![0, Δ] ![A s, 0] * rotation φ
      = rotation φ * diagonal (fun i => ((![(A s + Δ - W) / 2, (A s + Δ + W) / 2] i : ℝ) : ℂ)) := by
    rw [matterHamiltonian_two, Matrix.mul_assoc, hU, Matrix.mul_one]
  have col : ∀ j : Fin 2,
      (solarHamiltonian Δ θ A s : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (WithLp.toLp 2 fun i => rotation φ i j)
        = ((![(A s + Δ - W) / 2, (A s + Δ + W) / 2] j : ℝ) : ℂ)
          • WithLp.toLp 2 fun i => rotation φ i j := fun j => by
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    have e := congrFun (congrFun h i) j
    rw [mul_diagonal, Matrix.mul_apply] at e
    change (toEuclideanCLM (𝕜 := ℂ) (matterHamiltonian (rotation θ) ![0, Δ] ![A s, 0])
      (WithLp.toLp 2 fun i => rotation φ i j)).ofLp i = _
    rw [ofLp_toEuclideanCLM, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact e
  have h0 : lowerState φ = WithLp.toLp 2 fun i => rotation φ i 0 := by
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    fin_cases i <;> simp [lowerState, rotation, -ofReal_cos, -ofReal_sin]
  have h1 : upperState φ = WithLp.toLp 2 fun i => rotation φ i 1 := by
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    fin_cases i <;> simp [upperState, rotation, -ofReal_cos, -ofReal_sin]
  rw [h0, h1]
  exact ⟨col 0, col 1⟩

private theorem contDiff_solarHamiltonian {n : WithTop ℕ∞} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n fun s => (solarHamiltonian Δ θ A s : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  have e : ∀ s, (solarHamiltonian Δ θ A s : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      = toEuclideanCLM (𝕜 := ℂ) (matterHamiltonian (rotation θ) ![0, Δ] ![0, 0])
        + A s • toEuclideanCLM (𝕜 := ℂ) (diagonal ![1, 0]) := fun s => by
    have hm : matterHamiltonian (rotation θ) ![0, Δ] ![A s, 0]
        = matterHamiltonian (rotation θ) ![0, Δ] ![0, 0] + (A s : ℂ) • diagonal ![1, 0] := by
      rw [matterHamiltonian, matterHamiltonian, add_assoc, ← diagonal_smul, diagonal_add]
      congr 2
      funext i
      fin_cases i <;> simp
    change toEuclideanCLM (𝕜 := ℂ) (matterHamiltonian (rotation θ) ![0, Δ] ![A s, 0]) = _
    rw [hm, map_add, map_smul]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [_root_.add_apply, _root_.smul_apply, Complex.coe_smul]
  simp only [e]
  exact contDiff_const.add (hA.smul contDiff_const)

/-- The mixing angle in matter is as smooth as the potential, because the number whose argument it
is never crosses the real axis. -/
theorem contDiff_matterAngle (hΔ : Δ * Real.sin (2 * θ) ≠ 0) {n : WithTop ℕ∞}
    (hA : ContDiff ℝ n A) : ContDiff ℝ n fun s => matterAngle Δ θ (A s) := by
  set z : ℝ → ℂ := fun s =>
    ((Δ * Real.cos (2 * θ) - A s : ℝ) : ℂ) + (Δ * Real.sin (2 * θ) : ℝ) * I with hz
  have hzc : ContDiff ℝ n z :=
    (ofRealCLM.contDiff.comp (contDiff_const.sub hA)).add contDiff_const
  have hslit : ∀ s, z s ∈ slitPlane := fun s => mem_slitPlane_iff.2 <| Or.inr <| by
    simpa only [hz, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add] using hΔ
  have hlog : ContDiff ℝ n fun s => Complex.log (z s) := contDiff_iff_contDiffAt.2 fun s =>
    ((contDiffAt_log (hslit s)).restrict_scalars ℝ).comp s hzc.contDiffAt
  have e : (fun s => matterAngle Δ θ (A s)) = fun s => (Complex.log (z s)).im / 2 :=
    funext fun s => by rw [log_im, matterAngle]
  rw [e]
  exact (imCLM.contDiff.comp hlog).div_const 2

private theorem contDiff_states {n : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (fun s => lowerState (φ s)) ∧ ContDiff ℝ n (fun s => upperState (φ s)) := by
  have hc : ContDiff ℝ n fun s => (Real.cos (φ s) : ℂ) := ofRealCLM.contDiff.comp hφ.cos
  have hs : ContDiff ℝ n fun s => (Real.sin (φ s) : ℂ) := ofRealCLM.contDiff.comp hφ.sin
  constructor
  · refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact hc
    · exact hs.neg
  · refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact hs
    · exact hc

/-- **The lower level** of the neutrino in matter, with the gap `|Δ sin 2θ|`. -/
theorem isGappedEigenvector_lowerState (hΔ : Δ * Real.sin (2 * θ) ≠ 0) (hA : ContDiff ℝ 2 A) :
    IsGappedEigenvector (solarHamiltonian Δ θ A)
      (fun s => (A s + Δ - matterSplitting Δ θ (A s)) / 2)
      (fun s => lowerState (matterAngle Δ θ (A s))) |Δ * Real.sin (2 * θ)| where
  contDiff_K := contDiff_solarHamiltonian (hA.of_le one_le_two)
  contDiff_vec := (contDiff_states (contDiff_matterAngle hΔ hA)).1
  norm_vec _ := norm_lowerState _
  gapped s := by
    set φ := matterAngle Δ θ (A s)
    have h := solarHamiltonian_apply (Δ := Δ) (θ := θ) (A := A) s
    refine isGappedProjection_rankOne (μ := (A s + Δ + matterSplitting Δ θ (A s)) / 2)
      (solarHamiltonian Δ θ A s).2 (norm_lowerState φ) h.1 (fun x hx => ?_) (abs_pos.2 hΔ) ?_
    · rw [eq_lower_add_upper φ x, hx, zero_smul, zero_add, map_smul, h.2, smul_comm]
    · rw [show ∀ a d w : ℝ, (a + d + w) / 2 - (a + d - w) / 2 = w from fun a d w => by ring]
      exact (abs_le_matterSplitting Δ θ (A s)).1.trans (le_abs_self _)

/-- **The upper level** of the neutrino in matter, with the gap `|Δ sin 2θ|`. -/
theorem isGappedEigenvector_upperState (hΔ : Δ * Real.sin (2 * θ) ≠ 0) (hA : ContDiff ℝ 2 A) :
    IsGappedEigenvector (solarHamiltonian Δ θ A)
      (fun s => (A s + Δ + matterSplitting Δ θ (A s)) / 2)
      (fun s => upperState (matterAngle Δ θ (A s))) |Δ * Real.sin (2 * θ)| where
  contDiff_K := contDiff_solarHamiltonian (hA.of_le one_le_two)
  contDiff_vec := (contDiff_states (contDiff_matterAngle hΔ hA)).2
  norm_vec _ := norm_upperState _
  gapped s := by
    set φ := matterAngle Δ θ (A s)
    have h := solarHamiltonian_apply (Δ := Δ) (θ := θ) (A := A) s
    refine isGappedProjection_rankOne (μ := (A s + Δ - matterSplitting Δ θ (A s)) / 2)
      (solarHamiltonian Δ θ A s).2 (norm_upperState φ) h.2 (fun x hx => ?_) (abs_pos.2 hΔ) ?_
    · rw [eq_lower_add_upper φ x, hx, zero_smul, add_zero, map_smul, h.1, smul_comm]
    · rw [show ∀ a d w : ℝ, (a + d - w) / 2 - (a + d + w) / 2 = -w from fun a d w => by ring,
        abs_neg]
      exact (abs_le_matterSplitting Δ θ (A s)).1.trans (le_abs_self _)

/-! ### The Born rule -/

/-- **The survival probability is the one of the Born rule** for the state that evolves from
`ν_e`, measured in the basis of the flavours at the time `T`. -/
theorem born_eq_survivalProbability {ħ T : ℝ} {χ : State (EuclideanSpace ℂ (Fin 2))}
    (hχ : χ.vec = propagator ħ (slowHamiltonian (solarHamiltonian Δ θ A) T) T
      (EuclideanSpace.single 0 1)) {p : Fin 2 → ℝ}
    (hp : IsBornDistribution (ProjectiveMeasurement.ofBasis (EuclideanSpace.basisFun (Fin 2) ℂ))
      χ p) :
    p 0 = survivalProbability ħ Δ θ A T := by
  rw [hp.born, survivalProbability, ← hχ]
  change ‖rankOne ℂ (EuclideanSpace.basisFun (Fin 2) ℂ 0) (EuclideanSpace.basisFun (Fin 2) ℂ 0)
    χ.vec‖ ^ 2 = _
  rw [rankOne_apply, norm_smul, (EuclideanSpace.basisFun (Fin 2) ℂ).norm_eq_one, mul_one,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]

/-! ### Parke's formula -/

/-- The estimate of `|a|²` for the sum `a` of two amplitudes of the two levels. -/
private theorem abs_norm_sq_sub_le {a u v : ℂ} {δ θ₀ θ₁ : ℝ} (ha : ‖a‖ ≤ 1) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (h : ‖a - (((Real.cos θ₀ * Real.cos θ₁ : ℝ) : ℂ) * u
      + ((Real.sin θ₀ * Real.sin θ₁ : ℝ) : ℂ) * v)‖ ≤ δ) :
    |‖a‖ ^ 2 - averagedSurvival θ₀ θ₁| ≤ interferenceBound θ₀ θ₁ + 2 * δ := by
  set x := Real.cos θ₀ * Real.cos θ₁ with hx
  set y := Real.sin θ₀ * Real.sin θ₁ with hy
  set b : ℂ := (x : ℂ) * u + (y : ℂ) * v with hb
  have hb1 : ‖b‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hu, hv, mul_one, mul_one, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hx, hy, abs_mul, abs_mul]
    have h0 := Real.cos_sq_add_sin_sq θ₀
    have h1 := Real.cos_sq_add_sin_sq θ₁
    rw [← sq_abs (Real.cos θ₀), ← sq_abs (Real.sin θ₀)] at h0
    rw [← sq_abs (Real.cos θ₁), ← sq_abs (Real.sin θ₁)] at h1
    nlinarith [sq_nonneg (|Real.cos θ₀| - |Real.cos θ₁|),
      sq_nonneg (|Real.sin θ₀| - |Real.sin θ₁|)]
  have hab : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * δ := by
    have h1 : |‖a‖ - ‖b‖| ≤ δ := (abs_norm_sub_norm_le a b).trans h
    have h2 : |‖a‖ + ‖b‖| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul h2 h1 (abs_nonneg _) zero_le_two
  have hbn : ‖b‖ ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) * (u * conj v).re := by
    have hu' : normSq u = 1 := by rw [normSq_eq_norm_sq, hu, one_pow]
    have hv' : normSq v = 1 := by rw [normSq_eq_norm_sq, hv, one_pow]
    have e : (x : ℂ) * u * conj ((y : ℂ) * v) = ((x * y : ℝ) : ℂ) * (u * conj v) := by
      rw [map_mul, conj_ofReal]
      push_cast
      ring
    rw [Complex.sq_norm, hb, normSq_add, normSq_mul, normSq_mul, normSq_ofReal, normSq_ofReal,
      hu', hv', e, re_ofReal_mul]
    ring
  have hmain : x ^ 2 + y ^ 2 = averagedSurvival θ₀ θ₁ := by
    rw [averagedSurvival, hx, hy, Real.cos_two_mul, Real.cos_two_mul, mul_pow, mul_pow,
      Real.sin_sq, Real.sin_sq]
    ring
  have hint : |2 * (x * y) * (u * conj v).re| ≤ interferenceBound θ₀ θ₁ := by
    have hre : |(u * conj v).re| ≤ 1 := by
      refine (abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_conj, hu, hv, one_mul]
    have e : interferenceBound θ₀ θ₁ = |2 * (x * y)| := by
      have e' : Real.sin (2 * θ₀) * Real.sin (2 * θ₁) = 2 * (2 * (x * y)) := by
        rw [Real.sin_two_mul, Real.sin_two_mul, hx, hy]
        ring
      rw [interferenceBound, e', abs_mul, abs_two, mul_div_cancel_left₀ _ two_ne_zero]
    rw [e, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hre
  rw [hbn, hmain] at hab
  have h1 := abs_le.1 hab
  have h2 := abs_le.1 hint
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Parke's formula without crossing of the levels**: the survival probability of an electron
neutrino is `(1 + cos 2θ₀ cos 2θ₁)/2`, up to the interference term, which is at most
`|sin 2θ₀ sin 2θ₁|/2`, and an error `C ħ/T` from the slowness. The angles `θ₀`, `θ₁` are the
mixing angles in matter at production and at detection. -/
theorem exists_abs_survivalProbability_sub_le (hΔ : Δ * Real.sin (2 * θ) ≠ 0)
    (hA : ContDiff ℝ 2 A) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T →
      |survivalProbability ħ Δ θ A T
        - averagedSurvival (matterAngle Δ θ (A 0)) (matterAngle Δ θ (A 1))|
      ≤ interferenceBound (matterAngle Δ θ (A 0)) (matterAngle Δ θ (A 1)) + C * ħ / T := by
  obtain ⟨C₀, hC₀, h₀⟩ := (isGappedEigenvector_lowerState hΔ hA).exists_norm_sub_le
  obtain ⟨C₁, hC₁, h₁⟩ := (isGappedEigenvector_upperState hΔ hA).exists_norm_sub_le
  refine ⟨2 * (C₀ + C₁), by positivity, fun ħ T hħ hT => ?_⟩
  set θ₀ := matterAngle Δ θ (A 0) with hθ₀
  set θ₁ := matterAngle Δ θ (A 1) with hθ₁
  set Ham := slowHamiltonian (solarHamiltonian Δ θ A) T with hHam
  set U := propagator ħ Ham T with hU
  have e0 := h₀ ħ T hħ hT T ⟨hT.le, le_rfl⟩
  have e1 := h₁ ħ T hħ hT T ⟨hT.le, le_rfl⟩
  rw [div_self hT.ne', ← hHam, ← hU, ← hθ₁] at e0 e1
  set φ₀ := adiabaticPhase (fun s => (A s + Δ - matterSplitting Δ θ (A s)) / 2)
    (fun s => lowerState (matterAngle Δ θ (A s))) ħ T T with hφ₀
  set φ₁ := adiabaticPhase (fun s => (A s + Δ + matterSplitting Δ θ (A s)) / 2)
    (fun s => upperState (matterAngle Δ θ (A s))) ħ T T with hφ₁
  have hunit : ‖U (EuclideanSpace.single 0 1)‖ = 1 := by
    have hcont : Continuous fun t => (Ham t : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      (contDiff_solarHamiltonian (hA.of_le one_le_two)).continuous.comp
        (continuous_id.div_const T)
    rw [ContinuousLinearMap.norm_map_of_mem_unitary (propagator_mem_unitary hcont T),
      PiLp.norm_single, norm_one]
  have hcomp : ∀ w : EuclideanSpace ℂ (Fin 2), ‖w 0‖ ≤ ‖w‖ := fun w => PiLp.norm_apply_le w 0
  have key : ‖U (EuclideanSpace.single 0 1) 0 - (((Real.cos θ₀ * Real.cos θ₁ : ℝ) : ℂ) * φ₀
      + ((Real.sin θ₀ * Real.sin θ₁ : ℝ) : ℂ) * φ₁)‖ ≤ (C₀ + C₁) * ħ / T := by
    have hw : U (EuclideanSpace.single 0 1)
          - ((Real.cos θ₀ : ℂ) • φ₀ • lowerState θ₁ + (Real.sin θ₀ : ℂ) • φ₁ • upperState θ₁)
        = (Real.cos θ₀ : ℂ) • (U (lowerState θ₀) - φ₀ • lowerState θ₁)
          + (Real.sin θ₀ : ℂ) • (U (upperState θ₀) - φ₁ • upperState θ₁) := by
      rw [single_zero_eq θ₀, map_add, map_smul, map_smul, smul_sub, smul_sub]
      abel
    have h0 : (U (EuclideanSpace.single 0 1)
          - ((Real.cos θ₀ : ℂ) • φ₀ • lowerState θ₁ + (Real.sin θ₀ : ℂ) • φ₁ • upperState θ₁)) 0
        = U (EuclideanSpace.single 0 1) 0 - (((Real.cos θ₀ * Real.cos θ₁ : ℝ) : ℂ) * φ₀
          + ((Real.sin θ₀ * Real.sin θ₁ : ℝ) : ℂ) * φ₁) := by
      simp only [lowerState, upperState, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, cons_val_zero, ofReal_mul]
      ring
    rw [← h0, hw]
    refine (hcomp _).trans ((norm_add_le _ _).trans ?_)
    have hn : ∀ r : ℝ, |r| ≤ 1 → ∀ w : EuclideanSpace ℂ (Fin 2), ‖(r : ℂ) • w‖ ≤ ‖w‖ :=
      fun r hr w => by
        rw [norm_smul, norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hr
    rw [add_mul, add_div]
    exact add_le_add ((hn _ (Real.abs_cos_le_one _) _).trans e0)
      ((hn _ (Real.abs_sin_le_one _) _).trans e1)
  have h := abs_norm_sq_sub_le ((hcomp _).trans_eq hunit) (norm_adiabaticPhase _ _ _ _ _)
    (norm_adiabaticPhase _ _ _ _ _) key
  rwa [mul_div_assoc, mul_assoc, ← mul_div_assoc (C₀ + C₁)]

/-! ### Detection in vacuum and production in dense matter -/

/-- In vacuum, for `Δ > 0`, the mixing angle in matter has the double angle of `θ`. -/
theorem cos_sin_matterAngle_zero (hΔ : 0 < Δ) (θ : ℝ) :
    Real.cos (2 * matterAngle Δ θ 0) = Real.cos (2 * θ) ∧
      Real.sin (2 * matterAngle Δ θ 0) = Real.sin (2 * θ) := by
  set z : ℂ := ((Δ * Real.cos (2 * θ) - 0 : ℝ) : ℂ) + (Δ * Real.sin (2 * θ) : ℝ) * I with hz
  have h2 : 2 * matterAngle Δ θ 0 = arg z := by
    rw [matterAngle, ← hz]
    ring
  have hn : ‖z‖ = Δ := by
    have e : z = (Δ : ℂ) * exp ((2 * θ : ℝ) * I) := by
      rw [hz, exp_mul_I, ← ofReal_cos, ← ofReal_sin, sub_zero]
      push_cast
      ring
    rw [e, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hΔ.le]
  have hc := norm_mul_cos_arg z
  have hs := norm_mul_sin_arg z
  have hre : z.re = Δ * Real.cos (2 * θ) := by
    simp only [hz, sub_zero, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  have him : z.im = Δ * Real.sin (2 * θ) := by
    simp only [hz, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
  rw [hn, hre] at hc
  rw [hn, him] at hs
  rw [h2]
  exact ⟨mul_left_cancel₀ hΔ.ne' hc, mul_left_cancel₀ hΔ.ne' hs⟩

/-- **Detection in vacuum**: with `A 1 = 0` and `Δ > 0`, the angle at detection is the vacuum
angle `θ`. -/
theorem exists_abs_survivalProbability_sub_le_vacuum (hΔ : 0 < Δ) (hθ : Real.sin (2 * θ) ≠ 0)
    (hA : ContDiff ℝ 2 A) (h1 : A 1 = 0) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T →
      |survivalProbability ħ Δ θ A T - averagedSurvival (matterAngle Δ θ (A 0)) θ|
      ≤ interferenceBound (matterAngle Δ θ (A 0)) θ + C * ħ / T := by
  obtain ⟨C, hC, h⟩ := exists_abs_survivalProbability_sub_le (mul_ne_zero hΔ.ne' hθ) hA
  refine ⟨C, hC, fun ħ T hħ hT => ?_⟩
  have e := cos_sin_matterAngle_zero hΔ θ
  have h' := h ħ T hħ hT
  rw [h1] at h'
  simpa only [averagedSurvival, interferenceBound, e.1, e.2] using h'

/-- The cosine and sine of the double angle in dense matter tend to `-1` and `0`. -/
theorem tendsto_cos_sin_matterAngle (Δ θ : ℝ) :
    Tendsto (fun a => Real.cos (2 * matterAngle Δ θ a)) atTop (𝓝 (-1)) ∧
      Tendsto (fun a => Real.sin (2 * matterAngle Δ θ a)) atTop (𝓝 0) := by
  set c := Δ * Real.cos (2 * θ) with hc
  set d := Δ * Real.sin (2 * θ) with hd
  have hu : Tendsto (fun a : ℝ => (a - c)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-c) tendsto_id)
  -- the number with the argument `2 θ_m`, divided by `a - c > 0`
  have hw : Tendsto (fun a : ℝ => (-1 : ℂ) + ((d * (a - c)⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 (-1)) := by
    have h := ((continuous_ofReal.tendsto _).comp (hu.const_mul d)).mul_const I
    simpa using h.const_add (-1 : ℂ)
  have harg : ∀ᶠ a in atTop, 2 * matterAngle Δ θ a
      = arg ((-1 : ℂ) + ((d * (a - c)⁻¹ : ℝ) : ℂ) * I) := by
    filter_upwards [eventually_gt_atTop c] with a ha
    have hpos : 0 < a - c := sub_pos.2 ha
    have e : ((Δ * Real.cos (2 * θ) - a : ℝ) : ℂ) + (Δ * Real.sin (2 * θ) : ℝ) * I
        = ((a - c : ℝ) : ℂ) * ((-1 : ℂ) + ((d * (a - c)⁻¹ : ℝ) : ℂ) * I) := by
      have h0 : ((a - c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hpos.ne'
      rw [← hc, ← hd]
      push_cast
      have h1 : (a : ℂ) - c ≠ 0 := by rwa [ofReal_sub] at h0
      field_simp
      ring
    rw [matterAngle, e, arg_ofReal_mul hpos]
    ring
  have hn : Tendsto (fun a : ℝ => ‖(-1 : ℂ) + ((d * (a - c)⁻¹ : ℝ) : ℂ) * I‖) atTop (𝓝 1) := by
    simpa using hw.norm
  have hne : ∀ a : ℝ, (-1 : ℂ) + ((d * (a - c)⁻¹ : ℝ) : ℂ) * I ≠ 0 := fun a h => by
    have := congrArg re h
    simp at this
  constructor
  · have h := ((continuous_re.tendsto _).comp hw).div hn one_ne_zero
    rw [neg_re, one_re, div_one] at h
    refine h.congr' ?_
    filter_upwards [harg] with a ha
    rw [ha, cos_arg (hne a)]
    rfl
  · have h := ((continuous_im.tendsto _).comp hw).div hn one_ne_zero
    rw [neg_im, one_im, neg_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [harg] with a ha
    rw [ha, sin_arg]
    rfl

/-- **In dense matter the electron neutrino is the upper state**: `|⟨ν_e, n_upper⟩|² → 1`. -/
theorem tendsto_norm_inner_upperState (Δ θ : ℝ) :
    Tendsto (fun a => ‖⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2)),
      upperState (matterAngle Δ θ a)⟫_ℂ‖ ^ 2) atTop (𝓝 1) := by
  have h := ((tendsto_cos_sin_matterAngle Δ θ).1.const_sub 1).div_const 2
  rw [sub_neg_eq_add, one_add_one_eq_two, div_self two_ne_zero] at h
  refine h.congr fun a => ?_
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  change _ = ‖(Real.sin (matterAngle Δ θ a) : ℂ)‖ ^ 2
  rw [norm_real, Real.norm_eq_abs, sq_abs, Real.sin_sq_eq_half_sub]
  ring

/-- **Production in dense matter**: the probability without interference tends to `sin² θ`. -/
theorem tendsto_averagedSurvival_dense (Δ θ : ℝ) :
    Tendsto (fun a => averagedSurvival (matterAngle Δ θ a) θ) atTop (𝓝 (Real.sin θ ^ 2)) := by
  have h := (((tendsto_cos_sin_matterAngle Δ θ).1.mul_const (Real.cos (2 * θ))).const_add
    1).div_const 2
  have e : (1 + -1 * Real.cos (2 * θ)) / 2 = Real.sin θ ^ 2 := by
    rw [Real.sin_sq_eq_half_sub]
    ring
  rwa [e] at h

/-- In dense matter the interference disappears. -/
theorem tendsto_interferenceBound_dense (Δ θ : ℝ) :
    Tendsto (fun a => interferenceBound (matterAngle Δ θ a) θ) atTop (𝓝 0) := by
  have h := (((tendsto_cos_sin_matterAngle Δ θ).2.mul_const (Real.sin (2 * θ))).abs).div_const 2
  rwa [zero_mul, abs_zero, zero_div] at h

/-- **An electron neutrino from dense matter arrives with the probability `sin² θ`**: for every
`ε > 0` there is a potential `a₀` such that for every profile that starts above `a₀` and ends in
vacuum, `|P - sin² θ| ≤ ε + C ħ/T`. -/
theorem exists_abs_survivalProbability_sub_sin_sq_le (hΔ : 0 < Δ) (hθ : Real.sin (2 * θ) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀, ∀ A : ℝ → ℝ, ContDiff ℝ 2 A → a₀ ≤ A 0 → A 1 = 0 →
      ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T →
        |survivalProbability ħ Δ θ A T - Real.sin θ ^ 2| ≤ ε + C * ħ / T := by
  have h := ((((tendsto_averagedSurvival_dense Δ θ).sub_const (Real.sin θ ^ 2)).abs).add
    (tendsto_interferenceBound_dense Δ θ))
  rw [sub_self, abs_zero, add_zero] at h
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 (h.eventually_le_const hε)
  refine ⟨a₀, fun A hA h0 h1 => ?_⟩
  obtain ⟨C, hC, hP⟩ := exists_abs_survivalProbability_sub_le_vacuum hΔ hθ hA h1
  refine ⟨C, hC, fun ħ T hħ hT => ?_⟩
  refine (abs_sub_le _ (averagedSurvival (matterAngle Δ θ (A 0)) θ) _).trans ?_
  have h2 := hP ħ T hħ hT
  have h3 := ha₀ (A 0) h0
  linarith

/-- **Matter effects**: for `|θ| < π/4`, the value `sin² θ` of production in dense matter is below
`1/2`, while without matter the probability without interference, `1 - sin² 2θ/2`, is at least
`1/2`. -/
theorem sin_sq_lt_half_le_averagedSurvival (hθ : |θ| < Real.pi / 4) :
    Real.sin θ ^ 2 < 1 / 2 ∧ 1 / 2 ≤ averagedSurvival θ θ ∧
      averagedSurvival θ θ = 1 - Real.sin (2 * θ) ^ 2 / 2 := by
  have h := abs_lt.1 hθ
  have hc : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sin_sq_eq_half_sub]
    linarith
  · unfold averagedSurvival
    linarith [mul_self_nonneg (Real.cos (2 * θ))]
  · rw [averagedSurvival, ← sq, Real.cos_sq']
    ring

end PhysicsMath.ParticlePhysics.FlavourMixing
