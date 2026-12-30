module

public import PhysicsMath.Mathematics.ProjectiveSpeed
public import PhysicsMath.QuantumMechanics.Foundations.Ehrenfest
public import PhysicsMath.QuantumMechanics.Foundations.NormConservation
public import PhysicsMath.QuantumMechanics.MixedStates.VonNeumann
public import PhysicsMath.QuantumMechanics.Metrology.Unitary
public import PhysicsMath.StatisticalMechanics.LinearResponse.Evolution

/-!
# Energy and time

Time as the parameter: from measurements on `N` copies of a system that evolves with the Hamiltonian
`H`, no unbiased estimate of the time has an error below `ħ/(2 ΔE √N)` (Mandelstam and Tamm).
The ray of the state vector moves with the speed `ΔE/ħ`, so
`arccos |⟨ψ_0|ψ_τ⟩| ≤ ∫₀^τ ΔE dt / ħ` also for a Hamiltonian that depends on the time (Anandan and
Aharonov). Under a constant Hamiltonian an orthogonal state is not reached before `πħ/(2ΔE)`, and a
superposition of two energy eigenstates reaches it then.

## Physical assumptions
The Schrödinger equation of `Foundations/Postulates`; for a Hamiltonian that depends on the time the
von Neumann equation of `LinearResponse/Postulates`. The probabilities of generalized measurements
as in `Metrology/Measurement`.

## Main results
- `mandelstam_tamm`
- `anandan_aharonov`, `eq_rankOne_propagator`
- `pi_mul_hbar_div_le_of_orthogonal`, `exists_orthogonal_at_speed_limit`

## Not covered
Unbounded Hamiltonians, speed limits for mixed states and open systems.

## References
- L. Mandelstam, I. Tamm, *The Uncertainty Relation Between Energy and Time in Non-relativistic
  Quantum Mechanics*, J. Phys. (USSR) 9, 249 (1945), reprinted in I. E. Tamm, *Selected Papers*
  (Springer, 1991), p. 115
- J. Anandan, Y. Aharonov, *Geometry of quantum evolution*, Phys. Rev. Lett. 65, 1697 (1990)
- S. L. Braunstein, C. M. Caves, *Statistical distance and the geometry of quantum states*,
  Phys. Rev. Lett. 72, 3439 (1994)
-/

@[expose] public section

open Finset Set Real InnerProductSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology

namespace PhysicsMath.QuantumMechanics.Metrology

open Foundations Mathematics MixedStates MixedStates.DensityOperator Information
  StatisticalMechanics.LinearResponse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ}

/-! ### The speed of the ray -/

/-- The part of `-(i/ħ) A v` orthogonal to a unit vector `v` has the norm `ΔA/ħ`. -/
theorem norm_orthogonal_part_schrodinger (hħ : 0 < ħ) (A : Observable H) (v : H) :
    ‖(-(Complex.I / ħ)) • (A : H →L[ℂ] H) v
        - ⟪v, (-(Complex.I / ħ)) • (A : H →L[ℂ] H) v⟫_ℂ • v‖
      = √(variance (A : H →L[ℂ] H) v) / ħ := by
  have h : (-(Complex.I / ħ)) • (A : H →L[ℂ] H) v
        - ⟪v, (-(Complex.I / ħ)) • (A : H →L[ℂ] H) v⟫_ℂ • v
      = (-(Complex.I / ħ))
        • ((A : H →L[ℂ] H) v - (Foundations.expectation (A : H →L[ℂ] H) v : ℂ) • v) := by
    rw [inner_smul_right, inner_apply_eq_expectation, smul_sub, smul_smul]
  rw [h, norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg hħ.le, variance, sqrt_sq (norm_nonneg _), one_div_mul_eq_div]

/-- **Anandan and Aharonov**: under the time-dependent Hamiltonian `Ham` the angle between the
rays of the initial and the final state is at most `∫ ΔE dt / ħ`. -/
theorem anandan_aharonov {Ham : ℝ → Observable H} (hħ : 0 < ħ)
    (h : Continuous fun t => (Ham t : H →L[ℂ] H)) {ψ₀ : H} (h0 : ‖ψ₀‖ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    arccos ‖⟪ψ₀, propagator ħ Ham τ ψ₀⟫_ℂ‖
      ≤ (∫ t in (0 : ℝ)..τ, √(variance (Ham t : H →L[ℂ] H) (propagator ħ Ham t ψ₀))) / ħ := by
  set ψ := fun t => propagator ħ Ham t ψ₀ with hψ
  have hd : ∀ t, HasDerivAt ψ ((-(Complex.I / ħ)) • (Ham t : H →L[ℂ] H) (ψ t)) t := fun t =>
    ((ContinuousLinearMap.apply ℂ H ψ₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_propagator h t)
  have hn : ∀ t, ‖ψ t‖ = 1 := fun t => by
    have h1 := Unitary.norm_map ⟨_, propagator_mem_unitary h (ħ := ħ) t⟩ ψ₀
    exact h1.trans h0
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hHψ : Continuous fun t => (Ham t : H →L[ℂ] H) (ψ t) := h.clm_apply hψc
  have hg : Continuous fun t => √(variance (Ham t : H →L[ℂ] H) (ψ t)) / ħ := by
    refine (continuous_sqrt.comp ?_).div_const _
    have he : Continuous fun t => Foundations.expectation (Ham t : H →L[ℂ] H) (ψ t) :=
      Complex.continuous_re.comp (hψc.inner hHψ)
    exact ((hHψ.sub ((Complex.continuous_ofReal.comp he).smul hψc)).norm).pow 2
  have h1 := arccos_norm_inner_le_integral (u := ψ)
    (g := fun t => √(variance (Ham t : H →L[ℂ] H) (ψ t)) / ħ) hτ hψc.continuousOn
    (fun t _ => hd t) (fun t _ => hn t) hg.integrableOn_Icc
    fun t _ => (norm_orthogonal_part_schrodinger hħ (Ham t) (ψ t)).le
  have h2 : ψ 0 = ψ₀ := by simp only [hψ, propagator_zero, one_apply_eq_self]
  rwa [h2, intervalIntegral.integral_div] at h1

/-- The solution of the von Neumann equation that starts in the pure state `ψ₀` is the pure state
of the vector `U(t) ψ₀`, with the propagator `U` of the Hamiltonian. -/
theorem eq_rankOne_propagator
    {Ham : ℝ → Observable H} {ρ : ℝ → H →L[ℂ] H} (hρ : IsVonNeumannEvolution ħ Ham ρ) {ψ₀ : H}
    (h0 : ρ 0 = rankOne ℂ ψ₀ ψ₀) :
    ρ = fun t => rankOne ℂ (propagator ħ Ham t ψ₀) (propagator ħ Ham t ψ₀) := by
  rw [hρ.eq_evolve, h0]
  funext t
  rw [evolve, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, comp_rankOne, rankOne_comp, ContinuousLinearMap.adjoint_adjoint]

/-! ### Constant Hamiltonians -/

/-- **The speed limit of Mandelstam and Tamm**: the angle between the rays grows at most with the
rate `ΔE/ħ`, which is constant. -/
theorem arccos_norm_inner_le_of_schrodinger {Ham : Observable H} {ψ : ℝ → H}
    (h : IsSchrodingerEvolution ħ Ham ψ) (h0 : ‖ψ 0‖ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    arccos ‖⟪ψ 0, ψ τ⟫_ℂ‖ ≤ √(variance (Ham : H →L[ℂ] H) (ψ 0)) * τ / ħ := by
  have hn : ∀ t, ‖ψ t‖ = 1 := fun t => (h.norm_eq t 0).trans h0
  have h1 := arccos_norm_inner_le_integral (u := ψ)
    (g := fun _ => √(variance (Ham : H →L[ℂ] H) (ψ 0)) / ħ) hτ
    h.differentiable.continuous.continuousOn (fun t _ => h.hasDerivAt t) (fun t _ => hn t)
    continuous_const.integrableOn_Icc fun t _ => by
      rw [norm_orthogonal_part_schrodinger h.hbar_pos Ham (ψ t),
        h.variance_eq_of_commute h0 Ham (Commute.refl _) t 0]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  exact h1.trans_eq (by ring)

/-- **No orthogonal state before `πħ/(2ΔE)`.** -/
theorem pi_mul_hbar_div_le_of_orthogonal {Ham : Observable H} {ψ : ℝ → H}
    (h : IsSchrodingerEvolution ħ Ham ψ) (h0 : ‖ψ 0‖ = 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (horth : ⟪ψ 0, ψ τ⟫_ℂ = 0) :
    0 < √(variance (Ham : H →L[ℂ] H) (ψ 0)) ∧
      π * ħ / (2 * √(variance (Ham : H →L[ℂ] H) (ψ 0))) ≤ τ := by
  have h1 := arccos_norm_inner_le_of_schrodinger h h0 hτ
  rw [horth, norm_zero, arccos_zero, le_div_iff₀ h.hbar_pos] at h1
  have h2 : 0 < √(variance (Ham : H →L[ℂ] H) (ψ 0)) := by
    refine (sqrt_nonneg _).lt_of_ne fun h3 => ?_
    rw [← h3, zero_mul] at h1
    exact h1.not_gt (mul_pos (div_pos pi_pos two_pos) h.hbar_pos)
  refine ⟨h2, ?_⟩
  rw [div_le_iff₀ (mul_pos two_pos h2)]
  linear_combination 2 * h1

/-- In the superposition with equal weights of two orthonormal eigenvectors of the eigenvalues
`E₁` and `E₂` the variance is `((E₁ - E₂)/2)²`. -/
private theorem variance_superposition (Ham : Observable H) {e₁ e₂ : H} {E₁ E₂ : ℝ}
    (hn₁ : ‖e₁‖ = 1) (hn₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    (h₁ : (Ham : H →L[ℂ] H) e₁ = (E₁ : ℂ) • e₁) (h₂ : (Ham : H →L[ℂ] H) e₂ = (E₂ : ℂ) • e₂) :
    ‖((√2 : ℝ) : ℂ)⁻¹ • (e₁ + e₂)‖ = 1 ∧
      variance (Ham : H →L[ℂ] H) (((√2 : ℝ) : ℂ)⁻¹ • (e₁ + e₂)) = ((E₁ - E₂) / 2) ^ 2 := by
  set c : ℂ := ((√2 : ℝ) : ℂ)⁻¹ with hc
  have horth' : ⟪e₂, e₁⟫_ℂ = 0 := inner_eq_zero_symm.mp horth
  have hself : ∀ e : H, ‖e‖ = 1 → ⟪e, e⟫_ℂ = 1 := fun e he => by
    rw [inner_self_eq_norm_sq_to_K, he]
    simp
  have hcc : conj c * c = 2⁻¹ := by
    rw [hc, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hinner : ∀ a b a' b' : ℝ, ⟪c • ((a : ℂ) • e₁ + (b : ℂ) • e₂),
      c • ((a' : ℂ) • e₁ + (b' : ℂ) • e₂)⟫_ℂ = (((a * a' + b * b') / 2 : ℝ) : ℂ) := by
    intro a b a' b'
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, hcc]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hself e₁ hn₁,
      hself e₂ hn₂, horth, horth', Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add]
    push_cast
    ring
  have hψ : c • (e₁ + e₂) = c • (((1 : ℝ) : ℂ) • e₁ + ((1 : ℝ) : ℂ) • e₂) := by
    rw [Complex.ofReal_one, one_smul, one_smul]
  have hnorm : ‖c • (e₁ + e₂)‖ = 1 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hψ, hinner, RCLike.re_to_complex, Complex.ofReal_re,
      mul_one, one_add_one_eq_two, div_self two_ne_zero, sqrt_one]
  have hH : (Ham : H →L[ℂ] H) (c • (e₁ + e₂)) = c • ((E₁ : ℂ) • e₁ + (E₂ : ℂ) • e₂) := by
    rw [map_smul, map_add, h₁, h₂]
  have hmean : Foundations.expectation (Ham : H →L[ℂ] H) (c • (e₁ + e₂)) = (E₁ + E₂) / 2 := by
    rw [Foundations.expectation, hH, hψ, hinner, Complex.ofReal_re, one_mul, one_mul]
  refine ⟨hnorm, ?_⟩
  have h : (Ham : H →L[ℂ] H) (c • (e₁ + e₂)) - (((E₁ + E₂) / 2 : ℝ) : ℂ) • c • (e₁ + e₂)
      = c • ((((E₁ - E₂) / 2 : ℝ) : ℂ) • e₁ + ((-((E₁ - E₂) / 2) : ℝ) : ℂ) • e₂) := by
    rw [hH]
    push_cast
    module
  rw [variance, hmean, h, norm_sq_eq_re_inner (𝕜 := ℂ), hinner, RCLike.re_to_complex,
    Complex.ofReal_re]
  ring

/-- Two phases whose difference is `±π` cancel: `e^{-iE₁τ/ħ} + e^{-iE₂τ/ħ} = 0` at
`τ = πħ/|E₁ - E₂|`. -/
private theorem exp_add_exp_eq_zero_at_speed_limit (hħ : ħ ≠ 0) {E₁ E₂ : ℝ} (hE : E₁ ≠ E₂) :
    Complex.exp (-(Complex.I * E₁ / ħ) * (π * ħ / (2 * (|E₁ - E₂| / 2)) : ℝ))
      + Complex.exp (-(Complex.I * E₂ / ħ) * (π * ħ / (2 * (|E₁ - E₂| / 2)) : ℝ)) = 0 := by
  set τ := π * ħ / (2 * (|E₁ - E₂| / 2)) with hτ
  have hΔ : E₁ - E₂ ≠ 0 := sub_ne_zero.mpr hE
  have h : Complex.exp (-(Complex.I * E₂ / ħ) * τ) = Complex.exp (-(Complex.I * E₁ / ħ) * τ)
      * Complex.exp ((((E₁ - E₂) * τ / ħ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp : Complex.exp ((((E₁ - E₂) * τ / ħ : ℝ) : ℂ) * Complex.I) = -1 := by
    have h2 : (E₁ - E₂) * τ / ħ = (E₁ - E₂) / |E₁ - E₂| * π := by
      rw [hτ]
      have := abs_ne_zero.mpr hΔ
      field_simp
    rcases lt_or_gt_of_ne hΔ with h3 | h3
    · rw [h2, abs_of_neg h3, div_neg, div_self hΔ, neg_one_mul, Complex.ofReal_neg, neg_mul,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    · rw [h2, abs_of_pos h3, div_self hΔ, one_mul, Complex.exp_pi_mul_I]
  rw [h, hexp, mul_neg_one, add_neg_cancel]

/-- **The bound is reached**: the superposition of two eigenstates of the energies `E₁ ≠ E₂` with
equal weights solves the Schrödinger equation, has `ΔE = |E₁ - E₂|/2` and is orthogonal to its
initial state at `πħ/(2ΔE)`. -/
theorem exists_orthogonal_at_speed_limit (hħ : 0 < ħ) (Ham : Observable H) {e₁ e₂ : H} {E₁ E₂ : ℝ}
    (hn₁ : ‖e₁‖ = 1) (hn₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    (h₁ : (Ham : H →L[ℂ] H) e₁ = (E₁ : ℂ) • e₁) (h₂ : (Ham : H →L[ℂ] H) e₂ = (E₂ : ℂ) • e₂)
    (hE : E₁ ≠ E₂) :
    ∃ ψ : ℝ → H, IsSchrodingerEvolution ħ Ham ψ ∧ ‖ψ 0‖ = 1 ∧
      √(variance (Ham : H →L[ℂ] H) (ψ 0)) = |E₁ - E₂| / 2 ∧
      ⟪ψ 0, ψ (π * ħ / (2 * (|E₁ - E₂| / 2)))⟫_ℂ = 0 := by
  set c : ℂ := ((√2 : ℝ) : ℂ)⁻¹ with hc
  set w : ℝ → ℝ → ℂ := fun E t => Complex.exp (-(Complex.I * E / ħ) * t) with hw
  set ψ : ℝ → H := fun t => c • (w E₁ t • e₁ + w E₂ t • e₂) with hψ
  have hd : ∀ (E : ℝ) (t : ℝ), HasDerivAt (w E) (w E t * -(Complex.I * E / ħ)) t := by
    intro E t
    have := ((hasDerivAt_id t).ofReal_comp.const_mul (-(Complex.I * E / ħ))).cexp
    simpa [hw] using this
  have hψd : ∀ t, HasDerivAt ψ (c • ((w E₁ t * -(Complex.I * E₁ / ħ)) • e₁
      + (w E₂ t * -(Complex.I * E₂ / ħ)) • e₂)) t := fun t =>
    (((hd E₁ t).smul_const e₁).add ((hd E₂ t).smul_const e₂)).const_smul c
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hS : IsSchrodingerEvolution ħ Ham ψ := by
    refine ⟨hħ, fun t => (hψd t).differentiableAt, fun t => ?_⟩
    have hI : ∀ (E : ℝ) (x : ℂ), Complex.I * ħ * (c * (x * -(Complex.I * E / ħ)))
        = c * (x * E) := by
      intro E x
      field_simp
      rw [Complex.I_sq]
      ring
    rw [(hψd t).deriv]
    simp only [hψ, map_smul, map_add, h₁, h₂, smul_add, smul_smul]
    congr 1 <;> congr 1
    · rw [hI, mul_assoc]
    · rw [hI, mul_assoc]
  have hψ0 : ψ 0 = c • (e₁ + e₂) := by simp [hψ, hw]
  obtain ⟨hnorm, hvar⟩ := variance_superposition Ham hn₁ hn₂ horth h₁ h₂
  rw [← hc, ← hψ0] at hnorm hvar
  refine ⟨ψ, hS, hnorm, by rw [hvar, sqrt_sq_eq_abs, abs_div, abs_two], ?_⟩
  set τ := π * ħ / (2 * (|E₁ - E₂| / 2)) with hτ
  have hrel : w E₂ τ = -w E₁ τ := by
    have h := exp_add_exp_eq_zero_at_speed_limit hħ.ne' hE
    exact eq_neg_of_add_eq_zero_right h
  have horth' : ⟪e₂, e₁⟫_ℂ = 0 := inner_eq_zero_symm.mp horth
  change ⟪ψ 0, c • (w E₁ τ • e₁ + w E₂ τ • e₂)⟫_ℂ = 0
  rw [hψ0, hrel, inner_smul_left, inner_smul_right]
  simp only [inner_add_left, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn₁,
    hn₂, horth, horth']
  simp

/-! ### Time as the parameter -/

variable [FiniteDimensional ℂ H] {μ : Type*} [Fintype μ]

/-- **Mandelstam and Tamm**: `N` copies of a system are measured at the time `τ`, each with its own
generalized measurement, and the estimate `est` of the outcomes is an unbiased estimate of the time
near `τ`. Then the energy is uncertain, and the error of the estimate is at least
`ħ/(2 ΔE √N)`. -/
theorem mandelstam_tamm {Ham : Observable H} {ψ : ℝ → H} (h : IsSchrodingerEvolution ħ Ham ψ)
    (h0 : ‖ψ 0‖ = 1) {τ : ℝ} {N : ℕ} (M : Fin N → EffectMeasurement H μ)
    {est : (Fin N → μ) → ℝ}
    (hest : ∀ᶠ t in 𝓝 τ, ∑ x, (∏ k, (M k).prob
      (ofState ⟨ψ t, (h.norm_eq t 0).trans h0⟩) (x k)) * est x = t) :
    0 < √(variance (Ham : H →L[ℂ] H) (ψ τ)) ∧
      ħ / (2 * √(variance (Ham : H →L[ℂ] H) (ψ τ)) * √N)
        ≤ √(outcomeVariance (fun x => ∏ k, (M k).prob
          (ofState ⟨ψ τ, (h.norm_eq τ 0).trans h0⟩) (x k)) est) := by
  set ρ : ℝ → DensityOperator H := fun t => ofState ⟨ψ t, (h.norm_eq t 0).trans h0⟩ with hρ
  set G : Observable H :=
    ⟨((ħ⁻¹ : ℝ) : ℂ) • (Ham : H →L[ℂ] H), IsSelfAdjoint.smul (Complex.conj_ofReal _) Ham.2⟩ with hG
  have hd : HasDerivAt (fun t => (ρ t).op) (rotationDeriv (ρ τ) (G : H →L[ℂ] H)) τ := by
    refine (hasDerivAt_rankOne_schrodinger h τ).congr_deriv ?_
    have h1 : -(Complex.I / ħ) = -Complex.I * ((ħ⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, neg_mul, div_eq_mul_inv]
    change _ = (-Complex.I) • ((((ħ⁻¹ : ℝ) : ℂ) • (Ham : H →L[ℂ] H)) * rankOne ℂ (ψ τ) (ψ τ)
      - rankOne ℂ (ψ τ) (ψ τ) * (((ħ⁻¹ : ℝ) : ℂ) • (Ham : H →L[ℂ] H)))
    rw [h1, Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul]
  obtain ⟨hpos, hle⟩ := inv_mul_quantumFisher_le_variance (ρ := ρ) hd M hest
  have hvar : variance (G : H →L[ℂ] H) (ψ τ) = (ħ⁻¹) ^ 2 * variance (Ham : H →L[ℂ] H) (ψ τ) :=
    variance_real_smul _ _ _
  have hF : quantumFisher (ρ τ) (rotationDeriv (ρ τ) (G : H →L[ℂ] H))
      = 4 * ((ħ⁻¹) ^ 2 * variance (Ham : H →L[ℂ] H) (ψ τ)) := by
    rw [← hvar]
    exact quantumFisher_ofState _ G
  rw [hF] at hpos hle
  set V := variance (Ham : H →L[ℂ] H) (ψ τ) with hV
  have hħ := h.hbar_pos
  have hV0 : 0 < V := by
    refine (show 0 ≤ V from sq_nonneg _).lt_of_ne fun h1 => ?_
    rw [← h1] at hpos
    simp at hpos
  have hN : (0 : ℝ) < N := by
    refine (Nat.cast_nonneg N).lt_of_ne fun h1 => ?_
    rw [← h1, zero_mul] at hpos
    exact lt_irrefl _ hpos
  refine ⟨sqrt_pos.mpr hV0, le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hle)⟩
  rw [div_pow, mul_pow, mul_pow, sq_sqrt hV0.le, sq_sqrt hN.le]
  field_simp
  ring

end PhysicsMath.QuantumMechanics.Metrology
