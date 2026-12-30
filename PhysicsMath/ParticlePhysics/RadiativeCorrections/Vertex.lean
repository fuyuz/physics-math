module

public import PhysicsMath.ParticlePhysics.RadiativeCorrections.LoopSpace
public import PhysicsMath.ParticlePhysics.RadiativeCorrections.Numerator

/-!
# The vertex of one loop

An electron of mass `m > 0` goes from the momentum `p` to `p' = p + q`. To first order in
`α = e²/4π` the vertex `ū' γ^μ u` of its coupling to an external field receives the addition

`V^μ = -i e² ∫ d⁴k/(2π)⁴ ū' γ^ν (k̸' + m) γ^μ (k̸ + m) γ_ν u / (D₁ D₂ D₃)`, `k' = k + q`,

with `D₁ = k² - m² + iε`, `D₂ = k'² - m² + iε`, `D₃ = (k - p)² - M² + iε`. Here `M` is the mass
of the exchanged photon (`M = 0`; other values describe a heavy vector boson with the same
coupling). The integral is defined as in `LoopIntegral.lean`: first over `k⁰`, then over space,
with the subtraction of Pauli and Villars, `1/D₃(M) - 1/D₃(Λ)`. The limit `ε → 0+` is taken
first, `Λ → ∞` at the end.

This file proves that `V^μ` has the form `F₁ ū' γ^μ u + F₂ ū' (i σ^μν q_ν/2m) u`.

## Physical assumptions
The amplitude above, that is, Feynman's rules of quantum electrodynamics in Feynman's gauge, with
the regularization of Pauli and Villars. It is an input that describes the interaction; the
derivation from the quantized fields is not covered. The spinors solve the free Dirac equation
in momentum space, with momenta on the mass shell with positive energy.

## Main definitions
- `vertexCorrection γ e m M Λ ε 𝐩 𝐩' u' u μ = V^μ`
- `formFactorOne α m M Λ ε q²`, `formFactorTwo α m M Λ ε q²`

## Main results
- `vertexCorrection_eq`:
  **`V^μ = F₁ ū' γ^μ u + F₂ ū' (i σ^μν q_ν/2m) u`**
- `integrable_vertexIntegrand_energy`, `integrable_vertexIntegral_space`: the two integrals
  converge absolutely

## Not covered
The other diagrams of first order (self-energy of the electron and of the photon), the
renormalization of the charge, and higher orders.

## References
- J. Schwinger, *On Quantum-Electrodynamics and the Magnetic Moment of the Electron*,
  Phys. Rev. 73, 416 (1948)
- R. P. Feynman, *Space-Time Approach to Quantum Electrodynamics*, Phys. Rev. 76, 769 (1949)
- W. Pauli, F. Villars, *On the Invariant Regularization in Relativistic Quantum Theory*,
  Rev. Mod. Phys. 21, 434 (1949)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §6.2, §6.3, §7.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.RadiativeCorrections

open MeasureTheory Matrix Complex Set PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The square `q² = (p' - p)²` of the momentum transfer. -/
noncomputable def momentumTransfer (m : ℝ) (p p' : Momentum) : ℝ :=
  minkowski (fourMomentum m p' - fourMomentum m p) (fourMomentum m p' - fourMomentum m p)

theorem momentumTransfer_nonpos (m : ℝ) (p p' : Momentum) : momentumTransfer m p p' ≤ 0 :=
  minkowski_sub_fourMomentum_nonpos m p p'

/-- **The vertex of one loop**, `V^μ`, between the spinors `u` and `u'` of the momenta `𝐩` and
`𝐩'`. -/
noncomputable def vertexCorrection (γ : Fin 4 → Matrix n n ℂ) (e m M Λ ε : ℝ)
    (p p' : Momentum) (u' u : n → ℂ) (μ : Fin 4) : ℂ :=
  -(I * (e : ℂ) ^ 2 / (2 * π) ^ 4)
    * loopIntegral
      (vertexAmplitude γ m u' u (fourMomentum m p' - fourMomentum m p) μ)
      (fourMomentum m p) (fourMomentum m p') m M Λ ε

/-- The difference `1/(Δ_M - iε) - 1/(Δ_Λ - iε)` at the Feynman parameters `y`, `z`. -/
noncomputable def regulatedPole (m M Λ ε q2 y z : ℝ) : ℂ :=
  ((feynmanMass m M q2 y z : ℂ) - ε * I)⁻¹ - ((feynmanMass m Λ q2 y z : ℂ) - ε * I)⁻¹

/-- **The form factor of the charge**, `F₁ - 1` without renormalization. -/
noncomputable def formFactorOne (α m M Λ ε q2 : ℝ) : ℂ :=
  α / (2 * π) * (∫ r in unitTriangle,
      ((((r.1 + r.2) * (1 - r.1) * q2 + (1 - 4 * r.2 + r.2 ^ 2) * m ^ 2 : ℝ)) : ℂ)
        * regulatedPole m M Λ ε q2 r.1 r.2)
    + α / (4 * π ^ 2) * ∫ r in unitTriangle,
      radialRemainder (feynmanMass m M q2 r.1 r.2) (feynmanMass m Λ q2 r.1 r.2) ε

/-- **The form factor of the magnetic moment**, `F₂`. -/
noncomputable def formFactorTwo (α m M Λ ε q2 : ℝ) : ℂ :=
  α / (2 * π) * ∫ r in unitTriangle,
    (((2 * m ^ 2 * r.2 * (1 - r.2) : ℝ)) : ℂ) * regulatedPole m M Λ ε q2 r.1 r.2

theorem continuous_regulatedPole (m M Λ q2 : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun r : ℝ × ℝ => regulatedPole m M Λ ε q2 r.1 r.2 := by
  have h : ∀ M' : ℝ, Continuous fun r : ℝ × ℝ =>
      ((feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I)⁻¹ := by
    intro M'
    refine Continuous.inv₀ (by unfold feynmanMass; fun_prop) fun r => ?_
    exact slitPlane_ne_zero (ofReal_sub_mul_I_mem_slitPlane _ hε)
  exact (h M).sub (h Λ)

/-- The integrand of the vertex is absolutely integrable over the energy `k⁰`. -/
theorem integrable_vertexIntegrand_energy {γ : Fin 4 → Matrix n n ℂ} (h : IsClifford γ)
    (m M Λ : ℝ) {ε : ℝ} (hε : 0 < ε) (p p' : Momentum) (u' u : n → ℂ) (μ : Fin 4)
    (k : Momentum) :
    Integrable fun t : ℝ => loopIntegrand
      (vertexAmplitude γ m u' u (fourMomentum m p' - fourMomentum m p) μ)
      (fourMomentum m p) (fourMomentum m p') m M Λ ε (timeSpace t k) := by
  rw [vertexAmplitude_eq_quadraticNumerator h]
  exact integrable_loopIntegrand_energy _ _ _ m M Λ p p' hε k

/-- The integral of the vertex over `k⁰` is absolutely integrable over space. -/
theorem integrable_vertexIntegral_space {γ : Fin 4 → Matrix n n ℂ} (h : IsClifford γ)
    (m M Λ : ℝ) {ε : ℝ} (hε : 0 < ε) (p p' : Momentum) (u' u : n → ℂ) (μ : Fin 4) :
    Integrable fun k : Momentum => ∫ t : ℝ, loopIntegrand
      (vertexAmplitude γ m u' u (fourMomentum m p' - fourMomentum m p) μ)
      (fourMomentum m p) (fourMomentum m p') m M Λ ε (timeSpace t k) := by
  rw [vertexAmplitude_eq_quadraticNumerator h]
  exact integrable_loopIntegral_space _ _ _ m M Λ p p' hε

/-- The part that is odd under `x ↔ y` vanishes. -/
private theorem integral_odd_part {L : ℝ} (f : ℝ → ℂ) (hf : ∀ y, f (L - y) = f y) :
    ∫ y in (0 : ℝ)..L, (((L - 2 * y : ℝ)) : ℂ) * f y = 0 := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun y : ℝ => (((L - 2 * y : ℝ)) : ℂ) * f y) (a := 0) (b := L) L
  rw [sub_self, sub_zero] at h
  have e : ∀ y : ℝ, (((L - 2 * (L - y) : ℝ)) : ℂ) * f (L - y)
      = -((((L - 2 * y : ℝ)) : ℂ) * f y) := fun y => by
    rw [hf]
    push_cast
    ring
  simp only [e, intervalIntegral.integral_neg] at h
  exact CharZero.neg_eq_self_iff.1 h

/-- **The vertex of one loop has two form factors**:
`V^μ = F₁ ū' γ^μ u + F₂ ū' (i σ^μν q_ν/2m) u`, with the same numbers `F₁`, `F₂` for all `μ`
and all spinors. -/
theorem vertexCorrection_eq {γ : Fin 4 → Matrix n n ℂ} (h : IsGammaFamily γ) (e : ℝ) {m : ℝ}
    (hm : m ≠ 0) (M Λ : ℝ) {ε : ℝ} (hε : 0 < ε) (p p' : Momentum) {u' u : n → ℂ}
    (hu : slash γ (fourMomentum m p) *ᵥ u = (m : ℂ) • u)
    (hu' : slash γ (fourMomentum m p') *ᵥ u' = (m : ℂ) • u') (μ : Fin 4) :
    vertexCorrection γ e m M Λ ε p p' u' u μ
      = formFactorOne (e ^ 2 / (4 * π)) m M Λ ε (momentumTransfer m p p')
          * diracBar γ u' (γ μ) u
        + formFactorTwo (e ^ 2 / (4 * π)) m M Λ ε (momentumTransfer m p p')
          * diracBar γ u' ((2 * (m : ℂ))⁻¹
              • pauliMatrixOf γ (fourMomentum m p' - fourMomentum m p) μ) u := by
  set P : FourVector := fourMomentum m p with hP
  set P' : FourVector := fourMomentum m p' with hP'
  set q2 : ℝ := momentumTransfer m p p' with hq2
  have hq2' : minkowski (P' - P) (P' - P) = q2 := by
    rw [hq2, momentumTransfer, hP, hP']
  set V := diracBar γ u' (γ μ) u with hV
  set S := diracBar γ u' 1 u with hS
  set G := diracBar γ u' ((2 * (m : ℂ))⁻¹ • pauliMatrixOf γ (P' - P) μ) u with hG
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have gordon : ((P μ + P' μ : ℝ) : ℂ) * S = 2 * m * (V - G) := by
    have g := two_mul_diracBar_gamma h hu hu' μ
    rw [hG, diracBar_smul, mul_sub, mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero hm')]
    linear_combination -g
  set d : ℝ × ℝ → ℂ := fun r => regulatedPole m M Λ ε q2 r.1 r.2 with hd
  have hdc : Continuous d := continuous_regulatedPole m M Λ q2 hε
  have hint : ∀ f : ℝ × ℝ → ℂ, Continuous f → IntegrableOn f unitTriangle := fun f hf =>
    hf.continuousOn.integrableOn_compact isCompact_unitTriangle
  -- the term with `q^μ`
  have odd : ∫ r in unitTriangle, (((1 - 2 * r.1 - r.2 : ℝ)) : ℂ)
      * ((((r.2 - 2 : ℝ)) : ℂ) * d r) = 0 := by
    rw [setIntegral_unitTriangle (hint _ (by fun_prop))]
    refine (intervalIntegral.integral_congr fun z _ => ?_).trans intervalIntegral.integral_zero
    have sym : ∀ y : ℝ, d (1 - z - y, z) = d (y, z) := by
      intro y
      have : ∀ M' : ℝ, feynmanMass m M' q2 (1 - z - y) z = feynmanMass m M' q2 y z := by
        intro M'
        simp only [feynmanMass]
        ring
      simp only [hd, regulatedPole, this]
    have := integral_odd_part (L := 1 - z) (fun y => (((z - 2 : ℝ)) : ℂ) * d (y, z))
      (fun y => by rw [sym])
    refine (intervalIntegral.integral_congr fun y _ => ?_).trans this
    have : (1 - 2 * y - z : ℝ) = 1 - z - 2 * y := by ring
    simp only [this]
  set A₁ : ℝ × ℝ → ℂ := fun r =>
    ((((r.1 + r.2) * (1 - r.1) * q2 + (1 - 4 * r.2 + r.2 ^ 2) * m ^ 2 : ℝ)) : ℂ) * d r with hA₁
  set A₂ : ℝ × ℝ → ℂ := fun r => (((2 * m ^ 2 * r.2 * (1 - r.2) : ℝ)) : ℂ) * d r with hA₂
  set A₃ : ℝ × ℝ → ℂ := fun r =>
    (((1 - 2 * r.1 - r.2 : ℝ)) : ℂ) * ((((r.2 - 2 : ℝ)) : ℂ) * d r) with hA₃
  have h1 : IntegrableOn A₁ unitTriangle := hint _ (by fun_prop)
  have h2 : IntegrableOn A₂ unitTriangle := hint _ (by fun_prop)
  have h3 : IntegrableOn A₃ unitTriangle := hint _ (by fun_prop)
  have numerator : ∀ r : ℝ × ℝ,
      vertexAmplitude γ m u' u (P' - P) μ (loopShift P P' r.1 r.2)
          * (((feynmanMass m M q2 r.1 r.2 : ℂ) - ε * I)⁻¹
            - ((feynmanMass m Λ q2 r.1 r.2 : ℂ) - ε * I)⁻¹)
        = -2 * V * A₁ r - 2 * G * A₂ r - 2 * ((m : ℂ) * ((P' μ - P μ : ℝ) : ℂ) * S) * A₃ r := by
    intro r
    have hdr : ((feynmanMass m M q2 r.1 r.2 : ℂ) - ε * I)⁻¹
        - ((feynmanMass m Λ q2 r.1 r.2 : ℂ) - ε * I)⁻¹ = d r := by
      simp only [hd, regulatedPole]
    rw [hdr, vertexAmplitude_loopShift h hu hu', hq2', ← hV, ← hS]
    simp only [hA₁, hA₂, hA₃]
    push_cast at gordon ⊢
    linear_combination (-2 * (m : ℂ) * r.2 * (r.2 - 1) * d r) * gordon
  have value : ∫ r in unitTriangle,
      vertexAmplitude γ m u' u (P' - P) μ (loopShift P P' r.1 r.2)
          * (((feynmanMass m M q2 r.1 r.2 : ℂ) - ε * I)⁻¹
            - ((feynmanMass m Λ q2 r.1 r.2 : ℂ) - ε * I)⁻¹)
        = -2 * V * (∫ r in unitTriangle, A₁ r) - 2 * G * ∫ r in unitTriangle, A₂ r := by
    have i1 : IntegrableOn (fun r => -2 * V * A₁ r) unitTriangle := h1.const_mul _
    have i2 : IntegrableOn (fun r => 2 * G * A₂ r) unitTriangle := h2.const_mul _
    have i3 : IntegrableOn (fun r => 2 * ((m : ℂ) * ((P' μ - P μ : ℝ) : ℂ) * S) * A₃ r)
        unitTriangle := h3.const_mul _
    have i12 : IntegrableOn (fun r => -2 * V * A₁ r - 2 * G * A₂ r) unitTriangle := i1.sub i2
    have zero : ∫ r in unitTriangle, A₃ r = 0 := odd
    simp only [numerator]
    rw [integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, zero, mul_zero, sub_zero]
  have loop : loopIntegral (vertexAmplitude γ m u' u (P' - P) μ) P P' m M Λ ε
      = 2 * I * π ^ 2 * (V * (∫ r in unitTriangle, A₁ r) + G * ∫ r in unitTriangle, A₂ r)
        + π * I * V * ∫ r in unitTriangle,
          radialRemainder (feynmanMass m M q2 r.1 r.2) (feynmanMass m Λ q2 r.1 r.2) ε := by
    have eq := vertexAmplitude_eq_quadraticNumerator h.toIsClifford m u' u (P' - P) μ
    have main := loopIntegral_quadraticNumerator (vertexConstant γ m u' u (P' - P) μ)
      (vertexLinear γ m u' u (P' - P) μ) (vertexQuadratic γ u' u μ) m M Λ p p' hε
    rw [← hP, ← hP', ← eq, sum_metricSign_mul_vertexQuadratic h.toIsClifford, ← hV, hq2',
      value] at main
    rw [main]
    ring
  rw [vertexCorrection, ← hP, ← hP', loop, formFactorOne, formFactorTwo]
  simp only [hA₁, hA₂, hd]
  set X := ∫ r in unitTriangle,
    ((((r.1 + r.2) * (1 - r.1) * q2 + (1 - 4 * r.2 + r.2 ^ 2) * m ^ 2 : ℝ)) : ℂ)
      * regulatedPole m M Λ ε q2 r.1 r.2
  set Y := ∫ r in unitTriangle,
    (((2 * m ^ 2 * r.2 * (1 - r.2) : ℝ)) : ℂ) * regulatedPole m M Λ ε q2 r.1 r.2
  set J := ∫ r in unitTriangle,
    radialRemainder (feynmanMass m M q2 r.1 r.2) (feynmanMass m Λ q2 r.1 r.2) ε
  have key : -(I * (e : ℂ) ^ 2 / (2 * π) ^ 4)
        * (2 * I * π ^ 2 * (V * X + G * Y) + π * I * V * J)
      = -(I * I) * ((e : ℂ) ^ 2 / (2 * π) ^ 4 * (2 * π ^ 2 * (V * X + G * Y) + π * V * J)) := by
    ring
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [key, I_mul_I]
  push_cast
  field_simp
  ring

end PhysicsMath.ParticlePhysics.RadiativeCorrections
