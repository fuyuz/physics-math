module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.CondensedMatter.QuantumHall.LandauGauge
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Moments

/-!
# The Hall current of filled Landau levels

A uniform electric field `F` in the `y` direction is added to the magnetic field. In the gauge
`A = (-By, 0)` the problem is still exactly solvable: the states are `e^{ikx} φₙ(y - y_k)` with the
shifted centre `y_k = -ℓ²k + mF/(qB²)`, and the energies are
`ħω_c (n + 1/2) + ħk F/B - m (F/B)²/2`. In each of these states the mean velocity is the classical
drift `F/B` along `x`, perpendicular to the field `F`, and there is no velocity along `y`. A level
holds one state per flux quantum (see `TorusLevels.lean` for the dimension without an electric
field), so
`ν` filled levels carry the current density `j_x = ν (q²/h) F`.

**Laughlin's argument.** On a cylinder of circumference `L₁` in `x`, a flux `Φ` through the
cylinder adds `Φ/L₁` to `A_x`. This is a shift `k ↦ k - qΦ/(ħL₁)` of the wave number, so one flux
quantum `h/q` moves every orbital of a level to the place of the next one. In total `ν` charges `q`
are transported across the cylinder.

## Signs
With `j_c = σ_cb F_b` the result is `σ_xy = +ν q²/h` for `qB > 0`, so `σ_yx = -ν q²/h`. The
definition `hallConductivity` of `CondensedMatter/ChernInsulators/` is `σ_yx = -(q²/h) C`, so `ν`
filled levels correspond to `C = ν`. That correspondence is not proved: a Landau level has no
crystal momentum here.

## Physical assumptions
Those of `Basic.lean`, with the potential energy `-qFy` of the electric field, independent
particles, and filled levels. That exactly the states with wave numbers `k_j = (2πj + θ)/L₁`,
`j < N`, are occupied, where `N` is the number of flux quanta through `L₁ × L₂`, is the description
of the filling. Edges, disorder and interactions are left out.

## Main results
- `hamiltonianAt_electric_landauState`: the states and energies in crossed fields
- `meanMomentumX_eq`, `meanMomentumY_eq`: **the drift velocity**
- `currentDensity_eq`: **`j = ν (q²/h) F`**
- `classical_motion`, `integral_classical_velocity`: the classical orbit and drift
- `hamiltonianAt_flux`, `guidingCentre_flux_quantum`, `sum_displacement`: **Laughlin's pumping**

## Not covered
The argument that in every stationary state, not only in these, the mean velocity is the drift:
states with different `k` do not mix under translation invariant operators, and at fixed `k` the
energies are not degenerate. A quantization that survives disorder.

## References
- K. v. Klitzing, G. Dorda, M. Pepper, *New method for high-accuracy determination of the
  fine-structure constant based on quantized Hall resistance*, Phys. Rev. Lett. **45**, 494 (1980)
- R. B. Laughlin, *Quantized Hall conductivity in two dimensions*, Phys. Rev. B **23**, 5632 (1981)
-/

@[expose] public section

open Complex MeasureTheory SchwartzMap Finset
open scoped SchwartzMap ContDiff InnerProductSpace ComplexConjugate Real

namespace PhysicsMath.CondensedMatter.QuantumHall

open PhysicsMath.QuantumMechanics.HarmonicOscillator

variable (p : ChargedParticle) (F : ℝ)

/-- The centre `y_k = -ℓ²k + mF/(qB²)` of the orbital with wave number `k` in the electric
field `F`. -/
noncomputable def driftCentre (k : ℝ) : ℝ :=
  guidingCentre p k + p.mass * F / (p.charge * p.field ^ 2)

/-- The profile `φₙ(y - y_k)` of the state in crossed fields. -/
noncomputable def driftProfile (k : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  eigenfunction (landauOscillator p) n (y - driftCentre p F k)

/-- The energy `ħω_c (n + 1/2) + ħk F/B - m (F/B)²/2`. -/
noncomputable def crossedEnergy (k : ℝ) (n : ℕ) : ℝ :=
  p.hbar * p.cyclotronFreq * (n + 1 / 2) + p.hbar * k * (F / p.field)
    - p.mass * (F / p.field) ^ 2 / 2

/-- **The states in crossed electric and magnetic fields**:
`(π²/2m - qFy) e^{ikx} φₙ(y - y_k) = E_{nk} e^{ikx} φₙ(y - y_k)`. -/
theorem hamiltonianAt_electric_landauState (k : ℝ) (n : ℕ) (r : ℝ × ℝ) :
    hamiltonianAt p (linearGauge p 0).toFun (planeWave k (driftProfile p F k n)) r
        - (p.charge * F * r.2 : ℝ) * planeWave k (driftProfile p F k n) r
      = (crossedEnergy p F k n : ℝ) * planeWave k (driftProfile p F k n) r := by
  set φ := eigenfunction (landauOscillator p) n with hφ
  set c := driftCentre p F k with hc
  have hprof : driftProfile p F k n = fun y => φ (y - c) := rfl
  have h1 : Differentiable ℝ fun y => φ (y - c) :=
    φ.differentiable.comp (differentiable_id.sub_const _)
  have h2 : Differentiable ℝ (deriv fun y => φ (y - c)) := by
    have : (deriv fun y => φ (y - c)) = fun y => derivOp φ (y - c) :=
      funext fun y => deriv_comp_sub_const (f := φ) (x := y) _
    rw [this]
    exact (derivOp φ).differentiable.comp (differentiable_id.sub_const _)
  rw [hprof, hamiltonianAt_planeWave p k h1 h2]
  have h := deriv_deriv_eigenfunction_shift p n c r.2
  rw [← hφ] at h
  simp only [planeWave]
  have hm : (p.mass : ℂ) ≠ 0 := ofReal_ne_zero.2 p.mass_pos.ne'
  have hq : (p.charge : ℂ) ≠ 0 := ofReal_ne_zero.2 p.charge_ne_zero
  have hB : (p.field : ℂ) ≠ 0 := ofReal_ne_zero.2 p.field_ne_zero
  have hh : (p.hbar : ℂ) ≠ 0 := ofReal_ne_zero.2 p.hbar_pos.ne'
  have hw : (p.cyclotronFreq : ℂ) = p.charge * p.field / p.mass := by
    rw [ChargedParticle.cyclotronFreq]
    push_cast
    rfl
  have hy : (c : ℂ) = -(p.hbar / (p.charge * p.field) * k)
      + p.mass * F / (p.charge * p.field ^ 2) := by
    rw [hc, driftCentre, guidingCentre, p.magneticLength_sq]
    push_cast
    rfl
  rw [crossedEnergy]
  push_cast at h ⊢
  rw [hw] at h ⊢
  rw [hy] at h
  field_simp at h ⊢
  linear_combination h

/-- The integral `∫ |φₙ|² = 1` of the profile. -/
theorem integral_norm_driftProfile (k : ℝ) (n : ℕ) :
    ∫ y, conj (driftProfile p F k n y) * driftProfile p F k n y = 1 := by
  simp only [driftProfile]
  rw [integral_sub_right_eq_self (μ := volume) (fun u =>
    conj (eigenfunction (landauOscillator p) n u) * eigenfunction (landauOscillator p) n u),
    ← inner_toL2, inner_self_eq_norm_sq_to_K, norm_toL2_eigenfunction]
  simp

/-- The mean distance from the centre vanishes. -/
theorem integral_position_driftProfile (k : ℝ) (n : ℕ) :
    ∫ y, conj (driftProfile p F k n y) * (((y - driftCentre p F k : ℝ) : ℂ)
      * driftProfile p F k n y) = 0 := by
  set φ := eigenfunction (landauOscillator p) n with hφ
  have h : ⟪toL2 φ, toL2 (positionOp φ)⟫_ℂ = 0 := by
    rw [positionOp_eq_ladder (landauOscillator p), map_smul, map_add, inner_smul_right,
      inner_add_right, hφ, inner_loweringOp_eigenfunction, inner_raisingOp_eigenfunction,
      add_zero, mul_zero]
  rw [inner_toL2] at h
  simp only [positionOp_apply] at h
  simp only [driftProfile, ← hφ]
  rw [integral_sub_right_eq_self (μ := volume) (fun u => conj (φ u) * ((u : ℂ) * φ u))]
  exact h

theorem integrable_driftProfile (k : ℝ) (n : ℕ) :
    Integrable (fun y => conj (driftProfile p F k n y) * driftProfile p F k n y)
      ∧ Integrable (fun y => conj (driftProfile p F k n y)
        * (((y - driftCentre p F k : ℝ) : ℂ) * driftProfile p F k n y)) := by
  set φ := eigenfunction (landauOscillator p) n with hφ
  have hb : ∀ g : 𝓢(ℝ, ℂ), Integrable fun u => conj (φ u) * g u := fun g =>
    (bilinLeftCLM ((ContinuousLinearMap.mul ℝ ℂ).comp (conjCLE : ℂ →L[ℝ] ℂ)).flip
      φ.hasTemperateGrowth g).integrable.congr
      (Filter.Eventually.of_forall fun u => rfl)
  refine ⟨(hb φ).comp_sub_right (driftCentre p F k), ?_⟩
  refine ((hb (positionOp φ)).comp_sub_right (driftCentre p F k)).congr
    (Filter.Eventually.of_forall fun y => ?_)
  simp only [positionOp_apply, driftProfile, ← hφ]

/-- **The drift velocity**: `∫ conj ψ π_x ψ dy = m F/B`, for every `x`, wave number and level. -/
theorem meanMomentumX_eq (k : ℝ) (n : ℕ) (x : ℝ) :
    ∫ y, conj (planeWave k (driftProfile p F k n) (x, y))
        * kineticX p (linearGauge p 0).toFun (planeWave k (driftProfile p F k n)) (x, y)
      = (p.mass * (F / p.field) : ℝ) := by
  have hd : Differentiable ℝ (driftProfile p F k n) :=
    (eigenfunction (landauOscillator p) n).differentiable.comp (differentiable_id.sub_const _)
  have hqB : p.hbar * k + p.charge * p.field * driftCentre p F k = p.mass * (F / p.field) := by
    rw [driftCentre, guidingCentre, p.magneticLength_sq]
    have := p.charge_ne_zero
    have := p.field_ne_zero
    field_simp
    ring
  have h : ∀ y, conj (planeWave k (driftProfile p F k n) (x, y))
        * kineticX p (linearGauge p 0).toFun (planeWave k (driftProfile p F k n)) (x, y)
      = (p.charge * p.field : ℝ) * (conj (driftProfile p F k n y)
          * (((y - driftCentre p F k : ℝ) : ℂ) * driftProfile p F k n y))
        + (p.mass * (F / p.field) : ℝ)
          * (conj (driftProfile p F k n y) * driftProfile p F k n y) := by
    intro y
    have hu : conj (exp (I * (k * x : ℝ))) * exp (I * (k * x : ℝ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_I, conj_ofReal, neg_mul,
        neg_add_cancel, Complex.exp_zero]
    have hkin : p.hbar * k + p.charge * p.field * y
        = p.charge * p.field * (y - driftCentre p F k) + p.mass * (F / p.field) := by
      rw [← hqB]
      ring
    rw [kineticX_planeWave p k hd]
    simp only [planeWave, map_mul]
    rw [hkin, ofReal_add, ofReal_mul (p.charge * p.field)]
    linear_combination (conj (driftProfile p F k n y) * driftProfile p F k n y
      * (((p.charge * p.field : ℝ) : ℂ) * ((y - driftCentre p F k : ℝ) : ℂ)
        + ((p.mass * (F / p.field) : ℝ) : ℂ))) * hu
  obtain ⟨h1, h2⟩ := integrable_driftProfile p F k n
  simp only [h]
  rw [integral_add (h2.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul,
    integral_position_driftProfile, integral_norm_driftProfile, mul_zero, zero_add, mul_one]

/-- There is no mean velocity along the electric field: `∫ conj ψ π_y ψ dy = 0`. -/
theorem meanMomentumY_eq (k : ℝ) (n : ℕ) (x : ℝ) :
    ∫ y, conj (planeWave k (driftProfile p F k n) (x, y))
        * kineticY p (linearGauge p 0).toFun (planeWave k (driftProfile p F k n)) (x, y)
      = 0 := by
  set φ := eigenfunction (landauOscillator p) n with hφ
  have hd : Differentiable ℝ (driftProfile p F k n) :=
    φ.differentiable.comp (differentiable_id.sub_const _)
  have h : ⟪toL2 φ, toL2 (momentumOp (landauOscillator p) φ)⟫_ℂ = 0 := by
    rw [momentumOp_eq_ladder, map_smul, map_sub, inner_smul_right, inner_sub_right, hφ,
      inner_loweringOp_eigenfunction, inner_raisingOp_eigenfunction, sub_zero, mul_zero]
  rw [inner_toL2] at h
  have hpt : ∀ y, conj (planeWave k (driftProfile p F k n) (x, y))
        * kineticY p (linearGauge p 0).toFun (planeWave k (driftProfile p F k n)) (x, y)
      = conj (φ (y - driftCentre p F k))
        * momentumOp (landauOscillator p) φ (y - driftCentre p F k) := by
    intro y
    have hu : conj (exp (I * (k * x : ℝ))) * exp (I * (k * x : ℝ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_I, conj_ofReal, neg_mul,
        neg_add_cancel, Complex.exp_zero]
    have hder : deriv (driftProfile p F k n) y = deriv φ (y - driftCentre p F k) :=
      deriv_comp_sub_const (f := φ) (x := y) _
    have hmom : momentumOp (landauOscillator p) φ (y - driftCentre p F k)
        = -(I * p.hbar) * deriv φ (y - driftCentre p F k) := rfl
    rw [kineticY_planeWave p k hd, hmom]
    simp only [planeWave, map_mul, hder, driftProfile, ← hφ]
    linear_combination (conj (φ (y - driftCentre p F k))
      * (-(I * p.hbar) * deriv φ (y - driftCentre p F k))) * hu
  simp only [hpt]
  rw [integral_sub_right_eq_self (μ := volume) (fun u =>
    conj (φ u) * momentumOp (landauOscillator p) φ u)]
  exact h

/-! ### The current of filled levels -/

/-- The mean velocity along `x` of the state with wave number `k` in the level `n`. -/
noncomputable def meanVelocityX (k : ℝ) (n : ℕ) : ℝ :=
  (∫ y, conj (planeWave k (driftProfile p F k n) (0, y))
    * kineticX p (linearGauge p 0).toFun (planeWave k (driftProfile p F k n)) (0, y)).re
    / p.mass

/-- In every state the mean velocity is the **classical drift** `F/B`. -/
theorem meanVelocityX_eq (k : ℝ) (n : ℕ) : meanVelocityX p F k n = F / p.field := by
  rw [meanVelocityX, meanMomentumX_eq, ofReal_re, mul_div_cancel_left₀ _ p.mass_pos.ne']

/-- The current density `j_x` of `ν` filled levels on an area `L₁ × L₂`, each with the `N` wave
numbers `k_j = (2πj + θ)/L₁`: the charge times the sum of the mean velocities, over the area. -/
noncomputable def currentDensity (ν N : ℕ) (L₁ L₂ θ : ℝ) : ℝ :=
  p.charge / (L₁ * L₂)
    * ∑ n ∈ range ν, ∑ j ∈ range N, meanVelocityX p F ((2 * π * j + θ) / L₁) n

/-- **The integer quantum Hall effect for free particles**: if `N` is the number of flux quanta,
`qB L₁ L₂ = N h`, then `ν` filled levels carry the current density `ν (q²/h) F`. -/
theorem currentDensity_eq (ν N : ℕ) {L₁ L₂ : ℝ} (θ : ℝ) (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0)
    (hN : p.charge * p.field * (L₁ * L₂) = 2 * π * p.hbar * N) :
    currentDensity p F ν N L₁ L₂ θ = ν * (p.charge ^ 2 / (2 * π * p.hbar)) * F := by
  have hB := p.field_ne_zero
  have hh := p.hbar_pos.ne'
  have hπ := Real.pi_ne_zero
  simp only [currentDensity, meanVelocityX_eq, sum_const, card_range, nsmul_eq_mul]
  field_simp
  linear_combination (-(p.charge * ν * F)) * hN

/-! ### The classical motion -/

/-- **The classical orbit**: the solutions of `m v' = q (F e_y + v × B e_z)` are a rotation with
the cyclotron frequency around the drift velocity `F/B` along `x`. -/
theorem classical_motion {vx vy : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt vx (p.cyclotronFreq * vy t) t)
    (hy : ∀ t, HasDerivAt vy (p.charge * F / p.mass - p.cyclotronFreq * vx t) t) (t : ℝ) :
    vx t = F / p.field + (vx 0 - F / p.field) * Real.cos (p.cyclotronFreq * t)
        + vy 0 * Real.sin (p.cyclotronFreq * t)
      ∧ vy t = vy 0 * Real.cos (p.cyclotronFreq * t)
        - (vx 0 - F / p.field) * Real.sin (p.cyclotronFreq * t) := by
  set w := p.cyclotronFreq with hw
  have hF : p.charge * F / p.mass = w * (F / p.field) := by
    have := p.field_ne_zero
    rw [hw, ChargedParticle.cyclotronFreq]
    field_simp
  have hu : ∀ t, HasDerivAt (fun t => vx t - F / p.field) (w * vy t) t := fun t =>
    (hx t).sub_const _
  have hv : ∀ t, HasDerivAt vy (-w * (vx t - F / p.field)) t := fun t =>
    (hy t).congr_deriv (by rw [hF]; ring)
  have hc : ∀ t, HasDerivAt (fun t => Real.cos (w * t)) (-Real.sin (w * t) * w) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul w).cos
  have hs : ∀ t, HasDerivAt (fun t => Real.sin (w * t)) (Real.cos (w * t) * w) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul w).sin
  have h1 : ∀ t, HasDerivAt (fun t => (vx t - F / p.field) * Real.cos (w * t)
      - vy t * Real.sin (w * t)) 0 t := fun t =>
    (((hu t).mul (hc t)).sub ((hv t).mul (hs t))).congr_deriv (by ring)
  have h2 : ∀ t, HasDerivAt (fun t => (vx t - F / p.field) * Real.sin (w * t)
      + vy t * Real.cos (w * t)) 0 t := fun t =>
    (((hu t).mul (hs t)).add ((hv t).mul (hc t))).congr_deriv (by ring)
  have k1 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) t 0
  have k2 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt)
    (fun t => (h2 t).deriv) t 0
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero, zero_add] at k1 k2
  have hsq := Real.sin_sq_add_cos_sq (w * t)
  constructor
  · linear_combination Real.cos (w * t) * k1 + Real.sin (w * t) * k2
      - (vx t - F / p.field) * hsq
  · linear_combination Real.cos (w * t) * k2 - Real.sin (w * t) * k1 - vy t * hsq

/-- Over one period the mean of the classical velocity is the drift: `F/B` along `x`. -/
theorem integral_classical_velocity {vx vy : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt vx (p.cyclotronFreq * vy t) t)
    (hy : ∀ t, HasDerivAt vy (p.charge * F / p.mass - p.cyclotronFreq * vx t) t) :
    ∫ t in (0 : ℝ)..2 * π / p.cyclotronFreq, vx t = F / p.field * (2 * π / p.cyclotronFreq) := by
  have hw := p.cyclotronFreq_pos.ne'
  have hsol : vx = fun t => F / p.field + (vx 0 - F / p.field) * Real.cos (p.cyclotronFreq * t)
      + vy 0 * Real.sin (p.cyclotronFreq * t) :=
    funext fun t => (classical_motion p F hx hy t).1
  have hc : (∫ t in (0 : ℝ)..2 * π / p.cyclotronFreq, Real.cos (p.cyclotronFreq * t)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hw, mul_zero,
      mul_div_cancel₀ _ hw, integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self, smul_zero]
  have hs : (∫ t in (0 : ℝ)..2 * π / p.cyclotronFreq, Real.sin (p.cyclotronFreq * t)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (f := Real.sin) hw, mul_zero,
      mul_div_cancel₀ _ hw, integral_sin, Real.cos_two_pi, Real.cos_zero, sub_self, smul_zero]
  conv_lhs => rw [hsol]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hc, hs]
  · simp [mul_comm]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-! ### Laughlin's argument -/

/-- **A flux through the cylinder shifts the wave number**: adding `Φ/L₁` to `A_x` has on the
states of wave number `k` the effect of `k ↦ k - qΦ/(ħL₁)`. -/
theorem hamiltonianAt_flux (Φ L₁ k : ℝ) {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (hφ' : Differentiable ℝ (deriv φ)) :
    hamiltonianAt p (fun r => (-(p.field * r.2) + Φ / L₁, 0)) (planeWave k φ)
      = hamiltonianAt p (linearGauge p 0).toFun
          (planeWave (k - p.charge * Φ / (p.hbar * L₁)) φ) * fun r =>
        exp (I * (p.charge * Φ / (p.hbar * L₁) * r.1 : ℝ)) := by
  set d := p.charge * Φ / (p.hbar * L₁) with hd
  set e : ℝ × ℝ → ℂ := fun r => exp (I * (d * r.1 : ℝ)) with he
  have hsplit : ∀ χ : ℝ → ℂ, planeWave k χ = fun r => e r * planeWave (k - d) χ r := by
    intro χ
    funext r
    rw [he, planeWave, planeWave, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hh : (p.hbar : ℂ) ≠ 0 := ofReal_ne_zero.2 p.hbar_pos.ne'
  have hL : (d : ℂ) * p.hbar = p.charge * (Φ / L₁ : ℝ) := by
    rw [hd]
    push_cast
    field_simp
  have key : ∀ χ : ℝ → ℂ, Differentiable ℝ χ →
      kineticX p (fun r => (-(p.field * r.2) + Φ / L₁, 0)) (planeWave k χ)
        = planeWave k (fun y => (p.hbar * (k - d) + p.charge * p.field * y : ℝ) * χ y)
      ∧ kineticY p (fun r => (-(p.field * r.2) + Φ / L₁, 0)) (planeWave k χ)
        = planeWave k (fun y => -(I * p.hbar) * deriv χ y) := by
    intro χ hχ
    constructor
    · funext r
      have h0 := congrFun (kineticX_planeWave p k hχ) r
      simp only [kineticX, linearGauge_apply] at h0 ⊢
      simp only [planeWave] at h0 ⊢
      push_cast at h0 ⊢
      push_cast at hL
      linear_combination h0 + exp (I * (k * r.1)) * χ r.2 * hL
    · funext r
      have h0 := congrFun (kineticY_planeWave p k hχ) r
      simp only [kineticY, linearGauge_apply] at h0 ⊢
      rw [← h0]
      simp
  have h1 : ∀ c : ℝ, Differentiable ℝ fun y : ℝ =>
      ((p.hbar * c + p.charge * p.field * y : ℝ) : ℂ) * φ y := fun c =>
    (ofRealCLM.differentiable.comp
      ((differentiable_const _).add (differentiable_id.const_mul _))).mul hφ
  have h2 : Differentiable ℝ fun y => -(I * p.hbar) * deriv φ y := hφ'.const_mul _
  funext r
  rw [Pi.mul_apply, hamiltonianAt, (key φ hφ).1, (key φ hφ).2, (key _ (h1 _)).1,
    (key _ h2).2, hamiltonianAt, kineticX_planeWave p _ hφ, kineticY_planeWave p _ hφ,
    kineticX_planeWave p _ (h1 _), kineticY_planeWave p _ h2]
  rw [hsplit, hsplit]
  simp only [he]
  ring

/-- **One flux quantum** `h/q` moves the orbital `j` to the place of the orbital `j - 1`. -/
theorem guidingCentre_flux_quantum {L₁ : ℝ} (h₁ : L₁ ≠ 0) (j θ : ℝ) :
    driftCentre p F ((2 * π * j + θ) / L₁ - p.charge * (2 * π * p.hbar / p.charge)
        / (p.hbar * L₁))
      = driftCentre p F ((2 * π * (j - 1) + θ) / L₁) := by
  have := p.charge_ne_zero
  have := p.hbar_pos.ne'
  congr 1
  field_simp
  ring

/-- **The transported charge**: with `N` flux quanta through `L₁ × L₂` and `ν` filled levels, the
displacements of all orbitals in one flux quantum add up to `ν L₂`: as much as if `ν` particles
had crossed the whole cylinder. -/
theorem sum_displacement (ν N : ℕ) {L₁ L₂ : ℝ} (θ : ℝ) (h₁ : L₁ ≠ 0)
    (hN : p.charge * p.field * (L₁ * L₂) = 2 * π * p.hbar * N) :
    ∑ _n ∈ range ν, ∑ j ∈ range N,
      (driftCentre p F ((2 * π * ((j : ℝ) - 1) + θ) / L₁)
        - driftCentre p F ((2 * π * j + θ) / L₁)) = ν * L₂ := by
  have hq := p.charge_ne_zero
  have hB := p.field_ne_zero
  have hstep : ∀ j : ℕ, driftCentre p F ((2 * π * ((j : ℝ) - 1) + θ) / L₁)
      - driftCentre p F ((2 * π * j + θ) / L₁) = 2 * π * p.hbar / (p.charge * p.field * L₁) := by
    intro j
    rw [driftCentre, driftCentre, guidingCentre, guidingCentre, p.magneticLength_sq]
    field_simp
    ring
  simp only [hstep, sum_const, card_range, nsmul_eq_mul]
  field_simp
  linear_combination (-(ν : ℝ)) * hN

end PhysicsMath.CondensedMatter.QuantumHall
