module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.CondensedMatter.ChargePumps.Current
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.Bands

/-!
# The charge transported at one crystal momentum

For a group of levels that is separated from the rest of the spectrum, and a solution of the von
Neumann equation that stays close to its projection `P`, the time integral of the current at one
momentum is the displacement along the path, `(T/2πħ) ∫ tr (P ∂_k K) dλ`, plus the flux
`-i ∫ tr (P [∂_k P, ∂_λ P]) dλ`, up to an error given by the distance of the state from `P`.

## Physical assumptions
The von Neumann equation, `LinearResponse.IsVonNeumannEvolution`.

## Main results
- `norm_charge_momentum_sub_le`: the estimate at one momentum

## References
- D. J. Thouless, *Quantization of particle transport*, Phys. Rev. B **27**, 6083 (1983)
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real Topology

namespace PhysicsMath.CondensedMatter.ChargePumps

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.AdiabaticTheorem PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : ℝ × ℝ → Observable H} {P : ℝ × ℝ → H →L[ℂ] H}

/-! ### The estimate at one momentum -/

section OneMomentum

variable [FiniteDimensional ℂ H]

/-- The error `Δ = R - P` of a projection `R` has a block diagonal part that is quadratic in `Δ`. -/
private theorem norm_trace_sub_mul_le {R Q D : H →L[ℂ] H} (hR : R * R = R)
    (hQ : IsStarProjection Q) :
    ‖tr ((R - Q) * (Q * D * Q + (1 - Q) * D * (1 - Q)))‖
      ≤ 2 * ‖traceCLM (H := H)‖ * ‖R - Q‖ ^ 2 * ‖D‖ := by
  set Δ := R - Q with hΔ
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  have hRQ : R = Q + Δ := by rw [hΔ, add_sub_cancel]
  have h0 : Δ = Q * Δ + Δ * Q + Δ * Δ := by
    have h1 := hR
    rw [hRQ, add_mul, mul_add, mul_add, hQQ] at h1
    have h2 : Q + Δ = Q + (Q * Δ + Δ * Q + Δ * Δ) := by
      rw [← h1]
      abel
    exact add_left_cancel h2
  have h1 : Q * Δ * Q = -(Q * (Δ * Δ) * Q) := by
    have h2 : Q * Δ * Q = Q * Δ * Q + (Q * Δ * Q + Q * (Δ * Δ) * Q) := by
      conv_lhs => arg 1; arg 2; rw [h0]
      simp only [mul_add, add_mul, mul_assoc, hQQ]
      rw [← mul_assoc Q Q, hQQ, add_assoc]
    exact eq_neg_of_add_eq_zero_left (left_eq_add.1 h2)
  have h3 : (1 - Q) * Δ * (1 - Q) = (1 - Q) * (Δ * Δ) * (1 - Q) := by
    have e1 : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hQQ, sub_self]
    have e2 : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hQQ, sub_self]
    conv_lhs => rw [h0]
    simp only [mul_add, add_mul, mul_assoc, e2, mul_zero, add_zero]
    rw [← mul_assoc (1 - Q) Q, e1, zero_mul, zero_add]
  have hcyc : ∀ A : H →L[ℂ] H, ∀ E : H →L[ℂ] H, tr (A * (E * D * E)) = tr (E * A * E * D) := by
    intro A E
    rw [show A * (E * D * E) = (A * E * D) * E by simp only [mul_assoc], tr_mul_comm]
    simp only [mul_assoc]
  have hsplit : tr (Δ * (Q * D * Q + (1 - Q) * D * (1 - Q)))
      = tr (Q * Δ * Q * D) + tr ((1 - Q) * Δ * (1 - Q) * D) := by
    rw [mul_add, ← traceCLM_apply, map_add, traceCLM_apply, traceCLM_apply, hcyc, hcyc]
  have hbound : ∀ E : H →L[ℂ] H, ‖E‖ ≤ 1 →
      ‖tr (E * (Δ * Δ) * E * D)‖ ≤ ‖traceCLM (H := H)‖ * ‖Δ‖ ^ 2 * ‖D‖ := by
    intro E hE
    have h4 : ‖E * (Δ * Δ) * E‖ ≤ ‖Δ‖ ^ 2 := by
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hE).trans ?_)
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hE).trans ?_)
      rw [sq]
      exact norm_mul_le _ _
    rw [← traceCLM_apply]
    refine ((traceCLM (H := H)).le_opNorm _).trans ?_
    rw [mul_assoc (‖traceCLM (H := H)‖)]
    refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg (traceCLM (H := H)))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
  have hneg : tr (-(Q * (Δ * Δ) * Q) * D) = -tr (Q * (Δ * Δ) * Q * D) := by
    rw [neg_mul, ← traceCLM_apply, map_neg, traceCLM_apply]
  rw [hsplit, h1, h3, hneg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  refine (add_le_add (hbound Q hQ.norm_le) (hbound _ hQ.one_sub.norm_le)).trans (le_of_eq ?_)
  ring

/-- The interband part `X = [P, ∂_k P]`. -/
noncomputable def interband (P : ℝ × ℝ → H →L[ℂ] H) (q : ℝ × ℝ) : H →L[ℂ] H :=
  P q * fderiv ℝ P q (1, 0) - fderiv ℝ P q (1, 0) * P q

variable (h : IsSeparatedBands K P)
include h

omit [FiniteDimensional ℂ H] in
theorem contDiff_interband : ContDiff ℝ 1 (interband P) :=
  ((h.contDiff_P.of_le one_le_two).mul (h.contDiff_deriv_P (1, 0))).sub
    ((h.contDiff_deriv_P (1, 0)).mul (h.contDiff_P.of_le one_le_two))

private theorem tr_mul_interband (q : ℝ × ℝ) : tr (P q * interband P q) = 0 := by
  have hPP : P q * P q = P q := (h.proj q).isIdempotentElem.eq
  rw [interband, mul_sub, ← mul_assoc, hPP, ← traceCLM_apply, map_sub, traceCLM_apply,
    traceCLM_apply, sub_eq_zero, ← mul_assoc, tr_mul_comm (P q * fderiv ℝ P q (1, 0)),
    ← mul_assoc, hPP]

theorem tr_mul_deriv_interband (q : ℝ × ℝ) :
    tr (P q * fderiv ℝ (interband P) q (0, 1)) = -operatorCurvature P q := by
  have hPP : P q * P q = P q := (h.proj q).isIdempotentElem.eq
  set P1 := fderiv ℝ P q (1, 0) with hP1
  set P2 := fderiv ℝ P q (0, 1) with hP2
  set P12 := fderiv ℝ (fun x => fderiv ℝ P x (1, 0)) q (0, 1) with hP12
  have hX : fderiv ℝ (interband P) q (0, 1)
      = P2 * P1 + P q * P12 - (P12 * P q + P1 * P2) := by
    have dX := (contDiff_interband h).differentiable one_ne_zero q
    have dP := h.differentiable_P q
    have d1 := (h.contDiff_deriv_P (1, 0)).differentiable one_ne_zero q
    have l0 : HasDerivAt _ _ _ := dP.hasFDerivAt.hasLineDerivAt (0, 1)
    have l1 : HasDerivAt _ _ _ := d1.hasFDerivAt.hasLineDerivAt (0, 1)
    refine HasDerivAt.unique (dX.hasFDerivAt.hasLineDerivAt (0, 1))
      (((l0.mul l1).sub (l1.mul l0)).congr_deriv ?_)
    simp only [zero_smul, add_zero, ← hP1, ← hP2, ← hP12]
  have h1 : tr (P q * (P12 * P q)) = tr (P q * P12) := by
    rw [← mul_assoc, tr_mul_comm, ← mul_assoc, hPP]
  have h2 : tr (P q * (P q * P12)) = tr (P q * P12) := by rw [← mul_assoc, hPP]
  rw [hX, operatorCurvature, ← hP1, ← hP2]
  simp only [← traceCLM_apply, mul_sub, mul_add, map_sub, map_add]
  simp only [traceCLM_apply, h1, h2]
  ring

omit [FiniteDimensional ℂ H] in
private theorem tr_mul_block (q : ℝ × ℝ) (D : H →L[ℂ] H) :
    tr (P q * (P q * D * P q + (1 - P q) * D * (1 - P q))) = tr (P q * D) := by
  have hPP : P q * P q = P q := (h.proj q).isIdempotentElem.eq
  have h1 : P q * (1 - P q) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  have h2 : P q * ((1 - P q) * D * (1 - P q)) = 0 := by
    rw [← mul_assoc, ← mul_assoc, h1, zero_mul, zero_mul]
  rw [mul_add, h2, add_zero, mul_assoc (P q), ← mul_assoc (P q) (P q), hPP, ← mul_assoc,
    tr_mul_comm, ← mul_assoc, hPP]

/-- `tr (P ∂_k K) = ∂_k tr (P K)`. -/
theorem tr_mul_deriv_K (q : ℝ × ℝ) :
    HasDerivAt (fun x : ℝ => tr (P (x, q.2) * (K (x, q.2) : H →L[ℂ] H)))
      (tr (P q * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) q (1, 0))) q.1 := by
  have hPP : P q * P q = P q := (h.proj q).isIdempotentElem.eq
  set P1 := fderiv ℝ P q (1, 0) with hP1
  set K1 := fderiv ℝ (fun q => (K q : H →L[ℂ] H)) q (1, 0) with hK1
  have hl : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have dP : HasDerivAt (fun x : ℝ => P (x, q.2)) P1 q.1 :=
    (h.differentiable_P q).hasFDerivAt.comp_hasDerivAt q.1 hl
  have dK : HasDerivAt (fun x : ℝ => (K (x, q.2) : H →L[ℂ] H)) K1 q.1 := by
    have := (h.differentiable_K q).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, q.2)) q.1 this hl
  have d := (traceCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt q.1 (dP.mul dK)
  refine d.congr_deriv ?_
  -- `tr (∂P K) = 0` since `∂P` is block off-diagonal and `K` commutes with `P`
  have h0 : tr (P1 * (K q : H →L[ℂ] H)) = 0 := by
    have hz := mul_deriv_mul_eq_zero (h.proj q).isIdempotentElem (h.deriv_P_eq (1, 0) q)
    rw [← hP1] at hz
    have e1 : tr (P1 * P q * (K q : H →L[ℂ] H)) = 0 := by
      have e : P1 * P q * (K q : H →L[ℂ] H) = P1 * (K q : H →L[ℂ] H) * P q * P q := by
        rw [mul_assoc P1, ← (h.comm q).eq, ← mul_assoc P1, mul_assoc _ (P q), hPP, mul_assoc P1,
          (h.comm q).eq, ← mul_assoc]
      have e' : P q * (P1 * (K q : H →L[ℂ] H) * P q) = 0 := by
        rw [mul_assoc P1, (h.comm q).eq, ← mul_assoc P1, ← mul_assoc, ← mul_assoc, hz, zero_mul]
      rw [e, tr_mul_comm, e', ← traceCLM_apply, map_zero]
    have e2 : tr (P q * P1 * (K q : H →L[ℂ] H)) = 0 := by
      have e : P q * (P q * P1 * (K q : H →L[ℂ] H)) = P q * P1 * (K q : H →L[ℂ] H) := by
        rw [← mul_assoc, ← mul_assoc, hPP]
      have e' : P q * P1 * (K q : H →L[ℂ] H) * P q = 0 := by
        rw [mul_assoc, (h.comm q).eq, ← mul_assoc, hz, zero_mul]
      rw [← e, tr_mul_comm, e', ← traceCLM_apply, map_zero]
    conv_lhs => rw [show P1 = P1 * P q + P q * P1 from h.deriv_P_eq (1, 0) q]
    rw [add_mul, ← traceCLM_apply, map_add, traceCLM_apply, traceCLM_apply, e1, e2, add_zero]
  change traceCLM (P1 * (K q : H →L[ℂ] H) + P q * K1) = _
  rw [map_add, traceCLM_apply, traceCLM_apply, h0, zero_add]

/-- The derivative of the expectation value of the interband operator along the path, the state
taken at the time `y T/2π` at which the parameter is `y`. -/
private theorem hasDerivAt_tr_mul_interband {ħ T k : ℝ} (hT : 0 < T) {R : ℝ → H →L[ℂ] H}
    (hR : IsVonNeumannEvolution ħ (pumpHamiltonian K T k) R) (y : ℝ) :
    HasDerivAt (fun y => tr (R (y * T / (2 * π)) * interband P (k, y)))
      ((T / (2 * π * ħ) : ℝ) * (Complex.I * tr (R (y * T / (2 * π))
          * ((K (k, y) : H →L[ℂ] H) * interband P (k, y)
            - interband P (k, y) * (K (k, y) : H →L[ℂ] H))))
        + tr (R (y * T / (2 * π)) * fderiv ℝ (interband P) (k, y) (0, 1))) y := by
  have hTne := hT.ne'
  have hτd : HasDerivAt (fun y : ℝ => y * T / (2 * π)) (T / (2 * π)) y := by
    simpa using ((hasDerivAt_id y).mul_const T).div_const (2 * π)
  have hXd : HasDerivAt (fun y => interband P (k, y))
      (fderiv ℝ (interband P) (k, y) (0, 1)) y :=
    ((contDiff_interband h).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
      (f := fun y : ℝ => (k, y)) _ ((hasDerivAt_const y k).prodMk (hasDerivAt_id _))
  have hd := ((traceCLM (H := H)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y
    (((hR.hasDerivAt _).scomp y hτd).mul hXd)
  refine hd.congr_deriv ?_
  set G := generator ħ (pumpHamiltonian K T k) (y * T / (2 * π)) with hG
  set r := R (y * T / (2 * π))
  set x := interband P (k, y)
  set x' := fderiv ℝ (interband P) (k, y) (0, 1)
  set k0 := (K (k, y) : H →L[ℂ] H)
  have hGK : G = (-(Complex.I / ħ)) • k0 := by
    have hback : 2 * π * (y * T / (2 * π) / T) = y := by field_simp
    rw [hG, generator, pumpHamiltonian, slowHamiltonian, hback]
  -- cyclicity of the trace moves the generator from the state to the observable
  have e : tr ((G * r - r * G) * x) = Complex.I / ħ * tr (r * (k0 * x - x * k0)) := by
    have hcyc : tr (G * r * x) = tr (r * (x * G)) := by rw [mul_assoc, tr_mul_comm, mul_assoc]
    have e3 : x * G - G * x = (Complex.I / ħ) • (k0 * x - x * k0) := by
      rw [hGK, mul_smul_comm, smul_mul_assoc, ← smul_sub, neg_smul, ← smul_neg, neg_sub]
    rw [sub_mul, mul_assoc r G, ← traceCLM_apply, map_sub, traceCLM_apply, traceCLM_apply, hcyc,
      ← traceCLM_apply (r * (x * G)), ← traceCLM_apply (r * (G * x)), ← map_sub, ← mul_sub, e3,
      mul_smul_comm, map_smul, smul_eq_mul, traceCLM_apply]
  change traceCLM (((T / (2 * π) : ℝ) • (G * r - r * G)) * x + r * x') = _
  rw [smul_mul_assoc, ← Complex.coe_smul (T / (2 * π)), map_add, map_smul, traceCLM_apply,
    traceCLM_apply, e, smul_eq_mul]
  push_cast
  ring

/-- **The velocity in a state `ρ`**: its adiabatic value `tr (P ∂_k K)`, the block diagonal part
of `∂_k K` weighted with the deviation `ρ - P`, and the term `tr (ρ [K, X])`, which is the rate of
change of `tr (ρ X)` that comes from the Hamiltonian. -/
private theorem tr_mul_velocity (q : ℝ × ℝ) (ρ : H →L[ℂ] H) :
    tr (ρ * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) q (1, 0))
      = tr (P q * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) q (1, 0))
        + tr ((ρ - P q) * (P q * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) q (1, 0) * P q
          + (1 - P q) * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) q (1, 0) * (1 - P q)))
        + tr (ρ * ((K q : H →L[ℂ] H) * interband P q - interband P q * (K q : H →L[ℂ] H))) := by
  set K1 := fderiv ℝ (fun q => (K q : H →L[ℂ] H)) q (1, 0) with hK1
  set D := P q * K1 * P q + (1 - P q) * K1 * (1 - P q) with hD
  have hsplit : K1 = D + ((K q : H →L[ℂ] H) * interband P q
      - interband P q * (K q : H →L[ℂ] H)) := by
    have e := commutator_commutator_deriv (h.proj q).isIdempotentElem (h.comm q)
      (h.deriv_comm (1, 0) q)
    rw [hD, hK1, interband, e, add_sub_cancel]
  have hPD : tr (P q * D) = tr (P q * K1) := tr_mul_block h q K1
  have htradd : ∀ A B C : H →L[ℂ] H, tr ((A + B) * C) = tr (A * C) + tr (B * C) := fun A B C => by
    rw [add_mul]
    exact map_add (traceCLM (H := H)) _ _
  rw [← hPD, ← htradd, add_sub_cancel]
  conv_lhs => rw [hsplit, mul_add]
  exact map_add (traceCLM (H := H)) _ _

omit [CompleteSpace H] [FiniteDimensional ℂ H] h in
/-- The time integral up to `l T/2π` of a function of the time `t` and the parameter `2πt/T` as an
integral over the parameter. -/
private theorem integral_time_eq_integral_parameter {T : ℝ} (hT : T ≠ 0) (l : ℝ)
    (f : ℝ → ℝ → ℂ) :
    ∫ t in (0 : ℝ)..l * T / (2 * π), f t (2 * π * t / T)
      = (T / (2 * π) : ℝ) * ∫ y in (0 : ℝ)..l, f (y * T / (2 * π)) y := by
  have hback : ∀ y : ℝ, 2 * π * (y * (T / (2 * π))) / T = y := fun y => by field_simp
  have e := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := l)
    (fun t => f t (2 * π * t / T)) (T / (2 * π))
  simp only [hback, zero_mul] at e
  simp only [mul_div_assoc'] at e
  rw [← e, Complex.real_smul]

/-- The charge of one momentum minus its adiabatic value, in terms of the deviation
`Δ = ρ - P` of the state from the followed band. -/
private theorem charge_momentum_sub_eq {ħ T k : ℝ} (hT : 0 < T) {R : ℝ → H →L[ℂ] H}
    (hR : IsVonNeumannEvolution ħ (pumpHamiltonian K T k) R) (hR0 : R 0 = P (k, 0)) (l : ℝ) :
    (ħ : ℂ)⁻¹ * (∫ t in (0 : ℝ)..l * T / (2 * π),
          tr (R t * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * t / T) (1, 0)))
        - ((T / (2 * π * ħ) : ℝ) * (∫ y in (0 : ℝ)..l,
              tr (P (k, y) * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0)))
            - Complex.I * ∫ y in (0 : ℝ)..l, operatorCurvature P (k, y))
      = (T / (2 * π * ħ) : ℝ) * (∫ y in (0 : ℝ)..l,
            tr ((R (y * T / (2 * π)) - P (k, y))
              * (P (k, y) * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0) * P (k, y)
                + (1 - P (k, y)) * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0)
                  * (1 - P (k, y)))))
        + (-(Complex.I * tr ((R (l * T / (2 * π)) - P (k, l)) * interband P (k, l)))
          + Complex.I * ∫ y in (0 : ℝ)..l, tr ((R (y * T / (2 * π)) - P (k, y))
              * fderiv ℝ (interband P) (k, y) (0, 1))) := by
  have hTne := hT.ne'
  -- the operators along the path
  set K1 : ℝ → H →L[ℂ] H := fun y => fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0) with hK1
  set X : ℝ → H →L[ℂ] H := fun y => interband P (k, y) with hX
  set X' : ℝ → H →L[ℂ] H := fun y => fderiv ℝ (interband P) (k, y) (0, 1) with hX'
  set D : ℝ → H →L[ℂ] H := fun y =>
    P (k, y) * K1 y * P (k, y) + (1 - P (k, y)) * K1 y * (1 - P (k, y)) with hD
  set Δ : ℝ → H →L[ℂ] H := fun y => R (y * T / (2 * π)) - P (k, y) with hΔ
  have hline : Continuous fun y : ℝ => (k, y) := continuous_const.prodMk continuous_id
  have hPc : Continuous fun y => P (k, y) := h.contDiff_P.continuous.comp hline
  have hKc : Continuous fun y => (K (k, y) : H →L[ℂ] H) := h.contDiff_K.continuous.comp hline
  have hK1c : Continuous K1 :=
    ((h.contDiff_K.continuous_fderiv two_ne_zero).comp hline).clm_apply continuous_const
  have hXc : Continuous X := (contDiff_interband h).continuous.comp hline
  have hX'c : Continuous X' :=
    (((contDiff_interband h).continuous_fderiv one_ne_zero).comp hline).clm_apply continuous_const
  have hDc : Continuous D :=
    ((hPc.mul hK1c).mul hPc).add
      (((continuous_const.sub hPc).mul hK1c).mul (continuous_const.sub hPc))
  have hRc : Continuous fun y : ℝ => R (y * T / (2 * π)) :=
    (continuous_iff_continuousAt.2 fun t => (hR.hasDerivAt t).continuousAt).comp
      (by fun_prop : Continuous fun y : ℝ => y * T / (2 * π))
  have hΔc : Continuous Δ := hRc.sub hPc
  have htrc : ∀ {A B : ℝ → H →L[ℂ] H}, Continuous A → Continuous B →
      Continuous fun t => tr (A t * B t) := fun hA hB =>
    (traceCLM (H := H)).continuous.comp (hA.mul hB)
  have htradd : ∀ A B C : H →L[ℂ] H, tr ((A + B) * C) = tr (A * C) + tr (B * C) := fun A B C => by
    rw [add_mul]
    exact map_add (traceCLM (H := H)) _ _
  have hRP : ∀ y, R (y * T / (2 * π)) = P (k, y) + Δ y := fun y => by rw [hΔ, add_sub_cancel]
  -- the derivative of `tr (ρ X)` and its values at the ends
  set Y : ℝ → ℂ := fun y => tr (R (y * T / (2 * π)) * X y) with hY
  set Y' : ℝ → ℂ := fun y => (T / (2 * π * ħ) : ℝ) * (Complex.I * tr (R (y * T / (2 * π))
      * ((K (k, y) : H →L[ℂ] H) * X y - X y * (K (k, y) : H →L[ℂ] H))))
    + tr (R (y * T / (2 * π)) * X' y) with hY'
  have hY'c : Continuous Y' :=
    (continuous_const.mul (continuous_const.mul
      (htrc hRc ((hKc.mul hXc).sub (hXc.mul hKc))))).add (htrc hRc hX'c)
  have hFTC : ∫ y in (0 : ℝ)..l, Y' y = Y l - Y 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_tr_mul_interband h hT hR y) (hY'c.intervalIntegrable _ _)
  have hY0 : Y 0 = 0 := by
    simp only [hY, hX, zero_mul, zero_div, hR0]
    exact tr_mul_interband h (k, 0)
  have hYl : Y l = tr (Δ l * X l) := by
    have e0 : tr (P (k, l) * X l) = 0 := tr_mul_interband h (k, l)
    simp only [hY]
    rw [hRP, htradd, e0, zero_add]
  have hPX : Continuous fun y => -operatorCurvature P (k, y) := by
    have : (fun y => -operatorCurvature P (k, y)) = fun y => tr (P (k, y) * X' y) :=
      funext fun y => (tr_mul_deriv_interband h (k, y)).symm
    rw [this]
    exact htrc hPc hX'c
  -- the current at the parameter `y`: block diagonal part and rate of change of `tr (ρ X)`
  have point : ∀ y, ((T / (2 * π * ħ) : ℝ) : ℂ) * tr (R (y * T / (2 * π)) * K1 y)
      = (T / (2 * π * ħ) : ℝ) * (tr (P (k, y) * K1 y) + tr (Δ y * D y))
        + (-(Complex.I * Y' y)
          + Complex.I * (-operatorCurvature P (k, y) + tr (Δ y * X' y))) := by
    intro y
    have hRK : tr (R (y * T / (2 * π)) * K1 y)
        = tr (P (k, y) * K1 y) + tr (Δ y * D y) + tr (R (y * T / (2 * π))
          * ((K (k, y) : H →L[ℂ] H) * X y - X y * (K (k, y) : H →L[ℂ] H))) :=
      tr_mul_velocity h (k, y) _
    have hRX : tr (R (y * T / (2 * π)) * X' y)
        = -operatorCurvature P (k, y) + tr (Δ y * X' y) := by
      rw [hRP, htradd, tr_mul_deriv_interband h (k, y)]
    rw [hRK, ← hRX]
    simp only [hY']
    linear_combination (((T / (2 * π * ħ) : ℝ) : ℂ) * tr (R (y * T / (2 * π))
      * ((K (k, y) : H →L[ℂ] H) * X y - X y * (K (k, y) : H →L[ℂ] H)))) * Complex.I_sq
  -- the time `t` in terms of the parameter `y`
  have hcharge : (ħ : ℂ)⁻¹ * (∫ t in (0 : ℝ)..l * T / (2 * π), tr (R t * K1 (2 * π * t / T)))
      = ∫ y in (0 : ℝ)..l,
        ((T / (2 * π * ħ) : ℝ) : ℂ) * tr (R (y * T / (2 * π)) * K1 y) := by
    rw [integral_time_eq_integral_parameter hTne l fun t y => tr (R t * K1 y), ← mul_assoc,
      ← intervalIntegral.integral_const_mul]
    congr 1
    funext y
    push_cast
    ring
  have i1 : Continuous fun y => ((T / (2 * π * ħ) : ℝ) : ℂ)
      * (tr (P (k, y) * K1 y) + tr (Δ y * D y)) :=
    continuous_const.mul ((htrc hPc hK1c).add (htrc hΔc hDc))
  have i2 : Continuous fun y => -(Complex.I * Y' y) := (continuous_const.mul hY'c).neg
  have i3 : Continuous fun y => Complex.I * (-operatorCurvature P (k, y) + tr (Δ y * X' y)) :=
    continuous_const.mul (hPX.add (htrc hΔc hX'c))
  have i4 : Continuous fun y => -(Complex.I * Y' y)
      + Complex.I * (-operatorCurvature P (k, y) + tr (Δ y * X' y)) := i2.add i3
  have htotal : ∫ y in (0 : ℝ)..l,
        ((T / (2 * π * ħ) : ℝ) : ℂ) * tr (R (y * T / (2 * π)) * K1 y)
      = (T / (2 * π * ħ) : ℝ) * ((∫ y in (0 : ℝ)..l, tr (P (k, y) * K1 y))
            + ∫ y in (0 : ℝ)..l, tr (Δ y * D y))
        + (-(Complex.I * tr (Δ l * X l))
          + Complex.I * (-(∫ y in (0 : ℝ)..l, operatorCurvature P (k, y))
            + ∫ y in (0 : ℝ)..l, tr (Δ y * X' y))) := by
    rw [intervalIntegral.integral_congr (fun y _ => point y),
      intervalIntegral.integral_add (i1.intervalIntegrable _ _)
        (i4.intervalIntegrable _ _),
      intervalIntegral.integral_add (i2.intervalIntegrable _ _) (i3.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((htrc hPc hK1c).intervalIntegrable _ _)
        ((htrc hΔc hDc).intervalIntegrable _ _),
      intervalIntegral.integral_add (hPX.intervalIntegrable _ _)
        ((htrc hΔc hX'c).intervalIntegrable _ _),
      intervalIntegral.integral_neg, hFTC, hY0, sub_zero, hYl]
  have hdiff : (ħ : ℂ)⁻¹ * (∫ t in (0 : ℝ)..l * T / (2 * π), tr (R t * K1 (2 * π * t / T)))
        - ((T / (2 * π * ħ) : ℝ) * (∫ y in (0 : ℝ)..l, tr (P (k, y) * K1 y))
            - Complex.I * ∫ y in (0 : ℝ)..l, operatorCurvature P (k, y))
      = (T / (2 * π * ħ) : ℝ) * (∫ y in (0 : ℝ)..l, tr (Δ y * D y))
        + (-(Complex.I * tr (Δ l * X l))
          + Complex.I * ∫ y in (0 : ℝ)..l, tr (Δ y * X' y)) := by
    rw [hcharge, htotal]
    ring
  exact hdiff

/-- The charge of one momentum: the displacement along the path, `(T/2πħ) ∫ tr (P ∂_k K)`, which
integrates to zero over the momenta, and the flux of the curvature. -/
theorem norm_charge_momentum_sub_le {ħ T k l δ M Mx Mx' : ℝ} (hT : 0 < T)
    {R : ℝ → H →L[ℂ] H} (hR : IsVonNeumannEvolution ħ (pumpHamiltonian K T k) R)
    (hR0 : R 0 = P (k, 0)) (hRR : ∀ t, R t * R t = R t) (hl : l ∈ Icc 0 (2 * π))
    (hδ : ∀ y ∈ Icc 0 l, ‖R (y * T / (2 * π)) - P (k, y)‖ ≤ δ)
    (hM : ∀ y ∈ Icc 0 l, ‖fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0)‖ ≤ M)
    (hMx : ∀ y ∈ Icc 0 l, ‖interband P (k, y)‖ ≤ Mx)
    (hMx' : ∀ y ∈ Icc 0 l, ‖fderiv ℝ (interband P) (k, y) (0, 1)‖ ≤ Mx') :
    ‖(ħ : ℂ)⁻¹ * (∫ t in (0 : ℝ)..l * T / (2 * π),
          tr (R t * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * t / T) (1, 0)))
        - ((T / (2 * π * ħ) : ℝ) * (∫ y in (0 : ℝ)..l,
              tr (P (k, y) * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0)))
            - Complex.I * ∫ y in (0 : ℝ)..l, operatorCurvature P (k, y))‖
      ≤ ‖traceCLM (H := H)‖ * δ * Mx + 2 * π * (‖traceCLM (H := H)‖ * δ * Mx')
        + T / ħ * (2 * ‖traceCLM (H := H)‖ * δ ^ 2 * M) := by
  set τ := ‖traceCLM (H := H)‖ with hτ
  have hħ : 0 < ħ := hR.hbar_pos
  have h0l : (0 : ℝ) ∈ Icc 0 l := ⟨le_rfl, hl.1⟩
  have hlm : l ∈ Icc 0 l := ⟨hl.1, le_rfl⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 h0l)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0l)
  have hMx'0 : 0 ≤ Mx' := (norm_nonneg _).trans (hMx' 0 h0l)
  have hτ0 : 0 ≤ τ := ContinuousLinearMap.opNorm_nonneg (traceCLM (H := H))
  have htr : ∀ A B : H →L[ℂ] H, ‖tr (A * B)‖ ≤ τ * ‖A‖ * ‖B‖ := fun A B => by
    rw [mul_assoc]
    exact ((traceCLM (H := H)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hτ0)
  set K1 : ℝ → H →L[ℂ] H := fun y => fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0) with hK1
  set X : ℝ → H →L[ℂ] H := fun y => interband P (k, y) with hX
  set X' : ℝ → H →L[ℂ] H := fun y => fderiv ℝ (interband P) (k, y) (0, 1) with hX'
  set D : ℝ → H →L[ℂ] H := fun y =>
    P (k, y) * K1 y * P (k, y) + (1 - P (k, y)) * K1 y * (1 - P (k, y)) with hD
  set Δ : ℝ → H →L[ℂ] H := fun y => R (y * T / (2 * π)) - P (k, y) with hΔ
  rw [charge_momentum_sub_eq h hT hR hR0 l]
  change ‖(T / (2 * π * ħ) : ℝ) * (∫ y in (0 : ℝ)..l, tr (Δ y * D y))
    + (-(Complex.I * tr (Δ l * X l)) + Complex.I * ∫ y in (0 : ℝ)..l, tr (Δ y * X' y))‖ ≤ _
  have hint : ∀ (f : ℝ → ℂ) (c : ℝ), 0 ≤ c → (∀ y ∈ Icc 0 l, ‖f y‖ ≤ c) →
      ‖∫ y in (0 : ℝ)..l, f y‖ ≤ 2 * π * c := fun f c hc hf => by
    have e := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := l) (C := c)
      (f := f) fun y hy => hf y (by
        rw [uIoc_of_le hl.1] at hy
        exact Ioc_subset_Icc_self hy)
    rw [sub_zero, abs_of_nonneg hl.1] at e
    exact e.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hl.2 hc)
  have b1 : ‖∫ y in (0 : ℝ)..l, tr (Δ y * D y)‖ ≤ 2 * π * (2 * τ * δ ^ 2 * M) := by
    refine hint _ _ (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hτ0) (sq_nonneg δ)) hM0)
      fun y hy => ?_
    refine (norm_trace_sub_mul_le (hRR _) (h.proj (k, y))).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hδ y hy) 2)
      (mul_nonneg zero_le_two hτ0)) (hM y hy) (norm_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two hτ0) (sq_nonneg δ))
  have b2 : ‖tr (Δ l * X l)‖ ≤ τ * δ * Mx :=
    (htr _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hδ l hlm) hτ0) (hMx l hlm)
      (norm_nonneg _) (mul_nonneg hτ0 hδ0))
  have b3 : ‖∫ y in (0 : ℝ)..l, tr (Δ y * X' y)‖ ≤ 2 * π * (τ * δ * Mx') :=
    hint _ _ (mul_nonneg (mul_nonneg hτ0 hδ0) hMx'0) fun y hy =>
      (htr _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hδ y hy) hτ0) (hMx' y hy)
        (norm_nonneg _) (mul_nonneg hτ0 hδ0))
  have hc0 : 0 ≤ T / (2 * π * ħ) := by positivity
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add le_rfl (norm_add_le _ _)).trans ?_
  rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hc0]
  have e : T / (2 * π * ħ) * (2 * π * (2 * τ * δ ^ 2 * M)) = T / ħ * (2 * τ * δ ^ 2 * M) := by
    field_simp
  linarith [mul_le_mul_of_nonneg_left b1 hc0]

end OneMomentum

end PhysicsMath.CondensedMatter.ChargePumps
