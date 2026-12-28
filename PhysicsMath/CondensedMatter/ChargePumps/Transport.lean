module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.Bands
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.PropagatorParameter
public import PhysicsMath.QuantumMechanics.MixedStates.Basic

/-!
# The charge transported by a slowly changing Hamiltonian with a crystal momentum

Independent electrons in one dimension: at each crystal momentum `k` the density matrix `ρ_k`
obeys the von Neumann equation with the Hamiltonian `K (k, 2π t / T)`, where `K (k, λ)` has the
period `2π` in `k`, and `K` has a group of levels, with projection `P`, that is separated from the
rest. At the time `0` the levels of the group are filled. The current in electrons per time is
`(1/ħ) ∫₀^{2π} dk/2π tr (ρ_k(t) ∂_k K)`. The charge transported while `λ` goes from `0` to `l` is,
up to an error of order `ħ / T`, `-(i/2π) ∫₀^{2π} ∫₀^l F dλ dk`, where
`F = tr (P [∂_k P, ∂_λ P])`: it depends only on the path of the Hamiltonian, not on the speed.

The space of states at one momentum is any finite-dimensional Hilbert space. `Basic.lean` applies
this to Bloch Hamiltonians.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian,
`LinearResponse.IsVonNeumannEvolution`. Independent electrons, translation invariance and zero
temperature at the start; the current `(1/ħ) tr (ρ ∂_k K)` of a momentum is an input, the same as
in `StatisticalMechanics/LinearResponse/HallResponse.lean`. The family `K` describes the system.

## Main definitions
- `pumpHamiltonian K T k`: the Hamiltonian `t ↦ K (k, 2π t / T)`
- `pumpCurrent ħ K T ρ t`: the current at the time `t`
- `transportedCharge ħ K T ρ t`: its integral from `0` to `t`
- `operatorCurvature P`: `tr (P [∂_k P, ∂_λ P])`

## Main results
- `exists_abs_transportedCharge_sub_le`: **adiabatic transport**

## Not covered
Interactions, disorder, finite temperature, boundaries of the sample, errors smaller than `ħ / T`
for a smooth switching on of the change.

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

/-- The Hamiltonian at the momentum `k` for a cycle that lasts the time `T`: `t ↦ K (k, 2πt/T)`. -/
noncomputable def pumpHamiltonian (K : ℝ × ℝ → Observable H) (T k : ℝ) : ℝ → Observable H :=
  slowHamiltonian (fun s => K (k, 2 * π * s)) T

/-- **The current** at the time `t`, in electrons per time, of the states `ρ k`:
`(1/ħ) ∫₀^{2π} dk/2π tr (ρ_k(t) ∂_k K (k, 2πt/T))`. -/
noncomputable def pumpCurrent (ħ : ℝ) (K : ℝ × ℝ → Observable H) (T : ℝ)
    (ρ : ℝ → ℝ → H →L[ℂ] H) (t : ℝ) : ℝ :=
  (1 / ħ) * ∫ k in (0 : ℝ)..2 * π,
    (tr (ρ k t * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * t / T) (1, 0))).re / (2 * π)

/-- **The transported charge** from the time `0` to the time `t`, in electrons. -/
noncomputable def transportedCharge (ħ : ℝ) (K : ℝ × ℝ → Observable H) (T : ℝ)
    (ρ : ℝ → ℝ → H →L[ℂ] H) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, pumpCurrent ħ K T ρ s

/-- The curvature `tr (P [∂_k P, ∂_λ P])` of the projections. -/
noncomputable def operatorCurvature (P : ℝ × ℝ → H →L[ℂ] H) (q : ℝ × ℝ) : ℂ :=
  tr (P q * (fderiv ℝ P q (1, 0) * fderiv ℝ P q (0, 1)
    - fderiv ℝ P q (0, 1) * fderiv ℝ P q (1, 0)))

section Trace

variable [FiniteDimensional ℂ H]

/-- The trace as a continuous linear map. -/
noncomputable def traceCLM : (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.trace ℂ H ∘ₗ ContinuousLinearMap.coeLM ℂ)

omit [CompleteSpace H] in
theorem traceCLM_apply (A : H →L[ℂ] H) : traceCLM A = tr A := rfl

end Trace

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
private noncomputable def interband (P : ℝ × ℝ → H →L[ℂ] H) (q : ℝ × ℝ) : H →L[ℂ] H :=
  P q * fderiv ℝ P q (1, 0) - fderiv ℝ P q (1, 0) * P q

variable (h : IsSeparatedBands K P)
include h

omit [FiniteDimensional ℂ H] in
private theorem contDiff_interband : ContDiff ℝ 1 (interband P) :=
  ((h.contDiff_P.of_le one_le_two).mul (h.contDiff_deriv_P (1, 0))).sub
    ((h.contDiff_deriv_P (1, 0)).mul (h.contDiff_P.of_le one_le_two))

private theorem tr_mul_interband (q : ℝ × ℝ) : tr (P q * interband P q) = 0 := by
  have hPP : P q * P q = P q := (h.proj q).isIdempotentElem.eq
  rw [interband, mul_sub, ← mul_assoc, hPP, ← traceCLM_apply, map_sub, traceCLM_apply,
    traceCLM_apply, sub_eq_zero, ← mul_assoc, tr_mul_comm (P q * fderiv ℝ P q (1, 0)),
    ← mul_assoc, hPP]

private theorem tr_mul_deriv_interband (q : ℝ × ℝ) :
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
    have l0 := hasDerivAt_line dP (0, 1)
    have l1 := hasDerivAt_line d1 (0, 1)
    refine (hasDerivAt_line dX (0, 1)).unique (((l0.mul l1).sub (l1.mul l0)).congr_deriv ?_)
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
private theorem tr_mul_deriv_K (q : ℝ × ℝ) :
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

/-- The charge of one momentum: the displacement along the path, `(T/2πħ) ∫ tr (P ∂_k K)`, which
integrates to zero over the momenta, and the flux of the curvature. -/
private theorem norm_charge_momentum_sub_le {ħ T k l δ M Mx Mx' : ℝ} (hT : 0 < T)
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
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hπc : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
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
  -- the operators along the path
  set K1 : ℝ → H →L[ℂ] H := fun y => fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0) with hK1
  set X : ℝ → H →L[ℂ] H := fun y => interband P (k, y) with hX
  set X' : ℝ → H →L[ℂ] H := fun y => fderiv ℝ (interband P) (k, y) (0, 1) with hX'
  set D : ℝ → H →L[ℂ] H := fun y =>
    P (k, y) * K1 y * P (k, y) + (1 - P (k, y)) * K1 y * (1 - P (k, y)) with hD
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
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun t => (hR.hasDerivAt t).continuousAt
  have hτc : Continuous fun t : ℝ => 2 * π * t / T := by fun_prop
  have htrc : ∀ {A B : ℝ → H →L[ℂ] H}, Continuous A → Continuous B →
      Continuous fun t => tr (A t * B t) := fun hA hB =>
    (traceCLM (H := H)).continuous.comp (hA.mul hB)
  -- the splitting of the velocity
  have hsplit : ∀ y, K1 y = D y
      + ((K (k, y) : H →L[ℂ] H) * X y - X y * (K (k, y) : H →L[ℂ] H)) := fun y => by
    have e := commutator_commutator_deriv (h.proj (k, y)).isIdempotentElem (h.comm (k, y))
      (h.deriv_comm (1, 0) (k, y))
    simp only [hX, hD, hK1, interband]
    rw [e, add_sub_cancel]
  -- the derivative of `tr (ρ X)`
  set Y : ℝ → ℂ := fun t => tr (R t * X (2 * π * t / T)) with hY
  have hYd : ∀ t, HasDerivAt Y (Complex.I / ħ
        * tr (R t * ((K (k, 2 * π * t / T) : H →L[ℂ] H) * X (2 * π * t / T)
            - X (2 * π * t / T) * (K (k, 2 * π * t / T) : H →L[ℂ] H)))
      + (2 * π / T : ℝ) * tr (R t * X' (2 * π * t / T))) t := by
    intro t
    have hτd : HasDerivAt (fun t : ℝ => 2 * π * t / T) (2 * π / T) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * π)).div_const T
    have hXd : HasDerivAt X (X' (2 * π * t / T)) (2 * π * t / T) :=
      ((contDiff_interband h).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
        (f := fun y : ℝ => (k, y)) _
        ((hasDerivAt_const (2 * π * t / T) k).prodMk (hasDerivAt_id _))
    have hd := ((traceCLM (H := H)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hR.hasDerivAt t).mul (hXd.scomp t hτd))
    refine hd.congr_deriv ?_
    set G := generator ħ (pumpHamiltonian K T k) t with hG
    set x := X (2 * π * t / T)
    set x' := X' (2 * π * t / T)
    have hGK : G = (-(Complex.I / ħ)) • (K (k, 2 * π * t / T) : H →L[ℂ] H) := by
      rw [hG, generator, pumpHamiltonian, slowHamiltonian, mul_div_assoc]
    have hcyc : tr (G * R t * x) = tr (R t * (x * G)) := by
      rw [mul_assoc, tr_mul_comm, mul_assoc]
    change traceCLM ((G * R t - R t * G) * x + R t * ((2 * π / T : ℝ) • x')) = _
    have e1 : (G * R t - R t * G) * x = G * R t * x - R t * (G * x) := by
      rw [sub_mul, mul_assoc (R t)]
    have e2 : tr (R t * (x * G)) - tr (R t * (G * x))
        = Complex.I / ħ * tr (R t * ((K (k, 2 * π * t / T) : H →L[ℂ] H) * x
          - x * (K (k, 2 * π * t / T) : H →L[ℂ] H))) := by
      have e3 : x * G - G * x = (Complex.I / ħ)
          • ((K (k, 2 * π * t / T) : H →L[ℂ] H) * x - x * (K (k, 2 * π * t / T) : H →L[ℂ] H)) := by
        rw [hGK, mul_smul_comm, smul_mul_assoc, ← smul_sub, neg_smul, ← smul_neg, neg_sub]
      rw [← traceCLM_apply (R t * (x * G)), ← traceCLM_apply (R t * (G * x)), ← map_sub,
        ← mul_sub, e3, mul_smul_comm, map_smul, smul_eq_mul, traceCLM_apply]
    rw [mul_smul_comm, ← Complex.coe_smul (2 * π / T), map_add, map_smul, e1, map_sub,
      traceCLM_apply, traceCLM_apply, traceCLM_apply, hcyc, e2, smul_eq_mul]
  set t1 := l * T / (2 * π) with ht1
  have hscale : ∀ f : ℝ → ℂ, ∫ t in (0 : ℝ)..t1, f t
      = (T / (2 * π) : ℝ) * ∫ y in (0 : ℝ)..l, f (y * T / (2 * π)) := fun f => by
    have e := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := l) f (T / (2 * π))
    simp only [zero_mul, mul_div_assoc', zero_div, ← ht1] at e
    rw [← e, Complex.real_smul]
  have hback : ∀ y : ℝ, 2 * π * (y * T / (2 * π)) / T = y := fun y => by
    field_simp
  set Δ : ℝ → H →L[ℂ] H := fun y => R (y * T / (2 * π)) - P (k, y) with hΔ
  have hyc : Continuous fun y : ℝ => y * T / (2 * π) := by fun_prop
  have hΔc : Continuous Δ := (hRc.comp hyc).sub hPc
  have hsum : ∀ (f g : ℝ → ℂ), Continuous f → Continuous g →
      ∫ y in (0 : ℝ)..l, (f y + g y) = (∫ y in (0 : ℝ)..l, f y) + ∫ y in (0 : ℝ)..l, g y :=
    fun f g hf hg => intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)
  -- the block diagonal part
  have hA : ∫ t in (0 : ℝ)..t1, tr (R t * D (2 * π * t / T))
      = (T / (2 * π) : ℝ) * ((∫ y in (0 : ℝ)..l, tr (P (k, y) * K1 y))
        + ∫ y in (0 : ℝ)..l, tr (Δ y * D y)) := by
    rw [hscale, ← hsum _ _ (htrc hPc hK1c) (htrc hΔc hDc)]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    have e : R (y * T / (2 * π)) = P (k, y) + Δ y := by rw [hΔ, add_sub_cancel]
    simp only [hback]
    rw [← tr_mul_block h (k, y) (K1 y), e, add_mul]
    exact map_add (traceCLM (H := H)) _ _
  -- the interband part
  have hB : ∫ t in (0 : ℝ)..t1, tr (R t * ((K (k, 2 * π * t / T) : H →L[ℂ] H) * X (2 * π * t / T)
        - X (2 * π * t / T) * (K (k, 2 * π * t / T) : H →L[ℂ] H)))
      = -(Complex.I * ħ) * (Y t1 - (∫ y in (0 : ℝ)..l, -operatorCurvature P (k, y))
        - ∫ y in (0 : ℝ)..l, tr (Δ y * X' y)) := by
    have hc1 : Continuous fun t => tr (R t * ((K (k, 2 * π * t / T) : H →L[ℂ] H)
        * X (2 * π * t / T) - X (2 * π * t / T) * (K (k, 2 * π * t / T) : H →L[ℂ] H))) :=
      htrc hRc (((hKc.comp hτc).mul (hXc.comp hτc)).sub ((hXc.comp hτc).mul (hKc.comp hτc)))
    have hc2 : Continuous fun t => tr (R t * X' (2 * π * t / T)) := htrc hRc (hX'c.comp hτc)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t1)
      (fun t _ => hYd t)
      (((hc1.const_mul _).add (hc2.const_mul _)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable _ _)
      ((hc2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hFTC
    have hY0 : Y 0 = 0 := by
      simp only [hY, hX, hR0, mul_zero, zero_div]
      exact tr_mul_interband h (k, 0)
    have hPX : Continuous fun y => -operatorCurvature P (k, y) := by
      have : (fun y => -operatorCurvature P (k, y)) = fun y => tr (P (k, y) * X' y) :=
        funext fun y => (tr_mul_deriv_interband h (k, y)).symm
      rw [this]
      exact htrc hPc hX'c
    have h2 : ((2 * π / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..t1, tr (R t * X' (2 * π * t / T))
        = (∫ y in (0 : ℝ)..l, -operatorCurvature P (k, y))
          + ∫ y in (0 : ℝ)..l, tr (Δ y * X' y) := by
      rw [hscale, ← mul_assoc, ← hsum _ _ hPX (htrc hΔc hX'c)]
      have e : ((2 * π / T : ℝ) : ℂ) * ((T / (2 * π) : ℝ) : ℂ) = 1 := by
        push_cast
        field_simp
      rw [e, one_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have e' : R (y * T / (2 * π)) = P (k, y) + Δ y := by rw [hΔ, add_sub_cancel]
      simp only [hback, hX']
      rw [← tr_mul_deriv_interband h (k, y), e', add_mul]
      exact map_add (traceCLM (H := H)) _ _
    rw [hY0, sub_zero, h2] at hFTC
    have e : -(Complex.I * ħ) * (Complex.I / ħ) = 1 := by
      field_simp
      rw [Complex.I_sq, neg_neg]
    rw [← hFTC, add_sub_assoc, add_sub_assoc, sub_sub, sub_self, add_zero, ← mul_assoc, e,
      one_mul]
  have hYt : Y t1 = tr (Δ l * X l) := by
    have e : R t1 = P (k, l) + Δ l := by rw [hΔ, ht1, add_sub_cancel]
    have e0 : tr (P (k, l) * X l) = 0 := tr_mul_interband h (k, l)
    simp only [hY, ht1, hback]
    rw [← ht1, e, add_mul, ← traceCLM_apply, map_add, traceCLM_apply, traceCLM_apply, e0,
      zero_add]
  have hq : ∫ t in (0 : ℝ)..t1, tr (R t * K1 (2 * π * t / T))
      = (∫ t in (0 : ℝ)..t1, tr (R t * D (2 * π * t / T)))
        + ∫ t in (0 : ℝ)..t1, tr (R t * ((K (k, 2 * π * t / T) : H →L[ℂ] H) * X (2 * π * t / T)
          - X (2 * π * t / T) * (K (k, 2 * π * t / T) : H →L[ℂ] H))) := by
    rw [← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hsplit (2 * π * t / T), mul_add]
      exact map_add (traceCLM (H := H)) _ _
    · exact (htrc hRc (hDc.comp hτc)).intervalIntegrable _ _
    · exact (htrc hRc (((hKc.comp hτc).mul (hXc.comp hτc)).sub
        ((hXc.comp hτc).mul (hKc.comp hτc)))).intervalIntegrable _ _
  have hdiff : (ħ : ℂ)⁻¹ * (∫ t in (0 : ℝ)..t1, tr (R t * K1 (2 * π * t / T)))
        - ((T / (2 * π * ħ) : ℝ) * (∫ y in (0 : ℝ)..l, tr (P (k, y) * K1 y))
            - Complex.I * ∫ y in (0 : ℝ)..l, operatorCurvature P (k, y))
      = (T / (2 * π * ħ) : ℝ) * (∫ y in (0 : ℝ)..l, tr (Δ y * D y))
        + (-(Complex.I * tr (Δ l * X l))
          + Complex.I * ∫ y in (0 : ℝ)..l, tr (Δ y * X' y)) := by
    rw [hq, hA, hB, hYt, intervalIntegral.integral_neg]
    push_cast
    field_simp
    ring
  change ‖(ħ : ℂ)⁻¹ * (∫ t in (0 : ℝ)..t1, tr (R t * K1 (2 * π * t / T)))
    - ((T / (2 * π * ħ) : ℝ) * (∫ y in (0 : ℝ)..l, tr (P (k, y) * K1 y))
      - Complex.I * ∫ y in (0 : ℝ)..l, operatorCurvature P (k, y))‖ ≤ _
  rw [hdiff]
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

/-! ### The crystal -/

/-- **Adiabatic transport**: for every solution of the von Neumann equation that starts with the
levels of the group filled, the charge transported while the parameter `2πt/T` goes from `0` to `l`
differs from `-(i/2π) ∫₀^{2π} ∫₀^l F dλ dk` by at most `C ħ / T`, where `C` depends only on the
family of Hamiltonians. -/
theorem exists_abs_transportedCharge_sub_le [FiniteDimensional ℂ H] (h : IsSeparatedBands K P)
    (hKp : ∀ q, K (q + (2 * π, 0)) = K q) (hPp : ∀ q, P (q + (2 * π, 0)) = P q) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T → ∀ ρ : ℝ → ℝ → H →L[ℂ] H,
      (∀ k, IsVonNeumannEvolution ħ (pumpHamiltonian K T k) (ρ k)) → (∀ k, ρ k 0 = P (k, 0)) →
      ∀ l ∈ Icc 0 (2 * π), |transportedCharge ħ K T ρ (l * T / (2 * π))
        - (-(Complex.I / (2 * π)) * ∫ k in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..l,
          operatorCurvature P (k, y)).re| ≤ C * ħ / T := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hscale : ContDiff ℝ 2 fun q : ℝ × ℝ => (q.1, 2 * π * q.2) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  obtain ⟨C1, hC10, hC1⟩ := (h.comp hscale).exists_norm_conj_sub_le
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))
  have hbox : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)) :=
    isCompact_Icc.prod isCompact_Icc
  have hfdK : Continuous fun q => fderiv ℝ (fun q => (K q : H →L[ℂ] H)) q (1, 0) :=
    (h.contDiff_K.continuous_fderiv two_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := hbox.exists_bound_of_continuousOn hfdK.continuousOn
  obtain ⟨Mx, hMx⟩ := hbox.exists_bound_of_continuousOn
    (contDiff_interband h).continuous.continuousOn
  obtain ⟨Mx', hMx'⟩ := hbox.exists_bound_of_continuousOn
    (((contDiff_interband h).continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := ((0 : ℝ), (1 : ℝ))))).continuousOn
  set τ := ‖traceCLM (H := H)‖ with hτ
  have hτ0 : 0 ≤ τ := ContinuousLinearMap.opNorm_nonneg (traceCLM (H := H))
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π) :=
    ⟨⟨le_rfl, h2π.le⟩, ⟨le_rfl, h2π.le⟩⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ h00)
  have hMx0 : 0 ≤ Mx := (norm_nonneg _).trans (hMx _ h00)
  have hMx'0 : 0 ≤ Mx' := (norm_nonneg _).trans (hMx' _ h00)
  set C0 := τ * C1 * Mx + 2 * π * (τ * C1 * Mx') + 2 * τ * C1 ^ 2 * M with hC0
  have hC00 : 0 ≤ C0 := by positivity
  refine ⟨C0, hC00, fun ħ T hħ hT ρ hρ hρ0 l hl => ?_⟩
  set t1 := l * T / (2 * π) with ht1
  have ht10 : 0 ≤ t1 := div_nonneg (mul_nonneg hl.1 hT.le) h2π.le
  -- the solutions are `U P U†`
  set Ham := pumpHamiltonian K T with hHam
  have hHamc : ContDiff ℝ 1 fun p : ℝ × ℝ => (Ham p.1 p.2 : H →L[ℂ] H) :=
    (h.contDiff_K.of_le one_le_two).comp
      (contDiff_fst.prodMk (contDiff_const.mul (contDiff_snd.div_const T)))
  have hHt : ∀ k, Continuous fun t => (Ham k t : H →L[ℂ] H) := fun k => (hρ k).continuous_ham
  have hρU : ∀ k t, ρ k t = propagator ħ (Ham k) t * P (k, 0) * star (propagator ħ (Ham k) t) := by
    intro k t
    have e := congrFun (hρ k).eq_evolve t
    rwa [hρ0] at e
  have hρρ : ∀ k t, ρ k t * ρ k t = ρ k t := by
    intro k t
    have hU := star_propagator_mul_self (ħ := ħ) (hHt k) t
    have hPP : P (k, 0) * P (k, 0) = P (k, 0) := (h.proj _).isIdempotentElem.eq
    rw [hρU]
    simp only [mul_assoc]
    rw [← mul_assoc (star _) (propagator ħ (Ham k) t), hU, one_mul, ← mul_assoc (P (k, 0)), hPP]
  -- the integrand of the current, continuous for `t ≥ 0`
  set g : ℝ → ℝ → ℂ := fun k t => tr (ρ k (max t 0)
    * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * max t 0 / T) (1, 0)) with hg
  have hgc : Continuous (Function.uncurry g) := by
    have hm : Continuous fun p : ℝ × ℝ => (p.1, max p.2 0) :=
      continuous_fst.prodMk (continuous_snd.max continuous_const)
    have hU : Continuous fun p : ℝ × ℝ => propagator ħ (Ham p.1) (max p.2 0) :=
      (continuousOn_propagator_param hħ hHamc).comp_continuous hm
        fun p => ⟨mem_univ _, le_max_right p.2 0⟩
    have hP0 : Continuous fun p : ℝ × ℝ => P (p.1, 0) :=
      h.contDiff_P.continuous.comp (continuous_fst.prodMk continuous_const)
    have hR : Continuous fun p : ℝ × ℝ => ρ p.1 (max p.2 0) := by
      simp only [hρU]
      exact (hU.mul hP0).mul hU.star
    have hV : Continuous fun p : ℝ × ℝ =>
        fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (p.1, 2 * π * max p.2 0 / T) (1, 0) :=
      hfdK.comp (continuous_fst.prodMk (by fun_prop))
    exact (traceCLM (H := H)).continuous.comp (hR.mul hV)
  set q : ℝ → ℂ := fun k => (ħ : ℂ)⁻¹ * ∫ t in (0 : ℝ)..t1, g k t with hq
  set m : ℝ → ℂ := fun k => (T / (2 * π * ħ) : ℝ) * (∫ y in (0 : ℝ)..l,
      tr (P (k, y) * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0)))
    - Complex.I * ∫ y in (0 : ℝ)..l, operatorCurvature P (k, y) with hm
  have hpar : ∀ f : ℝ → ℝ → ℂ, Continuous (Function.uncurry f) → ∀ b : ℝ,
      Continuous fun k => ∫ y in (0 : ℝ)..b, f k y := fun f hf b =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 b
  have htrPK : Continuous fun p : ℝ × ℝ =>
      tr (P p * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) p (1, 0)) :=
    (traceCLM (H := H)).continuous.comp (h.contDiff_P.continuous.mul hfdK)
  have hFc : Continuous (operatorCurvature P) := by
    have e : operatorCurvature P = fun q => -tr (P q * fderiv ℝ (interband P) q (0, 1)) :=
      funext fun q => by rw [tr_mul_deriv_interband h, neg_neg]
    rw [e]
    exact ((traceCLM (H := H)).continuous.comp (h.contDiff_P.continuous.mul
      (((contDiff_interband h).continuous_fderiv one_ne_zero).clm_apply continuous_const))).neg
  have hqc : Continuous q := (hpar g hgc t1).const_mul _
  have hm1c : Continuous fun k => ∫ y in (0 : ℝ)..l,
      tr (P (k, y) * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0)) :=
    hpar (fun k y => tr (P (k, y) * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0))) htrPK l
  have hm2c : Continuous fun k => ∫ y in (0 : ℝ)..l, operatorCurvature P (k, y) :=
    hpar (fun k y => operatorCurvature P (k, y)) hFc l
  have hmc : Continuous m := (hm1c.const_mul _).sub (hm2c.const_mul _)
  -- the estimate at each momentum
  have hk : ∀ k ∈ Icc 0 (2 * π), ‖q k - m k‖ ≤ C0 * (ħ / T) := by
    intro k hk
    have hmem : ∀ y ∈ Icc 0 l, (k, y) ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π) :=
      fun y hy => ⟨hk, ⟨hy.1, hy.2.trans hl.2⟩⟩
    have hqk : q k = (ħ : ℂ)⁻¹ * ∫ t in (0 : ℝ)..t1,
        tr (ρ k t * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * t / T) (1, 0)) := by
      refine congrArg _ (intervalIntegral.integral_congr fun t ht => ?_)
      rw [uIcc_of_le ht10] at ht
      simp only [hg, max_eq_left ht.1]
    have hδ : ∀ y ∈ Icc 0 l, ‖ρ k (y * T / (2 * π)) - P (k, y)‖ ≤ C1 * (ħ / T) := by
      intro y hy
      have hyT : y * T / (2 * π) ∈ Icc 0 T := by
        refine ⟨div_nonneg (mul_nonneg hy.1 hT.le) h2π.le, (div_le_iff₀ h2π).2 ?_⟩
        rw [mul_comm T]
        exact mul_le_mul_of_nonneg_right (hy.2.trans hl.2) hT.le
      have e := hC1 k hk ħ T hħ hT _ hyT
      have e2 : 2 * π * (y * T / (2 * π) / T) = y := by field_simp
      simp only [mul_zero, e2] at e
      rw [hρU]
      exact e.trans_eq (mul_div_assoc C1 ħ T)
    have e := norm_charge_momentum_sub_le h (l := l) (δ := C1 * (ħ / T)) (M := M) (Mx := Mx)
      (Mx' := Mx') hT (hρ k) (hρ0 k) (hρρ k) hl hδ (fun y hy => hM _ (hmem y hy))
      (fun y hy => hMx _ (hmem y hy)) (fun y hy => hMx' _ (hmem y hy))
    rw [hqk]
    refine e.trans (le_of_eq ?_)
    rw [hC0, ← hτ]
    have : ħ ≠ 0 := hħ.ne'
    have : T ≠ 0 := hT.ne'
    field_simp
  -- the displacement along the path integrates to zero
  have hzero : ∫ k in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..l,
      tr (P (k, y) * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0)) = 0 := by
    rw [intervalIntegral_intervalIntegral_swap]
    · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun y _ => ?_).trans
        intervalIntegral.integral_zero
      have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
        (f := fun x => tr (P (x, y) * (K (x, y) : H →L[ℂ] H)))
        (fun x _ => tr_mul_deriv_K h (x, y))
        ((htrPK.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      have eP : P (2 * π, y) = P (0, y) := by
        have := hPp (0, y)
        rwa [Prod.mk_add_mk, zero_add, add_zero] at this
      have eK : K (2 * π, y) = K (0, y) := by
        have := hKp (0, y)
        rwa [Prod.mk_add_mk, zero_add, add_zero] at this
      rw [e, eP, eK, sub_self]
    · exact (htrPK.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hmint : ∫ k in (0 : ℝ)..2 * π, m k
      = -(Complex.I * ∫ k in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..l, operatorCurvature P (k, y)) := by
    simp only [hm]
    rw [intervalIntegral.integral_sub ((hm1c.const_mul _).intervalIntegrable _ _)
      ((hm2c.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hzero, mul_zero, zero_sub]
  -- the charge is the integral of `q` over the momenta
  have hQ : transportedCharge ħ K T ρ t1
      = ((2 * π : ℂ)⁻¹ * ∫ k in (0 : ℝ)..2 * π, q k).re := by
    have hin : ∀ t ∈ uIcc 0 t1, pumpCurrent ħ K T ρ t
        = ((ħ : ℂ)⁻¹ * (2 * π : ℂ)⁻¹ * ∫ k in (0 : ℝ)..2 * π, g k t).re := by
      intro t ht
      rw [uIcc_of_le ht10] at ht
      have hc : Continuous fun k => g k t := hgc.comp (continuous_id.prodMk continuous_const)
      have e : ∫ k in (0 : ℝ)..2 * π, (g k t).re = (∫ k in (0 : ℝ)..2 * π, g k t).re :=
        Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)
      have e' : ((ħ : ℂ)⁻¹ * (2 * π : ℂ)⁻¹) = ((ħ⁻¹ * (2 * π)⁻¹ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e', Complex.re_ofReal_mul, ← e, pumpCurrent, intervalIntegral.integral_div]
      simp only [hg, max_eq_left ht.1]
      ring
    rw [transportedCharge, intervalIntegral.integral_congr hin]
    have hc : Continuous fun t => ∫ k in (0 : ℝ)..2 * π, g k t :=
      hpar (fun t k => g k t) (hgc.comp continuous_swap) (2 * π)
    refine (Complex.reCLM.intervalIntegral_comp_comm
      ((hc.const_mul _).intervalIntegrable _ _)).trans (congrArg Complex.re ?_)
    rw [intervalIntegral.integral_const_mul, intervalIntegral_intervalIntegral_swap]
    · simp only [hq]
      rw [intervalIntegral.integral_const_mul]
      ring
    · exact ((hgc.comp continuous_swap).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hdiff : (2 * π : ℂ)⁻¹ * (∫ k in (0 : ℝ)..2 * π, q k)
        - -(Complex.I / (2 * π)) * (∫ k in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..l,
          operatorCurvature P (k, y))
      = (2 * π : ℂ)⁻¹ * ∫ k in (0 : ℝ)..2 * π, (q k - m k) := by
    rw [intervalIntegral.integral_sub (hqc.intervalIntegrable _ _)
      (hmc.intervalIntegrable _ _), hmint]
    ring
  rw [hQ, ← Complex.sub_re, hdiff]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    (C := C0 * (ħ / T)) (f := fun k => q k - m k) fun k hk' => hk k (by
      rw [uIoc_of_le h2π.le] at hk'
      exact Ioc_subset_Icc_self hk')
  rw [sub_zero, abs_of_pos h2π] at hb
  have hn : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hn]
  refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.2 h2π.le)).trans (le_of_eq ?_)
  have := Real.pi_ne_zero
  field_simp

end PhysicsMath.CondensedMatter.ChargePumps
