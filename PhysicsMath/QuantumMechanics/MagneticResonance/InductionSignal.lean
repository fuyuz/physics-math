module

public import PhysicsMath.QuantumMechanics.ManyBody.Evolution

/-!
# The free induction signal of interacting spins

For a Hamiltonian `H` and a transverse magnetization `S`, the signal at infinite temperature is

`G t = Tr (S(t) S) / Tr S²`, `S(t) = e^{itH} S e^{-itH}`.

It starts at `1`, never exceeds `1` in absolute value, and its curvature at `0` is the second
moment `M₂ = -Tr [H, S]²/Tr S²` of the line, `G''(0) = -M₂` (Van Vleck).

## Inputs
The time evolution is that of `ManyBody/Evolution.lean` (the Schrödinger equation, `ħ = 1`). That
the measured signal is this correlation is the linear approximation in a weak pulse at high
temperature; it is taken as the definition here.

## Main definitions
- `inductionSignal H S t`, `secondMoment H S`

## Main results
- `inductionSignal_zero`, `abs_inductionSignal_le_one`
- `ofReal_inductionSignal`: the quotient of traces is real
- `hasDerivAt_inductionSignal`, `hasDerivAt_deriv_inductionSignal_zero`: **`G''(0) = -M₂`**

## References
- J. H. Van Vleck, *The Dipolar Broadening of Magnetic Resonance Lines in Crystals*,
  Phys. Rev. **74**, 1168 (1948)
- R. R. Ernst, W. A. Anderson, *Application of Fourier Transform Spectroscopy to Magnetic
  Resonance*, Rev. Sci. Instrum. **37**, 93 (1966)
-/

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace PhysicsMath.QuantumMechanics.MagneticResonance

open PhysicsMath.QuantumMechanics.ManyBody

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]
variable (H : selfAdjoint (Op Q)) {S : Op Q}

/-- **The free induction signal** `Tr (S(t) S) / Tr S²`. -/
noncomputable def inductionSignal (S : Op Q) (t : ℝ) : ℝ :=
  (heisenberg H t S * S).trace.re / (S * S).trace.re

/-- **The second moment** `M₂ = -Tr [H, S]² / Tr S²`. -/
noncomputable def secondMoment (S : Op Q) : ℝ :=
  -((H.1 * S - S * H.1) * (H.1 * S - S * H.1)).trace.re / (S * S).trace.re

/-- The evolution does not change traces. -/
theorem trace_heisenberg (t : ℝ) (A : Op Q) : (heisenberg H t A).trace = A.trace := by
  rw [heisenberg_apply, trace_mul_cycle,
    Unitary.star_mul_self_of_mem (propagator H t).2, one_mul]

omit [∀ x, DecidableEq (Q x)] in
private theorem trace_mul_self_pos (hS : S.IsHermitian) (h0 : S ≠ 0) :
    0 < (S * S).trace.re := by
  have h := (posSemidef_conjTranspose_mul_self S).trace_nonneg
  have h' := lt_of_le_of_ne h fun e => h0 (trace_conjTranspose_mul_self_eq_zero_iff.1 e.symm)
  rw [hS.eq] at h'
  exact (Complex.pos_iff.1 h').1

/-- **The signal starts at `1`.** -/
theorem inductionSignal_zero (hS : S.IsHermitian) (h0 : S ≠ 0) : inductionSignal H S 0 = 1 := by
  rw [inductionSignal, heisenberg_zero, div_self (trace_mul_self_pos hS h0).ne']

/-- **The signal never exceeds its initial value.** -/
theorem abs_inductionSignal_le_one (hS : S.IsHermitian) (t : ℝ) :
    |inductionSignal H S t| ≤ 1 := by
  set A : Op Q := heisenberg H t S with hA
  have hAh : A.IsHermitian := by
    change star A = A
    rw [hA, ← map_star, star_eq_conjTranspose, hS.eq]
  have hsq : (A * A).trace = (S * S).trace := by rw [hA, ← map_mul, trace_heisenberg]
  have hpos : ∀ X : Op Q, X.IsHermitian → 0 ≤ (X * X).trace.re := fun X hX => by
    have h := (posSemidef_conjTranspose_mul_self X).trace_nonneg
    rw [hX.eq] at h
    exact (Complex.nonneg_iff.1 h).1
  have h1 := hpos _ (hAh.sub hS)
  have h2 := hpos _ (hAh.add hS)
  simp only [sub_mul, mul_sub, add_mul, mul_add, trace_sub, trace_add, hsq,
    trace_mul_comm S A, sub_re, add_re] at h1 h2
  rw [inductionSignal, ← hA, abs_div, abs_of_nonneg (hpos S hS)]
  refine div_le_one_of_le₀ (abs_le.2 ⟨by linarith, by linarith⟩) (hpos S hS)

/-- The trace `Tr (S(t) S)` is real, so that no information is lost in `inductionSignal`. -/
theorem ofReal_inductionSignal (hS : S.IsHermitian) (t : ℝ) :
    (inductionSignal H S t : ℂ) = (heisenberg H t S * S).trace / (S * S).trace := by
  have hAh : (heisenberg H t S).IsHermitian := by
    change star (heisenberg H t S) = heisenberg H t S
    rw [← map_star, star_eq_conjTranspose, hS.eq]
  have hreal : ∀ X Y : Op Q, X.IsHermitian → Y.IsHermitian →
      (((X * Y).trace.re : ℝ) : ℂ) = (X * Y).trace := by
    intro X Y hX hY
    refine conj_eq_iff_re.1 ?_
    rw [starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, hX.eq, hY.eq, trace_mul_comm]
  rw [inductionSignal, ofReal_div, hreal _ _ hAh hS, hreal _ _ hS hS]

/-- The derivative of `A(t)` in the direction of the Hamiltonian: `A(t)' = (i [H, A])(t)`. -/
private theorem hasDerivAt_heisenberg' (A : Op Q) (t : ℝ) :
    HasDerivAt (fun s => heisenberg H s A) (heisenberg H t (I • (H.1 * A - A * H.1))) t := by
  refine (hasDerivAt_heisenberg H A t).congr_deriv ?_
  rw [map_smul, map_sub, map_mul, map_mul, heisenberg_hamiltonian]

private theorem hasDerivAt_trace_heisenberg (A B : Op Q) (t : ℝ) :
    HasDerivAt (fun s => (heisenberg H s A * B).trace.re)
      (heisenberg H t (I • (H.1 * A - A * H.1)) * B).trace.re t := by
  set T : Op Q →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => M.trace.re
      map_add' := fun M N => by rw [trace_add, add_re]
      map_smul' := fun c M => by
        rw [RingHom.id_apply, trace_smul, real_smul, re_ofReal_mul, smul_eq_mul] } with hT
  exact T.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_heisenberg' H A t).mul_const B)

/-- The derivative of the signal is the signal of `i [H, S]`. -/
theorem hasDerivAt_inductionSignal (S : Op Q) (t : ℝ) :
    HasDerivAt (inductionSignal H S)
      ((heisenberg H t (I • (H.1 * S - S * H.1)) * S).trace.re / (S * S).trace.re) t :=
  (hasDerivAt_trace_heisenberg H S S t).div_const _

/-- **The curvature of the signal is the second moment**: `G''(0) = -M₂`. -/
theorem hasDerivAt_deriv_inductionSignal_zero (S : Op Q) :
    HasDerivAt (deriv (inductionSignal H S)) (-secondMoment H S) 0 := by
  have h1 : deriv (inductionSignal H S) = fun t =>
      (heisenberg H t (I • (H.1 * S - S * H.1)) * S).trace.re / (S * S).trace.re :=
    funext fun t => (hasDerivAt_inductionSignal H S t).deriv
  rw [h1]
  refine ((hasDerivAt_trace_heisenberg H _ S 0).div_const _).congr_deriv ?_
  rw [heisenberg_zero, secondMoment, neg_div, neg_neg]
  refine congrArg (fun z : ℂ => z.re / (S * S).trace.re) ?_
  -- move one commutator to the other factor of the trace
  have hc : ∀ X : Op Q, ((H.1 * X - X * H.1) * S).trace = -(X * (H.1 * S - S * H.1)).trace := by
    intro X
    rw [sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, mul_assoc H.1 X S, trace_mul_comm H.1,
      mul_assoc X S, mul_assoc X H.1]
  rw [smul_mul_assoc, trace_smul, hc, smul_mul_assoc, trace_smul, smul_eq_mul, smul_eq_mul,
    mul_neg, ← mul_assoc, I_mul_I, neg_one_mul, neg_neg]

omit [∀ x, DecidableEq (Q x)] in
/-- The second moment is not negative. -/
theorem secondMoment_nonneg (hS : S.IsHermitian) : 0 ≤ secondMoment H S := by
  have hH : H.1.IsHermitian := H.2
  set C : Op Q := H.1 * S - S * H.1 with hC
  have hCs : Cᴴ = -C := by
    rw [hC, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hH.eq, hS.eq, neg_sub]
  have h1 := (posSemidef_conjTranspose_mul_self C).trace_nonneg
  have h2 := (posSemidef_conjTranspose_mul_self S).trace_nonneg
  rw [hCs, neg_mul, trace_neg] at h1
  rw [hS.eq] at h2
  rw [secondMoment, ← hC, ← neg_re]
  exact div_nonneg (Complex.nonneg_iff.1 h1).1 (Complex.nonneg_iff.1 h2).1

/-! ### Echoes -/

/-- **A pulse that commutes with the Hamiltonian and with the magnetization does not refocus**: the
signal at the time `2τ` after a pulse `R` at the time `τ` is that without pulse. -/
theorem heisenberg_echo_of_commute {R : Op Q} (hR : R ∈ unitary (Op Q)) (hH : Commute R H.1)
    (hRS : Commute R S) (τ : ℝ) :
    heisenberg H τ (star R * heisenberg H τ S * R) = heisenberg H (2 * τ) S := by
  have hU : Commute R (propagator H τ : Op Q) := by
    rw [coe_propagator]
    exact ((hH.smul_right I).smul_right τ).exp_right
  have hcomm : Commute R (heisenberg H τ S) := by
    have hU' : Commute R (star (propagator H τ : Op Q)) := by
      rw [star_propagator, coe_propagator]
      exact ((hH.smul_right I).smul_right (-τ)).exp_right
    rw [heisenberg_apply]
    exact (hU.mul_right hRS).mul_right hU'
  rw [mul_assoc, ← hcomm.eq, ← mul_assoc, Unitary.star_mul_self_of_mem hR, one_mul,
    ← heisenberg_add, two_mul]

end PhysicsMath.QuantumMechanics.MagneticResonance
