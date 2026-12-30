module

public import PhysicsMath.Mathematics.UhrigTimes
public import PhysicsMath.QuantumMechanics.MagneticResonance.SpinDiffusionEcho

/-!
# Protection of a spin by pulses (dynamical decoupling)

The frequency offset `δ s` of a spin is static or changes slowly, and `n` turns by `π` are applied
at times in `[0, T]`. At the times of Uhrig, `t_j = T sin²(π j/(2n + 2))`, the dephasing cancels
completely for every polynomial `δ` of degree less than `n`, and for a smooth `δ` it is of the
order `T^{n+1}`.

## Inputs
The frequency offset is a classical function of the time; the pulses are instantaneous and exact
(`pulsedCoherence` of `SpinDiffusionEcho.lean`).

## Main results
- `pulsedCoherence_uhrig_polynomial`: **no dephasing for polynomial offsets of degree `< n`**
- `norm_pulsedCoherence_uhrig_sub_le`: the bound for smooth offsets

## Not covered
Fluctuating offsets; finite or imperfect pulses; coupling to a quantum environment.

## References
- L. Viola, E. Knill, S. Lloyd, *Dynamical Decoupling of Open Quantum Systems*,
  Phys. Rev. Lett. **82**, 2417 (1999)
- G. S. Uhrig, *Keeping a Quantum Bit Alive by Optimized π-Pulse Sequences*,
  Phys. Rev. Lett. **98**, 100504 (2007)
-/

@[expose] public section

open Finset Set Complex PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.QuantumMechanics.MagneticResonance

/-- **Uhrig's sequence removes the dephasing** by every offset that is a polynomial in time of
degree less than `n`: only the relaxation and the turns of the pulses remain. -/
theorem pulsedCoherence_uhrig_polynomial {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (c : ℕ → ℝ) (T₂ : ℝ)
    (z : ℂ) :
    pulsedCoherence (fun s => ∑ k ∈ range n, c k * s ^ k) T₂ (uhrigTime T n) z n T
      = Real.exp (-T / T₂) * (conj^[n]) z := by
  rw [pulsedCoherence_eq, switchedPhase_uhrig_polynomial hT, ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one]

/-- **For a smooth offset the dephasing after `n = m + 1` pulses is of the order `T^{n+1}`**,
where `C` bounds the derivative of order `n` of the offset. -/
theorem norm_pulsedCoherence_uhrig_sub_le {T C : ℝ} (hT : 0 < T) {m : ℕ} {δ : ℝ → ℝ}
    (hδ : ContDiff ℝ (m + 1) δ) (hC : ∀ s ∈ Icc 0 T, |iteratedDeriv (m + 1) δ s| ≤ C) (T₂ : ℝ)
    (z : ℂ) :
    ‖pulsedCoherence δ T₂ (uhrigTime T (m + 1)) z (m + 1) T
        - Real.exp (-T / T₂) * (conj^[m + 1]) z‖
      ≤ Real.exp (-T / T₂) * ‖z‖ * (C * T ^ (m + 2) / m.factorial) := by
  have hz : ∀ k, ‖(conj^[k]) z‖ = ‖z‖ := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Complex.norm_conj, ih]
  set θ := switchedPhase (uhrigTime T (m + 1)) δ (m + 1) T with hθ
  have h : ‖cexp (θ * I) - 1‖ ≤ C * T ^ (m + 2) / m.factorial := by
    rw [mul_comm]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans
      (abs_switchedPhase_uhrig_le hT hδ hC)
  rw [pulsedCoherence_eq, ← hθ,
    show (Real.exp (-T / T₂) : ℂ) * cexp (θ * I) * (conj^[m + 1]) z
        - Real.exp (-T / T₂) * (conj^[m + 1]) z
      = Real.exp (-T / T₂) * (conj^[m + 1]) z * (cexp (θ * I) - 1) by ring,
    norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hz]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

end PhysicsMath.QuantumMechanics.MagneticResonance
