module

public import PhysicsMath.QuantumMechanics.OpenSystems.Reversible

/-!
# Frequent measurements freeze the motion: the quantum Zeno effect

A closed system starts in the pure state `ψ`. Measuring `n` times in equal intervals up to the
time `t` whether it is still in `ψ`, the probability to find `ψ` every time is the `n`th power of
the probability after one interval, and tends to `1` for `n → ∞`.

The product formula for this probability is the Born rule together with the collapse of the state
after a measurement with the result `ψ`, see `PhysicsMath.QuantumMechanics.Channels`; here only the
limit is proved.

## Main results
- `tendsto_survivalProbability_pow`

## References
- B. Misra, E. C. G. Sudarshan, *The Zeno's paradox in quantum theory*, J. Math. Phys. 18, 756
  (1977)
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.OpenSystems

open Foundations MixedStates Channels Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The probability `|⟨ψ, e^{-isK} ψ⟩|²` to find the initial state `ψ` after the time `s`. -/
noncomputable def survivalProbability (K : Observable H) (ψ : State H) (s : ℝ) : ℝ :=
  ‖⟪ψ.vec, (propagator K s : Op H) ψ.vec⟫_ℂ‖ ^ 2

/-- At the start the probability does not decrease to first order. -/
theorem hasDerivAt_survivalProbability (K : Observable H) (ψ : State H) :
    HasDerivAt (survivalProbability K ψ) 0 0 := by
  have h0 : (propagator K 0 : Op H) = 1 := by
    rw [coe_propagator, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
  have h := ((innerSL ℂ ψ.vec).comp
    (ContinuousLinearMap.apply ℂ H ψ.vec)).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hasDerivAt_propagator K 0)
  unfold survivalProbability
  refine HasDerivAt.congr_deriv h.norm_sq ?_
  have h1 : ⟪ψ.vec, ψ.vec⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ψ.norm_vec]
    simp
  have h2 : conj ⟪ψ.vec, (K : Op H) ψ.vec⟫_ℂ = ⟪ψ.vec, (K : Op H) ψ.vec⟫_ℂ := by
    rw [inner_conj_symm]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp K.2) ψ.vec ψ.vec
  have h3 := congrArg Complex.im h2
  rw [Complex.conj_im] at h3
  change 2 * inner ℝ (⟪ψ.vec, (propagator K 0 : Op H) ψ.vec⟫_ℂ)
    (⟪ψ.vec, (-Complex.I • (K : Op H) * (propagator K 0 : Op H)) ψ.vec⟫_ℂ) = 0
  rw [h0, mul_one, one_apply_eq_self, h1, _root_.smul_apply, inner_smul_right, Complex.inner,
    map_one, mul_one, neg_mul, Complex.neg_re, Complex.I_mul_re]
  linarith

/-- **The quantum Zeno effect**: the probability to find the initial state in each of `n`
measurements up to the time `t` tends to `1`. -/
theorem tendsto_survivalProbability_pow (K : Observable H) (ψ : State H) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => survivalProbability K ψ (t / n) ^ n) atTop (𝓝 1) := by
  have h0 : survivalProbability K ψ 0 = 1 := by
    have h : (propagator K 0 : Op H) = 1 := by
      rw [coe_propagator, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
    rw [survivalProbability, h, one_apply_eq_self, inner_self_eq_norm_sq_to_K, ψ.norm_vec]
    simp
  rcases eq_or_ne t 0 with rfl | ht
  · simp [h0]
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hh : Tendsto (fun n : ℕ => (t : ℝ) / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _,
      (eventually_gt_atTop 0).mono fun n hn => div_pos ht' (Nat.cast_pos.mpr hn)⟩
  have hn : Tendsto (fun n : ℕ => (n : ℝ) * ((t : ℝ) / n)) atTop (𝓝 (t : ℝ)) :=
    tendsto_const_nhds.congr' <| (eventually_gt_atTop 0).mono fun n hn => by
      dsimp only
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have hF : Tendsto (fun n : ℕ => ((t : ℝ) / n)⁻¹ • (survivalProbability K ψ (t / n) - 1)) atTop
      (𝓝 0) := by
    have h := (hasDerivAt_survivalProbability K ψ).tendsto_slope_zero_right.comp hh
    simpa only [Function.comp_def, zero_add, h0] using h
  have h := tendsto_pow_exp hh hn hF
  rwa [smul_zero, NormedSpace.exp_zero] at h

end PhysicsMath.QuantumMechanics.OpenSystems
