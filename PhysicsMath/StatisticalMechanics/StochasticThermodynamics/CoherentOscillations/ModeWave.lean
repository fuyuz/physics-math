module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.AffinityBound

/-!
# An oscillating mode as a cyclic wave

An oscillating mode of a single cycle, divided by the stationary distribution, is a wave that runs
around the ring in the direction of the current. In the variables of `Mathematics/CyclicWave.lean`
the weights of the sites are the stationary probabilities, and the two numbers on every bond are the
probability fluxes in the two directions.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates.

## Main results
- `SingleCycle.exists_isCyclicWave`: the wave, with its affinity and its total angle
-/

@[expose] public section

open Complex Finset

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

private theorem density_ne_zero (h : IsRelaxationMode S.rates lam v) :
    (fun i => v i / S.stationary i) ≠ 0 := fun h0 =>
  h.ne_zero (funext fun i => (div_eq_zero_iff.1 (congrFun h0 i)).resolve_right
    (ofReal_ne_zero.2 (S.stationary_pos i).ne'))

/-- The quotients of `v / π` have the same argument as the quotients of `v`. -/
private theorem arg_bondRatio_density (i : ZMod N) :
    arg (bondRatio (fun i => v i / S.stationary i) i) = arg (v (i + 1) / v i) := by
  have h1 := S.stationary_pos i
  have h2 := S.stationary_pos (i + 1)
  rw [bondRatio, ← arg_ofReal_mul (div_pos h1 h2) (v (i + 1) / v i)]
  congr 1
  have h3 := ofReal_ne_zero.2 h1.ne'
  have h4 := ofReal_ne_zero.2 h2.ne'
  push_cast
  field_simp

/-- **An oscillating mode is a cyclic wave** that runs in the direction of the current. Its weights
add up to one, its affinity is the affinity of the ring, and it turns by the angle `2π |W|`. -/
theorem exists_isCyclicWave (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im) :
    ∃ (F G m : ZMod N → ℝ) (u : ZMod N → ℂ), IsCyclicWave F G m |S.current| lam u ∧ ∑ i, m i = 1
      ∧ ∑ i, Real.log (F i / G i) = |S.affinity|
      ∧ ∑ i, arg (bondRatio u i) = 2 * Real.pi * |windingNumber v| := by
  have h2π := Real.two_pi_pos
  have hsum := S.isDistribution_stationary.sum_eq_one
  have hsign := (S.exists_slopeCycle h him).2.1
  have hW : ∑ i, arg (v (i + 1) / v i) = 2 * Real.pi * windingNumber v := by
    rw [windingNumber, mul_div_cancel₀ _ h2π.ne']
  rcases lt_or_gt_of_ne (S.current_ne_zero h him.ne') with hJ | hJ
  · have hA : S.affinity ≤ 0 := not_lt.1 fun h0 => hJ.not_gt (S.current_pos_iff.2 h0)
    refine ⟨fun i => S.stationary (i + 1) * S.b i, fun i => S.stationary i * S.a i, S.stationary,
      fun i => v i / S.stationary i, ?_, hsum, ?_, ?_⟩
    · rw [abs_of_neg hJ]
      exact ⟨fun i => mul_pos (S.stationary_pos _) (S.b_pos i),
        fun i => mul_pos (S.stationary_pos i) (S.a_pos i), S.stationary_pos, neg_pos.2 hJ,
        fun i => by rw [← S.stationary_mul_sub i]; ring, him, S.density_ne_zero h,
        fun i => by rw [← S.density_eq h i]; ring⟩
    · rw [abs_of_nonpos hA, S.affinity_eq_sum_log_flux, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [← Real.log_inv, inv_div]
    · rw [sum_congr rfl fun i _ => S.arg_bondRatio_density i, hW,
        abs_of_pos (pos_of_mul_neg_left hsign hJ.le)]
  · have hA := S.current_pos_iff.1 hJ
    have hw : IsCyclicWave (fun i => S.stationary (-1 - i) * S.a (-1 - i))
        (fun i => S.stationary (-1 - i + 1) * S.b (-1 - i)) (fun i => S.stationary (-i)) S.current
        lam fun i => v (-i) / S.stationary (-i) :=
      ⟨fun i => mul_pos (S.stationary_pos _) (S.a_pos _),
        fun i => mul_pos (S.stationary_pos _) (S.b_pos _), fun i => S.stationary_pos _, hJ,
        fun i => S.stationary_mul_sub _, him,
        fun h0 => S.density_ne_zero h (funext fun i => by simpa using congrFun h0 (-i)),
        fun i => by
          have h1 := S.density_eq h (-1 - (i + 1))
          have e1 : -1 - (i + 1) + 1 = -(i + 1) := by ring
          have e2 : -(i + 1) + 1 = -i := by ring
          have e3 : -(i + 1 + 1) = -1 - (i + 1) := by ring
          have e4 : -1 - i = -(i + 1) := by ring
          rw [e1, e2] at h1
          rw [e3, e4, e2, ← h1]
          ring⟩
    refine ⟨_, _, _, _, by rw [abs_of_pos hJ]; exact hw, ?_, ?_, ?_⟩
    · rw [← hsum]
      exact Equiv.sum_comp (Equiv.neg (ZMod N)) S.stationary
    · rw [abs_of_pos hA, S.affinity_eq_sum_log_flux]
      exact Equiv.sum_comp (Equiv.subLeft (-1 : ZMod N)) fun i =>
        Real.log (S.stationary i * S.a i / (S.stationary (i + 1) * S.b i))
    · have key : ∀ i : ZMod N, arg (bondRatio (fun i => v (-i) / S.stationary (-i)) i)
          = -arg (v (-1 - i + 1) / v (-1 - i)) := fun i => by
        have h1 := hw.bondRatio_im_pos i
        have h2 : arg (bondRatio (fun i => v (-i) / S.stationary (-i)) i) ≠ Real.pi := fun h3 =>
          h1.ne' (arg_eq_pi_iff.1 h3).2
        have e1 : -1 - i = -(i + 1) := by ring
        have e2 : -(i + 1) + 1 = -i := by ring
        rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero, e1,
          ← S.arg_bondRatio_density, bondRatio, bondRatio, ← inv_div, arg_inv, e2]
        rw [bondRatio] at h2
        rw [ite_eq_right h2]
      have h1 := Equiv.sum_comp (Equiv.subLeft (-1 : ZMod N)) fun i => arg (v (i + 1) / v i)
      simp only [Equiv.subLeft_apply] at h1
      rw [sum_congr rfl fun i _ => key i, sum_neg_distrib, h1, hW,
        abs_of_neg (neg_of_mul_neg_left hsign hJ.le)]
      ring

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
