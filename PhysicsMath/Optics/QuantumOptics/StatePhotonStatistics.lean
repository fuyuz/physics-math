module

public import PhysicsMath.Optics.QuantumOptics.PhotonStatistics

/-!
# The photon statistics of a state of the mode

For a normalized Schwartz function `f` the probabilities `|⟨n|f⟩|²` have a finite second moment,
with `⟨n⟩ = ‖a f‖²` and `⟨n(n-1)⟩ = ‖a a f‖²`.

## Physical input
The oscillator of `QuantumMechanics/HarmonicOscillator/Basic.lean` and the Born rule for the
number states.

## Main definitions
- `statePhotonStatistics o f hf`

## Main results
- `meanPhotonNumber_statePhotonStatistics`, `pairMoment_statePhotonStatistics`
-/

@[expose] public section

open SchwartzMap
open scoped InnerProductSpace SchwartzMap

namespace PhysicsMath.Optics.QuantumOptics

open QuantumMechanics.HarmonicOscillator

variable (o : Oscillator) (f : 𝓢(ℝ, ℂ))

private theorem norm_sq_inner_loweringOp (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ‖⟪eigenbasis o n, toL2 (loweringOp o g)⟫_ℂ‖ ^ 2
      = (n + 1) * ‖⟪eigenbasis o (n + 1), toL2 g⟫_ℂ‖ ^ 2 := by
  rw [eigenbasis_apply, eigenbasis_apply, inner_eigenfunction_loweringOp, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

/-- `∑ n |⟨n|f⟩|² = ‖a f‖²`. -/
theorem hasSum_mean_photonNumber :
    HasSum (fun n : ℕ => (n : ℝ) * ‖⟪eigenbasis o n, toL2 f⟫_ℂ‖ ^ 2)
      (‖toL2 (loweringOp o f)‖ ^ 2) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine ((eigenbasis o).hasSum_norm_inner_sq (toL2 (loweringOp o f))).congr_fun fun n => ?_
  rw [norm_sq_inner_loweringOp, Nat.cast_succ]

/-- `∑ n (n-1) |⟨n|f⟩|² = ‖a a f‖²`. -/
theorem hasSum_pair_photonNumber :
    HasSum (fun n : ℕ => (n : ℝ) * (n - 1) * ‖⟪eigenbasis o n, toL2 f⟫_ℂ‖ ^ 2)
      (‖toL2 (loweringOp o (loweringOp o f))‖ ^ 2) := by
  refine (hasSum_nat_add_iff' 2).mp ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_mul, sub_self, mul_zero, add_zero, sub_zero]
  refine ((eigenbasis o).hasSum_norm_inner_sq
    (toL2 (loweringOp o (loweringOp o f)))).congr_fun fun n => ?_
  rw [norm_sq_inner_loweringOp, norm_sq_inner_loweringOp]
  push_cast
  ring_nf

/-- The photon statistics of the state `f`: `p n = |⟨n|f⟩|²`. -/
noncomputable def statePhotonStatistics (hf : ‖toL2 f‖ = 1) : PhotonStatistics :=
  PhotonStatistics.ofMoments (fun n => ‖⟪eigenbasis o n, toL2 f⟫_ℂ‖ ^ 2)
    (fun _ => sq_nonneg _)
    (by
      have h := (eigenbasis o).hasSum_norm_inner_sq (toL2 f)
      rwa [hf, one_pow] at h)
    (hasSum_mean_photonNumber o f) (hasSum_pair_photonNumber o f)

/-- **The mean photon number** is `‖a f‖²`. -/
theorem meanPhotonNumber_statePhotonStatistics (hf : ‖toL2 f‖ = 1) :
    meanPhotonNumber (statePhotonStatistics o f hf) = ‖toL2 (loweringOp o f)‖ ^ 2 :=
  (hasSum_mean_photonNumber o f).tsum_eq

/-- `⟨n(n-1)⟩ = ‖a a f‖²`. -/
theorem pairMoment_statePhotonStatistics (hf : ‖toL2 f‖ = 1) :
    pairMoment (statePhotonStatistics o f hf)
      = ‖toL2 (loweringOp o (loweringOp o f))‖ ^ 2 :=
  (hasSum_pair_photonNumber o f).tsum_eq

end PhysicsMath.Optics.QuantumOptics
