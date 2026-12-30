module

public import PhysicsMath.SoftMatter.PolymerDynamics.RouseStatistics

/-!
# The motion of the chain of Rouse: the centre of mass

The springs cancel in the sum over the beads, so the centre of mass is a free Brownian particle
with the diffusion constant `T/(Nζ)`.

## Physical assumptions
The model of Rouse and the independent random forces (`RouseModes.lean`,
`RouseStatistics.lean`).

## Main results
- `IsRouseMotion.centreOfMass_eq`: the centre of mass feels only the random forces
- `integral_sq_centreOfMass_sub`, `meanSquare_centreOfMass`: **`⟨Δx_cm²⟩ = 6 (T/(Nζ)) t`**

## References
- P. E. Rouse, *A Theory of the Linear Viscoelastic Properties of Dilute Solutions of Coiling
  Polymers*, J. Chem. Phys. **21**, 1272 (1953)
- M. Doi, S. F. Edwards, *The Theory of Polymer Dynamics* (Oxford, 1986)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set Finset Filter PhysicsMath.Mathematics
  intervalIntegral
open PhysicsMath.StatisticalMechanics.BrownianMotion
open scoped NNReal Topology

namespace PhysicsMath.SoftMatter.PolymerDynamics

variable {C : RouseChain} {w x : ℕ → ℝ → ℝ} {t : ℝ}

/-- The centre of mass of the chain. -/
noncomputable def centreOfMass (C : RouseChain) (x : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ n ∈ range C.beads, x n t) / C.beads

/-- **The centre of mass feels only the random forces**: the springs cancel. -/
theorem IsRouseMotion.centreOfMass_eq (h : IsRouseMotion C w x) (ht : 0 ≤ t) :
    centreOfMass C x t = centreOfMass C x 0
      + C.noiseStrength * (∑ n ∈ range C.beads, w n t) / C.beads := by
  have hcont : ∀ n ∈ range C.beads,
      IntervalIntegrable (fun s => pathLaplacian C.beads (fun m => x m s) n) volume 0 t := by
    intro n hn
    have hn' := mem_range.1 hn
    have hx : ∀ m < C.beads, ContinuousOn (x m) (uIcc 0 t) := fun m hm =>
      (h.continuousOn m hm).mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
    refine ContinuousOn.intervalIntegrable ?_
    unfold pathLaplacian
    refine ContinuousOn.add ?_ ?_
    · split_ifs with h1
      · exact (hx n hn').sub (hx _ h1)
      · exact continuousOn_const
    · split_ifs
      · exact (hx n hn').sub (hx _ (by omega))
      · exact continuousOn_const
  have hsum : ∑ n ∈ range C.beads, ∫ s in 0..t, pathLaplacian C.beads (fun m => x m s) n = 0 := by
    rw [← intervalIntegral.integral_finsetSum hcont]
    simp only [sum_pathLaplacian, intervalIntegral.integral_zero]
  have htot : ∑ n ∈ range C.beads, x n t
      = (∑ n ∈ range C.beads, x n 0) + C.noiseStrength * ∑ n ∈ range C.beads, w n t := by
    rw [Finset.sum_congr rfl fun n hn => h.eq n (mem_range.1 hn) t ht, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
  rw [centreOfMass, centreOfMass, htot, add_div]

namespace NoiseEnsemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*}
  (E : NoiseEnsemble ι P) (C : RouseChain) (e : ℕ → ι)

private theorem noiseIntegral_zero_rate (w : ℝ → ℝ) (t : ℝ) : noiseIntegral 0 w t = w t := by
  rw [noiseIntegral_eq, dampedSolution, zero_mul, sub_zero]

/-- **The mean square displacement of the centre of mass** (one component) is `2 (T/(Nζ)) t`, for
all initial positions: the centre of mass diffuses with the constant `T/(Nζ)`. -/
theorem integral_sq_centreOfMass_sub (he : Function.Injective e) (hN : C.beads ≠ 0)
    (ht : 0 ≤ t) :
    ∫ ω, (centreOfMass C (fun n s => E.beadPosition C e n s ω) t
        - centreOfMass C (fun n s => E.beadPosition C e n s ω) 0) ^ 2 ∂P
      = 2 * (C.temperature / (C.beads * C.friction)) * t := by
  classical
  have hN' : (C.beads : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h : ∀ ω, (centreOfMass C (fun n s => E.beadPosition C e n s ω) t
        - centreOfMass C (fun n s => E.beadPosition C e n s ω) 0) ^ 2
      = (C.noiseStrength / C.beads) ^ 2 * ∑ n ∈ range C.beads, ∑ m ∈ range C.beads,
          noiseIntegral 0 (path (E.force (e n)) ω) t
            * noiseIntegral 0 (path (E.force (e m)) ω) t := fun ω => by
    rw [(E.isRouseMotion C e ω).centreOfMass_eq ht, add_sub_cancel_left, ← Finset.sum_mul_sum]
    simp only [noiseIntegral_zero_rate, beadPath]
    ring
  have hint : ∀ n m, Integrable (fun ω => noiseIntegral 0 (path (E.force (e n)) ω) t
      * noiseIntegral 0 (path (E.force (e m)) ω) t) P := fun n m =>
    (E.memLp_noiseIntegral _ _ ht).integrable_mul (E.memLp_noiseIntegral _ _ ht)
  have hterm : ∀ n m, ∫ ω, noiseIntegral 0 (path (E.force (e n)) ω) t
      * noiseIntegral 0 (path (E.force (e m)) ω) t ∂P = if n = m then t else 0 := fun n m => by
    rw [E.integral_noiseIntegral_mul _ _ _ _ ht]
    simp [he.eq_iff]
  rw [MeasureTheory.integral_congr_ae (ae_of_all _ h), MeasureTheory.integral_const_mul,
    integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hint n m,
    Finset.sum_congr rfl fun n hn => by
      rw [integral_finsetSum _ fun m _ => hint n m,
        Finset.sum_congr rfl fun m _ => hterm n m, Finset.sum_ite_eq, ite_eq_left hn],
    sum_const, card_range, nsmul_eq_mul, div_pow, C.sq_noiseStrength]
  have := C.friction_pos.ne'
  field_simp

/-- **The centre of mass moves freely**: in three dimensions, with one ensemble for every
component, its mean square displacement is `6 (T/(Nζ)) t`. -/
theorem meanSquare_centreOfMass (E : Fin 3 → NoiseEnsemble ι P) (he : Function.Injective e)
    (hN : C.beads ≠ 0) (ht : 0 ≤ t) :
    ∑ i, ∫ ω, (centreOfMass C (fun n s => (E i).beadPosition C e n s ω) t
        - centreOfMass C (fun n s => (E i).beadPosition C e n s ω) 0) ^ 2 ∂P
      = 6 * (C.temperature / (C.beads * C.friction)) * t := by
  rw [Finset.sum_congr rfl fun i _ => (E i).integral_sq_centreOfMass_sub C e he hN ht,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end NoiseEnsemble

end PhysicsMath.SoftMatter.PolymerDynamics
