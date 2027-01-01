module

public import PhysicsMath.SoftMatter.PolymerDynamics.RouseShearMoments

/-!
# The viscosity of the chain of Rouse

With the stress of the polymers as the sum over the springs, the shear stress of a sheared
solution tends to `γ̇ η` with `η = ν T ∑_p τ_p/2 = ν ζ b² (N² - 1)/36` for `ν` chains per volume:
at a fixed number `νN` of beads per volume the viscosity of long chains is proportional to their
length. The first difference of the normal stresses is positive.

## Physical assumptions
- Those of `RouseShear.lean`.
- **The stress of the polymers** (an input, after Kramers and Kirkwood):
  `σ_αβ = ν k ∑_bonds ⟨Δ_α Δ_β⟩` for `ν` chains per volume, up to an isotropic part, which does
  not enter `σ_xy` and `σ_xx - σ_yy`. The stress of the solvent is not included.

## Main definitions
- `polymerStressXY`, `polymerNormalStress`

## Main results
- `tendsto_polymerStressXY`: **the viscosity** `η = ν ζ b² (N² - 1)/36`
- `tendsto_polymerNormalStress`: the first normal stress difference, which is positive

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

namespace NoiseEnsemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*}
  (E : NoiseEnsemble ι P) (C : RouseChain) (γ : ℝ) (ex ey : ℕ → ι)

/-! ### The stress -/

/-- The sum over the springs of `⟨Δu Δv⟩` in terms of the modes. -/
private theorem sum_bonds_eq (u v : ℕ → Ω → ℝ)
    (hu : ∀ p < C.beads, MemLp (fun ω => pathAmplitude C.beads p fun n => u n ω) 2 P)
    (hv : ∀ p < C.beads, MemLp (fun ω => pathAmplitude C.beads p fun n => v n ω) 2 P) :
    ∑ m ∈ range (C.beads - 1), ∫ ω, (u (m + 1) ω - u m ω) * (v (m + 1) ω - v m ω) ∂P
      = ∑ p ∈ Finset.Ico 1 C.beads, pathEigenvalue C.beads p
        * ∫ ω, (pathAmplitude C.beads p fun n => u n ω)
          * (pathAmplitude C.beads p fun n => v n ω) ∂P := by
  have hbead : ∀ (z : ℕ → Ω → ℝ),
      (∀ p < C.beads, MemLp (fun ω => pathAmplitude C.beads p fun n => z n ω) 2 P) →
      ∀ n < C.beads, MemLp (z n) 2 P := by
    intro z hz n hn
    have h1 : z n = fun ω => ∑ p ∈ range C.beads,
        (pathAmplitude C.beads p fun m => z m ω) * pathMode C.beads p n :=
      funext fun ω => (sum_pathAmplitude_mul_pathMode (fun m => z m ω) hn).symm
    rw [h1]
    exact memLp_finsetSum _ fun p hp => by
      simpa only [mul_comm] using (hz p (Finset.mem_range.1 hp)).const_mul _
  have hint : ∀ m ∈ range (C.beads - 1), Integrable
      (fun ω => (u (m + 1) ω - u m ω) * (v (m + 1) ω - v m ω)) P := fun m hm => by
    have hm' := Finset.mem_range.1 hm
    exact ((hbead u hu (m + 1) (by omega)).sub (hbead u hu m (by omega))).integrable_mul
      ((hbead v hv (m + 1) (by omega)).sub (hbead v hv m (by omega)))
  have hpt : ∀ ω, ∑ m ∈ range (C.beads - 1), (u (m + 1) ω - u m ω) * (v (m + 1) ω - v m ω)
      = ∑ p ∈ Finset.Ico 1 C.beads, pathEigenvalue C.beads p
        * ((pathAmplitude C.beads p fun n => u n ω)
          * (pathAmplitude C.beads p fun n => v n ω)) := by
    intro ω
    rw [← sum_mul_pathLaplacian C.beads (fun n => u n ω) (fun n => v n ω),
      ← sum_pathAmplitude_mul_pathAmplitude]
    simp only [pathAmplitude_pathLaplacian]
    rw [Finset.range_eq_Ico]
    rcases Nat.eq_zero_or_pos C.beads with h0 | h0
    · simp [h0]
    rw [Finset.sum_eq_sum_Ico_succ_bot h0, pathEigenvalue_zero, zero_mul, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [← integral_finsetSum _ hint, MeasureTheory.integral_congr_ae (ae_of_all _ hpt),
    integral_finsetSum _ fun p hp => ?_]
  · exact Finset.sum_congr rfl fun p _ => MeasureTheory.integral_const_mul _ _
  · have hp' := (Finset.mem_Ico.1 hp).2
    exact ((hu p hp').integrable_mul (hv p hp')).const_mul _

/-- **The shear stress of the polymers**, `σ_xy = ν k ∑_bonds ⟨Δx Δy⟩`, for `ν` chains per
volume. -/
noncomputable def polymerStressXY (E : NoiseEnsemble ι P) (C : RouseChain) (γ : ℝ)
    (ex ey : ℕ → ι) (ν t : ℝ) : ℝ :=
  ν * C.spring * ∑ m ∈ range (C.beads - 1),
    ∫ ω, (E.shearedPosition C γ ex ey (m + 1) t ω - E.shearedPosition C γ ex ey m t ω)
      * (E.beadPosition C ey (m + 1) t ω - E.beadPosition C ey m t ω) ∂P

/-- **The first normal stress difference** of the polymers,
`σ_xx - σ_yy = ν k ∑_bonds (⟨Δx²⟩ - ⟨Δy²⟩)`. -/
noncomputable def polymerNormalStress (E : NoiseEnsemble ι P) (C : RouseChain) (γ : ℝ)
    (ex ey : ℕ → ι) (ν t : ℝ) : ℝ :=
  ν * C.spring * ∑ m ∈ range (C.beads - 1),
    ((∫ ω, (E.shearedPosition C γ ex ey (m + 1) t ω - E.shearedPosition C γ ex ey m t ω) ^ 2 ∂P)
      - ∫ ω, (E.beadPosition C ey (m + 1) t ω - E.beadPosition C ey m t ω) ^ 2 ∂P)

/-- **The viscosity of Rouse**: the shear stress tends to `γ̇ η` with
`η = ν T ∑_{p=1}^{N-1} τ_p/2 = ν ζ b² (N² - 1)/36`. At a fixed number `νN` of beads per volume it
grows like the length of a long chain. -/
theorem tendsto_polymerStressXY (h : E.IsShearStart C ex ey) (hN : C.beads ≠ 0) (ν : ℝ) :
    Tendsto (E.polymerStressXY C γ ex ey ν) atTop
        (𝓝 (γ * (ν * C.temperature * ∑ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p / 2)))
      ∧ ν * C.temperature * ∑ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p / 2
        = ν * C.friction * C.bondLength ^ 2 * ((C.beads : ℝ) ^ 2 - 1) / 36 := by
  have hb := C.bondLength_pos.ne'
  have hT := C.temperature_pos.ne'
  refine ⟨?_, ?_⟩
  swap
  · have h1 : ∀ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p / 2
        = C.friction / (2 * C.spring) * (pathEigenvalue C.beads p)⁻¹ := fun p _ => by
      rw [RouseChain.relaxationTime]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_inv_pathEigenvalue hN,
      RouseChain.spring]
    field_simp
    ring
  have hlim : Tendsto (fun t => ν * C.spring * ∑ p ∈ Finset.Ico 1 C.beads,
      pathEigenvalue C.beads p
        * ∫ ω, rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t
          * E.beadAmplitude C ey p t ω ∂P) atTop
      (𝓝 (ν * C.spring * ∑ p ∈ Finset.Ico 1 C.beads, pathEigenvalue C.beads p
        * (γ * C.relaxationTime p * C.temperature
          / (2 * (C.spring * pathEigenvalue C.beads p))))) := by
    refine (tendsto_finsetSum _ fun p hp => ?_).const_mul _
    rw [Finset.mem_Ico] at hp
    exact (tendsto_shear_xy γ h (by omega) hp.2).const_mul _
  have hval : ν * C.spring * ∑ p ∈ Finset.Ico 1 C.beads, pathEigenvalue C.beads p
        * (γ * C.relaxationTime p * C.temperature
          / (2 * (C.spring * pathEigenvalue C.beads p)))
      = γ * (ν * C.temperature * ∑ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p / 2) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_Ico] at hp
    have := (pathEigenvalue_pos (N := C.beads) (p := p) (by omega) hp.2).ne'
    have := C.spring_pos.ne'
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [polymerStressXY, sum_bonds_eq (C := C)
    (fun n ω => E.shearedPosition C γ ex ey n t ω) (fun n ω => E.beadPosition C ey n t ω)
    (fun p hp => (shear_moments γ h hp ht).1) fun p hp => (shear_moments γ h hp ht).2.1]
  rfl

/-- **The first normal stress difference** tends to `ν T γ̇² ∑_p τ_p²/2`. It is positive for
`γ̇ ≠ 0` and at least two beads. -/
theorem tendsto_polymerNormalStress (h : E.IsShearStart C ex ey) (ν : ℝ) :
    Tendsto (E.polymerNormalStress C γ ex ey ν) atTop
        (𝓝 (ν * C.temperature * γ ^ 2
          * ∑ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p ^ 2 / 2))
      ∧ (0 < ν → γ ≠ 0 → 2 ≤ C.beads → 0 < ν * C.temperature * γ ^ 2
          * ∑ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p ^ 2 / 2) := by
  refine ⟨?_, fun hν hγ hN => ?_⟩
  swap
  · refine mul_pos (mul_pos (mul_pos hν C.temperature_pos) (by positivity))
      (Finset.sum_pos (fun p hp => ?_) (Finset.nonempty_Ico.2 (by omega)))
    rw [Finset.mem_Ico] at hp
    exact div_pos (pow_pos (C.relaxationTime_pos (by omega) hp.2) 2) two_pos
  have hlim : Tendsto (fun t => ν * C.spring * ∑ p ∈ Finset.Ico 1 C.beads,
      pathEigenvalue C.beads p
        * ((∫ ω, rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t
            * rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t ∂P)
          - ∫ ω, E.beadAmplitude C ey p t ω * E.beadAmplitude C ey p t ω ∂P)) atTop
      (𝓝 (ν * C.spring * ∑ p ∈ Finset.Ico 1 C.beads, pathEigenvalue C.beads p
        * (γ ^ 2 * C.relaxationTime p ^ 2 * C.temperature
          / (2 * (C.spring * pathEigenvalue C.beads p))))) := by
    refine (tendsto_finsetSum _ fun p hp => ?_).const_mul _
    rw [Finset.mem_Ico] at hp
    exact (tendsto_shear_normal γ h (by omega) hp.2).const_mul _
  have hval : ν * C.spring * ∑ p ∈ Finset.Ico 1 C.beads, pathEigenvalue C.beads p
        * (γ ^ 2 * C.relaxationTime p ^ 2 * C.temperature
          / (2 * (C.spring * pathEigenvalue C.beads p)))
      = ν * C.temperature * γ ^ 2 * ∑ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p ^ 2 / 2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_Ico] at hp
    have := (pathEigenvalue_pos (N := C.beads) (p := p) (by omega) hp.2).ne'
    have := C.spring_pos.ne'
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hx := fun p (hp : p < C.beads) => (shear_moments γ h hp ht).1
  have hy := fun p (hp : p < C.beads) => (shear_moments γ h hp ht).2.1
  rw [polymerNormalStress, Finset.sum_sub_distrib]
  simp only [sq]
  rw [sum_bonds_eq (C := C)
    (fun n ω => E.shearedPosition C γ ex ey n t ω) (fun n ω => E.shearedPosition C γ ex ey n t ω)
    hx hx, sum_bonds_eq (C := C) (fun n ω => E.beadPosition C ey n t ω)
    (fun n ω => E.beadPosition C ey n t ω) hy hy, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun p _ => by
    rw [mul_sub]
    rfl)

end NoiseEnsemble

end PhysicsMath.SoftMatter.PolymerDynamics
