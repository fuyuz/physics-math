module

public import PhysicsMath.Mathematics.LatticeHeatDisplacement
public import PhysicsMath.SoftMatter.PolymerDynamics.RouseEquilibrium

/-!
# A bead in a long chain of Rouse moves like `√t`

The mean square displacement of the middle bead of a chain of `N = 2M+1` beads in equilibrium, and
its limit for a long chain,
`(6T/k) (1/2π) ∫_{-π}^{π} (1 - e^{-(k/ζ) t λ(q)})/λ(q) dq`, `λ(q) = 4 sin²(q/2)`.
For `t → ∞` it grows as `2b² √(3Tt/(πζb²))`: slower than the free diffusion `∝ t`, because the
bead drags more and more of the chain with it.

## Physical assumptions
The model of Rouse with independent random forces, started in the equilibrium of the springs
(`RouseModes.lean`, `RouseStatistics.lean`, `RouseEquilibrium.lean`). The statements are for the
middle bead, where the chain extends to both sides; the limit of the long chain is taken first
and the limit of long times second.

## Main results
- `IsEquilibriumStart.integral_sq_middleBead`: the mean square displacement in the finite chain
- `tendsto_meanSquare_middleBead`: **the limit of the long chain**
- `tendsto_meanSquare_bead_div_sqrt`: **`⟨Δx²⟩/√t → 2b² √(3T/(πζb²))`**

## Not covered
The end beads, whose mean square displacement is twice as large, and the reptation regime of
entangled chains.

## References
- M. Doi, S. F. Edwards, *The Theory of Polymer Dynamics* (Oxford, 1986)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set Filter PhysicsMath.Mathematics intervalIntegral
open PhysicsMath.StatisticalMechanics.BrownianMotion
open scoped NNReal Topology

namespace PhysicsMath.SoftMatter.PolymerDynamics

namespace NoiseEnsemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*}
  {E : NoiseEnsemble ι P} {C : RouseChain} {e : ℕ → ι} {t : ℝ}

/-- The change of the amplitude of the mode `p` in the time `t` has the mean square
`(2T/k) ∫₀^{kt/ζ} e^{-uλ_p} du`, and the changes of different modes are uncorrelated. -/
private theorem integral_amplitude_change (h : E.IsEquilibriumStart C e)
    (he : Function.Injective e) {p q : ℕ} (hp : p < C.beads) (hq : q < C.beads) (ht : 0 ≤ t) :
    ∫ ω, (E.beadAmplitude C e p t ω - E.startAmplitude C e p ω)
        * (E.beadAmplitude C e q t ω - E.startAmplitude C e q ω) ∂P
      = if p = q then 2 * C.temperature / C.spring
          * latticeKernel (C.spring * t / C.friction) (π * p / C.beads) else 0 := by
  set d : ℕ → ℝ := fun p => exp (-(C.relaxationRate p) * t) - 1 with hd
  set Y : ℕ → Ω → ℝ := fun p ω => d p * E.startAmplitude C e p ω with hY
  have hY0 : ∀ ω, Y 0 ω = 0 := fun ω => by simp [hY, hd]
  have hYL : ∀ p < C.beads, MemLp (Y p) 2 P := by
    intro p hp
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [show Y 0 = 0 from funext hY0]
      exact MemLp.zero
    · exact (h.memLp_startAmplitude hp0 hp).const_mul _
  have hYZ : ∀ p < C.beads, ∀ q, ∫ ω, Y p ω * E.modeNoise C e q t ω ∂P = 0 := by
    intro p hp q
    rcases eq_or_ne p 0 with rfl | hp0
    · simp [hY0]
    · simp only [hY, mul_assoc]
      rw [MeasureTheory.integral_const_mul, E.integral_startAmplitude_mul_modeNoise C e p q ht
        (h.memLp_startAmplitude hp0 hp).aestronglyMeasurable, mul_zero]
  have hsplit : ∀ p < C.beads, ∀ ω, E.beadAmplitude C e p t ω - E.startAmplitude C e p ω
      = Y p ω + C.noiseStrength * E.modeNoise C e p t ω := fun p hp ω => by
    rw [E.rouseAmplitude_rouseSolution_eq C e hp]
    simp only [hY, hd]
    ring
  have hZ := fun p => E.memLp_modeNoise C e p ht
  have h1 : Integrable (fun ω => Y p ω * Y q ω) P := (hYL p hp).integrable_mul (hYL q hq)
  have h2 : Integrable (fun ω => C.noiseStrength * (Y p ω * E.modeNoise C e q t ω)) P :=
    ((hYL p hp).integrable_mul (hZ q)).const_mul _
  have h3 : Integrable (fun ω => C.noiseStrength * (Y q ω * E.modeNoise C e p t ω)) P :=
    ((hYL q hq).integrable_mul (hZ p)).const_mul _
  have h4 : Integrable (fun ω => C.noiseStrength ^ 2
      * (E.modeNoise C e p t ω * E.modeNoise C e q t ω)) P :=
    ((hZ p).integrable_mul (hZ q)).const_mul _
  have hexpand : ∀ ω, (E.beadAmplitude C e p t ω - E.startAmplitude C e p ω)
        * (E.beadAmplitude C e q t ω - E.startAmplitude C e q ω)
      = Y p ω * Y q ω + C.noiseStrength * (Y p ω * E.modeNoise C e q t ω)
        + C.noiseStrength * (Y q ω * E.modeNoise C e p t ω)
        + C.noiseStrength ^ 2 * (E.modeNoise C e p t ω * E.modeNoise C e q t ω) := fun ω => by
    rw [hsplit p hp, hsplit q hq]
    ring
  have h12 := h1.add h2
  have h123 := h12.add h3
  rw [MeasureTheory.integral_congr_ae (ae_of_all _ hexpand),
    MeasureTheory.integral_add (by exact h123) h4,
    MeasureTheory.integral_add (by exact h12) h3, MeasureTheory.integral_add h1 h2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hYZ p hp, hYZ q hq,
    E.integral_modeNoise_mul_modeNoise C e he hp hq ht, mul_zero, add_zero, add_zero]
  have hYY : ∫ ω, Y p ω * Y q ω ∂P
      = d p * d q * ∫ ω, E.startAmplitude C e p ω * E.startAmplitude C e q ω ∂P := by
    have h5 : ∀ ω, Y p ω * Y q ω
        = d p * d q * (E.startAmplitude C e p ω * E.startAmplitude C e q ω) := fun ω => by
      simp only [hY]
      ring
    rw [MeasureTheory.integral_congr_ae (ae_of_all _ h5), MeasureTheory.integral_const_mul]
  rcases eq_or_ne p q with rfl | hpq
  swap
  · rw [ite_eq_right hpq, ite_eq_right hpq, hYY, mul_zero, add_zero]
    rcases eq_or_ne p 0 with rfl | hp0
    · simp [hd]
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [hd]
    rw [h.integral_startAmplitude_mul hp0 hp hq0 hq, ite_eq_right hpq, mul_zero]
  rw [ite_eq_left rfl, ite_eq_left rfl, hYY]
  have hk := C.spring_pos.ne'
  have hz := C.friction_pos.ne'
  have hN : (C.beads : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have harg : π * p / C.beads / 2 = π * p / (2 * C.beads) := by ring
  rcases eq_or_ne p 0 with rfl | hp0
  · have hI : ∫ s in 0..t, exp (-(C.relaxationRate 0) * (t - s))
        * exp (-(C.relaxationRate 0) * (t - s)) = t := by simp
    rw [hI, C.sq_noiseStrength, CharP.cast_eq_zero, mul_zero, zero_div, latticeKernel_zero]
    have h0 : d 0 = 0 := by simp [hd]
    rw [h0, zero_mul, zero_mul, zero_add]
    field_simp
  have hr := (C.relaxationRate_pos hp0 hp).ne'
  have hsin := (sin_half_angle_pos (N := C.beads) hp0 hp).ne'
  have hrc : -(4 * sin (π * p / C.beads / 2) ^ 2) * (C.spring * t / C.friction)
      = -(C.relaxationRate p) * t := by
    rw [harg, RouseChain.relaxationRate, pathEigenvalue]
    ring
  have h2r : exp (-(2 * C.relaxationRate p) * t)
      = exp (-(C.relaxationRate p) * t) * exp (-(C.relaxationRate p) * t) := by
    rw [← exp_add]
    ring_nf
  have hV : C.noiseStrength ^ 2 / (2 * C.relaxationRate p)
      = C.temperature / (C.spring * pathEigenvalue C.beads p) := by
    have := (pathEigenvalue_pos hp0 hp).ne'
    rw [C.sq_noiseStrength, RouseChain.relaxationRate]
    field_simp
  have hVal : C.temperature / (C.spring * pathEigenvalue C.beads p)
      = C.temperature / C.spring / (4 * sin (π * p / (2 * C.beads)) ^ 2) := by
    rw [pathEigenvalue, div_div]
  have hcomm : ∀ a : ℝ, C.noiseStrength ^ 2 * (a / (2 * C.relaxationRate p))
      = C.noiseStrength ^ 2 / (2 * C.relaxationRate p) * a := fun a => by ring
  rw [h.integral_startAmplitude_mul hp0 hp hp0 hp, ite_eq_left rfl, integral_decayKernel_sq hr,
    latticeKernel_eq_div _ (by rwa [harg]), hrc, harg, h2r, hcomm, hV, hVal]
  simp only [hd]
  field_simp
  ring

/-- **The mean square displacement of the middle bead** of a chain of `2M+1` beads in
equilibrium (one component):
`(2T/k) (kt/ζ + 2 ∑_{j=1}^{M} K(kt/ζ, 2πj/N)) / N`, where `K(c, q) = (1 - e^{-cλ(q)})/λ(q)`. -/
theorem IsEquilibriumStart.integral_sq_middleBead (h : E.IsEquilibriumStart C e)
    (he : Function.Injective e) {M : ℕ} (hN : C.beads = 2 * M + 1) (ht : 0 ≤ t) :
    ∫ ω, (E.beadPosition C e M t ω - E.beadPosition C e M 0 ω) ^ 2 ∂P
      = 2 * C.temperature / C.spring
        * ((C.spring * t / C.friction + 2 * ∑ j ∈ Finset.range M,
            latticeKernel (C.spring * t / C.friction) (2 * π * (j + 1) / (2 * M + 1)))
          / (2 * M + 1)) := by
  have hM : M < C.beads := by omega
  set φ : ℕ → ℝ := fun p => pathMode C.beads p M with hφ
  set D : ℕ → Ω → ℝ := fun p ω => E.beadAmplitude C e p t ω - E.startAmplitude C e p ω with hD
  have hpos : ∀ ω, E.beadPosition C e M t ω - E.beadPosition C e M 0 ω
      = ∑ p ∈ Finset.range C.beads, φ p * D p ω := by
    intro ω
    have h1 : E.beadPosition C e M t ω
        = ∑ p ∈ Finset.range C.beads, E.beadAmplitude C e p t ω * φ p :=
      (sum_pathAmplitude_mul_pathMode (fun m => E.beadPosition C e m t ω) hM).symm
    have h2 : E.beadPosition C e M 0 ω
        = ∑ p ∈ Finset.range C.beads, E.startAmplitude C e p ω * φ p := by
      unfold beadPosition
      rw [rouseSolution_zero (E.beadPath_zero e ω) hM]
      exact (sum_pathAmplitude_mul_pathMode (E.beadStart e ω) hM).symm
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by
      simp only [hD]
      ring
  have hDL : ∀ p ∈ Finset.range C.beads, MemLp (D p) 2 P := by
    intro p hp
    rw [Finset.mem_range] at hp
    have h1 : D p = fun ω => (exp (-(C.relaxationRate p) * t) - 1) * E.startAmplitude C e p ω
        + C.noiseStrength * E.modeNoise C e p t ω := by
      funext ω
      simp only [hD]
      rw [E.rouseAmplitude_rouseSolution_eq C e hp]
      ring
    have h2 : MemLp (fun ω => (exp (-(C.relaxationRate p) * t) - 1) * E.startAmplitude C e p ω)
        2 P := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · exact (h.memLp_startAmplitude hp0 hp).const_mul _
    rw [h1]
    exact h2.add ((E.memLp_modeNoise C e p ht).const_mul _)
  have hint : ∀ p ∈ Finset.range C.beads, ∀ q ∈ Finset.range C.beads,
      Integrable (fun ω => (φ p * D p ω) * (φ q * D q ω)) P :=
    fun p hp q hq => ((hDL p hp).const_mul _).integrable_mul ((hDL q hq).const_mul _)
  set K : ℕ → ℝ := fun p => latticeKernel (C.spring * t / C.friction) (π * p / C.beads) with hK
  have hsum : ∫ ω, (∑ p ∈ Finset.range C.beads, φ p * D p ω) ^ 2 ∂P
      = 2 * C.temperature / C.spring * ∑ p ∈ Finset.range C.beads, φ p ^ 2 * K p := by
    simp only [sq (∑ p ∈ Finset.range C.beads, _), Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun p hp => integrable_finsetSum _ (hint p hp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_finsetSum _ (hint p hp)]
    have hterm : ∀ q ∈ Finset.range C.beads, ∫ ω, (φ p * D p ω) * (φ q * D q ω) ∂P
        = if p = q then φ p * φ q * (2 * C.temperature / C.spring * K p) else 0 := by
      intro q hq
      simp only [mul_mul_mul_comm (φ p)]
      rw [MeasureTheory.integral_const_mul]
      simp only [hD]
      rw [integral_amplitude_change h he (Finset.mem_range.1 hp) (Finset.mem_range.1 hq) ht,
        mul_ite, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left hp]
    ring
  -- only the even modes move the middle bead
  have hN' : (C.beads : ℝ) = 2 * M + 1 := by exact_mod_cast hN
  have hcos : ∀ p : ℕ, π * p * ((M : ℝ) + 1 / 2) / C.beads = p * π / 2 := fun p => by
    have : (2 * M + 1 : ℝ) ≠ 0 := by positivity
    rw [hN']
    field_simp
  have heven : ∀ j : ℕ, φ (2 * (j + 1)) ^ 2 = 2 / C.beads := fun j => by
    have h1 : ((2 * (j + 1) : ℕ) : ℝ) * π / 2 = ((j + 1 : ℕ) : ℝ) * π := by
      push_cast
      ring
    simp only [hφ, pathMode, hcos, h1, mul_pow, cos_nat_mul_pi]
    rw [ite_eq_right (by omega), sq_sqrt (by positivity), ← pow_mul, pow_mul', neg_one_sq,
      one_pow, mul_one]
  have hodd : ∀ j : ℕ, φ (2 * j + 1) ^ 2 = 0 := fun j => by
    have h1 : ((2 * j + 1 : ℕ) : ℝ) * π / 2 = j * π + π / 2 := by
      push_cast
      ring
    simp only [hφ, pathMode, hcos, h1, cos_add_pi_div_two, sin_nat_mul_pi, neg_zero, mul_zero]
    exact zero_pow two_ne_zero
  have h0 : φ 0 ^ 2 = 1 / C.beads := by
    simp only [hφ, pathMode, ite_true, CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, cos_zero,
      mul_one]
    exact sq_sqrt (by positivity)
  have hsplit : ∀ m : ℕ, ∑ p ∈ Finset.range (2 * m + 1), φ p ^ 2 * K p
      = φ 0 ^ 2 * K 0 + ∑ j ∈ Finset.range m, 2 / C.beads * K (2 * (j + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, hodd m,
        show 2 * m + 1 + 1 = 2 * (m + 1) by ring, heven m, zero_mul, add_zero, add_assoc]
  have hK0 : K 0 = C.spring * t / C.friction := by
    simp [hK, latticeKernel_zero]
  have hKj : ∀ j : ℕ, K (2 * (j + 1))
      = latticeKernel (C.spring * t / C.friction) (2 * π * (j + 1) / (2 * M + 1)) := fun j => by
    simp only [hK, hN']
    congr 1
    push_cast
    ring
  simp only [hpos]
  rw [hsum, show Finset.range C.beads = Finset.range (2 * M + 1) by rw [hN], hsplit, h0, hK0]
  simp only [hKj, hN', ← Finset.mul_sum]
  ring

end NoiseEnsemble

open NoiseEnsemble

variable {C : RouseChain} {t : ℝ}

/-- **The bead of a long chain**: for chains of `2M+1` beads in equilibrium the mean square
displacement of the middle bead tends, for `M → ∞`, to
`(2T/k) (1/2π) ∫_{-π}^{π} (1 - e^{-(k/ζ) t λ(q)})/λ(q) dq` in each component. -/
theorem tendsto_meanSquare_middleBead {Ω : ℕ → Type*} {mΩ : ∀ M, MeasurableSpace (Ω M)}
    {P : ∀ M, Measure (Ω M)} {ι : Type*} {e : ℕ → ι} (he : Function.Injective e)
    (E : ∀ M, NoiseEnsemble ι (P M))
    (h : ∀ M, (E M).IsEquilibriumStart { C with beads := 2 * M + 1 } e) (ht : 0 ≤ t) :
    Tendsto (fun M => ∫ ω, ((E M).beadPosition { C with beads := 2 * M + 1 } e M t ω
        - (E M).beadPosition { C with beads := 2 * M + 1 } e M 0 ω) ^ 2 ∂(P M)) atTop
      (𝓝 (2 * C.temperature / C.spring * latticeDisplacement (C.spring * t / C.friction))) := by
  refine ((tendsto_latticeKernel_sum (C.spring * t / C.friction)).const_mul
    (2 * C.temperature / C.spring)).congr fun M => ?_
  rw [(h M).integral_sq_middleBead he (C := { C with beads := 2 * M + 1 }) rfl ht]
  simp only [RouseChain.spring]

/-- **The bead moves like `√t`**: the mean square displacement of a bead of the infinitely long
chain in three dimensions, `(6T/k) (1/2π) ∫ …`, divided by `√t` tends to
`2b² √(3T/(πζb²))`. -/
theorem tendsto_meanSquare_bead_div_sqrt (C : RouseChain) :
    Tendsto (fun t => 6 * C.temperature / C.spring
        * latticeDisplacement (C.spring * t / C.friction) / √t) atTop
      (𝓝 (2 * C.bondLength ^ 2
        * √(3 * C.temperature / (π * C.friction * C.bondLength ^ 2)))) := by
  have hk := C.spring_pos
  have hz := C.friction_pos
  have hr : 0 < C.spring / C.friction := div_pos hk hz
  have hlim : Tendsto (fun t => latticeDisplacement (C.spring * t / C.friction)
      / √(C.spring * t / C.friction)) atTop (𝓝 (√π)⁻¹) :=
    tendsto_latticeDisplacement_div_sqrt.comp
      (((tendsto_id.const_mul_atTop hr)).congr fun t => by
        simp only [id]
        ring)
  have h := hlim.const_mul (6 * C.temperature / C.spring * √(C.spring / C.friction))
  have hval : 6 * C.temperature / C.spring * √(C.spring / C.friction) * (√π)⁻¹
      = 2 * C.bondLength ^ 2
        * √(3 * C.temperature / (π * C.friction * C.bondLength ^ 2)) := by
    have hb := C.bondLength_pos
    have hT := C.temperature_pos
    have h1 : 6 * C.temperature / C.spring = 2 * C.bondLength ^ 2 := by
      rw [RouseChain.spring]
      field_simp
      ring
    have h2 : C.spring / C.friction / π
        = 3 * C.temperature / (π * C.friction * C.bondLength ^ 2) := by
      rw [RouseChain.spring]
      field_simp
    rw [h1, mul_assoc, ← div_eq_mul_inv, ← sqrt_div hr.le, h2]
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h1 : √(C.spring * t / C.friction) = √(C.spring / C.friction) * √t := by
    rw [← sqrt_mul hr.le]
    congr 1
    ring
  have h2 : √(C.spring / C.friction) ≠ 0 := (sqrt_pos.2 hr).ne'
  have h3 : √t ≠ 0 := (sqrt_pos.2 ht).ne'
  rw [h1]
  field_simp

end PhysicsMath.SoftMatter.PolymerDynamics
