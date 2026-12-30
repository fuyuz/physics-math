module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PhysicsMath.Mathematics.BrownianMotionExistence
public import PhysicsMath.SoftMatter.PolymerDynamics.RouseStatistics

/-!
# The motion of the chain of Rouse: centre of mass and end-to-end vector

The springs cancel in the sum over the beads, so the centre of mass is a free Brownian particle
with the diffusion constant `T/(Nζ)`. In the equilibrium of the springs the end-to-end vector
`R = x_{N-1} - x_0` has the correlation function
`⟨R(0)·R(t)⟩ = 3 ∑_{p odd} (2T/(Nk)) cot²(πp/(2N)) e^{-t/τ_p}`, which is `(N-1) b²` at `t = 0`.
The longest relaxation time grows like `N²`.

## Physical assumptions
- The model of Rouse and the independent random forces (`RouseModes.lean`,
  `RouseStatistics.lean`).
- **The equilibrium start** (`IsEquilibriumStart`): the bonds are uncorrelated and each has the
  mean square `T/k = b²/3` per component, as in the Boltzmann distribution of the springs, and
  they are independent of the later random forces. The position of the chain as a whole is left
  open.

## Main results
- `IsRouseMotion.centreOfMass_eq`: the centre of mass feels only the random forces
- `integral_sq_centreOfMass_sub`, `meanSquare_centreOfMass`: **`⟨Δx_cm²⟩ = 6 (T/(Nζ)) t`**
- `integral_bond_mul_bond`: the equilibrium of the bonds persists
- `integral_endToEnd_mul_endToEnd`, `correlation_endToEnd`: **the correlation of the end-to-end
  vector**
- `tendsto_relaxationTime_one`: **`τ_1/N² → ζb²/(3π²T)`**
- `exists_isEquilibriumStart`: the assumptions are satisfiable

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

/-! ### The equilibrium of the springs -/

/-- The bond `m` of the initial positions, `x_{m+1} - x_m`. -/
def startBond (m : ℕ) (ω : Ω) : ℝ := E.beadStart e ω (m + 1) - E.beadStart e ω m

/-- **The chain starts in the equilibrium of the springs**: the bonds are uncorrelated, with the
mean square `b²/3` in each component. -/
structure IsEquilibriumStart : Prop where
  memLp : ∀ m < C.beads - 1, MemLp (E.startBond e m) 2 P
  integral_mul : ∀ m < C.beads - 1, ∀ m' < C.beads - 1,
    ∫ ω, E.startBond e m ω * E.startBond e m' ω ∂P
      = if m = m' then C.bondLength ^ 2 / 3 else 0

private theorem temperature_div_spring : C.temperature / C.spring = C.bondLength ^ 2 / 3 := by
  have := C.temperature_pos.ne'
  have := C.bondLength_pos.ne'
  rw [RouseChain.spring]
  field_simp

variable {E C e}

private theorem startAmplitude_eq_sum_bond {p : ℕ} (hp : p ≠ 0) (hpN : p < C.beads) (ω : Ω) :
    E.startAmplitude C e p ω = (pathEigenvalue C.beads p)⁻¹
      * ∑ m ∈ range (C.beads - 1),
        (pathMode C.beads p (m + 1) - pathMode C.beads p m) * E.startBond e m ω := by
  unfold startBond
  rw [← pathEigenvalue_mul_pathAmplitude,
    inv_mul_cancel_left₀ (pathEigenvalue_pos hp hpN).ne']
  rfl

theorem IsEquilibriumStart.memLp_startAmplitude (h : E.IsEquilibriumStart C e) {p : ℕ}
    (hp : p ≠ 0) (hpN : p < C.beads) : MemLp (E.startAmplitude C e p) 2 P := by
  rw [show E.startAmplitude C e p = fun ω => _ from funext (startAmplitude_eq_sum_bond hp hpN)]
  exact (memLp_finsetSum _ fun m hm => (h.memLp m (mem_range.1 hm)).const_mul _).const_mul _

/-- **Equipartition between the modes**: `⟨a_p a_q⟩ = δ_pq T/(kλ_p)`. -/
theorem IsEquilibriumStart.integral_startAmplitude_mul (h : E.IsEquilibriumStart C e) {p q : ℕ}
    (hp : p ≠ 0) (hpN : p < C.beads) (hq : q ≠ 0) (hqN : q < C.beads) :
    ∫ ω, E.startAmplitude C e p ω * E.startAmplitude C e q ω ∂P
      = if p = q then C.temperature / (C.spring * pathEigenvalue C.beads p) else 0 := by
  set d : ℕ → ℕ → ℝ := fun p m => pathMode C.beads p (m + 1) - pathMode C.beads p m with hd
  have hint : ∀ m ∈ range (C.beads - 1), ∀ m' ∈ range (C.beads - 1),
      Integrable (fun ω => (d p m * E.startBond e m ω) * (d q m' * E.startBond e m' ω)) P :=
    fun m hm m' hm' => ((h.memLp m (mem_range.1 hm)).const_mul _).integrable_mul
      ((h.memLp m' (mem_range.1 hm')).const_mul _)
  have hsum : ∫ ω, (∑ m ∈ range (C.beads - 1), d p m * E.startBond e m ω)
        * (∑ m' ∈ range (C.beads - 1), d q m' * E.startBond e m' ω) ∂P
      = C.bondLength ^ 2 / 3 * ∑ m ∈ range (C.beads - 1), d p m * d q m := by
    simp only [Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun m hm => integrable_finsetSum _ (hint m hm), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finsetSum _ (hint m hm)]
    have hterm : ∀ m' ∈ range (C.beads - 1),
        ∫ ω, (d p m * E.startBond e m ω) * (d q m' * E.startBond e m' ω) ∂P
          = if m = m' then C.bondLength ^ 2 / 3 * (d p m * d q m') else 0 := fun m' hm' => by
      simp only [mul_mul_mul_comm (d p m)]
      rw [MeasureTheory.integral_const_mul,
        h.integral_mul m (mem_range.1 hm) m' (mem_range.1 hm'), mul_ite, mul_zero,
        mul_comm (d p m * d q m')]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left hm]
  simp only [startAmplitude_eq_sum_bond hp hpN, startAmplitude_eq_sum_bond hq hqN,
    mul_mul_mul_comm (pathEigenvalue C.beads p)⁻¹]
  rw [MeasureTheory.integral_const_mul, hsum, sum_bond_pathMode hpN hqN]
  split_ifs with hpq
  · subst hpq
    have := (pathEigenvalue_pos hp hpN).ne'
    have := C.spring_pos.ne'
    rw [mul_comm C.spring, ← div_div, div_right_comm, temperature_div_spring]
    field_simp
  · rw [mul_zero, mul_zero]

/-- A difference of two beads in terms of the amplitudes; the mode `p = 0` drops out. -/
private theorem rouseSolution_sub {y : ℕ → ℝ} {w : ℕ → ℝ → ℝ} {m n : ℕ} (hm : m < C.beads)
    (hn : n < C.beads) (hw : ∀ n, Continuous (w n)) (hw0 : ∀ n, w n 0 = 0) :
    rouseSolution C y w m t - rouseSolution C y w n t
      = ∑ p ∈ (range C.beads).erase 0, (pathMode C.beads p m - pathMode C.beads p n)
          * rouseAmplitude C p (rouseSolution C y w) t := by
  have h := isRouseMotion_rouseSolution (C := C) (y := y) hw hw0
  have hsum : ∀ j < C.beads, rouseSolution C y w j t
      = ∑ p ∈ range C.beads, rouseAmplitude C p (rouseSolution C y w) t * pathMode C.beads p j :=
    fun j hj => (sum_pathAmplitude_mul_pathMode (fun k => rouseSolution C y w k t) hj).symm
  have h0 : pathMode C.beads 0 m - pathMode C.beads 0 n = 0 := by simp [pathMode]
  rw [hsum m hm, hsum n hn, ← Finset.sum_sub_distrib, Finset.sum_erase]
  · exact Finset.sum_congr rfl fun p _ => by ring
  · rw [h0, zero_mul]

private theorem integral_sum_mul_sum {S : Finset ℕ} (c c' : ℕ → ℝ) {X Y : ℕ → Ω → ℝ}
    (hX : ∀ p ∈ S, MemLp (X p) 2 P) (hY : ∀ p ∈ S, MemLp (Y p) 2 P) :
    ∫ ω, (∑ p ∈ S, c p * X p ω) * (∑ q ∈ S, c' q * Y q ω) ∂P
      = ∑ p ∈ S, ∑ q ∈ S, c p * c' q * ∫ ω, X p ω * Y q ω ∂P := by
  have hint : ∀ p ∈ S, ∀ q ∈ S, Integrable (fun ω => (c p * X p ω) * (c' q * Y q ω)) P :=
    fun p hp q hq => ((hX p hp).const_mul _).integrable_mul ((hY q hq).const_mul _)
  simp only [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun p hp => integrable_finsetSum _ (hint p hp)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum _ (hint p hp)]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [mul_mul_mul_comm (c p)]
  exact MeasureTheory.integral_const_mul _ _

/-- **The equilibrium of the springs persists**: at every time the bonds are uncorrelated with the
mean square `b²/3`. -/
theorem IsEquilibriumStart.integral_bond_mul_bond (h : E.IsEquilibriumStart C e)
    (he : Function.Injective e) {m m' : ℕ} (hm : m < C.beads - 1) (hm' : m' < C.beads - 1)
    (ht : 0 ≤ t) :
    ∫ ω, (E.beadPosition C e (m + 1) t ω - E.beadPosition C e m t ω)
        * (E.beadPosition C e (m' + 1) t ω - E.beadPosition C e m' t ω) ∂P
      = if m = m' then C.bondLength ^ 2 / 3 else 0 := by
  set S := (range C.beads).erase 0 with hS
  have hmem : ∀ p ∈ S, p ≠ 0 ∧ p < C.beads := fun p hp => by
    rw [hS, mem_erase, Finset.mem_range] at hp
    exact hp
  have hdiff : ∀ j < C.beads - 1, ∀ s, 0 ≤ s → ∀ ω,
      E.beadPosition C e (j + 1) s ω - E.beadPosition C e j s ω
        = ∑ p ∈ S, (pathMode C.beads p (j + 1) - pathMode C.beads p j)
          * E.beadAmplitude C e p s ω := fun j hj s _ ω =>
    rouseSolution_sub (by omega) (by omega) (E.continuous_beadPath e ω)
      (E.beadPath_zero e ω)
  have hmomt : ∀ s, 0 ≤ s → ∫ ω, (E.beadPosition C e (m + 1) s ω - E.beadPosition C e m s ω)
        * (E.beadPosition C e (m' + 1) s ω - E.beadPosition C e m' s ω) ∂P
      = ∑ p ∈ S, ∑ q ∈ S, (pathMode C.beads p (m + 1) - pathMode C.beads p m)
          * (pathMode C.beads q (m' + 1) - pathMode C.beads q m')
          * ∫ ω, E.beadAmplitude C e p s ω * E.beadAmplitude C e q s ω ∂P := fun s hs => by
    rw [MeasureTheory.integral_congr_ae (ae_of_all _ fun ω => by rw [hdiff m hm s hs, hdiff m' hm' s hs])]
    have hL : ∀ p ∈ S, MemLp (E.beadAmplitude C e p s) 2 P := fun p hp =>
      E.memLp_beadAmplitude (hmem p hp).2 hs
        (h.memLp_startAmplitude (hmem p hp).1 (hmem p hp).2)
    exact integral_sum_mul_sum _ _ hL hL
  have h0 : ∀ j < C.beads - 1, ∀ ω,
      E.beadPosition C e (j + 1) 0 ω - E.beadPosition C e j 0 ω = E.startBond e j ω := by
    intro j hj ω
    unfold beadPosition startBond
    rw [rouseSolution_zero (E.beadPath_zero e ω) (by omega),
      rouseSolution_zero (E.beadPath_zero e ω) (by omega)]
  have hstart : ∀ p ∈ S, ∀ ω, E.beadAmplitude C e p 0 ω = E.startAmplitude C e p ω := by
    intro p hp ω
    rw [E.rouseAmplitude_rouseSolution_eq C e (hmem p hp).2]
    have : E.modeNoise C e p 0 ω = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [noiseIntegral_eq]
      simp [dampedSolution, expConvolution, E.beadPath_zero]
    rw [this, mul_zero, exp_zero, one_mul, mul_zero, add_zero]
  have hconst : ∀ p ∈ S, ∀ q ∈ S,
      ∫ ω, E.beadAmplitude C e p t ω * E.beadAmplitude C e q t ω ∂P
        = ∫ ω, E.beadAmplitude C e p 0 ω * E.beadAmplitude C e q 0 ω ∂P := by
    intro p hp q hq
    obtain ⟨hp0, hpN⟩ := hmem p hp
    obtain ⟨hq0, hqN⟩ := hmem q hq
    have h00 : ∫ ω, E.beadAmplitude C e p 0 ω * E.beadAmplitude C e q 0 ω ∂P
        = ∫ ω, E.startAmplitude C e p ω * E.startAmplitude C e q ω ∂P :=
      MeasureTheory.integral_congr_ae (ae_of_all _ fun ω => by
        simp only [hstart p hp, hstart q hq])
    rw [h00, E.integral_beadAmplitude_mul_beadAmplitude he hpN hqN ht
        (h.memLp_startAmplitude hp0 hpN) (h.memLp_startAmplitude hq0 hqN),
      h.integral_startAmplitude_mul hp0 hpN hq0 hqN]
    split_ifs with hpq
    · subst hpq
      have hr := (C.relaxationRate_pos hp0 hpN).ne'
      have hl := (pathEigenvalue_pos hp0 hpN).ne'
      have hk := C.spring_pos.ne'
      have hz := C.friction_pos.ne'
      have h2 : exp (-(2 * C.relaxationRate p) * t)
          = exp (-(C.relaxationRate p) * t) * exp (-(C.relaxationRate p) * t) := by
        rw [← exp_add]
        ring_nf
      have h3 : C.noiseStrength ^ 2 / (2 * C.relaxationRate p)
          = C.temperature / (C.spring * pathEigenvalue C.beads p) := by
        rw [C.sq_noiseStrength, RouseChain.relaxationRate]
        field_simp
      rw [integral_decayKernel_sq hr, h2, ← h3]
      ring
    · rw [mul_zero, add_zero]
  rw [hmomt t ht,
    Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => by rw [hconst p hp q hq],
    ← hmomt 0 le_rfl,
    MeasureTheory.integral_congr_ae (μ := P) (g := fun ω => E.startBond e m ω * E.startBond e m' ω)
      (ae_of_all _ fun ω => by rw [h0 m hm, h0 m' hm']),
    h.integral_mul m hm m' hm']

/-- The end-to-end vector (one component) of the random chain. -/
noncomputable def endToEndAt (E : NoiseEnsemble ι P) (C : RouseChain) (e : ℕ → ι) (t : ℝ)
    (ω : Ω) : ℝ :=
  E.beadPosition C e (C.beads - 1) t ω - E.beadPosition C e 0 t ω

/-- **The correlation function of the end-to-end vector** (one component):
`⟨R(0) R(t)⟩ = ∑_{p odd} (2T/(Nk)) cot²(πp/(2N)) e^{-t/τ_p}`. -/
theorem IsEquilibriumStart.integral_endToEnd_mul_endToEnd (h : E.IsEquilibriumStart C e)
    (hN : C.beads ≠ 0) (ht : 0 ≤ t) :
    ∫ ω, E.endToEndAt C e 0 ω * E.endToEndAt C e t ω ∂P
      = ∑ p ∈ (range C.beads).filter Odd,
        2 * C.temperature / (C.beads * C.spring) * cot (π * p / (2 * C.beads)) ^ 2
          * exp (-t / C.relaxationTime p) := by
  set S := (range C.beads).erase 0 with hS
  have hmem : ∀ p ∈ S, p ≠ 0 ∧ p < C.beads := fun p hp => by
    rw [hS, mem_erase, Finset.mem_range] at hp
    exact hp
  set c : ℕ → ℝ := fun p => pathMode C.beads p (C.beads - 1) - pathMode C.beads p 0 with hc
  have hdiff : ∀ s, 0 ≤ s → ∀ ω,
      E.endToEndAt C e s ω = ∑ p ∈ S, c p * E.beadAmplitude C e p s ω := fun s _ ω =>
    rouseSolution_sub (by omega) (by omega) (E.continuous_beadPath e ω)
      (E.beadPath_zero e ω)
  have hstart : ∀ ω, E.endToEndAt C e 0 ω = ∑ p ∈ S, c p * E.startAmplitude C e p ω := by
    intro ω
    rw [hdiff 0 le_rfl]
    refine Finset.sum_congr rfl fun p hp => ?_
    have : E.modeNoise C e p 0 ω = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [noiseIntegral_eq]
      simp [dampedSolution, expConvolution, E.beadPath_zero]
    rw [E.rouseAmplitude_rouseSolution_eq C e (hmem p hp).2, this, mul_zero, exp_zero, one_mul,
      mul_zero, add_zero]
  have hL : ∀ p ∈ S, MemLp (E.startAmplitude C e p) 2 P := fun p hp =>
    h.memLp_startAmplitude (hmem p hp).1 (hmem p hp).2
  rw [MeasureTheory.integral_congr_ae (ae_of_all _ fun ω => by rw [hstart, hdiff t ht]),
    integral_sum_mul_sum c c hL fun p hp =>
      E.memLp_beadAmplitude (hmem p hp).2 ht (hL p hp)]
  have hterm : ∀ p ∈ S, ∑ q ∈ S, c p * c q
        * ∫ ω, E.startAmplitude C e p ω * E.beadAmplitude C e q t ω ∂P
      = c p ^ 2 * (C.temperature / (C.spring * pathEigenvalue C.beads p)
          * exp (-t / C.relaxationTime p)) := by
    intro p hp
    obtain ⟨hp0, hpN⟩ := hmem p hp
    have h1 : ∀ q ∈ S, c p * c q
          * ∫ ω, E.startAmplitude C e p ω * E.beadAmplitude C e q t ω ∂P
        = if p = q then c p * c q * (C.temperature / (C.spring * pathEigenvalue C.beads p)
            * exp (-(C.relaxationRate q) * t)) else 0 := by
      intro q hq
      obtain ⟨hq0, hqN⟩ := hmem q hq
      rw [E.integral_startAmplitude_mul_beadAmplitude hqN ht (hL p hp) (hL q hq),
        h.integral_startAmplitude_mul hp0 hpN hq0 hqN]
      split_ifs <;> ring
    have h2 : -(C.relaxationRate p) * t = -t / C.relaxationTime p := by
      rw [C.relaxationRate_eq_inv]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq, ite_eq_left hp, h2, sq]
  rw [Finset.sum_congr rfl hterm]
  have hfil : (range C.beads).filter Odd = S.filter Odd := by
    ext p
    simp only [hS, mem_filter, mem_erase]
    exact ⟨fun h => ⟨⟨h.2.pos.ne', h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [hfil, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp0, hpN⟩ := hmem p hp
  have hcp : c p = if Even p then 0
      else -2 * √(2 / C.beads) * cos (π * p / (2 * C.beads)) := pathMode_end_sub hp0 hN
  split_ifs with hodd
  · rw [hcp, ite_eq_right (Nat.not_even_iff_odd.2 hodd), mul_pow, mul_pow,
      sq_sqrt (by positivity), cot_eq_cos_div_sin, pathEigenvalue]
    have := (sin_half_angle_pos hp0 hpN).ne'
    have := C.spring_pos.ne'
    have : (C.beads : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    field_simp
    ring
  · rw [hcp, ite_eq_left (Nat.not_odd_iff_even.1 hodd), zero_pow two_ne_zero, zero_mul]

/-- At equal times the mean square of the end-to-end vector is `(N-1) b²/3` per component. -/
theorem IsEquilibriumStart.integral_sq_endToEnd (h : E.IsEquilibriumStart C e)
    (hN : C.beads ≠ 0) :
    ∫ ω, E.endToEndAt C e 0 ω ^ 2 ∂P = ((C.beads : ℝ) - 1) * (C.bondLength ^ 2 / 3) := by
  have h1 : ∀ ω, E.endToEndAt C e 0 ω = ∑ m ∈ range (C.beads - 1), E.startBond e m ω := by
    intro ω
    unfold endToEndAt beadPosition
    rw [rouseSolution_zero (E.beadPath_zero e ω) (by omega),
      rouseSolution_zero (E.beadPath_zero e ω) (by omega)]
    exact (Finset.sum_range_sub (E.beadStart e ω) _).symm
  have h2 := integral_sum_mul_sum (P := P) (S := range (C.beads - 1)) (fun _ => 1) (fun _ => 1)
    (X := E.startBond e) (Y := E.startBond e) (fun m hm => h.memLp m (mem_range.1 hm))
    fun m hm => h.memLp m (mem_range.1 hm)
  simp only [one_mul] at h2
  have h3 : ∀ m ∈ range (C.beads - 1), ∑ m' ∈ range (C.beads - 1),
      ∫ ω, E.startBond e m ω * E.startBond e m' ω ∂P = C.bondLength ^ 2 / 3 := fun m hm => by
    rw [Finset.sum_congr rfl fun m' hm' =>
      h.integral_mul m (mem_range.1 hm) m' (mem_range.1 hm'), Finset.sum_ite_eq, ite_eq_left hm]
  simp only [h1, sq]
  rw [h2, Finset.sum_congr rfl h3, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN), Nat.cast_one]
  ring

end NoiseEnsemble

open NoiseEnsemble

/-- **The correlation function of the end-to-end vector** in three dimensions:
`⟨R(0)·R(t)⟩ = 3 ∑_{p odd} (2T/(Nk)) cot²(πp/(2N)) e^{-t/τ_p}`, and `⟨R²⟩ = (N-1) b²`. -/
theorem correlation_endToEnd {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*}
    {E : Fin 3 → NoiseEnsemble ι P} {e : ℕ → ι} (h : ∀ i, (E i).IsEquilibriumStart C e)
    (hN : C.beads ≠ 0) (ht : 0 ≤ t) :
    ∑ i, ∫ ω, (E i).endToEndAt C e 0 ω * (E i).endToEndAt C e t ω ∂P
        = 3 * ∑ p ∈ (range C.beads).filter Odd,
          2 * C.temperature / (C.beads * C.spring) * cot (π * p / (2 * C.beads)) ^ 2
            * exp (-t / C.relaxationTime p)
      ∧ ∑ i, ∫ ω, (E i).endToEndAt C e 0 ω ^ 2 ∂P
        = ((C.beads : ℝ) - 1) * C.bondLength ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl fun i _ => (h i).integral_endToEnd_mul_endToEnd hN ht,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · rw [Finset.sum_congr rfl fun i _ => (h i).integral_sq_endToEnd hN,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- **The longest relaxation time grows like the square of the length of the chain**:
`τ_1/N² → ζb²/(3π²T)`. -/
theorem tendsto_relaxationTime_one (C : RouseChain) :
    Tendsto (fun N : ℕ => ({ C with beads := N } : RouseChain).relaxationTime 1 / (N : ℝ) ^ 2)
      atTop (𝓝 (C.friction * C.bondLength ^ 2 / (3 * π ^ 2 * C.temperature))) := by
  have h0 : Tendsto (fun N : ℕ => π / (2 * N)) atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (π / 2))).congr fun N => by ring
  have hs : Tendsto (fun N : ℕ => sinc (π / (2 * N))) atTop (𝓝 1) := by
    have := (continuous_sinc.tendsto 0).comp h0
    rwa [sinc_zero] at this
  have hlim : Tendsto (fun N : ℕ => C.friction / (C.spring * π ^ 2 * sinc (π / (2 * N)) ^ 2))
      atTop (𝓝 (C.friction / (C.spring * π ^ 2 * 1 ^ 2))) :=
    tendsto_const_nhds.div ((hs.pow 2).const_mul _)
      (by
        have := C.spring_pos
        positivity)
  have hval : C.friction / (C.spring * π ^ 2 * 1 ^ 2)
      = C.friction * C.bondLength ^ 2 / (3 * π ^ 2 * C.temperature) := by
    have := C.temperature_pos.ne'
    have := C.bondLength_pos.ne'
    rw [RouseChain.spring]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hx : π / (2 * N) ≠ 0 := div_ne_zero pi_ne_zero (mul_ne_zero two_ne_zero hN')
  have hk : ({ C with beads := N } : RouseChain).spring = C.spring := by
    simp only [RouseChain.spring]
  have hl : pathEigenvalue N 1 = (π / N) ^ 2 * sinc (π / (2 * N)) ^ 2 := by
    rw [pathEigenvalue, sinc_of_ne_zero hx, Nat.cast_one, mul_one]
    field_simp
    ring
  simp only [RouseChain.relaxationTime, hk, hl]
  field_simp

/-- Independence is preserved under composition with a measure preserving map. -/
private theorem iIndepFun_comp_measurePreserving {α β ι γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {g : α → β}
    {X : ι → β → γ} (hg : MeasurePreserving g μ ν) (h : iIndepFun X ν)
    (hX : ∀ i, Measurable (X i)) : iIndepFun (fun i ω => X i (g ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmeas : ∀ i ∈ S, MeasurableSet (X i ⁻¹' sets i) := fun i hi => hX i (hsets i hi)
  have hpre : ∀ i, (fun ω => X i (g ω)) ⁻¹' sets i = g ⁻¹' (X i ⁻¹' sets i) := fun _ => rfl
  simp only [hpre, ← preimage_iInter₂]
  rw [hg.measure_preimage (S.measurableSet_biInter hmeas).nullMeasurableSet,
    h.measure_inter_preimage_eq_mul S hsets,
    Finset.prod_congr rfl fun i hi => hg.measure_preimage (hmeas i hi).nullMeasurableSet]

/-- **The equilibrium start is satisfiable**: there are independent random forces and independent
initial bonds with the mean square `b²/3`. -/
theorem exists_isEquilibriumStart (C : RouseChain) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E : NoiseEnsemble ℕ P),
      E.IsEquilibriumStart C id := by
  obtain ⟨Ω, _, μ, B, hμ, hB, hm, hc, h0⟩ := exists_brownian
  set v : ℝ≥0 := (C.bondLength ^ 2 / 3).toNNReal with hv
  set Q : Measure (ℕ → Ω) := Measure.infinitePi fun _ => μ with hQ
  set G : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 v with hG
  have hev : ∀ n, MeasurePreserving (fun ω : (ℕ → Ω) × (ℕ → ℝ) => ω.1 n) (Q.prod G) μ :=
    fun n => (measurePreserving_eval_infinitePi (fun _ => μ) n).comp measurePreserving_fst
  have hg : ∀ n, HasLaw (fun ω : (ℕ → Ω) × (ℕ → ℝ) => ω.2 n) (gaussianReal 0 v) (Q.prod G) :=
    fun n => ((measurePreserving_eval_infinitePi (fun _ => gaussianReal 0 v) n).comp
      measurePreserving_snd).hasLaw
  have hpath : Measurable fun ω t => B t ω := Measurable.of_eval hm
  have hgL : ∀ n, MemLp (fun ω : (ℕ → Ω) × (ℕ → ℝ) => ω.2 n) 2 (Q.prod G) := fun n => by
    have h2 : MemLp (id : ℝ → ℝ) 2 ((Q.prod G).map fun ω => ω.2 n) := by
      rw [(hg n).map_eq]
      exact memLp_id_gaussianReal 2
    exact h2.comp_of_map (hg n).aemeasurable
  have hind : iIndepFun (fun n (ω : (ℕ → Ω) × (ℕ → ℝ)) t => B t (ω.1 n)) (Q.prod G) :=
    iIndepFun_comp_measurePreserving (X := fun n (ω : ℕ → Ω) t => B t (ω n))
      measurePreserving_fst
      (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ ω t => B t ω) fun _ => hpath)
      fun n => hpath.comp (measurable_pi_apply n)
  let E : NoiseEnsemble ℕ (Q.prod G) :=
    { force := fun n t ω => B t (ω.1 n)
      start := fun n ω => ∑ m ∈ range n, ω.2 m
      isRandomForce := fun n =>
        { brownian :=
            { toIsPreBrownianReal :=
                ⟨fun I => (hB.toIsPreBrownianReal.hasLaw I).comp (hev n).hasLaw⟩
              cont := ae_of_all _ fun ω => hc _ }
          measurable := fun t => (hm t).comp (hev n).measurable
          continuous := fun ω => hc _
          start := fun ω => h0 _ }
      independent := hind
      aemeasurable_start := fun n => (by fun_prop : Measurable fun ω : (ℕ → Ω) × (ℕ → ℝ) =>
        ∑ m ∈ range n, ω.2 m).aemeasurable
      indep_start := by
        have h := indepFun_prod (μ := Q) (ν := G) (X := fun (ω : ℕ → Ω) n t => B t (ω n))
          (Y := fun (g : ℕ → ℝ) (n : ℕ) => ∑ m ∈ range n, g m)
          (Measurable.of_eval fun n => hpath.comp (measurable_pi_apply n)) (by fun_prop)
        exact h.symm }
  have hbond : ∀ m, E.startBond id m = fun ω => ω.2 m := fun m => by
    funext ω
    simp only [NoiseEnsemble.startBond, NoiseEnsemble.beadStart, id_eq, E, Finset.sum_range_succ,
      add_sub_cancel_left]
  have hindg : iIndepFun (fun n (ω : (ℕ → Ω) × (ℕ → ℝ)) => ω.2 n) (Q.prod G) :=
    iIndepFun_comp_measurePreserving (X := fun n (g : ℕ → ℝ) => g n) measurePreserving_snd
      (iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 v) (X := fun _ x => x)
        fun _ => measurable_id) fun n => measurable_pi_apply n
  have hmean : ∀ n, ∫ ω, ω.2 n ∂(Q.prod G) = 0 := fun n => by
    rw [(hg n).integral_eq, integral_id_gaussianReal]
  have hsq : ∀ n, ∫ ω, ω.2 n * ω.2 n ∂(Q.prod G) = C.bondLength ^ 2 / 3 := fun n => by
    simp only [← sq]
    rw [← variance_of_integral_eq_zero (hg n).aemeasurable (hmean n), (hg n).variance_eq,
      variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  refine ⟨_, inferInstance, Q.prod G, E, ⟨fun m _ => ?_, fun m _ m' _ => ?_⟩⟩
  · rw [hbond]
    exact hgL m
  · simp only [hbond]
    split_ifs with hmm
    · rw [hmm, hsq]
    · rw [(hindg.indepFun hmm).integral_fun_mul_eq_mul_integral
        (hgL m).aestronglyMeasurable (hgL m').aestronglyMeasurable, hmean, zero_mul]

end PhysicsMath.SoftMatter.PolymerDynamics
