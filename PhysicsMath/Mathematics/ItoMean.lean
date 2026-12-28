module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Mathematics.ItoNoiseSize
public import PhysicsMath.Mathematics.ItoStep

/-!
# Itô's formula in the mean for additive noise

Let `Y(t) = Y(0) + ∫₀ᵗ b(Y) + L W(t)`, with a Lipschitz field `b`, a constant linear map `L`, a
vector `W` of independent Brownian motions and `Y(0)` independent of `W`. For every `φ` that is `C²`
with compact support,
`E φ(Y_t) = E φ(Y_0) + ∫₀ᵗ E (𝓛φ)(Y_s) ds`, `𝓛φ = Dφ(b) + ½ ∑ⱼ D²φ(L eⱼ, L eⱼ)`.
The initial value needs no moments. No stochastic integral is used: the increment `W_{t+h} - W_t` is
independent of `Y_t`, and Taylor's formula over an interval of length `h` has a remainder `o(h)` in
the mean. The estimates of one time step, path by path, are in `ItoStep.lean`, and the moments of
the noise in `ItoNoiseSize.lean`. Pure probability; no physical assumption is used.

Not covered: noise whose strength depends on the state, and Itô's formula path by path.

## Main definitions
- `noiseGenerator b L φ`: the operator `𝓛φ`

## Main results
- `IsVectorBrownian.hasDerivAt_integral_comp_sdeSolution`: `d/dt E φ(Y_t) = E (𝓛φ)(Y_t)`
- `IsVectorBrownian.integral_comp_sdeSolution`: the integrated form

## References
- E. Nelson, *Dynamical Theories of Brownian Motion*, Princeton University Press (1967)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Metric intervalIntegral
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- **The generator** of the equation `dY = b(Y) dt + L dW`:
`𝓛φ(y) = Dφ(y)(b y) + ½ ∑ⱼ D²φ(y)(L eⱼ, L eⱼ)`. -/
noncomputable def noiseGenerator (b : E → E) (L : (Fin k → ℝ) →L[ℝ] E) (φ : E → ℝ) (y : E) : ℝ :=
  fderiv ℝ φ y (b y)
    + 1 / 2 * ∑ j, fderiv ℝ (fderiv ℝ φ) y (L (Pi.single j 1)) (L (Pi.single j 1))

/-! ### The mean -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → Fin k → ℝ}
  {b : E → E} {K : ℝ≥0} {L : (Fin k → ℝ) →L[ℝ] E} {y₀ : Ω → E} {φ : E → ℝ}

theorem continuous_noiseGenerator (hb : Continuous b) (hφ : ContDiff ℝ 2 φ) :
    Continuous (noiseGenerator b L φ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := h1.continuous_fderiv one_ne_zero
  refine (h1.continuous.clm_apply hb).add (continuous_const.mul
      (continuous_finsetSum _ fun j _ => ?_))
  exact (h2.clm_apply continuous_const).clm_apply continuous_const

theorem hasCompactSupport_noiseGenerator (hφc : HasCompactSupport φ) :
    HasCompactSupport (noiseGenerator b L φ) := by
  refine HasCompactSupport.intro hφc.isCompact fun x hx => ?_
  have h1 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
  have h2 : fderiv ℝ (fderiv ℝ φ) x = 0 :=
    fderiv_of_notMem_tsupport ℝ fun hmem => hx (tsupport_fderiv_subset ℝ hmem)
  simp [noiseGenerator, h1, h2]

variable (hW : IsVectorBrownian W P)

include hW

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **One time step in the mean**: `E φ(Y_{t+h}) = E φ(Y_t) + h E (𝓛φ)(Y_t) + o(h)`, uniformly in
`t`. -/
theorem integral_comp_sdeSolution_step (hb : LipschitzWith K b) (hy : AEMeasurable y₀ P)
    (hind : IndepFun y₀ (fun ω t => W t ω) P) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∀ ε > 0, ∃ δ > 0, ∀ t h : ℝ≥0, 0 < h → (h : ℝ) ≤ δ →
      |(∫ ω, φ (sdeSolution b L W y₀ (t + h : ℝ≥0) ω) ∂P)
          - (∫ ω, φ (sdeSolution b L W y₀ t ω) ∂P)
          - h * ∫ ω, noiseGenerator b L φ (sdeSolution b L W y₀ t ω) ∂P| ≤ ε * h := by
  have := hW.isProbabilityMeasure
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨h₀, C, hh₀, hh₀1, hC0, hstep⟩ := exists_step_remainder_le hb hφ hφc (norm_nonneg L)
  obtain ⟨M, hM0, hM⟩ := integral_noiseSize_le hW
  intro ε hε
  set η := ε / (2 * (C * M + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hstep⟩ := hstep η hη0
  set ρ := ε * δ / (2 * (C * M * (1 + δ) + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨min h₀ (ρ ^ 2), lt_min hh₀ (by positivity), fun t h hh hhδ => ?_⟩
  have hhr : (0 : ℝ) < h := hh
  have hhh₀ : (h : ℝ) ≤ h₀ := hhδ.trans (min_le_left _ _)
  have hh1 : h ≤ 1 := by exact_mod_cast hhh₀.trans hh₀1
  set q := √(h : ℝ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqρ : q ≤ ρ := by
    rw [hq, Real.sqrt_le_left hρ0.le]
    exact hhδ.trans (min_le_right _ _)
  obtain ⟨iZ, iZ2, iZ3, lZ1, lZ2, lZ3⟩ := hM t h hh hh1
  set Z := fun ω => meanIncrementSize W t h ω + IsVectorBrownian.incrementSize W t h ω with hZ
  set Y := fun ω => sdeSolution b L W y₀ t ω with hY
  set Y' := fun ω => sdeSolution b L W y₀ (t + h : ℝ≥0) ω with hY'
  set N := fun ω => L (W (t + h) ω - W t ω) with hN
  have hYm : AEMeasurable Y P := hW.aemeasurable_sdeSolution hb hy t.coe_nonneg
  have hY'm : AEMeasurable Y' P := hW.aemeasurable_sdeSolution hb hy (t + h).coe_nonneg
  set D := fderiv ℝ φ with hD
  set c : Fin k → E := fun j => L (Pi.single j 1) with hc
  -- the measurable bounded functions of the state
  have hDc : ContDiff ℝ 1 D := hφ.fderiv_right (by norm_num)
  have hHc : Continuous (fderiv ℝ D) := hDc.continuous_fderiv one_ne_zero
  have hbdd : ∀ {g : E → ℝ}, Continuous g → HasCompactSupport g → ∀ {X : Ω → E},
      AEMeasurable X P → Integrable (fun ω => g (X ω)) P := by
    intro g hg hgc X hX
    obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg
    exact Integrable.of_bound (hg.measurable.comp_aemeasurable hX).aestronglyMeasurable B
      (ae_of_all _ fun ω => hB _)
  set G : Fin k → E → ℝ := fun i y => D y (c i) with hG
  set H : Fin k → Fin k → E → ℝ := fun i j y => fderiv ℝ D y (c i) (c j) with hH
  have hGc : ∀ i, Continuous (G i) := fun i => hDc.continuous.clm_apply continuous_const
  have hHcc : ∀ i j, Continuous (H i j) := fun i j =>
    (hHc.clm_apply continuous_const).clm_apply continuous_const
  have hGs : ∀ i, HasCompactSupport (G i) := fun i => by
    refine HasCompactSupport.intro hφc.isCompact fun x hx => ?_
    have h1 : D x = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp [hG, h1]
  have hHs : ∀ i j, HasCompactSupport (H i j) := fun i j => by
    refine HasCompactSupport.intro hφc.isCompact fun x hx => ?_
    have h1 : fderiv ℝ D x = 0 :=
      fderiv_of_notMem_tsupport ℝ fun hmem => hx (tsupport_fderiv_subset ℝ hmem)
    simp [hH, h1]
  have hL : ∀ v : Fin k → ℝ, L v = ∑ i, v i • c i := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
  set Δ : Fin k → Ω → ℝ := fun i ω => W (t + h) ω i - W t ω i with hΔ
  have hΔm : ∀ i, Measurable (Δ i) := fun i =>
    (hW.measurable_eval _ i).sub (hW.measurable_eval _ i)
  have hΔ2 : ∀ i, MemLp (Δ i) 2 P := fun i => by
    have := hW.memLp_increment t h i 2
    exact_mod_cast this
  have hindY : IndepFun Y (fun ω => W (t + h) ω - W t ω) P :=
    hW.indepFun_sdeSolution_increment hb hy hind t h
  have hNsum : ∀ ω, N ω = ∑ i, Δ i ω • c i := fun ω => by
    rw [hN]
    exact hL _
  -- the term of first order in the noise has mean zero
  have h1i : ∀ i, Integrable (fun ω => G i (Y ω) * Δ i ω) P := fun i => by
    obtain ⟨B, hB⟩ := (hGs i).exists_bound_of_continuous (hGc i)
    exact ((hΔ2 i).integrable one_le_two).bdd_mul
      ((hGc i).measurable.comp_aemeasurable hYm).aestronglyMeasurable (ae_of_all _ fun ω => hB _)
  have h1e : (fun ω => D (Y ω) (N ω)) = fun ω => ∑ i, G i (Y ω) * Δ i ω := by
    funext ω
    rw [hNsum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have h1 : Integrable (fun ω => D (Y ω) (N ω)) P ∧ ∫ ω, D (Y ω) (N ω) ∂P = 0 := by
    rw [h1e]
    refine ⟨integrable_finsetSum _ fun i _ => h1i i, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun i _ => h1i i]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := hindY.integral_fun_comp_mul_comp (f := G i) (g := fun v : Fin k → ℝ => v i) hYm
      (hW.measurable_increment t h).aemeasurable (hGc i).measurable.aestronglyMeasurable
      (measurable_pi_apply i).aestronglyMeasurable
    simp only [Pi.sub_apply] at hi
    rw [hi, hW.integral_increment, mul_zero]
  -- the term of second order in the noise has the mean of the Itô correction
  have h2i : ∀ i j, Integrable (fun ω => H i j (Y ω) * (Δ i ω * Δ j ω)) P := fun i j => by
    obtain ⟨B, hB⟩ := (hHs i j).exists_bound_of_continuous (hHcc i j)
    exact ((hΔ2 i).integrable_mul (hΔ2 j)).bdd_mul
      ((hHcc i j).measurable.comp_aemeasurable hYm).aestronglyMeasurable
      (ae_of_all _ fun ω => hB _)
  have h2e : (fun ω => fderiv ℝ D (Y ω) (N ω) (N ω))
      = fun ω => ∑ i, ∑ j, H i j (Y ω) * (Δ i ω * Δ j ω) := by
    funext ω
    rw [Finset.sum_comm, hNsum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_sum, sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [hH]
    ring
  have h2 : Integrable (fun ω => fderiv ℝ D (Y ω) (N ω) (N ω)) P
      ∧ ∫ ω, fderiv ℝ D (Y ω) (N ω) (N ω) ∂P = h * ∑ i, ∫ ω, H i i (Y ω) ∂P := by
    rw [h2e]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2i i j, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2i i j,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => h2i i j]
    have hij : ∀ j, ∫ ω, H i j (Y ω) * (Δ i ω * Δ j ω) ∂P
        = (∫ ω, H i j (Y ω) ∂P) * if i = j then (h : ℝ) else 0 := by
      intro j
      have hj := hindY.integral_fun_comp_mul_comp (f := H i j)
        (g := fun v : Fin k → ℝ => v i * v j) hYm (hW.measurable_increment t h).aemeasurable
        (hHcc i j).measurable.aestronglyMeasurable
        ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
      simp only [Pi.sub_apply] at hj
      rw [hj, hW.integral_increment_mul]
    simp only [hij, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mul_comm]
  -- the three integrals in the statement
  have hDb : Integrable (fun ω => D (Y ω) (b (Y ω))) P := by
    refine hbdd (g := fun y => D y (b y)) (hDc.continuous.clm_apply hb.continuous) ?_ hYm
    refine HasCompactSupport.intro hφc.isCompact fun x hx => ?_
    have h1 : D x = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp [h1]
  have hHd : ∀ i, Integrable (fun ω => H i i (Y ω)) P := fun i => hbdd (hHcc i i) (hHs i i) hYm
  have hφ1 : Integrable (fun ω => φ (Y' ω)) P := hbdd hφ.continuous hφc hY'm
  have hφ0 : Integrable (fun ω => φ (Y ω)) P := hbdd hφ.continuous hφc hYm
  have hgen : ∫ ω, noiseGenerator b L φ (Y ω) ∂P
      = (∫ ω, D (Y ω) (b (Y ω)) ∂P) + 1 / 2 * ∑ i, ∫ ω, H i i (Y ω) ∂P := by
    have : (fun ω => noiseGenerator b L φ (Y ω))
        = fun ω => D (Y ω) (b (Y ω)) + 1 / 2 * ∑ i, H i i (Y ω) := rfl
    rw [this, MeasureTheory.integral_add hDb
      ((integrable_finsetSum _ fun i _ => hHd i).const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ => hHd i]
  set Q := fun ω => φ (Y' ω) - φ (Y ω) - h * D (Y ω) (b (Y ω)) - D (Y ω) (N ω)
    - 1 / 2 * fderiv ℝ D (Y ω) (N ω) (N ω) with hQ
  have hQi : Integrable Q P :=
    (((hφ1.sub hφ0).sub (hDb.const_mul _)).sub h1.1).sub (h2.1.const_mul _)
  have hQint : ∫ ω, Q ω ∂P = (∫ ω, φ (Y' ω) ∂P) - (∫ ω, φ (Y ω) ∂P)
      - h * ∫ ω, noiseGenerator b L φ (Y ω) ∂P := by
    have i1 : Integrable (fun ω => φ (Y' ω) - φ (Y ω)) P := hφ1.sub hφ0
    have i2 : Integrable (fun ω => φ (Y' ω) - φ (Y ω) - h * D (Y ω) (b (Y ω))) P :=
      i1.sub (hDb.const_mul _)
    have i3 : Integrable (fun ω => φ (Y' ω) - φ (Y ω) - h * D (Y ω) (b (Y ω))
        - D (Y ω) (N ω)) P := i2.sub h1.1
    rw [hQ, MeasureTheory.integral_sub i3 (h2.1.const_mul _), MeasureTheory.integral_sub i2 h1.1,
      MeasureTheory.integral_sub i1 (hDb.const_mul _), MeasureTheory.integral_sub hφ1 hφ0,
        MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, h1.2, h2.2, hgen]
    ring
  -- the pointwise estimate
  set B := fun ω => C * (h * ((1 + Z ω) * (h + Z ω)) + η * (h + Z ω) ^ 2
    + (h + Z ω) ^ 3 / δ) with hB
  have hQB : ∀ ω, |Q ω| ≤ B ω := by
    intro ω
    set R := ∫ s in (t : ℝ)..t + h, b (sdeSolution b L W y₀ s ω) with hR
    have hsol := hW.isDrivenSolution_sdeSolution (y₀ := y₀) (L := L) hb ω
    have hYc := hW.continuous_sdeSolution (y₀ := y₀) (L := L) hb ω
    have hbY : Continuous fun s => b (sdeSolution b L W y₀ s ω) := hb.continuous.comp hYc
    have hdiff : Y' ω = Y ω + R + N ω := by
      have e1 := hsol.eq ((t + h : ℝ≥0) : ℝ) (t + h).coe_nonneg
      have e0 := hsol.eq (t : ℝ) t.coe_nonneg
      have e2 := integral_add_adjacent_intervals (a := 0) (b := (t : ℝ)) (c := t + h)
        (μ := volume) (hbY.intervalIntegrable _ _) (hbY.intervalIntegrable _ _)
      have n1 : noisePath L W ω ((t + h : ℝ≥0) : ℝ) = L (W (t + h) ω) := by
        simp only [noisePath, Real.toNNReal_coe]
      have n0 : noisePath L W ω (t : ℝ) = L (W t ω) := by
        simp only [noisePath, Real.toNNReal_coe]
      simp only [hY', hY, hN, hR]
      rw [e1, e0, n1, n0, NNReal.coe_add, ← e2, map_sub]
      abel
    have hng : ∀ s ∈ Icc (t : ℝ) (t + h), ‖noisePath L W ω s - noisePath L W ω t‖
        ≤ ‖L‖ * ∑ i, |W s.toNNReal ω i - W t ω i| := by
      intro s _
      rw [noisePath, noisePath, Real.toNNReal_coe, ← map_sub]
      refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i => ?_
      exact Finset.single_le_sum (f := fun i => |W s.toNNReal ω i - W t ω i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hgc : Continuous fun s : ℝ => ∑ i, |W s.toNNReal ω i - W t ω i| :=
      continuous_finsetSum _ fun i _ => ((((continuous_apply i).comp
        ((hW.continuous ω).comp continuous_real_toNNReal))).sub continuous_const).abs
    have hR' := hsol.norm_drift_sub_le hb hYc (t := t) (h := h) t.coe_nonneg h.coe_nonneg
      (g := fun s => ‖L‖ * ∑ i, |W s.toNNReal ω i - W t ω i|) (continuous_const.mul hgc)
      (fun s => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hng
    have hA : ∫ s in (t : ℝ)..t + h, ‖L‖ * ∑ i, |W s.toNNReal ω i - W t ω i|
        = h * (‖L‖ * meanIncrementSize W t h ω) := by
      rw [intervalIntegral.integral_const_mul, meanIncrementSize, mul_left_comm (h : ℝ),
        mul_inv_cancel_left₀ hhr.ne']
    have hRb : ‖R - (h : ℝ) • b (Y ω)‖ ≤ K * Real.exp K * h
        * (h * ‖b (Y ω)‖ + ‖L‖ * meanIncrementSize W t h ω) := by
      refine hR'.trans ?_
      rw [hA]
      have he : Real.exp (K * (h : ℝ)) ≤ Real.exp K :=
        Real.exp_le_exp.2 (mul_le_of_le_one_right K.coe_nonneg (by exact_mod_cast hh1))
      have h0 : (0 : ℝ) ≤ h * (h * ‖b (Y ω)‖) + h * (‖L‖ * meanIncrementSize W t h ω) :=
        add_nonneg (mul_nonneg h.coe_nonneg (mul_nonneg h.coe_nonneg (norm_nonneg _)))
          (mul_nonneg h.coe_nonneg (mul_nonneg (norm_nonneg _) (meanIncrementSize_nonneg t h ω)))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he h0)
        K.coe_nonneg).trans_eq ?_
      simp only [hY]
      ring
    have hNb : ‖N ω‖ ≤ ‖L‖ * IsVectorBrownian.incrementSize W t h ω := by
      refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i => ?_
      exact Finset.single_le_sum (f := fun i => |W (t + h) ω i - W t ω i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have := hstep (Y ω) R (N ω) h (meanIncrementSize W t h ω)
      (IsVectorBrownian.incrementSize W t h ω) h.coe_nonneg hhh₀ (meanIncrementSize_nonneg t h ω)
      (IsVectorBrownian.incrementSize_nonneg t h ω) hNb hRb
    rw [← hdiff] at this
    exact this
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => add_nonneg (meanIncrementSize_nonneg t h ω)
    (IsVectorBrownian.incrementSize_nonneg t h ω)
  have j1 : Integrable (fun ω => (1 + Z ω) * (h + Z ω)) P := by
    have : (fun ω => (1 + Z ω) * (h + Z ω))
        = fun ω => (h : ℝ) + (1 + h) * Z ω + Z ω ^ 2 := by
      funext ω
      ring
    rw [this]
    exact ((integrable_const _).add (iZ.const_mul _)).add iZ2
  have j2 : Integrable (fun ω => (h + Z ω) ^ 2) P := by
    have : (fun ω => (h + Z ω) ^ 2) = fun ω => (h : ℝ) ^ 2 + 2 * h * Z ω + Z ω ^ 2 := by
      funext ω
      ring
    rw [this]
    exact ((integrable_const _).add (iZ.const_mul _)).add iZ2
  have j3 : Integrable (fun ω => (h + Z ω) ^ 3) P := by
    have : (fun ω => (h + Z ω) ^ 3)
        = fun ω => (h : ℝ) ^ 3 + 3 * h ^ 2 * Z ω + 3 * h * Z ω ^ 2 + Z ω ^ 3 := by
      funext ω
      ring
    rw [this]
    exact (((integrable_const _).add (iZ.const_mul _)).add (iZ2.const_mul _)).add iZ3
  have k1 := j1.const_mul (h : ℝ)
  have k2 := j2.const_mul η
  have k3 := j3.div_const δ
  have hBi : Integrable B P := ((k1.add k2).add k3).const_mul C
  have hBint : ∫ ω, B ω ∂P ≤ C * (h * (M * q) + η * (M * h) + M * h * q / δ) := by
    have k12 : Integrable (fun ω => h * ((1 + Z ω) * (h + Z ω)) + η * (h + Z ω) ^ 2) P :=
      k1.add k2
    rw [hB, MeasureTheory.integral_const_mul, MeasureTheory.integral_add k12 k3,
      MeasureTheory.integral_add k1 k2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_div]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left lZ1 h.coe_nonneg) (mul_le_mul_of_nonneg_left lZ2 hη0.le))
      (div_le_div_of_nonneg_right lZ3 hδ.le)) hC0
  change |(∫ ω, φ (Y' ω) ∂P) - (∫ ω, φ (Y ω) ∂P)
    - h * ∫ ω, noiseGenerator b L φ (Y ω) ∂P| ≤ ε * h
  rw [← hQint]
  refine (abs_integral_le_integral_abs.trans (MeasureTheory.integral_mono hQi.abs hBi hQB)).trans
    (hBint.trans ?_)
  have f1 : C * M * η ≤ ε / 2 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have f2 : C * M * (1 + δ) * q ≤ δ * (ε / 2) := by
    refine (mul_le_mul_of_nonneg_left hqρ (by positivity)).trans ?_
    rw [hρ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hε hδ]
  have f3 : C * M * q + C * M * q / δ ≤ ε / 2 := by
    have : C * M * q + C * M * q / δ = C * M * (1 + δ) * q / δ := by
      field_simp
      ring
    rw [this, div_le_iff₀ hδ, mul_comm (ε / 2)]
    exact f2
  have f4 := mul_le_mul_of_nonneg_right (add_le_add f3 f1) h.coe_nonneg
  refine le_of_eq_of_le ?_ (f4.trans_eq (by rw [add_halves]))
  ring

/-- **Itô's formula in the mean**: `d/dt E φ(Y_t) = E (𝓛φ)(Y_t)`, from the right at every time
`t ≥ 0`. -/
theorem IsVectorBrownian.hasDerivWithinAt_integral_comp_sdeSolution (hb : LipschitzWith K b)
    (hy : AEMeasurable y₀ P) (hind : IndepFun y₀ (fun ω t => W t ω) P) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∫ ω, φ (sdeSolution b L W y₀ s ω) ∂P)
      (∫ ω, noiseGenerator b L φ (sdeSolution b L W y₀ t ω) ∂P) (Ici t) t := by
  lift t to ℝ≥0 using ht
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := integral_comp_sdeSolution_step hW (L := L) hb hy hind hφ hφc ε hε
  have hnear : ∀ᶠ s in 𝓝[Ici (t : ℝ)] (t : ℝ), s ≤ t + δ :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by linarith))
  filter_upwards [hnear, self_mem_nhdsWithin] with s hsδ hs
  rcases eq_or_lt_of_le (show (t : ℝ) ≤ s from hs) with rfl | hlt
  · simp
  set r : ℝ≥0 := (s - t).toNNReal with hr
  have hrs : (r : ℝ) = s - t := Real.coe_toNNReal _ (by linarith)
  have hr0 : 0 < r := Real.toNNReal_pos.2 (by linarith)
  have hsum : ((t + r : ℝ≥0) : ℝ) = s := by
    rw [NNReal.coe_add, hrs]
    ring
  have := h t r hr0 (by rw [hrs]; linarith)
  rw [hsum, hrs] at this
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_pos (sub_pos.2 hlt)]

/-- The mean of a bounded continuous function of the solution is continuous in time. -/
theorem IsVectorBrownian.continuousOn_integral_comp_sdeSolution (hb : LipschitzWith K b)
    (hy : AEMeasurable y₀ P) {g : E → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ContinuousOn (fun s => ∫ ω, g (sdeSolution b L W y₀ s ω) ∂P) (Ici 0) := by
  have := hW.isProbabilityMeasure
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg
  refine continuousOn_of_dominated (bound := fun _ => B) (fun s hs => ?_)
    (fun s _ => ae_of_all _ fun ω => hB _) (integrable_const _) (ae_of_all _ fun ω => ?_)
  · exact (hg.measurable.comp_aemeasurable
      (hW.aemeasurable_sdeSolution hb hy hs)).aestronglyMeasurable
  · exact (hg.comp (hW.continuous_sdeSolution hb ω)).continuousOn

/-- **Itô's formula in the mean**, integrated:
`E φ(Y_t) = E φ(Y_0) + ∫₀ᵗ E (𝓛φ)(Y_s) ds`. -/
theorem IsVectorBrownian.integral_comp_sdeSolution (hb : LipschitzWith K b)
    (hy : AEMeasurable y₀ P) (hind : IndepFun y₀ (fun ω t => W t ω) P) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, φ (sdeSolution b L W y₀ t ω) ∂P = (∫ ω, φ (y₀ ω) ∂P)
      + ∫ s in 0..t, ∫ ω, noiseGenerator b L φ (sdeSolution b L W y₀ s ω) ∂P := by
  have hc := hW.continuousOn_integral_comp_sdeSolution (L := L) hb hy hφ.continuous hφc
  have hc' := hW.continuousOn_integral_comp_sdeSolution (L := L) hb hy
    (continuous_noiseGenerator (L := L) hb.continuous hφ)
    (hasCompactSupport_noiseGenerator hφc)
  have h := integral_eq_sub_of_hasDeriv_right_of_le ht (hc.mono Icc_subset_Ici_self)
    (fun s hs => (hW.hasDerivWithinAt_integral_comp_sdeSolution hb hy hind hφ hφc
      hs.1.le).mono Ioi_subset_Ici_self)
    ((hc'.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
  have h0 : ∫ ω, φ (sdeSolution b L W y₀ 0 ω) ∂P = ∫ ω, φ (y₀ ω) ∂P := by
    simp only [hW.sdeSolution_zero hb]
  rw [h, h0]
  ring

/-- **Itô's formula in the mean**: the derivative at a time `t > 0`. -/
theorem IsVectorBrownian.hasDerivAt_integral_comp_sdeSolution (hb : LipschitzWith K b)
    (hy : AEMeasurable y₀ P) (hind : IndepFun y₀ (fun ω t => W t ω) P) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ ω, φ (sdeSolution b L W y₀ s ω) ∂P)
      (∫ ω, noiseGenerator b L φ (sdeSolution b L W y₀ t ω) ∂P) t := by
  set g := fun s => ∫ ω, noiseGenerator b L φ (sdeSolution b L W y₀ s ω) ∂P with hg
  have hc : ContinuousOn g (Ioi 0) :=
    (hW.continuousOn_integral_comp_sdeSolution (L := L) hb hy
      (continuous_noiseGenerator (L := L) hb.continuous hφ)
      (hasCompactSupport_noiseGenerator hφc)).mono Ioi_subset_Ici_self
  have hint : IntervalIntegrable g volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.le]
    exact (hW.continuousOn_integral_comp_sdeSolution (L := L) hb hy
      (continuous_noiseGenerator (L := L) hb.continuous hφ)
      (hasCompactSupport_noiseGenerator hφc)).mono Icc_subset_Ici_self
  have h := (intervalIntegral.integral_hasDerivAt_right hint
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hc.continuousAt (Ioi_mem_nhds ht))).const_add (∫ ω, φ (y₀ ω) ∂P)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact hW.integral_comp_sdeSolution hb hy hind hφ hφc (le_of_lt hs)

end PhysicsMath.Mathematics
