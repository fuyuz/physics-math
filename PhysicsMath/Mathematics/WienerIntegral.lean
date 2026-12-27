module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Integrals of smooth deterministic functions against Brownian motion

For a continuously differentiable function `f` and a continuous path `w` with `w 0 = 0`, the
integral `∫₀ᵗ f dw` can be defined by integration by parts,
`wienerIntegral f f' w t = f t * w t - ∫₀ᵗ f' s * w s ds`. No stochastic integral is needed.
When `w` is a path of Brownian motion, this is a centred Gaussian variable of variance
`∫₀ᵗ f²` (the Itô isometry for deterministic integrands, or the Paley–Wiener integral).

## Main definitions
- `wienerIntegral`: `∫₀ᵗ f dw`, defined by integration by parts

## Main results
- `hasLaw_gaussianReal_of_tendsto`: an almost sure limit of Gaussian variables with convergent
  variances is Gaussian
- `hasLaw_wienerIntegral`: `∫₀ᵗ f dW` has the law `N(0, ∫₀ᵗ f²)`
- `exists_measurable_wienerIntegral`: it is a measurable function of the path

## References
- P. Mörters, Y. Peres, *Brownian Motion*, §7.1
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set intervalIntegral Complex
open scoped NNReal Topology Interval

namespace PhysicsMath.Mathematics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- An almost sure limit of centred Gaussian variables whose variances converge is a centred
Gaussian variable with the limit of the variances. -/
theorem hasLaw_gaussianReal_of_tendsto [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    {v : ℕ → ℝ≥0} {V : ℝ≥0} (hX : ∀ n, HasLaw (X n) (gaussianReal 0 (v n)) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (hv : Tendsto v atTop (𝓝 V)) : HasLaw Y (gaussianReal 0 V) P := by
  have hY : AEMeasurable Y P :=
    aemeasurable_of_tendsto_metrizable_ae _ (fun n => (hX n).aemeasurable) hlim
  refine ⟨hY, Measure.ext_of_charFun (funext fun ξ => ?_)⟩
  have hcf : ∀ {Z : Ω → ℝ}, AEMeasurable Z P →
      charFun (P.map Z) ξ = ∫ ω, cexp (ξ * Z ω * I) ∂P := by
    intro Z hZ
    rw [charFun_apply_real, integral_map hZ]
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have h1 : Tendsto (fun n => charFun (P.map (X n)) ξ) atTop (𝓝 (charFun (P.map Y) ξ)) := by
    rw [hcf hY]
    simp only [hcf (hX _).aemeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
    · exact (Continuous.comp_aestronglyMeasurable (g := fun x : ℝ => cexp (ξ * x * I))
        (by fun_prop) (hX n).aemeasurable.aestronglyMeasurable)
    · rw [← ofReal_mul, norm_exp_ofReal_mul_I]
    · filter_upwards [hlim] with ω hω
      exact ((by fun_prop : Continuous fun x : ℝ => cexp (ξ * x * I)).tendsto _).comp hω
  have h2 : Tendsto (fun n => charFun (P.map (X n)) ξ) atTop
      (𝓝 (charFun (gaussianReal 0 V) ξ)) := by
    simp only [(hX _).map_eq, charFun_gaussianReal]
    have hc : Continuous fun x : ℝ≥0 => cexp (ξ * ((0 : ℝ) : ℂ) * I - (x : ℝ) * ξ ^ 2 / 2) := by
      fun_prop
    exact (hc.tendsto V).comp hv
  exact tendsto_nhds_unique h1 h2

/-! ### Riemann sums -/

/-- The `k`-th point `k t / N` of the partition of `[0, t]` into `N` equal intervals. -/
noncomputable def partitionPoint (t : ℝ) (N k : ℕ) : ℝ :=
  k * t / N

private theorem partitionPoint_le_succ {t : ℝ} (ht : 0 ≤ t) (N k : ℕ) :
    partitionPoint t N k ≤ partitionPoint t N (k + 1) := by
  unfold partitionPoint
  gcongr
  exact_mod_cast Nat.le_succ k

private theorem partitionPoint_mem {t : ℝ} (ht : 0 ≤ t) {N k : ℕ} (hk : k ≤ N) :
    partitionPoint t N k ∈ Icc 0 t := by
  unfold partitionPoint
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using ht
  rw [div_le_iff₀ (by exact_mod_cast hN), mul_comm t]
  gcongr

/-- Sums `∑ g(τₖ) ∫ₖ h` over finer and finer partitions, with `τₖ` in the `k`-th interval,
converge to `∫₀ᵗ g h`. -/
theorem tendsto_sum_mul_integral_partition {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    {t : ℝ} (ht : 0 ≤ t) {τ : ℕ → ℕ → ℝ}
    (hτ : ∀ N k, k < N → τ N k ∈ Icc (partitionPoint t N k) (partitionPoint t N (k + 1))) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), g (τ (n + 1) k)
        * ∫ s in partitionPoint t (n + 1) k..partitionPoint t (n + 1) (k + 1), h s) atTop
      (𝓝 (∫ s in 0..t, g s * h s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set A := ∫ s in 0..t, |h s| with hA
  have hA0 : 0 ≤ A := integral_nonneg ht fun _ _ => abs_nonneg _
  set η := ε / (A + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (hg.continuousOn (s := Icc 0 t))) η hη0
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / δ)
  refine ⟨N₀, fun n hn => ?_⟩
  set N := n + 1 with hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hmesh : t / N < δ := by
    have h1 : t / δ < N := hN₀.trans_le (by exact_mod_cast (by omega : N₀ ≤ N))
    rw [div_lt_iff₀ hNpos, mul_comm]
    exact (div_lt_iff₀ hδ).1 h1
  have hint : ∀ (f : ℝ → ℝ), Continuous f →
      ∑ k ∈ Finset.range N, ∫ s in partitionPoint t N k..partitionPoint t N (k + 1), f s
        = ∫ s in 0..t, f s := by
    intro f hf
    rw [sum_integral_adjacent_intervals fun k _ => hf.intervalIntegrable _ _]
    congr 1
    · simp [partitionPoint]
    · unfold partitionPoint; field_simp
  have hgh : Continuous fun s => g s * h s := hg.mul hh
  rw [Real.dist_eq, ← hint _ hgh]
  simp only [← intervalIntegral.integral_const_mul]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range N,
      |(∫ s in partitionPoint t N k..partitionPoint t N (k + 1), g (τ N k) * h s)
        - ∫ s in partitionPoint t N k..partitionPoint t N (k + 1), g s * h s|
      ≤ ∫ s in partitionPoint t N k..partitionPoint t N (k + 1), η * |h s| := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hle := partitionPoint_le_succ ht N k
    rw [← integral_sub ((continuous_const.fun_mul hh).intervalIntegrable _ _)
      (hgh.intervalIntegrable _ _), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hle (ae_of_all _ fun s hs => ?_)
      ((continuous_const.fun_mul hh.abs).intervalIntegrable _ _)
    have hτk := hτ N k hk
    have hsI : s ∈ Icc (partitionPoint t N k) (partitionPoint t N (k + 1)) := ⟨hs.1.le, hs.2⟩
    have hsub : Icc (partitionPoint t N k) (partitionPoint t N (k + 1)) ⊆ Icc 0 t :=
      Icc_subset_Icc (partitionPoint_mem ht hk.le).1 (partitionPoint_mem ht (by omega)).2
    have hdist : dist (τ N k) s < δ := by
      refine lt_of_le_of_lt (Real.dist_le_of_mem_Icc hτk hsI) (lt_of_eq_of_lt ?_ hmesh)
      unfold partitionPoint
      push_cast
      ring
    have := huc _ (hsub hτk) _ (hsub hsI) hdist
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right this.le (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hterm).trans_lt ?_)
  rw [hint (fun s => η * |h s|) (continuous_const.fun_mul hh.abs),
    intervalIntegral.integral_const_mul, ← hA, hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-! ### The integral -/

/-- The integral `∫₀ᵗ f dw` of a continuously differentiable function `f`, with derivative `f'`,
against a path `w` with `w 0 = 0`, defined by integration by parts. -/
noncomputable def wienerIntegral (f f' w : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t * w t - ∫ s in 0..t, f' s * w s

/-- The Riemann sum `∑ f(sₖ) (w(sₖ₊₁) - w(sₖ))`. -/
noncomputable def riemannSum (f w : ℝ → ℝ) (t : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,
    f (partitionPoint t N k) * (w (partitionPoint t N (k + 1)) - w (partitionPoint t N k))

/-- The Riemann sums converge to the integral. -/
theorem tendsto_riemannSum {f f' w : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (hw : Continuous w) (hw0 : w 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => riemannSum f w t (n + 1)) atTop (𝓝 (wienerIntegral f f' w t)) := by
  have hsum := tendsto_sum_mul_integral_partition hw hf' ht
    (τ := fun N k => partitionPoint t N (k + 1))
    fun N k _ => right_mem_Icc.2 (partitionPoint_le_succ ht N k)
  have heq : ∀ n, riemannSum f w t (n + 1) = f t * w t
      - ∑ k ∈ Finset.range (n + 1), w (partitionPoint t (n + 1) (k + 1))
        * ∫ s in partitionPoint t (n + 1) k..partitionPoint t (n + 1) (k + 1), f' s := by
    intro n
    set N := n + 1 with hN
    have h0 : partitionPoint t N 0 = 0 := by simp [partitionPoint]
    have hNt : partitionPoint t N N = t := by
      have : (N : ℝ) ≠ 0 := by positivity
      unfold partitionPoint
      field_simp
    have htel := Finset.sum_range_sub
      (fun k => f (partitionPoint t N k) * w (partitionPoint t N k)) N
    rw [h0, hNt, hw0, mul_zero, sub_zero] at htel
    rw [riemannSum, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← htel]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hf s) (hf'.intervalIntegrable _ _)]
    ring
  simp only [heq]
  unfold wienerIntegral
  refine tendsto_const_nhds.sub ?_
  simpa only [mul_comm (f' _)] using hsum

/-- The path of the process `W`, extended to negative times by its value at `0`. -/
def path (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  W t.toNNReal ω

theorem continuous_path {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : Continuous (W · ω)) :
    Continuous (path W ω) :=
  h.comp continuous_real_toNNReal

/-- The Riemann sum for Brownian motion is Gaussian, because the increments are independent. -/
private theorem hasLaw_riemannSum {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    HasLaw (fun ω => riemannSum f (path W ω) t (n + 1))
      (gaussianReal 0 (∑ k ∈ Finset.range (n + 1),
        f (partitionPoint t (n + 1) k) ^ 2 * (t / (n + 1 : ℕ))).toNNReal) P := by
  have : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  set N := n + 1 with hN
  have hNpos : (0 : ℝ) < N := by positivity
  set s : Fin (N + 1) → ℝ≥0 := fun i => (partitionPoint t N i).toNNReal with hs
  have hmono : Monotone s := by
    refine Fin.monotone_iff_le_succ.2 fun i => Real.toNNReal_mono ?_
    simpa using partitionPoint_le_succ ht N i
  set X : Fin N → Ω → ℝ := fun i ω =>
    f (partitionPoint t N i) * (W (s i.succ) ω - W (s i.castSucc) ω) with hX
  have hind : iIndepFun X P :=
    (hW.hasIndepIncrements N s hmono).comp (fun i x => f (partitionPoint t N i) * x)
      (fun _ => by fun_prop)
  have hstep : ∀ i : Fin N, nnDist (s i.succ).val (s i.castSucc).val = (t / N).toNNReal := by
    intro i
    have h1 := partitionPoint_le_succ ht N i
    have h2 := (partitionPoint_mem ht (N := N) (k := i) i.isLt.le).1
    have h3 : partitionPoint t N (i + 1) - partitionPoint t N i = t / N := by
      unfold partitionPoint
      push_cast
      ring
    refine NNReal.eq ?_
    rw [coe_nnDist, Real.dist_eq]
    change |((s i.succ : ℝ≥0) : ℝ) - ((s i.castSucc : ℝ≥0) : ℝ)| = _
    simp only [hs, Fin.val_succ, Fin.val_castSucc]
    rw [Real.coe_toNNReal _ (h2.trans h1), Real.coe_toNNReal _ h2, h3,
      Real.coe_toNNReal _ (by positivity), abs_of_nonneg (by positivity)]
  have hlaw : ∀ i, HasLaw (X i)
      (gaussianReal 0 (f (partitionPoint t N i) ^ 2 * (t / N)).toNNReal) P := by
    intro i
    have h := hW.hasLaw_sub (s i.succ) (s i.castSucc)
    rw [hstep] at h
    have h' := gaussianReal_const_mul h (f (partitionPoint t N i))
    rw [mul_zero] at h'
    convert h' using 2
    rw [Real.toNNReal_mul (sq_nonneg _), Real.toNNReal_of_nonneg (sq_nonneg _)]
  have hsum : (fun ω => riemannSum f (path W ω) t N) = fun ω => ∑ i : Fin N, X i ω := by
    funext ω
    rw [riemannSum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [hX, hs, path]
  have hXm : ∀ i, AEMeasurable (X i) P := fun i => (hlaw i).aemeasurable
  rw [hsum]
  refine ⟨Finset.aemeasurable_fun_sum _ fun i _ => hXm i,
    Measure.ext_of_charFun (funext fun ξ => ?_)⟩
  rw [hind.charFun_map_fun_sum_eq_prod hXm, Finset.prod_apply]
  simp only [(hlaw _).map_eq, charFun_gaussianReal]
  rw [← Complex.exp_sum, ← Fin.sum_univ_eq_sum_range
    (fun k => f (partitionPoint t N k) ^ 2 * (t / N))]
  have hnn : ∀ i : Fin N, 0 ≤ f (partitionPoint t N i) ^ 2 * (t / N) := fun i => by positivity
  congr 1
  simp only [Real.coe_toNNReal _ (hnn _), Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => hnn i),
    ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [Finset.sum_neg_distrib, ofReal_sum, Finset.sum_mul, Finset.sum_div]

/-- **The integral of a smooth function against Brownian motion** `∫₀ᵗ f dW` is Gaussian, with
mean `0` and variance `∫₀ᵗ f²`. -/
theorem hasLaw_wienerIntegral {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hc : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f') {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω => wienerIntegral f f' (path W ω) t)
      (gaussianReal 0 (∫ s in 0..t, f s ^ 2).toNNReal) P := by
  have : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  refine hasLaw_gaussianReal_of_tendsto (fun n => hasLaw_riemannSum hW f ht n)
    (ae_of_all _ fun ω => tendsto_riemannSum hf hf' (continuous_path (hc ω))
      (by simp [path, h0]) ht) (tendsto_real_toNNReal ?_)
  have h := tendsto_sum_mul_integral_partition (g := fun s => f s ^ 2) (h := fun _ => 1)
    (hfc.pow 2) continuous_const ht (τ := fun N k => partitionPoint t N k)
    fun N k _ => left_mem_Icc.2 (partitionPoint_le_succ ht N k)
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h
  refine h.congr fun n => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold partitionPoint
  push_cast
  ring

/-- The integral `∫₀ᵗ f dW` is a measurable function of the whole path of `W`. Hence it is
independent of whatever `W` is independent of. -/
theorem exists_measurable_wienerIntegral {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') {t : ℝ} (ht : 0 ≤ t) :
    ∃ Φ : (ℝ≥0 → ℝ) → ℝ, Measurable Φ ∧ ∀ (W : ℝ≥0 → Ω → ℝ) (ω : Ω),
      Continuous (W · ω) → W 0 ω = 0 → wienerIntegral f f' (path W ω) t = Φ fun s => W s ω := by
  refine ⟨fun p => liminf (fun n => riemannSum f (fun s => p s.toNNReal) t (n + 1)) atTop,
    .liminf fun n => ?_, fun W ω hc h0 => ?_⟩
  · unfold riemannSum
    fun_prop
  · exact (tendsto_riemannSum hf hf' (continuous_path hc) (by simp [path, h0]) ht).liminf_eq.symm

end PhysicsMath.Mathematics
