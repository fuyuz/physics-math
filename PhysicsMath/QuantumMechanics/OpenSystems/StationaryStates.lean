module

public import PhysicsMath.Mathematics.PositiveOperators
public import PhysicsMath.QuantumMechanics.Entropy.Basic
public import PhysicsMath.QuantumMechanics.OpenSystems.Generator

/-!
# Stationary states

Every evolution without memory of a finite-dimensional system has a state that does not change.

## Main results
- `isCompact_densityOperators`: the density operators form a compact set
- `exists_apply_eq_self`: a positive trace-preserving linear map has a fixed state
- `IsMemorylessEvolution.exists_stationary`: **there is a stationary state**

## References
- H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems* (2002), §3.2
- E. B. Davies, Commun. Math. Phys. 39, 91 (1974), on the convergence to stationary states
-/

@[expose] public section

open NormedSpace Filter Set InnerProductSpace
open scoped Topology NNReal ComplexOrder

namespace PhysicsMath.QuantumMechanics.OpenSystems

open Foundations MixedStates MixedStates.DensityOperator Channels Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {f : ℝ≥0 → DensityOperator H → DensityOperator H}

/-- A density operator has norm at most `1`. -/
theorem norm_op_le_one (ρ : DensityOperator H) : ‖ρ.op‖ ≤ 1 := by
  have h : ρ.op = ∑ i, (ρ.eigenvalues i : ℂ)
      • rankOne ℂ (ρ.eigenvectorBasis i) (ρ.eigenvectorBasis i) := by
    conv_lhs => rw [← sum_rankOne_apply ρ.eigenvectorBasis ρ.op]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ρ.op_apply_eigenvectorBasis, map_smul, _root_.smul_apply]
  rw [h]
  refine (norm_sum_le _ _).trans_eq (Eq.trans ?_ ρ.sum_eigenvalues)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_smul, norm_rankOne, ρ.eigenvectorBasis.norm_eq_one, mul_one, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (ρ.eigenvalues_nonneg i)]

/-- The density operators form a compact set. -/
theorem isCompact_densityOperators :
    IsCompact (range (DensityOperator.op : DensityOperator H → Op H)) := by
  have := FiniteDimensional.proper ℂ (Op H)
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h : range (DensityOperator.op : DensityOperator H → Op H)
        = {X : Op H | X.IsPositive} ∩ {X | tr X = 1} := by
      ext X
      exact ⟨fun ⟨ρ, hρ⟩ => hρ ▸ ⟨ρ.isPositive, ρ.tr_op⟩, fun h => ⟨⟨X, h.1, h.2⟩, rfl⟩⟩
    rw [h]
    exact isClosed_isPositive.inter (isClosed_eq (LinearMap.continuous_of_finiteDimensional
      (LinearMap.trace ℂ H ∘ₗ ContinuousLinearMap.coeLM ℂ)) continuous_const)
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨ρ, rfl⟩
    exact norm_op_le_one ρ

omit [CompleteSpace H] in
/-- There is a density operator on every space that is not `0`. -/
theorem nonempty_densityOperator [Nontrivial H] : Nonempty (DensityOperator H) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨ofState ⟨(‖v‖ : ℂ)⁻¹ • v, ?_⟩⟩
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (by simpa using hv)]

/-- **A positive trace-preserving linear map has a fixed state**, in particular every channel.
It is a limit of averages `(1/N) ∑ k < N, Φ^k ρ`. -/
theorem exists_apply_eq_self [Nontrivial H] {Φ : SuperOp H H} (hpos : IsPositiveMap Φ)
    (htr : IsTracePreserving Φ) : ∃ σ : DensityOperator H, Φ σ.op = σ.op := by
  obtain ⟨ρ⟩ := nonempty_densityOperator (H := H)
  set F := applyMap Φ hpos htr with hF
  set p : ℕ → DensityOperator H := fun k => F^[k] ρ with hp
  have hstep : ∀ k, Φ (p k).op = (p (k + 1)).op := fun k => by
    simp only [hp, Function.iterate_succ_apply']
    rfl
  have hw : ∀ n : ℕ, ∑ _ : Fin (n + 1), ((n : ℝ) + 1)⁻¹ = 1 := fun n => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one,
      mul_inv_cancel₀ (by positivity)]
  set q : ℕ → DensityOperator H := fun n =>
    mix (fun _ => ((n : ℝ) + 1)⁻¹) (fun _ => by positivity) (hw n) fun k : Fin (n + 1) => p k
    with hq
  have hdiff : ∀ n, Φ (q n).op - (q n).op
      = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • ((p (n + 1)).op - ρ.op) := fun n => by
    simp only [hq, mix, map_sum, map_smul, hstep, ← Finset.sum_sub_distrib, ← smul_sub,
      ← Finset.smul_sum]
    rw [Fin.sum_univ_eq_sum_range fun k => (p (k + 1)).op - (p k).op,
      Finset.sum_range_sub fun k => (p k).op]
    rfl
  obtain ⟨X, ⟨σ, rfl⟩, φ, hφ, hlim⟩ :=
    isCompact_densityOperators.tendsto_subseq fun n => mem_range_self (q n)
  have h0 : Tendsto (fun n => Φ (q (φ n)).op - (q (φ n)).op) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ?_ (a := fun n => ((φ n : ℝ) + 1)⁻¹ * 2)
    · rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
      exact (add_le_add (norm_op_le_one _) (norm_op_le_one _)).trans_eq one_add_one_eq_two
    · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa [Function.comp_def, one_div] using h1.mul_const 2
  have h1 : Tendsto (fun n => Φ (q (φ n)).op - (q (φ n)).op) atTop (𝓝 (Φ σ.op - σ.op)) :=
    ((Φ.continuous_of_finiteDimensional.tendsto _).comp hlim).sub hlim
  exact ⟨σ, sub_eq_zero.mp (tendsto_nhds_unique h1 h0)⟩

/-- **Every evolution without memory has a stationary state.** -/
theorem IsMemorylessEvolution.exists_stationary [Nontrivial H] (hf : IsMemorylessEvolution f) :
    ∃ σ : DensityOperator H, ∀ t, f t σ = σ := by
  obtain ⟨L, hL, -⟩ := hf.existsUnique_generator
  set h : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1)⁻¹ with hh
  -- a fixed state of `f (h n)`, and a limit of these states
  have hfix : ∀ n, ∃ σ : DensityOperator H, expMap L (h n) σ.op = σ.op := fun n => by
    obtain ⟨Φ, hΦ, hf'⟩ := (isPhysicalOperation_iff _).mp (hf.physical (h n))
    have e : Φ = expMap L (h n) := ext_densityOperator fun ρ => by rw [← hf', hL]
    exact e ▸ exists_apply_eq_self hΦ.completelyPositive.isPositiveMap hΦ.tracePreserving
  choose s hs using hfix
  obtain ⟨X, ⟨σ, rfl⟩, φ, hφ, hlim⟩ :=
    isCompact_densityOperators.tendsto_subseq fun n => mem_range_self (s n)
  have h0 : Tendsto (fun n => (h (φ n) : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa [hh, Function.comp_def, one_div] using h1
    · simp only [hh, NNReal.coe_inv, mem_Ioi]
      positivity
  -- the difference quotient of the semigroup converges to the generator
  have hd : Tendsto (fun t : ℝ => t⁻¹ • ((exp (t • toCLM L) : Op H →L[ℂ] Op H) - 1))
      (𝓝[>] 0) (𝓝 (toCLM L)) := by
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (toCLM L) (0 : ℝ)).tendsto_slope_zero
    have h2 := h1.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt (mem_Ioi.mp hx))
    simpa only [zero_add, zero_smul ℝ (toCLM L), exp_zero, one_mul] using h2
  have h1 : Tendsto (fun n => ((h (φ n) : ℝ)⁻¹ • ((exp ((h (φ n) : ℝ) • toCLM L)
      : Op H →L[ℂ] Op H) - 1)) (s (φ n)).op) atTop (𝓝 (toCLM L σ.op)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp ((hd.comp h0).prodMk_nhds hlim)
  have h2 : L σ.op = 0 := by
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
    have h3 := hs (φ n)
    rw [expMap_apply, ofReal_smul_clm] at h3
    simp only [_root_.smul_apply, _root_.sub_apply, one_apply_eq_self, h3,
      sub_self, smul_zero]
  exact ⟨σ, fun t => DensityOperator.ext (by rw [hL, expMap_apply_of_eq_zero h2])⟩

end PhysicsMath.QuantumMechanics.OpenSystems
