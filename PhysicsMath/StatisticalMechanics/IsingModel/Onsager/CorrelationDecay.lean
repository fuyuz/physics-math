module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.PeriodicSums
public import PhysicsMath.Mathematics.SectorTrace
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Correlation
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Sectors
public import PhysicsMath.StatisticalMechanics.IsingModel.Sharpness.Decay

/-!
# The decay of the two-point function above the critical temperature

For the isotropic square lattice at any coupling `K > 0` (that is `β J`), and every finite region
with free boundary conditions,

`⟨σ_x σ_y⟩ ≤ e^(-2 (K* - K) ‖y - x‖)`,

`K*` the dual coupling and `‖·‖` the largest of the two coordinates. It is a bound with content for
`K < K_c`, where `K* > K`; there `2 (K* - K)` is the gap `ε(0)` of the transfer matrix.

The free box lies below a torus. On the torus the correlation is a trace of the transfer matrix
with two spins inserted, each of which exchanges the functions of a row that are even and odd
under spin reversal. Above the critical temperature the largest eigenvalues in the two sectors are
given by Onsager's solution, with antiperiodic and periodic momenta, and their ratio tends to
`e^(-ε(0))` as the rows get longer, the two sums of one-particle energies having the same limit.

## Physical assumptions
The nearest-neighbour ferromagnetic Ising model; its Gibbs state is the canonical distribution.

## Main results
- `twoPoint_le_exp_dualCoupling`: the bound in every finite region
- `infiniteTwoPoint_le_exp_dualCoupling`: the bound on the infinite lattice

## Not covered
The matching lower bound, which would identify `1 / (2 (K* - K))` as the correlation length along
an axis; the power of the distance in front of the exponential; unequal couplings; correlations
below the critical temperature.

## References
- B. Kaufman, L. Onsager, *Crystal statistics. III. Short-range order in a binary Ising lattice*,
  Phys. Rev. **76**, 1244 (1949)
- T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of many
  fermions*, Rev. Mod. Phys. **36**, 856 (1964)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Matrix Finset Filter Real PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical
open scoped Topology NNReal symmDiff

variable {N : ℕ} {K : ℝ}

/-- The reversal of all spins of a row, as a matrix. -/
private def reversal (N : ℕ) : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  Matrix.of fun T U => if U = Tᶜ then 1 else 0

private theorem reversal_mul_apply (A : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ)
    (T U : Finset (Fin N)) : (reversal N * A) T U = A Tᶜ U := by
  simp only [Matrix.mul_apply, reversal, of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true]

private theorem mul_reversal_apply (A : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ)
    (T U : Finset (Fin N)) : (A * reversal N) T U = A T Uᶜ := by
  have h : ∀ V : Finset (Fin N), (U = Vᶜ) = (V = Uᶜ) := fun V =>
    propext ⟨fun h => by rw [h, compl_compl], fun h => by rw [h, compl_compl]⟩
  simp only [Matrix.mul_apply, reversal, of_apply, mul_ite, mul_one, mul_zero, h, sum_ite_eq',
    mem_univ, ite_true]

private theorem reversal_mulVec (g : Finset (Fin N) → ℂ) : reversal N *ᵥ g = fun T => g Tᶜ := by
  funext T
  simp only [mulVec, dotProduct, reversal, of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true]

private theorem isHermitian_reversal : (reversal N).IsHermitian := by
  ext T U
  have h : (T = Uᶜ) = (U = Tᶜ) :=
    propext ⟨fun h => by rw [h, compl_compl], fun h => by rw [h, compl_compl]⟩
  simp only [conjTranspose_apply, reversal, of_apply, h]
  split_ifs <;> simp

private theorem reversal_mul_self : reversal N * reversal N = 1 := by
  ext T U
  rw [reversal_mul_apply, reversal, of_apply, compl_compl, Matrix.one_apply]
  simp only [eq_comm]

private theorem commute_reversal_transferMatrix [NeZero N] (K₁ K₂ : ℝ) :
    Commute (reversal N) (transferMatrix N K₁ K₂) := by
  ext T U
  have h : bondWeight K₁ Tᶜ U = bondWeight K₁ T Uᶜ := by
    simp only [bondWeight, rowSpin_compl, neg_mul, mul_neg]
  rw [reversal_mul_apply, mul_reversal_apply]
  simp only [transferMatrix, of_apply, rowWeight_compl, h]

/-- The multiplication by one spin of a row. -/
private def spinMatrix (j : Fin N) : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  diagonal fun T => (rowSpin T j : ℂ)

private theorem isHermitian_spinMatrix (j : Fin N) : (spinMatrix j).IsHermitian := by
  refine isHermitian_diagonal_of_self_adjoint _ (funext fun T => ?_)
  simp

private theorem spinMatrix_mul_self (j : Fin N) : spinMatrix j * spinMatrix j = 1 := by
  rw [spinMatrix, diagonal_mul_diagonal, ← diagonal_one]
  refine congrArg _ (funext fun T => ?_)
  rw [← Complex.ofReal_mul, rowSpin_mul_self, Complex.ofReal_one]

private theorem spinMatrix_mul_reversal (j : Fin N) :
    spinMatrix j * reversal N = -(reversal N * spinMatrix j) := by
  ext T U
  rw [Matrix.neg_apply, spinMatrix, diagonal_mul, mul_diagonal, reversal, of_apply]
  split_ifs with h
  · rw [h, rowSpin_compl]
    push_cast
    ring
  · rw [mul_zero, zero_mul, neg_zero]

/-- The bound on a torus with long rows: `(λ_- / λ_+)^m`, from the largest eigenvalues in the two
sectors. -/
private theorem twoPoint_le_pow_eigenvalues [NeZero N] (hK : 0 < K)
    (hdual : K < dualCoupling K) (κ : Fin 2) {L m : ℕ} (hm : 0 < m) (hN : 2 * L + 1 ≤ N)
    {x y : Site 2} (hx : x ∈ box 2 L) (hy : y ∈ box 2 L) (hxy : y κ - x κ = m)
    (hlt : Real.exp ((∑ k, onsagerEnergy K K (closingMomentum 0 N k)) / 2
        - onsagerEnergy K K 0) < Real.exp ((∑ k, onsagerEnergy K K (antiMomentum N k)) / 2)) :
    twoPoint (box 2 L) K x y
      ≤ (Real.exp (((∑ k, onsagerEnergy K K (closingMomentum 0 N k))
          - ∑ k, onsagerEnergy K K (antiMomentum N k)) / 2 - onsagerEnergy K K 0)) ^ m := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one.mpr hm
  set B := transferScale N K * Real.exp ((∑ k, onsagerEnergy K K (closingMomentum 0 N k)) / 2
    - onsagerEnergy K K 0) with hB
  have hc := transferScale_pos (N := N) hK
  have hratio : B / onsagerEigenvalue N K K
      = Real.exp (((∑ k, onsagerEnergy K K (closingMomentum 0 N k))
          - ∑ k, onsagerEnergy K K (antiMomentum N k)) / 2 - onsagerEnergy K K 0) := by
    rw [hB, onsagerEigenvalue, mul_div_mul_left _ _ hc.ne', ← Real.exp_sub]
    congr 1
    ring
  rw [← hratio]
  obtain ⟨j, j', hcorr⟩ := twoPoint_box_le_torus hK.le κ hN hx hy
  have hpos := posDef_transferMatrix (N := N) hK K
  obtain ⟨g, hg0, _, hg⟩ := exists_even_eigenvector_transferMatrix (N := N) hK hK.le hdual
  have hmax : ∀ (ν : ℝ) (φ : Finset (Fin N) → ℂ), φ ≠ 0 →
      transferMatrix N K K *ᵥ φ = (ν : ℂ) • φ → ν ≤ onsagerEigenvalue N K K :=
    fun ν φ h0 h => le_onsagerEigenvalue_of_eigenvector hK hK.le h0 h
  have hodd : ∀ (ν : ℝ) (φ : Finset (Fin N) → ℂ), φ ≠ 0 → reversal N *ᵥ φ = -φ →
      transferMatrix N K K *ᵥ φ = (ν : ℂ) • φ → ν ≤ B := fun ν φ h0 hP h => by
    refine le_of_odd_eigenvector_transferMatrix hK hK.le hdual h0 (fun T => ?_) h
    rw [reversal_mulVec] at hP
    rw [← Pi.neg_apply]
    exact congrFun hP T
  refine le_pow_of_mul_trace_le hpos isHermitian_reversal reversal_mul_self
    (commute_reversal_transferMatrix K K) (isHermitian_spinMatrix j) (spinMatrix_mul_self j)
    (spinMatrix_mul_reversal j) (isHermitian_spinMatrix j') (spinMatrix_mul_self j')
    (spinMatrix_mul_reversal j') (by positivity)
    (mul_lt_mul_of_pos_left hlt hc) hmax ⟨g, hg0, hg⟩ hodd ?_
  filter_upwards [eventually_ge_atTop (2 * L + 1)] with k hk
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.mpr (show 0 < k by omega)
  have htr : 0 ≤ (transferMatrix N K K ^ (a + 1 + (b + 1))).trace.re := by
    rw [trace_transferMatrix_pow, Complex.ofReal_re]
    exact (partitionFunction_pos _ _).le
  have h := hcorr (a + 1 + (b + 1)) (by omega) (Fin.natAdd (a + 1) 0)
    (by rw [hxy, Fin.val_natAdd, Fin.val_zero, add_zero])
  exact (mul_le_mul_of_nonneg_right h htr).trans_eq (torusCorr_mul_trace hK.le a b j j')

/-- The energies of the isotropic model as a function of the momentum, above the critical
temperature, are smooth. -/
private theorem contDiff_onsagerEnergy (hK : 0 < K) (hdual : K < dualCoupling K) :
    ContDiff ℝ 2 (onsagerEnergy K K) := by
  have h1 : ∀ q, 1 < dispersionArg K K q := fun q => by
    rw [← cosh_onsagerEnergy hK hK.le, one_lt_cosh]
    exact (lt_of_lt_of_le (mul_pos two_pos (abs_pos.mpr (sub_ne_zero.mpr hdual.ne')))
      (two_mul_abs_le_onsagerEnergy hK hK.le q)).ne'
  have hd : ContDiff ℝ 2 (dispersionArg K K) := by
    unfold dispersionArg
    exact contDiff_const.sub (contDiff_const.mul contDiff_cos)
  have hsq : ∀ q, dispersionArg K K q ^ 2 - 1 ≠ 0 := fun q =>
    (sub_pos.mpr (one_lt_pow₀ (h1 q) two_ne_zero)).ne'
  have h : onsagerEnergy K K
      = fun q => log (dispersionArg K K q + √(dispersionArg K K q ^ 2 - 1)) := by
    funext q
    rw [onsagerEnergy, arcosh]
  rw [h]
  refine (hd.add (((hd.pow 2).sub contDiff_const).sqrt hsq)).log fun q => ?_
  exact (add_pos_of_pos_of_nonneg (zero_lt_one.trans (h1 q)) (sqrt_nonneg _)).ne'

/-- The sums of the one-particle energies over the periodic and the antiperiodic momenta differ
by less and less as the rows get longer. -/
private theorem tendsto_sum_onsagerEnergy_sub (hK : 0 < K) (hdual : K < dualCoupling K) :
    Tendsto (fun N : ℕ => (∑ k, onsagerEnergy K K (closingMomentum 0 N k))
      - ∑ k, onsagerEnergy K K (antiMomentum N k)) atTop (𝓝 0) := by
  have hper : Function.Periodic (onsagerEnergy K K) (2 * π) := fun q => by
    simp only [onsagerEnergy, dispersionArg, cos_add_two_pi]
  refine (tendsto_sum_periodic_sub_shifted (contDiff_onsagerEnergy hK hdual) hper).congr
    fun N => ?_
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [closingMomentum, antiMomentum, Nat.cast_zero, add_zero, mul_right_comm]

/-- The bound for two sites of a box whose coordinates differ by `m` in the direction `κ`. -/
private theorem twoPoint_box_le_exp (hK : 0 < K) (hdual : K < dualCoupling K) (κ : Fin 2)
    {L m : ℕ} {x y : Site 2} (hx : x ∈ box 2 L) (hy : y ∈ box 2 L) (hxy : y κ - x κ = m) :
    twoPoint (box 2 L) K x y ≤ Real.exp (-(2 * (dualCoupling K - K)) * m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, mul_zero, Real.exp_zero]
    exact twoPoint_le_one hK.le _ _ _
  have h0 : onsagerEnergy K K 0 = 2 * (dualCoupling K - K) := by
    rw [onsagerEnergy_zero, abs_of_pos (sub_pos.mpr hdual)]
  have hsum := tendsto_sum_onsagerEnergy_sub hK hdual
  have hexp : Tendsto (fun N : ℕ => (Real.exp (((∑ k, onsagerEnergy K K (closingMomentum 0 N k))
        - ∑ k, onsagerEnergy K K (antiMomentum N k)) / 2 - onsagerEnergy K K 0)) ^ m) atTop
      (𝓝 (Real.exp (0 / 2 - onsagerEnergy K K 0) ^ m)) :=
    (((hsum.div_const 2).sub_const _).rexp).pow m
  have hlim : Real.exp (0 / 2 - onsagerEnergy K K 0) ^ m
      = Real.exp (-(2 * (dualCoupling K - K)) * m) := by
    rw [← Real.exp_natCast_mul, h0]
    congr 1
    ring
  rw [hlim] at hexp
  refine ge_of_tendsto hexp ?_
  have hgap : 0 < onsagerEnergy K K 0 := by
    rw [h0]
    linarith
  filter_upwards [eventually_ge_atTop (2 * L + 1),
    hsum.eventually (gt_mem_nhds hgap)] with N hN hlt
  have : NeZero N := ⟨by omega⟩
  refine twoPoint_le_pow_eigenvalues hK hdual κ hm hN hx hy hxy (Real.exp_lt_exp.mpr ?_)
  linarith

/-- **The two-point function is bounded through the dual coupling**: on the isotropic square
lattice `⟨σ_x σ_y⟩ ≤ e^(-2 (K* - K) ‖y - x‖)` for every `K > 0` and every finite region, `‖·‖`
the largest of the two coordinates. For `K ≥ K_c`, where `K* ≤ K`, the bound is trivial. -/
theorem twoPoint_le_exp_dualCoupling (hK : 0 < K) (Λ : Finset (Site 2)) (x y : Site 2) :
    twoPoint Λ K x y ≤ Real.exp (-(2 * (dualCoupling K - K)) * ‖y - x‖) := by
  by_cases hdual : K < dualCoupling K
  swap
  · refine (twoPoint_le_one hK.le _ _ _).trans (one_le_exp ?_)
    exact mul_nonneg (by linarith [not_lt.mp hdual]) (norm_nonneg _)
  by_cases hx : x ∈ Λ
  swap
  · rw [twoPoint_of_notMem_left hx]
    exact (Real.exp_pos _).le
  by_cases hy : y ∈ Λ
  swap
  · rw [twoPoint_of_notMem_right hy]
    exact (Real.exp_pos _).le
  obtain ⟨L, hL⟩ := exists_subset_box Λ
  refine (twoPoint_mono_region hL hK.le x y).trans ?_
  -- the direction in which the two sites are farthest apart
  obtain ⟨κ, hκ⟩ := Finite.exists_max fun i => ‖(y - x) i‖
  have hnorm : ‖y - x‖ = |((y κ - x κ : ℤ) : ℝ)| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_) ?_
    · exact (hκ i).trans_eq (by rw [Pi.sub_apply, Int.norm_eq_abs])
    · rw [← Int.norm_eq_abs, ← Pi.sub_apply]
      exact norm_le_pi_norm _ _
  have key : ∀ a ∈ box 2 L, ∀ b ∈ box 2 L, a κ ≤ b κ →
      twoPoint (box 2 L) K a b
        ≤ Real.exp (-(2 * (dualCoupling K - K)) * |((b κ - a κ : ℤ) : ℝ)|) := by
    intro a ha b hb hab
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
    have h := twoPoint_box_le_exp hK hdual κ ha hb hm
    rwa [hm, Int.cast_natCast, Nat.abs_cast]
  rw [hnorm]
  rcases le_total (x κ) (y κ) with h | h
  · exact key x (hL hx) y (hL hy) h
  · rw [twoPoint_comm, ← abs_neg, ← Int.cast_neg, neg_sub]
    exact key y (hL hy) x (hL hx) h

/-- **The bound on the infinite lattice**: `⟨σ_0 σ_x⟩ ≤ e^(-2 (K* - K) ‖x‖)`. -/
theorem infiniteTwoPoint_le_exp_dualCoupling (hK : 0 < K) (x : Site 2) :
    infiniteTwoPoint K x ≤ Real.exp (-(2 * (dualCoupling K - K)) * ‖x‖) :=
  ciSup_le fun L => by simpa only [sub_zero] using twoPoint_le_exp_dualCoupling hK (box 2 L) 0 x

end PhysicsMath.StatisticalMechanics.IsingModel
