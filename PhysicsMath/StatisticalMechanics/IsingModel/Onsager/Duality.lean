module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Formula

/-!
# Kramers–Wannier duality and the critical point

The formula of `FreeEnergy` satisfies Kramers and Wannier's duality,

`p(K₂*, K₁*) = p(K₁, K₂) - ½ log (sinh 2K₁ sinh 2K₂)`,

and it is symmetric in the two couplings. The smallest energy of the fermions is
`ε(0) = 2 |K₁* - K₂|`; the gap closes exactly on the line `sinh 2K₁ sinh 2K₂ = 1`, for equal
couplings at `K_c = ½ log (1 + √2)`.

## Physical assumptions
Those of `FreeEnergy`.

## Not covered
That the phase transition of unequal couplings lies on the critical line. For equal couplings the
spontaneous magnetization sets in at `K_c` (`CriticalPoint`), and the singularity of the free
energy there is treated in `Regularity`.

## Main definitions
- `isingCriticalCoupling`: `K_c = ½ log (1 + √2)`

## Main results
- `onsagerFreeEntropy_comm`: the couplings can be exchanged
- `onsagerFreeEntropy_dual`, `onsagerFreeEntropy_dual_self`: the duality
- `two_mul_abs_le_onsagerEnergy`, `onsagerEnergy_zero`: the gap is `2 |K₁* - K₂|`
- `onsagerEnergy_zero_eq_zero_iff`: it closes exactly for `sinh 2K₁ sinh 2K₂ = 1`
- `exists_onsagerArg_eq_zero_iff`: there, and only there, the integrand of the double integral is
  singular
- `sinh_two_mul_isingCriticalCoupling`, `dualCoupling_eq_self_iff`: `K_c` is the self-dual point
- `lt_dualCoupling_of_lt_isingCriticalCoupling`: `K < K*` below `K_c`

## References
- H. A. Kramers, G. H. Wannier, *Statistics of the two-dimensional ferromagnet. Part I*, Phys. Rev.
  **60**, 252 (1941)
- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. **65**, 117 (1944)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Real Finset Filter
open scoped Topology

variable {K K₁ K₂ : ℝ}

/-- Exchanging rows and columns of the torus exchanges the couplings. -/
theorem torusPartitionFunction_comm (M N : ℕ) [NeZero M] [NeZero N] (K₁ K₂ : ℝ) :
    torusPartitionFunction M N K₁ K₂ = torusPartitionFunction N M K₂ K₁ := by
  refine Fintype.sum_equiv (Equiv.piComm fun (_ : Fin M) (_ : Fin N) => ℤˣ) _ _ fun σ => ?_
  congr 2
  rw [torusEnergy, torusEnergy, sum_comm]
  congr 1
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => add_comm _ _

/-- **The free energy is symmetric in the two couplings.** -/
theorem onsagerFreeEntropy_comm (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    onsagerFreeEntropy K₁ K₂ = onsagerFreeEntropy K₂ K₁ := by
  have hdiag : Tendsto (fun n : ℕ => (n, n)) atTop atTop := tendsto_atTop_diagonal
  have h1 := (tendsto_log_torusPartitionFunction hK₁ hK₂.le).comp hdiag
  have h2 := (tendsto_log_torusPartitionFunction hK₂ hK₁.le).comp hdiag
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  simp only [Function.comp_apply]
  rw [torusPartitionFunction_comm]

/-- The one-particle energies are the same in the dual model. -/
theorem onsagerEnergy_dual (hK₂ : 0 < K₂) (q : ℝ) :
    onsagerEnergy (dualCoupling K₂) (dualCoupling K₁) q = onsagerEnergy K₁ K₂ q := by
  rw [onsagerEnergy, onsagerEnergy, dispersionArg, dispersionArg,
    dualCoupling_dualCoupling hK₂]
  congr 1
  ring

/-- **Kramers–Wannier duality**: `p(K₂*, K₁*) = p(K₁, K₂) - ½ log (sinh 2K₁ sinh 2K₂)`. -/
theorem onsagerFreeEntropy_dual (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    onsagerFreeEntropy (dualCoupling K₂) (dualCoupling K₁)
      = onsagerFreeEntropy K₁ K₂ - log (sinh (2 * K₁) * sinh (2 * K₂)) / 2 := by
  have h1 : 0 < sinh (2 * K₁) := sinh_pos_iff.mpr (mul_pos two_pos hK₁)
  have h2 : 0 < sinh (2 * K₂) := sinh_pos_iff.mpr (mul_pos two_pos hK₂)
  simp only [onsagerFreeEntropy, onsagerEnergy_dual hK₂]
  rw [sinh_two_dualCoupling hK₂, log_mul two_ne_zero (inv_ne_zero h2.ne'), log_inv,
    log_mul two_ne_zero h1.ne', log_mul h1.ne' h2.ne']
  ring

/-- The duality for equal couplings: `p(K*) = p(K) - log sinh 2K`. -/
theorem onsagerFreeEntropy_dual_self (hK : 0 < K) :
    onsagerFreeEntropy (dualCoupling K) (dualCoupling K)
      = onsagerFreeEntropy K K - log (sinh (2 * K)) := by
  have h : sinh (2 * K) ≠ 0 := (sinh_pos_iff.mpr (mul_pos two_pos hK)).ne'
  rw [onsagerFreeEntropy_dual hK hK, log_mul h h, add_self_div_two]

/-- The energy at `q = 0`. -/
theorem onsagerEnergy_zero (K₁ K₂ : ℝ) :
    onsagerEnergy K₁ K₂ 0 = 2 * |dualCoupling K₁ - K₂| := by
  have h : dispersionArg K₁ K₂ 0 = cosh (2 * |dualCoupling K₁ - K₂|) := by
    rw [dispersionArg, cos_zero, mul_one, ← cosh_sub, ← mul_sub,
      ← abs_of_pos (two_pos (α := ℝ)), ← abs_mul, cosh_abs, abs_of_pos two_pos]
  rw [onsagerEnergy, h, arcosh_cosh (by positivity)]

/-- **The gap**: every one-particle energy is at least `2 |K₁* - K₂|`. -/
theorem two_mul_abs_le_onsagerEnergy (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (q : ℝ) :
    2 * |dualCoupling K₁ - K₂| ≤ onsagerEnergy K₁ K₂ q := by
  have h0 : ∀ q, 0 < dispersionArg K₁ K₂ q := fun q =>
    zero_lt_one.trans_le (one_le_dispersionArg hK₁ hK₂ q)
  rw [← onsagerEnergy_zero, onsagerEnergy, onsagerEnergy, arcosh_le_arcosh (h0 0) (h0 q),
    dispersionArg, dispersionArg, cos_zero]
  have hs : 0 ≤ sinh (2 * dualCoupling K₁) * sinh (2 * K₂) := by
    have := dualCoupling_pos hK₁
    exact mul_nonneg (sinh_nonneg_iff.mpr (by positivity)) (sinh_nonneg_iff.mpr (by positivity))
  have := mul_le_mul_of_nonneg_left (cos_le_one q) hs
  linarith

/-- **The gap closes exactly on the critical line** `sinh 2K₁ sinh 2K₂ = 1`. -/
theorem onsagerEnergy_zero_eq_zero_iff (hK₁ : 0 < K₁) (K₂ : ℝ) :
    onsagerEnergy K₁ K₂ 0 = 0 ↔ sinh (2 * K₁) * sinh (2 * K₂) = 1 := by
  have h : sinh (2 * K₁) ≠ 0 := (sinh_pos_iff.mpr (mul_pos two_pos hK₁)).ne'
  rw [onsagerEnergy_zero, mul_eq_zero, or_iff_right two_ne_zero, abs_eq_zero, sub_eq_zero]
  constructor
  · intro heq
    rw [← heq, sinh_two_dualCoupling hK₁, mul_inv_cancel₀ h]
  · intro hprod
    have h2 : sinh (2 * dualCoupling K₁) = sinh (2 * K₂) := by
      rw [sinh_two_dualCoupling hK₁, inv_eq_of_mul_eq_one_right hprod]
    exact mul_left_cancel₀ two_ne_zero (sinh_injective h2)

/-- The argument of the logarithm in Onsager's double integral has a zero exactly on the critical
line. -/
theorem exists_onsagerArg_eq_zero_iff (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) :
    (∃ θ₁ θ₂, onsagerArg K₁ K₂ θ₁ θ₂ = 0) ↔ sinh (2 * K₁) * sinh (2 * K₂) = 1 := by
  have hs : sinh (2 * K₁) ≠ 0 := (sinh_pos_iff.mpr (mul_pos two_pos hK₁)).ne'
  rw [← onsagerEnergy_zero_eq_zero_iff hK₁]
  constructor
  · rintro ⟨θ₁, q, h⟩
    rw [onsagerArg_eq hK₁ hK₂, mul_eq_zero, or_iff_right hs, sub_eq_zero] at h
    have hq : onsagerEnergy K₁ K₂ q = 0 := by
      by_contra hne
      exact ((one_lt_cosh.mpr hne).trans_eq h).not_ge (cos_le_one θ₁)
    have h0 := two_mul_abs_le_onsagerEnergy hK₁ hK₂ q
    rw [hq, ← onsagerEnergy_zero] at h0
    exact le_antisymm h0 (onsagerEnergy_nonneg hK₁ hK₂ 0)
  · intro h
    exact ⟨0, 0, by rw [onsagerArg_eq hK₁ hK₂, h, cosh_zero, cos_zero, sub_self, mul_zero]⟩

/-- The **critical coupling** `K_c = ½ log (1 + √2)` of the isotropic model. -/
noncomputable def isingCriticalCoupling : ℝ := log (1 + √2) / 2

theorem isingCriticalCoupling_pos : 0 < isingCriticalCoupling := by
  refine div_pos (log_pos ?_) two_pos
  have : 0 < √2 := sqrt_pos.mpr two_pos
  linarith

theorem sinh_two_mul_isingCriticalCoupling : sinh (2 * isingCriticalCoupling) = 1 := by
  have h : 2 * isingCriticalCoupling = arsinh 1 := by
    rw [isingCriticalCoupling, arsinh, one_pow, one_add_one_eq_two]
    ring
  rw [h, sinh_arsinh]

/-- `sinh 2K = 1` exactly at `K_c`. -/
theorem sinh_two_mul_eq_one_iff : sinh (2 * K) = 1 ↔ K = isingCriticalCoupling := by
  rw [← sinh_two_mul_isingCriticalCoupling, sinh_inj, mul_right_inj' two_ne_zero]

/-- `K_c` is the only coupling that is its own dual. -/
theorem dualCoupling_eq_self_iff (hK : 0 < K) : dualCoupling K = K ↔ K = isingCriticalCoupling := by
  have h : 0 < sinh (2 * K) := sinh_pos_iff.mpr (mul_pos two_pos hK)
  rw [← sinh_two_mul_eq_one_iff, ← mul_right_inj' (two_ne_zero (α := ℝ)), ← sinh_inj,
    sinh_two_dualCoupling hK]
  constructor
  · intro h'
    have h2 : sinh (2 * K) * sinh (2 * K) = 1 := by
      nth_rewrite 1 [← h']
      exact inv_mul_cancel₀ h.ne'
    exact (mul_self_eq_one_iff.mp h2).resolve_right (by linarith)
  · intro h'
    rw [h', inv_one]

/-- Below the critical coupling the dual coupling is larger than the coupling. -/
theorem lt_dualCoupling_of_lt_isingCriticalCoupling (hK : 0 < K) (h : K < isingCriticalCoupling) :
    K < dualCoupling K := by
  have h1 : sinh (2 * K) < 1 := by
    rw [← sinh_two_mul_isingCriticalCoupling, sinh_lt_sinh]
    linarith
  have h2 : isingCriticalCoupling < dualCoupling K := by
    have h3 : 1 < sinh (2 * dualCoupling K) := by
      rw [sinh_two_dualCoupling hK]
      exact (one_lt_inv₀ (sinh_pos_iff.mpr (by positivity))).mpr h1
    rw [← sinh_two_mul_isingCriticalCoupling, sinh_lt_sinh] at h3
    linarith
  exact h.trans h2

end PhysicsMath.StatisticalMechanics.IsingModel
