module

public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Boxes
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Regularity
public import PhysicsMath.StatisticalMechanics.IsingModel.Sharpness.Fluctuations

/-!
# The magnetization sets in at or below Onsager's critical coupling

`β_c(2) ≤ K_c = ½ log (1 + √2)`. Below `β_c` the variance of the energy of a finite box is at most
proportional to its number of sites (`Sharpness/Fluctuations`), so `C β²/2 - log Z / |Λ|` is convex
on `[0, β₁]` for every `β₁ < β_c`. The convexity survives the limit of large boxes, which by
Onsager's solution gives `C β²/2 - p(β)`. So `p'' ≤ C` away from `K_c`, while `p''` diverges at
`K_c`: hence `K_c` cannot lie below `β_c`. No limit is exchanged with a derivative.

## Physical assumptions
The nearest-neighbour ferromagnetic Ising model; its Gibbs state is the canonical distribution.

## Main results
- `criticalInverseTemperature_two_le`: `β_c(2) ≤ K_c`

## References
- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. **65**, 117 (1944)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Filter Set Real PhysicsMath.StatisticalMechanics.Canonical
open scoped Topology

variable {C β₁ : ℝ}

theorem card_box_two (L : ℕ) : (box 2 L).card = (2 * L + 1) ^ 2 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (torusSiteEquiv L), Fintype.card_prod,
    Fintype.card_fin, sq]

/-- A bound on the variance of the energy makes `C β²/2 - log Z / |Λ|` convex. -/
private theorem convexOn_sub_log_partitionFunction {Λ : Finset (Site 2)} (hΛ : 0 < Λ.card)
    (h : ∀ β ∈ Ioo 0 β₁,
      energyVariance (energy Λ 0 1) (canonical (energy Λ 0 1) β) ≤ C * Λ.card) :
    ConvexOn ℝ (Ioo 0 β₁)
      fun β => C * β ^ 2 / 2 - log (partitionFunction (energy Λ 0 1) β) / Λ.card := by
  set E := energy Λ 0 1 with hE
  have hn : (0 : ℝ) < Λ.card := by exact_mod_cast hΛ
  have hf : ∀ β, HasDerivAt
      (fun b => C * b ^ 2 / 2 - log (partitionFunction E b) / Λ.card)
      (C * β - -meanEnergy E (canonical E β) / Λ.card) β := by
    intro β
    have h1 : HasDerivAt (fun b : ℝ => C * b ^ 2 / 2) (C * β) β :=
      (((hasDerivAt_pow 2 β).const_mul C).div_const 2).congr_deriv (by push_cast; ring)
    exact h1.sub ((hasDerivAt_log_partitionFunction E β).div_const _)
  have hf' : ∀ β, HasDerivAt
      (fun b => C * b - -meanEnergy E (canonical E b) / Λ.card)
      (C - energyVariance E (canonical E β) / Λ.card) β := by
    intro β
    have h1 : HasDerivAt (fun b : ℝ => C * b) C β :=
      ((hasDerivAt_id β).const_mul C).congr_deriv (mul_one C)
    have h2 := (hasStrictDerivAt_meanEnergy_canonical E β).hasDerivAt.neg.congr_deriv (neg_neg _)
    exact h1.sub (h2.div_const _)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo 0 β₁)
    (fun β _ => (hf β).continuousAt.continuousWithinAt) (fun β _ => (hf β).hasDerivWithinAt)
    (fun β _ => (hf' β).hasDerivWithinAt) fun β hβ => ?_
  rw [interior_Ioo] at hβ
  rw [sub_nonneg, div_le_iff₀ hn]
  exact h β hβ

/-- The bound survives the limit of large boxes. -/
private theorem convexOn_sub_onsagerFreeEntropy
    (h : ∀ (L : ℕ), ∀ β ∈ Ioo 0 β₁,
      energyVariance (energy (box 2 L) 0 1) (canonical (energy (box 2 L) 0 1) β)
        ≤ C * (box 2 L).card) :
    ConvexOn ℝ (Ioo 0 β₁) fun β => C * β ^ 2 / 2 - onsagerFreeEntropy β β := by
  have hlim : ∀ β ∈ Ioo 0 β₁, Tendsto (fun L : ℕ => C * β ^ 2 / 2
        - log (partitionFunction (energy (box 2 L) 0 1) β) / (box 2 L).card) atTop
      (𝓝 (C * β ^ 2 / 2 - onsagerFreeEntropy β β)) := by
    intro β hβ
    have h := tendsto_log_partitionFunction_box (J := 1) (η := 0) one_pos hβ.1 (by simp)
    rw [mul_one] at h
    refine (h.const_sub _).congr fun L => ?_
    rw [card_box_two]
    push_cast
    ring
  refine ⟨convex_Ioo 0 β₁, fun x hx y hy a b ha hb hab => ?_⟩
  refine le_of_tendsto_of_tendsto' (hlim _ (convex_Ioo 0 β₁ hx hy ha hb hab))
    (((hlim x hx).const_mul a).add ((hlim y hy).const_mul b)) fun L => ?_
  have hcard : 0 < (box 2 L).card := by
    rw [card_box_two]
    positivity
  exact (convexOn_sub_log_partitionFunction hcard (h L)).2 hx hy ha hb hab

/-- **The spontaneous magnetization of the square lattice sets in at or below Onsager's critical
coupling**: `β_c(2) ≤ ½ log (1 + √2)`. -/
theorem criticalInverseTemperature_two_le :
    criticalInverseTemperature 2 ≤ isingCriticalCoupling := by
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨β₁, h1, h2⟩ := exists_between hlt
  have hKc := isingCriticalCoupling_pos
  obtain ⟨C, hC⟩ := energyVariance_le_of_lt_critical le_rfl h2
  have hconv := convexOn_sub_onsagerFreeEntropy (C := C) (β₁ := β₁) fun L β hβ =>
    hC _ β (Ioo_subset_Icc_self hβ)
  have hderiv : ∀ K ∈ Ioo 0 β₁, HasDerivAt (fun K => C * K ^ 2 / 2 - onsagerFreeEntropy K K)
      (C * K - isingSlope K) K := by
    intro K hK
    have h : HasDerivAt (fun b : ℝ => C * b ^ 2 / 2) (C * K) K :=
      (((hasDerivAt_pow 2 K).const_mul C).div_const 2).congr_deriv (by push_cast; ring)
    exact h.sub (hasDerivAt_onsagerFreeEntropy hK.1)
  have hmono : MonotoneOn (fun K => C * K - isingSlope K) (Ioo 0 β₁) :=
    (hconv.monotoneOn_deriv fun K hK => (hderiv K hK).differentiableAt).congr
      fun K hK => (hderiv K hK).deriv
  have hbound : ∀ K ∈ Ioo 0 β₁, K ≠ isingCriticalCoupling → isingCurvature K ≤ C := by
    intro K hK hne
    have h : HasDerivAt (fun K => C * K - isingSlope K) (C - isingCurvature K) K :=
      (((hasDerivAt_id K).const_mul C).congr_deriv (mul_one C)).sub
        (hasDerivAt_isingSlope hK.1 hne)
    have h0 := hmono.derivWithin_nonneg (x := K)
    rw [derivWithin_of_isOpen isOpen_Ioo hK, h.deriv] at h0
    exact sub_nonneg.mp h0
  have hev : ∀ᶠ K in 𝓝[≠] isingCriticalCoupling, False := by
    filter_upwards [tendsto_isingCurvature.eventually_gt_atTop C,
      nhdsWithin_le_nhds (Ioo_mem_nhds hKc h1), self_mem_nhdsWithin] with K hgt hK hne
    exact (hbound K hK hne).not_gt hgt
  exact hev.exists.elim fun _ h => h

end PhysicsMath.StatisticalMechanics.IsingModel
