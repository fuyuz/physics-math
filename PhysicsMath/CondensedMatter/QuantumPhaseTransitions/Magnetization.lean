module

public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.Criticality

/-!
# The transverse magnetization

In the ground states of the rings with `J > 0` and `h > 0` the mean transverse magnetization
`(1/N) ∑_j ⟨σˣ_j⟩` tends to `-∂e/∂h`. The proof is the theorem of Hellmann and Feynman in the form
of an inequality: the ground-state energy is concave in the field, with slopes `-∑_j ⟨σˣ_j⟩`. At
the critical field the limit is `2/π`.

## Physical assumptions
Those of `Chain`, with `J > 0` and `h > 0`.

## Main definitions
- `transverseMagnetization φ`

## Main results
- `tendsto_transverseMagnetization`
- `isingEnergySlope_critical`

## References
- P. Pfeuty, Ann. Phys. **57**, 79 (1970)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Matrix Finset Real Filter PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains
open scoped Topology

variable {N : ℕ} [NeZero N] {J h : ℝ}

/-- The mean **transverse magnetization** `(1/N) ∑_j ⟨σˣ_j⟩` in the real state `φ`. -/
noncomputable def transverseMagnetization (φ : Finset (Fin N) → ℝ) : ℝ :=
  (∑ j, (∑ T, φ T * φ (flipSite j T)) / ∑ T, φ T ^ 2) / N

/-- **The Hellmann–Feynman inequality**: the energy at another field is bounded by the energy at
`h` and the magnetization there. -/
theorem chainGroundEnergy_le_of_field {φ : Finset (Fin N) → ℝ}
    (hφ : IsChainGroundState (fun _ => J) (fun _ => h) φ) (h' : ℝ) :
    chainGroundEnergy (N := N) (fun _ => J) (fun _ => h')
      ≤ chainGroundEnergy (N := N) (fun _ => J) (fun _ => h)
        - (h' - h) * (N * transverseMagnetization φ) := by
  have hpos : 0 < ∑ T, φ T ^ 2 := by
    obtain ⟨T, hT⟩ := Function.ne_iff.mp hφ.ne_zero
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hT)
      (single_le_sum (f := fun T => φ T ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ T))
  have hnorm : φ ⬝ᵥ φ = ∑ T, φ T ^ 2 := by
    simp only [dotProduct, sq]
  set X := ∑ T, φ T * ∑ j, φ (flipSite j T) with hX
  have hform : ∀ g : ℝ, φ ⬝ᵥ (chainHamiltonian (fun _ => J) (fun _ => g) *ᵥ φ)
      = (∑ T, bondEnergy (fun _ : Fin N => J) T * φ T ^ 2) - g * X := by
    intro g
    rw [hX, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun T _ => ?_
    rw [chainHamiltonian_mulVec, ← mul_sum]
    ring
  have hE : φ ⬝ᵥ (chainHamiltonian (fun _ => J) (fun _ => h) *ᵥ φ)
      = chainGroundEnergy (N := N) (fun _ => J) (fun _ => h) * ∑ T, φ T ^ 2 := by
    rw [hφ.eigen, dotProduct_smul, smul_eq_mul, hnorm]
  have hvar := lowestEigenvalue_mul_dotProduct_le
    (isSymm_chainHamiltonian (J := fun _ : Fin N => J) (h := fun _ => h')) φ
  rw [hnorm, hform] at hvar
  rw [hform] at hE
  have hm : (N : ℝ) * transverseMagnetization φ = X / ∑ T, φ T ^ 2 := by
    rw [transverseMagnetization, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)),
      ← sum_div, sum_comm, hX]
    simp only [mul_sum]
  rw [hm]
  refine le_of_mul_le_mul_right ?_ hpos
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hpos.ne']
  unfold chainGroundEnergy at hE ⊢
  linear_combination hvar + hE

/-- **The transverse magnetization of the ring** tends to `-∂e/∂h`. -/
theorem tendsto_transverseMagnetization (hJ : 0 < J) (hh : 0 < h)
    (φ : (n : ℕ) → Finset (Fin (n + 1)) → ℝ)
    (hφ : ∀ n, IsChainGroundState (fun _ => J) (fun _ => h) (φ n)) :
    Tendsto (fun n => transverseMagnetization (φ n)) atTop (𝓝 (-isingEnergySlope J h)) := by
  set E : ℝ → ℕ → ℝ := fun g n =>
    chainGroundEnergy (N := n + 1) (fun _ => J) (fun _ => g) / (n + 1 : ℕ) with hE
  have hlim : ∀ g, 0 ≤ g → Tendsto (E g) atTop (𝓝 (isingEnergyDensity J g)) :=
    fun g hg => tendsto_ringGroundEnergy_div hJ hg
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_isingEnergyDensity hJ.ne' h)
  have hineq : ∀ g n, E g n - E h n ≤ -(g - h) * transverseMagnetization (φ n) := by
    intro g n
    have h1 := chainGroundEnergy_le_of_field (hφ n) g
    have h2 : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr n.succ_pos
    simp only [hE]
    rw [← sub_div, div_le_iff₀ h2]
    linear_combination h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnear := Metric.tendsto_nhds.mp hslope (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  set t := min δ h / 2 with ht
  have ht0 : 0 < t := half_pos (lt_min hδ hh)
  have htδ : t < δ := (half_lt_self (lt_min hδ hh)).trans_le (min_le_left _ _)
  have hth : t < h := (half_lt_self (lt_min hδ hh)).trans_le (min_le_right _ _)
  have hside : ∀ s : ℝ, |s| = t → ∀ᶠ n in atTop,
      dist ((E (h + s) n - E h n) / s) (isingEnergySlope J h) < ε := by
    intro s hs
    have hs0 : s ≠ 0 := abs_pos.mp (hs.symm ▸ ht0)
    have h1 : dist (slope (isingEnergyDensity J) h (h + s)) (isingEnergySlope J h) < ε / 2 := by
      refine hball ⟨?_, fun e => hs0 (add_eq_left.mp e)⟩
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, hs]
      exact htδ
    have hg : 0 ≤ h + s := by
      have := neg_abs_le s
      linarith
    have h2 : Tendsto (fun n => (E (h + s) n - E h n) / s) atTop
        (𝓝 (slope (isingEnergyDensity J) h (h + s))) := by
      rw [slope_def_field, add_sub_cancel_left]
      exact ((hlim _ hg).sub (hlim h hh.le)).div_const s
    filter_upwards [Metric.tendsto_nhds.mp h2 (ε / 2) (half_pos hε)] with n hn
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hn h1).trans_eq (add_halves ε))
  filter_upwards [hside t (abs_of_pos ht0), hside (-t) (by rw [abs_neg, abs_of_pos ht0])]
    with n h1 h2
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  have h3 : (E (h + t) n - E h n) / t ≤ -transverseMagnetization (φ n) := by
    rw [div_le_iff₀ ht0]
    have := hineq (h + t) n
    rw [add_sub_cancel_left] at this
    linear_combination this
  have h4 : -transverseMagnetization (φ n) ≤ (E (h + -t) n - E h n) / -t := by
    rw [le_div_iff_of_neg (neg_neg_iff_pos.mpr ht0)]
    have := hineq (h + -t) n
    rw [add_sub_cancel_left] at this
    linear_combination this
  exact ⟨by linarith only [h2.2, h4], by linarith only [h1.1, h3]⟩

/-- At the critical field the transverse magnetization is `2/π`. -/
theorem isingEnergySlope_critical (hJ : 0 < J) : isingEnergySlope J J = -(2 / π) := by
  have h1 : ∫ q in (0 : ℝ)..π, (J - J * cos q) / √(J ^ 2 + J ^ 2 - 2 * J * J * cos q)
      = ∫ q in (0 : ℝ)..π, sin (q / 2) := by
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [Set.uIcc_of_le pi_pos.le] at hq
    have hs : 0 ≤ sin (q / 2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hq.1]) (by linarith [hq.2, pi_pos])
    have hc : cos q = 1 - 2 * sin (q / 2) ^ 2 := by
      conv_lhs => rw [show q = 2 * (q / 2) by ring]
      rw [cos_two_mul, cos_sq']
      ring
    have h2 : J ^ 2 + J ^ 2 - 2 * J * J * cos q = (2 * J * sin (q / 2)) ^ 2 := by
      rw [hc]
      ring
    have h3 : J - J * cos q = 2 * J * sin (q / 2) * sin (q / 2) := by
      rw [hc]
      ring
    rw [h2, h3, sqrt_sq (mul_nonneg (mul_nonneg zero_le_two hJ.le) hs)]
    rcases hs.lt_or_eq with h4 | h4
    · exact mul_div_cancel_left₀ _ (mul_pos (mul_pos two_pos hJ) h4).ne'
    · rw [← h4, mul_zero, zero_div]
  have h4 : ∫ q in (0 : ℝ)..π, sin (q / 2) = 2 := by
    rw [intervalIntegral.integral_comp_div (fun x => sin x) two_ne_zero, zero_div, integral_sin,
      cos_zero, cos_pi_div_two, sub_zero, smul_eq_mul, mul_one]
  rw [isingEnergySlope, h1, h4, neg_div]

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
