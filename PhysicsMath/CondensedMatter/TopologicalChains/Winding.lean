module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The bulk of the Su–Schrieffer–Heeger chain: energy gap and winding number

The chain has two sites `A`, `B` per cell, a hopping amplitude `v` between the two sites of a cell
and `w` between the site `B` of a cell and the site `A` of the next one. The infinite periodic
system is solved by Bloch waves `ψ_n = e^{-ikn} u`, on which the Hamiltonian acts as the `2 × 2`
matrix `[[0, h(k)], [conj h(k), 0]]` with `h(k) = v + w e^{ik}`. The sign in the exponent of the
Bloch wave is a convention; the other one gives `v + w e^{-ik}` and reverses the sign of the winding
number.

## Physical assumptions
Non-interacting electrons, one orbital per site, nearest-neighbour hopping. No law of nature
beyond the Schrödinger equation is involved, and it is not used here: all statements are about the
Hamiltonian, which is an input.

## Main definitions
- `bloch v w k`: the off-diagonal element `h(k) = v + w e^{ik}`
- `blochHamiltonian v w k`: the Bloch Hamiltonian
- `infiniteHamiltonian v w`: the Hamiltonian of the infinite periodic chain, as a map of sequences
- `windingNumber v w`: `(1 / 2πi) ∫₀^{2π} h'(k) / h(k) dk`

## Main results
- `infiniteHamiltonian_blochWave`: Bloch waves reduce the Hamiltonian to the Bloch Hamiltonian
- `hasEigenvalue_blochHamiltonian_iff`: the energies are `±‖h(k)‖`
- `gapped_iff`: `h(k) ≠ 0` for all `k` ↔ `‖v‖ ≠ ‖w‖`
- `windingNumber_of_norm_lt`, `windingNumber_of_norm_gt`: the winding number is `1` or `0`
- `windingNumber_eq_of_gapped_path`: it is constant along paths that keep the gap open
- `exists_gap_closing`: the two phases cannot be connected without closing the gap

## Not covered
Interactions; the general classification of topological phases; two- and three-dimensional
systems; general finite-range models, for which the winding number of `det h(k)` and the
correspondence with edge states are the content of the index theorem for Toeplitz operators. The
spectrum of the infinite chain as an operator on `ℓ²(ℤ)` is not computed: the bulk is described by
its Bloch Hamiltonians.

## References
- W. P. Su, J. R. Schrieffer, A. J. Heeger, *Solitons in polyacetylene*, Phys. Rev. Lett. **42**,
  1698 (1979)
- J. K. Asbóth, L. Oroszlány, A. Pályi, *A Short Course on Topological Insulators*, Ch. 1
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TopologicalChains

open Complex Matrix
open scoped Real ComplexConjugate

/-- The off-diagonal element `h(k) = v + w e^{ik}` of the Bloch Hamiltonian. -/
noncomputable def bloch (v w : ℂ) (k : ℝ) : ℂ := v + w * exp (k * I)

/-- The **Bloch Hamiltonian** of the chain at the wave number `k`, in the basis of the two sites
of a cell. -/
noncomputable def blochHamiltonian (v w : ℂ) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, bloch v w k; conj (bloch v w k), 0]

/-- The Hamiltonian of the infinite periodic chain, acting on the amplitudes `(ψ_A n, ψ_B n)`:
`(Hψ)_A n = v ψ_B n + w ψ_B (n - 1)` and `(Hψ)_B n = conj v ψ_A n + conj w ψ_A (n + 1)`. -/
noncomputable def infiniteHamiltonian (v w : ℂ) (ψ : ℤ → ℂ × ℂ) : ℤ → ℂ × ℂ :=
  fun n => (v * (ψ n).2 + w * (ψ (n - 1)).2, conj v * (ψ n).1 + conj w * (ψ (n + 1)).1)

/-- **Bloch's reduction**: on the wave `ψ_n = e^{-ikn} u` the Hamiltonian of the infinite chain
acts on the amplitudes `u` as the Bloch Hamiltonian. -/
theorem infiniteHamiltonian_blochWave (v w : ℂ) (k : ℝ) (u : Fin 2 → ℂ) (n : ℤ) :
    infiniteHamiltonian v w (fun m => (exp (-(k * I) * m) * u 0, exp (-(k * I) * m) * u 1)) n
      = (exp (-(k * I) * n) * (blochHamiltonian v w k *ᵥ u) 0,
        exp (-(k * I) * n) * (blochHamiltonian v w k *ᵥ u) 1) := by
  have hm : exp (-(k * I) * ((n - 1 : ℤ) : ℂ)) = exp (-(k * I) * n) * exp (k * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hp : exp (-(k * I) * ((n + 1 : ℤ) : ℂ)) = exp (-(k * I) * n) * conj (exp (k * I)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    rw [map_mul, conj_ofReal, conj_I]
    push_cast
    ring
  simp only [infiniteHamiltonian, hm, hp, blochHamiltonian, bloch, mulVec, dotProduct,
    Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, map_add, map_mul, Prod.mk.injEq]
  constructor <;> ring

/-- The Bloch Hamiltonian is Hermitian. -/
theorem isHermitian_blochHamiltonian (v w : ℂ) (k : ℝ) : (blochHamiltonian v w k).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochHamiltonian]

/-- **The bands of the chain**: the energies at the wave number `k` are `±‖h(k)‖`. -/
theorem hasEigenvalue_blochHamiltonian_iff (v w : ℂ) (k : ℝ) (E : ℂ) :
    (∃ u ≠ 0, blochHamiltonian v w k *ᵥ u = E • u) ↔
      E = ‖bloch v w k‖ ∨ E = -‖bloch v w k‖ := by
  have hdet : (blochHamiltonian v w k - scalar (Fin 2) E).det
      = (E - ‖bloch v w k‖) * (E + ‖bloch v w k‖) := by
    have hn : bloch v w k * conj (bloch v w k) = (‖bloch v w k‖ : ℂ) ^ 2 := mul_conj' _
    simp [det_fin_two, blochHamiltonian, hn]
    ring
  have key : (∃ u ≠ 0, blochHamiltonian v w k *ᵥ u = E • u)
      ↔ (blochHamiltonian v w k - scalar (Fin 2) E).det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    rw [sub_mulVec, sub_eq_zero]
    have : scalar (Fin 2) E *ᵥ u = E • u := by
      ext i
      simp [scalar_apply, mulVec_diagonal]
    rw [this]
  rw [key, hdet, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- **The bulk is gapped** (`h(k) ≠ 0` for all `k`) **exactly if** `‖v‖ ≠ ‖w‖`. -/
theorem gapped_iff (v w : ℂ) : (∀ k : ℝ, bloch v w k ≠ 0) ↔ ‖v‖ ≠ ‖w‖ := by
  constructor
  · intro h heq
    by_cases hw : w = 0
    · have hv : v = 0 := by simpa [hw] using heq
      exact h 0 (by simp [bloch, hv, hw])
    · have h1 : ‖-v / w‖ = 1 := by
        rw [norm_div, norm_neg, heq, div_self (norm_ne_zero_iff.mpr hw)]
      refine h (arg (-v / w)) ?_
      have h2 := norm_mul_exp_arg_mul_I (-v / w)
      rw [h1, ofReal_one, one_mul] at h2
      rw [bloch, h2]
      field_simp
      ring
  · intro h k hk
    apply h
    have : v = -(w * exp (k * I)) := eq_neg_of_add_eq_zero_left hk
    rw [this, norm_neg, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- The **winding number** `(1 / 2πi) ∫₀^{2π} h'(k) / h(k) dk` of `h` around zero. It has this
meaning when the bulk is gapped. -/
noncomputable def windingNumber (v w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∫ k in (0 : ℝ)..2 * π, deriv (bloch v w) k / bloch v w k

/-- The derivative of `h`. -/
theorem hasDerivAt_bloch (v w : ℂ) (k : ℝ) :
    HasDerivAt (bloch v w) (w * (exp (k * I) * I)) k := by
  have h : HasDerivAt (fun k : ℝ => (k : ℂ) * I) I k := by
    simpa using (hasDerivAt_id k).ofReal_comp.mul_const I
  exact (h.cexp.const_mul w).const_add v

/-- The winding number as a contour integral over the unit circle. -/
theorem windingNumber_eq_circleIntegral (v : ℂ) {w : ℂ} (hw : w ≠ 0) :
    windingNumber v w = (2 * π * I)⁻¹ * ∮ z in C(0, 1), (z - -v / w)⁻¹ := by
  rw [windingNumber, circleIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun k _ => ?_
  have h1 : bloch v w k = w * (exp (k * I) - -v / w) := by
    rw [bloch]
    field_simp
    ring
  simp only [(hasDerivAt_bloch v w k).deriv, deriv_circleMap, circleMap_zero, ofReal_one, one_mul,
    smul_eq_mul, h1]
  rw [div_eq_mul_inv, mul_inv]
  field_simp

/-- **The winding number is `1` in the phase `‖v‖ < ‖w‖`.** -/
theorem windingNumber_of_norm_lt {v w : ℂ} (h : ‖v‖ < ‖w‖) : windingNumber v w = 1 := by
  have hw : w ≠ 0 := norm_pos_iff.mp ((norm_nonneg v).trans_lt h)
  have hmem : -v / w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hw)]
    exact h
  rw [windingNumber_eq_circleIntegral v hw, circleIntegral.integral_sub_inv_of_mem_ball hmem]
  exact inv_mul_cancel₀ two_pi_I_ne_zero

/-- **The winding number is `0` in the phase `‖w‖ < ‖v‖`.** -/
theorem windingNumber_of_norm_gt {v w : ℂ} (h : ‖w‖ < ‖v‖) : windingNumber v w = 0 := by
  by_cases hw : w = 0
  · have : ∀ k, deriv (bloch v w) k = 0 := fun k => by
      rw [(hasDerivAt_bloch v w k).deriv, hw, zero_mul]
    simp [windingNumber, this]
  · have hp : 1 < ‖-v / w‖ := by
      rw [norm_div, norm_neg, one_lt_div (norm_pos_iff.mpr hw)]
      exact h
    have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z - -v / w ≠ 0 := by
      intro z hz h0
      rw [sub_eq_zero] at h0
      rw [mem_closedBall_zero_iff, h0] at hz
      exact absurd hp (not_lt.mpr hz)
    have hd : DiffContOnCl ℂ (fun z => (z - -v / w)⁻¹) (Metric.ball 0 1) := by
      refine DifferentiableOn.diffContOnCl fun z hz => ?_
      rw [closure_ball _ one_ne_zero] at hz
      have h : DifferentiableAt ℂ (fun z => z - -v / w) z := differentiableAt_fun_id.sub_const _
      exact (h.fun_inv (hne z hz)).differentiableWithinAt
    rw [windingNumber_eq_circleIntegral v hw, hd.circleIntegral_eq_zero zero_le_one, mul_zero]

/-- **Invariance of the winding number**: along a continuous family of parameters `(v t, w t)`,
`t` in a connected set, on which the gap stays open, the winding number is constant. -/
theorem windingNumber_eq_of_gapped_path {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {v w : X → ℂ} (hv : ContinuousOn v s) (hw : ContinuousOn w s)
    (hgap : ∀ t ∈ s, ∀ k : ℝ, bloch (v t) (w t) k ≠ 0) {a b : X} (ha : a ∈ s) (hb : b ∈ s) :
    windingNumber (v a) (w a) = windingNumber (v b) (w b) := by
  have hne : ∀ t ∈ s, ‖v t‖ ≠ ‖w t‖ := fun t ht => (gapped_iff _ _).mp (hgap t ht)
  have key : ∀ a ∈ s, ∀ b ∈ s, ‖v a‖ < ‖w a‖ → ‖v b‖ < ‖w b‖ := by
    intro a ha b hb h
    rcases lt_or_gt_of_ne (hne b hb) with h' | h'
    · exact h'
    obtain ⟨t, ht, heq⟩ := hs.intermediate_value₂ ha hb hv.norm hw.norm h.le h'.le
    exact absurd heq (hne t ht)
  rcases lt_or_gt_of_ne (hne a ha) with h | h
  · rw [windingNumber_of_norm_lt h, windingNumber_of_norm_lt (key a ha b hb h)]
  · have h' : ‖w b‖ < ‖v b‖ := by
      rcases lt_or_gt_of_ne (hne b hb) with h' | h'
      · exact absurd (key b hb a ha h') h.not_gt
      · exact h'
    rw [windingNumber_of_norm_gt h, windingNumber_of_norm_gt h']

/-- **The two phases cannot be connected without closing the gap**: every continuous path of
parameters from `‖v‖ < ‖w‖` to `‖w‖ < ‖v‖` passes through a point where `h(k) = 0` for some
`k`. -/
theorem exists_gap_closing {v w : ℝ → ℂ} (hv : ContinuousOn v (Set.Icc 0 1))
    (hw : ContinuousOn w (Set.Icc 0 1)) (h0 : ‖v 0‖ < ‖w 0‖) (h1 : ‖w 1‖ < ‖v 1‖) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℝ, bloch (v t) (w t) k = 0 := by
  by_contra! h
  have := windingNumber_eq_of_gapped_path isPreconnected_Icc hv hw h
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  rw [windingNumber_of_norm_lt h0, windingNumber_of_norm_gt h1] at this
  exact one_ne_zero this

end PhysicsMath.CondensedMatter.TopologicalChains
