module

public import PhysicsMath.ParticlePhysics.ScatteringMatrix.KMatrix

/-!
# A resonance in several channels

One pole of the K matrix, `K = g gᵀ/(E₀ - E)` with a real vector `g` of couplings, gives the
formula of Breit and Wigner in several channels, `T_ij = g_i g_j/(E₀ - E - iΓ/2)` with
`Γ = 2 ∑ g²`, and `S = 1 + 2iT` is exactly unitary. With the branching ratios `B_i = 2g_i²/Γ`,
`|T_ij|² ≤ B_i B_j` with equality at `E = E₀`, so that the largest partial cross section of the
transition `i → j` in the partial wave `l` is `(4π/k²)(2l+1) B_i B_j`.

## Physical assumptions
The conservation of probability; **one pole of the K matrix with couplings that do not depend on
the energy**, an approximation that describes a narrow resonance far from thresholds and without
background. Units `ħ = c = 1`.

## Main definitions
- `resonanceWidth g`, `branchingRatio g i`
- `breitWignerMatrix g E₀ E`

## Main results
- `transitionOfK_resonance`: **the formula of Breit and Wigner**
- `one_add_breitWignerMatrix_mem_unitaryGroup`: it is exactly unitary
- `normSq_breitWignerMatrix_peak`: `|T_ij|² = B_i B_j` at the resonance
- `sum_branchingRatio`, `partialCrossSection_le`

## Not covered
Several poles, a background, and couplings that depend on the energy.

## References
- G. Breit, E. Wigner, *Capture of Slow Neutrons*, Phys. Rev. **49**, 519 (1936),
  doi 10.1103/PhysRev.49.519
- E. P. Wigner, L. Eisenbud, *Higher Angular Momenta and Long Range Interaction in Resonance
  Reactions*, Phys. Rev. **72**, 29 (1947), doi 10.1103/PhysRev.72.29
-/

@[expose] public section

open Matrix Complex
open scoped Real

namespace PhysicsMath.ParticlePhysics.ScatteringMatrix

variable {ι : Type*} [Fintype ι]

/-- **The total width** `Γ = 2 ∑ g²` of a resonance with the couplings `g`. -/
noncomputable def resonanceWidth (g : ι → ℝ) : ℝ := 2 * ∑ i, g i ^ 2

/-- **The branching ratio** `B_i = 2g_i²/Γ`. -/
noncomputable def branchingRatio (g : ι → ℝ) (i : ι) : ℝ := 2 * g i ^ 2 / resonanceWidth g

/-- The K matrix with one pole, `g gᵀ/(E₀ - E)`. -/
noncomputable def resonanceK (g : ι → ℝ) (E₀ E : ℝ) : Matrix ι ι ℂ :=
  ((E₀ - E : ℝ) : ℂ)⁻¹ • vecMulVec (fun i => (g i : ℂ)) (fun i => (g i : ℂ))

/-- **The matrix of Breit and Wigner**, `T_ij = g_i g_j/(E₀ - E - iΓ/2)`. -/
noncomputable def breitWignerMatrix (g : ι → ℝ) (E₀ E : ℝ) : Matrix ι ι ℂ :=
  (((E₀ - E : ℝ) : ℂ) - I * (resonanceWidth g / 2 : ℝ))⁻¹
    • vecMulVec (fun i => (g i : ℂ)) (fun i => (g i : ℂ))

omit [Fintype ι] in
theorem isHermitian_resonanceK (g : ι → ℝ) (E₀ E : ℝ) : (resonanceK g E₀ E).IsHermitian := by
  ext i j
  simp [resonanceK, vecMulVec_apply, mul_comm]

private theorem vecMulVec_mul_self (g : ι → ℝ) :
    vecMulVec (fun i => (g i : ℂ)) (fun i => (g i : ℂ))
        * vecMulVec (fun i => (g i : ℂ)) (fun i => (g i : ℂ))
      = ((resonanceWidth g / 2 : ℝ) : ℂ)
        • vecMulVec (fun i => (g i : ℂ)) (fun i => (g i : ℂ)) := by
  have h : (fun i => (g i : ℂ)) ⬝ᵥ (fun i => (g i : ℂ))
      = ((resonanceWidth g / 2 : ℝ) : ℂ) := by
    rw [resonanceWidth, mul_div_cancel_left₀ _ two_ne_zero, ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ofReal_pow, sq]
  rw [vecMulVec_mul_vecMulVec, h, vecMulVec_smul]

private theorem denominator_ne_zero {g : ι → ℝ} {E₀ E : ℝ} (h : E ≠ E₀) :
    ((E₀ - E : ℝ) : ℂ) - I * (resonanceWidth g / 2 : ℝ) ≠ 0 := fun h0 => by
  have := congrArg Complex.re h0
  rw [sub_re, I_mul_re, ofReal_re, ofReal_im, neg_zero, sub_zero, zero_re] at this
  exact h (sub_eq_zero.1 this).symm

/-- **The formula of Breit and Wigner**: for `E ≠ E₀` the transition matrix of the K matrix with
one pole is `g_i g_j/(E₀ - E - iΓ/2)`. -/
theorem transitionOfK_resonance [DecidableEq ι] (g : ι → ℝ) {E₀ E : ℝ} (h : E ≠ E₀) :
    transitionOfK (resonanceK g E₀ E) = breitWignerMatrix g E₀ E := by
  have hK := isHermitian_resonanceK g E₀ E
  have hd : IsUnit (1 - I • resonanceK g E₀ E).det :=
    (isUnit_iff_isUnit_det _).1 (isUnit_one_sub_I_smul hK)
  have key : breitWignerMatrix g E₀ E * (1 - I • resonanceK g E₀ E) = resonanceK g E₀ E := by
    have hD : ((E₀ - E : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sub_ne_zero.2 h.symm)
    have hDG := denominator_ne_zero (g := g) h
    simp only [breitWignerMatrix, resonanceK, Matrix.mul_sub, mul_one, smul_smul,
      Matrix.mul_smul, Matrix.smul_mul, vecMulVec_mul_self]
    rw [← sub_smul]
    congr 1
    field_simp
  rw [transitionOfK]
  conv_lhs => arg 1; rw [← key]
  rw [mul_assoc, mul_nonsing_inv _ hd, mul_one]

/-- **The formula of Breit and Wigner is exactly unitary**, at every energy. -/
theorem one_add_breitWignerMatrix_mem_unitaryGroup [DecidableEq ι] (g : ι → ℝ) (E₀ E : ℝ) :
    1 + (2 * I) • breitWignerMatrix g E₀ E ∈ unitaryGroup ι ℂ := by
  set M := vecMulVec (fun i => (g i : ℂ)) (fun i => (g i : ℂ)) with hM
  set G : ℝ := resonanceWidth g / 2 with hG
  set d : ℂ := ((E₀ - E : ℝ) : ℂ) - I * G with hd
  set α : ℂ := 2 * I * d⁻¹ with hα
  have hS : 1 + (2 * I) • breitWignerMatrix g E₀ E = 1 + α • M := by
    rw [breitWignerMatrix, smul_smul]
  have hMs : Mᴴ = M := by
    ext i j
    simp [hM, vecMulVec_apply, mul_comm]
  have hMM : M * M = (G : ℂ) • M := vecMulVec_mul_self g
  have hα0 : α + star α + star α * α * G = 0 := by
    rcases eq_or_ne d 0 with h0 | h0
    · simp [hα, h0]
    have hc : star d = ((E₀ - E : ℝ) : ℂ) + I * G := by
      rw [hd, star_sub, star_mul', star_def, conj_ofReal, conj_I, conj_ofReal]
      ring
    have h0' : star d ≠ 0 := star_ne_zero.2 h0
    have hsα : star α = -(2 * I) * (star d)⁻¹ := by
      rw [hα, star_mul', star_mul', star_inv₀, star_ofNat, star_def, conj_I]
      ring
    have hdiff : star d - d = 2 * I * G := by
      rw [hc, hd]
      ring
    rw [hsα, hα]
    field_simp
    linear_combination (2 * I) * hdiff
  have hone : ∀ x : ℂ, x = 0 → 1 + x • M = 1 := fun x hx => by rw [hx, zero_smul, add_zero]
  rw [hS, mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_add, conjTranspose_one,
    conjTranspose_smul, hMs, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hMM, smul_smul, smul_smul, add_assoc, ← add_smul,
    ← add_smul]
  exact hone _ (by linear_combination hα0)

/-- **The branching ratios add up to one.** -/
theorem sum_branchingRatio {g : ι → ℝ} (h : resonanceWidth g ≠ 0) :
    ∑ i, branchingRatio g i = 1 := by
  simp only [branchingRatio]
  rw [← Finset.sum_div, ← Finset.mul_sum, ← resonanceWidth, div_self h]

theorem normSq_breitWignerMatrix (g : ι → ℝ) (E₀ E : ℝ) (i j : ι) :
    normSq (breitWignerMatrix g E₀ E i j)
      = g i ^ 2 * g j ^ 2 / ((E - E₀) ^ 2 + (resonanceWidth g / 2) ^ 2) := by
  have e : normSq (((E₀ - E : ℝ) : ℂ) - I * (resonanceWidth g / 2 : ℝ))
      = (E - E₀) ^ 2 + (resonanceWidth g / 2) ^ 2 := by
    rw [normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, I_mul_re, I_mul_im]
    ring
  simp only [breitWignerMatrix, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, map_mul,
    map_inv₀, normSq_ofReal, e]
  ring

/-- **At the resonance** `|T_ij|² = B_i B_j`. -/
theorem normSq_breitWignerMatrix_peak (g : ι → ℝ) (E₀ : ℝ) (i j : ι) :
    normSq (breitWignerMatrix g E₀ E₀ i j) = branchingRatio g i * branchingRatio g j := by
  rw [normSq_breitWignerMatrix, branchingRatio, branchingRatio, sub_self]
  ring

/-- `|T_ij|² ≤ B_i B_j` at every energy. -/
theorem normSq_breitWignerMatrix_le (g : ι → ℝ) (E₀ E : ℝ) (i j : ι) :
    normSq (breitWignerMatrix g E₀ E i j) ≤ branchingRatio g i * branchingRatio g j := by
  rw [← normSq_breitWignerMatrix_peak g E₀, normSq_breitWignerMatrix, normSq_breitWignerMatrix,
    sub_self]
  rcases eq_or_ne (resonanceWidth g) 0 with h | h
  -- without couplings both sides vanish
  · have hg : g i = 0 := by
      have h0 : ∑ i, g i ^ 2 = 0 := by
        rw [resonanceWidth] at h
        linarith
      exact pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0 i (Finset.mem_univ i))
    simp [hg]
  refine div_le_div_of_nonneg_left (by positivity) ?_ ?_
  · rw [zero_pow two_ne_zero, zero_add]
    exact pow_two_pos_of_ne_zero (div_ne_zero h two_ne_zero)
  · rw [zero_pow two_ne_zero, zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- **The largest partial cross section** of `i → j` in the partial wave `l`,
`(4π/k²)(2l+1)|T_ij|² ≤ (4π/k²)(2l+1) B_i B_j`; at `E = E₀` the two sides are equal by
`normSq_breitWignerMatrix_peak`. -/
theorem partialCrossSection_le (g : ι → ℝ) (E₀ E k : ℝ) (l : ℕ) (i j : ι) :
    4 * π / k ^ 2 * (2 * l + 1) * normSq (breitWignerMatrix g E₀ E i j)
      ≤ 4 * π / k ^ 2 * (2 * l + 1) * (branchingRatio g i * branchingRatio g j) :=
  mul_le_mul_of_nonneg_left (normSq_breitWignerMatrix_le g E₀ E i j) (by positivity)

end PhysicsMath.ParticlePhysics.ScatteringMatrix
