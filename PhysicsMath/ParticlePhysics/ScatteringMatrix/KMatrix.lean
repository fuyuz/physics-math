module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The K matrix

For finitely many channels the scattering matrix at one energy is `S = 1 + 2iT`. For a Hermitian
matrix `K`, `S = (1 + iK)(1 - iK)⁻¹` is unitary and `T = K(1 - iK)⁻¹`; every unitary `S` without
the eigenvalue `-1` is of this form with exactly one Hermitian `K`. So the conservation of
probability is automatic for every approximation of `K` by a Hermitian matrix. The matrix `S` is
symmetric (reversal of time) exactly if `K` is real.

## Physical assumptions
Probability is conserved among finitely many channels, `S` unitary; reversal of time makes `S`
symmetric in a basis of real channel states. Both describe the matrix `S`.

## Main definitions
- `scatteringOfK K`, `transitionOfK K`

## Main results
- `scatteringOfK_eq`: `S = 1 + 2iT`
- `scatteringOfK_mem_unitaryGroup`
- `existsUnique_scatteringOfK`: **every unitary `S` without the eigenvalue `-1`**
- `transpose_scatteringOfK_iff`: **`S` is symmetric exactly if `K` is real**

## Not covered
The dependence on the energy, thresholds and infinitely many channels.

## References
- E. P. Wigner, L. Eisenbud, *Higher Angular Momenta and Long Range Interaction in Resonance
  Reactions*, Phys. Rev. **72**, 29 (1947), doi 10.1103/PhysRev.72.29
-/

@[expose] public section

open Matrix Complex
open scoped ComplexOrder

namespace PhysicsMath.ParticlePhysics.ScatteringMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K S : Matrix ι ι ℂ}

/-- **The scattering matrix of `K`**: `(1 + iK)(1 - iK)⁻¹`, the Cayley transform. -/
noncomputable def scatteringOfK (K : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1 + I • K) * (1 - I • K)⁻¹

/-- **The transition matrix of `K`**: `K (1 - iK)⁻¹`. -/
noncomputable def transitionOfK (K : Matrix ι ι ℂ) : Matrix ι ι ℂ := K * (1 - I • K)⁻¹

/-- `1 - iK` is invertible for a Hermitian `K`. -/
theorem isUnit_one_sub_I_smul (hK : K.IsHermitian) : IsUnit (1 - I • K) := by
  rw [← mulVec_injective_iff_isUnit]
  intro a b hab
  have h : (1 - I • K) *ᵥ (a - b) = 0 := by rw [mulVec_sub, hab, sub_self]
  set v := a - b with hv
  rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at h
  have h1 := congrArg (fun w => (star v ⬝ᵥ w).re) h
  simp only [dotProduct_smul, smul_eq_mul, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub] at h1
  have h2 : (star v ⬝ᵥ K *ᵥ v).im = 0 := hK.im_star_dotProduct_mulVec_self v
  rw [h2, neg_zero] at h1
  have h3 : star v ⬝ᵥ v = 0 := by
    have h4 := dotProduct_star_self_nonneg v
    exact Complex.ext h1 (Complex.nonneg_iff.1 h4).2.symm
  exact sub_eq_zero.1 (dotProduct_star_self_eq_zero.1 h3)

private theorem isUnit_det_one_sub (hK : K.IsHermitian) : IsUnit (1 - I • K).det :=
  (isUnit_iff_isUnit_det _).1 (isUnit_one_sub_I_smul hK)

private theorem isUnit_det_one_add (hK : K.IsHermitian) : IsUnit (1 + I • K).det := by
  have h := (isUnit_iff_isUnit_det _).1 (isUnit_one_sub_I_smul hK.neg)
  rwa [smul_neg, sub_neg_eq_add] at h

private theorem commute_one_add_one_sub (K : Matrix ι ι ℂ) :
    (1 + I • K) * (1 - I • K) = (1 - I • K) * (1 + I • K) :=
  ((Commute.one_left _).add_left ((Commute.one_right _).sub_right (Commute.refl _))).eq

/-- **`S = 1 + 2iT`.** -/
theorem scatteringOfK_eq (hK : K.IsHermitian) :
    scatteringOfK K = 1 + (2 * I) • transitionOfK K := by
  have h : 1 + I • K = (1 - I • K) + (2 * I) • K := by
    rw [two_mul, add_smul]
    abel
  rw [scatteringOfK, transitionOfK, h, Matrix.add_mul,
    mul_nonsing_inv _ (isUnit_det_one_sub hK), Matrix.smul_mul]

omit [Fintype ι] in
private theorem conjTranspose_one_sub (hK : K.IsHermitian) : (1 - I • K)ᴴ = 1 + I • K := by
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hK.eq, star_def, conj_I, neg_smul,
    sub_neg_eq_add]

/-- **The conservation of probability**: for a Hermitian `K` the matrix `S` is unitary. -/
theorem scatteringOfK_mem_unitaryGroup (hK : K.IsHermitian) :
    scatteringOfK K ∈ unitaryGroup ι ℂ := by
  have h : (1 + I • K)ᴴ = 1 - I • K := by
    rw [← conjTranspose_one_sub hK, conjTranspose_conjTranspose]
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, scatteringOfK, conjTranspose_mul,
    conjTranspose_nonsing_inv, conjTranspose_one_sub hK, h, mul_assoc,
    ← mul_assoc (1 - I • K), ← commute_one_add_one_sub K, mul_assoc,
    mul_nonsing_inv _ (isUnit_det_one_sub hK), mul_one,
    nonsing_inv_mul _ (isUnit_det_one_add hK)]

private theorem scatteringOfK_mul (hK : K.IsHermitian) :
    scatteringOfK K * (1 - I • K) = 1 + I • K := by
  rw [scatteringOfK, mul_assoc, nonsing_inv_mul _ (isUnit_det_one_sub hK), mul_one]

/-- The matrix `S` of a Hermitian `K` does not have the eigenvalue `-1`. -/
theorem eq_zero_of_scatteringOfK_mulVec_eq_neg (hK : K.IsHermitian) {v : ι → ℂ}
    (hv : scatteringOfK K *ᵥ v = -v) : v = 0 := by
  set w := (1 - I • K)⁻¹ *ᵥ v with hw
  have h1 : (1 - I • K) *ᵥ w = v := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_one_sub hK), one_mulVec]
  have h2 : (1 + I • K) *ᵥ w = -v := by rwa [hw, mulVec_mulVec]
  have h3 : (2 : ℂ) • w = 0 := by
    have h4 : (1 + I • K) *ᵥ w + (1 - I • K) *ᵥ w = 0 := by rw [h1, h2, neg_add_cancel]
    rw [← add_mulVec, show (1 + I • K) + (1 - I • K) = (2 : ℂ) • (1 : Matrix ι ι ℂ) by
      rw [two_smul]
      abel, smul_mulVec, one_mulVec] at h4
    exact h4
  rw [← h1, (smul_eq_zero.1 h3).resolve_left two_ne_zero, mulVec_zero]

/-- `S = S(K)` is solved by `(1 + S) K = i (1 - S)`. -/
private theorem eq_scatteringOfK_iff (hK : K.IsHermitian) :
    S = scatteringOfK K ↔ (1 + S) * K = I • (1 - S) := by
  have key : S * (1 - I • K) = 1 + I • K ↔ (1 + S) * K = I • (1 - S) := by
    have e : S * (1 - I • K) - (1 + I • K) = -I • ((1 + S) * K - I • (1 - S)) := by
      rw [mul_sub, mul_one, mul_smul_comm, add_mul, one_mul, smul_sub, smul_add, smul_smul,
        neg_mul, I_mul_I, neg_neg, one_smul, neg_smul, neg_smul]
      abel
    rw [← sub_eq_zero, e, smul_eq_zero, sub_eq_zero]
    exact or_iff_right (neg_ne_zero.2 I_ne_zero)
  rw [← key]
  constructor
  · rintro rfl
    exact scatteringOfK_mul hK
  · intro h
    rw [scatteringOfK, ← h, mul_assoc, mul_nonsing_inv _ (isUnit_det_one_sub hK), mul_one]

/-- **Every unitary `S` without the eigenvalue `-1` is the scattering matrix of exactly one
Hermitian `K`.** -/
theorem existsUnique_scatteringOfK (hS : S ∈ unitaryGroup ι ℂ)
    (h1 : ∀ v : ι → ℂ, S *ᵥ v = -v → v = 0) :
    ∃! K : Matrix ι ι ℂ, K.IsHermitian ∧ S = scatteringOfK K := by
  have hu : IsUnit (1 + S) := by
    rw [← mulVec_injective_iff_isUnit]
    intro a b hab
    have h : (1 + S) *ᵥ (a - b) = 0 := by rw [mulVec_sub, hab, sub_self]
    rw [add_mulVec, one_mulVec] at h
    exact sub_eq_zero.1 (h1 _ (eq_neg_of_add_eq_zero_right h))
  have hd : IsUnit (1 + S).det := (isUnit_iff_isUnit_det _).1 hu
  set K := (1 + S)⁻¹ * (I • (1 - S)) with hKdef
  have hSK : (1 + S) * K = I • (1 - S) := by
    rw [hKdef, ← mul_assoc, mul_nonsing_inv _ hd, one_mul]
  have hcomm : K * (1 + S) = I • (1 - S) := by
    have hc : (I • (1 - S)) * (1 + S) = (1 + S) * (I • (1 - S)) := by
      rw [smul_mul_assoc, mul_smul_comm]
      congr 1
      noncomm_ring
    rw [hKdef, mul_assoc, hc, ← mul_assoc, nonsing_inv_mul _ hd, one_mul]
  have hstar : Sᴴ * S = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 hS
  have hK : K.IsHermitian := by
    have h2 : Kᴴ * (1 + Sᴴ) = -I • (1 - Sᴴ) := by
      have := congrArg conjTranspose hSK
      rwa [conjTranspose_mul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
        conjTranspose_sub, conjTranspose_one, star_def, conj_I] at this
    have h3 : Kᴴ * (1 + S) = I • (1 - S) := by
      have := congrArg (· * S) h2
      simp only [mul_assoc, smul_mul_assoc, add_mul, sub_mul, one_mul, hstar] at this
      rw [add_comm 1 S, this, neg_smul, ← smul_neg, neg_sub]
    have h4 := congrArg (· * (1 + S)⁻¹) (h3.trans hcomm.symm)
    rw [IsHermitian]
    simpa only [mul_assoc, mul_nonsing_inv _ hd, mul_one] using h4
  refine ⟨K, ⟨hK, (eq_scatteringOfK_iff hK).2 hSK⟩, fun K' hK' => ?_⟩
  have h := (eq_scatteringOfK_iff hK'.1).1 hK'.2
  rw [hKdef, ← h, ← mul_assoc, nonsing_inv_mul _ hd, one_mul]

/-- Reversing the channels of `S(K)` is `S(Kᵀ)`. -/
theorem transpose_scatteringOfK (hK : K.IsHermitian) :
    (scatteringOfK K)ᵀ = scatteringOfK Kᵀ := by
  have hKt : Kᵀ.IsHermitian := hK.transpose
  have e1 : (1 - I • K)ᵀ = 1 - I • Kᵀ := by
    rw [transpose_sub, transpose_one, transpose_smul]
  have e2 : (1 + I • K)ᵀ = 1 + I • Kᵀ := by
    rw [transpose_add, transpose_one, transpose_smul]
  rw [scatteringOfK, scatteringOfK, transpose_mul, transpose_nonsing_inv, e1, e2]
  have hd := isUnit_det_one_sub hKt
  calc (1 - I • Kᵀ)⁻¹ * (1 + I • Kᵀ)
      = (1 - I • Kᵀ)⁻¹ * ((1 + I • Kᵀ) * (1 - I • Kᵀ)) * (1 - I • Kᵀ)⁻¹ := by
        rw [mul_assoc, mul_assoc (1 + I • Kᵀ), mul_nonsing_inv _ hd, mul_one]
    _ = (1 + I • Kᵀ) * (1 - I • Kᵀ)⁻¹ := by
        rw [commute_one_add_one_sub, ← mul_assoc ((1 - I • Kᵀ)⁻¹), nonsing_inv_mul _ hd,
          one_mul]

/-- **Reversal of time**: `S` is symmetric exactly if `K` is real. -/
theorem transpose_scatteringOfK_iff (hK : K.IsHermitian) :
    (scatteringOfK K)ᵀ = scatteringOfK K ↔ ∀ i j, (K i j).im = 0 := by
  have hreal : Kᵀ = K ↔ ∀ i j, (K i j).im = 0 := by
    have h : ∀ i j, Kᵀ i j = star (K i j) := fun i j => by
      rw [transpose_apply, ← hK.apply j i]
    rw [← Matrix.ext_iff]
    refine forall₂_congr fun i j => ?_
    rw [h]
    exact conj_eq_iff_im
  have hKt : Kᵀ.IsHermitian := hK.transpose
  rw [transpose_scatteringOfK hK, ← hreal]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hS := scatteringOfK_mem_unitaryGroup hK
  have huniq := existsUnique_scatteringOfK hS fun v hv =>
    eq_zero_of_scatteringOfK_mulVec_eq_neg hK hv
  exact huniq.unique ⟨hKt, h.symm⟩ ⟨hK, rfl⟩

end PhysicsMath.ParticlePhysics.ScatteringMatrix
