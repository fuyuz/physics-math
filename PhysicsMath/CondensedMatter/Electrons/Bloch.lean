module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PhysicsMath.CondensedMatter.LatticeVibrations.Crystal

/-!
# Bloch's theorem on a finite periodic crystal

An electron in a crystal of `N^d` cells with periodic boundary conditions and a finite set `ι` of
orbitals per cell has its states in `ℂ^((ℤ/N)^d × ι)`. Its Hamiltonian is a Hermitian matrix `H`
that commutes with all lattice translations. **Bloch's theorem**: there is an orthonormal basis of
eigenvectors that are Bloch waves `ψ(x, i) = e^{ik·x} u_i`, with `k = 2πκ/N` and `κ ∈ (ℤ/N)^d`
(lengths in units of the lattice constants), and the amplitudes `u` are eigenvectors of the **Bloch
matrix** `H(κ) = ∑_R H_R e^{-ik·R}`, where `(H_R)_{ij} = H((R, i), (0, j))`. The eigenvalues of `H`
are those of the matrices `H(κ)`, with multiplicities.

## Physical assumptions
None beyond the description of the system: non-interacting electrons, one at a time, in a given
periodic Hamiltonian with finitely many orbitals per cell.

## Not covered
The limit of an infinite crystal, continuous space (see `Hill.lean` for one dimension),
interactions, disorder, magnetic fields acting on the orbital motion (translations then only
commute up to phases).

## Main definitions
- `IsTranslationInvariant H`, `blochMatrix H κ`, `blochWave κ u`
- `blochBasis`: the orthonormal basis of Bloch eigenvectors

## Main results
- `isTranslationInvariant_iff`: `H` commutes with all translations
- `mulVec_blochWave`: `H` acts on a Bloch wave through the Bloch matrix
- `mulVec_blochBasis`, `blochBasis_apply`: **Bloch's theorem**
- `charpoly_eq_prod_blochMatrix`: the spectrum of `H` with multiplicities

## References
- F. Bloch, *Über die Quantenmechanik der Elektronen in Kristallgittern*, Z. Phys. **52**, 555
  (1929)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 8
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open Matrix Complex
open PhysicsMath.CondensedMatter.LatticeVibrations PhysicsMath.Mathematics
open scoped ComplexConjugate

variable {d N : ℕ} [NeZero N] {ι : Type*}

/-- The matrix elements of `H` do not change if both sites are moved by the same vector. -/
def IsTranslationInvariant (H : Matrix (Site d N × ι) (Site d N × ι) ℂ) : Prop :=
  ∀ a x y i j, H (x + a, i) (y + a, j) = H (x, i) (y, j)

/-- The **Bloch matrix** `H(κ) = ∑_R H_R e^{-2πiκ·R/N}`. -/
noncomputable def blochMatrix (H : Matrix (Site d N × ι) (Site d N × ι) ℂ) (κ : Site d N) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j => ∑ R, H (R, i) (0, j) * planeWave κ (-R)

/-- The **Bloch wave** `ψ(x, i) = e^{2πiκ·x/N} u_i`. -/
noncomputable def blochWave (κ : Site d N) (u : ι → ℂ) : Site d N × ι → ℂ :=
  fun p => planeWave κ p.1 * u p.2

theorem planeWave_neg (κ x : Site d N) : planeWave κ (-x) = conj (planeWave κ x) := by
  have h : ∑ i, κ i * (-x) i = -∑ i, κ i * x i := by
    simp [Finset.sum_neg_distrib]
  rw [planeWave, planeWave, h, AddChar.map_neg_eq_conj]

theorem planeWave_comm (κ x : Site d N) : planeWave κ x = planeWave x κ := by
  simp only [planeWave, mul_comm]

/-- The phase `e^{2πiκ_i/N}` that a plane wave takes on the step in direction `i`. -/
theorem planeWave_step_eq_exp (κ : Site d N) (i : Fin d) :
    planeWave κ (step i) = exp ((2 * Real.pi * latticePoint κ i : ℝ) * I) := by
  have h : ((( κ i).val : ℤ) : ZMod N) = κ i := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [planeWave_step, ← h, ZMod.stdAddChar_coe, latticePoint]
  push_cast
  ring_nf

/-- Plane waves of different wave vectors are orthogonal. -/
theorem sum_conj_planeWave_mul (κ l : Site d N) :
    ∑ x, conj (planeWave κ x) * planeWave l x = if κ = l then (N : ℂ) ^ d else 0 := by
  have h : ∀ x, conj (planeWave κ x) * planeWave l x = planeWave (l - κ) x := by
    intro x
    have neg : planeWave κ (-x) = planeWave x (-κ) := by
      simp only [planeWave, Pi.neg_apply, mul_neg, mul_comm]
    rw [← planeWave_neg, neg, planeWave_comm l, planeWave_comm (l - κ), ← planeWave_add,
      neg_add_eq_sub]
  simp only [h, sum_planeWave, sub_eq_zero, eq_comm]

/-- **The completeness of the plane waves**: `∑_k ∑_{x y} e^{-ikx} e^{iky} F_{xy}
= N^d ∑_x F_{xx}`. -/
theorem sum_sum_conj_planeWave_mul_smul {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (F : Site d N → Site d N → E) :
    ∑ k, ∑ x, ∑ y, (conj (planeWave k x) * planeWave k y) • F x y
      = (N : ℂ) ^ d • ∑ x, F x x := by
  have horth : ∀ x y : Site d N,
      ∑ k, conj (planeWave k x) * planeWave k y = if x = y then (N : ℂ) ^ d else 0 := by
    intro x y
    simp only [planeWave_comm _ x, planeWave_comm _ y, sum_conj_planeWave_mul]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, horth, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- **The Hamiltonian commutes with all translations** exactly if its matrix elements are
translation invariant. -/
theorem isTranslationInvariant_iff [Fintype ι] (H : Matrix (Site d N × ι) (Site d N × ι) ℂ) :
    IsTranslationInvariant H ↔ ∀ (a : Site d N) (ψ : Site d N × ι → ℂ),
      (H *ᵥ fun p => ψ (p.1 + a, p.2)) = fun p => (H *ᵥ ψ) (p.1 + a, p.2) := by
  classical
  have shift : ∀ (a : Site d N) (ψ : Site d N × ι → ℂ) (p : Site d N × ι),
      (H *ᵥ ψ) (p.1 + a, p.2)
        = ∑ q : Site d N × ι, H (p.1 + a, p.2) (q.1 + a, q.2) * ψ (q.1 + a, q.2) := by
    intro a ψ p
    exact (Equiv.sum_comp ((Equiv.addRight a).prodCongr (Equiv.refl ι))
      fun q => H (p.1 + a, p.2) q * ψ q).symm
  constructor
  · intro h a ψ
    funext p
    rw [shift a ψ p]
    exact Finset.sum_congr rfl fun q _ => by rw [h]
  · intro h a x y i j
    have key := congrFun (h a (Pi.single (y + a, j) 1)) (x, i)
    have single : (fun p : Site d N × ι => Pi.single (M := fun _ => ℂ) (y + a, j) 1 (p.1 + a, p.2))
        = Pi.single (y, j) 1 := by
      funext p
      simp only [Pi.single_apply, Prod.ext_iff, add_left_inj]
    rw [single, mulVec_single_one, mulVec_single_one] at key
    exact key.symm

/-- **A translation invariant Hamiltonian acts on a Bloch wave through the Bloch matrix.** -/
theorem mulVec_blochWave [Fintype ι] {H : Matrix (Site d N × ι) (Site d N × ι) ℂ}
    (hH : IsTranslationInvariant H) (κ : Site d N) (u : ι → ℂ) :
    H *ᵥ blochWave κ u = blochWave κ (blochMatrix H κ *ᵥ u) := by
  funext ⟨x, i⟩
  have entry : ∀ R j, H (x, i) (x - R, j) = H (R, i) (0, j) := by
    intro R j
    have := hH (x - R) R 0 i j
    rwa [add_sub_cancel, zero_add] at this
  have wave : ∀ R, planeWave κ (x - R) = planeWave κ x * planeWave κ (-R) := by
    intro R
    rw [sub_eq_add_neg, planeWave_add]
  have lhs : (H *ᵥ blochWave κ u) (x, i)
      = ∑ R, ∑ j, H (R, i) (0, j) * (planeWave κ x * planeWave κ (-R) * u j) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, blochWave]
    rw [← Equiv.sum_comp (Equiv.subLeft x)]
    simp only [Equiv.subLeft_apply, entry, wave]
  rw [lhs, Finset.sum_comm]
  simp only [blochWave, mulVec, dotProduct, blochMatrix, of_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun R _ => by ring

/-- The Bloch matrices of a Hermitian translation invariant matrix are Hermitian. -/
theorem isHermitian_blochMatrix {H : Matrix (Site d N × ι) (Site d N × ι) ℂ}
    (hH : IsTranslationInvariant H) (hs : H.IsHermitian) (κ : Site d N) :
    (blochMatrix H κ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [blochMatrix, of_apply, star_sum, star_mul', ← starRingEnd_apply (planeWave _ _)]
  rw [← Equiv.sum_comp (Equiv.neg (Site d N))]
  refine Finset.sum_congr rfl fun R _ => ?_
  have entry : H (-R, j) (0, i) = H (0, j) (R, i) := by
    have := hH R (-R) 0 j i
    rwa [neg_add_cancel, zero_add, eq_comm] at this
  rw [Equiv.neg_apply, neg_neg, entry, hs.apply (R, i) (0, j), planeWave_neg κ R]

section Basis

variable [Fintype ι] [DecidableEq ι] {H : Matrix (Site d N × ι) (Site d N × ι) ℂ}
  (hH : IsTranslationInvariant H) (hs : H.IsHermitian)

/-- The amplitudes: an orthonormal basis of eigenvectors of the Bloch matrix `H(κ)`. -/
noncomputable def blochAmplitude (κ : Site d N) : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
  (isHermitian_blochMatrix hH hs κ).eigenvectorBasis

/-- The energy of the `n`-th band at the wave vector `κ`. -/
noncomputable def blochEnergy (κ : Site d N) (n : ι) : ℝ :=
  (isHermitian_blochMatrix hH hs κ).eigenvalues n

/-- The normalized Bloch wave of the `n`-th band at the wave vector `κ`. -/
noncomputable def blochVector (p : Site d N × ι) : EuclideanSpace ℂ (Site d N × ι) :=
  WithLp.toLp 2 (((√((N : ℝ) ^ d))⁻¹ : ℂ) • blochWave p.1 (blochAmplitude hH hs p.1 p.2))

private theorem normalization_sq :
    ((√((N : ℝ) ^ d))⁻¹ : ℂ) * ((√((N : ℝ) ^ d))⁻¹ : ℂ) * (N : ℂ) ^ d = 1 := by
  have hN : (N : ℂ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
  have h : (√((N : ℝ) ^ d) : ℂ) * (√((N : ℝ) ^ d) : ℂ) = (N : ℂ) ^ d := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  rw [← mul_inv, h, inv_mul_cancel₀ hN]

theorem orthonormal_blochVector : Orthonormal ℂ (blochVector hH hs) := by
  rw [orthonormal_iff_ite]
  rintro ⟨κ, n⟩ ⟨l, m⟩
  have expand : inner ℂ (blochVector hH hs (κ, n)) (blochVector hH hs (l, m))
      = ((√((N : ℝ) ^ d))⁻¹ : ℂ) * ((√((N : ℝ) ^ d))⁻¹ : ℂ)
        * (∑ x, conj (planeWave κ x) * planeWave l x)
        * inner ℂ (blochAmplitude hH hs κ n) (blochAmplitude hH hs l m) := by
    simp only [blochVector, PiLp.inner_apply, RCLike.inner_apply, Pi.smul_apply, smul_eq_mul,
      blochWave, map_mul, map_inv₀, conj_ofReal, Fintype.sum_prod_type]
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [expand, sum_conj_planeWave_mul]
  by_cases hk : κ = l
  · subst hk
    rw [ite_eq_left rfl, normalization_sq, one_mul,
      orthonormal_iff_ite.1 (blochAmplitude hH hs κ).orthonormal n m]
    simp only [Prod.mk.injEq, true_and]
  · simp [hk]

/-- **Bloch's theorem**: the Bloch waves of all bands and wave vectors are an orthonormal basis. -/
noncomputable def blochBasis :
    OrthonormalBasis (Site d N × ι) ℂ (EuclideanSpace ℂ (Site d N × ι)) :=
  OrthonormalBasis.mk (orthonormal_blochVector hH hs)
    ((orthonormal_blochVector hH hs).linearIndependent.span_eq_top_of_card_eq_finrank'
      finrank_euclideanSpace.symm).ge

/-- The elements of the basis are Bloch waves. -/
theorem blochBasis_apply (κ : Site d N) (n : ι) (x : Site d N) (i : ι) :
    blochBasis hH hs (κ, n) (x, i)
      = ((√((N : ℝ) ^ d))⁻¹ : ℂ) * (planeWave κ x * blochAmplitude hH hs κ n i) := by
  rw [blochBasis, OrthonormalBasis.coe_mk]
  simp only [blochVector, Pi.smul_apply, smul_eq_mul, blochWave]

/-- The elements of the basis are eigenvectors of `H`, with the band energies as eigenvalues. -/
theorem mulVec_blochBasis (κ : Site d N) (n : ι) :
    H *ᵥ ⇑(blochBasis hH hs (κ, n))
      = (blochEnergy hH hs κ n : ℂ) • ⇑(blochBasis hH hs (κ, n)) := by
  have h : ⇑(blochBasis hH hs (κ, n))
      = ((√((N : ℝ) ^ d))⁻¹ : ℂ) • blochWave κ (blochAmplitude hH hs κ n) := by
    rw [blochBasis, OrthonormalBasis.coe_mk]
    simp only [blochVector]
  have eig : blochMatrix H κ *ᵥ ⇑(blochAmplitude hH hs κ n)
      = (blochEnergy hH hs κ n : ℂ) • ⇑(blochAmplitude hH hs κ n) :=
    (isHermitian_blochMatrix hH hs κ).mulVec_eigenvectorBasis n
  rw [h, mulVec_smul, mulVec_blochWave hH, eig]
  funext p
  simp only [Pi.smul_apply, smul_eq_mul, blochWave]
  ring

end Basis

section Spectrum

variable [Fintype ι] [DecidableEq ι] {H : Matrix (Site d N × ι) (Site d N × ι) ℂ}

/-- The unitary matrix of the Bloch transformation. -/
private noncomputable def blochUnitary (d N : ℕ) [NeZero N] (ι : Type*) [DecidableEq ι] :
    Matrix (Site d N × ι) (ι × Site d N) ℂ :=
  Matrix.of fun p q =>
    ((√((N : ℝ) ^ d))⁻¹ : ℂ) * planeWave q.2 p.1 * if p.2 = q.1 then 1 else 0

private theorem conjTranspose_mul_blochUnitary :
    (blochUnitary d N ι)ᴴ * blochUnitary d N ι = 1 := by
  ext ⟨i, κ⟩ ⟨j, l⟩
  have expand : ((blochUnitary d N ι)ᴴ * blochUnitary d N ι) (i, κ) (j, l)
      = ((√((N : ℝ) ^ d))⁻¹ : ℂ) * ((√((N : ℝ) ^ d))⁻¹ : ℂ)
        * (∑ x, conj (planeWave κ x) * planeWave l x) * if i = j then 1 else 0 := by
    simp only [Matrix.mul_apply, conjTranspose_apply, blochUnitary, of_apply, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, mul_one, RCLike.star_def, map_mul, map_inv₀, conj_ofReal]
      ring
    · intro m _ hm
      simp [hm]
    · simp
  rw [expand, sum_conj_planeWave_mul, Matrix.one_apply]
  by_cases hk : κ = l
  · subst hk
    rw [ite_eq_left rfl, normalization_sq, one_mul]
    simp only [Prod.mk.injEq, and_true]
  · simp [hk]

private theorem mul_blochUnitary (hH : IsTranslationInvariant H) :
    H * blochUnitary d N ι
      = blochUnitary d N ι * blockDiagonal (blochMatrix H) := by
  ext ⟨x, i⟩ ⟨j, κ⟩
  have column : (fun p => blochUnitary d N ι p (j, κ))
      = ((√((N : ℝ) ^ d))⁻¹ : ℂ) • blochWave κ (Pi.single j 1) := by
    funext p
    simp only [blochUnitary, of_apply, Pi.smul_apply, smul_eq_mul, blochWave, Pi.single_apply]
    ring
  have lhs : (H * blochUnitary d N ι) (x, i) (j, κ)
      = (H *ᵥ fun p => blochUnitary d N ι p (j, κ)) (x, i) := by
    simp only [Matrix.mul_apply, mulVec, dotProduct]
  rw [lhs, column, mulVec_smul, mulVec_blochWave hH]
  simp only [Pi.smul_apply, smul_eq_mul, blochWave, mulVec_single_one, col_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, blockDiagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single i]
  · simp only [blochUnitary, of_apply, ite_true, mul_one]
    ring
  · intro m _ hm
    simp [blochUnitary, Ne.symm hm]
  · simp

private theorem charpoly_blockDiagonal (M : Site d N → Matrix ι ι ℂ) :
    (blockDiagonal M).charpoly = ∏ κ, (M κ).charpoly := by
  have h : (blockDiagonal M).charmatrix = blockDiagonal fun κ => (M κ).charmatrix := by
    ext ⟨i, κ⟩ ⟨j, l⟩ : 1
    by_cases hk : κ = l
    · subst hk
      by_cases hij : i = j
      · subst hij
        simp [charmatrix_apply_eq, blockDiagonal_apply_eq]
      · rw [blockDiagonal_apply_eq, charmatrix_apply_ne _ _ _ (by simp [hij]),
          charmatrix_apply_ne _ _ _ hij, blockDiagonal_apply_eq]
    · rw [blockDiagonal_apply_ne _ _ _ hk, charmatrix_apply_ne _ _ _ (by simp [hk]),
        blockDiagonal_apply_ne _ _ _ hk]
      simp
  rw [charpoly, h, det_blockDiagonal]
  simp only [charpoly]

/-- **The spectrum with multiplicities**: the characteristic polynomial of `H` is the product of
those of the Bloch matrices. -/
theorem charpoly_eq_prod_blochMatrix (hH : IsTranslationInvariant H) :
    H.charpoly = ∏ κ, (blochMatrix H κ).charpoly := by
  set e : ι × Site d N ≃ Site d N × ι := Equiv.prodComm _ _
  set U : Matrix (Site d N × ι) (Site d N × ι) ℂ :=
    (blochUnitary d N ι).submatrix id e.symm with hU
  have unitary : Uᴴ * U = 1 := by
    rw [hU, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      conjTranspose_mul_blochUnitary, submatrix_one_equiv]
  have intertwine : H * U = U * reindex e e (blockDiagonal (blochMatrix H)) := by
    rw [reindex_apply, hU, submatrix_mul_equiv, ← mul_blochUnitary hH]
    ext p q
    simp only [Matrix.mul_apply, submatrix_apply, id_eq]
  have unitary' : U * Uᴴ = 1 := mul_eq_one_comm.1 unitary
  have conj_eq : H = U * reindex e e (blockDiagonal (blochMatrix H)) * Uᴴ := by
    rw [← intertwine, Matrix.mul_assoc, unitary', Matrix.mul_one]
  have h := charpoly_units_conj ⟨U, Uᴴ, unitary', unitary⟩
    (reindex e e (blockDiagonal (blochMatrix H)))
  have inverse : (U : Matrix (Site d N × ι) (Site d N × ι) ℂ)⁻¹ = Uᴴ := inv_eq_left_inv unitary
  rw [Units.val_mk, inverse, charpoly_reindex, charpoly_blockDiagonal] at h
  exact (congrArg charpoly conj_eq).trans h

end Spectrum

end PhysicsMath.CondensedMatter.Electrons
