module

public import Mathlib.Analysis.Fourier.ZMod
public import PhysicsMath.CondensedMatter.TopologicalChains.FiniteChain
public import PhysicsMath.Mathematics.PartialPermutationSum
public import PhysicsMath.Mathematics.SquareGeometricSum

/-!
# A dimerized chain with asymmetric hopping: which boundary decides

A chain of cells with the sites `A` and `B`. Inside a cell the particle hops with `a = t₁ + γ/2`
from `B` to `A` and with `b = t₁ - γ/2` back; between the cells with `t₂`:

`(Kψ)_A j = a ψ_B j + t₂ ψ_B (j-1)`,  `(Kψ)_B j = b ψ_A j + t₂ ψ_A (j+1)`.

For a Hermitian chain the ring, the long open chain and the half-infinite chain agree on where
the zero modes appear. Here all three differ.

## Physical assumptions
One particle, nearest-neighbour hopping: the amplitudes are inputs that describe the system.

## Main results
- `asymmetricChain_mul_diagonal`: for `a b > 0`, that is `|t₁| > |γ|/2`, the open chain is similar
  to the Hermitian chain with `t̄₁ = √(t₁² - γ²/4)` inside the cells
- `exists_small_levels`, `le_abs_of_asymmetricChain`: **the long open chain has two levels near
  zero for `γ²/4 < t₁² < t₂² + γ²/4` and a gap for `t₁² > t₂² + γ²/4`**
- `exists_blochZero_iff`: **the bands of the ring touch zero for `|a| = |t₂|` or `|b| = |t₂|`**
- `exists_halfLine_zeroMode_iff`: **the half-infinite chain has a zero mode iff `|b| < |t₂|`**
- `halfLine_and_open_chain_disagree`: at `t₁ = 13/10`, `γ = 3/2`, `t₂ = 1` the half-infinite chain
  has a zero mode, every finite open chain has a gap, and the ring is gapped

## Not covered
The generalized Brillouin zone of Yao and Wang and their non-Bloch winding number; `|t₁| ≤ |γ|/2`,
where the spectrum of the open chain is not real.

## References
- S. Yao, Z. Wang, *Edge states and topological invariants of non-Hermitian systems*, Phys. Rev.
  Lett. **121**, 086803 (2018)
-/

@[expose] public section

open Matrix Finset Complex
open scoped ComplexConjugate ZMod

namespace PhysicsMath.CondensedMatter.NonHermitian

open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.TopologicalChains

/-- The open chain of `N` cells, `Sum.inl j` the site `A` and `Sum.inr j` the site `B` of the
cell `j`. -/
noncomputable def asymmetricChain (a b t₂ : ℝ) (N : ℕ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  fromBlocks 0 (chainBlock (fun _ => (a : ℂ)) (fun _ => (t₂ : ℂ)) N)ᵀ
    (chainBlock (fun _ => (b : ℂ)) (fun _ => (t₂ : ℂ)) N) 0

/-- **The similarity to a Hermitian chain**: with `r² = b/a` and `s = a r`, `K D = D H` for
`D = diag (r^j on A, r^(j+1) on B)`. -/
theorem asymmetricChain_mul_diagonal {a b r s : ℝ} (t₂ : ℝ) (ha : a * r = s) (hb : r * s = b)
    (N : ℕ) :
    let D := diagonal (Sum.elim (fun j : Fin N => (r : ℂ) ^ (j : ℕ))
      fun j : Fin N => (r : ℂ) ^ ((j : ℕ) + 1))
    asymmetricChain a b t₂ N * D = D * chainHamiltonian (fun _ => s) (fun _ => t₂) N := by
  intro D
  ext i j
  rw [mul_diagonal, diagonal_mul]
  rcases i with i | i <;> rcases j with j | j
  · simp [asymmetricChain, chainHamiltonian]
  · simp only [asymmetricChain, chainHamiltonian, fromBlocks_apply₁₂, transpose_apply,
      conjTranspose_apply, Sum.elim_inl, Sum.elim_inr, chainBlock, of_apply, conj_ofReal,
      apply_ite (star : ℂ → ℂ), star_zero, Complex.star_def]
    split_ifs with h1 h2
    · rw [h1, ← ha]
      push_cast
      ring
    · rw [h2]
      ring
    · simp
  · simp only [asymmetricChain, chainHamiltonian, fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr,
      chainBlock, of_apply, conj_ofReal]
    split_ifs with h1 h2
    · rw [h1, ← hb]
      push_cast
      ring
    · rw [h2]
      ring
    · simp
  · simp [asymmetricChain, chainHamiltonian]

private theorem exists_gauge {a b : ℝ} (hab : 0 < a * b) :
    ∃ r s : ℝ, r ≠ 0 ∧ a * r = s ∧ r * s = b ∧ s ^ 2 = a * b := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab.ne'
  have hq : 0 < b / a := by
    have := div_pos hab (mul_self_pos.mpr ha)
    rwa [mul_div_mul_left _ _ ha] at this
  have h2 : √(b / a) ^ 2 = b / a := Real.sq_sqrt hq.le
  refine ⟨√(b / a), a * √(b / a), (Real.sqrt_pos.mpr hq).ne', rfl, ?_, ?_⟩
  · rw [show √(b / a) * (a * √(b / a)) = a * √(b / a) ^ 2 by ring, h2, mul_div_cancel₀ _ ha]
  · rw [mul_pow, h2]
    field_simp

/-- Eigenvectors are carried over by the similarity. -/
private theorem mulVec_gauge {a b r s : ℝ} (t₂ : ℝ) (ha : a * r = s) (hb : r * s = b) {N : ℕ}
    {E : ℂ} {ψ : Fin N ⊕ Fin N → ℂ}
    (h : chainHamiltonian (fun _ => s) (fun _ => t₂) N *ᵥ ψ = E • ψ) :
    let D := diagonal (Sum.elim (fun j : Fin N => (r : ℂ) ^ (j : ℕ))
      fun j : Fin N => (r : ℂ) ^ ((j : ℕ) + 1))
    asymmetricChain a b t₂ N *ᵥ (D *ᵥ ψ) = E • (D *ᵥ ψ) := by
  intro D
  rw [mulVec_mulVec, asymmetricChain_mul_diagonal t₂ ha hb, ← mulVec_mulVec, h, mulVec_smul]

private theorem gauge_ne_zero {r : ℝ} (hr : r ≠ 0) {N : ℕ} {ψ : Fin N ⊕ Fin N → ℂ} (hψ : ψ ≠ 0) :
    diagonal (Sum.elim (fun j : Fin N => (r : ℂ) ^ (j : ℕ))
      fun j : Fin N => (r : ℂ) ^ ((j : ℕ) + 1)) *ᵥ ψ ≠ 0 := by
  intro h
  refine hψ (funext fun i => ?_)
  have := congrFun h i
  rw [mulVec_diagonal] at this
  refine (mul_eq_zero.mp this).resolve_left ?_
  rcases i with i | i <;> exact pow_ne_zero _ (ofReal_ne_zero.mpr hr)

/-- **Two levels approach zero exponentially with the length** if `0 < a b < t₂²`: there is
`E ≠ 0` with `|E| ≤ |t₂| (√(a b)/|t₂|)^N` such that `E` and `-E` are eigenvalues of the open chain.
(The bound holds for every `a b > 0`.) -/
theorem exists_small_levels {a b t₂ : ℝ} (hab : 0 < a * b) (ht : t₂ ≠ 0) {N : ℕ} (hN : 0 < N) :
    ∃ E : ℝ, E ≠ 0 ∧ |E| ≤ |t₂| * (√(a * b) / |t₂|) ^ N ∧
      ∀ σ : ℂ, σ ^ 2 = 1 → ∃ ψ ≠ 0, asymmetricChain a b t₂ N *ᵥ ψ = (σ * E) • ψ := by
  obtain ⟨r, s, hr, ha, hb, hs⟩ := exists_gauge hab
  have hs0 : s ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hs
    exact hab.ne hs
  have hsabs : |s| = √(a * b) := by rw [← hs, Real.sqrt_sq_eq_abs]
  obtain ⟨E, hE, ψ, hψ0, hψ⟩ :=
    exists_eigenvalue_abs_le (v := (s : ℂ)) (ofReal_ne_zero.mpr ht) hN
  rw [norm_div, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hsabs] at hE
  refine ⟨E, fun h => ?_, hE, fun σ hσ => ?_⟩
  · rw [h, ofReal_zero, zero_smul] at hψ
    exact hψ0 (eq_zero_of_chainHamiltonian_mulVec_eq_zero _ _ _
      (fun _ _ => ofReal_ne_zero.mpr hs0) _ hψ)
  set A := ψ ∘ Sum.inl with hA
  set B := ψ ∘ Sum.inr with hB
  have hψs : ψ = Sum.elim A B := (Sum.elim_comp_inl_inr ψ).symm
  rw [hψs, chainHamiltonian_mulVec] at hψ
  set T := chainBlock (fun _ => (s : ℂ)) (fun _ => (t₂ : ℂ)) N with hT
  have h1 : Tᴴ *ᵥ B = (E : ℂ) • A := funext fun i => congrFun hψ (Sum.inl i)
  have h2 : T *ᵥ A = (E : ℂ) • B := funext fun i => congrFun hψ (Sum.inr i)
  have hφ : chainHamiltonian (fun _ => (s : ℂ)) (fun _ => (t₂ : ℂ)) N *ᵥ Sum.elim A (σ • B)
      = (σ * E) • Sum.elim A (σ • B) := by
    rw [chainHamiltonian_mulVec, ← hT, mulVec_smul, h1, h2]
    funext i
    rcases i with i | i
    · simp [mul_assoc]
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      linear_combination -(E : ℂ) * B i * hσ
  have hφ0 : Sum.elim A (σ • B) ≠ 0 := fun h0 => by
    have hσ0 : σ ≠ 0 := by
      rintro rfl
      simp at hσ
    refine hψ0 (funext fun i => ?_)
    rcases i with i | i
    · exact congrFun h0 (Sum.inl i)
    · exact (mul_eq_zero.mp (congrFun h0 (Sum.inr i))).resolve_left hσ0
  exact ⟨_, gauge_ne_zero hr hφ0, mulVec_gauge t₂ ha hb hφ⟩

/-- `‖x + y‖ ≥ (p - q) ‖u‖` in the form of sums of squares. -/
private theorem sq_sub_mul_sum_le {N : ℕ} (s w : ℝ) (h : |w| ≤ |s|) (u v : Fin N → ℂ)
    (hv : ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2) :
    (|s| - |w|) ^ 2 * ∑ i, ‖u i‖ ^ 2 ≤ ∑ i, ‖(s : ℂ) * u i + w * v i‖ ^ 2 := by
  set U : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 u
  set V : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
  have hVU : ‖V‖ ≤ ‖U‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rwa [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h1 : (|s| - |w|) * ‖U‖ ≤ ‖(s : ℂ) • U + (w : ℂ) • V‖ := by
    have h2 := norm_sub_norm_le ((s : ℂ) • U) (-((w : ℂ) • V))
    rw [sub_neg_eq_add, norm_neg, norm_smul, norm_smul, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs] at h2
    have := mul_le_mul_of_nonneg_left hVU (abs_nonneg w)
    linarith
  have := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr h) (norm_nonneg _)) h1 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at this
  exact this

/-- The block of a uniform chain moves the amplitudes by at least `|s| - |w|` in the norm, if
`|w| ≤ |s|`: it is `s` plus `w` times a shift, and so is its adjoint. -/
private theorem sq_sub_mul_sum_le_chainBlock {N : ℕ} {s w : ℝ} (h : |w| ≤ |s|) (u : Fin N → ℂ) :
    (|s| - |w|) ^ 2 * ∑ i, ‖u i‖ ^ 2
        ≤ ∑ i, ‖(chainBlock (fun _ => (s : ℂ)) (fun _ => (w : ℂ)) N *ᵥ u) i‖ ^ 2 ∧
      (|s| - |w|) ^ 2 * ∑ i, ‖u i‖ ^ 2
        ≤ ∑ i, ‖((chainBlock (fun _ => (s : ℂ)) (fun _ => (w : ℂ)) N)ᴴ *ᵥ u) i‖ ^ 2 := by
  set T := chainBlock (fun _ => (s : ℂ)) (fun _ => (w : ℂ)) N with hT
  have hsplit : ∀ i : Fin N,
      (T *ᵥ u) i = s * u i + w * ∑ j : Fin N, if (j : ℕ) = i + 1 then u j else 0 := by
    intro i
    rw [hT, chainBlock_mulVec, conj_ofReal, conj_ofReal]
    congr 1
    split_ifs with h
    · rw [sum_eq_single (⟨i + 1, h⟩ : Fin N)]
      · simp
      · exact fun j _ hj => ite_eq_right fun hj' => hj (Fin.ext hj')
      · simp
    · rw [sum_eq_zero fun j _ => ite_eq_right fun hj => h (by rw [← hj]; exact j.isLt), mul_zero]
  have hsplit' : ∀ i : Fin N,
      (Tᴴ *ᵥ u) i = s * u i + w * ∑ j : Fin N, if (i : ℕ) = j + 1 then u j else 0 := by
    intro i
    have hentry : ∀ j, Tᴴ i j * u j
        = (if j = i then (s : ℂ) * u j else 0) + w * if (i : ℕ) = j + 1 then u j else 0 := by
      intro j
      simp only [conjTranspose_apply, hT, chainBlock, of_apply, conj_ofReal]
      by_cases h : i = j
      · subst h
        simp
      · by_cases h' : (i : ℕ) = j + 1 <;> simp [h, Ne.symm h, h']
    simp only [mulVec, dotProduct, hentry, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
      mul_sum]
  simp only [hsplit, hsplit']
  exact ⟨sq_sub_mul_sum_le s w h u _ (sum_sq_partialPermutation_le u
      (fun i j => (j : ℕ) = i + 1) (fun i j k h h' => Fin.ext (h.trans h'.symm))
      fun i k j h h' => Fin.ext (by omega)),
    sq_sub_mul_sum_le s w h u _ (sum_sq_partialPermutation_le u
      (fun i j => (i : ℕ) = j + 1) (fun i j k h h' => Fin.ext (by omega))
      fun i k j h h' => Fin.ext (h.trans h'.symm))⟩

/-- **The gap of the Hermitian chain**: every eigenvalue of the uniform open chain with
`|w| ≤ |s|` has `|E| ≥ |s| - |w|`. -/
private theorem le_abs_of_uniformChain {N : ℕ} {s w : ℝ} (h : |w| ≤ |s|) {E : ℂ}
    {φ : Fin N ⊕ Fin N → ℂ} (hφ0 : φ ≠ 0)
    (hH : chainHamiltonian (fun _ => (s : ℂ)) (fun _ => (w : ℂ)) N *ᵥ φ = E • φ) :
    |s| - |w| ≤ ‖E‖ := by
  set A := φ ∘ Sum.inl with hA
  set B := φ ∘ Sum.inr with hB
  rw [show φ = Sum.elim A B from (Sum.elim_comp_inl_inr φ).symm, chainHamiltonian_mulVec] at hH
  set T := chainBlock (fun _ => (s : ℂ)) (fun _ => (w : ℂ)) N with hT
  have h1 : Tᴴ *ᵥ B = E • A := funext fun i => congrFun hH (Sum.inl i)
  have h2 : T *ᵥ A = E • B := funext fun i => congrFun hH (Sum.inr i)
  have hA' := (sq_sub_mul_sum_le_chainBlock h A).1
  have hB' := (sq_sub_mul_sum_le_chainBlock h B).2
  rw [← hT, h2] at hA'
  rw [← hT, h1] at hB'
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum] at hA' hB'
  have hpos : 0 < ∑ i, ‖A i‖ ^ 2 + ∑ i, ‖B i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hφ0
    have key : ∀ (u : Fin N → ℂ) (j : Fin N), u j ≠ 0 → 0 < ∑ i, ‖u i‖ ^ 2 := fun u j hj =>
      sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, pow_pos (norm_pos_iff.mpr hj) 2⟩
    rcases i with i | i
    · exact add_pos_of_pos_of_nonneg (key A i hi) (sum_nonneg fun _ _ => sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => sq_nonneg _) (key B i hi)
  refine (sq_le_sq₀ (sub_nonneg.mpr h) (norm_nonneg _)).mp (le_of_mul_le_mul_right ?_ hpos)
  linear_combination hA' + hB'

/-- The similarity carries every eigenvector of the chain with asymmetric hopping to one of the
Hermitian chain. -/
private theorem exists_hermitian_eigenvector {a b r s : ℝ} (t₂ : ℝ) (hr : r ≠ 0)
    (ha : a * r = s) (hb : r * s = b) {N : ℕ} {E : ℂ} {ψ : Fin N ⊕ Fin N → ℂ} (hψ0 : ψ ≠ 0)
    (hψ : asymmetricChain a b t₂ N *ᵥ ψ = E • ψ) :
    ∃ φ ≠ 0, chainHamiltonian (fun _ => (s : ℂ)) (fun _ => (t₂ : ℂ)) N *ᵥ φ = E • φ := by
  set d : Fin N ⊕ Fin N → ℂ := Sum.elim (fun j : Fin N => (r : ℂ) ^ (j : ℕ))
    fun j : Fin N => (r : ℂ) ^ ((j : ℕ) + 1) with hd
  set φ : Fin N ⊕ Fin N → ℂ := fun i => (d i)⁻¹ * ψ i with hφ
  have hd0 : ∀ i, d i ≠ 0 := fun i => by
    rcases i with i | i <;> exact pow_ne_zero _ (ofReal_ne_zero.mpr hr)
  have hDφ : diagonal d *ᵥ φ = ψ := funext fun i => by
    rw [mulVec_diagonal, hφ, mul_inv_cancel_left₀ (hd0 i)]
  refine ⟨φ, fun h => hψ0 (by rw [← hDφ, h, mulVec_zero]), funext fun i => ?_⟩
  have h1 : diagonal d *ᵥ (chainHamiltonian (fun _ => (s : ℂ)) (fun _ => (t₂ : ℂ)) N *ᵥ φ)
      = diagonal d *ᵥ (E • φ) := by
    rw [mulVec_mulVec, ← asymmetricChain_mul_diagonal t₂ ha hb, ← mulVec_mulVec, hDφ, hψ,
      mulVec_smul, hDφ]
  have := congrFun h1 i
  rw [mulVec_diagonal, mulVec_diagonal] at this
  exact mul_left_cancel₀ (hd0 i) this

/-- **A gap for `a b > t₂²`**: every eigenvalue `E` of every finite open chain has
`|E| ≥ √(a b) - |t₂|`. -/
theorem le_abs_of_asymmetricChain {a b t₂ : ℝ} (hab : t₂ ^ 2 < a * b) {N : ℕ} {E : ℂ}
    {ψ : Fin N ⊕ Fin N → ℂ} (hψ0 : ψ ≠ 0) (hψ : asymmetricChain a b t₂ N *ᵥ ψ = E • ψ) :
    √(a * b) - |t₂| ≤ ‖E‖ := by
  obtain ⟨r, s, hr, ha, hb, hs⟩ := exists_gauge ((sq_nonneg t₂).trans_lt hab)
  have hsabs : |s| = √(a * b) := by rw [← hs, Real.sqrt_sq_eq_abs]
  obtain ⟨φ, hφ0, hH⟩ := exists_hermitian_eigenvector t₂ hr ha hb hψ0 hψ
  rw [← hsabs]
  exact le_abs_of_uniformChain (hsabs ▸ Real.abs_le_sqrt hab.le) hφ0 hH

/-! ### The ring -/

/-- The Bloch matrix of the chain, `[[0, a + t₂/β], [b + t₂ β, 0]]`. -/
noncomputable def asymmetricBloch (a b t₂ : ℝ) (β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, a + t₂ * β⁻¹; b + t₂ * β, 0]

/-- A plane wave `β^j u` with `β^N = 1` is an eigenvector on the ring of `N` cells if `u` is one of
the Bloch matrix. -/
theorem ring_planeWave {a b t₂ : ℝ} {N : ℕ} [NeZero N] (m : ZMod N) {E : ℂ} {u : Fin 2 → ℂ}
    (hu : asymmetricBloch a b t₂ (ZMod.stdAddChar m) *ᵥ u = E • u) (j : ZMod N) :
    let ψA : ZMod N → ℂ := fun i => ZMod.stdAddChar (m * i) * u 0
    let ψB : ZMod N → ℂ := fun i => ZMod.stdAddChar (m * i) * u 1
    a * ψB j + t₂ * ψB (j - 1) = E * ψA j ∧ b * ψA j + t₂ * ψA (j + 1) = E * ψB j := by
  intro ψA ψB
  have h0 := congrFun hu 0
  have h1 := congrFun hu 1
  simp only [asymmetricBloch, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
    cons_val_one, cons_val_fin_one, cons_val', zero_mul, zero_add, add_zero, Pi.smul_apply,
    smul_eq_mul] at h0 h1
  rw [← AddChar.map_neg_eq_inv] at h0
  simp only [ψA, ψB, mul_add, mul_one, sub_eq_add_neg, mul_neg, AddChar.map_add_eq_mul]
  exact ⟨by linear_combination ZMod.stdAddChar (m * j) * h0,
    by linear_combination ZMod.stdAddChar (m * j) * h1⟩

/-- **Where the bands of the ring touch zero**: `det` of the Bloch matrix vanishes for some `β` on
the unit circle iff `|a| = |t₂|` or `|b| = |t₂|`. -/
theorem exists_blochZero_iff (a b t₂ : ℝ) :
    (∃ β : ℂ, ‖β‖ = 1 ∧ (asymmetricBloch a b t₂ β).det = 0) ↔ |a| = |t₂| ∨ |b| = |t₂| := by
  have hdet : ∀ β : ℂ, (asymmetricBloch a b t₂ β).det = 0
      ↔ (a : ℂ) + t₂ * β⁻¹ = 0 ∨ (b : ℂ) + t₂ * β = 0 := fun β => by
    rw [asymmetricBloch, det_fin_two_of, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero]
  have habs : ∀ x : ℝ, ∀ z : ℂ, ‖z‖ = 1 → (x : ℂ) + t₂ * z = 0 → |x| = |t₂| := by
    intro x z hz h
    have := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rwa [norm_neg, norm_mul, norm_real, norm_real, hz, mul_one] at this
  have hsign : ∀ x : ℝ, |x| = |t₂| → ∃ β : ℂ, ‖β‖ = 1 ∧ (x : ℂ) + t₂ * β = 0
      ∧ β⁻¹ = β := by
    intro x h
    rcases abs_eq_abs.mp h with h | h
    · exact ⟨-1, by simp, by rw [h]; ring, by norm_num⟩
    · exact ⟨1, by simp, by rw [h]; push_cast; ring, by norm_num⟩
  simp only [hdet]
  constructor
  · rintro ⟨β, hβ, h | h⟩
    · exact Or.inl (habs a β⁻¹ (by rw [norm_inv, hβ, inv_one]) h)
    · exact Or.inr (habs b β hβ h)
  · rintro (h | h)
    · obtain ⟨β, hβ, h0, hi⟩ := hsign a h
      exact ⟨β, hβ, Or.inl (by rwa [hi])⟩
    · obtain ⟨β, hβ, h0, -⟩ := hsign b h
      exact ⟨β, hβ, Or.inr h0⟩

/-! ### The half-infinite chain -/

/-- A square summable zero mode of the chain with the cells `0, 1, 2, …`. -/
structure IsHalfLineZeroMode (a b t₂ : ℝ) (ψA ψB : ℕ → ℂ) : Prop where
  summable_A : Summable fun j => ‖ψA j‖ ^ 2
  summable_B : Summable fun j => ‖ψB j‖ ^ 2
  eq_A_zero : (a : ℂ) * ψB 0 = 0
  eq_A : ∀ j, (a : ℂ) * ψB (j + 1) + t₂ * ψB j = 0
  eq_B : ∀ j, (b : ℂ) * ψA j + t₂ * ψA (j + 1) = 0

/-- **The half-infinite chain has a zero mode iff `|b| < |t₂|`.** It lives on the sites `A`. -/
theorem exists_halfLine_zeroMode_iff (a b : ℝ) {t₂ : ℝ} (ht : t₂ ≠ 0) :
    (∃ ψA ψB, IsHalfLineZeroMode a b t₂ ψA ψB ∧ (ψA ≠ 0 ∨ ψB ≠ 0)) ↔ |b| < |t₂| := by
  have ht' : (t₂ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  set q : ℂ := -(b / t₂) with hq
  have hsum : ∀ c : ℂ, c ≠ 0 → ((Summable fun j : ℕ => ‖c * q ^ j‖ ^ 2) ↔ |b| < |t₂|) := by
    intro c hc
    have e : ∀ j : ℕ, ‖c * q ^ j‖ ^ 2 = ‖c‖ ^ 2 * (‖q‖ ^ 2) ^ j := fun j => by
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j]
    simp only [e]
    rw [summable_mul_left_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)),
      summable_geometric_iff_norm_lt_one, norm_pow, norm_norm,
      pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hq, norm_neg, norm_div, norm_real,
      norm_real, Real.norm_eq_abs, Real.norm_eq_abs, div_lt_one (abs_pos.mpr ht)]
  constructor
  · rintro ⟨ψA, ψB, h, hne⟩
    have hB : ψB = 0 := by
      funext j
      rcases eq_or_ne a 0 with ha | ha
      · have := h.eq_A j
        rw [ha, ofReal_zero, zero_mul, zero_add] at this
        exact (mul_eq_zero.mp this).resolve_left ht'
      have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
      induction j with
      | zero => exact (mul_eq_zero.mp h.eq_A_zero).resolve_left ha'
      | succ j ih =>
        have := h.eq_A j
        rw [ih, Pi.zero_apply, mul_zero, add_zero] at this
        exact (mul_eq_zero.mp this).resolve_left ha'
    have hA : ∀ j, ψA j = ψA 0 * q ^ j := fun j => by
      induction j with
      | zero => rw [pow_zero, mul_one]
      | succ j ih =>
        have h1 : ψA (j + 1) = ψA j * q := by
          rw [hq]
          field_simp
          linear_combination h.eq_B j
        rw [h1, ih, pow_succ, mul_assoc]
    have h0 : ψA 0 ≠ 0 := fun h0 => by
      rcases hne with hne | hne
      · exact hne (funext fun j => by rw [hA, h0, zero_mul, Pi.zero_apply])
      · exact hne hB
    exact (hsum _ h0).mp (h.summable_A.congr fun j => by rw [← hA])
  · intro h
    refine ⟨fun j => q ^ j, 0, ⟨?_, by simp, by simp, by simp, fun j => ?_⟩,
      Or.inl fun h0 => by simpa using congrFun h0 0⟩
    · simpa using (hsum 1 one_ne_zero).mpr h
    · have : (t₂ : ℂ) * q = -b := by
        rw [hq, mul_neg, mul_div_cancel₀ _ ht']
      rw [pow_succ']
      linear_combination q ^ j * this

/-- **The limit of long chains and the half-infinite chain do not agree.** For `γ = 3/2`, `t₂ = 1`,
`t₁ = 13/10` the half-infinite chain has a zero mode, every finite open chain has all its energies
at a distance of at least `√(451)/20 - 1 > 0` from zero, and the bands of the ring do not touch
zero. -/
theorem halfLine_and_open_chain_disagree :
    let a : ℝ := 13 / 10 + 3 / 2 / 2
    let b : ℝ := 13 / 10 - 3 / 2 / 2
    (∃ ψA ψB, IsHalfLineZeroMode a b 1 ψA ψB ∧ (ψA ≠ 0 ∨ ψB ≠ 0)) ∧
      (∃ δ > 0, ∀ (N : ℕ) (E : ℂ) (ψ : Fin N ⊕ Fin N → ℂ), ψ ≠ 0 →
        asymmetricChain a b 1 N *ᵥ ψ = E • ψ → δ ≤ ‖E‖) ∧
      ¬ ∃ β : ℂ, ‖β‖ = 1 ∧ (asymmetricBloch a b 1 β).det = 0 := by
  intro a b
  have ha : a = 41 / 20 := by norm_num [a]
  have hb : b = 11 / 20 := by norm_num [b]
  have hab : (1 : ℝ) ^ 2 < a * b := by
    rw [ha, hb]
    norm_num
  refine ⟨(exists_halfLine_zeroMode_iff a b one_ne_zero).mpr ?_,
    ⟨√(a * b) - |1|, ?_, fun N E ψ h0 h => le_abs_of_asymmetricChain hab h0 h⟩, ?_⟩
  · rw [hb, abs_one, abs_of_nonneg (by norm_num)]
    norm_num
  · rw [abs_one, gt_iff_lt, sub_pos, Real.lt_sqrt zero_le_one]
    exact hab
  · rw [exists_blochZero_iff, ha, hb, abs_one, abs_of_nonneg (by norm_num),
      abs_of_nonneg (by norm_num)]
    norm_num

end PhysicsMath.CondensedMatter.NonHermitian
