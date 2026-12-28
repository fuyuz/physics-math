module

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.Mathematics.TensorMatrix
public import PhysicsMath.QuantumMechanics.TimeReversal.Kramers

/-!
# Time reversal of electrons with spin

The states of `N` electrons with spin, in a basis of `ι` real orbital wave functions, have the
amplitudes `ψ (o, a)` with `o ∈ ι` and `a : Fin N → Fin 2` the spin components. Time reversal is
`Θψ = (1 ⊗ (iσ_y)^{⊗N}) ψ̄`. Its square is `(-1)^N`. Hence for an **odd** number of electrons
and a Hamiltonian that commutes with `Θ` — spin–orbit coupling does, a magnetic field does not —
every energy level is at least doubly degenerate.

## Physical assumptions
Time reversal of one spin one half is `iσ_y` times complex conjugation, of several spins the
tensor product, and the orbital wave functions of the basis are real. This describes the action of
time reversal on the system. No symmetrization of the wave function is imposed: the results hold
on the antisymmetric subspace as well by `even_finrank_of_antiunitary_mem`, which is not spelled
out here. The Hamiltonian is an input.

## Main definitions
- `spinReversalMatrix ι N`: `1 ⊗ (iσ_y)^{⊗N}`
- `spinReversal ι N`: `Θψ = W ψ̄`
- `spinOperator i a`: the Pauli matrix `σ_a` of the electron `i`

## Main results
- `spinReversal_sq`: `Θ² = (-1)^N`
- `even_finrank_eigenspace_of_odd`: **Kramers' degeneracy** for an odd number of electrons
- `spinReversal_commute_spinOrbit`: spin–orbit coupling respects time reversal
- `finrank_eigenspace_zeeman`: a magnetic field splits the two states of one electron

## References
- C. L. Kane, E. J. Mele, *Quantum spin Hall effect in graphene*, Phys. Rev. Lett. **95**, 226801
  (2005)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.TimeReversal

open Matrix Module Module.End Complex
open PhysicsMath.Mathematics
open scoped Kronecker ComplexConjugate

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ)

/-- The matrix `iσ_y = [[0, 1], [-1, 0]]` of the time reversal of one spin. -/
def spinFlip : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- `spinFlip` is `iσ_y`. -/
theorem spinFlip_eq : spinFlip = I • pauliSigma 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [spinFlip, pauliSigma]

/-- The unitary part `1 ⊗ (iσ_y)^{⊗N}` of time reversal. -/
def spinReversalMatrix : Matrix (ι × (Fin N → Fin 2)) (ι × (Fin N → Fin 2)) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ tensorMatrix fun _ : Fin N => spinFlip

private theorem spinFlip_conjTranspose_mul : spinFlipᴴ * spinFlip = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [spinFlip, Matrix.mul_apply, Fin.sum_univ_two]

private theorem spinFlip_mul_self : spinFlip * spinFlip = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [spinFlip, Matrix.mul_apply, Fin.sum_univ_two]

private theorem spinFlip_map_conj : spinFlip.map (starRingEnd ℂ) = spinFlip := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [spinFlip]

private theorem conjTranspose_tensorMatrix (M : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorMatrix M)ᴴ = tensorMatrix fun i => (M i)ᴴ := by
  ext a b
  simp [tensorMatrix_apply, conjTranspose_apply]

private theorem map_conj_tensorMatrix (M : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorMatrix M).map (starRingEnd ℂ) = tensorMatrix fun i => (M i).map (starRingEnd ℂ) := by
  ext a b
  simp [tensorMatrix_apply]

theorem conjTranspose_spinReversalMatrix_mul :
    (spinReversalMatrix ι N)ᴴ * spinReversalMatrix ι N = 1 := by
  rw [spinReversalMatrix, conjTranspose_kronecker, conjTranspose_tensorMatrix,
    ← mul_kronecker_mul, ← tensorMatrix_mul, conjTranspose_one, Matrix.one_mul]
  simp only [spinFlip_conjTranspose_mul, tensorMatrix_one, one_kronecker_one]

/-- `W W̄ = (-1)^N`. -/
theorem spinReversalMatrix_mul_map_conj :
    spinReversalMatrix ι N * (spinReversalMatrix ι N).map (starRingEnd ℂ) = (-1 : ℂ) ^ N • 1 := by
  have hW : (spinReversalMatrix ι N).map (starRingEnd ℂ) = spinReversalMatrix ι N := by
    ext ⟨o, a⟩ ⟨o', b⟩
    have h := congrFun (congrFun (map_conj_tensorMatrix N fun _ => spinFlip) a) b
    simp only [spinFlip_map_conj, map_apply] at h
    simp only [spinReversalMatrix, map_apply, kroneckerMap_apply, map_mul, h, Matrix.one_apply]
    split_ifs <;> simp
  have hs : tensorMatrix (fun _ : Fin N => (-1 : Matrix (Fin 2) (Fin 2) ℂ))
      = (-1 : ℂ) ^ N • (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) := by
    rw [← tensorMatrix_one]
    ext a b
    have h : ∀ i, (-1 : Matrix (Fin 2) (Fin 2) ℂ) (a i) (b i)
        = -1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) (a i) (b i) := fun i => by
      rw [Matrix.neg_apply, neg_one_mul]
    rw [Matrix.smul_apply, tensorMatrix_apply, tensorMatrix_apply,
      Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hW, spinReversalMatrix, ← mul_kronecker_mul, ← tensorMatrix_mul, Matrix.one_mul]
  simp only [spinFlip_mul_self, hs, kronecker_smul, one_kronecker_one]

/-- **Time reversal** `Θψ = (1 ⊗ (iσ_y)^{⊗N}) ψ̄` of `N` electrons. -/
noncomputable def spinReversal :
    EuclideanSpace ℂ (ι × (Fin N → Fin 2)) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (ι × (Fin N → Fin 2)) :=
  matrixAntiunitary (spinReversalMatrix ι N) (conjTranspose_spinReversalMatrix_mul ι N)

/-- **`Θ² = (-1)^N`**. -/
theorem spinReversal_sq (x : EuclideanSpace ℂ (ι × (Fin N → Fin 2))) :
    spinReversal ι N (spinReversal ι N x) = (-1 : ℂ) ^ N • x := by
  have h : ∀ y : EuclideanSpace ℂ (ι × (Fin N → Fin 2)), (spinReversal ι N y).ofLp
      = spinReversalMatrix ι N *ᵥ star y.ofLp := fun _ => rfl
  ext1
  have hs : ∀ (A : Matrix (ι × (Fin N → Fin 2)) (ι × (Fin N → Fin 2)) ℂ) v,
      star (A *ᵥ star v) = A.map (starRingEnd ℂ) *ᵥ v := fun A v => by
    funext i
    simp [mulVec, dotProduct]
  rw [h, h, hs, mulVec_mulVec, spinReversalMatrix_mul_map_conj, smul_mulVec, one_mulVec,
    WithLp.ofLp_smul]

/-- **Kramers' degeneracy**: every energy level of an odd number of electrons with a Hamiltonian
that commutes with time reversal, `W H̄ = H W`, has even dimension. -/
theorem even_finrank_eigenspace_of_odd (hN : Odd N)
    {H : Matrix (ι × (Fin N → Fin 2)) (ι × (Fin N → Fin 2)) ℂ} (hH : H.IsHermitian)
    (hc : spinReversalMatrix ι N * H.map (starRingEnd ℂ) = H * spinReversalMatrix ι N) (E : ℂ) :
    Even (finrank ℂ (eigenspace (toEuclideanLin H) E)) := by
  refine even_finrank_eigenspace (Θ := spinReversal ι N) (fun x => ?_)
    (isSymmetric_toEuclideanLin_iff.2 hH)
    ((matrixAntiunitary_commute_iff _ H).2 hc) E
  rw [spinReversal_sq, hN.neg_one_pow, neg_one_smul]

/-! ### Spin–orbit coupling and magnetic field -/

/-- The Pauli matrix `σ_a` of the electron `i`, acting on the spins of `N` electrons. -/
def spinOperator (i : Fin N) (a : Fin 3) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  tensorMatrix fun j => if j = i then pauliSigma a else 1

/-- **A spin is odd under time reversal**: `W σ̄ W† = -σ`, hence `W σ̄ = -σ W`. -/
theorem spinReversalMatrix_mul_spinOperator (i : Fin N) (a : Fin 3) :
    spinReversalMatrix ι N * ((1 : Matrix ι ι ℂ) ⊗ₖ spinOperator N i a).map (starRingEnd ℂ)
      = -(((1 : Matrix ι ι ℂ) ⊗ₖ spinOperator N i a) * spinReversalMatrix ι N) := by
  have h1 : ∀ b : Fin 3, spinFlip * (pauliSigma b).map (starRingEnd ℂ)
      = -(pauliSigma b * spinFlip) := by
    intro b
    ext x y
    fin_cases b <;> fin_cases x <;> fin_cases y <;>
      simp [spinFlip, pauliSigma, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : tensorMatrix (fun _ : Fin N => spinFlip)
        * (spinOperator N i a).map (starRingEnd ℂ)
      = -(spinOperator N i a * tensorMatrix fun _ : Fin N => spinFlip) := by
    rw [spinOperator, map_conj_tensorMatrix, ← tensorMatrix_mul, ← tensorMatrix_mul]
    ext x y
    have h : ∀ j, (spinFlip * (if j = i then pauliSigma a else 1).map (starRingEnd ℂ)) (x j) (y j)
        = (if j = i then -1 else 1)
          * ((if j = i then pauliSigma a else 1) * spinFlip) (x j) (y j) := by
      intro j
      split_ifs
      · rw [h1, Matrix.neg_apply, neg_one_mul]
      · rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.one_mul, one_mul]
    rw [Matrix.neg_apply, tensorMatrix_apply, tensorMatrix_apply,
      Finset.prod_congr rfl fun j _ => h j, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      ite_eq_left (Finset.mem_univ i), neg_one_mul]
  have hm : ((1 : Matrix ι ι ℂ) ⊗ₖ spinOperator N i a).map (starRingEnd ℂ)
      = (1 : Matrix ι ι ℂ) ⊗ₖ (spinOperator N i a).map (starRingEnd ℂ) := by
    ext ⟨o, x⟩ ⟨o', y⟩
    simp only [map_apply, kroneckerMap_apply, map_mul, Matrix.one_apply]
    split_ifs <;> simp
  rw [hm, spinReversalMatrix, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, h2]
  ext
  simp

/-- **Spin–orbit coupling respects time reversal**: a Hamiltonian `H₀ + ∑_{i,a} L_{ia} σ_a^{(i)}`
with a real orbital part `H₀` and purely imaginary orbital operators `L_{ia}` — the orbital
angular momentum in a real basis is of this kind — commutes with `Θ`. -/
theorem spinReversal_commute_spinOrbit (H₀ : Matrix ι ι ℂ) (L : Fin N → Fin 3 → Matrix ι ι ℂ)
    (h₀ : H₀.map (starRingEnd ℂ) = H₀) (hL : ∀ i a, (L i a).map (starRingEnd ℂ) = -L i a) :
    let H := H₀ ⊗ₖ (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
      + ∑ i, ∑ a, L i a ⊗ₖ spinOperator N i a
    spinReversalMatrix ι N * H.map (starRingEnd ℂ) = H * spinReversalMatrix ι N := by
  intro H
  have hmap : ∀ (A : Matrix ι ι ℂ) (B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ),
      (A ⊗ₖ B).map (starRingEnd ℂ)
        = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := by
    intro A B
    ext
    simp
  have hsplit : ∀ (A : Matrix ι ι ℂ) (B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ),
      A ⊗ₖ B = (A ⊗ₖ 1) * ((1 : Matrix ι ι ℂ) ⊗ₖ B) := by
    intro A B
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hA : ∀ A : Matrix ι ι ℂ, spinReversalMatrix ι N * (A ⊗ₖ 1)
      = (A ⊗ₖ (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) * spinReversalMatrix ι N := by
    intro A
    rw [spinReversalMatrix, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have h0 : spinReversalMatrix ι N * (H₀ ⊗ₖ 1).map (starRingEnd ℂ)
      = (H₀ ⊗ₖ (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) * spinReversalMatrix ι N := by
    rw [hmap, h₀, Matrix.map_one _ (map_zero _) (map_one _), hA]
  have h1 : ∀ i a, spinReversalMatrix ι N * (L i a ⊗ₖ spinOperator N i a).map (starRingEnd ℂ)
      = (L i a ⊗ₖ spinOperator N i a) * spinReversalMatrix ι N := by
    intro i a
    have e : (L i a ⊗ₖ spinOperator N i a).map (starRingEnd ℂ)
        = -((L i a ⊗ₖ 1) * ((1 : Matrix ι ι ℂ) ⊗ₖ spinOperator N i a).map (starRingEnd ℂ)) := by
      rw [hmap, hmap, hL, Matrix.map_one _ (map_zero _) (map_one _), ← hsplit]
      ext
      simp
    rw [e, Matrix.mul_neg, ← Matrix.mul_assoc, hA, Matrix.mul_assoc,
      spinReversalMatrix_mul_spinOperator, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
      ← hsplit]
  have hsum : H.map (starRingEnd ℂ) = (H₀ ⊗ₖ 1).map (starRingEnd ℂ)
      + ∑ i, ∑ a, (L i a ⊗ₖ spinOperator N i a).map (starRingEnd ℂ) := by
    ext x y
    simp [H, Matrix.sum_apply]
  rw [hsum, Matrix.mul_add, h0, Matrix.add_mul]
  simp only [Matrix.mul_sum, Matrix.sum_mul, h1]

/-- **A magnetic field splits the Kramers pair**: the Hamiltonian `B σ_z` of the spin of one
electron, `B ≠ 0`, has the two energies `±B`, each with a single state. -/
theorem finrank_eigenspace_zeeman {B : ℂ} (hB : B ≠ 0) (s : Fin 2) :
    finrank ℂ (eigenspace (toEuclideanLin (B • spinOperator 1 0 2)) (![B, -B] s)) = 1 := by
  set a : Fin 2 → Fin 1 → Fin 2 := fun s _ => s with ha
  have hcfg : ∀ x : Fin 1 → Fin 2, x = a (x 0) := fun x => funext fun i => by
    rw [Subsingleton.elim i 0]
  have hM : ∀ x y, spinOperator 1 0 2 x y = if x = y then ![1, -1] (x 0) else 0 := by
    intro x y
    have h : spinOperator 1 0 2 x y = pauliSigma 2 (x 0) (y 0) := by
      simp [spinOperator, tensorMatrix_apply]
    have he : x = y ↔ x 0 = y 0 :=
      ⟨fun h => h ▸ rfl, fun h => by rw [hcfg x, hcfg y, h]⟩
    simp only [h, he]
    generalize x 0 = p
    generalize y 0 = q
    fin_cases p <;> fin_cases q <;> simp [pauliSigma]
  have happ : ∀ (v : EuclideanSpace ℂ (Fin 1 → Fin 2)) (x : Fin 1 → Fin 2),
      (toEuclideanLin (B • spinOperator 1 0 2) v).ofLp x = B * ![1, -1] (x 0) * v.ofLp x := by
    intro v x
    rw [toLpLin_apply]
    change ∑ y, B * spinOperator 1 0 2 x y * v.ofLp y = _
    simp only [hM, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hs : ∀ t : Fin 2, B * ![1, -1] t = ![B, -B] t := fun t => by
    fin_cases t <;> simp
  have hinj : ∀ t : Fin 2, ![B, -B] t = ![B, -B] s → t = s := by
    intro t h
    have hne : B ≠ -B := fun h => hB (CharZero.eq_neg_self_iff.1 h)
    fin_cases t <;> fin_cases s <;> first
      | rfl
      | exact absurd h hne
      | exact absurd h.symm hne
  have hspan : eigenspace (toEuclideanLin (B • spinOperator 1 0 2)) (![B, -B] s)
      = Submodule.span ℂ {EuclideanSpace.single (a s) (1 : ℂ)} := by
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
    · rw [mem_eigenspace_iff] at hv
      refine Submodule.mem_span_singleton.2 ⟨v.ofLp (a s), ?_⟩
      ext x
      by_cases hx : x = a s
      · simp [hx]
      have h := congrFun (congrArg WithLp.ofLp hv) x
      rw [happ, hs, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h
      have h0 : v.ofLp x = 0 := by
        by_contra h0
        exact hx (by rw [hcfg x, hinj _ (mul_right_cancel₀ h0 h)])
      simp [hx, h0]
    · rw [Set.singleton_subset_iff, SetLike.mem_coe, mem_eigenspace_iff]
      ext x
      rw [happ, hs, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hx : x = a s
      · rw [hx]
      · simp [hx]
  have h0 : EuclideanSpace.single (a s) (1 : ℂ) ≠ 0 := fun h => by
    have := congrFun (congrArg WithLp.ofLp h) (a s)
    simp at this
  rw [hspan, finrank_span_singleton h0]

end PhysicsMath.QuantumMechanics.TimeReversal
