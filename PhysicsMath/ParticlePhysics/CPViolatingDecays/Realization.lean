module

public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PhysicsMath.ParticlePhysics.CPViolatingDecays.TotalRates

/-!
# Equal total rates, different single rates

`CPViolatingDecays/TotalRates.lean` derives the relation `A = S Ā*` from unitarity and CPT, and
with it equal total rates of a particle and its antiparticle. Here it is shown that these two
requirements allow nothing less: every scattering matrix `S` of the final states and every vector
`A` of decay amplitudes belongs to a unitary, CPT-invariant family of scattering matrices. So
single rates can differ as much as the equal sum permits: with two final states that scatter into
each other there is a decay with the rates `1, 1` for the particle and `2, 0` for the antiparticle.

## Physical assumptions
The same inputs as in `CPViolatingDecays/TotalRates.lean`. The CPT image of a final state is taken
back to it by a second CPT transformation.

## Main results
- `exists_isWeakScattering`
- `exists_isWeakScattering_forbidden`

## References
- K. M. Watson, *Some general relations between the photoproduction and scattering of π mesons*,
  Phys. Rev. **95**, 228 (1954)
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.CPViolatingDecays

variable {F : Type*} [Fintype F] [DecidableEq F]

open scoped Matrix.Norms.L2Operator in
/-- `e^{εK}` for an antihermitian matrix `K`: unitary, with the derivative `K` at `ε = 0`. -/
private theorem exp_skew {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : Kᴴ = -K) : (∀ ε : ℝ, NormedSpace.exp (ε • K) ∈ unitaryGroup n ℂ) ∧
      ∀ x y, HasDerivAt (fun ε : ℝ => NormedSpace.exp (ε • K) x y) (K x y) 0 := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  refine ⟨fun ε => NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_, fun x y => ?_⟩
  · rw [skewAdjoint.mem_iff, star_smul, star_trivial, star_eq_conjTranspose, hK, smul_neg]
  · have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) K (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
    exact ((LinearMap.toContinuousLinearMap
      (entryLinearMap ℝ ℂ x y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h)

/-- **Every vector of decay amplitudes occurs**: for a unitary scattering matrix `S` of the final
states that is invariant under CPT, and for any amplitudes `A`, there is a unitary, CPT-invariant
family of scattering matrices with these amplitudes. It is `E 𝒮₀ θ(Eᵀ)` with `E = e^{εK}` and the
antihermitian matrix `K` that connects `M` with the final states. -/
theorem exists_isWeakScattering {c : Equiv.Perm F} {S : Matrix F F ℂ}
    (hc : Function.Involutive c) (hS : S ∈ unitaryGroup F ℂ)
    (hcS : ∀ f g, S f g = S (c g) (c f)) (A : F → ℂ) :
    ∃ 𝒮 V, IsWeakScattering c S 𝒮 V ∧ decayAmplitudeOf V = A := by
  set θ : Equiv.Perm (Fin 2 ⊕ F) := Equiv.sumCongr (Equiv.swap 0 1) c with hθ
  have hθc : ∀ x, cptState c x = θ x := fun x => by cases x <;> rfl
  have hθ2 : θ ∘ θ = id := by
    funext x
    rcases x with i | f
    · fin_cases i <;> simp [hθ]
    · simp [hθ, hc f]
  set S₀ : Matrix (Fin 2 ⊕ F) (Fin 2 ⊕ F) ℂ := fromBlocks 1 0 0 S with hS₀
  have hS₀u : S₀ ∈ unitaryGroup (Fin 2 ⊕ F) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hS ⊢
    rw [hS₀, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [hS]
  have hS₀c : S₀ᵀ.submatrix θ θ = S₀ := by
    ext x y
    rcases x with i | f <;> rcases y with j | g
    · fin_cases i <;> fin_cases j <;> simp [hS₀, hθ]
    · simp [hS₀, hθ]
    · simp [hS₀, hθ]
    · simp [hS₀, hθ, hcS f g]
  set B : Matrix F (Fin 2) ℂ := of fun f i => if i = 0 then I * A f else 0 with hB
  set K : Matrix (Fin 2 ⊕ F) (Fin 2 ⊕ F) ℂ := fromBlocks 0 (-Bᴴ) B 0 with hK
  obtain ⟨hEu, hEd⟩ := exp_skew (K := K) (by
    rw [hK, fromBlocks_conjTranspose, fromBlocks_neg]
    simp)
  set E : ℝ → Matrix (Fin 2 ⊕ F) (Fin 2 ⊕ F) ℂ := fun ε => NormedSpace.exp (ε • K) with hE
  have hE0 : E 0 = 1 := by rw [hE]; simp
  have hT : ∀ ε, (E ε)ᵀ.submatrix θ θ ∈ unitaryGroup (Fin 2 ⊕ F) ℂ := fun ε => by
    have h : (E ε)ᴴ * E ε = 1 := mem_unitaryGroup_iff'.1 (hEu ε)
    have e : ((E ε)ᵀ)ᴴ = ((E ε)ᴴ)ᵀ := rfl
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
      e, ← transpose_mul, h, transpose_one, submatrix_one_equiv]
  refine ⟨fun ε => E ε * S₀ * (E ε)ᵀ.submatrix θ θ, K * S₀ + S₀ * Kᵀ.submatrix θ θ, ?_, ?_⟩
  · refine ⟨fun ε => mul_mem (mul_mem (hEu ε) hS₀u) (hT ε), ?_, fun x y => ?_, fun ε x y => ?_⟩
    · simp only [hE0, transpose_one, submatrix_one_equiv, Matrix.one_mul, Matrix.mul_one, hS₀]
    · simp only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_mul, submatrix_apply,
        transpose_apply]
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun z (_ : z ∈ Finset.univ) =>
        HasDerivAt.fun_sum (u := Finset.univ) fun w (_ : w ∈ Finset.univ) =>
          ((hEd x w).mul_const (S₀ w z)).mul (hEd (θ y) (θ z))
      refine h.congr_deriv ?_
      have h1 : ∀ x y, NormedSpace.exp ((0 : ℝ) • K) x y = (1 : Matrix _ _ ℂ) x y := fun x y =>
        congrFun (congrFun hE0 x) y
      simp only [h1, Finset.sum_add_distrib]
      simp [Matrix.one_apply, Finset.sum_ite_eq, θ.injective.eq_iff]
    · have h : ((E ε * S₀ * (E ε)ᵀ.submatrix θ θ)ᵀ).submatrix θ θ
          = E ε * S₀ * (E ε)ᵀ.submatrix θ θ := by
        rw [transpose_mul, transpose_mul, transpose_submatrix, transpose_transpose,
          ← submatrix_mul_equiv _ _ _ θ, ← submatrix_mul_equiv _ _ _ θ, hS₀c, submatrix_submatrix,
          hθ2, submatrix_id_id, Matrix.mul_assoc]
      rw [hθc, hθc]
      exact (congrFun (congrFun h x) y).symm
  · funext f
    simp [decayAmplitudeOf, hK, hS₀, hB, Matrix.mul_apply, hθ]
    rw [← mul_assoc, I_mul_I, neg_one_mul, neg_neg]

/-- **A decay that is forbidden for the antiparticle only** is compatible with unitarity and CPT:
there are two final states with the rates `1, 1` for the particle and `2, 0` for the antiparticle.
The example has the scattering matrix `(1, i; i, 1)/√2` and the amplitudes `A = (1, i)`. -/
theorem exists_isWeakScattering_forbidden :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℂ) (𝒮 : ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
      (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), IsWeakScattering 1 S 𝒮 V ∧
        (fun f => ‖decayAmplitudeOf V f‖ ^ 2) = ![1, 1] ∧
        (fun f => ‖conjDecayAmplitudeOf 1 V f‖ ^ 2) = ![2, 0] := by
  set a : ℂ := (((√2)⁻¹ : ℝ) : ℂ) with ha
  have ha2 : a * a = 1 / 2 := by
    rw [ha, ← ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  have ha' : conj a = a := conj_ofReal _
  set S : Matrix (Fin 2) (Fin 2) ℂ := !![a, a * I; a * I, a] with hSdef
  have hS : S ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hSdef, Matrix.mul_apply, Fin.sum_univ_two, ha'] <;>
      ring_nf <;> norm_num [sq, ha2]
  obtain ⟨𝒮, V, h, hA⟩ := exists_isWeakScattering (c := 1) (fun _ => rfl) hS
    (fun f g => by fin_cases f <;> fin_cases g <;> rfl) ![1, I]
  refine ⟨S, 𝒮, V, h, ?_, ?_⟩
  · funext f
    rw [hA]
    fin_cases f <;> simp
  · have e : star (conjDecayAmplitudeOf 1 V) = Sᴴ *ᵥ ![1, I] := by
      rw [← hA, h.amplitude_eq, mulVec_mulVec, ← star_eq_conjTranspose,
        mem_unitaryGroup_iff'.1 hS, one_mulVec]
    have h0 : Sᴴ *ᵥ ![1, I] = ![2 * a, 0] := by
      funext f
      fin_cases f <;> simp [hSdef, mulVec, dotProduct, Fin.sum_univ_two, ha', mul_assoc, two_mul]
    have hn : ‖a‖ ^ 2 = 1 / 2 := by
      rw [ha, norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two, one_div]
    funext f
    rw [← norm_star, ← Pi.star_apply, e, h0]
    fin_cases f
    · simp only [Fin.zero_eta, cons_val_zero, norm_mul, mul_pow, hn]
      norm_num
    · simp

end PhysicsMath.ParticlePhysics.CPViolatingDecays
