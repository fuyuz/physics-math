module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.RCLike.Lemmas
public import PhysicsMath.QuantumMechanics.Computation.Register

/-!
# The quantum Fourier transform

The unitary operator `F |k⟩ = N^(-1/2) ∑ y, e^(2πiky/N) |y⟩` on `ℂᴺ`, with the basis states
labelled by `ZMod N`. It is `√N` times the inverse discrete Fourier transform of Mathlib. For
`N = 2ⁿ` the image of a basis state is a product of `n` states of one qubit, which is why few gates
suffice to apply it.

## Physical assumptions
None: the transform is one of the unitary operators that quantum mechanics allows.

## Main definitions
- `registerFourier N`

## Main results
- `registerFourier_apply_eq_invDFT`: relation with Mathlib's `ZMod.invDFT`
- `registerFourier_symm_apply`: the inverse transform
- `registerFourier_single_prod`: for `N = 2ⁿ` the image of `|k⟩` is the product of the states
  `(|0⟩ + e^(2πik2ʲ/N) |1⟩)/√2` of the qubits `j`

## Not covered
The decomposition into elementary gates and their number.

## References
- P. W. Shor, *Polynomial-Time Algorithms for Prime Factorization and Discrete Logarithms on a
  Quantum Computer*, SIAM J. Comput. 26, 1484 (1997), doi 10.1137/S0097539795293172
- R. Cleve, A. Ekert, C. Macchiavello, M. Mosca, *Quantum algorithms revisited*, Proc. R. Soc.
  Lond. A 454, 339 (1998), doi 10.1098/rspa.1998.0164
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ZMod
open Real

namespace PhysicsMath.QuantumMechanics.Computation

open Foundations Mathematics

variable (N : ℕ) [NeZero N]

/-- The image `N^(-1/2) ∑ y, e^(2πiky/N) |y⟩` of the basis state `k`. -/
noncomputable def fourierVec (k : ZMod N) : EuclideanSpace ℂ (ZMod N) :=
  WithLp.toLp 2 fun y => ((√N)⁻¹ : ℝ) * ZMod.stdAddChar (k * y)

/-- `(1/√N)² = 1/N`. -/
theorem inv_sqrt_natCast_mul_self (N : ℕ) :
    (((√N)⁻¹ : ℝ) : ℂ) * (((√N)⁻¹ : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

/-- The vectors `F |k⟩` are orthonormal. -/
theorem orthonormal_fourierVec : Orthonormal ℂ (fourierVec N) := by
  rw [orthonormal_iff_ite]
  intro k k'
  have h : ∀ y : ZMod N,
      conj ((((√N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (k * y))
        * ((((√N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (k' * y))
      = (N : ℂ)⁻¹ * ZMod.stdAddChar (y * (k' - k)) := fun y => by
    rw [map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, mul_mul_mul_comm,
      inv_sqrt_natCast_mul_self, ← AddChar.map_add_eq_mul]
    ring_nf
  rw [fourierVec, fourierVec, inner_toLp_toLp]
  rw [Finset.sum_congr rfl fun y _ => h y, ← Finset.mul_sum,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  by_cases hk : k = k'
  · simp [hk, hN]
  · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hk)), ite_eq_right hk, Nat.cast_zero, mul_zero]

/-- **The quantum Fourier transform** on `ℂᴺ`. -/
noncomputable def registerFourier : EuclideanSpace ℂ (ZMod N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod N) :=
  unitaryOfOrthonormal (fourierVec N) (orthonormal_fourierVec N)

/-- `F |k⟩ = N^(-1/2) ∑ y, e^(2πiky/N) |y⟩`. -/
theorem registerFourier_single (k : ZMod N) :
    registerFourier N (EuclideanSpace.single k 1) = fourierVec N k :=
  unitaryOfOrthonormal_single _ _

/-- The components of `F ψ`. -/
theorem registerFourier_apply (ψ : EuclideanSpace ℂ (ZMod N)) (y : ZMod N) :
    registerFourier N ψ y = ∑ k, ψ k * ((((√N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (k * y)) := by
  rw [registerFourier, unitaryOfOrthonormal_apply_apply]
  rfl

/-- The inverse transform. -/
theorem registerFourier_symm_apply (ψ : EuclideanSpace ℂ (ZMod N)) (y : ZMod N) :
    (registerFourier N).symm ψ y
      = (((√N)⁻¹ : ℝ) : ℂ) * ∑ k, ZMod.stdAddChar (-(y * k)) * ψ k := by
  rw [registerFourier, unitaryOfOrthonormal_symm_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fourierVec, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]
  ring

/-- `F` is `√N` times the inverse discrete Fourier transform of Mathlib. -/
theorem registerFourier_apply_eq_invDFT (ψ : EuclideanSpace ℂ (ZMod N)) (y : ZMod N) :
    registerFourier N ψ y = ((√N : ℝ) : ℂ) * 𝓕⁻ (ψ : ZMod N → ℂ) y := by
  have hs : ((√N : ℝ) : ℂ) * (N : ℂ)⁻¹ = (((√N)⁻¹ : ℝ) : ℂ) := by
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have h : √N * (N : ℝ)⁻¹ = (√N)⁻¹ := by
      rw [← div_eq_mul_inv, Real.sqrt_div_self]
    rw [← h, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [registerFourier_apply, ZMod.invDFT_apply, smul_eq_mul, ← mul_assoc, hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul]
  ring

/-! ### The product form for `N = 2ⁿ` -/

/-- The state `(|0⟩ + e^(2πik2ʲ/2ⁿ) |1⟩)/√2` of the qubit number `j`. -/
noncomputable def fourierQubit (n : ℕ) (k : ZMod (2 ^ n)) (j : Fin n) :
    State (EuclideanSpace ℂ (Fin 2)) :=
  ⟨WithLp.toLp 2 fun b => (((√2)⁻¹ : ℝ) : ℂ)
      * ZMod.stdAddChar (k * ((b.val * 2 ^ j.val : ℕ) : ZMod (2 ^ n))), by
    have h : ∀ x : ZMod (2 ^ n), ‖ZMod.stdAddChar x‖ = 1 := fun x => by
      rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    have hsq : ‖(WithLp.toLp 2 fun b : Fin 2 => (((√2)⁻¹ : ℝ) : ℂ)
        * ZMod.stdAddChar (k * ((b.val * 2 ^ j.val : ℕ) : ZMod (2 ^ n))))‖ ^ 2 = 1 := by
      simp only [EuclideanSpace.norm_sq_eq, norm_mul, h, Complex.norm_real, Real.norm_eq_abs,
        mul_one, sq_abs, inv_pow, Real.sq_sqrt two_pos.le, Fin.sum_univ_two]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq⟩

/-- The phase of a qubit state. -/
theorem fourierQubit_apply (n : ℕ) (k : ZMod (2 ^ n)) (j : Fin n) (b : Fin 2) :
    (fourierQubit n k j).vec b = (((√2)⁻¹ : ℝ) : ℂ)
      * Complex.exp (2 * π * Complex.I * (k.val * (b.val * 2 ^ j.val) : ℕ) / (2 ^ n : ℕ)) := by
  have h := ZMod.stdAddChar_coe (N := 2 ^ n) ((k.val * (b.val * 2 ^ j.val) : ℕ) : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val] at h
  change (((√2)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar _ = _
  rw [h]

/-- **The image of a basis state is a product state**: in terms of the binary digits `b j` of
`y = ∑ j, b j 2ʲ`, the component of `F |k⟩` is the product of the components of the qubit
states. -/
theorem registerFourier_single_prod (n : ℕ) (k : ZMod (2 ^ n)) (b : Fin n → Fin 2) :
    registerFourier (2 ^ n) (EuclideanSpace.single k 1)
        ((finFunctionFinEquiv b : ℕ) : ZMod (2 ^ n))
      = ∏ j, (fourierQubit n k j).vec (b j) := by
  have hs : (((√(2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) = ∏ _j : Fin n, (((√2)⁻¹ : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_fin, ← Complex.ofReal_pow, inv_pow]
    congr 2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt two_pos.le]
  have hsum : k * ((finFunctionFinEquiv b : ℕ) : ZMod (2 ^ n))
      = ∑ j, k * (((b j).val * 2 ^ j.val : ℕ) : ZMod (2 ^ n)) := by
    rw [finFunctionFinEquiv_apply, Nat.cast_sum, Finset.mul_sum]
  have hprod : ∀ f : Fin n → ZMod (2 ^ n),
      ZMod.stdAddChar (∑ j, f j) = ∏ j, ZMod.stdAddChar (f j) := fun f =>
    map_prod (ZMod.stdAddChar (N := 2 ^ n)).toMonoidHom (fun j => Multiplicative.ofAdd (f j))
      Finset.univ
  rw [registerFourier_single]
  change (((√(2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar _ = _
  rw [hs, hsum, hprod, ← Finset.prod_mul_distrib]
  rfl

end PhysicsMath.QuantumMechanics.Computation
