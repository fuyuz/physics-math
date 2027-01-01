module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import PhysicsMath.Mathematics.CyclicTridiagonal
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.Modes
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.Ring

/-!
# The ring as a spectral problem

Let `L` be the matrix of the master equation of a single cycle, `P = ∏ a i` and `Q = ∏ b i`. A
factor `z` for every turn around the ring (a counting field) changes one bond: `a` becomes `z a`
and `b` becomes `b / z`. All these matrices have one polynomial `D` in common, as in the theory of
periodic Schrödinger operators: `det (x - L_z) = D(x) - z P - Q / z`. At `z = ±√(Q/P)` the matrix is
similar to a symmetric one, and `D(x) ∓ 2 √(PQ)` has only real zeros. So the exponents of the
relaxation modes are determined by positive numbers `ν j`: `∏ (1 + λ/ν j) = 1`.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates.

## Main definitions
- `SingleCycle.generator`, `SingleCycle.twisted`, `SingleCycle.discriminant`
- `SingleCycle.symmetrized`, `SingleCycle.nu`, `SingleCycle.mu`

## Main results
- `SingleCycle.generator_mulVec`: the matrix acts as the master equation
- `SingleCycle.det_sub_twisted`: **`det (x - L_z) = D(x) - z P - Q / z`**
- `SingleCycle.discriminant_sub_eq_prod`: **`D(x) - 2 √(PQ) = ∏ (x + ν j)`**, and the same with
  `D(x) + 2 √(PQ)` and `μ j` in `SingleCycle.discriminant_add_eq_prod`
- `SingleCycle.nu_pos`, `SingleCycle.mu_pos`, `SingleCycle.prod_nu`, `SingleCycle.prod_mu`
- `SingleCycle.exists_mode_iff`: **`λ` is the exponent of a mode exactly if
  `∏ (λ + ν j) = ∏ ν j`**
- `SingleCycle.exists_isSlowestMode`: every ring has a slowest mode

## References
- A. Kolchinsky, N. Ohga, S. Ito, *Cycle affinity and winding localize eigenvalues of Markov
  generators*, arXiv:2605.15884 (2026)
-/

@[expose] public section

open Complex Finset Polynomial
open scoped ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} (S : SingleCycle N)

/-- The matrix of the master equation: `b i` at `(i, i + 1)`, `a i` at `(i + 1, i)`, and the exit
rates on the diagonal. -/
def generator : Matrix (ZMod N) (ZMod N) ℝ :=
  cyclicTridiagonal (fun i => -(S.a i + S.b (i - 1))) S.b S.a

/-- The matrix with the factor `z` for every turn around the ring in the positive direction. The
factor sits on the bond from `N - 1` to `0`. -/
noncomputable def twisted (z : ℂ) : Matrix (ZMod N) (ZMod N) ℂ :=
  cyclicTridiagonal (fun i => ((-(S.a i + S.b (i - 1)) : ℝ) : ℂ))
    (fun i => if i = -1 then S.b i / z else S.b i) fun i => if i = -1 then z * S.a i else S.a i

/-- `x - M` for a cyclic tridiagonal matrix `M`. -/
theorem scalar_sub_cyclicTridiagonal [NeZero N] {R : Type*} [CommRing R] (x : R)
    (d α β : ZMod N → R) : Matrix.scalar (ZMod N) x - cyclicTridiagonal d α β
      = cyclicTridiagonal (fun i => x - d i) (fun i => -α i) fun i => -β i := by
  ext i j
  rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, cyclicTridiagonal_apply,
    cyclicTridiagonal_apply]
  by_cases h : j = i
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (Ne.symm h)]
    split_ifs <;> simp

variable [NeZero N]

/-- **The matrix acts as the master equation.** -/
theorem generator_mulVec (p : ZMod N → ℝ) (i : ZMod N) :
    S.generator.mulVec p i = masterRHS S.rates p i := by
  have h := cyclicTridiagonal_mulVec S.three_le (fun i => -(S.a i + S.b (i - 1))) S.b S.a (i - 1) p
  rw [sub_add_cancel] at h
  rw [generator, h, S.masterRHS_rates]
  ring

/-- The polynomial `D`, the **discriminant** of the ring: `D(x) = det (x - L) + P + Q`. -/
noncomputable def discriminant : ℝ[X] :=
  S.generator.charpoly + C (∏ i, S.a i + ∏ i, S.b i)

theorem natDegree_discriminant : S.discriminant.natDegree = N := by
  rw [discriminant, natDegree_add_C, Matrix.charpoly_natDegree_eq_dim, ZMod.card]

/-- The discriminant is monic of degree `N`. -/
theorem monic_discriminant : S.discriminant.Monic := by
  refine S.generator.charpoly_monic.add_of_left ?_
  refine degree_C_le.trans_lt ?_
  rw [← natDegree_pos_iff_degree_pos, Matrix.charpoly_natDegree_eq_dim, ZMod.card]
  exact Nat.pos_of_neZero N

/-- The determinant of `x - M` for every matrix `M` that has the diagonal of `L` and the same
products of the two entries of a bond. -/
theorem det_eq_discriminant {α β : ZMod N → ℂ} (h : ∀ i, α i * β i = S.a i * S.b i) (x : ℂ) :
    (cyclicTridiagonal (fun i => x + (S.a i + S.b (i - 1))) (fun i => -α i) fun i => -β i).det
      = aeval x S.discriminant - ∏ i, α i - ∏ i, β i := by
  have h1 : aeval x S.generator.charpoly = (cyclicTridiagonal
      (fun i => x + (S.a i + S.b (i - 1))) (fun i => -(S.b i : ℂ)) fun i => -(S.a i : ℂ)).det := by
    have h2 : S.generator.map ofRealHom = cyclicTridiagonal
        (fun i => ((-(S.a i + S.b (i - 1)) : ℝ) : ℂ)) (fun i => (S.b i : ℂ))
        fun i => (S.a i : ℂ) := by
      ext i j
      rw [generator, Matrix.map_apply, cyclicTridiagonal_apply, cyclicTridiagonal_apply]
      split_ifs <;> simp
    have h3 : aeval x S.generator.charpoly = (S.generator.map ofRealHom).charpoly.eval x := by
      rw [Matrix.charpoly_map, eval_map]
      rfl
    rw [h3, Matrix.eval_charpoly, h2, scalar_sub_cyclicTridiagonal]
    congr 2
    funext i
    push_cast
    ring
  have h4 := det_cyclicTridiagonal_sub S.three_le
    (d := fun i => x + (S.a i + S.b (i - 1))) (α := fun i => -α i) (β := fun i => -β i)
    (α' := fun i => -(S.b i : ℂ)) (β' := fun i => -(S.a i : ℂ)) fun i => by
      rw [neg_mul_neg, neg_mul_neg, h, mul_comm]
  rw [← h1] at h4
  simp only [mul_add, neg_one_pow_mul_prod_neg S.three_le] at h4
  rw [discriminant, map_add, aeval_C]
  simp only [coe_algebraMap, ofReal_add, ofReal_prod]
  linear_combination h4

private theorem prod_ite (f : ZMod N → ℂ) (c : ℂ) :
    ∏ i, (if i = -1 then c * f i else f i) = c * ∏ i, f i := by
  have h : ∀ i, (if i = -1 then c * f i else f i) = (if i = -1 then c else 1) * f i := fun i => by
    split_ifs
    · rfl
    · rw [one_mul]
  rw [prod_congr rfl fun i _ => h i, prod_mul_distrib, prod_ite_eq' univ (-1) fun _ => c,
    ite_eq_left (mem_univ _)]

/-- **All twisted matrices have one polynomial in common**: `det (x - L_z) = D(x) - z P - Q/z`. -/
theorem det_sub_twisted {z : ℂ} (hz : z ≠ 0) (x : ℂ) :
    (Matrix.scalar (ZMod N) x - S.twisted z).det
      = aeval x S.discriminant - z * (∏ i, S.a i : ℝ) - (∏ i, S.b i : ℝ) / z := by
  have h := S.det_eq_discriminant (α := fun i => if i = -1 then S.b i / z else S.b i)
    (β := fun i => if i = -1 then z * S.a i else S.a i) (fun i => by
      split_ifs
      · field_simp
      · ring) x
  have h1 : ∀ i, (if i = -1 then (S.b i : ℂ) / z else S.b i)
      = if i = -1 then z⁻¹ * S.b i else S.b i := fun i => by
    rw [div_eq_inv_mul]
  rw [prod_congr rfl fun i _ => h1 i, prod_ite (fun i => (S.b i : ℂ)),
    prod_ite (fun i => (S.a i : ℂ))] at h
  rw [twisted, scalar_sub_cyclicTridiagonal]
  have h2 : ∀ i, x - ((-(S.a i + S.b (i - 1)) : ℝ) : ℂ) = x + (S.a i + S.b (i - 1)) := fun i => by
    push_cast
    ring
  simp only [h2]
  rw [h, ofReal_prod, ofReal_prod]
  ring

/-- The symmetric matrix with the exit rates on the diagonal and `-s i √(a i b i)` on the bond
`i`. -/
noncomputable def symmetrized (s : ZMod N → ℝ) : Matrix (ZMod N) (ZMod N) ℂ :=
  cyclicTridiagonal (fun i => ((S.a i + S.b (i - 1) : ℝ) : ℂ))
    (fun i => -((s i * √(S.a i * S.b i) : ℝ) : ℂ)) fun i => -((s i * √(S.a i * S.b i) : ℝ) : ℂ)

omit [NeZero N] in
theorem isHermitian_symmetrized (s : ZMod N → ℝ) : (S.symmetrized s).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, symmetrized, cyclicTridiagonal_swap S.three_le,
    cyclicTridiagonal_apply]
  split_ifs <;> simp

theorem prod_sqrt : ∏ i, √(S.a i * S.b i) = √((∏ i, S.a i) * ∏ i, S.b i) := by
  rw [← prod_mul_distrib, Real.sqrt_prod _ fun i _ => (mul_pos (S.a_pos i) (S.b_pos i)).le]

/-- `det (x + H) = D(x) - 2 (∏ s) √(PQ)` for the symmetric matrix `H` with the signs `s`, and it is
the product of `x + η` over the eigenvalues `η` of `H`. -/
theorem prod_add_eigenvalues {s : ZMod N → ℝ} (hs : ∀ i, s i ^ 2 = 1) (x : ℂ) :
    ∏ j, (x + (S.isHermitian_symmetrized s).eigenvalues j)
      = aeval x S.discriminant
        - 2 * ((∏ i, s i) * √((∏ i, S.a i) * ∏ i, S.b i) : ℝ) := by
  have h1 := S.det_eq_discriminant (α := fun i => ((s i * √(S.a i * S.b i) : ℝ) : ℂ))
    (β := fun i => ((s i * √(S.a i * S.b i) : ℝ) : ℂ)) (fun i => by
      rw [← ofReal_mul, ← ofReal_mul]
      congr 1
      have h2 := Real.mul_self_sqrt (mul_pos (S.a_pos i) (S.b_pos i)).le
      linear_combination s i ^ 2 * h2 + S.a i * S.b i * hs i) x
  have h3 : cyclicTridiagonal (fun i => x + (S.a i + S.b (i - 1)))
      (fun i => -((s i * √(S.a i * S.b i) : ℝ) : ℂ)) (fun i => -((s i * √(S.a i * S.b i) : ℝ) : ℂ))
      = -(Matrix.scalar (ZMod N) (-x) - S.symmetrized s) := by
    rw [symmetrized, scalar_sub_cyclicTridiagonal]
    ext i j
    rw [Matrix.neg_apply, cyclicTridiagonal_apply, cyclicTridiagonal_apply]
    split_ifs
    · push_cast
      ring
    · rw [neg_neg]
    · rw [neg_neg]
    · rw [neg_zero]
  have h4 : ∏ i, s i * √(S.a i * S.b i) = (∏ i, s i) * √((∏ i, S.a i) * ∏ i, S.b i) := by
    rw [prod_mul_distrib, S.prod_sqrt]
  rw [h3, Matrix.det_neg, ← Matrix.eval_charpoly, (S.isHermitian_symmetrized s).charpoly_eq,
    eval_prod, ← card_univ, ← prod_const, ← prod_mul_distrib, ← ofReal_prod, h4] at h1
  rw [two_mul, ← sub_sub, ← h1]
  refine prod_congr rfl fun j _ => ?_
  simp only [eval_sub, eval_X, eval_C, RCLike.ofReal_eq_complex_ofReal]
  ring

/-- The symmetric matrix belongs to the quadratic form `∑ |√(a i) x i - s i √(b i) x (i+1)|²`, so
its eigenvalues are nonnegative. -/
theorem eigenvalues_symmetrized_nonneg {s : ZMod N → ℝ} (hs : ∀ i, s i ^ 2 = 1) (j : ZMod N) :
    0 ≤ (S.isHermitian_symmetrized s).eigenvalues j := by
  set η := (S.isHermitian_symmetrized s).eigenvalues j with hη
  have hdet : (Matrix.scalar (ZMod N) (η : ℂ) - S.symmetrized s).det = 0 := by
    rw [← Matrix.eval_charpoly, (S.isHermitian_symmetrized s).charpoly_eq, eval_prod]
    refine prod_eq_zero (mem_univ j) ?_
    simp only [eval_sub, eval_X, eval_C, RCLike.ofReal_eq_complex_ofReal, ← hη, sub_self]
  obtain ⟨x, hx, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h1 : ∀ i, η * normSq (x (i + 1))
      = S.a (i + 1) * normSq (x (i + 1)) + S.b i * normSq (x (i + 1))
        - s i * √(S.a i * S.b i) * (conj (x (i + 1)) * x i).re
        - s (i + 1) * √(S.a (i + 1) * S.b (i + 1)) * (conj (x (i + 1)) * x (i + 1 + 1)).re :=
    fun i => by
      have h2 := congrFun hMx (i + 1)
      rw [symmetrized, scalar_sub_cyclicTridiagonal, cyclicTridiagonal_mulVec S.three_le,
        add_sub_cancel_right, Pi.zero_apply, neg_neg, neg_neg] at h2
      have h3 := congrArg re h2
      have h4 := congrArg im h2
      simp only [← ofReal_sub, add_re, add_im, re_ofReal_mul, im_ofReal_mul, zero_re,
        zero_im] at h3 h4
      simp only [mul_re, conj_re, conj_im, normSq_apply]
      linear_combination (x (i + 1)).re * h3 + (x (i + 1)).im * h4
  have h5 : ∀ i, normSq ((√(S.a i) : ℝ) * x i - (s i * √(S.b i) : ℝ) * x (i + 1))
      = S.a i * normSq (x i) + S.b i * normSq (x (i + 1))
        - s i * √(S.a i * S.b i) * (conj (x (i + 1)) * x i).re
        - s i * √(S.a i * S.b i) * (conj (x i) * x (i + 1)).re := fun i => by
    have ha := Real.mul_self_sqrt (S.a_pos i).le
    have hb := Real.mul_self_sqrt (S.b_pos i).le
    rw [Real.sqrt_mul (S.a_pos i).le]
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_zero, conj_re, conj_im]
    linear_combination ((x i).re ^ 2 + (x i).im ^ 2) * ha
      + s i ^ 2 * ((x (i + 1)).re ^ 2 + (x (i + 1)).im ^ 2) * hb
      + S.b i * ((x (i + 1)).re ^ 2 + (x (i + 1)).im ^ 2) * hs i
  have h6 : η * ∑ i, normSq (x i)
      = ∑ i, normSq ((√(S.a i) : ℝ) * x i - (s i * √(S.b i) : ℝ) * x (i + 1)) := by
    rw [sum_congr rfl fun i _ => h5 i, ← sum_cyclic_succ, mul_sum, sum_congr rfl fun i _ => h1 i]
    simp only [sum_sub_distrib, sum_add_distrib]
    rw [sum_cyclic_succ fun i => S.a i * normSq (x i), sum_cyclic_succ fun i =>
      s i * √(S.a i * S.b i) * (conj (x i) * x (i + 1)).re]
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
  have h7 : 0 < ∑ i, normSq (x i) := sum_pos' (fun i _ => normSq_nonneg _)
    ⟨k, mem_univ k, normSq_pos.2 hk⟩
  refine nonneg_of_mul_nonneg_left ?_ h7
  rw [h6]
  exact sum_nonneg fun i _ => normSq_nonneg _

/-- The matrix of the master equation has a stationary vector, so its determinant vanishes. -/
theorem det_generator : S.generator.det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨S.stationary, fun h => ?_, funext fun i => ?_⟩
  · exact (S.stationary_pos 0).ne' (congrFun h 0)
  · rw [S.generator_mulVec]
    exact S.isStationaryDistribution_stationary i

/-- `D(0) = P + Q`. -/
theorem aeval_zero_discriminant :
    aeval (0 : ℂ) S.discriminant = ((∏ i, S.a i + ∏ i, S.b i : ℝ) : ℂ) := by
  have h : S.generator.charpoly.eval 0 = 0 := by
    rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, S.det_generator, mul_zero]
  have h1 : aeval (0 : ℂ) S.generator.charpoly = ((S.generator.charpoly.eval 0 : ℝ) : ℂ) := by
    rw [← ofReal_zero, ← coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  rw [discriminant, map_add, h1, h, ofReal_zero, zero_add, aeval_C, coe_algebraMap]

/-- The zeros `-ν j` of `D(x) - 2 √(PQ)`. -/
noncomputable def nu : ZMod N → ℝ := (S.isHermitian_symmetrized fun _ => 1).eigenvalues

/-- The zeros `-μ j` of `D(x) + 2 √(PQ)`. -/
noncomputable def mu : ZMod N → ℝ :=
  (S.isHermitian_symmetrized fun i => if i = -1 then -1 else 1).eigenvalues

/-- **`D(x) - 2 √(PQ)` has only real zeros.** -/
theorem discriminant_sub_eq_prod (x : ℂ) :
    aeval x S.discriminant - 2 * (√((∏ i, S.a i) * ∏ i, S.b i) : ℝ) = ∏ j, (x + S.nu j) := by
  rw [nu, S.prod_add_eigenvalues (fun _ => one_pow 2), prod_const_one, one_mul]

/-- **`D(x) + 2 √(PQ)` has only real zeros.** -/
theorem discriminant_add_eq_prod (x : ℂ) :
    aeval x S.discriminant + 2 * (√((∏ i, S.a i) * ∏ i, S.b i) : ℝ) = ∏ j, (x + S.mu j) := by
  rw [mu, S.prod_add_eigenvalues (fun i => by split_ifs <;> norm_num),
    prod_ite_eq' univ (-1) fun _ => (-1 : ℝ), ite_eq_left (mem_univ _)]
  push_cast
  ring

/-- The same with the matrix on the left: `det (x + H) = ∏ (x + ν j)`. -/
theorem det_add_eq_prod_nu (x : ℂ) :
    (cyclicTridiagonal (fun i => x + (S.a i + S.b (i - 1))) (fun i => -(√(S.a i * S.b i) : ℂ))
      fun i => -(√(S.a i * S.b i) : ℂ)).det = ∏ j, (x + S.nu j) := by
  rw [S.det_eq_discriminant (fun i => ?_), ← S.discriminant_sub_eq_prod, ← ofReal_prod,
    S.prod_sqrt]
  · ring
  · rw [← ofReal_mul, Real.mul_self_sqrt (mul_pos (S.a_pos i) (S.b_pos i)).le, ofReal_mul]

/-- `∏ ν j = (√P - √Q)²`. -/
theorem prod_nu : ∏ j, S.nu j = (√(∏ i, S.a i) - √(∏ i, S.b i)) ^ 2 := by
  have hP := (prod_pos fun i (_ : i ∈ univ) => S.a_pos i).le
  have hQ := (prod_pos fun i (_ : i ∈ univ) => S.b_pos i).le
  have h := S.discriminant_sub_eq_prod 0
  simp only [zero_add, S.aeval_zero_discriminant] at h
  have h1 : ∏ i, S.a i + ∏ i, S.b i - 2 * √((∏ i, S.a i) * ∏ i, S.b i) = ∏ j, S.nu j := by
    exact_mod_cast h
  rw [← h1, Real.sqrt_mul hP, sub_sq, Real.sq_sqrt hP, Real.sq_sqrt hQ]
  ring

/-- `∏ μ j = (√P + √Q)²`. -/
theorem prod_mu : ∏ j, S.mu j = (√(∏ i, S.a i) + √(∏ i, S.b i)) ^ 2 := by
  have hP := (prod_pos fun i (_ : i ∈ univ) => S.a_pos i).le
  have hQ := (prod_pos fun i (_ : i ∈ univ) => S.b_pos i).le
  have h := S.discriminant_add_eq_prod 0
  simp only [zero_add, S.aeval_zero_discriminant] at h
  have h1 : ∏ i, S.a i + ∏ i, S.b i + 2 * √((∏ i, S.a i) * ∏ i, S.b i) = ∏ j, S.mu j := by
    exact_mod_cast h
  rw [← h1, Real.sqrt_mul hP, add_sq, Real.sq_sqrt hP, Real.sq_sqrt hQ]
  ring

/-- The numbers `ν j` are positive if there is a driving force. -/
theorem nu_pos (hA : S.affinity ≠ 0) (j : ZMod N) : 0 < S.nu j := by
  refine lt_of_le_of_ne (S.eigenvalues_symmetrized_nonneg (fun _ => one_pow 2) j) fun h => hA ?_
  have h1 := S.prod_nu
  have hP := prod_pos fun i (_ : i ∈ univ) => S.a_pos i
  have hQ := prod_pos fun i (_ : i ∈ univ) => S.b_pos i
  rw [prod_eq_zero (mem_univ j) h.symm] at h1
  have h2 := (Real.sqrt_inj hP.le hQ.le).1
    (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1.symm))
  rw [S.affinity_eq_log, h2, div_self hQ.ne', Real.log_one]

/-- The numbers `μ j` are positive. -/
theorem mu_pos (j : ZMod N) : 0 < S.mu j := by
  refine lt_of_le_of_ne (S.eigenvalues_symmetrized_nonneg
    (fun i => by split_ifs <;> norm_num) j) fun h => ?_
  have h1 := S.prod_mu
  have hP := Real.sqrt_pos.2 (prod_pos fun i (_ : i ∈ univ) => S.a_pos i)
  have hQ := Real.sqrt_pos.2 (prod_pos fun i (_ : i ∈ univ) => S.b_pos i)
  rw [prod_eq_zero (mem_univ j) h.symm] at h1
  exact (pow_pos (add_pos hP hQ) 2).ne h1

/-- The modes are the eigenvectors of the matrix of the master equation. -/
theorem isRelaxationMode_iff {lam : ℂ} {v : ZMod N → ℂ} : IsRelaxationMode S.rates lam v ↔
    v ≠ 0 ∧ (Matrix.scalar (ZMod N) lam - S.generator.map ofRealHom).mulVec v = 0 := by
  have h : ∀ i, (Matrix.scalar (ZMod N) lam - S.generator.map ofRealHom).mulVec v i
      = lam * v i - (masterRHS S.rates (fun k => (v k).re) i
        + masterRHS S.rates (fun k => (v k).im) i * I) := fun i => by
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      ← S.generator_mulVec, ← S.generator_mulVec]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ofRealHom_eq_coe]
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← re_add_im (v j)]
    ring
  constructor
  · refine fun hm => ⟨hm.ne_zero, funext fun i => ?_⟩
    rw [h, hm.masterRHS_re, hm.masterRHS_im, re_add_im, sub_self, Pi.zero_apply]
  · rintro ⟨h0, h1⟩
    have h2 : ∀ i, lam * v i = masterRHS S.rates (fun k => (v k).re) i
        + masterRHS S.rates (fun k => (v k).im) i * I := fun i =>
      sub_eq_zero.1 ((h i).symm.trans (congrFun h1 i))
    refine ⟨h0, fun i => ?_, fun i => ?_⟩
    · rw [h2]
      simp
    · rw [h2]
      simp

/-- The exponents of the modes are the solutions of `D(λ) = D(0)`, or `∏ (λ + ν j) = ∏ ν j`. -/
theorem exists_mode_iff {lam : ℂ} :
    (∃ v, IsRelaxationMode S.rates lam v) ↔ ∏ j, (lam + S.nu j) = ∏ j, (S.nu j : ℂ) := by
  have h1 : (∃ v, IsRelaxationMode S.rates lam v)
      ↔ (Matrix.scalar (ZMod N) lam - S.generator.map ofRealHom).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact exists_congr fun v => S.isRelaxationMode_iff
  have h2 : (Matrix.scalar (ZMod N) lam - S.generator.map ofRealHom).det
      = aeval lam S.generator.charpoly := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map, eval_map]
    rfl
  have h3 := S.discriminant_sub_eq_prod lam
  have h4 := S.discriminant_sub_eq_prod 0
  simp only [zero_add, S.aeval_zero_discriminant] at h4
  rw [discriminant, map_add, aeval_C, coe_algebraMap] at h3
  rw [h1, h2, ← h3, ← h4]
  constructor
  · intro h
    rw [h, zero_add]
  · intro h
    linear_combination h

theorem prod_add_nu_eq {lam : ℂ} {v : ZMod N → ℂ} (h : IsRelaxationMode S.rates lam v) :
    ∏ j, (lam + S.nu j) = ∏ j, (S.nu j : ℂ) := S.exists_mode_iff.1 ⟨v, h⟩

/-- **Every ring has a slowest mode.** The sum of the exponents is minus the sum of all rates, so
there is an exponent that does not vanish. -/
theorem exists_isSlowestMode : ∃ lam v, IsSlowestMode S.rates lam v := by
  set M := S.generator.map ofRealHom with hM
  have hroot : ∀ lam : ℂ, lam ∈ M.charpoly.roots ↔ ∃ v, IsRelaxationMode S.rates lam v :=
    fun lam => by
      rw [mem_roots (Matrix.charpoly_monic M).ne_zero, IsRoot, Matrix.eval_charpoly,
        ← Matrix.exists_mulVec_eq_zero_iff]
      exact exists_congr fun v => S.isRelaxationMode_iff.symm
  have htr : M.trace = ((-∑ i, (S.a i + S.b (i - 1)) : ℝ) : ℂ) := by
    rw [← sum_neg_distrib, ofReal_sum]
    exact sum_congr rfl fun i _ => by simp [hM, generator, cyclicTridiagonal_apply]
  obtain ⟨mu, hmu, hmu0⟩ : ∃ mu ∈ M.charpoly.roots, mu ≠ 0 := by
    by_contra! h
    have h1 := Matrix.trace_eq_sum_roots_charpoly M
    rw [Multiset.sum_eq_zero h, htr, ofReal_eq_zero, neg_eq_zero] at h1
    exact (sum_pos (fun i _ => add_pos (S.a_pos i) (S.b_pos _)) univ_nonempty).ne' h1
  obtain ⟨lam, hlam, hmax⟩ := (M.charpoly.roots.toFinset.filter (· ≠ 0)).exists_max_image re
    ⟨mu, mem_filter.2 ⟨Multiset.mem_toFinset.2 hmu, hmu0⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hlam
  obtain ⟨v, hv⟩ := (hroot lam).1 (Multiset.mem_toFinset.1 h1)
  exact ⟨lam, v, hv, h2, fun x y hx hy =>
    hmax x (mem_filter.2 ⟨Multiset.mem_toFinset.2 ((hroot x).2 ⟨y, hy⟩), hx⟩)⟩

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
