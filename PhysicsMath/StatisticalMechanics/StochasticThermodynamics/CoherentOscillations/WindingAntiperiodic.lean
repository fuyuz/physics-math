module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.Winding

/-!
# The winding number and the second set of zeros

Let `D` be the discriminant of a ring, `P` and `Q` the products of the rates forward and backward.
The winding number of a mode with the exponent `λ` follows from the zeros `-ν j` of
`D(x) - 2 √(PQ)`, `∑ arg (λ + ν j) = 2π |W|` (`Winding.lean`). Here the same is proved for the zeros
`-μ j` of `D(x) + 2 √(PQ)`. Both are the ends of a family of Hermitian matrices with a phase
`e^{iφ}` on one bond, `det (x + H φ) = D(x) - 2 cos φ √(PQ)`, for which the sum of the arguments
does not change.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates.

## Main results
- `SingleCycle.sum_arg_add_mu`: **`∑ arg (λ + μ j) = 2π |W|`**
- `SingleCycle.prod_one_add_div_mu`: `∏ (1 + λ / μ j) = 1`
-/

@[expose] public section

open Complex Finset Set
open scoped ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- The entry on the bond `i` with the phase `z` on the bond from `N - 1` to `0`. -/
private noncomputable def phaseBond (z : ℂ) (i : ZMod N) : ℂ :=
  (if i = -1 then z else 1) * √(S.a i * S.b i)

private theorem prod_phaseBond (z : ℂ) :
    ∏ i, S.phaseBond z i = z * √((∏ i, S.a i) * ∏ i, S.b i) := by
  unfold phaseBond
  rw [prod_mul_distrib, prod_ite_eq' Finset.univ (-1) fun _ => z, ite_eq_left (Finset.mem_univ _),
    ← ofReal_prod, S.prod_sqrt]

private theorem det_phase {z : ℂ} (hz : z * conj z = 1) (x : ℂ) :
    (cyclicTridiagonal (fun i => x + (S.a i + S.b (i - 1))) (fun i => -S.phaseBond z i)
      fun i => -S.phaseBond (conj z) i).det
      = Polynomial.aeval x S.discriminant
        - (z + conj z) * √((∏ i, S.a i) * ∏ i, S.b i) := by
  rw [S.det_eq_discriminant (fun i => ?_), prod_phaseBond, prod_phaseBond]
  · ring
  · have h1 : (√(S.a i * S.b i) : ℂ) * √(S.a i * S.b i) = S.a i * S.b i := by
      rw [← ofReal_mul, Real.mul_self_sqrt (mul_pos (S.a_pos i) (S.b_pos i)).le, ofReal_mul]
    unfold phaseBond
    split_ifs
    · linear_combination (√(S.a i * S.b i) : ℂ) * √(S.a i * S.b i) * hz + h1
    · linear_combination h1

/-- `∏ (λ + μ j) = ∏ μ j` for the exponent of a mode. -/
theorem prod_add_mu_eq (h : IsRelaxationMode S.rates lam v) :
    ∏ j, (lam + S.mu j) = ∏ j, (S.mu j : ℂ) := by
  have h1 := S.prod_add_nu_eq h
  have h2 := S.discriminant_sub_eq_prod lam
  have h3 := S.discriminant_sub_eq_prod 0
  have h4 := S.discriminant_add_eq_prod lam
  have h5 := S.discriminant_add_eq_prod 0
  simp only [zero_add] at h3 h5
  rw [← h4, ← h5]
  linear_combination h2 - h3 + h1

/-- `∏ (1 + λ / μ j) = 1` for the exponent of a mode. -/
theorem prod_one_add_div_mu (h : IsRelaxationMode S.rates lam v) :
    ∏ j, (1 + ((S.mu j)⁻¹ : ℝ) * lam) = 1 := by
  have h0 : ∀ j, (S.mu j : ℂ) ≠ 0 := fun j => ofReal_ne_zero.2 (S.mu_pos j).ne'
  have h1 : ∀ j, 1 + ((S.mu j)⁻¹ : ℝ) * lam = (lam + S.mu j) / S.mu j := fun j => by
    have := h0 j
    push_cast
    field_simp
    ring
  rw [prod_congr rfl fun j _ => h1 j, prod_div_distrib, S.prod_add_mu_eq h,
    div_self (prod_ne_zero_iff.2 fun j _ => h0 j)]

/-- **The winding number of a mode follows from the numbers `μ j`**: `∑ arg (λ + μ j) = 2π |W|`. -/
theorem sum_arg_add_mu (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im) :
    ∑ j, arg (lam + S.mu j) = 2 * Real.pi * |windingNumber v| := by
  rw [← S.sum_arg_add_nu h him]
  set R := √((∏ i, S.a i) * ∏ i, S.b i) with hR
  have hA := S.affinity_ne_zero h him.ne'
  set z : ℝ → ℂ := fun τ => exp ((Real.pi * τ : ℝ) * I) with hz
  have hz1 : ∀ τ, z τ * conj (z τ) = 1 := fun τ => by
    rw [mul_conj, normSq_eq_norm_sq, hz, norm_exp_ofReal_mul_I, one_pow, ofReal_one]
  set M : ℝ → ℝ → Matrix (ZMod N) (ZMod N) ℂ := fun τ s => cyclicTridiagonal
    (fun i => (1 - s : ℝ) * (lam + (S.a i + S.b (i - 1))) + s * I)
    (fun i => -((1 - s : ℝ) * S.phaseBond (z τ) i))
    fun i => -((1 - s : ℝ) * S.phaseBond (conj (z τ)) i) with hM
  have e1 : ∀ τ s, M τ s = Matrix.scalar (ZMod N) (s * I) + ((1 - s : ℝ) : ℂ) •
      cyclicTridiagonal (fun i => lam + (S.a i + S.b (i - 1))) (fun i => -S.phaseBond (z τ) i)
        fun i => -S.phaseBond (conj (z τ)) i := fun τ s => by
    ext i j
    simp only [hM]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      cyclicTridiagonal_apply, cyclicTridiagonal_apply]
    by_cases h : j = i
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h.symm, smul_eq_mul, add_comm]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (Ne.symm h), zero_add]
      split_ifs <;> simp
  have hdet : ∀ τ x, (Matrix.scalar (ZMod N) x + cyclicTridiagonal
      (fun i => lam + (S.a i + S.b (i - 1))) (fun i => -S.phaseBond (z τ) i)
        fun i => -S.phaseBond (conj (z τ)) i).det
      = Polynomial.aeval (x + lam) S.discriminant - (z τ + conj (z τ)) * R := fun τ x => by
    rw [hR, ← S.det_phase (hz1 τ)]
    congr 1
    ext i j
    rw [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply, cyclicTridiagonal_apply,
      cyclicTridiagonal_apply]
    by_cases h1 : j = i
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1.symm]
      ring
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (Ne.symm h1), zero_add]
  have hz0 : z 0 + conj (z 0) = 2 := by
    rw [hz]
    norm_num
  have hz2 : z 1 + conj (z 1) = -2 := by
    rw [hz]
    norm_num
  symm
  refine sum_arg_eq_of_homotopy (G := fun τ s => (M τ s).det)
    (fun j => by rwa [add_im, ofReal_im, add_zero]) (fun j => by rwa [add_im, ofReal_im, add_zero])
    ?_ ?_ ?_ ?_ ?_ ?_
  · refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [hM, cyclicTridiagonal_apply, phaseBond, hz]
    split_ifs <;> fun_prop
  · intro τ _ s hs
    refine det_ne_zero_of_im_pos (fun i j hij => ?_) fun i => ?_
    · simp only [hM]
      rw [cyclicTridiagonal_swap S.three_le, cyclicTridiagonal_apply, cyclicTridiagonal_apply,
        ite_eq_right (Ne.symm hij), ite_eq_right (Ne.symm hij)]
      unfold phaseBond
      split_ifs <;> simp
    · simp only [hM]
      rw [cyclicTridiagonal_self]
      refine im_segment_pos ?_ hs
      rw [← ofReal_add, add_im, ofReal_im, add_zero]
      exact him
  · intro s _
    have h1 : ∀ x : ℂ, (Matrix.scalar (ZMod N) x + cyclicTridiagonal
        (fun i => lam + (S.a i + S.b (i - 1))) (fun i => -S.phaseBond (z 0) i)
          fun i => -S.phaseBond (conj (z 0)) i).det = ∏ j, (x + (lam + S.nu j)) := fun x => by
      rw [hdet, hz0, S.discriminant_sub_eq_prod]
      exact prod_congr rfl fun j _ => add_assoc _ _ _
    simp only [e1]
    rw [det_scalar_add_smul h1]
    exact prod_congr rfl fun j _ => add_comm _ _
  · intro s _
    have h1 : ∀ x : ℂ, (Matrix.scalar (ZMod N) x + cyclicTridiagonal
        (fun i => lam + (S.a i + S.b (i - 1))) (fun i => -S.phaseBond (z 1) i)
          fun i => -S.phaseBond (conj (z 1)) i).det = ∏ j, (x + (lam + S.mu j)) := fun x => by
      rw [hdet, hz2, neg_mul, sub_neg_eq_add, S.discriminant_add_eq_prod]
      exact prod_congr rfl fun j _ => add_assoc _ _ _
    simp only [e1]
    rw [det_scalar_add_smul h1]
    exact prod_congr rfl fun j _ => add_comm _ _
  · intro τ _
    refine ⟨(∏ j, S.mu j) - 2 * (1 + Real.cos (Real.pi * τ)) * R, ?_, ?_⟩
    · have h1 := prod_pos fun j (_ : j ∈ Finset.univ) => S.nu_pos hA j
      have h2 : ∏ j, S.mu j = ∏ j, S.nu j + 4 * R := by
        have h3 := S.discriminant_sub_eq_prod 0
        have h4 := S.discriminant_add_eq_prod 0
        simp only [zero_add] at h3 h4
        have h5 : ((∏ j, S.mu j : ℝ) : ℂ) = ((∏ j, S.nu j + 4 * R : ℝ) : ℂ) := by
          push_cast
          linear_combination h3 - h4
        exact_mod_cast h5
      have h3 := mul_nonneg (sub_nonneg.2 (Real.cos_le_one (Real.pi * τ)))
        (Real.sqrt_nonneg ((∏ i, S.a i) * ∏ i, S.b i))
      rw [h2]
      linarith
    · have h1 := hdet τ 0
      have h2 := S.discriminant_add_eq_prod lam
      have h3 := S.prod_add_mu_eq h
      have h4 : z τ + conj (z τ) = ((2 * Real.cos (Real.pi * τ) : ℝ) : ℂ) := by
        rw [add_conj, hz, exp_ofReal_mul_I_re]
      rw [zero_add, h4] at h1
      simp only [e1, ofReal_zero, zero_mul, sub_zero, ofReal_one, one_smul]
      rw [h1]
      push_cast
      linear_combination h2 + h3
  · intro τ _
    simp only [e1, sub_self, ofReal_zero, zero_smul]

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
