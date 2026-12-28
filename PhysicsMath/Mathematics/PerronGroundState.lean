module

public import PhysicsMath.Mathematics.PerronFrobenius
public import PhysicsMath.Mathematics.PosSemidefMatrix

/-!
# The lowest eigenvalue of an irreducible symmetric matrix with nonpositive off-diagonal entries

If `M` is real and symmetric and `-M` is an irreducible Metzler matrix, then the smallest
eigenvalue of `M` has a positive eigenvector and, also over the complex numbers, no other
eigenvectors.

## Main results
- `exists_pos_eigenvector_smallest`

## References
- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed. (1981), Ch. 2
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.Mathematics

open PerronFrobenius

variable {ι : Type*} [Fintype ι]

/-- An eigenvector of an irreducible Metzler matrix for the eigenvalue of a positive eigenvector
is a multiple of it. -/
private theorem eq_smul_of_pos_eigenvector [Nonempty ι] {T : Matrix ι ι ℝ}
    (hT : IsIrreducibleMetzler T) {r : ℝ} {v x : ι → ℝ} (hv : ∀ i, 0 < v i) (h : T *ᵥ v = r • v)
    (hx : T *ᵥ x = r • x) : ∃ c : ℝ, x = c • v := by
  obtain ⟨i₀, -, hmin⟩ := exists_min_image univ (fun i => x i / v i) univ_nonempty
  refine ⟨x i₀ / v i₀, ?_⟩
  set w := x - (x i₀ / v i₀) • v with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    have := (le_div_iff₀ (hv i)).1 (hmin i (mem_univ i))
    rw [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hTw : T *ᵥ w = r • w := by
    rw [hw, mulVec_sub, mulVec_smul, h, hx, smul_sub, smul_comm]
  have hi₀ : w i₀ = 0 := by
    rw [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hv i₀).ne', sub_self]
  -- a zero of `w` spreads along the positive entries of `T`
  have hstep : ∀ a b, a ≠ b ∧ 0 < T a b → w a = 0 → w b = 0 := by
    intro a b hab ha
    have hsum : ∑ j, T a j * w j = 0 := by
      have := congrFun hTw a
      rwa [Pi.smul_apply, ha, smul_zero] at this
    have hnn : ∀ j ∈ univ, 0 ≤ T a j * w j := fun j _ => by
      rcases eq_or_ne a j with rfl | hj
      · rw [ha, mul_zero]
      · exact mul_nonneg (hT.offDiag_nonneg a j hj) (hw0 j)
    exact (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hnn).1 hsum b (mem_univ b))).resolve_left
      hab.2.ne'
  have hall : ∀ j, w j = 0 := fun j => by
    induction hT.connected i₀ j with
    | refl => exact hi₀
    | tail _ hab ih => exact hstep _ _ hab ih
  funext j
  exact sub_eq_zero.1 (hall j)

/-- **The ground state of a matrix with nonpositive off-diagonal entries**: the smallest
eigenvalue of an irreducible such matrix has a positive eigenvector and no other ones. -/
theorem exists_pos_eigenvector_smallest [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hT : IsIrreducibleMetzler (-M)) :
    ∃ (E : ℝ) (v : ι → ℝ), (∀ i, 0 < v i) ∧ M *ᵥ v = E • v
      ∧ (M.map Complex.ofReal - (E : ℂ) • 1).PosSemidef
      ∧ ∀ z : ι → ℂ, M.map Complex.ofReal *ᵥ z = (E : ℂ) • z →
        ∃ c : ℂ, z = c • fun i => (v i : ℂ) := by
  obtain ⟨v, hv, h⟩ := exists_pos_eigenvector hT
  set r := perronRoot (-M) with hr
  have hMv : M *ᵥ v = (-r) • v := by
    rw [neg_smul, ← h, neg_mulVec, neg_neg]
  refine ⟨-r, v, hv, hMv, ?_, fun z hz => ?_⟩
  · have hH : (M.map Complex.ofReal - ((-r : ℝ) : ℂ) • 1).IsHermitian := by
      refine IsHermitian.sub (IsHermitian.ext fun i j => ?_)
        (isHermitian_one.smul (Complex.conj_ofReal _))
      rw [map_apply, map_apply, Complex.star_def, Complex.conj_ofReal, hM.apply i j]
    refine posSemidef_of_forall_eigenvalue_nonneg hH fun μ z hz0 hz => ?_
    have h' : ∀ i, ∑ j, (((-M) i j : ℝ) : ℂ) * z j = ((r - μ : ℝ) : ℂ) * z i := by
      intro i
      have := congrFun hz i
      rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, sub_eq_iff_eq_add] at this
      simp only [mulVec, dotProduct, map_apply] at this
      simp only [Matrix.neg_apply, Complex.ofReal_neg, neg_mul, sum_neg_distrib, this]
      push_cast
      ring
    have := re_le_perronRoot hT hz0 h'
    rw [Complex.ofReal_re, ← hr] at this
    linarith
  · have hreal : ∀ p : ℂ → ℝ, (∀ (a : ℝ) (b : ℂ), p (a * b) = a * p b) →
        (∀ (s : Finset ι) (f : ι → ℂ), p (∑ i ∈ s, f i) = ∑ i ∈ s, p (f i)) →
        ∃ c : ℝ, (fun i => p (z i)) = c • v := by
      intro p hmul hsum
      refine eq_smul_of_pos_eigenvector hT hv h ?_
      funext i
      have := congrArg p (congrFun hz i)
      rw [Pi.smul_apply, smul_eq_mul, hmul] at this
      simp only [mulVec, dotProduct, map_apply, hsum, hmul] at this
      simp only [mulVec, dotProduct, Matrix.neg_apply, neg_mul, sum_neg_distrib, this,
        neg_neg, Pi.smul_apply, smul_eq_mul]
    obtain ⟨a, ha⟩ := hreal Complex.re (fun a b => Complex.re_ofReal_mul a b)
      fun s f => Complex.re_sum s f
    obtain ⟨b, hb⟩ := hreal Complex.im (fun a b => Complex.im_ofReal_mul a b)
      fun s f => Complex.im_sum s f
    refine ⟨a + b * Complex.I, funext fun i => ?_⟩
    have ha' := congrFun ha i
    have hb' := congrFun hb i
    rw [Pi.smul_apply, smul_eq_mul] at ha' hb' ⊢
    apply Complex.ext
    · simp [ha']
    · simp [hb']

end PhysicsMath.Mathematics
