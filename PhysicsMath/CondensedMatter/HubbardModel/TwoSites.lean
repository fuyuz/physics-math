module

public import PhysicsMath.CondensedMatter.HubbardModel.OppositeSpins

/-!
# Two sites: the energies of two electrons

Two sites with the hopping amplitude `τ` and two electrons: the hydrogen molecule in the smallest
basis. The energies are `0`, `U` and `(U ± √(U² + 16τ²)) / 2`, and the lowest one is
`(U - √(U² + 16τ²)) / 2`.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main definitions
- `dimerHopping τ`: the hopping matrix of two sites
- `dimerEnergy τ U`: `(U - √(U² + 16τ²)) / 2`
- `dimerGround τ U`

## Main results
- `dimer_isLeastEnergy`: the lowest energy of two electrons
- `dimer_eigenvalue`: all energies of two electrons

## References
- J. Hubbard, *Electron correlations in narrow energy bands*, Proc. R. Soc. Lond. A **276**, 238
  (1963)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics

/-! ### Two sites -/

/-- Two sites with the hopping amplitude `τ`. -/
def dimerHopping (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, τ; τ, 0]

theorem isSymm_dimerHopping (τ : ℝ) : (dimerHopping τ).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The ground state energy `(U - √(U² + 16τ²)) / 2`. -/
noncomputable def dimerEnergy (τ U : ℝ) : ℝ := (U - √(U ^ 2 + 16 * τ ^ 2)) / 2

theorem dimerEnergy_quadratic (τ U : ℝ) :
    dimerEnergy τ U ^ 2 - U * dimerEnergy τ U - 4 * τ ^ 2 = 0 := by
  have h : √(U ^ 2 + 16 * τ ^ 2) ^ 2 = U ^ 2 + 16 * τ ^ 2 := Real.sq_sqrt (by positivity)
  rw [dimerEnergy]
  linear_combination h / 4

/-- The ground state energy is negative and below `U`. -/
theorem dimerEnergy_neg {τ : ℝ} (hτ : τ ≠ 0) (U : ℝ) :
    dimerEnergy τ U < 0 ∧ dimerEnergy τ U < U := by
  have h : |U| < √(U ^ 2 + 16 * τ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  unfold dimerEnergy
  constructor <;> linarith

theorem dimerEnergy_nonpos (τ U : ℝ) : dimerEnergy τ U ≤ 0 := by
  have h : U ≤ √(U ^ 2 + 16 * τ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  unfold dimerEnergy
  linarith

/-- The amplitudes of the ground state of hopping electrons; for `τ = 0` and `0 ≤ U` they
vanish. -/
noncomputable def dimerAmplitude (τ U : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(dimerEnergy τ U : ℂ), 2 * τ; 2 * τ, -(dimerEnergy τ U : ℂ)]

/-- The ground state of the two electrons for `τ ≠ 0`. -/
noncomputable def dimerGround (τ U : ℝ) : ModeSet 2 → ℂ := ofPairs (oneEach (dimerAmplitude τ U))

/-- The action on the amplitudes of one electron of each spin. -/
theorem hubbard_mulVec_dimer (τ U : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    hubbard (dimerHopping τ) U *ᵥ ofPairs (oneEach M)
      = ofPairs (oneEach
        !![-(τ * (M 1 0 + M 0 1)) + U * M 0 0, -(τ * (M 1 1 + M 0 0));
          -(τ * (M 0 0 + M 1 1)), -(τ * (M 0 1 + M 1 0)) + U * M 1 1]) := by
  rw [hubbard_mulVec_ofPairs (isSymm_dimerHopping τ),
    pairHamiltonian_oneEach (isSymm_dimerHopping τ)]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dimerHopping, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem hubbard_mulVec_dimerGround (τ U : ℝ) :
    hubbard (dimerHopping τ) U *ᵥ dimerGround τ U
      = (dimerEnergy τ U : ℂ) • dimerGround τ U := by
  have h : (dimerEnergy τ U : ℂ) ^ 2 - U * dimerEnergy τ U - 4 * τ ^ 2 = 0 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) (dimerEnergy_quadratic τ U)
    push_cast at this
    exact this
  rw [dimerGround, hubbard_mulVec_dimer, ← map_smul, ← oneEach_smul]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dimerAmplitude]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

/-- The ground state has two electrons. -/
theorem isSupported_dimerGround (τ U : ℝ) :
    IsSupported (fun S : ModeSet 2 => S.card = 2) (dimerGround τ U) := by
  intro S hS
  dsimp only at hS
  rw [card_eq_card_spinSet] at hS
  rw [dimerGround, ofPairs_apply, oneEach]
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  rw [sum_eq_zero, mul_zero]
  refine fun i _ => sum_eq_zero fun j _ => ?_
  rw [single_apply_of_ne, smul_zero]
  rintro ⟨h1, h2⟩
  exact hS (by rw [← h1, ← h2, card_singleton, card_singleton])

/-- The states of two electrons: one of each spin, or two of the same spin. -/
theorem exists_eq_of_card_two {ψ : ModeSet 2 → ℂ}
    (h : IsSupported (fun S : ModeSet 2 => S.card = 2) ψ) :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ),
      ψ = ofPairs (oneEach M + a • Matrix.single univ ∅ 1 + b • Matrix.single ∅ univ 1) := by
  obtain ⟨W, rfl⟩ := ofPairs_surjective ψ
  refine ⟨Matrix.of fun i j => W {i} {j}, W univ ∅, W ∅ univ, congrArg _ ?_⟩
  have h0 : ∀ α β : Finset (Fin 2), α.card + β.card ≠ 2 → W α β = 0 := by
    intro α β hc
    have h1 := h (pairSet α β) (by
      dsimp only
      rw [card_eq_card_spinSet, spinSet_pairSet_zero, spinSet_pairSet_one]
      exact hc)
    rw [ofPairs_pairSet] at h1
    exact (mul_eq_zero.1 h1).resolve_left (exchangeSign_ne_zero α β)
  have hsets : ∀ α : Finset (Fin 2), α = ∅ ∨ α = {0} ∨ α = {1} ∨ α = univ := by decide
  have hne : ({0} : Finset (Fin 2)) ≠ {1} ∧ ({0} : Finset (Fin 2)) ≠ univ
      ∧ ({1} : Finset (Fin 2)) ≠ univ ∧ (univ : Finset (Fin 2)) ≠ ∅ := by decide
  obtain ⟨h01, h0u, h1u, hu⟩ := hne
  ext α β
  simp only [oneEach, Fin.sum_univ_two, of_apply, Matrix.add_apply, Matrix.smul_apply,
    single_apply, smul_eq_mul]
  rcases hsets α with rfl | rfl | rfl | rfl <;> rcases hsets β with rfl | rfl | rfl | rfl <;>
    simp [h01, h01.symm, h0u, h0u.symm, h1u, h1u.symm, hu, hu.symm,
      (singleton_nonempty _).ne_empty.symm,
      (singleton_nonempty _).ne_empty] <;>
    exact h0 _ _ (by decide)

/-- Two electrons of the same spin have no energy. -/
theorem hubbard_mulVec_same_spin (τ U : ℝ) :
    hubbard (dimerHopping τ) U *ᵥ ofPairs (Matrix.single univ ∅ 1) = 0
      ∧ hubbard (dimerHopping τ) U *ᵥ ofPairs (Matrix.single ∅ univ 1) = 0 := by
  have hK : spinlessKinetic (dimerHopping τ) *ᵥ Pi.single univ 1 = 0
      ∧ spinlessKinetic (dimerHopping τ) *ᵥ Pi.single ∅ 1 = 0 := by
    have hc : ∀ y : Fin 2, annihilate y *ᵥ Pi.single ∅ 1 = 0 := fun y => by
      rw [annihilate_mulVec_single, ite_eq_right (notMem_empty _)]
    constructor
    swap
    · simp only [spinlessKinetic, dGamma, sum_mulVec, smul_mulVec, ← mulVec_mulVec, hc,
        mulVec_zero, smul_zero, sum_const_zero]
    have hoff : ∀ x y : Fin 2, x ≠ y →
        (annihilate x)ᴴ *ᵥ (annihilate y *ᵥ Pi.single univ 1) = 0 := by
      intro x y hxy
      rw [annihilate_mulVec_single, ite_eq_left (mem_univ y), mulVec_smul,
        conjTranspose_annihilate_mulVec_single,
        ite_eq_left (mem_erase.2 ⟨hxy, mem_univ _⟩), smul_zero]
    rw [spinlessKinetic, dGamma]
    simp only [sum_mulVec, smul_mulVec, ← mulVec_mulVec]
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    rcases eq_or_ne x y with rfl | hxy
    · have h0 : dimerHopping τ x x = 0 := by fin_cases x <;> rfl
      rw [Matrix.neg_apply, map_apply, h0, Complex.ofReal_zero, neg_zero, zero_smul]
    · rw [hoff x y hxy, smul_zero]
  have hn : ∀ x : Fin 2, spinlessDensity x *ᵥ Pi.single ∅ 1 = 0 := fun x => by
    funext S
    rw [spinlessDensity, mulVec_diagonal, Pi.single_apply, Pi.zero_apply]
    split_ifs with h1 h2
    · exact absurd (h2 ▸ h1) (notMem_empty _)
    all_goals simp
  have hT := transpose_spinlessKinetic (isSymm_dimerHopping τ)
  constructor <;> rw [hubbard_mulVec_ofPairs (isSymm_dimerHopping τ)] <;>
    refine (congrArg _ ?_).trans (map_zero ofPairs) <;>
    rw [pairHamiltonian, single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul,
      ← mulVec_transpose, hT]
  · rw [hK.1, hK.2, zero_vecMulVec, vecMulVec_zero, zero_add, zero_add, sum_eq_zero, smul_zero]
    intro x _
    rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, spinlessDensity, diagonal_transpose,
      ← spinlessDensity, hn, vecMulVec_zero]
  · rw [hK.1, hK.2, zero_vecMulVec, vecMulVec_zero, zero_add, zero_add, sum_eq_zero, smul_zero]
    intro x _
    rw [mul_vecMulVec, vecMulVec_mul, hn, zero_vecMulVec]

/-- A state of two electrons of the same spin is a state of two electrons. -/
theorem isSupported_same_spin :
    IsSupported (fun S : ModeSet 2 => S.card = 2) (ofPairs (Matrix.single univ ∅ 1)) := by
  intro S hS
  dsimp only at hS
  rw [card_eq_card_spinSet] at hS
  rw [ofPairs_apply, single_apply_of_ne, mul_zero]
  rintro ⟨h1, h2⟩
  exact hS (by rw [← h1, ← h2, card_univ, Fintype.card_fin, card_empty])

/-- The amplitude of a state of two electrons at one up and one down electron. -/
theorem dimerState_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) (i j : Fin 2) :
    (oneEach M + a • Matrix.single univ ∅ 1 + b • Matrix.single ∅ univ 1 : PairState 2) {i} {j}
      = M i j := by
  have h : ∀ i : Fin 2, (univ : Finset (Fin 2)) ≠ {i} ∧ (∅ : Finset (Fin 2)) ≠ {i} := by decide
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, oneEach_apply,
    single_apply_of_row_ne (h i).1, single_apply_of_row_ne (h i).2, smul_zero, smul_zero,
    add_zero, add_zero]

/-- On a state of two electrons only the amplitudes of one electron of each spin move. -/
theorem hubbard_mulVec_dimerState (τ U : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) :
    hubbard (dimerHopping τ) U
        *ᵥ ofPairs (oneEach M + a • Matrix.single univ ∅ 1 + b • Matrix.single ∅ univ 1)
      = ofPairs (oneEach
        !![-(τ * (M 1 0 + M 0 1)) + U * M 0 0, -(τ * (M 1 1 + M 0 0));
          -(τ * (M 0 0 + M 1 1)), -(τ * (M 0 1 + M 1 0)) + U * M 1 1]) := by
  simp only [map_add, map_smul, mulVec_add, mulVec_smul, (hubbard_mulVec_same_spin τ U).1,
    (hubbard_mulVec_same_spin τ U).2, smul_zero, add_zero, hubbard_mulVec_dimer]

/-- The scalar product of two states with one electron of each spin. -/
theorem star_oneEach_dotProduct (M M' : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) :
    star (ofPairs (oneEach M + a • Matrix.single univ ∅ 1 + b • Matrix.single ∅ univ 1))
        ⬝ᵥ ofPairs (oneEach M')
      = ∑ i, ∑ j, star (M i j) * M' i j := by
  have h : ∀ (W : PairState 2) (i j : Fin 2),
      (Wᴴ * Matrix.single {i} {j} 1).trace = star (W {i} {j}) := by
    intro W i j
    rw [trace_mul_single, conjTranspose_apply]
    simp
  rw [star_ofPairs_dotProduct, oneEach.eq_def M']
  simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, h, smul_eq_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm, dimerState_apply]

/-- The energy of a state of two electrons. -/
theorem dimer_form (τ U : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) :
    let ψ := ofPairs (oneEach M + a • Matrix.single univ ∅ 1 + b • Matrix.single ∅ univ 1)
    quadForm (hubbard (dimerHopping τ) U) ψ
        = U * (Complex.normSq (M 0 0) + Complex.normSq (M 1 1))
          - 2 * τ * (star (M 0 0 + M 1 1) * (M 0 1 + M 1 0)).re
      ∧ Complex.normSq (M 0 0) + Complex.normSq (M 0 1) + Complex.normSq (M 1 0)
          + Complex.normSq (M 1 1) ≤ sqNorm ψ := by
  intro ψ
  constructor
  · rw [quadForm, hubbard_mulVec_dimerState, star_oneEach_dotProduct]
    simp only [Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, Complex.star_def, map_add, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
    ring
  · rw [sqNorm]
    have hsame : ψ = ofPairs (oneEach M)
        + ofPairs (a • Matrix.single univ ∅ 1 + b • Matrix.single ∅ univ 1) := by
      simp only [ψ, map_add, add_assoc]
    have horth : star (ofPairs (a • Matrix.single univ ∅ 1 + b • Matrix.single ∅ univ 1))
        ⬝ᵥ ofPairs (oneEach M) = 0 := by
      have h := star_oneEach_dotProduct 0 M a b
      rw [oneEach_zero, zero_add] at h
      simpa using h
    have horth' : star (ofPairs (oneEach M))
        ⬝ᵥ ofPairs (a • Matrix.single univ ∅ 1 + b • Matrix.single ∅ univ 1) = 0 := by
      rw [← star_eq_zero, star_dotProduct, star_star]
      exact horth
    have hM : star (ofPairs (oneEach M)) ⬝ᵥ ofPairs (oneEach M)
        = ∑ i, ∑ j, star (M i j) * M i j := by
      simpa using star_oneEach_dotProduct M M 0 0
    rw [hsame, star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth, horth', add_zero,
      zero_add, hM, Complex.add_re]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) (sqNorm_nonneg _)
    simp only [Fin.sum_univ_two, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.add_re, Complex.ofReal_re]
    ring

/-- `E₀ ‖ψ‖² ≤ ⟨ψ, H ψ⟩` for the amplitudes of one electron of each spin. -/
theorem dimer_inequality {τ U E : ℝ} (hE : E ^ 2 - U * E - 4 * τ ^ 2 = 0) (h0 : E < 0)
    (a b c d : ℂ) :
    E * (Complex.normSq a + Complex.normSq b + Complex.normSq c + Complex.normSq d)
      ≤ U * (Complex.normSq a + Complex.normSq d) - 2 * τ * (star (a + d) * (b + c)).re := by
  have key : ∀ x y : ℝ, ∀ s p : ℝ, s = x → p = y →
      0 ≤ (U - E) / 2 * s ^ 2 - 2 * τ * (s * p) - E / 2 * p ^ 2 := by
    rintro x y s p - -
    have h : (-E) * ((U - E) / 2 * s ^ 2 - 2 * τ * (s * p) - E / 2 * p ^ 2)
        = (2 * τ * s + E * p) ^ 2 / 2 := by
      linear_combination (s ^ 2 / 2) * hE
    have h1 : 0 ≤ (-E) * ((U - E) / 2 * s ^ 2 - 2 * τ * (s * p) - E / 2 * p ^ 2) := by
      rw [h]
      positivity
    exact nonneg_of_mul_nonneg_right h1 (neg_pos.2 h0)
  have h1 := key _ _ (a.re + d.re) (b.re + c.re) rfl rfl
  have h2 := key _ _ (a.im + d.im) (b.im + c.im) rfl rfl
  have hUE : 0 ≤ U - E := by
    have : (-E) * (U - E) = 4 * τ ^ 2 := by linear_combination hE
    exact nonneg_of_mul_nonneg_right (this ▸ by positivity) (neg_pos.2 h0)
  have h3 := mul_nonneg hUE (add_nonneg (sq_nonneg (a.re - d.re)) (sq_nonneg (a.im - d.im)))
  have h4 := mul_nonneg (neg_nonneg.2 h0.le)
    (add_nonneg (sq_nonneg (b.re - c.re)) (sq_nonneg (b.im - c.im)))
  simp only [Complex.normSq_apply, Complex.star_def, map_add, Complex.mul_re, Complex.add_re,
    Complex.add_im, Complex.conj_re, Complex.conj_im]
  linarith

/-- **The ground state energy of two electrons on two sites** is `(U - √(U² + 16τ²)) / 2`. -/
theorem dimer_isLeastEnergy (τ U : ℝ) :
    IsLeastEnergy (hubbard (dimerHopping τ) U) (fun S => S.card = 2) (dimerEnergy τ U) where
  exists_eigenvector := by
    by_cases hA : dimerGround τ U = 0
    · -- then nothing hops and `0 ≤ U`: two electrons of the same spin have the lowest energy
      have h1 : oneEach (dimerAmplitude τ U) = 0 := ofPairs_injective (hA.trans (map_zero _).symm)
      have h01 := congrFun (congrFun h1 {0}) {1}
      have h00 := congrFun (congrFun h1 {0}) {0}
      rw [oneEach_apply] at h01 h00
      have hτ : τ = 0 := by simpa [dimerAmplitude] using h01
      have hE : dimerEnergy τ U = 0 := by simpa [dimerAmplitude] using h00
      refine ⟨ofPairs (Matrix.single univ ∅ 1), fun h => ?_, isSupported_same_spin, ?_⟩
      · have h2 := congrFun (congrFun (ofPairs_injective (h.trans (map_zero _).symm)) univ) ∅
        simp at h2
      · rw [(hubbard_mulVec_same_spin τ U).1, hE, Complex.ofReal_zero, zero_smul]
    · exact ⟨dimerGround τ U, hA, isSupported_dimerGround τ U, hubbard_mulVec_dimerGround τ U⟩
  le_quadForm ψ hψ := by
    obtain ⟨M, a, b, rfl⟩ := exists_eq_of_card_two hψ
    obtain ⟨h1, h2⟩ := dimer_form τ U M a b
    have hψ' := sqNorm_nonneg (ofPairs (oneEach M + a • Matrix.single univ ∅ 1
      + b • Matrix.single ∅ univ 1))
    rw [h1]
    rcases (dimerEnergy_nonpos τ U).lt_or_eq with h0 | h0
    · refine le_trans (mul_le_mul_of_nonpos_left h2 h0.le) ?_
      exact dimer_inequality (dimerEnergy_quadratic τ U) h0 _ _ _ _
    have hτ : τ = 0 := by
      have h := dimerEnergy_quadratic τ U
      rw [h0] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h / 4)
    have hU : 0 ≤ U := by
      by_contra hU
      rw [dimerEnergy, hτ, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs,
        abs_of_neg (not_le.1 hU)] at h0
      exact hU (by linarith)
    rw [h0, hτ, zero_mul, mul_zero, zero_mul, sub_zero]
    exact mul_nonneg hU (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

/-- **All energies of two electrons** are `0`, `U` and the two roots of `E² - U E = 4τ²`. -/
theorem dimer_eigenvalue (τ U E : ℝ) {ψ : ModeSet 2 → ℂ} (h0 : ψ ≠ 0)
    (hψ : IsSupported (fun S : ModeSet 2 => S.card = 2) ψ)
    (h : hubbard (dimerHopping τ) U *ᵥ ψ = (E : ℂ) • ψ) :
    E = 0 ∨ E = U ∨ E ^ 2 - U * E - 4 * τ ^ 2 = 0 := by
  rcases eq_or_ne E 0 with hE | hE
  · exact Or.inl hE
  rcases eq_or_ne E U with hEU | hEU
  · exact Or.inr (Or.inl hEU)
  refine Or.inr (Or.inr ?_)
  obtain ⟨M, a, b, rfl⟩ := exists_eq_of_card_two hψ
  have hE' : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hE
  have hEU' : (E : ℂ) - U ≠ 0 := sub_ne_zero.2 fun e => hEU (Complex.ofReal_injective e)
  have h' := h
  rw [hubbard_mulVec_dimerState, ← map_smul] at h'
  have hent : ∀ i j : Fin 2, (!![-(τ * (M 1 0 + M 0 1)) + U * M 0 0, -(τ * (M 1 1 + M 0 0));
      -(τ * (M 0 0 + M 1 1)), -(τ * (M 0 1 + M 1 0)) + U * M 1 1] : Matrix _ _ ℂ) i j
      = E * M i j := by
    intro i j
    have := congrFun (congrFun (ofPairs_injective h') {i}) {j}
    rwa [oneEach_apply, Matrix.smul_apply, dimerState_apply, smul_eq_mul] at this
  have h00 := hent 0 0
  have h01 := hent 0 1
  have h10 := hent 1 0
  have h11 := hent 1 1
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    at h00 h01 h10 h11
  have had : M 1 1 = M 0 0 := by
    have : ((E : ℂ) - U) * (M 1 1 - M 0 0) = 0 := by linear_combination h00 - h11
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hEU')
  have hbc : M 1 0 = M 0 1 := by
    have : (E : ℂ) * (M 1 0 - M 0 1) = 0 := by linear_combination h01 - h10
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hE')
  rw [hbc] at h00
  rw [had] at h01
  have hprod : ((E : ℂ) ^ 2 - U * E - 4 * τ ^ 2) * M 0 0 = 0 := by
    linear_combination (-(E : ℂ)) * h00 + (2 * τ) * h01
  rcases mul_eq_zero.1 hprod with hq | hq
  · have := congrArg Complex.re hq
    simpa [← Complex.ofReal_pow] using this
  -- otherwise the amplitudes of one electron of each spin vanish
  have hb : M 0 1 = 0 := by
    have : (E : ℂ) * M 0 1 = 0 := by
      rw [hq] at h01
      linear_combination -h01
    exact (mul_eq_zero.1 this).resolve_left hE'
  have hM : M = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq, hb, had, hbc]
  have h0E : (E : ℂ) • ofPairs (oneEach M + a • Matrix.single univ ∅ 1
      + b • Matrix.single ∅ univ 1) = 0 := by
    rw [← h, hubbard_mulVec_dimerState, hM]
    simp [oneEach, Fin.sum_univ_two]
  exact absurd ((smul_eq_zero.1 h0E).resolve_left hE') h0

end PhysicsMath.CondensedMatter.HubbardModel
