module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PhysicsMath.CondensedMatter.FlatBandPairs.TwoBody

/-!
# A pair in a flat band moves unless the states of the band are only shifted phases

The pair of `TwoBody.lean` for a time-reversal invariant band: the momenta form a finite abelian
group `K` with `N` elements, `P(k)` is the projection on the spin-up band, `conj P(-k)` the one on
the spin-down band, and a pair of total momentum `q` has the energies `-U h(q)` with

`h α β (q) = (1/N) ∑ₖ P α β (k+q) · conj (P α β k)`.

Suppose that all orbitals are equally filled, `(1/N) ∑ₖ P α α k = ν`. Then for every vector `v`

`ν |v|² - ⟨v, h(q) v⟩ = (1/2N) ∑ₖ ∑_{α β} |v α · P α β k - v β · P α β (k+q)|²`.

Hence `h(q) ≤ ν`, and the uniform vector reaches `ν` at `q = 0`: the pair at rest is bound by
`U ν`, linearly in the attraction, and has the lowest energy of all pairs. The energy `-U ν` is
reached at the momentum `q` exactly if some `v ≠ 0` satisfies `v β P α β (k+q) = v α P α β k`; if
the orbitals are linked by the band, this says `P α β (k+q) = e^{i(θ α - θ β)} P α β k`, as for
electrons that sit on single atoms.

## Physical assumptions
Those of `TwoBody.lean`; time-reversal symmetry of the bands; equal filling of the orbitals.

## Main definitions
- `pairAt P q`: the matrix `h(q)`
- `IsLinked P`: every orbital is connected to every other one by nonvanishing elements of `P`

## Main results
- `filling_sub_quadForm_pairMatrix`: the identity above
- `isLeastEnergy_pair_zero`: **the binding energy of the pair at rest is `U ν`**
- `neg_filling_le_pairEnergy`: no momentum has a lower energy
- `isLeastEnergy_pair_iff`: when the momentum `q` costs nothing
- `exists_ne_zero_iff_exists_phase`

## Not covered
The other eigenvalues of `h(q)`; interactions that differ from orbital to orbital.

## References
- P. Törmä, L. Liang, S. Peotta, *Quantum metric and effective mass of a two-body bound state in a
  flat band*, Phys. Rev. B **98**, 220511 (2018)
- J. Herzog-Arbeitman, A. Chew, K.-E. Huhtinen, P. Törmä, B. A. Bernevig, *Many-body
  superconductivity in topological flat bands*, arXiv:2209.00007 (2022)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FlatBandPairs

open Matrix Finset
open PhysicsMath.Mathematics
open scoped ComplexConjugate ComplexOrder

variable {ι α : Type*} [Fintype ι] [Fintype α] {A B : ι → Matrix α α ℂ} {ν U : ℝ}

/-! ### Two families of projections with the same filling -/

/-- All orbitals are equally filled: the mean of `P α α` is `ν` for every `α`. -/
def HasFilling (P : ι → Matrix α α ℂ) (ν : ℝ) : Prop :=
  ∀ a, (Fintype.card ι : ℂ)⁻¹ * ∑ s, P s a a = ν

private theorem sum_norm_sq_row {M : Matrix α α ℂ} (h : IsStarProjection M) (a : α) :
    ((∑ b, ‖M a b‖ ^ 2 : ℝ) : ℂ) = M a a := by
  have e : (M * M) a a = M a a := by rw [h.isIdempotentElem.eq]
  rw [← e, Matrix.mul_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← (show M.IsHermitian from h.isSelfAdjoint).apply b a, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem norm_apply_comm {M : Matrix α α ℂ} (h : IsStarProjection M) (a b : α) :
    ‖M a b‖ = ‖M b a‖ := by
  rw [← (show M.IsHermitian from h.isSelfAdjoint).apply b a, norm_star]

/-- The mean of `∑_β |P α β|²` is the filling. -/
private theorem mean_sum_norm_sq {P : ι → Matrix α α ℂ} (hP : ∀ s, IsStarProjection (P s))
    (hf : HasFilling P ν) (a : α) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ s, ∑ b, ‖P s a b‖ ^ 2 = ν := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
    ← hf a]
  exact congrArg _ (sum_congr rfl fun s _ => sum_norm_sq_row (hP s) a)

theorem quadForm_pairMatrix (A B : ι → Matrix α α ℂ) (v : α → ℂ) :
    quadForm (pairMatrix A B) v
      = (Fintype.card ι : ℝ)⁻¹ * ∑ s, ∑ a, ∑ b,
        (conj (v a) * v b * (A s a b * conj (B s a b))).re := by
  have e : star v ⬝ᵥ (pairMatrix A B *ᵥ v) = ((Fintype.card ι : ℝ)⁻¹ : ℝ) * ∑ s, ∑ a, ∑ b,
      conj (v a) * v b * (A s a b * conj (B s a b)) := by
    rw [sum_comm, mul_sum, dotProduct]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, mul_sum, mulVec, dotProduct, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [pairMatrix, of_apply, Pi.star_apply, ← starRingEnd_apply, Complex.ofReal_inv,
      Complex.ofReal_natCast, ← mul_sum]
    ring
  rw [quadForm, e, Complex.re_ofReal_mul]
  simp only [Complex.re_sum]

/-- **The distance from the bound `ν`** is a sum of squares. -/
theorem filling_sub_quadForm_pairMatrix (hA : ∀ s, IsStarProjection (A s))
    (hB : ∀ s, IsStarProjection (B s)) (fA : HasFilling A ν) (fB : HasFilling B ν) (v : α → ℂ) :
    ν * sqNorm v - quadForm (pairMatrix A B) v
      = (2 * Fintype.card ι : ℝ)⁻¹ * ∑ s, ∑ a, ∑ b, ‖v a * B s a b - v b * A s a b‖ ^ 2 := by
  have term : ∀ s a b, ‖v a * B s a b - v b * A s a b‖ ^ 2
      = ‖v a‖ ^ 2 * ‖B s a b‖ ^ 2 + ‖v b‖ ^ 2 * ‖A s a b‖ ^ 2
        - 2 * (conj (v a) * v b * (A s a b * conj (B s a b))).re := by
    intro s a b
    simp only [← Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul]
    congr 2
    rw [← Complex.conj_re]
    simp only [map_mul, Complex.conj_conj]
    ring_nf
  have first : (Fintype.card ι : ℝ)⁻¹ * ∑ s, ∑ a, ∑ b, ‖v a‖ ^ 2 * ‖B s a b‖ ^ 2
      = ν * sqNorm v := by
    rw [sum_comm, mul_sum, sqNorm_eq_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← mean_sum_norm_sq hB fB a, Complex.normSq_eq_norm_sq]
    simp only [← mul_sum]
    ring
  have second : (Fintype.card ι : ℝ)⁻¹ * ∑ s, ∑ a, ∑ b, ‖v b‖ ^ 2 * ‖A s a b‖ ^ 2
      = ν * sqNorm v := by
    have e : ∀ s, ∑ a, ∑ b, ‖v b‖ ^ 2 * ‖A s a b‖ ^ 2 = ∑ b, ∑ a, ‖v b‖ ^ 2 * ‖A s b a‖ ^ 2 :=
      fun s => by
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by
          rw [norm_apply_comm (hA s)]
    rw [sum_congr rfl fun s _ => e s, sum_comm, mul_sum, sqNorm_eq_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [← mean_sum_norm_sq hA fA b, Complex.normSq_eq_norm_sq]
    simp only [← mul_sum]
    ring
  simp only [term, sum_sub_distrib, sum_add_distrib, ← mul_sum _ _ (2 : ℝ)]
  rw [quadForm_pairMatrix]
  linear_combination (-(1 : ℝ) / 2) * first - (1 / 2 : ℝ) * second

/-- **`h ≤ ν`.** -/
theorem quadForm_pairMatrix_le (hA : ∀ s, IsStarProjection (A s))
    (hB : ∀ s, IsStarProjection (B s)) (fA : HasFilling A ν) (fB : HasFilling B ν) (v : α → ℂ) :
    quadForm (pairMatrix A B) v ≤ ν * sqNorm v := by
  have h := filling_sub_quadForm_pairMatrix hA hB fA fB v
  have : 0 ≤ (2 * Fintype.card ι : ℝ)⁻¹ * ∑ s, ∑ a, ∑ b,
      ‖v a * B s a b - v b * A s a b‖ ^ 2 :=
    mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- The bound `ν` is reached exactly if `v β A α β = v α B α β`. -/
theorem quadForm_pairMatrix_eq_iff [Nonempty ι] (hA : ∀ s, IsStarProjection (A s))
    (hB : ∀ s, IsStarProjection (B s)) (fA : HasFilling A ν) (fB : HasFilling B ν) (v : α → ℂ) :
    quadForm (pairMatrix A B) v = ν * sqNorm v ↔ ∀ s a b, v b * A s a b = v a * B s a b := by
  have h := filling_sub_quadForm_pairMatrix hA hB fA fB v
  have c : (2 * Fintype.card ι : ℝ)⁻¹ ≠ 0 := by
    have := Fintype.card_ne_zero (α := ι)
    positivity
  have nonneg : ∀ s a b, 0 ≤ ‖v a * B s a b - v b * A s a b‖ ^ 2 := fun _ _ _ => sq_nonneg _
  rw [eq_comm, ← sub_eq_zero, h, mul_eq_zero, or_iff_right c,
    sum_eq_zero_iff_of_nonneg fun s _ => sum_nonneg fun a _ => sum_nonneg fun b _ => nonneg s a b]
  simp only [mem_univ, true_implies,
    sum_eq_zero_iff_of_nonneg fun a (_ : a ∈ univ) => sum_nonneg fun b _ => nonneg _ a b,
    sum_eq_zero_iff_of_nonneg fun b (_ : b ∈ univ) => nonneg _ _ b, sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero, eq_comm]

/-! ### The band of a crystal with finitely many momenta -/

variable {K : Type*} [Fintype K] [AddCommGroup K] {P : K → Matrix α α ℂ}

/-- The matrix `h(q)` of a pair with the total momentum `q`. -/
noncomputable def pairAt (P : K → Matrix α α ℂ) (q : K) : Matrix α α ℂ :=
  pairMatrix (fun k => P (k + q)) P

omit [Fintype α] in
private theorem HasFilling.shift (h : HasFilling P ν) (q : K) :
    HasFilling (fun k => P (k + q)) ν := fun a => by
  rw [← h a]
  exact congrArg _ (Equiv.sum_comp (Equiv.addRight q) fun k => P k a a)

/-- The uniform vector is an eigenvector of `h(0)` with the eigenvalue `ν`. -/
theorem pairAt_zero_mulVec_one (hP : ∀ k, IsStarProjection (P k)) (hf : HasFilling P ν) :
    pairAt P 0 *ᵥ 1 = (ν : ℂ) • 1 := by
  funext a
  have row : ∀ k, ∑ b, P k a b * conj (P k a b) = P k a a := fun k => by
    rw [← sum_norm_sq_row (hP k) a, Complex.ofReal_sum]
    exact sum_congr rfl fun b _ => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [pairAt, pairMatrix, add_zero, mulVec, dotProduct, of_apply, Pi.one_apply, mul_one,
    Pi.smul_apply, smul_eq_mul]
  rw [← mul_sum, sum_comm, sum_congr rfl fun k _ => row k, hf a]

/-- **The binding energy of the pair at rest is `U ν`.** -/
theorem isLeastEnergy_pair_zero [Nonempty α] (hP : ∀ k, IsStarProjection (P k))
    (hf : HasFilling P ν) (hU : 0 ≤ U) :
    IsLeastEnergy (-(U : ℂ) • pairAt P 0) (fun _ => True) (-(U * ν)) := by
  have form : ∀ w : α → ℂ, quadForm (-(U : ℂ) • pairAt P 0) w = -U * quadForm (pairAt P 0) w :=
    fun w => by
      rw [quadForm, quadForm, smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_neg,
        Complex.re_ofReal_mul]
  refine ⟨⟨1, one_ne_zero, fun _ h => absurd trivial h, ?_⟩, fun w _ => ?_⟩
  · rw [smul_mulVec, pairAt_zero_mulVec_one hP hf, smul_smul]
    congr 1
    push_cast
    ring
  · have := mul_le_mul_of_nonneg_left
      (quadForm_pairMatrix_le (fun k => hP (k + 0)) hP (hf.shift 0) hf w) hU
    rw [form, pairAt]
    linarith

private theorem quadForm_neg_smul_pairAt (q : K) (w : α → ℂ) :
    quadForm (-(U : ℂ) • pairAt P q) w = -U * quadForm (pairAt P q) w := by
  rw [quadForm, quadForm, smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul]

/-- **No momentum has a lower energy than the pair at rest.** -/
theorem neg_filling_le_pairEnergy (hP : ∀ k, IsStarProjection (P k)) (hf : HasFilling P ν)
    (hU : 0 ≤ U) {q : K} {E : ℝ} (h : IsLeastEnergy (-(U : ℂ) • pairAt P q) (fun _ => True) E) :
    -(U * ν) ≤ E := by
  obtain ⟨v, hv, -, hvE⟩ := h.exists_eigenvector
  have e := quadForm_of_mulVec_eq hvE
  rw [quadForm_neg_smul_pairAt, pairAt] at e
  have le := mul_le_mul_of_nonneg_left
    (quadForm_pairMatrix_le (fun k => hP (k + q)) hP (hf.shift q) hf v) hU
  exact le_of_mul_le_mul_right (by linarith) (sqNorm_pos hv)

/-- **When the momentum `q` costs no energy**: the pair of momentum `q` is bound by `U ν` exactly
if some `v ≠ 0` satisfies `v β P α β (k+q) = v α P α β k`. -/
theorem isLeastEnergy_pair_iff (hP : ∀ k, IsStarProjection (P k)) (hf : HasFilling P ν)
    (hU : 0 < U) (q : K) :
    IsLeastEnergy (-(U : ℂ) • pairAt P q) (fun _ => True) (-(U * ν))
      ↔ ∃ v : α → ℂ, v ≠ 0 ∧ ∀ k a b, v b * P (k + q) a b = v a * P k a b := by
  have eq := fun v => quadForm_pairMatrix_eq_iff (fun k => hP (k + q)) hP (hf.shift q) hf v
  have le := fun v => mul_le_mul_of_nonneg_left
    (quadForm_pairMatrix_le (fun k => hP (k + q)) hP (hf.shift q) hf v) hU.le
  constructor
  · intro h
    obtain ⟨v, hv, -, hvE⟩ := h.exists_eigenvector
    refine ⟨v, hv, (eq v).1 ?_⟩
    have e := quadForm_of_mulVec_eq hvE
    rw [quadForm_neg_smul_pairAt, pairAt] at e
    exact mul_left_cancel₀ hU.ne' (by linarith)
  · rintro ⟨v, hv, h⟩
    have herm : (-(U : ℂ) • pairAt P q).IsHermitian :=
      (pairMatrix_isHermitian (fun k => hP (k + q)) hP).smul
        (by rw [isSelfAdjoint_iff, star_neg, Complex.star_def, Complex.conj_ofReal])
    obtain ⟨i, -⟩ := Function.ne_iff.1 hv
    obtain ⟨E, hE⟩ := exists_isLeastEnergy (p := fun _ => True) herm
      (fun _ _ _ h => absurd trivial h) ⟨i, trivial⟩
    have e : E = -(U * ν) := by
      refine le_antisymm ?_ (neg_filling_le_pairEnergy hP hf hU.le hE)
      have h1 := hE.le_quadForm v fun _ h => absurd trivial h
      rw [quadForm_neg_smul_pairAt, pairAt, (eq v).2 h] at h1
      exact le_of_mul_le_mul_right (by linarith) (sqNorm_pos hv)
    exact e ▸ hE

/-! ### Linked orbitals -/

/-- The orbitals are **linked** by the band: a set of orbitals that no element of `P` leaves is
empty or everything. -/
def IsLinked (P : K → Matrix α α ℂ) : Prop :=
  ∀ S : Set α, S.Nonempty → (∀ a ∈ S, ∀ b, (∃ k, P k a b ≠ 0) → b ∈ S) → S = Set.univ

omit [Fintype α] in
/-- **For linked orbitals the momentum `q` costs nothing only if the band at `k + q` is the band
at `k` with shifted phases**: `P α β (k+q) = e^{i(θ α - θ β)} P α β k`. -/
theorem exists_ne_zero_iff_exists_phase [Nonempty α] (hlink : IsLinked P) (q : K) :
    (∃ v : α → ℂ, v ≠ 0 ∧ ∀ k a b, v b * P (k + q) a b = v a * P k a b)
      ↔ ∃ θ : α → ℝ, ∀ k a b,
        P (k + q) a b = Complex.exp (Complex.I * (θ a - θ b : ℝ)) * P k a b := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hv
    have same : ∀ a b, (∃ k, P k a b ≠ 0) → ‖v b‖ = ‖v a‖ := by
      rintro a b ⟨k₀, hk₀⟩
      set S := ∑ k, ‖P k a b‖ ^ 2 with hS
      have S0 : 0 < S :=
        sum_pos' (fun _ _ => sq_nonneg _) ⟨k₀, mem_univ _, by positivity⟩
      have shift : ∑ k, ‖P (k + q) a b‖ ^ 2 = S :=
        Equiv.sum_comp (Equiv.addRight q) fun k => ‖P k a b‖ ^ 2
      have e : ‖v b‖ ^ 2 * S = ‖v a‖ ^ 2 * S := by
        conv_lhs => rw [← shift]
        rw [hS, mul_sum, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [← mul_pow, ← mul_pow, ← norm_mul, ← norm_mul, h]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (mul_right_cancel₀ S0.ne' e)
    have all : {a | ‖v a‖ = ‖v a₀‖} = Set.univ :=
      hlink _ ⟨a₀, rfl⟩ fun a ha b hb => (same a b hb).trans ha
    have mod : ∀ a, ‖v a‖ = ‖v a₀‖ := Set.eq_univ_iff_forall.1 all
    have r0 : (‖v a₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha₀)
    have polar : ∀ a, v a = ‖v a₀‖ * Complex.exp (Complex.I * (v a).arg) := fun a => by
      rw [← mod a, mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
    refine ⟨fun a => (v a).arg, fun k a b => ?_⟩
    have := h k a b
    rw [polar a, polar b] at this
    refine mul_left_cancel₀ (mul_ne_zero r0 (Complex.exp_ne_zero (Complex.I * (v b).arg))) ?_
    rw [this, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
    have := Complex.exp_ne_zero (Complex.I * (v b).arg)
    field_simp
  · rintro ⟨θ, h⟩
    refine ⟨fun a => Complex.exp (Complex.I * θ a),
      Function.ne_iff.2 ⟨Classical.arbitrary α, Complex.exp_ne_zero _⟩, fun k a b => ?_⟩
    rw [h, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

end PhysicsMath.CondensedMatter.FlatBandPairs
