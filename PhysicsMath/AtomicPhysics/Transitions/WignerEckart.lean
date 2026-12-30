module

public import PhysicsMath.AtomicPhysics.Transitions.Multiplets

/-!
# The theorem of Wigner and Eckart

The matrix elements `⟨j' m'| T_q |j m⟩` of a tensor operator of rank `K` between two multiplets of
angular momentum are determined by the rotational behaviour alone, up to one number: they vanish
unless `m' = m + q` and `|j - j'| ≤ K ≤ j + j'`, and those of two tensor operators of the same
rank are proportional. In light emitted by an atom this gives the selection rules: the dipole
operator has `K = 1`.

The proof uses the ladder relations. The elements with `m' = j'` obey a two-term recursion, so they
are determined by one of them, and the raising operator gives all the others.

## Physical assumptions
None beyond quantum mechanics. The angular momentum and the two multiplets (with their standard
bases, `Multiplet`) are inputs. Both multiplets live in the same space, on which the operators `T_q`
are bounded.

Here `j = n/2`, `j' = n'/2`, and `M.vec k` is the state with `m = j - k`.

## Main results
- `matrixElement_eq_zero_of_ne`: `⟨j' m'| T_q |j m⟩ = 0` unless `m' = m + q`
- `triangle_of_matrixElement_ne_zero`: a nonzero element needs `|j - j'| ≤ K ≤ j + j'`
- `exists_matrixElement_eq_mul`: **the theorem of Wigner and Eckart**

## Not covered
The values of the proportionality factors (Clebsch–Gordan coefficients) and the reduced matrix
element in a symmetric normalization. That the triangle condition suffices for a nonzero element
is not proved.

## References
- E. Wigner, *Einige Folgerungen aus der Schrödingerschen Theorie für die Termstrukturen*,
  Z. Phys. **43**, 624 (1927)
- C. Eckart, *The Application of Group theory to the Quantum Dynamics of Monatomic Systems*,
  Rev. Mod. Phys. **2**, 305 (1930)
- J. J. Sakurai, *Modern Quantum Mechanics*, §3.11
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §107
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.AtomicPhysics.Transitions

open QuantumMechanics.AngularMomentum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ} {A : Triple ħ H} {K n n' : ℕ} {T T' : ℤ → H →L[ℂ] H}

/-- The difference `T' - c T` of tensor operators of the same rank is a tensor operator. -/
theorem IsTensorOperator.sub_smul (hT' : IsTensorOperator A K T') (hT : IsTensorOperator A K T)
    (c : ℂ) : IsTensorOperator A K fun q => T' q - c • T q := by
  have key : ∀ B X Y : H →L[ℂ] H, ⁅B, X - c • Y⁆ = ⁅B, X⁆ - c • ⁅B, Y⁆ := fun B X Y => by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  refine ⟨fun q h1 h2 => ?_, fun q h1 h2 => ?_, fun q h1 h2 => ?_⟩
  · rw [key, hT'.third q h1 h2, hT.third q h1 h2]; module
  · rw [key, hT'.raise q h1 h2, hT.raise q h1 h2]; module
  · rw [key, hT'.lower q h1 h2, hT.lower q h1 h2]; module

/-- **The selection rule `m' = m + q`**. -/
theorem matrixElement_eq_zero_of_ne (hT : IsTensorOperator A K T) (M : Multiplet A n)
    (M' : Multiplet A n') {q : ℤ} (h1 : -(K : ℤ) ≤ q) (h2 : q ≤ K) {k k' : ℕ} (hk : k ≤ n)
    (hk' : k' ≤ n') (h : (n' : ℝ) / 2 - k' ≠ n / 2 - k + q) :
    ⟪M'.vec k', T q (M.vec k)⟫_ℂ = 0 := by
  refine inner_eq_zero_of_lie_third A (hT.third q h1 h2) (M.third k hk) (M'.third k' hk')
    fun h' => h (mul_left_cancel₀ A.hbar_pos.ne' ?_)
  rw [h', mul_add]

/-- The recursion from `[J₊, T_q]`. -/
private theorem raise_recursion (hT : IsTensorOperator A K T) (M : Multiplet A n)
    (M' : Multiplet A n') {q : ℤ} (h1 : -(K : ℤ) ≤ q) (h2 : q ≤ K) {k k' : ℕ} (hk : k ≤ n)
    (hk' : k' ≤ n') :
    (ladderCoeff (n' / 2) (n' / 2 - k' - 1) : ℂ) * ⟪M'.vec (k' + 1), T q (M.vec k)⟫_ℂ
        - (ladderCoeff (n / 2) (n / 2 - k) : ℂ) * ⟪M'.vec k', T q (M.vec (k - 1))⟫_ℂ
      = (ladderCoeff K q : ℂ) * ⟪M'.vec k', T (q + 1) (M.vec k)⟫_ℂ := by
  have h := congrArg (fun Y : H →L[ℂ] H => ⟪M'.vec k', Y (M.vec k)⟫_ℂ) (hT.raise q h1 h2)
  simp only [Ring.lie_def, sub_apply, mul_apply_eq_comp, smul_apply, inner_sub_right,
    inner_smul_right] at h
  rw [← A.inner_lower, M'.lower k' hk', M.raise k hk, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul] at h
  refine mul_left_cancel₀ A.hbar_ne_zero ?_
  linear_combination h

/-- The recursion from `[J₋, T_q]`. -/
private theorem lower_recursion (hT : IsTensorOperator A K T) (M : Multiplet A n)
    (M' : Multiplet A n') {q : ℤ} (h1 : -(K : ℤ) ≤ q) (h2 : q ≤ K) {k k' : ℕ} (hk : k ≤ n)
    (hk' : k' ≤ n') :
    (ladderCoeff (n' / 2) (n' / 2 - k') : ℂ) * ⟪M'.vec (k' - 1), T q (M.vec k)⟫_ℂ
        - (ladderCoeff (n / 2) (n / 2 - k - 1) : ℂ) * ⟪M'.vec k', T q (M.vec (k + 1))⟫_ℂ
      = (ladderCoeff K (q - 1) : ℂ) * ⟪M'.vec k', T (q - 1) (M.vec k)⟫_ℂ := by
  have h := congrArg (fun Y : H →L[ℂ] H => ⟪M'.vec k', Y (M.vec k)⟫_ℂ) (hT.lower q h1 h2)
  simp only [Ring.lie_def, sub_apply, mul_apply_eq_comp, smul_apply, inner_sub_right,
    inner_smul_right] at h
  rw [← A.inner_raise, M'.raise k' hk', M.lower k hk, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul] at h
  refine mul_left_cancel₀ A.hbar_ne_zero ?_
  linear_combination h

/-- If all elements with `m' = j'` vanish, then all elements vanish. -/
private theorem matrixElement_eq_zero_of_top (hT : IsTensorOperator A K T) (M : Multiplet A n)
    (M' : Multiplet A n')
    (h : ∀ q : ℤ, -(K : ℤ) ≤ q → q ≤ K → ∀ k ≤ n, ⟪M'.vec 0, T q (M.vec k)⟫_ℂ = 0) :
    ∀ k' ≤ n', ∀ q : ℤ, -(K : ℤ) ≤ q → q ≤ K → ∀ k ≤ n,
      ⟪M'.vec k', T q (M.vec k)⟫_ℂ = 0 := by
  intro k'
  induction k' with
  | zero => exact fun _ => h
  | succ k' ih =>
    intro hk' q h1 h2 k hk
    have hk'' : k' ≤ n' := Nat.le_of_succ_le hk'
    have hr := raise_recursion hT M M' h1 h2 hk hk''
    have h3 : (ladderCoeff K q : ℂ) * ⟪M'.vec k', T (q + 1) (M.vec k)⟫_ℂ = 0 := by
      rcases h2.lt_or_eq with h4 | h4
      · rw [ih hk'' (q + 1) (by omega) (by omega) k hk, mul_zero]
      · rw [h4, Int.cast_natCast, ladderCoeff_self, Complex.ofReal_zero, zero_mul]
    rw [ih hk'' q h1 h2 (k - 1) (le_trans (Nat.sub_le _ _) hk), mul_zero, sub_zero, h3] at hr
    refine (mul_eq_zero.mp hr).resolve_left (Complex.ofReal_ne_zero.mpr (ladderCoeff_ne_zero ?_ ?_))
    all_goals
      have h4 : (k' : ℝ) + 1 ≤ n' := by exact_mod_cast hk'
      have h5 : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
      linarith

/-- Two neighbouring elements with `m' = j'` vanish together. -/
private theorem top_step (hT : IsTensorOperator A K T) (M : Multiplet A n) (M' : Multiplet A n')
    {q : ℤ} (h1 : -(K : ℤ) < q) (h2 : q ≤ K) {k : ℕ} (hk : k < n) :
    ⟪M'.vec 0, T q (M.vec (k + 1))⟫_ℂ = 0 ↔ ⟪M'.vec 0, T (q - 1) (M.vec k)⟫_ℂ = 0 := by
  have h := lower_recursion hT M M' h1.le h2 (k := k) (k' := 0) hk.le (Nat.zero_le _)
  rw [Nat.cast_zero, sub_zero, ladderCoeff_self, Complex.ofReal_zero, zero_mul, zero_sub] at h
  have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hc1 : (ladderCoeff (n / 2) (n / 2 - k - 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ladderCoeff_ne_zero (by linarith) (by linarith))
  have hq1 : -(K : ℝ) ≤ q - 1 := by exact_mod_cast (by omega : -(K : ℤ) ≤ q - 1)
  have hq2 : (q : ℝ) - 1 < K := by exact_mod_cast (by omega : q - 1 < (K : ℤ))
  have hc2 : (ladderCoeff K (q - 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ladderCoeff_ne_zero hq1 hq2)
  constructor <;> intro h0 <;> rw [h0, mul_zero] at h
  · rw [neg_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc2
  · exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left hc1

/-- Any two elements with `m' = j'` and admissible `(q, k)` vanish together. -/
private theorem top_iff (hT : IsTensorOperator A K T) (M : Multiplet A n) (M' : Multiplet A n')
    {q q₀ : ℤ} {k k₀ : ℕ} (h1 : -(K : ℤ) ≤ q) (h2 : q ≤ K) (h3 : -(K : ℤ) ≤ q₀) (h4 : q₀ ≤ K)
    (hk : k ≤ n) (hk₀ : k₀ ≤ n) (h : (k : ℤ) - q = k₀ - q₀) :
    ⟪M'.vec 0, T q (M.vec k)⟫_ℂ = 0 ↔ ⟪M'.vec 0, T q₀ (M.vec k₀)⟫_ℂ = 0 := by
  have up : ∀ (d : ℕ) (q : ℤ) (k : ℕ), -(K : ℤ) ≤ q → q + d ≤ K → k + d ≤ n →
      (⟪M'.vec 0, T (q + d) (M.vec (k + d))⟫_ℂ = 0 ↔ ⟪M'.vec 0, T q (M.vec k)⟫_ℂ = 0) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro q k h1 h2 h3
      push_cast at h2 ⊢
      rw [← add_assoc k d 1, ← add_assoc q,
        top_step hT M M' (q := q + d + 1) (by omega) (by omega) (k := k + d) (by omega),
        add_sub_cancel_right]
      exact ih q k h1 (by omega) (by omega)
  rcases le_total q₀ q with hle | hle
  · obtain ⟨d, hd⟩ := Int.le.dest hle
    have e : k = k₀ + d := by omega
    rw [e, ← hd]
    exact up d q₀ k₀ h3 (by omega) (by omega)
  · obtain ⟨d, hd⟩ := Int.le.dest hle
    have e : k₀ = k + d := by omega
    rw [e, ← hd]
    exact (up d q k h1 (by omega) (by omega)).symm

/-- A nonzero element with `m' = j'` has `q - k = j' - j`. -/
private theorem two_mul_sub_of_top_ne_zero (hT : IsTensorOperator A K T) (M : Multiplet A n)
    (M' : Multiplet A n') {q : ℤ} (h1 : -(K : ℤ) ≤ q) (h2 : q ≤ K) {k : ℕ} (hk : k ≤ n)
    (h : ⟪M'.vec 0, T q (M.vec k)⟫_ℂ ≠ 0) : 2 * ((k : ℤ) - q) = n - n' := by
  by_contra hc
  refine h (matrixElement_eq_zero_of_ne hT M M' h1 h2 hk (Nat.zero_le _) fun h' => hc ?_)
  have : (2 : ℝ) * ((k : ℝ) - q) = n - n' := by
    rw [Nat.cast_zero, sub_zero] at h'
    linear_combination 2 * h'
  exact_mod_cast this

/-- A tensor operator with one vanishing admissible element vanishes between the multiplets. -/
private theorem matrixElement_eq_zero_of_one (hT : IsTensorOperator A K T) (M : Multiplet A n)
    (M' : Multiplet A n') {q₀ : ℤ} (h1 : -(K : ℤ) ≤ q₀) (h2 : q₀ ≤ K) {k₀ : ℕ} (hk₀ : k₀ ≤ n)
    (hadm : 2 * ((k₀ : ℤ) - q₀) = n - n') (h0 : ⟪M'.vec 0, T q₀ (M.vec k₀)⟫_ℂ = 0) :
    ∀ k' ≤ n', ∀ q : ℤ, -(K : ℤ) ≤ q → q ≤ K → ∀ k ≤ n,
      ⟪M'.vec k', T q (M.vec k)⟫_ℂ = 0 := by
  refine matrixElement_eq_zero_of_top hT M M' fun q h3 h4 k hk => ?_
  by_contra hne
  have h5 := two_mul_sub_of_top_ne_zero hT M M' h3 h4 hk hne
  exact hne ((top_iff hT M M' h3 h4 h1 h2 hk hk₀ (by omega)).mpr h0)

/-- A tensor operator that does not vanish between the multiplets has a nonzero element with
`m' = j'`. -/
private theorem exists_top_ne_zero (hT : IsTensorOperator A K T) (M : Multiplet A n)
    (M' : Multiplet A n') {q : ℤ} (h1 : -(K : ℤ) ≤ q) (h2 : q ≤ K) {k k' : ℕ} (hk : k ≤ n)
    (hk' : k' ≤ n') (h : ⟪M'.vec k', T q (M.vec k)⟫_ℂ ≠ 0) :
    ∃ q₀ : ℤ, -(K : ℤ) ≤ q₀ ∧ q₀ ≤ K ∧ ∃ k₀ ≤ n, ⟪M'.vec 0, T q₀ (M.vec k₀)⟫_ℂ ≠ 0 := by
  by_contra! hc
  exact h (matrixElement_eq_zero_of_top hT M M' hc k' hk' q h1 h2 k hk)

/-- `j' ≤ j + K` for a nonzero element. -/
private theorem le_of_matrixElement_ne_zero (hT : IsTensorOperator A K T) (M : Multiplet A n)
    (M' : Multiplet A n') {q : ℤ} (h1 : -(K : ℤ) ≤ q) (h2 : q ≤ K) {k k' : ℕ} (hk : k ≤ n)
    (hk' : k' ≤ n') (h : ⟪M'.vec k', T q (M.vec k)⟫_ℂ ≠ 0) : n' ≤ n + 2 * K := by
  obtain ⟨q₀, h3, h4, k₀, hk₀, h5⟩ := exists_top_ne_zero hT M M' h1 h2 hk hk' h
  have h6 := two_mul_sub_of_top_ne_zero hT M M' h3 h4 hk₀ h5
  omega

/-- **The triangle condition**: a nonzero matrix element `⟨j' m'| T_q |j m⟩` of a tensor operator
of rank `K` needs `|j - j'| ≤ K ≤ j + j'`. -/
theorem triangle_of_matrixElement_ne_zero (hT : IsTensorOperator A K T) (M : Multiplet A n)
    (M' : Multiplet A n') {q : ℤ} (h1 : -(K : ℤ) ≤ q) (h2 : q ≤ K) {k k' : ℕ} (hk : k ≤ n)
    (hk' : k' ≤ n') (h : ⟪M'.vec k', T q (M.vec k)⟫_ℂ ≠ 0) :
    n ≤ n' + 2 * K ∧ n' ≤ n + 2 * K ∧ 2 * K ≤ n + n' := by
  refine ⟨?_, le_of_matrixElement_ne_zero hT M M' h1 h2 hk hk' h, ?_⟩
  · -- from the adjoint operator
    refine le_of_matrixElement_ne_zero hT.adjoint M' M (q := -q) (by omega) (by omega) hk' hk ?_
    rw [neg_neg, smul_apply, inner_smul_right, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
    exact mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      ((map_ne_zero (starRingEnd ℂ)).mpr h)
  · by_contra hc
    obtain ⟨q₀, h3, h4, k₀, hk₀, h5⟩ := exists_top_ne_zero hT M M' h1 h2 hk hk' h
    have h6 := two_mul_sub_of_top_ne_zero hT M M' h3 h4 hk₀ h5
    -- move to `m = -j`
    set q₂ : ℤ := n - (k₀ - q₀) with hq₂
    have h7 : -(K : ℤ) ≤ q₂ := by omega
    have h8 : q₂ < K := by omega
    have h9 : ⟪M'.vec 0, T q₂ (M.vec n)⟫_ℂ ≠ 0 := fun h9 =>
      h5 ((top_iff hT M M' h7 h8.le h3 h4 le_rfl hk₀ (by omega)).mp h9)
    have h10 := lower_recursion hT M M' (q := q₂ + 1) (by omega) (by omega) (k := n) (k' := 0)
      le_rfl (Nat.zero_le _)
    have e : (n : ℝ) / 2 - n - 1 = -((n : ℝ) / 2) - 1 := by ring
    rw [Nat.cast_zero, sub_zero, ladderCoeff_self, e, ladderCoeff_neg_sub_one,
      Complex.ofReal_zero, zero_mul, zero_mul, sub_zero, add_sub_cancel_right] at h10
    push_cast at h10
    rw [add_sub_cancel_right] at h10
    refine h9 ((mul_eq_zero.mp h10.symm).resolve_left (Complex.ofReal_ne_zero.mpr
      (ladderCoeff_ne_zero (by exact_mod_cast h7) (by exact_mod_cast h8))))

/-- **The theorem of Wigner and Eckart**: between two multiplets the matrix elements of two tensor
operators of the same rank are proportional. If `T` has a nonzero element, there is one number `c`
with `⟨j' m'| T'_q |j m⟩ = c ⟨j' m'| T_q |j m⟩` for all `m`, `m'` and `q`. -/
theorem exists_matrixElement_eq_mul (hT : IsTensorOperator A K T) (hT' : IsTensorOperator A K T')
    (M : Multiplet A n) (M' : Multiplet A n')
    (hne : ∃ q : ℤ, -(K : ℤ) ≤ q ∧ q ≤ K ∧ ∃ k ≤ n, ∃ k' ≤ n',
      ⟪M'.vec k', T q (M.vec k)⟫_ℂ ≠ 0) :
    ∃ c : ℂ, ∀ q : ℤ, -(K : ℤ) ≤ q → q ≤ K → ∀ k ≤ n, ∀ k' ≤ n',
      ⟪M'.vec k', T' q (M.vec k)⟫_ℂ = c * ⟪M'.vec k', T q (M.vec k)⟫_ℂ := by
  obtain ⟨q₁, h1, h2, k₁, hk₁, k', hk', h⟩ := hne
  obtain ⟨q₀, h3, h4, k₀, hk₀, h5⟩ := exists_top_ne_zero hT M M' h1 h2 hk₁ hk' h
  have h6 := two_mul_sub_of_top_ne_zero hT M M' h3 h4 hk₀ h5
  set c := ⟪M'.vec 0, T' q₀ (M.vec k₀)⟫_ℂ / ⟪M'.vec 0, T q₀ (M.vec k₀)⟫_ℂ with hc
  refine ⟨c, fun q h7 h8 k hk k' hk' => ?_⟩
  have h0 : ⟪M'.vec 0, (T' q₀ - c • T q₀) (M.vec k₀)⟫_ℂ = 0 := by
    rw [sub_apply, smul_apply, inner_sub_right, inner_smul_right, hc, div_mul_cancel₀ _ h5,
      sub_self]
  have := matrixElement_eq_zero_of_one (hT'.sub_smul hT c) M M' h3 h4 hk₀ h6 h0 k' hk' q h7 h8
    k hk
  rwa [sub_apply, smul_apply, inner_sub_right, inner_smul_right, sub_eq_zero] at this

end PhysicsMath.AtomicPhysics.Transitions
