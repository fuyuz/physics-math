module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PhysicsMath.CondensedMatter.QuantumSpins.Heisenberg

/-!
# A singlet of two sublattices of equal size

The sites are divided into `A` and its complement, of equal size. There is a state in which the
spins of each half add up to the largest possible total spin `a = |A| s`, and the two total spins
form a singlet. It is found among the states obtained by lowering the two halves of the state with
all spins up by `k` and `2a - k` units.

## Physical assumptions
None beyond the postulates of quantum mechanics.

## Main results
- `exists_sublatticeSinglet`

## References
- E. Lieb, D. Mattis, J. Math. Phys. 3, 749 (1962)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.QuantumMechanics.AngularMomentum

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (n : ℕ)

/-- The lowering operator `∑_{x ∈ X} S_x^-` of the sites in `X`. -/
noncomputable def totalLower (X : Finset Λ) : SpinOp Λ n :=
  totalSpin n X 0 - Complex.I • totalSpin n X 1

/-- The raising operator `∑_{x ∈ X} S_x^+` of the sites in `X`. -/
noncomputable def totalRaise (X : Finset Λ) : SpinOp Λ n :=
  totalSpin n X 0 + Complex.I • totalSpin n X 1

/-- Operators of the total spins of disjoint sets of sites commute. -/
theorem totalSpin_commute_of_disjoint {X Y : Finset Λ} (h : Disjoint X Y) (a b : Fin 3) :
    Commute (totalSpin n X a) (totalSpin n Y b) :=
  Commute.sum_left _ _ _ fun _ hx => Commute.sum_right _ _ _ fun _ hy =>
    spin_commute n (fun e => Finset.disjoint_left.1 h hx (by rw [e]; exact hy)) a b

/-- The square of the angular momentum of `totalTriple`. -/
theorem sq_totalTriple (X : Finset Λ) :
    (totalTriple n X).sq = toEuclideanCLM (𝕜 := ℂ) (totalSpinSq n X) := by
  rw [totalSpinSq, Fin.sum_univ_three, map_add, map_add, map_mul, map_mul, map_mul]
  rfl

/-- The square of the total spin in terms of the ladder operators: `S² = S^- S^+ + S_z² + S_z`. -/
theorem totalSpinSq_eq_lower_mul_raise (X : Finset Λ) :
    totalSpinSq n X = totalLower n X * totalRaise n X
      + totalSpin n X 2 * totalSpin n X 2 + totalSpin n X 2 := by
  have h := totalSpin_lie₀₁ n X
  have h' : totalLower n X * totalRaise n X = totalSpin n X 0 * totalSpin n X 0
      + totalSpin n X 1 * totalSpin n X 1 - totalSpin n X 2 := by
    have e : totalLower n X * totalRaise n X = totalSpin n X 0 * totalSpin n X 0
        + totalSpin n X 1 * totalSpin n X 1
        + Complex.I • (totalSpin n X 0 * totalSpin n X 1
          - totalSpin n X 1 * totalSpin n X 0) := by
      simp only [totalLower, totalRaise, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    rw [e, h, smul_smul, Complex.I_mul_I, neg_one_smul, sub_eq_add_neg]
  rw [h', totalSpinSq, Fin.sum_univ_three]
  abel

/-- `S^+ S^- = S² - S_z² + S_z`. -/
theorem totalRaise_mul_lower (X : Finset Λ) :
    totalRaise n X * totalLower n X = totalSpinSq n X
      - totalSpin n X 2 * totalSpin n X 2 + totalSpin n X 2 := by
  have h := totalSpin_lie₀₁ n X
  have e : totalRaise n X * totalLower n X = totalSpin n X 0 * totalSpin n X 0
      + totalSpin n X 1 * totalSpin n X 1
      - Complex.I • (totalSpin n X 0 * totalSpin n X 1
        - totalSpin n X 1 * totalSpin n X 0) := by
    simp only [totalLower, totalRaise, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  rw [e, h, smul_smul, Complex.I_mul_I, neg_one_smul, totalSpinSq, Fin.sum_univ_three]
  abel

/-- The square of the total spin of the state with all spins up, for any set of sites. -/
theorem totalSpinSq_mulVec_allUp_of (X : Finset Λ) :
    totalSpinSq n X *ᵥ allUp n
      = (((X.card * (n / 2)) * (X.card * (n / 2) + 1) : ℝ) : ℂ) • allUp n := by
  have h : ∑ x ∈ X, ∑ y ∈ X, maxSpinDot n x y
      = (X.card * (n / 2)) * (X.card * (n / 2) + 1) := by
    have h' : ∀ x y : Λ, maxSpinDot n x y
        = ((n : ℝ) / 2) ^ 2 + if x = y then (n : ℝ) / 2 else 0 := by
      intro x y
      unfold maxSpinDot
      split_ifs <;> ring
    simp only [h', sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, sum_ite_mem, inter_self]
    ring
  rw [totalSpinSq_eq_sum, ← h]
  simp only [sum_mulVec, spinDot_mulVec_allUp, Complex.ofReal_sum, sum_smul]

private theorem totalSpin_two_mulVec_allUp (X : Finset Λ) :
    totalSpin n X 2 *ᵥ allUp n = ((X.card * (n / 2) : ℝ) : ℂ) • allUp n := by
  have h : ∀ x : Λ, spin n x 2 *ᵥ allUp n = ((n / 2 : ℝ) : ℂ) • allUp n := fun x => by
    rw [allUp, spin_two_mulVec_ket, Pi.zero_apply, Fin.val_zero, Nat.cast_zero, sub_zero]
  rw [totalSpin, sum_mulVec]
  simp only [h, sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast
  rfl

/-- **The ladder of the state with all spins up**: lowering it `k ≤ |X| n` times gives a nonzero
state of the same total spin, with `S^z` lowered by `k`. -/
private theorem ladder_allUp (X : Finset Λ) {k : ℕ} (hk : k ≤ X.card * n) :
    (totalLower n X ^ k) *ᵥ allUp n ≠ 0
      ∧ totalSpinSq n X *ᵥ ((totalLower n X ^ k) *ᵥ allUp n)
        = (((X.card * (n / 2)) * (X.card * (n / 2) + 1) : ℝ) : ℂ)
          • ((totalLower n X ^ k) *ᵥ allUp n)
      ∧ totalSpin n X 2 *ᵥ ((totalLower n X ^ k) *ᵥ allUp n)
        = ((X.card * (n / 2) - k : ℝ) : ℂ) • ((totalLower n X ^ k) *ᵥ allUp n) := by
  set T := totalTriple n X with hT
  set w : EuclideanSpace ℂ (Config fun _ : Λ => Fin (n + 1)) := WithLp.toLp 2 (allUp n) with hw
  set c : ℂ := (((X.card * (n / 2)) * (X.card * (n / 2) + 1) : ℝ) : ℂ) with hc
  have hV := T.isMultipletSpace_eigenspace c
  have hwV : w ∈ Module.End.eigenspace (T.sq : _ →ₗ[ℂ] _) c := by
    rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, sq_totalTriple, hw,
      toEuclideanCLM_toLp, totalSpinSq_mulVec_allUp_of, WithLp.toLp_smul]
  have hw0 : w ≠ 0 := fun h => ket_ne_zero _ ((WithLp.toLp_eq_zero 2).1 h)
  have h3 : T.J 2 w = ((1 * (X.card * (n / 2)) : ℝ) : ℂ) • w := by
    change toEuclideanCLM (𝕜 := ℂ) (totalSpin n X 2) w = _
    rw [hw, toEuclideanCLM_toLp, totalSpin_two_mulVec_allUp, WithLp.toLp_smul, one_mul]
  have hraise : T.raise = toEuclideanCLM (𝕜 := ℂ) (totalRaise n X) := by
    rw [totalRaise, map_add, map_smul]
    rfl
  have hlower : T.lower = toEuclideanCLM (𝕜 := ℂ) (totalLower n X) := by
    rw [totalLower, map_sub, map_smul]
    rfl
  have hr : T.raise w = 0 := by
    have h0 : totalRaise n X *ᵥ allUp n = 0 := by
      have : totalRaise n X = ∑ x ∈ X, ladderUp n x := by
        simp only [totalRaise, totalSpin, ladderUp, smul_sum, sum_add_distrib]
      rw [this, sum_mulVec]
      exact sum_eq_zero fun x _ => ladderUp_mulVec_allUp n x
    rw [hraise, hw, toEuclideanCLM_toLp, h0, WithLp.toLp_zero]
  obtain ⟨m, hm, -, hladder⟩ := hV.highest hwV hw0 h3 hr
  have hmn : m = X.card * n := by
    have : (m : ℝ) = X.card * n := by linear_combination (-2 : ℝ) * hm
    exact_mod_cast this
  obtain ⟨hmem, hne, heig⟩ := hladder k (hmn ▸ hk)
  have hpow : (T.lower ^ k) w = WithLp.toLp 2 ((totalLower n X ^ k) *ᵥ allUp n) := by
    rw [hlower, ← map_pow, hw, toEuclideanCLM_toLp]
  rw [hpow] at hmem hne heig
  refine ⟨fun h => hne (by rw [h, WithLp.toLp_zero]), ?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, sq_totalTriple,
      toEuclideanCLM_toLp] at hmem
    exact WithLp.toLp_injective 2 (hmem.trans (WithLp.toLp_smul _ _ _).symm)
  · change toEuclideanCLM (𝕜 := ℂ) (totalSpin n X 2) _ = _ at heig
    rw [toEuclideanCLM_toLp] at heig
    have h := WithLp.toLp_injective 2 (heig.trans (WithLp.toLp_smul _ _ _).symm)
    rw [h, one_mul]
    congr 2
    rw [hmn, Nat.cast_mul]
    ring

/-- Raising the ladder state number `k + 1` gives a multiple of the one number `k`. -/
private theorem totalRaise_ladder_allUp (X : Finset Λ) {k : ℕ} (hk : k < X.card * n) :
    ∃ c : ℂ, c ≠ 0 ∧ totalRaise n X *ᵥ ((totalLower n X ^ (k + 1)) *ᵥ allUp n)
      = c • ((totalLower n X ^ k) *ᵥ allUp n) := by
  obtain ⟨-, hsq, h3⟩ := ladder_allUp n X hk.le
  set v := (totalLower n X ^ k) *ᵥ allUp n with hv
  set a : ℝ := X.card * (n / 2) with ha
  refine ⟨(((a * (a + 1)) - (a - k) * (a - k) + (a - k) : ℝ) : ℂ), ?_, ?_⟩
  · have h : (a * (a + 1)) - (a - k) * (a - k) + (a - k) = ((k : ℝ) + 1) * (X.card * n - k) := by
      rw [ha]
      ring
    rw [h, Complex.ofReal_ne_zero]
    refine mul_ne_zero (by positivity) (sub_ne_zero.2 ?_)
    exact_mod_cast hk.ne'
  · rw [pow_succ', ← mulVec_mulVec, ← hv, mulVec_mulVec, totalRaise_mul_lower, add_mulVec,
      sub_mulVec, ← mulVec_mulVec, hsq, h3, mulVec_smul, h3, smul_smul, ← sub_smul, ← add_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add]

/-! ### Lowering two disjoint sets of sites -/

/-- The state with all spins up, lowered by `j` units on `Y` and by `i` units on `X`. -/
private noncomputable def ladders (X Y : Finset Λ) (i j : ℕ) :
    Config (fun _ : Λ => Fin (n + 1)) → ℂ :=
  (totalLower n X ^ i) *ᵥ ((totalLower n Y ^ j) *ᵥ allUp n)

variable {X Y : Finset Λ}

private theorem commute_totalLower_pow {M : SpinOp Λ n}
    (h : ∀ a, Commute M (totalSpin n Y a)) (j : ℕ) : Commute M (totalLower n Y ^ j) :=
  Commute.pow_right ((h 0).sub_right ((h 1).smul_right _)) j

private theorem commute_totalRaise (h : Disjoint X Y) (b : Fin 3) :
    Commute (totalRaise n X) (totalSpin n Y b) :=
  (totalSpin_commute_of_disjoint n h 0 b).add_left
    ((totalSpin_commute_of_disjoint n h 1 b).smul_left _)

private theorem ladders_comm (h : Disjoint X Y) (i j : ℕ) :
    ladders n X Y i j = ladders n Y X j i := by
  have hc : Commute (totalLower n X ^ i) (totalLower n Y ^ j) :=
    commute_totalLower_pow n (fun b => (commute_totalLower_pow n
      (fun c => totalSpin_commute_of_disjoint n h.symm b c) i).symm) j
  simp only [ladders, mulVec_mulVec, hc.eq]

/-- An operator of the sites of `X` acts on the ladder of `X` only. -/
private theorem mulVec_ladders (h : Disjoint X Y) {M : SpinOp Λ n}
    (hM : ∀ a, Commute M (totalSpin n Y a)) (i j : ℕ) :
    M *ᵥ ladders n X Y i j
      = (totalLower n Y ^ j) *ᵥ (M *ᵥ ((totalLower n X ^ i) *ᵥ allUp n)) := by
  rw [ladders_comm n h, ladders, mulVec_mulVec, (commute_totalLower_pow n hM j).eq,
    ← mulVec_mulVec]

private theorem totalSpinSq_mulVec_ladders (h : Disjoint X Y) {i : ℕ} (hi : i ≤ X.card * n)
    (j : ℕ) : totalSpinSq n X *ᵥ ladders n X Y i j
      = (((X.card * (n / 2)) * (X.card * (n / 2) + 1) : ℝ) : ℂ) • ladders n X Y i j := by
  have hc : ∀ b, Commute (totalSpinSq n X) (totalSpin n Y b) := fun b =>
    Commute.sum_left _ _ _ fun c _ => (totalSpin_commute_of_disjoint n h c b).mul_left
      (totalSpin_commute_of_disjoint n h c b)
  rw [mulVec_ladders n h hc, (ladder_allUp n X hi).2.1, mulVec_smul, ladders_comm n h, ladders]

private theorem totalSpin_two_mulVec_ladders (h : Disjoint X Y) {i : ℕ} (hi : i ≤ X.card * n)
    (j : ℕ) : totalSpin n X 2 *ᵥ ladders n X Y i j
      = ((X.card * (n / 2) - i : ℝ) : ℂ) • ladders n X Y i j := by
  rw [mulVec_ladders n h (totalSpin_commute_of_disjoint n h 2), (ladder_allUp n X hi).2.2,
    mulVec_smul, ladders_comm n h, ladders]

private theorem totalRaise_mulVec_ladders_zero (h : Disjoint X Y) (j : ℕ) :
    totalRaise n X *ᵥ ladders n X Y 0 j = 0 := by
  have hup : totalRaise n X *ᵥ allUp n = 0 := by
    have : totalRaise n X = ∑ x ∈ X, ladderUp n x := by
      simp only [totalRaise, totalSpin, ladderUp, smul_sum, sum_add_distrib]
    rw [this, sum_mulVec]
    exact sum_eq_zero fun x _ => ladderUp_mulVec_allUp n x
  rw [mulVec_ladders n h (commute_totalRaise n h), pow_zero, one_mulVec, hup, mulVec_zero]

private theorem totalRaise_mulVec_ladders_succ (h : Disjoint X Y) {i : ℕ} (hi : i < X.card * n)
    (j : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ totalRaise n X *ᵥ ladders n X Y (i + 1) j
      = c • ladders n X Y i j := by
  obtain ⟨c, hc, e⟩ := totalRaise_ladder_allUp n X hi
  refine ⟨c, hc, ?_⟩
  rw [mulVec_ladders n h (commute_totalRaise n h), e, mulVec_smul, ladders_comm n h, ladders]

private theorem ladders_ne_zero (h : Disjoint X Y) {i j : ℕ} (hi : i ≤ X.card * n)
    (hj : j ≤ Y.card * n) : ladders n X Y i j ≠ 0 := by
  induction j with
  | zero =>
    rw [ladders, pow_zero, one_mulVec]
    exact (ladder_allUp n X hi).1
  | succ j ih =>
    intro h0
    obtain ⟨c, hc, e⟩ := totalRaise_mulVec_ladders_succ n h.symm (i := j) (by omega) i
    rw [← ladders_comm n h, ← ladders_comm n h, h0, mulVec_zero] at e
    exact ih (by omega) ((smul_eq_zero.1 e.symm).resolve_left hc)

/-- Raising the states with `S^z = 0` gives states of the next lower family, of which there is one
less. -/
private theorem totalRaise_mulVec_ladders_mem (h : Disjoint X Y) {K : ℕ} (hX : X.card * n = K)
    (hY : Y.card * n = K) {k : ℕ} (hk : k ≤ K) :
    (totalRaise n X + totalRaise n Y) *ᵥ ladders n X Y k (K - k)
      ∈ Submodule.span ℂ (Set.range fun j : Fin K => ladders n X Y j (K - 1 - j)) := by
  rw [add_mulVec]
  refine add_mem ?_ ?_
  · rcases Nat.eq_zero_or_eq_succ_pred k with h0 | h0
    · rw [h0, totalRaise_mulVec_ladders_zero n h]
      exact zero_mem _
    · set i := k.pred
      rw [Nat.succ_eq_add_one] at h0
      obtain ⟨c, -, e⟩ := totalRaise_mulVec_ladders_succ n h (i := i) (by omega) (K - k)
      have hsub : K - k = K - 1 - i := by omega
      rw [← h0, hsub] at e
      rw [hsub, e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩)
  · rw [ladders_comm n h]
    rcases eq_or_lt_of_le hk with h0 | h0
    · rw [h0, Nat.sub_self, totalRaise_mulVec_ladders_zero n h.symm]
      exact zero_mem _
    · obtain ⟨c, -, e⟩ :=
        totalRaise_mulVec_ladders_succ n h.symm (i := K - 1 - k) (by omega) k
      have hsub : K - 1 - k + 1 = K - k := by omega
      rw [hsub] at e
      rw [e, ← ladders_comm n h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, h0⟩, rfl⟩)

/-- **A singlet of two halves**: if the sites are divided into two halves, there is a state with
total spin zero in which each half has its largest total spin. -/
theorem exists_sublatticeSinglet {A : Finset Λ} (hA : Aᶜ.card = A.card) :
    ∃ φ : Config (fun _ : Λ => Fin (n + 1)) → ℂ, φ ≠ 0
      ∧ totalSpinSq n A *ᵥ φ
        = (((A.card * (n / 2)) * (A.card * (n / 2) + 1) : ℝ) : ℂ) • φ
      ∧ totalSpinSq n Aᶜ *ᵥ φ
        = (((A.card * (n / 2)) * (A.card * (n / 2) + 1) : ℝ) : ℂ) • φ
      ∧ totalSpinSq n univ *ᵥ φ = 0 ∧ totalSpin n univ 2 *ᵥ φ = 0 := by
  set B := Aᶜ with hB
  set K := A.card * n with hK
  have hBK : B.card * n = K := by rw [hA]
  have hdis : Disjoint A B := disjoint_compl_right
  set a : ℝ := A.card * (n / 2) with ha
  have hk : ∀ k : Fin (K + 1), (k : ℕ) ≤ K := fun k => Nat.le_of_lt_succ k.2
  -- the states with `S^z = 0`
  set v : Fin (K + 1) → Config (fun _ : Λ => Fin (n + 1)) → ℂ := fun k => ladders n A B k (K - k)
    with hv
  have hsqA : ∀ k, totalSpinSq n A *ᵥ v k = ((a * (a + 1) : ℝ) : ℂ) • v k := fun k =>
    totalSpinSq_mulVec_ladders n hdis (hk k) _
  have hzA : ∀ k, totalSpin n A 2 *ᵥ v k = ((a - (k : ℕ) : ℝ) : ℂ) • v k := fun k =>
    totalSpin_two_mulVec_ladders n hdis (hk k) _
  have hsqB : ∀ k, totalSpinSq n B *ᵥ v k = ((a * (a + 1) : ℝ) : ℂ) • v k := fun k => by
    have h := totalSpinSq_mulVec_ladders n hdis.symm (i := K - k) (hBK.symm ▸ Nat.sub_le _ _) k
    rwa [hA, ← ladders_comm n hdis] at h
  have hzB : ∀ k, totalSpin n B 2 *ᵥ v k = ((a - ((K - k : ℕ) : ℝ) : ℝ) : ℂ) • v k :=
    fun k => by
      have h := totalSpin_two_mulVec_ladders n hdis.symm (i := K - k)
        (hBK.symm ▸ Nat.sub_le _ _) k
      rwa [hA, ← ladders_comm n hdis] at h
  have hind : LinearIndependent ℂ v := by
    refine Module.End.eigenvectors_linearIndependent' (totalSpin n A 2).mulVecLin
      (fun k : Fin (K + 1) => ((a - (k : ℕ) : ℝ) : ℂ)) (fun k l h => ?_) v fun k => ?_
    · have := Complex.ofReal_injective h
      exact Fin.ext (by exact_mod_cast (sub_right_injective this))
    · refine ⟨Module.End.mem_eigenspace_iff.2 ?_,
        ladders_ne_zero n hdis (hk k) (hBK.symm ▸ Nat.sub_le _ _)⟩
      rw [mulVecLin_apply]
      exact hzA k
  set z : Fin K → Config (fun _ : Λ => Fin (n + 1)) → ℂ := fun j => ladders n A B j (K - 1 - j)
    with hz
  set R := totalRaise n A + totalRaise n B with hR
  -- raising maps them into a space of smaller dimension
  have hmaps : ∀ k, R.mulVecLin (v k) ∈ Submodule.span ℂ (Set.range z) := fun k => by
    rw [mulVecLin_apply]
    exact totalRaise_mulVec_ladders_mem n hdis hK.symm hBK (hk k)
  obtain ⟨g, hg, hg0⟩ : ∃ g : Fin (K + 1) → ℂ, (∑ k, g k • R.mulVecLin (v k)) = 0 ∧ g ≠ 0 := by
    have hdep : ¬LinearIndependent ℂ fun k => (⟨R.mulVecLin (v k), hmaps k⟩ :
        Submodule.span ℂ (Set.range z)) := by
      intro h
      have h1 := h.fintype_card_le_finrank
      have h2 := finrank_range_le_card (R := ℂ) z
      rw [Set.finrank, Fintype.card_fin] at h2
      rw [Fintype.card_fin] at h1
      omega
    obtain ⟨g, hg, k, hk⟩ := Fintype.not_linearIndependent_iff.1 hdep
    refine ⟨g, ?_, fun h => hk (congrFun h k)⟩
    have := congrArg Subtype.val hg
    simpa using this
  set φ := ∑ k, g k • v k with hφ
  have hφ0 : φ ≠ 0 := fun h => hg0 (funext (Fintype.linearIndependent_iff.1 hind g h))
  have hlin : ∀ (M : SpinOp Λ n) (c : ℂ), (∀ k, M *ᵥ v k = c • v k) → M *ᵥ φ = c • φ := by
    intro M c h
    rw [hφ, mulVec_sum, smul_sum]
    exact sum_congr rfl fun k _ => by rw [mulVec_smul, h, smul_comm]
  have hAφ := hlin _ _ hsqA
  have hBφ := hlin _ _ hsqB
  have hsum : ∀ b, totalSpin n univ b = totalSpin n A b + totalSpin n B b := fun b =>
    (sum_add_sum_compl A _).symm
  have hzφ : totalSpin n univ 2 *ᵥ φ = 0 := by
    have h := hlin (totalSpin n univ 2) 0 fun k => by
      have h0 : (a - (k : ℕ)) + (a - ((K - k : ℕ) : ℝ)) = 0 := by
        have h2 : (K : ℝ) = 2 * a := by
          rw [hK, ha, Nat.cast_mul]
          ring
        rw [Nat.cast_sub (hk k)]
        linear_combination -h2
      rw [hsum, add_mulVec, hzA, hzB, ← add_smul,
        ← Complex.ofReal_add, h0, Complex.ofReal_zero]
    rwa [zero_smul] at h
  have hRφ : totalRaise n univ *ᵥ φ = 0 := by
    have h : totalRaise n univ = R := by
      rw [hR, totalRaise, hsum, hsum, totalRaise, totalRaise, smul_add]
      abel
    rw [h, hφ, mulVec_sum, ← hg]
    exact sum_congr rfl fun k _ => by rw [mulVec_smul, mulVecLin_apply]
  refine ⟨φ, hφ0, hAφ, hBφ, ?_, hzφ⟩
  rw [totalSpinSq_eq_lower_mul_raise, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    hRφ, hzφ, mulVec_zero, mulVec_zero, add_zero, add_zero]

end PhysicsMath.CondensedMatter.QuantumSpins
