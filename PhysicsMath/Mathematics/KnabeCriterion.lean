module

public import Mathlib.Algebra.Field.ZMod
public import PhysicsMath.Mathematics.SectorMinimum

/-!
# Knabe's criterion for the gap of a ring of projections

Let `P i` be orthogonal projections on the bonds `i` of a ring such that the projections of bonds
that are not neighbours commute, and let `h i = P i + ⋯ + P (i + n - 1)` be the sum over `n`
consecutive bonds of a ring of more than `n` bonds. If every `h i` satisfies `h i² ≥ ε h i`, then
the sum `H = ∑ P i` over the whole ring satisfies `H² ≥ n/(n-1) (ε - 1/n) H`. So a gap `ε > 1/n`
of a finite piece gives a gap of every ring, uniformly in its length.

No physical assumption is used.

## Main results
- `posSemidef_knabe`: the criterion
- `eq_zero_or_le_of_posSemidef_sq_sub`: `0 ≤ H` and `H² ≥ γ H` leave no eigenvalue in `(0, γ)`
- `le_quadForm_of_posSemidef_sq_sub`: and `⟨ψ, H ψ⟩ ≥ γ ⟨ψ, ψ⟩` for `ψ` orthogonal to the kernel
- `exists_eigenvalue_of_quadForm_le`: a trial vector orthogonal to the kernel gives an eigenvalue

## References
- S. Knabe, *Energy gaps and elementary excitations for certain VBS-quantum antiferromagnets*,
  J. Stat. Phys. 52, 627 (1988)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder InnerProductSpace

namespace PhysicsMath.Mathematics

variable {m : Type*} [Fintype m]

/-! ### The criterion -/

/-- A translation of `ZMod N` by `e ≠ 0` does not map the `n < N` points `0, …, n - 1` into
themselves. -/
private theorem exists_natCast_add_ne {N n : ℕ} [NeZero N] (hn : 0 < n) (hN : n < N)
    {e : ZMod N} (he : e ≠ 0) : ∃ k < n, ∀ l < n, (l : ZMod N) ≠ k + e := by
  obtain ⟨m, hm, rfl⟩ : ∃ m, m < N ∧ (m : ZMod N) = e :=
    ⟨e.val, e.val_lt, ZMod.natCast_zmod_val e⟩
  have hm0 : m ≠ 0 := fun h => he (by rw [h, Nat.cast_zero])
  have key : ∀ k, k < n → n ≤ k + m → k + m < N →
      ∃ k < n, ∀ l < n, (l : ZMod N) ≠ k + (m : ZMod N) := by
    intro k hk h1 h2
    refine ⟨k, hk, fun l hl h => ?_⟩
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (hl.trans hN),
      Nat.mod_eq_of_lt h2] at h
    omega
  rcases le_total m (N - n) with h | h
  · exact key (n - 1) (by omega) (by omega) (by omega)
  · exact key (N - 1 - m) (by omega) (by omega) (by omega)

/-- The pairs `(k, l)` of positions in a window of `n` bonds with `l - k = e`. -/
private def windowPairs {N : ℕ} (n : ℕ) (e : ZMod N) : Finset (ℕ × ℕ) :=
  {p ∈ range n ×ˢ range n | (p.2 : ZMod N) - p.1 = e}

private theorem mem_windowPairs {N n : ℕ} {e : ZMod N} {p : ℕ × ℕ} :
    p ∈ windowPairs n e ↔ (p.1 < n ∧ p.2 < n) ∧ (p.2 : ZMod N) - p.1 = e := by
  rw [windowPairs, mem_filter, mem_product, mem_range, mem_range]

private theorem card_windowPairs_neg {N n : ℕ} (e : ZMod N) :
    #(windowPairs n (-e)) = #(windowPairs n e) := by
  refine card_equiv (Equiv.prodComm ℕ ℕ) fun p => ?_
  rw [mem_windowPairs, mem_windowPairs, and_comm (a := p.1 < n), ← neg_inj, neg_sub, neg_neg]
  rfl

private theorem card_windowPairs_zero {N n : ℕ} (hN : n < N) :
    #(windowPairs n (0 : ZMod N)) = n := by
  have h : windowPairs n (0 : ZMod N) = (range n).image fun k => (k, k) := by
    ext p
    rw [mem_windowPairs, mem_image]
    constructor
    · rintro ⟨hp, h⟩
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (hp.2.trans hN),
        Nat.mod_eq_of_lt (hp.1.trans hN)] at h
      exact ⟨p.1, mem_range.2 hp.1, Prod.ext rfl h.symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨mem_range.1 hk, mem_range.1 hk⟩, sub_self _⟩
  rw [h, card_image_of_injective _ fun _ _ h => (Prod.ext_iff.1 h).1, card_range]

private theorem card_windowPairs_le {N n : ℕ} [NeZero N] (hn : 0 < n) (hN : n < N) {e : ZMod N}
    (he : e ≠ 0) : #(windowPairs n e) ≤ n - 1 := by
  obtain ⟨k, hk, hk'⟩ := exists_natCast_add_ne hn hN he
  have : #(windowPairs n e) ≤ #((range n).erase k) := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp q hq h => ?_
    · rw [mem_coe, mem_windowPairs] at hp
      rw [mem_coe, mem_erase, mem_range]
      refine ⟨fun h => hk' p.2 hp.1.2 ?_, hp.1.1⟩
      rw [← h, ← hp.2, add_sub_cancel]
    · rw [mem_coe, mem_windowPairs] at hp hq
      have h2 : (p.2 : ZMod N) = q.2 := by
        rw [sub_eq_iff_eq_add.1 hp.2, sub_eq_iff_eq_add.1 hq.2, h]
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (hp.1.2.trans hN),
        Nat.mod_eq_of_lt (hq.1.2.trans hN)] at h2
      exact Prod.ext h h2
  rwa [card_erase_of_mem (mem_range.2 hk), card_range] at this

private theorem card_windowPairs_one {N n : ℕ} [NeZero N] (hn : 2 ≤ n) (hN : n < N) :
    #(windowPairs n (1 : ZMod N)) = n - 1 := by
  have : Fact (1 < N) := ⟨by omega⟩
  refine le_antisymm (card_windowPairs_le (by omega) hN one_ne_zero) ?_
  have : #(range (n - 1)) ≤ #(windowPairs n (1 : ZMod N)) := by
    refine card_le_card_of_injOn (fun k => (k, k + 1)) (fun k hk => ?_)
      fun _ _ _ _ h => (Prod.ext_iff.1 h).1
    rw [mem_coe, mem_range] at hk
    rw [mem_coe, mem_windowPairs, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    refine ⟨⟨?_, ?_⟩, rfl⟩ <;> dsimp only <;> omega
  rwa [card_range] at this

/-- **Knabe's criterion**: if every sum of `n` consecutive projections of a ring of more than `n`
bonds satisfies `h² ≥ ε h`, then the sum over the ring satisfies
`H² ≥ n/(n-1) (ε - 1/n) H`. -/
theorem posSemidef_knabe {N n : ℕ} [NeZero N] (hn : 2 ≤ n) (hN : n < N)
    (P : ZMod N → Matrix m m ℂ) (hH : ∀ i, (P i).IsHermitian) (hI : ∀ i, P i * P i = P i)
    (hc : ∀ i j, j ≠ i + 1 → i ≠ j + 1 → Commute (P i) (P j)) {ε : ℝ}
    (hgap : ∀ i, ((∑ k ∈ range n, P (i + k)) * (∑ k ∈ range n, P (i + k))
      - (ε : ℂ) • ∑ k ∈ range n, P (i + k)).PosSemidef) :
    ((∑ i, P i) * (∑ i, P i)
      - ((n / (n - 1) * (ε - 1 / n) : ℝ) : ℂ) • ∑ i, P i).PosSemidef := by
  classical
  have hn0 : 0 < n := by omega
  set H := ∑ i, P i with hHdef
  set Q : ZMod N → Matrix m m ℂ := fun e => ∑ i, P i * P (i + e) with hQ
  set c : ZMod N → ℕ := fun e => #(windowPairs n e) with hcdef
  have hQ0 : Q 0 = H := by simp only [hQ, add_zero, hI, hHdef]
  have hsq : H * H = ∑ e, Q e := by
    rw [hHdef, sum_mul_sum]
    simp only [hQ]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => (Equiv.sum_comp (Equiv.addLeft i) fun j => P i * P j).symm
  have hwin : ∑ i, (∑ k ∈ range n, P (i + k)) * (∑ k ∈ range n, P (i + k))
      = ∑ e, c e • Q e := by
    have h1 : ∀ k l : ℕ, ∑ i, P (i + k) * P (i + l) = Q ((l : ZMod N) - k) := by
      intro k l
      rw [hQ]
      refine Fintype.sum_equiv (Equiv.addRight (k : ZMod N)) _ _ fun i => ?_
      rw [Equiv.coe_addRight, add_assoc i (k : ZMod N), add_sub_cancel]
    simp only [sum_mul_sum]
    rw [sum_comm]
    simp only [sum_comm (s := (univ : Finset (ZMod N))), h1]
    rw [← sum_product', ← sum_fiberwise (range n ×ˢ range n) fun p => (p.2 : ZMod N) - p.1]
    refine sum_congr rfl fun e _ => ?_
    simp only [hcdef, windowPairs, ← sum_const]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]
  have hsum : ∑ i : ZMod N, ∑ k ∈ range n, P (i + k) = n • H := by
    rw [sum_comm]
    have : ∀ k : ℕ, ∑ i : ZMod N, P (i + k) = H := fun k =>
      Equiv.sum_comp (Equiv.addRight (k : ZMod N)) P
    simp only [this, sum_const, card_range]
  have hle : ∀ e, e ≠ 0 → c e ≤ n - 1 := fun e he => card_windowPairs_le hn0 hN he
  have hc0 : c 0 = n := card_windowPairs_zero hN
  have hc1 : c 1 = n - 1 := card_windowPairs_one hn hN
  have hc1' : c (-1) = n - 1 := (card_windowPairs_neg _).trans hc1
  set w : ZMod N → ℕ := fun e => if e = 0 then n else n - 1 with hw
  have hterm : ∀ e, (w e • Q e - c e • Q e).PosSemidef := by
    intro e
    have heq : c e = w e → (w e • Q e - c e • Q e).PosSemidef := fun h => by
      rw [h, sub_self]
      exact PosSemidef.zero
    rcases eq_or_ne e 0 with rfl | h0
    · exact heq (by simp [hw, hc0])
    rcases eq_or_ne e 1 with rfl | h1
    · exact heq (by simp only [hw, ite_eq_right h0, hc1])
    rcases eq_or_ne e (-1) with rfl | h2
    · exact heq (by simp only [hw, ite_eq_right h0, hc1'])
    have hce : c e ≤ w e := by simp only [hw, ite_eq_right h0]; exact hle e h0
    have hQpos : (Q e).PosSemidef := by
      refine posSemidef_sum _ fun i _ => ?_
      have hcom : Commute (P i) (P (i + e)) := by
        refine hc _ _ (fun h => h1 (add_left_cancel h)) fun h => h2 ?_
        rw [add_assoc] at h
        exact eq_neg_of_add_eq_zero_left (left_eq_add.1 h)
      have hX : (P i * P (i + e)).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_mul, (hH _).eq, (hH _).eq, hcom.eq]
      have hXX : P i * P (i + e) * (P i * P (i + e)) = P i * P (i + e) :=
        IsIdempotentElem.mul_of_commute hcom (hI _) (hI _)
      have h := posSemidef_conjTranspose_mul_self (P i * P (i + e))
      rwa [hX.eq, hXX] at h
    have : w e • Q e - c e • Q e = (w e - c e) • Q e := by
      rw [sub_nsmul (Q e) hce, sub_eq_add_neg]
    rw [this]
    exact hQpos.smul (Nat.zero_le _)
  have hw' : ∑ e, w e • Q e = (n - 1) • (H * H) + H := by
    have : ∀ e, w e • Q e = (n - 1) • Q e + if e = 0 then Q 0 else 0 := by
      intro e
      rcases eq_or_ne e 0 with rfl | h
      · simp only [hw, ite_true]
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      · simp only [hw, ite_eq_right h, add_zero]
    simp only [this, sum_add_distrib, sum_ite_eq' univ (0 : ZMod N), mem_univ, ite_true, ← smul_sum,
      hsq, hQ0]
  have htot := (posSemidef_sum univ fun e _ => hterm e).add
    (posSemidef_sum univ fun i _ => hgap i)
  rw [sum_sub_distrib, sum_sub_distrib, ← smul_sum, hw', ← hwin, hsum] at htot
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hfinal : H * H - ((n / (n - 1) * (ε - 1 / n) : ℝ) : ℂ) • H
      = (((n - 1 : ℝ))⁻¹ : ℝ) • (((n - 1) • (H * H) + H
          - ∑ i, (∑ k ∈ range n, P (i + k)) * (∑ k ∈ range n, P (i + k)))
        + (∑ i, (∑ k ∈ range n, P (i + k)) * (∑ k ∈ range n, P (i + k))
          - (ε : ℂ) • (n • H))) := by
    have h1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have h2 : (n : ℂ) - 1 ≠ 0 := by
      have := Complex.ofReal_ne_zero.2 hn1.ne'
      push_cast at this
      exact this
    have h3 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
    rw [sub_add_sub_cancel, ← Complex.coe_smul, ← Nat.cast_smul_eq_nsmul ℂ (n - 1),
      ← Nat.cast_smul_eq_nsmul ℂ n, h1]
    push_cast
    match_scalars <;> field_simp
    ring
  rw [hfinal]
  exact htot.smul (inv_nonneg.2 hn1.le)

/-! ### The spectrum -/

variable {M : Matrix m m ℂ} {γ : ℝ}

/-- A nonnegative matrix with `M² ≥ γ M` has no eigenvalue in `(0, γ)`. -/
theorem eq_zero_or_le_of_posSemidef_sq_sub (hM : M.PosSemidef)
    (h : (M * M - (γ : ℂ) • M).PosSemidef) {μ : ℝ} {v : m → ℂ} (hv : v ≠ 0)
    (hμ : M *ᵥ v = (μ : ℂ) • v) : μ = 0 ∨ γ ≤ μ := by
  have hpos := sqNorm_pos hv
  have h0 : 0 ≤ μ := by
    have := hM.re_dotProduct_nonneg v
    change 0 ≤ quadForm M v at this
    rw [quadForm_of_mulVec_eq hμ] at this
    exact nonneg_of_mul_nonneg_left this hpos
  have h1 : 0 ≤ (μ * μ - γ * μ) * sqNorm v := by
    have := h.re_dotProduct_nonneg v
    change 0 ≤ quadForm _ v at this
    have e : (M * M - (γ : ℂ) • M) *ᵥ v = ((μ * μ - γ * μ : ℝ) : ℂ) • v := by
      rw [sub_mulVec, smul_mulVec, ← mulVec_mulVec, hμ, mulVec_smul, hμ, smul_smul, smul_smul,
        ← sub_smul]
      push_cast
      rfl
    rwa [quadForm_of_mulVec_eq e] at this
  have h2 : 0 ≤ μ * (μ - γ) := by
    have := nonneg_of_mul_nonneg_left h1 hpos
    linarith
  rcases h0.eq_or_lt with h3 | h3
  · exact Or.inl h3.symm
  · exact Or.inr (sub_nonneg.1 (nonneg_of_mul_nonneg_right h2 h3))

/-- The expansion of a vector and of its energy in an eigenbasis. -/
private theorem exists_eigen_expansion (hM : M.IsHermitian) (ψ : m → ℂ) :
    ∃ (μ : m → ℝ) (e : m → m → ℂ) (c : m → ℂ), (∀ i, e i ≠ 0) ∧ (∀ i, M *ᵥ e i = (μ i : ℂ) • e i)
      ∧ (∀ i, c i = star (e i) ⬝ᵥ ψ) ∧ sqNorm ψ = ∑ i, ‖c i‖ ^ 2
      ∧ quadForm M ψ = ∑ i, μ i * ‖c i‖ ^ 2 := by
  classical
  set b := hM.eigenvectorBasis with hb
  have heig : ∀ i, M *ᵥ (b i).ofLp = (hM.eigenvalues i : ℂ) • (b i).ofLp := fun i => by
    rw [hM.mulVec_eigenvectorBasis, Complex.coe_smul]
  set x : EuclideanSpace ℂ m := WithLp.toLp 2 ψ with hx
  have hc : ∀ i, ⟪b i, x⟫_ℂ = star (b i).ofLp ⬝ᵥ ψ := fun i => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  refine ⟨hM.eigenvalues, fun i => (b i).ofLp, fun i => ⟪b i, x⟫_ℂ,
    fun i h => b.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero 2).1 h), heig, hc, ?_, ?_⟩
  · rw [b.sum_sq_norm_inner_right, EuclideanSpace.norm_sq_eq, sqNorm_eq_sum]
    exact sum_congr rfl fun i _ => Complex.normSq_eq_norm_sq _
  · have hinner : quadForm M ψ = (⟪x, WithLp.toLp 2 (M *ᵥ ψ)⟫_ℂ).re := by
      rw [quadForm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner, ← b.sum_inner_mul_inner, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    have h : ⟪b i, WithLp.toLp 2 (M *ᵥ ψ)⟫_ℂ = (hM.eigenvalues i : ℂ) * ⟪b i, x⟫_ℂ := by
      have h1 : star (b i).ofLp ᵥ* M = (hM.eigenvalues i : ℂ) • star (b i).ofLp := by
        have := congrArg star (heig i)
        rwa [star_mulVec, hM.eq, star_smul, Complex.star_def, Complex.conj_ofReal] at this
      rw [hc, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct_mulVec, h1,
        smul_dotProduct, smul_eq_mul]
    rw [h, mul_left_comm, ← inner_conj_symm x, Complex.conj_mul', Complex.re_ofReal_mul,
      ← Complex.ofReal_pow, Complex.ofReal_re]

/-- A nonnegative matrix with `M² ≥ γ M` satisfies `⟨ψ, M ψ⟩ ≥ γ ⟨ψ, ψ⟩` on the orthogonal
complement of its kernel. -/
theorem le_quadForm_of_posSemidef_sq_sub (hM : M.PosSemidef)
    (h : (M * M - (γ : ℂ) • M).PosSemidef) {ψ : m → ℂ}
    (hψ : ∀ v, M *ᵥ v = 0 → star v ⬝ᵥ ψ = 0) : γ * sqNorm ψ ≤ quadForm M ψ := by
  obtain ⟨μ, e, c, he, heig, hc, hnorm, hform⟩ := exists_eigen_expansion hM.isHermitian ψ
  rw [hnorm, hform, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases eq_zero_or_le_of_posSemidef_sq_sub hM h (he i) (heig i) with h0 | h0
  · have : c i = 0 := by
      rw [hc]
      exact hψ _ (by rw [heig, h0, Complex.ofReal_zero, zero_smul])
    simp [this]
  · exact mul_le_mul_of_nonneg_right h0 (sq_nonneg _)

/-- **The variational principle above the kernel**: a nonzero vector orthogonal to the kernel with
energy at most `E` gives an eigenvalue other than `0` that is at most `E`. -/
theorem exists_eigenvalue_of_quadForm_le (hM : M.IsHermitian) {ψ : m → ℂ} (h0 : ψ ≠ 0)
    (hψ : ∀ v, M *ᵥ v = 0 → star v ⬝ᵥ ψ = 0) {E : ℝ} (hE : quadForm M ψ ≤ E * sqNorm ψ) :
    ∃ (μ : ℝ) (v : m → ℂ), v ≠ 0 ∧ M *ᵥ v = (μ : ℂ) • v ∧ μ ≠ 0 ∧ μ ≤ E := by
  obtain ⟨μ, e, c, he, heig, hc, hnorm, hform⟩ := exists_eigen_expansion hM ψ
  by_contra hcon
  push Not at hcon
  have hcase : ∀ i, c i = 0 ∨ E < μ i := by
    intro i
    by_cases h : μ i = 0
    · left
      rw [hc]
      exact hψ _ (by rw [heig, h, Complex.ofReal_zero, zero_smul])
    · exact Or.inr (hcon _ _ (he i) (heig i) h)
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra h
    push Not at h
    have : sqNorm ψ = 0 := by simp [hnorm, h]
    exact (sqNorm_pos h0).ne' this
  refine hE.not_gt ?_
  rw [hnorm, hform, mul_sum]
  refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩
  · rcases hcase j with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_right h.le (sq_nonneg _)
  · exact mul_lt_mul_of_pos_right ((hcase i).resolve_left hi) (pow_pos (norm_pos_iff.2 hi) 2)

end PhysicsMath.Mathematics
