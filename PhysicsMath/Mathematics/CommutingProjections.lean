module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Two inequalities for commuting orthogonal projections

Identities and estimates for operators on a complex Hilbert space. No physical assumption is used.
They are the two steps of Pickl's method for mean-field limits, without reference to particles.

## Main results
- `re_inner_commutator_evolution`: the rate of change of `⟨u, Q u⟩` when `u` evolves with `K` and
  `Q` with `G`
- `norm_sum_inner_sub_le`: the estimate of a sum of two-body terms by `‖(1 - p) ψ‖²`
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Let `u' = -(i/ħ) K u` and `Q' = -(i/ħ) [G, Q]`, and let `K - G = R + A` with `R` commuting
with `Q`. Then `d/dt ⟨u, Q u⟩ = -(2/ħ) Im ⟨(1 - Q) u, A Q u⟩`. -/
theorem re_inner_commutator_evolution {K G Q R A : E →L[ℂ] E} (ħ : ℝ) (hK : IsSelfAdjoint K)
    (hG : IsSelfAdjoint G) (hQ : IsSelfAdjoint Q) (hA : IsSelfAdjoint A) (hRQ : Commute R Q)
    (hKG : K - G = R + A) {P : E →L[ℂ] E} {u : E} (hPQ : P u + Q u = u) :
    (⟪u, ((-(Complex.I / ħ)) • (G * Q - Q * G)) u + Q ((-(Complex.I / ħ)) • K u)⟫_ℂ
        + ⟪(-(Complex.I / ħ)) • K u, Q u⟫_ℂ).re
      = -(2 / ħ) * (⟪P u, A (Q u)⟫_ℂ).im := by
  set c : ℂ := -(Complex.I / ħ) with hc
  have hcc : conj c = -c := by
    rw [hc, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
    ring
  have symm : ∀ {T : E →L[ℂ] E}, IsSelfAdjoint T → ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ :=
    fun hT x y => hT.isSymmetric x y
  have hR : IsSelfAdjoint R := by
    have h : R = K - G - A := by rw [hKG, add_sub_cancel_right]
    rw [h]
    exact (hK.sub hG).sub hA
  have hKu : K u = G u + R u + A u := by
    have h := DFunLike.congr_fun hKG u
    rw [_root_.sub_apply, _root_.add_apply] at h
    rw [add_assoc, ← h, add_sub_cancel]
  set z := ⟪Q u, A u⟫_ℂ with hz
  have hmain : ⟪u, (c • (G * Q - Q * G)) u + Q (c • K u)⟫_ℂ + ⟪c • K u, Q u⟫_ℂ
      = c * (z - conj z) := by
    have e1 : ⟪K u, Q u⟫_ℂ = ⟪G u, Q u⟫_ℂ + ⟪R u, Q u⟫_ℂ + ⟪A u, Q u⟫_ℂ := by
      rw [hKu, inner_add_left, inner_add_left]
    have e2 : ⟪u, Q (K u)⟫_ℂ = ⟪u, Q (G u)⟫_ℂ + ⟪u, Q (R u)⟫_ℂ + z := by
      rw [hKu, map_add, map_add, inner_add_right, inner_add_right, ← symm hQ u (A u)]
    have e3 : ⟪R u, Q u⟫_ℂ = ⟪u, Q (R u)⟫_ℂ := by
      have h : Q (R u) = R (Q u) := (DFunLike.congr_fun hRQ.eq u).symm
      rw [symm hR, h]
    have e4 : ⟪G u, Q u⟫_ℂ = ⟪u, G (Q u)⟫_ℂ := symm hG _ _
    have e5 : ⟪A u, Q u⟫_ℂ = conj z := (inner_conj_symm _ _).symm
    rw [_root_.smul_apply, _root_.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_smul,
      inner_add_right, inner_smul_right, inner_smul_right, inner_smul_left, hcc, inner_sub_right,
      e1, e2, e3, e4, e5]
    ring
  have hzim : z.im = -(⟪P u, A (Q u)⟫_ℂ).im := by
    have h2 : z = ⟪Q u, A (P u)⟫_ℂ + ⟪Q u, A (Q u)⟫_ℂ := by
      rw [hz, ← inner_add_right, ← map_add, hPQ]
    have h3 : (⟪Q u, A (Q u)⟫_ℂ).im = 0 := by
      have h := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (Q u) (A (Q u)))
      rw [Complex.conj_im, symm hA] at h
      linarith
    have h4 : ⟪Q u, A (P u)⟫_ℂ = conj ⟪P u, A (Q u)⟫_ℂ := by
      rw [inner_conj_symm, symm hA]
    rw [h2, Complex.add_im, h3, add_zero, h4, Complex.conj_im]
  have h5 : (c * (z - conj z)).re = 2 / ħ * z.im := by
    have h : c = ((-(1 / ħ) : ℝ) : ℂ) * Complex.I := by
      rw [hc]
      push_cast
      ring
    rw [Complex.sub_conj, h, mul_mul_mul_comm, Complex.I_mul_I, mul_neg_one,
      ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
    ring
  rw [hmain, h5, hzim]
  ring

/-- Let `p` and `P k`, `k ∈ s`, be commuting orthogonal projections, `W k` self-adjoint operators of
norm at most `M` that commute with the projections `P l`, `l ≠ k`, and let `V` be an operator with
`P k W k P k = V P k`. If `‖(1 - p) ψ‖ = ‖(1 - P k) ψ‖ = β` and `n` is the number of elements of
`s`, then `|∑_k ⟨p ψ, (W k - V) (1 - p) ψ⟩| ≤ n M (3 β² + 1/(2n))`. -/
theorem norm_sum_inner_sub_le {κ : Type*} [DecidableEq κ] {s : Finset κ} (hs : s.Nonempty)
    {p V : E →L[ℂ] E} {P W : κ → E →L[ℂ] E} {ψ : E} {M β : ℝ} (hM : 0 ≤ M) (hψ : ‖ψ‖ ≤ 1)
    (hp : IsStarProjection p) (hP : ∀ k ∈ s, IsStarProjection (P k))
    (hWs : ∀ k ∈ s, IsSelfAdjoint (W k)) (hW : ∀ k ∈ s, ∀ v, ‖W k v‖ ≤ M * ‖v‖)
    (hV : ∀ v, ‖V v‖ ≤ M * ‖v‖) (hpβ : ‖(1 - p) ψ‖ = β) (hPβ : ∀ k ∈ s, ‖(1 - P k) ψ‖ = β)
    (hpP : ∀ k ∈ s, Commute p (P k))
    (hPP : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → Commute (P k) (P l))
    (hWP : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → Commute (W k) (P l)) (hWp : ∀ k ∈ s, Commute V (P k))
    (hkey : ∀ k ∈ s, P k * W k * P k = V * P k) :
    ‖∑ k ∈ s, ⟪p ψ, (W k - V) ((1 - p) ψ)⟫_ℂ‖
      ≤ s.card * (M * (3 * β ^ 2 + 1 / (2 * s.card))) := by
  have symm : ∀ {T : E →L[ℂ] E}, IsSelfAdjoint T → ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ :=
    fun hT x y => hT.isSymmetric x y
  have le_norm : ∀ {T : E →L[ℂ] E}, IsStarProjection T → ∀ v, ‖T v‖ ≤ ‖v‖ := fun hT v =>
    (ContinuousLinearMap.le_of_opNorm_le _ hT.norm_le v).trans_eq (one_mul _)
  have idem : ∀ {T : E →L[ℂ] E}, IsStarProjection T → ∀ v, T (T v) = T v := fun hT v =>
    DFunLike.congr_fun hT.isIdempotentElem.eq v
  have comm : ∀ {S T : E →L[ℂ] E}, Commute S T → ∀ v, S (T v) = T (S v) := fun h v =>
    DFunLike.congr_fun h.eq v
  have hsum : ∀ (T : E →L[ℂ] E) v, T v + (1 - T) v = v := fun T v => by
    rw [_root_.sub_apply, one_apply_eq_self, add_sub_cancel]
  have hQQ : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → Commute (1 - P k) (1 - P l) := fun k hk l hl hkl =>
    ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hPP k hk l hl hkl)))
  set q : E →L[ℂ] E := 1 - p with hq
  set Q : κ → E →L[ℂ] E := fun k => 1 - P k with hQ
  have hQp : ∀ k ∈ s, IsStarProjection (Q k) := fun k hk => (hP k hk).one_sub
  set Φ : E := ∑ k ∈ s, Q k (W k (P k (p ψ))) with hΦ
  -- the decomposition of each term
  have hterm : ∀ k ∈ s, ⟪p ψ, (W k - V) (q ψ)⟫_ℂ
      = ⟪Q k (p ψ), (W k - V) (q ψ)⟫_ℂ + ⟪Q k (W k (P k (p ψ))), q ψ⟫_ℂ := by
    intro k hk
    have hsplit : ⟪p ψ, (W k - V) (q ψ)⟫_ℂ
        = ⟪P k (p ψ), (W k - V) (q ψ)⟫_ℂ + ⟪Q k (p ψ), (W k - V) (q ψ)⟫_ℂ := by
      rw [← inner_add_left, hsum]
    have hpp : ⟪P k (p ψ), (W k - V) (P k (q ψ))⟫_ℂ = 0 := by
      have h2 : P k (W k (P k (q ψ))) = V (P k (q ψ)) := DFunLike.congr_fun (hkey k hk) (q ψ)
      have h3 : P k (V (P k (q ψ))) = V (P k (q ψ)) := by
        rw [← comm (hWp k hk), idem (hP k hk)]
      rw [symm (hP k hk).isSelfAdjoint, _root_.sub_apply, map_sub, h2, h3, sub_self,
        inner_zero_right]
    have hpq : ⟪P k (p ψ), (W k - V) (Q k (q ψ))⟫_ℂ = ⟪Q k (W k (P k (p ψ))), q ψ⟫_ℂ := by
      have h2 : ⟪P k (p ψ), V (Q k (q ψ))⟫_ℂ = 0 := by
        have h : P k (Q k (q ψ)) = 0 := by
          change P k ((1 - P k) (q ψ)) = 0
          rw [_root_.sub_apply, one_apply_eq_self, map_sub, idem (hP k hk), sub_self]
        rw [symm (hP k hk).isSelfAdjoint, ← comm (hWp k hk), h, map_zero, inner_zero_right]
      have h3 : ⟪P k (p ψ), W k (Q k (q ψ))⟫_ℂ = ⟪Q k (W k (P k (p ψ))), q ψ⟫_ℂ := by
        rw [← symm (hWs k hk), ← symm (hQp k hk).isSelfAdjoint]
      rw [_root_.sub_apply, inner_sub_right, h2, h3, sub_zero]
    have hsum2 : (W k - V) (q ψ) = (W k - V) (P k (q ψ)) + (W k - V) (Q k (q ψ)) := by
      rw [← map_add, hsum]
    rw [hsplit, add_comm]
    congr 1
    conv_lhs => rw [hsum2]
    rw [inner_add_right, hpp, hpq, zero_add]
  -- the first part
  have hfirst : ∀ k ∈ s, ‖⟪Q k (p ψ), (W k - V) (q ψ)⟫_ℂ‖ ≤ 2 * M * β ^ 2 := by
    intro k hk
    have hβ : 0 ≤ β := hpβ ▸ norm_nonneg _
    have h2 : ‖Q k (p ψ)‖ ≤ β := by
      have h : Q k (p ψ) = p (Q k ψ) :=
        comm ((Commute.one_left p).sub_left (hpP k hk).symm) ψ
      rw [h]
      exact (le_norm hp _).trans (hPβ k hk).le
    have h3 : ‖(W k - V) (q ψ)‖ ≤ 2 * M * β := by
      rw [_root_.sub_apply]
      refine (norm_sub_le _ _).trans ?_
      have h4 := hW k hk (q ψ)
      have h5 := hV (q ψ)
      rw [hpβ] at h4 h5
      linarith
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul h2 h3 (norm_nonneg _) hβ).trans_eq ?_
    ring
  -- the norm of `Φ`
  have ha : ∀ k ∈ s, ‖W k (P k (p ψ))‖ ≤ M := fun k hk =>
    (hW k hk _).trans (mul_le_of_le_one_right hM
      ((le_norm (hP k hk) _).trans ((le_norm hp _).trans hψ)))
  have hql : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → ‖Q l (W k (P k (p ψ)))‖ ≤ M * β := by
    intro k hk l hl hkl
    have h1 : Commute (Q l) (W k) := (Commute.one_left _).sub_left (hWP k hk l hl hkl).symm
    have h2 : Commute (Q l) (P k) := (Commute.one_left _).sub_left (hPP l hl k hk (Ne.symm hkl))
    have h3 : Commute (Q l) p := (Commute.one_left _).sub_left (hpP l hl).symm
    rw [comm h1, comm h2, comm h3]
    refine (hW k hk _).trans (mul_le_mul_of_nonneg_left ?_ hM)
    exact (le_norm (hP k hk) _).trans ((le_norm hp _).trans (hPβ l hl).le)
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hΦn : ‖Φ‖ ^ 2 ≤ s.card * M ^ 2 + (s.card : ℝ) ^ 2 * (M * β) ^ 2 := by
    have h2 : ‖Φ‖ ^ 2 = ∑ k ∈ s, ∑ l ∈ s,
        (⟪Q k (W k (P k (p ψ))), Q l (W l (P l (p ψ)))⟫_ℂ).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hΦ, sum_inner]
      simp only [inner_sum, map_sum, RCLike.re_to_complex]
    have h3 : ∀ k ∈ s, ∀ l ∈ s,
        (⟪Q k (W k (P k (p ψ))), Q l (W l (P l (p ψ)))⟫_ℂ).re
          ≤ (if k = l then M ^ 2 else 0) + (M * β) ^ 2 := by
      intro k hk l hl
      refine (Complex.re_le_norm _).trans ?_
      by_cases hkl : k = l
      · subst hkl
        rw [ite_eq_left rfl]
        refine (norm_inner_le_norm _ _).trans ?_
        have h4 := (le_norm (hQp k hk) _).trans (ha k hk)
        rw [sq M]
        exact (mul_le_mul h4 h4 (norm_nonneg _) hM).trans (le_add_of_nonneg_right (sq_nonneg _))
      · have h4 := hql k hk l hl hkl
        have h5 := hql l hl k hk (Ne.symm hkl)
        rw [ite_eq_right hkl, zero_add, symm (hQp k hk).isSelfAdjoint,
          comm (hQQ k hk l hl hkl), ← symm (hQp l hl).isSelfAdjoint, sq]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul h4 h5 (norm_nonneg _)
          ((norm_nonneg _).trans h4))
    rw [h2]
    refine (Finset.sum_le_sum fun k hk => Finset.sum_le_sum (h3 k hk)).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite_mem, Finset.inter_self]
    ring
  -- assembling
  have htot : ∑ k ∈ s, ⟪p ψ, (W k - V) (q ψ)⟫_ℂ
      = ∑ k ∈ s, ⟪Q k (p ψ), (W k - V) (q ψ)⟫_ℂ + ⟪Φ, q ψ⟫_ℂ := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hΦ, sum_inner]
  have hbound : ‖∑ k ∈ s, ⟪p ψ, (W k - V) (q ψ)⟫_ℂ‖
      ≤ s.card * (2 * M * β ^ 2) + ‖Φ‖ * β := by
    rw [htot]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hfirst).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    · rw [← hpβ]
      exact norm_inner_le_norm _ _
  have hΦβ : ‖Φ‖ * β ≤ s.card * (M * (β ^ 2 + 1 / (2 * s.card))) := by
    have hβ : 0 ≤ β := hpβ ▸ norm_nonneg _
    have h0 : 0 ≤ (s.card : ℝ) * (M * (β ^ 2 + 1 / (2 * s.card))) := by positivity
    refine (pow_le_pow_iff_left₀ (mul_nonneg (norm_nonneg _) hβ) h0 two_ne_zero).1 ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right hΦn (sq_nonneg β)).trans ?_
    have e : ((s.card : ℝ) * (M * (β ^ 2 + 1 / (2 * s.card)))) ^ 2
        = (s.card * M ^ 2 + (s.card : ℝ) ^ 2 * (M * β) ^ 2) * β ^ 2 + (M / 2) ^ 2 := by
      have := hn.ne'
      field_simp
      ring
    rw [e]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine (hbound.trans (add_le_add_right hΦβ _)).trans_eq ?_
  ring

end PhysicsMath.Mathematics
