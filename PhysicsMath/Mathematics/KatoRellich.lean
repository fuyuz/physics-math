module

public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.Mathematics.Yosida

/-!
# The theorem of Kato and Rellich

If `A` is self-adjoint and `B` is symmetric, defined on the domain of `A` and bounded relative to
`A` with a relative bound `a < 1`, then `A + B` with the domain of `A` is self-adjoint. Pure
mathematics; no physical assumption is used.

## Main results
- `isSelfAdjoint_of_symmetric_of_surjective_smul`: a symmetric `T` for which `T - iμ` and `T + iμ`
  are surjective for one `μ ≠ 0` is self-adjoint
- `isSelfAdjoint_add_of_relativelyBounded`: **the theorem of Kato and Rellich**

## References
- T. Kato, *Fundamental properties of Hamiltonian operators of Schrödinger type*,
  Trans. Amer. Math. Soc. **70**, 195 (1951)
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* II, §X.2
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A symmetric operator `T` for which `T - iμ` and `T + iμ` are surjective, for one real `μ ≠ 0`,
is self-adjoint. -/
theorem isSelfAdjoint_of_symmetric_of_surjective_smul {T : H →ₗ.[ℂ] H} (hsym : T.IsFormalAdjoint T)
    {μ : ℝ} (hμ : μ ≠ 0)
    (hm : ∀ χ : H, ∃ ψ : T.domain, T ψ - (Complex.I * μ) • (ψ : H) = χ)
    (hp : ∀ χ : H, ∃ ψ : T.domain, T ψ + (Complex.I * μ) • (ψ : H) = χ) : IsSelfAdjoint T := by
  have hIμ : Complex.I * μ ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hμ)
  have hd : Dense (T.domain : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro χ hχ
    obtain ⟨ψ, hψ⟩ := hm χ
    have h0 : ⟪(ψ : H), χ⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal ψ.2 hχ
    rw [← hψ, inner_sub_right, inner_smul_right, sub_eq_zero, inner_self_eq_norm_sq_to_K] at h0
    have hreal : (⟪(ψ : H), T ψ⟫_ℂ).im = 0 := by
      refine Complex.conj_eq_iff_im.mp ?_
      rw [inner_conj_symm]
      exact hsym ψ ψ
    rw [h0] at hreal
    have hn : ‖(ψ : H)‖ = 0 := by
      simpa [← Complex.ofReal_pow, hμ] using hreal
    have hψ0 : ψ = 0 := Subtype.ext (norm_eq_zero.mp hn)
    rw [← hψ, hψ0, LinearPMap.map_zero, ZeroMemClass.coe_zero, smul_zero, sub_zero]
  have hle : T ≤ T.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hd hsym
  have hdom : T.adjoint.domain ≤ T.domain := by
    intro y hy
    set w := T.adjoint ⟨y, hy⟩ with hw
    obtain ⟨ψ, hψ⟩ := hm (w - (Complex.I * μ) • y)
    obtain ⟨x, hx⟩ := hp (y - ψ)
    have h1 : ⟪T x, y⟫_ℂ = ⟪(x : H), w⟫_ℂ := by
      have h := LinearPMap.adjoint_isFormalAdjoint hd ⟨y, hy⟩ x
      rw [← inner_conj_symm, ← h, inner_conj_symm]
    have h2 : ⟪T x, (ψ : H)⟫_ℂ
        = ⟪(x : H), w - (Complex.I * μ) • y + (Complex.I * μ) • (ψ : H)⟫_ℂ := by
      rw [hsym x ψ, ← hψ, sub_add_cancel]
    have h3 : ⟪y - (ψ : H), y - ψ⟫_ℂ = 0 := by
      nth_rw 1 [← hx]
      rw [inner_add_left, inner_sub_right, inner_smul_left, inner_sub_right, h1, h2,
        map_mul, Complex.conj_I, Complex.conj_ofReal, inner_add_right, inner_sub_right,
        inner_smul_right, inner_smul_right]
      ring
    rw [inner_self_eq_zero, sub_eq_zero] at h3
    rw [h3]
    exact ψ.2
  rw [LinearPMap.isSelfAdjoint_def]
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

/-- For a relatively bounded `B`, the equation `(A + B - iμ) x = y` has a solution `x` in the domain
of `A` if `|μ|` is large. -/
private theorem surjective_add_sub_smul {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hdom : A.domain ≤ B.domain) {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (h : ∀ ψ : A.domain, ‖B ⟨ψ, hdom ψ.2⟩‖ ≤ a * ‖A ψ‖ + b * ‖(ψ : H)‖)
    {μ : ℝ} (hμ : μ ≠ 0) (hsmall : a + b * |μ|⁻¹ < 1) (y : H) :
    ∃ x : A.domain, A x + B ⟨x, hdom x.2⟩ - (Complex.I * μ) • (x : H) = y := by
  let R : H →ₗ[ℂ] A.domain :=
    { toFun := resolventPreimage hA hμ
      map_add' := fun u v => resolventPreimage_eq hA hμ <| by
        rw [LinearPMap.map_add, Submodule.coe_add, smul_add, add_sub_add_comm,
          resolventPreimage_spec hA hμ u, resolventPreimage_spec hA hμ v]
      map_smul' := fun c u => by
        rw [RingHom.id_apply]
        refine resolventPreimage_eq hA hμ ?_
        rw [LinearPMap.map_smul, Submodule.coe_smul, smul_comm, ← smul_sub,
          resolventPreimage_spec hA hμ u] }
  let K : H →ₗ[ℂ] H := B.toFun ∘ₗ Submodule.inclusion hdom ∘ₗ R
  have hK : ∀ z, ‖K z‖ ≤ (a + b * |μ|⁻¹) * ‖z‖ := by
    intro z
    have hz : A (R z) - (Complex.I * μ) • (R z : H) = z := resolventPreimage_spec hA hμ z
    have hsq := norm_sq_sub_smul hA μ (R z)
    rw [hz] at hsq
    have h1 : ‖A (R z)‖ ≤ ‖z‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hsq]
      exact le_add_of_nonneg_right (by positivity)
    have h2 : ‖(R z : H)‖ ≤ |μ|⁻¹ * ‖z‖ := by
      have h3 : |μ| * ‖(R z : H)‖ ≤ ‖z‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [mul_pow, sq_abs, hsq]
        exact le_add_of_nonneg_left (sq_nonneg _)
      rwa [le_inv_mul_iff₀ (abs_pos.mpr hμ)]
    calc ‖K z‖ ≤ a * ‖A (R z)‖ + b * ‖(R z : H)‖ := h (R z)
      _ ≤ a * ‖z‖ + b * (|μ|⁻¹ * ‖z‖) := by gcongr
      _ = (a + b * |μ|⁻¹) * ‖z‖ := by ring
  have hq : 0 ≤ a + b * |μ|⁻¹ := by positivity
  let K' : H →L[ℂ] H := K.mkContinuous _ hK
  have hK' : ‖-K'‖ < 1 := by
    rw [norm_neg]
    exact (LinearMap.mkContinuous_norm_le _ hq _).trans_lt hsmall
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hK'
  set z : H := (↑u⁻¹ : H →L[ℂ] H) y with hz
  have huz : z + K z = y := by
    have h1 : (↑u : H →L[ℂ] H) z = y := by
      rw [hz, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    rw [hu, sub_neg_eq_add] at h1
    exact h1
  refine ⟨R z, ?_⟩
  have hR : A (R z) - (Complex.I * μ) • (R z : H) = z := resolventPreimage_spec hA hμ z
  rw [add_sub_right_comm, hR]
  exact huz

/-- **The theorem of Kato and Rellich**: let `A` be self-adjoint and `B` symmetric with
`D(A) ⊆ D(B)` and `‖B ψ‖ ≤ a ‖A ψ‖ + b ‖ψ‖` on `D(A)` for some `a < 1`. Then `A + B`, whose domain
is `D(A)`, is self-adjoint. -/
theorem isSelfAdjoint_add_of_relativelyBounded {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : B.IsFormalAdjoint B) (hdom : A.domain ≤ B.domain) {a b : ℝ} (ha : a < 1)
    (h : ∀ ψ : A.domain, ‖B ⟨ψ, hdom ψ.2⟩‖ ≤ a * ‖A ψ‖ + b * ‖(ψ : H)‖) :
    IsSelfAdjoint (A + B) := by
  set a' := max a 0
  set b' := max b 0
  have h' : ∀ ψ : A.domain, ‖B ⟨ψ, hdom ψ.2⟩‖ ≤ a' * ‖A ψ‖ + b' * ‖(ψ : H)‖ := fun ψ =>
    (h ψ).trans (by gcongr <;> exact le_max_left _ _)
  have ha' : a' < 1 := max_lt ha one_pos
  have hb' : 0 ≤ b' := le_max_right _ _
  set μ : ℝ := b' / (1 - a') + 1 with hμdef
  have h1a : 0 < 1 - a' := sub_pos.mpr ha'
  have hμ : 0 < μ := by positivity
  have hsmall : a' + b' * |μ|⁻¹ < 1 := by
    rw [abs_of_pos hμ, ← lt_sub_iff_add_lt', ← div_eq_mul_inv, div_lt_iff₀ hμ, hμdef, mul_add,
      mul_div_cancel₀ _ h1a.ne', mul_one]
    exact lt_add_of_pos_right _ h1a
  have hsym : (A + B).IsFormalAdjoint (A + B) := by
    intro x y
    change ⟪A ⟨x, x.2.1⟩ + B ⟨x, x.2.2⟩, (y : H)⟫_ℂ = ⟪(x : H), A ⟨y, y.2.1⟩ + B ⟨y, y.2.2⟩⟫_ℂ
    rw [inner_add_left, inner_add_right,
      isFormalAdjoint_of_isSelfAdjoint hA ⟨x, x.2.1⟩ ⟨y, y.2.1⟩, hB ⟨x, x.2.2⟩ ⟨y, y.2.2⟩]
  have hsurj : ∀ ν : ℝ, |ν| = μ → ∀ χ : H,
      ∃ ψ : (A + B).domain, (A + B) ψ - (Complex.I * ν) • (ψ : H) = χ := by
    intro ν hν χ
    have hν0 : ν ≠ 0 := abs_pos.mp (hν ▸ hμ)
    obtain ⟨x, hx⟩ := surjective_add_sub_smul hA hdom (le_max_right _ _) hb' h' hν0
      (by rwa [hν, ← abs_of_pos hμ]) χ
    exact ⟨⟨x, x.2, hdom x.2⟩, hx⟩
  refine isSelfAdjoint_of_symmetric_of_surjective_smul hsym hμ.ne'
    (hsurj μ (abs_of_pos hμ)) fun χ => ?_
  obtain ⟨ψ, hψ⟩ := hsurj (-μ) (by rw [abs_neg, abs_of_pos hμ]) χ
  refine ⟨ψ, ?_⟩
  rwa [Complex.ofReal_neg, mul_neg, neg_smul, sub_neg_eq_add] at hψ

end PhysicsMath.Mathematics
