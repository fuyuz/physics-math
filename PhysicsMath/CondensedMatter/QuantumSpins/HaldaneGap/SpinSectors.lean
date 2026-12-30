module

public import PhysicsMath.CondensedMatter.QuantumSpins.SublatticeSinglet
public import PhysicsMath.Mathematics.SectorMinimum

/-!
# Positivity of rotation invariant operators can be checked in the sector `S^z = 0`

A Hermitian operator that commutes with the total spin is nonnegative if it is nonnegative on the
states with `S^z = 0`, provided that the total `S^z` takes integer values. Every multiplet of the
total spin contains a state with `S^z = 0`, which is reached with the ladder operators.

## Physical assumptions
None beyond the postulates of quantum mechanics.

## Main results
- `posSemidef_of_quadForm_sector_zero_nonneg`

## References
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), ch. 2
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n K : ℕ}

/-- The total `S^z` is `K` minus the sum of the indices, if `|Λ| n = 2 K`. -/
private theorem totalSpin_two_mulVec_sum (hK : Fintype.card Λ * n = 2 * K)
    (v : Config (fun _ : Λ => Fin (n + 1)) → ℂ) (σ : Λ → Fin (n + 1)) :
    (totalSpin n univ 2 *ᵥ v) σ = ((K : ℤ) - ∑ x, ((σ x : ℕ) : ℤ) : ℤ) * v σ := by
  rw [totalSpin_two_eq_diagonal, mulVec_diagonal]
  congr 1
  have h : (Fintype.card Λ : ℂ) * n = 2 * K := by exact_mod_cast hK
  push_cast
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  linear_combination (1 / 2 : ℂ) * h

/-- The lowering operator lowers the total `S^z` by one, the raising operator raises it. -/
private theorem totalSpin_two_lie_ladder :
    totalSpin n (univ : Finset Λ) 2 * totalLower n univ
        - totalLower n univ * totalSpin n univ 2 = -totalLower n univ
      ∧ totalSpin n (univ : Finset Λ) 2 * totalRaise n univ
        - totalRaise n univ * totalSpin n univ 2 = totalRaise n univ := by
  have h20 := totalSpin_lie₂₀ n (univ : Finset Λ)
  have h12 := totalSpin_lie₁₂ n (univ : Finset Λ)
  set X := totalSpin n (univ : Finset Λ) 0 with hX
  set Y := totalSpin n (univ : Finset Λ) 1 with hY
  set Z := totalSpin n (univ : Finset Λ) 2 with hZ
  have hZX : Z * X = X * Z + Complex.I • Y := by rw [← h20, add_sub_cancel]
  have hZY : Z * Y = Y * Z - Complex.I • X := by rw [← h12, sub_sub_cancel]
  constructor
  all_goals
    simp only [totalLower, totalRaise, ← hX, ← hY, mul_sub, sub_mul, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, hZX, hZY, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel

/-- `‖S^- u‖² - ‖S^+ u‖² = 2 ⟨u, S^z u⟩`. -/
private theorem sqNorm_ladder (u : Config (fun _ : Λ => Fin (n + 1)) → ℂ) {z : ℝ}
    (hz : totalSpin n univ 2 *ᵥ u = (z : ℂ) • u) :
    sqNorm (totalLower n univ *ᵥ u) = sqNorm (totalRaise n univ *ᵥ u) + 2 * z * sqNorm u := by
  have hadj : (totalLower n (univ : Finset Λ))ᴴ = totalRaise n univ := by
    rw [totalLower, totalRaise, conjTranspose_sub, conjTranspose_smul,
      (isHermitian_totalSpin n _ 0).eq, (isHermitian_totalSpin n _ 1).eq, Complex.star_def,
      Complex.conj_I, neg_smul, sub_neg_eq_add]
  have hadj' : (totalRaise n (univ : Finset Λ))ᴴ = totalLower n univ := by
    rw [← hadj, conjTranspose_conjTranspose]
  have hnorm : ∀ A : SpinOp Λ n, star (A *ᵥ u) ⬝ᵥ (A *ᵥ u) = star u ⬝ᵥ ((Aᴴ * A) *ᵥ u) := by
    intro A
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have hcomm : totalRaise n (univ : Finset Λ) * totalLower n univ
      = totalLower n univ * totalRaise n univ + (2 : ℂ) • totalSpin n univ 2 := by
    rw [totalRaise_mul_lower, totalSpinSq_eq_lower_mul_raise, two_smul]
    abel
  have h : star (totalLower n univ *ᵥ u) ⬝ᵥ (totalLower n univ *ᵥ u)
      = star (totalRaise n univ *ᵥ u) ⬝ᵥ (totalRaise n univ *ᵥ u)
        + ((2 * z : ℝ) : ℂ) * (star u ⬝ᵥ u) := by
    rw [hnorm, hnorm, hadj, hadj', hcomm, add_mulVec, dotProduct_add, smul_mulVec, hz, smul_smul,
      dotProduct_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h' := congrArg Complex.re h
  rwa [Complex.add_re, Complex.re_ofReal_mul] at h'

/-- A Hermitian operator that commutes with the total spin and is nonnegative on the states with
`S^z = 0` is nonnegative, if the total `S^z` takes integer values (`|Λ| n = 2 K`). The states with
`S^z = 0` are those supported on the configurations with `∑ σ x = K`. -/
theorem posSemidef_of_quadForm_sector_zero_nonneg (hK : Fintype.card Λ * n = 2 * K)
    {M : SpinOp Λ n} (hM : M.IsHermitian) (hcomm : ∀ a, Commute (totalSpin n univ a) M)
    (h : ∀ v : Config (fun _ : Λ => Fin (n + 1)) → ℂ,
      IsSupported (fun σ => ∑ x, (σ x : ℕ) = K) v → 0 ≤ quadForm M v) : M.PosSemidef := by
  refine posSemidef_of_forall_eigenvalue_nonneg hM fun μ v hv hμ => ?_
  by_contra hneg
  rw [not_le] at hneg
  -- there is no eigenvector of `M` to `μ` with a definite `S^z`
  have key : ∀ (d : ℕ) (u : Config (fun _ : Λ => Fin (n + 1)) → ℂ) (z : ℤ), z.natAbs = d →
      u ≠ 0 → M *ᵥ u = (μ : ℂ) • u → totalSpin n univ 2 *ᵥ u = ((z : ℝ) : ℂ) • u → False := by
    intro d
    induction d with
    | zero =>
      intro u z hz hu hMu hZu
      rw [Int.natAbs_eq_zero] at hz
      have hsupp : IsSupported (fun σ : Λ → Fin (n + 1) => ∑ x, (σ x : ℕ) = K) u := by
        intro σ hσ
        have h1 := congrFun hZu σ
        rw [totalSpin_two_mulVec_sum hK, hz, Int.cast_zero, Complex.ofReal_zero, zero_smul,
          Pi.zero_apply, mul_eq_zero, Int.cast_eq_zero, sub_eq_zero] at h1
        exact h1.resolve_left fun h2 => hσ (by exact_mod_cast h2.symm)
      have h0 := h u hsupp
      rw [quadForm_of_mulVec_eq hMu] at h0
      exact h0.not_gt (mul_neg_of_neg_of_pos hneg (sqNorm_pos hu))
    | succ d ih =>
      intro u z hz hu hMu hZu
      have hstep : ∀ (A : SpinOp Λ n) (e : ℤ), Commute A M →
          totalSpin n univ 2 * A - A * totalSpin n univ 2 = (e : ℂ) • A → A *ᵥ u ≠ 0 →
          (z + e).natAbs = d → False := by
        intro A e hAM hZA h0 hd
        refine ih (A *ᵥ u) (z + e) hd h0 ?_ ?_
        · rw [mulVec_mulVec, ← hAM.eq, ← mulVec_mulVec, hMu, mulVec_smul]
        · rw [sub_eq_iff_eq_add] at hZA
          rw [mulVec_mulVec, hZA, add_mulVec, smul_mulVec, ← mulVec_mulVec, hZu, mulVec_smul,
            ← add_smul]
          push_cast
          rw [add_comm (e : ℂ)]
      have hpos := sqNorm_pos hu
      have hN := sqNorm_ladder u hZu
      rcases lt_or_gt_of_ne (show z ≠ 0 by omega) with hz0 | hz0
      · refine hstep (totalRaise n univ) 1 ((hcomm 0).add_left ((hcomm 1).smul_left _))
          (by rw [Int.cast_one, one_smul]; exact totalSpin_two_lie_ladder.2) (fun h0 => ?_)
          (by omega)
        have hz' : (z : ℝ) < 0 := by exact_mod_cast hz0
        have h1 := sqNorm_nonneg (totalLower n univ *ᵥ u)
        rw [h0, show sqNorm (0 : Config (fun _ : Λ => Fin (n + 1)) → ℂ) = 0 by simp [sqNorm],
          zero_add] at hN
        rw [hN] at h1
        exact h1.not_gt (mul_neg_of_neg_of_pos (by linarith) hpos)
      · refine hstep (totalLower n univ) (-1) ((hcomm 0).sub_left ((hcomm 1).smul_left _))
          (by rw [Int.cast_neg, Int.cast_one, neg_one_smul]; exact totalSpin_two_lie_ladder.1)
          (fun h0 => ?_) (by omega)
        have hz' : (0 : ℝ) < z := by exact_mod_cast hz0
        have h1 := sqNorm_nonneg (totalRaise n univ *ᵥ u)
        rw [h0, show sqNorm (0 : Config (fun _ : Λ => Fin (n + 1)) → ℂ) = 0 by simp [sqNorm]] at hN
        have h2 : 0 < 2 * (z : ℝ) * sqNorm u := mul_pos (by linarith) hpos
        linarith
  -- take the part of `v` in one sector
  obtain ⟨σ₀, hσ₀⟩ := Function.ne_iff.1 hv
  set s : (Λ → Fin (n + 1)) → ℕ := fun σ => ∑ x, (σ x : ℕ) with hs
  set u : Config (fun _ : Λ => Fin (n + 1)) → ℂ := fun σ => if s σ = s σ₀ then v σ else 0 with hu
  have hblock : ∀ σ τ : Λ → Fin (n + 1), s σ ≠ s τ → M σ τ = 0 := by
    intro σ τ hστ
    have h1 := congrFun (congrFun (hcomm 2).eq σ) τ
    rw [totalSpin_two_eq_diagonal, diagonal_mul, mul_diagonal, mul_comm (M σ τ), ← sub_eq_zero,
      ← sub_mul, mul_eq_zero] at h1
    refine h1.resolve_left fun h2 => hστ ?_
    simp only [Complex.ofReal_sub, sum_sub_distrib, sub_sub_sub_cancel_left, sub_eq_zero] at h2
    have h3 : ((s τ : ℕ) : ℂ) = (s σ : ℕ) := by
      simp only [hs]
      push_cast
      simpa using h2
    exact_mod_cast h3.symm
  have hMu : M *ᵥ u = (μ : ℂ) • u := by
    funext σ
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hσ : s σ = s σ₀
    · have h1 : (M *ᵥ u) σ = (M *ᵥ v) σ := by
        refine sum_congr rfl fun τ _ => ?_
        dsimp only
        by_cases hτ : s τ = s σ₀
        · simp only [hu, ite_eq_left hτ]
        · rw [hblock σ τ fun e => hτ (e.symm.trans hσ), zero_mul, zero_mul]
      rw [h1, hμ, Pi.smul_apply, smul_eq_mul]
      simp only [hu, ite_eq_left hσ]
    · have h1 : (M *ᵥ u) σ = 0 := by
        refine sum_eq_zero fun τ _ => ?_
        dsimp only
        by_cases hτ : s τ = s σ₀
        · rw [hblock σ τ fun e => hσ (e.trans hτ), zero_mul]
        · simp only [hu, ite_eq_right hτ, mul_zero]
      rw [h1]
      simp only [hu, ite_eq_right hσ, mul_zero]
  refine key _ u ((K : ℤ) - (s σ₀ : ℕ)) rfl (fun h0 => hσ₀ ?_) hMu ?_
  · have := congrFun h0 σ₀
    simpa [hu] using this
  · funext σ
    rw [totalSpin_two_mulVec_sum hK, Pi.smul_apply, smul_eq_mul]
    by_cases hσ : s σ = s σ₀
    · have : (∑ x, ((σ x : ℕ) : ℤ)) = (s σ₀ : ℤ) := by
        rw [← hσ]
        simp only [hs, Nat.cast_sum]
      rw [this]
      push_cast
      rfl
    · simp only [hu, ite_eq_right hσ, mul_zero]

end PhysicsMath.CondensedMatter.QuantumSpins
