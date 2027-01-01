module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PhysicsMath.CondensedMatter.NonHermitian.Pseudospectrum

/-!
# One-way amplification

A periodic force `f e^{-iEt}` on the sites drives the open chain of `HatanoNelson`,
`i ψ̇ = H ψ + f e^{-iEt}`. The stationary response is `ψ = (E - H)⁻¹ f e^{-iEt}`. Its elements from
one end to the other differ by the factor `(tR/tL)^{n-1}`, and for `E` inside the ellipse of `Ring`
the larger one grows exponentially with the length: the chain amplifies in one direction only.

## Physical assumptions
Those of `HatanoNelson`: the hopping amplitudes and the force are inputs that describe the system.

## Main results
- `hasDerivAt_drivenResponse`: the stationary response solves the driven equation
- `resolvent_corners`: `G_{n,1} = tR^{n-1}/D(E)` and `G_{1,n} = tL^{n-1}/D(E)` for
  `G = (E - H)⁻¹` and `D(E) = det(E - H)`
- `det_sub_hoppingMatrix`, `resolvent_first_last`: `D(E) = tLⁿ h n` and `G_{1,n} = 1/(tL h n)`,
  with `h n = ∑ i ≤ n, β₁^i β₂^{n-i}` and the roots of `tL β² - E β + tR`
- `le_norm_resolvent_of_inside`: **exponential amplification** inside the ellipse
- `norm_resolvent_le_of_outside`: **exponential decay** outside

## References
- C. C. Wanjura, M. Brunelli, A. Nunnenkamp, *Topological framework for directional amplification
  in driven-dissipative cavity arrays*, Nat. Commun. **11**, 3149 (2020)
- N. Okuma, K. Kawabata, K. Shiozaki, M. Sato, *Topological origin of non-Hermitian skin effects*,
  Phys. Rev. Lett. **124**, 086801 (2020)
-/

@[expose] public section

open Matrix Finset Complex

namespace PhysicsMath.CondensedMatter.NonHermitian

open PhysicsMath.Mathematics

variable {n : ℕ} {tR tL : ℝ}

/-- The response `(E - H)⁻¹ f e^{-iEt}` to the force `f e^{-iEt}` solves
`i ψ̇ = H ψ + f e^{-iEt}`, componentwise. -/
theorem hasDerivAt_drivenResponse {E : ℂ}
    (hE : IsUnit (scalar (Fin n) E - hoppingMatrix n tR tL).det) (f : Fin n → ℂ) (t : ℝ)
    (j : Fin n) :
    let G := (scalar (Fin n) E - hoppingMatrix n tR tL)⁻¹
    let ψ : ℝ → Fin n → ℂ := fun s => exp (-(I * E * s)) • (G *ᵥ f)
    HasDerivAt (fun s => ψ s j)
      (-I * ((hoppingMatrix n tR tL *ᵥ ψ t) j + exp (-(I * E * t)) * f j)) t := by
  intro G ψ
  have h1 : (scalar (Fin n) E - hoppingMatrix n tR tL) *ᵥ (G *ᵥ f) = f := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hE, one_mulVec]
  have h2 := congrFun h1 j
  rw [sub_mulVec, Pi.sub_apply, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec,
    Pi.smul_apply, smul_eq_mul] at h2
  have h3 : HasDerivAt (fun s : ℝ => -(I * E * s)) (-(I * E)) t := by
    have : HasDerivAt (fun s : ℝ => -(I * E) * (s : ℂ)) (-(I * E)) t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-(I * E))
    simpa only [neg_mul] using this
  refine (h3.cexp.mul_const ((G *ᵥ f) j)).congr_deriv ?_
  simp only [ψ, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  linear_combination -(I * exp (-(I * E * t))) * h2

/-- The two corner cofactors of `E - H` are `tR^{n-1}` and `tL^{n-1}`. -/
theorem adjugate_corners (tR tL : ℝ) (m : ℕ) (E : ℂ) :
    (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL).adjugate (Fin.last m) 0 = (tR : ℂ) ^ m ∧
      (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL).adjugate 0 (Fin.last m)
        = (tL : ℂ) ^ m := by
  set A := scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL with hA
  have hentry : ∀ i j : Fin (m + 1), i ≠ j →
      A i j = -(if (i : ℕ) = j + 1 then (tR : ℂ) else if (j : ℕ) = i + 1 then (tL : ℂ) else 0) :=
    fun i j h => by
      rw [hA, Matrix.sub_apply, scalar_apply, diagonal_apply_ne _ h, zero_sub, hoppingMatrix,
        of_apply]
  have hsign : ∀ x : ℂ, (-1) ^ m * ∏ _i : Fin m, -x = x ^ m := fun x => by
    rw [prod_const, card_univ, Fintype.card_fin, ← mul_pow, neg_one_mul, neg_neg]
  constructor
  · rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, Fin.succAbove_last,
      det_of_isUpperTriangular, Fin.val_zero, Fin.val_last, zero_add]
    · refine Eq.trans (congrArg _ (prod_congr rfl fun i _ => ?_)) (hsign _)
      rw [submatrix_apply, hentry _ _ (Fin.ne_of_val_ne (by simp)),
        ite_eq_left (by simp)]
    · intro i j (hij : j < i)
      have h : (j : ℕ) < i := hij
      rw [submatrix_apply, hentry _ _ (Fin.ne_of_val_ne (by simp; omega)),
        ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), neg_zero]
  · rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, Fin.succAbove_last,
      det_of_isLowerTriangular, Fin.val_zero, Fin.val_last, add_zero]
    · refine Eq.trans (congrArg _ (prod_congr rfl fun i _ => ?_)) (hsign _)
      rw [submatrix_apply, hentry _ _ (Fin.ne_of_val_ne (by simp)),
        ite_eq_right (by simp; omega), ite_eq_left (by simp)]
    · intro i j (hij : i < j)
      have h : (i : ℕ) < j := hij
      rw [submatrix_apply, hentry _ _ (Fin.ne_of_val_ne (by simp; omega)),
        ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), neg_zero]

/-- **The corners of the resolvent** are `tR^{n-1}/D(E)` and `tL^{n-1}/D(E)` with
`D(E) = det(E - H)`: their ratio is `(tR/tL)^{n-1}`. (At an eigenvalue both sides are the junk
value `0`.) -/
theorem resolvent_corners (tR tL : ℝ) (m : ℕ) (E : ℂ) :
    (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL)⁻¹ (Fin.last m) 0
        = (tR : ℂ) ^ m / (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL).det ∧
      (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL)⁻¹ 0 (Fin.last m)
        = (tL : ℂ) ^ m / (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL).det := by
  obtain ⟨h1, h2⟩ := adjugate_corners tR tL m E
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, h1, h2,
    div_eq_inv_mul, and_self]

/-- **The determinant** `D(E) = det(E - H) = tLⁿ h n`, with `h n = ∑ i ≤ n, β₁^i β₂^{n-i}` and the
roots `β₁`, `β₂` of `tL β² - E β + tR`. -/
theorem det_sub_hoppingMatrix (hL : tL ≠ 0) (m : ℕ) {E β₁ β₂ : ℂ} (hs : β₁ + β₂ = E / tL)
    (hp : β₁ * β₂ = tR / tL) :
    (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL).det
      = (tL : ℂ) ^ (m + 1) * symmetricPowerSum β₁ β₂ (m + 1) := by
  set A := scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL with hA
  have h := congrArg (fun w => (A.adjugate *ᵥ w) 0)
    (sub_mulVec_symmetricPowerSum (m + 1) hL hs hp)
  have e : (fun i : Fin (m + 1) => if (i : ℕ) + 1 = m + 1
        then (tL : ℂ) * symmetricPowerSum β₁ β₂ (m + 1) else 0)
      = Pi.single (Fin.last m) ((tL : ℂ) * symmetricPowerSum β₁ β₂ (m + 1)) := by
    funext i
    simp only [Pi.single_apply, add_left_inj, Fin.ext_iff, Fin.val_last]
  simp only [← hA, mulVec_mulVec, adjugate_mul, e, smul_mulVec, one_mulVec, mulVec_single,
    Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul,
    Fin.val_zero, symmetricPowerSum_zero, mul_one] at h
  rw [h, (adjugate_corners tR tL m E).2]
  ring

/-- **The element of the resolvent from the right end to the left end** is `G_{1,n} = 1/(tL h n)`.
-/
theorem resolvent_first_last (hL : tL ≠ 0) (m : ℕ) {E β₁ β₂ : ℂ} (hs : β₁ + β₂ = E / tL)
    (hp : β₁ * β₂ = tR / tL) :
    (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL)⁻¹ 0 (Fin.last m)
      = (tL * symmetricPowerSum β₁ β₂ (m + 1))⁻¹ := by
  have hL' : (tL : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL
  rw [(resolvent_corners tR tL m E).2, det_sub_hoppingMatrix hL m hs hp, pow_succ, mul_assoc,
    div_mul_cancel_left₀ (pow_ne_zero m hL')]

/-- **Exponential amplification**: for `tR < tL` and `E` inside the ellipse there is `0 < ρ < 1`
with `|G_{1,n}| ≥ 1/(tL (n+1) ρ^n)` for every length `n` at which `E` is not an eigenvalue. -/
theorem le_norm_resolvent_of_inside (hR : 0 < tR) (h : tR < tL) {E : ℂ}
    (hE : (E.re / (tR + tL)) ^ 2 + (E.im / (tR - tL)) ^ 2 < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ m : ℕ,
      IsUnit (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL).det →
      (tL * (m + 2) * ρ ^ (m + 1))⁻¹
        ≤ ‖(scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL)⁻¹ 0 (Fin.last m)‖ := by
  have hL : 0 < tL := hR.trans h
  obtain ⟨β₁, β₂, hs, hp, ρ, hρ0, hρ1, h1, h2⟩ := exists_roots_of_inside hR h hE
  refine ⟨ρ, hρ0, hρ1, fun m hunit => ?_⟩
  have hn : symmetricPowerSum β₁ β₂ (m + 1) ≠ 0 := fun h0 => by
    rw [det_sub_hoppingMatrix hL.ne' m hs hp, h0, mul_zero] at hunit
    exact not_isUnit_zero hunit
  rw [resolvent_first_last hL.ne' m hs hp, norm_inv, norm_mul, norm_real,
    Real.norm_of_nonneg hL.le]
  refine inv_anti₀ (mul_pos hL (norm_pos_iff.mpr hn)) ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_symmetricPowerSum_le h1 h2 (m + 1)).trans_eq ?_) hL.le
  push_cast
  ring

/-- **Exponential decay outside the ellipse**: for `tR < tL` every such `E` is no eigenvalue of any
length, and `|G_{1,n}| ≤ C / ρ^n` with `ρ > 1`. -/
theorem norm_resolvent_le_of_outside (hR : 0 < tR) (h : tR < tL) {E : ℂ}
    (hE : 1 < (E.re / (tR + tL)) ^ 2 + (E.im / (tR - tL)) ^ 2) :
    ∃ ρ C : ℝ, 1 < ρ ∧ ∀ m : ℕ,
      IsUnit (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL).det ∧
        ‖(scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL)⁻¹ 0 (Fin.last m)‖
          ≤ C / ρ ^ (m + 1) := by
  have hL : 0 < tL := hR.trans h
  obtain ⟨β₁, β₂, hs, hp, -, -, hout⟩ := exists_roots hR h E
  obtain ⟨h1, h2⟩ := hout hE
  have hlt : ‖β₂‖ < ‖β₁‖ := h2.trans h1
  set K := (‖β₁‖ - ‖β₂‖) / (‖β₁‖ + ‖β₂‖) with hK
  have hK0 : 0 < K := div_pos (sub_pos.mpr hlt) (by positivity)
  refine ⟨‖β₁‖, (tL * K)⁻¹, h1, fun m => ?_⟩
  have hlow := le_norm_symmetricPowerSum hlt (m + 1)
  have hpos : 0 < ‖β₁‖ ^ (m + 1) * K := mul_pos (pow_pos (one_pos.trans h1) _) hK0
  have hn : symmetricPowerSum β₁ β₂ (m + 1) ≠ 0 := norm_pos_iff.mp (hpos.trans_le hlow)
  have hunit : IsUnit (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL).det := by
    rw [det_sub_hoppingMatrix hL.ne' m hs hp]
    exact (mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr hL.ne')) hn).isUnit
  refine ⟨hunit, ?_⟩
  rw [resolvent_first_last hL.ne' m hs hp, norm_inv, norm_mul, norm_real,
    Real.norm_of_nonneg hL.le, div_eq_mul_inv, ← _root_.mul_inv]
  refine inv_anti₀ (mul_pos (mul_pos hL hK0) (pow_pos (one_pos.trans h1) _)) ?_
  rw [mul_assoc, mul_comm K]
  exact mul_le_mul_of_nonneg_left hlow hL.le

end PhysicsMath.CondensedMatter.NonHermitian
