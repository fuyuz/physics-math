module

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
- `resolvent_corner_ratio`: `G_{n,1} = (tR/tL)^{n-1} G_{1,n}` for `G = (E - H)⁻¹`
- `resolvent_first_last`: `G_{1,n} = 1/(tL h n)`, `h n = ∑ i ≤ n, β₁^i β₂^{n-i}` with the roots of
  `tL β² - E β + tR`
- `le_norm_resolvent_of_inside`: **exponential amplification** inside the ellipse
- `norm_resolvent_le_of_outside`: **exponential decay** outside

## References
- C. C. Wanjura, M. Brunelli, A. Nunnenkamp, Nat. Commun. **11**, 3149 (2020)
- N. Okuma, K. Kawabata, K. Shiozaki, M. Sato, Phys. Rev. Lett. **124**, 086801 (2020)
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

/-- **The two corners of the resolvent differ by `(tR/tL)^{n-1}`**, at every energy that is not an
eigenvalue. -/
theorem resolvent_corner_ratio (hR : 0 < tR) (hL : 0 < tL) {m : ℕ} {E : ℂ}
    (hE : IsUnit (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL).det) :
    (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL)⁻¹ (Fin.last m) 0
      = ((tR / tL : ℝ) : ℂ) ^ m
        * (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL)⁻¹ 0 (Fin.last m) := by
  set r := √(tR / tL) with hr
  set s := tL * r with hs
  have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos hR hL)
  have hr2 : r ^ 2 = tR / tL := Real.sq_sqrt (div_pos hR hL).le
  have hrs : r * s = tR := by
    rw [hs, show r * (tL * r) = tL * r ^ 2 by ring, hr2, mul_div_cancel₀ _ hL.ne']
  set D := diagonal (fun j : Fin (m + 1) => (r : ℂ) ^ (j : ℕ)) with hD
  set A := scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL with hA
  set B := scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) s s with hB
  have hAD : A * D = D * B := by
    rw [hA, hB, sub_mul, mul_sub, hD, hoppingMatrix_mul_diagonal _ _ _ hrs hs.symm,
      (scalar_commute E (Commute.all E) _).eq]
  have hDdet : IsUnit D.det := by
    rw [hD, det_diagonal, isUnit_iff_ne_zero, prod_ne_zero_iff]
    exact fun j _ => pow_ne_zero _ (ofReal_ne_zero.mpr hr0.ne')
  have hBdet : IsUnit B.det := by
    have := congrArg det hAD
    rw [det_mul, det_mul, mul_comm D.det] at this
    rw [← hDdet.mul_right_cancel this]
    exact hE
  have hinv : A⁻¹ * D = D * B⁻¹ := by
    calc A⁻¹ * D = A⁻¹ * (D * B) * B⁻¹ := by
          rw [mul_assoc, mul_assoc, mul_nonsing_inv _ hBdet, mul_one]
      _ = D * B⁻¹ := by rw [← hAD, ← mul_assoc A⁻¹, nonsing_inv_mul _ hE, one_mul]
  have hBsymm : Bᵀ = B := by
    rw [hB, transpose_sub, scalar_apply, diagonal_transpose]
    congr 1
    ext i j
    simp only [transpose_apply, hoppingMatrix, of_apply]
    by_cases h1 : (i : ℕ) = j + 1
    · simp [h1]
    · by_cases h2 : (j : ℕ) = i + 1 <;> simp [h1, h2]
  have hsymm : B⁻¹ (Fin.last m) 0 = B⁻¹ 0 (Fin.last m) := by
    conv_lhs => rw [← hBsymm, ← transpose_nonsing_inv]
    rfl
  have h1 := congrFun (congrFun hinv (Fin.last m)) 0
  have h2 := congrFun (congrFun hinv 0) (Fin.last m)
  rw [hD, mul_diagonal, diagonal_mul] at h1 h2
  simp only [Fin.val_zero, pow_zero, mul_one, one_mul, Fin.val_last] at h1 h2
  rw [h1, hsymm, ← h2, ← hr2, ofReal_pow, ← pow_mul, two_mul, pow_add]
  ring

/-- **The element of the resolvent from the right end to the left end**: with the roots `β₁`, `β₂`
of `tL β² - E β + tR` and `h n ≠ 0`, the energy `E` is not an eigenvalue and `G_{1,n} = 1/(tL h n)`.
-/
theorem resolvent_first_last (hL : tL ≠ 0) {m : ℕ} {E β₁ β₂ : ℂ} (hs : β₁ + β₂ = E / tL)
    (hp : β₁ * β₂ = tR / tL) (h : symmetricPowerSum β₁ β₂ (m + 1) ≠ 0) :
    IsUnit (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL).det ∧
      (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL)⁻¹ 0 (Fin.last m)
        = (tL * symmetricPowerSum β₁ β₂ (m + 1))⁻¹ := by
  set A := scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL with hA
  set v : Fin (m + 1) → ℂ := fun j => symmetricPowerSum β₁ β₂ j with hv
  set c := (tL : ℂ) * symmetricPowerSum β₁ β₂ (m + 1) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hL) h
  have hAv : A *ᵥ v = Pi.single (Fin.last m) c := by
    rw [hA, hv, sub_mulVec_symmetricPowerSum (m + 1) hL hs hp]
    funext i
    rw [Pi.single_apply]
    simp only [add_left_inj, Fin.ext_iff, Fin.val_last, ← hc]
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨ψ, hψ0, hψ⟩ := exists_mulVec_eq_zero_iff.mpr h0
    have heig : ∀ φ : Fin (m + 1) → ℂ, A *ᵥ φ = E • φ - hoppingMatrix (m + 1) tR tL *ᵥ φ :=
      fun φ => by
        rw [hA, sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
    -- `ψ - ψ 0 • v` satisfies all equations but the last and vanishes at the left end
    have hd : ψ - ψ 0 • v = 0 := by
      set d := ψ - ψ 0 • v with hdd
      have hd0 : d 0 = 0 := by simp [hdd, hv]
      have hAd : ∀ i : Fin (m + 1), (i : ℕ) < m → (A *ᵥ d) i = 0 := fun i hi => by
        have : i ≠ Fin.last m := Fin.ne_of_val_ne (by simpa using hi.ne)
        rw [hdd, mulVec_sub, mulVec_smul, hψ, hAv, Pi.sub_apply, Pi.smul_apply,
          Pi.single_eq_of_ne this, smul_zero, Pi.zero_apply, sub_zero]
      set g : ℕ → ℂ := fun j => if hj : j - 1 < m + 1 ∧ 0 < j then d ⟨j - 1, hj.1⟩ else 0 with hg
      have hgd : d = fun j : Fin (m + 1) => g (j + 1) := by
        funext j
        simp [hg, Nat.le_of_lt_succ j.isLt]
      have hind : ∀ j, j ≤ m + 1 → g j = 0 := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ih =>
          intro hj
          match j with
          | 0 => simp [hg]
          | 1 => simpa [hg] using hd0
          | i + 2 =>
            have hi : i < m := by omega
            have e := hAd ⟨i, by omega⟩ hi
            rw [heig, Pi.sub_apply, hgd,
              hoppingMatrix_mulVec_of_left_boundary _ _ _ (by simp [hg]),
              ite_eq_right (show i + 1 ≠ m + 1 by omega)] at e
            simp only [Pi.smul_apply, smul_eq_mul, sub_zero] at e
            rw [ih i (by omega) (by omega), ih (i + 1) (by omega) (by omega)] at e
            simp only [mul_zero, zero_add, zero_sub, neg_eq_zero] at e
            exact (mul_eq_zero.mp e).resolve_left (ofReal_ne_zero.mpr hL)
      rw [hgd]
      exact funext fun j => hind _ j.isLt
    rw [sub_eq_zero] at hd
    have := congrFun hψ (Fin.last m)
    rw [hd, mulVec_smul, hAv, Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, smul_eq_mul] at this
    refine hψ0 ?_
    rw [hd, (mul_eq_zero.mp this).resolve_right hc0, zero_smul]
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨hunit, ?_⟩
  have h1 : A⁻¹ *ᵥ Pi.single (Fin.last m) c = v := by
    rw [← hAv, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
  have h2 := congrFun h1 0
  rw [mulVec_single] at h2
  simp only [Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hv,
    Fin.val_zero, symmetricPowerSum_zero] at h2
  exact eq_inv_of_mul_eq_one_left h2

/-- **Exponential amplification**: for `tR < tL` and `E` inside the ellipse there is `ρ < 1` with
`|G_{1,n}| ≥ 1/(tL (n+1) ρ^n)` for every length `n` at which `E` is not an eigenvalue. -/
theorem le_norm_resolvent_of_inside (hR : 0 < tR) (h : tR < tL) {E : ℂ}
    (hE : (E.re / (tR + tL)) ^ 2 + (E.im / (tR - tL)) ^ 2 < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ m : ℕ,
      IsUnit (scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL).det →
      (tL * (m + 2) * ρ ^ (m + 1))⁻¹
        ≤ ‖(scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL)⁻¹ 0 (Fin.last m)‖ := by
  have hL : 0 < tL := hR.trans h
  obtain ⟨β₁, β₂, hs, hp, ρ, hρ0, hρ1, h1, h2⟩ := exists_roots_of_inside hR h hE
  refine ⟨ρ, hρ0, hρ1, fun m hunit => ?_⟩
  have hn : symmetricPowerSum β₁ β₂ (m + 1) ≠ 0 := by
    intro h0
    set A := scalar (Fin (m + 1)) E - hoppingMatrix (m + 1) tR tL with hA
    have hAv : A *ᵥ (fun j : Fin (m + 1) => symmetricPowerSum β₁ β₂ j) = 0 := by
      rw [hA, sub_mulVec_symmetricPowerSum (m + 1) hL.ne' hs hp, h0, mul_zero]
      simp only [ite_self]
      rfl
    have := congrFun (eq_zero_of_mulVec_eq_zero hunit.ne_zero hAv) 0
    simp at this
  rw [(resolvent_first_last hL.ne' hs hp hn).2, norm_inv, norm_mul, norm_real,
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
  obtain ⟨hunit, hG⟩ := resolvent_first_last hL.ne' hs hp hn
  refine ⟨hunit, ?_⟩
  rw [hG, norm_inv, norm_mul, norm_real, Real.norm_of_nonneg hL.le, div_eq_mul_inv,
    ← _root_.mul_inv]
  refine inv_anti₀ (mul_pos (mul_pos hL hK0) (pow_pos (one_pos.trans h1) _)) ?_
  rw [mul_assoc, mul_comm K]
  exact mul_le_mul_of_nonneg_left hlow hL.le

end PhysicsMath.CondensedMatter.NonHermitian
