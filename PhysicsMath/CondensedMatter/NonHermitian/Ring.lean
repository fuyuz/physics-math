module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import PhysicsMath.CondensedMatter.NonHermitian.HatanoNelson
public import PhysicsMath.CondensedMatter.TopologicalChains.Winding
public import PhysicsMath.Mathematics.ConfocalEllipses
public import PhysicsMath.Mathematics.CyclicTridiagonal

/-!
# The ring of Hatano and Nelson: an ellipse and its winding number

The chain of `HatanoNelson`, closed to a ring of `n ≥ 3` sites.

## Physical assumptions
Those of `HatanoNelson`: the hopping amplitudes `tR`, `tL > 0` (and a site energy `V j`, used in
`RingPotential`) are inputs that describe the system. For the random walk, the rates `a`, `b` of
the jumps to the right and to the left are inputs of a master equation.

## Main definitions
- `ringMatrix V tR tL`: the Hamiltonian on the ring
- `ringSymbol tR tL k = tR e^{-ik} + tL e^{ik}`
- `symbolWinding tR tL E`: the winding number of the curve `ringSymbol` around `E`

## Main results
- `hasEigenvalue_ringMatrix_iff`: the spectrum of the ring is `ringSymbol (2πm/n)`
- `ringSymbol_mem_ellipse`: these points lie on an ellipse with the half-axes `tR + tL` and
  `|tR - tL|`, hence with the foci `±2√(tR tL)`
- `chainEnergy_inside_ellipse`: **the spectrum of the open chain lies strictly inside**, between
  the foci
- `symbolWinding_of_inside`, `symbolWinding_of_outside`: the winding number is `1` inside the
  ellipse if `tR < tL` and `-1` if `tL < tR`, and `0` outside
- `hasDerivAt_walk_planeWave`, `sum_deriv_walk_eq_zero`: the master equation of the random walk
  with a drift is `ṗ = (H - (a + b)) p`

## References
- N. Hatano, D. R. Nelson, *Localization transitions in non-Hermitian quantum mechanics*, Phys.
  Rev. Lett. **77**, 570 (1996)
- Z. Gong et al., *Topological phases of non-Hermitian systems*, Phys. Rev. X **8**, 031079 (2018)
-/

@[expose] public section

open Matrix Finset Complex
open scoped Real ZMod

namespace PhysicsMath.CondensedMatter.NonHermitian

open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.TopologicalChains

section Lattice

variable {n : ℕ}

/-- The Hamiltonian on a ring of `n` sites: site energy `V j`, hopping `tR` from `j` to `j + 1`
and `tL` from `j + 1` to `j`. -/
def ringMatrix (V : ZMod n → ℂ) (tR tL : ℂ) : Matrix (ZMod n) (ZMod n) ℂ :=
  cyclicTridiagonal V (fun _ => tL) fun _ => tR

theorem ringMatrix_mulVec [NeZero n] (hn : 3 ≤ n) (V : ZMod n → ℂ) (tR tL : ℂ)
    (ψ : ZMod n → ℂ) (j : ZMod n) :
    (ringMatrix V tR tL *ᵥ ψ) j = tR * ψ (j - 1) + V j * ψ j + tL * ψ (j + 1) := by
  have h := cyclicTridiagonal_mulVec hn (d := V) (α := fun _ => tL) (β := fun _ => tR)
    (i := j - 1) ψ
  rwa [sub_add_cancel] at h

/-- The value of `E(k) = tR e^{-ik} + tL e^{ik}`. -/
noncomputable def ringSymbol (tR tL k : ℝ) : ℂ := tR * exp (-(k * I)) + tL * exp (k * I)

theorem ringSymbol_re (tR tL k : ℝ) : (ringSymbol tR tL k).re = (tR + tL) * Real.cos k := by
  rw [ringSymbol, ← neg_mul, ← ofReal_neg, add_re, re_ofReal_mul, re_ofReal_mul,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, Real.cos_neg]
  ring

theorem ringSymbol_im (tR tL k : ℝ) : (ringSymbol tR tL k).im = (tL - tR) * Real.sin k := by
  rw [ringSymbol, ← neg_mul, ← ofReal_neg, add_im, im_ofReal_mul, im_ofReal_mul,
    exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg]
  ring

/-- **The spectrum of the ring lies on an ellipse.** Its half-axes are `tR + tL` and `|tR - tL|`,
so its foci are at `±√((tR+tL)² - (tR-tL)²) = ±2√(tR tL)`. -/
theorem ringSymbol_mem_ellipse {tR tL : ℝ} (h : tR + tL ≠ 0) (h' : tR ≠ tL) (k : ℝ) :
    ((ringSymbol tR tL k).re / (tR + tL)) ^ 2 + ((ringSymbol tR tL k).im / (tR - tL)) ^ 2
      = 1 := by
  have h2 : tR - tL ≠ 0 := sub_ne_zero.mpr h'
  rw [ringSymbol_re, ringSymbol_im, mul_div_cancel_left₀ _ h,
    show (tL - tR) * Real.sin k / (tR - tL) = -Real.sin k by field_simp; ring, neg_sq,
    Real.cos_sq_add_sin_sq]

/-- The phase `e^{2πi m/n}` of the character number `m`. -/
private theorem stdAddChar_eq_exp [NeZero n] (m : ZMod n) :
    ZMod.stdAddChar m = exp ((2 * π * m.val / n : ℝ) * I) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  push_cast
  ring_nf

/-- The eigenvalue of the plane wave number `m`. -/
theorem ringSymbol_eq_stdAddChar [NeZero n] (tR tL : ℝ) (m : ZMod n) :
    ringSymbol tR tL (2 * π * m.val / n)
      = tR * ZMod.stdAddChar (-m) + tL * ZMod.stdAddChar m := by
  rw [ringSymbol, AddChar.map_neg_eq_inv, stdAddChar_eq_exp, ← exp_neg]

/-- A plane wave `e^{2πi m j/n}` is an eigenvector. -/
theorem ringMatrix_mulVec_planeWave [NeZero n] (hn : 3 ≤ n) (tR tL : ℝ) (m : ZMod n) :
    ringMatrix 0 (tR : ℂ) tL *ᵥ (fun j => ZMod.stdAddChar (m * j))
      = ringSymbol tR tL (2 * π * m.val / n) • fun j => ZMod.stdAddChar (m * j) := by
  funext j
  rw [ringMatrix_mulVec hn, Pi.smul_apply, smul_eq_mul, ringSymbol_eq_stdAddChar, mul_sub,
    mul_add, mul_one, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
    Pi.zero_apply]
  ring

/-- **The spectrum of the ring** is `tR e^{-ik} + tL e^{ik}` with `k ∈ (2π/n) ℤ`. -/
theorem hasEigenvalue_ringMatrix_iff [NeZero n] (hn : 3 ≤ n) (tR tL : ℝ) (E : ℂ) :
    (∃ ψ : ZMod n → ℂ, ψ ≠ 0 ∧ ringMatrix 0 (tR : ℂ) tL *ᵥ ψ = E • ψ)
      ↔ ∃ m : ZMod n, E = ringSymbol tR tL (2 * π * m.val / n) := by
  constructor
  · rintro ⟨ψ, hψ, h⟩
    obtain ⟨m, hm⟩ : ∃ m, ZMod.dft ψ m ≠ 0 := by
      by_contra! h0
      exact hψ (ZMod.dft.injective (by rw [map_zero]; exact funext h0))
    refine ⟨m, mul_right_cancel₀ hm ?_⟩
    have hshift : ∀ a : ZMod n, ZMod.dft (fun j => ψ (j + a)) m
        = ZMod.stdAddChar (a * m) * ZMod.dft ψ m := fun a => by
      simp only [ZMod.dft_apply, smul_eq_mul, mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun j => ?_
      rw [Equiv.coe_addRight, ← mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    have hfun : E • ψ = (tR : ℂ) • (fun j => ψ (j + -1)) + (tL : ℂ) • fun j => ψ (j + 1) := by
      rw [← h]
      funext j
      simp [ringMatrix_mulVec hn, sub_eq_add_neg]
    have := congrArg (fun f => ZMod.dft f m) hfun
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hshift,
      neg_one_mul, one_mul] at this
    rw [this, ringSymbol_eq_stdAddChar]
    ring
  · rintro ⟨m, rfl⟩
    refine ⟨fun j => ZMod.stdAddChar (m * j), fun h => ?_,
      ringMatrix_mulVec_planeWave hn tR tL m⟩
    have := congrFun h 0
    rw [mul_zero, AddChar.map_zero_eq_one] at this
    exact one_ne_zero this

end Lattice

/-- **The open spectrum lies strictly inside the ellipse** of the ring, for `tR ≠ tL`. -/
theorem chainEnergy_inside_ellipse (n k : ℕ) {tR tL : ℝ} (hR : 0 < tR) (hL : 0 < tL)
    (h : tR ≠ tL) :
    ((chainEnergy n tR tL k : ℂ).re / (tR + tL)) ^ 2
      + ((chainEnergy n tR tL k : ℂ).im / (tR - tL)) ^ 2 < 1 := by
  have h2 : (2 * √(tR * tL)) ^ 2 < (tR + tL) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hR hL).le]
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    linear_combination this
  have h3 : chainEnergy n tR tL k ^ 2 ≤ (2 * √(tR * tL)) ^ 2 := by
    rw [chainEnergy, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)
  rw [ofReal_re, ofReal_im, zero_div, zero_pow two_ne_zero, add_zero, div_pow,
    div_lt_one (by positivity)]
  exact h3.trans_lt h2

/-! ### The winding number -/

/-- The **winding number** `(1/2πi) ∮ dE(k) / (E(k) - E)` of the spectrum of the ring around
`E`. It has this meaning when `E` is not on the curve. -/
noncomputable def symbolWinding (tR tL : ℝ) (E : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∫ k in (0 : ℝ)..2 * π, deriv (ringSymbol tR tL) k / (ringSymbol tR tL k - E)

theorem hasDerivAt_ringSymbol (tR tL k : ℝ) :
    HasDerivAt (ringSymbol tR tL)
      (tR * (exp (-(k * I)) * -I) + tL * (exp (k * I) * I)) k := by
  have h : HasDerivAt (fun k : ℝ => (k : ℂ) * I) I k := by
    simpa using (hasDerivAt_id k).ofReal_comp.mul_const I
  exact (h.neg.cexp.const_mul (tR : ℂ)).add (h.cexp.const_mul (tL : ℂ))

private theorem bloch_ne_zero {β : ℂ} (hβ : ‖β‖ ≠ 1) (k : ℝ) : bloch (-β) 1 k ≠ 0 :=
  (gapped_iff _ _).mpr (by rwa [norm_neg, norm_one]) k

/-- The winding number of the ellipse is that of the two factors of
`tL w² - E w + tR = tL (w - β₁) (w - β₂)`, less one for the factor `1/w`. -/
theorem symbolWinding_eq {tR tL : ℝ} (hL : tL ≠ 0) {E β₁ β₂ : ℂ} (hs : β₁ + β₂ = E / tL)
    (hp : β₁ * β₂ = tR / tL) (h1 : ‖β₁‖ ≠ 1) (h2 : ‖β₂‖ ≠ 1) :
    symbolWinding tR tL E = windingNumber (-β₁) 1 + windingNumber (-β₂) 1 - 1 := by
  have hL' : (tL : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL
  have hE : E = tL * (β₁ + β₂) := by rw [hs, mul_div_cancel₀ _ hL']
  have hR : (tR : ℂ) = tL * (β₁ * β₂) := by rw [hp, mul_div_cancel₀ _ hL']
  have hint : ∀ β : ℂ, ‖β‖ ≠ 1 → IntervalIntegrable
      (fun k => deriv (bloch (-β) 1) k / bloch (-β) 1 k) MeasureTheory.volume 0 (2 * π) := by
    intro β hβ
    have hd : deriv (bloch (-β) 1) = fun k : ℝ => 1 * (exp (k * I) * I) :=
      funext fun k => (hasDerivAt_bloch (-β) 1 k).deriv
    refine (Continuous.div ?_ ?_ (bloch_ne_zero hβ)).intervalIntegrable _ _
    · rw [hd]
      fun_prop
    · unfold bloch
      fun_prop
  have hpt : ∀ k : ℝ, deriv (ringSymbol tR tL) k / (ringSymbol tR tL k - E)
      = deriv (bloch (-β₁) 1) k / bloch (-β₁) 1 k
        + deriv (bloch (-β₂) 1) k / bloch (-β₂) 1 k - I := by
    intro k
    have e1 := bloch_ne_zero h1 k
    have e2 := bloch_ne_zero h2 k
    rw [(hasDerivAt_ringSymbol tR tL k).deriv, (hasDerivAt_bloch (-β₁) 1 k).deriv,
      (hasDerivAt_bloch (-β₂) 1 k).deriv]
    have hw := exp_ne_zero (k * I)
    have hf : ringSymbol tR tL k - E
        = tL * (bloch (-β₁) 1 k * bloch (-β₂) 1 k) / exp (k * I) := by
      rw [ringSymbol, bloch, bloch, exp_neg, hE, hR]
      field_simp
      ring
    rw [hf, exp_neg, hR]
    field_simp
    simp only [bloch]
    ring
  rw [symbolWinding, intervalIntegral.integral_congr fun k _ => hpt k,
    intervalIntegral.integral_sub ((hint _ h1).add (hint _ h2)) intervalIntegrable_const,
    intervalIntegral.integral_add (hint _ h1) (hint _ h2), intervalIntegral.integral_const,
    windingNumber, windingNumber, sub_zero, mul_sub, mul_add, Complex.real_smul]
  congr 1
  push_cast
  exact inv_mul_cancel₀ two_pi_I_ne_zero

/-- The roots of `tL β² - E β + tR` for `E` inside or outside the ellipse, if `tR < tL`. -/
theorem exists_roots {tR tL : ℝ} (hR : 0 < tR) (h : tR < tL) (E : ℂ) :
    ∃ β₁ β₂ : ℂ, β₁ + β₂ = E / tL ∧ β₁ * β₂ = tR / tL ∧ ‖β₂‖ ≤ ‖β₁‖ ∧
      ((E.re / (tR + tL)) ^ 2 + (E.im / (tR - tL)) ^ 2 < 1 → ‖β₁‖ < 1) ∧
      (1 < (E.re / (tR + tL)) ^ 2 + (E.im / (tR - tL)) ^ 2 → 1 < ‖β₁‖ ∧ ‖β₂‖ < 1) := by
  have hL : 0 < tL := hR.trans h
  obtain ⟨a, b, hs, hp, hab⟩ : ∃ a b : ℂ, a + b = E / tL ∧ a * b = tR / tL ∧ ‖b‖ ≤ ‖a‖ := by
    obtain ⟨a, b, hs, hp⟩ := exists_add_eq_mul_eq (E / tL) (tR / tL)
    rcases le_total ‖b‖ ‖a‖ with h | h
    · exact ⟨a, b, hs, hp, h⟩
    · exact ⟨b, a, by rwa [add_comm], by rwa [mul_comm], h⟩
  have key := inside_ellipse_iff_roots hR h hs hp hab
  have e : (E.re / (tL + tR)) ^ 2 + (E.im / (tL - tR)) ^ 2
      = (E.re / (tR + tL)) ^ 2 + (E.im / (tR - tL)) ^ 2 := by
    rw [add_comm tL, ← neg_sub tR, div_neg, neg_sq]
  rw [e] at key
  have hprod : ‖a‖ * ‖b‖ = tR / tL := by
    rw [← norm_mul, hp, norm_div, norm_real, norm_real, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg hL.le]
  have hq : tR / tL < 1 := (div_lt_one hL).mpr h
  refine ⟨a, b, hs, hp, hab, key.1.mp, fun hout => ?_⟩
  have h1 : 1 < ‖a‖ := by
    rcases lt_trichotomy ‖a‖ 1 with h1 | h1 | h1
    · exact absurd (key.1.mpr h1) (not_lt.mpr hout.le)
    · -- on the ellipse itself
      have hb : ‖b‖ = tR / tL := by rwa [h1, one_mul] at hprod
      have ha0 : a ≠ 0 := norm_pos_iff.mp (h1 ▸ one_pos)
      obtain ⟨k, hk⟩ := (norm_eq_one_iff a).mp h1
      have hE : E = ringSymbol tR tL k := by
        have e1 : (tL : ℂ) * (a + b) = E := by
          rw [hs, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hL.ne')]
        have e2 : (tL : ℂ) * (a * b) = tR := by
          rw [hp, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hL.ne')]
        have e3 : (tR : ℂ) * a⁻¹ = tL * b := by
          rw [← e2]
          field_simp
        rw [ringSymbol, exp_neg, hk, e3, ← e1]
        ring
      rw [hE, ringSymbol_mem_ellipse (by positivity) h.ne] at hout
      exact absurd hout (lt_irrefl _)
    · exact h1
  refine ⟨h1, ?_⟩
  have : ‖b‖ < ‖a‖ * ‖b‖ := by
    have hb : 0 < ‖b‖ := by
      refine (norm_nonneg b).lt_of_ne fun h0 => ?_
      rw [← h0, mul_zero] at hprod
      exact (div_pos hR hL).ne hprod
    exact lt_mul_of_one_lt_left hb h1
  exact this.trans (hprod ▸ hq)

/-- **Inside the ellipse the winding number is `±1`**: it is `1` for `tR < tL` and `-1` for
`tL < tR`. -/
theorem symbolWinding_of_inside {tR tL : ℝ} (hR : 0 < tR) (hL : 0 < tL) (h : tR ≠ tL) {E : ℂ}
    (hE : (E.re / (tR + tL)) ^ 2 + (E.im / (tR - tL)) ^ 2 < 1) :
    symbolWinding tR tL E = if tR < tL then 1 else -1 := by
  split_ifs with hlt
  · obtain ⟨β₁, β₂, hs, hp, h21, hin, -⟩ := exists_roots hR hlt E
    have h1 := hin hE
    have h2 := h21.trans_lt h1
    rw [symbolWinding_eq hL.ne' hs hp h1.ne h2.ne,
      windingNumber_of_norm_lt (by rwa [norm_neg, norm_one]),
      windingNumber_of_norm_lt (by rwa [norm_neg, norm_one])]
    ring
  · have hlt' : tL < tR := lt_of_le_of_ne (not_lt.mp hlt) h.symm
    obtain ⟨γ₁, γ₂, hs, hp, h21, hin, -⟩ := exists_roots hL hlt' E
    have h1 : ‖γ₁‖ < 1 := hin (by rwa [add_comm tL, ← neg_sub tR, div_neg, neg_sq])
    have h2 := h21.trans_lt h1
    have hR' : (tR : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
    have hL' : (tL : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
    have hp0 : γ₁ * γ₂ ≠ 0 := by
      rw [hp]
      exact div_ne_zero hL' hR'
    have g1 := left_ne_zero_of_mul hp0
    have g2 := right_ne_zero_of_mul hp0
    have hinv : ∀ γ : ℂ, γ ≠ 0 → ‖γ‖ < 1 → 1 < ‖γ⁻¹‖ := fun γ h0 h => by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr h
    have i1 := hinv _ g1 h1
    have i2 := hinv _ g2 h2
    have hs' : γ₁⁻¹ + γ₂⁻¹ = E / tL := by
      rw [inv_add_inv g1 g2, hs, hp]
      field_simp
    have hp' : γ₁⁻¹ * γ₂⁻¹ = tR / tL := by
      rw [← _root_.mul_inv, hp, inv_div]
    rw [symbolWinding_eq hL.ne' hs' hp' i1.ne' i2.ne',
      windingNumber_of_norm_gt (by rwa [norm_neg, norm_one]),
      windingNumber_of_norm_gt (by rwa [norm_neg, norm_one])]
    ring

/-- **Outside the ellipse the winding number is zero.** -/
theorem symbolWinding_of_outside {tR tL : ℝ} (hR : 0 < tR) (hL : 0 < tL) (h : tR ≠ tL) {E : ℂ}
    (hE : 1 < (E.re / (tR + tL)) ^ 2 + (E.im / (tR - tL)) ^ 2) :
    symbolWinding tR tL E = 0 := by
  rcases h.lt_or_gt with hlt | hlt
  · obtain ⟨β₁, β₂, hs, hp, -, -, hout⟩ := exists_roots hR hlt E
    obtain ⟨h1, h2⟩ := hout hE
    rw [symbolWinding_eq hL.ne' hs hp h1.ne' h2.ne,
      windingNumber_of_norm_gt (by rwa [norm_neg, norm_one]),
      windingNumber_of_norm_lt (by rwa [norm_neg, norm_one])]
    ring
  · obtain ⟨γ₁, γ₂, hs, hp, -, -, hout⟩ := exists_roots hL hlt E
    obtain ⟨h1, h2⟩ := hout (by rwa [add_comm tL, ← neg_sub tR, div_neg, neg_sq])
    have hR' : (tR : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
    have hL' : (tL : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
    have hp0 : γ₁ * γ₂ ≠ 0 := by
      rw [hp]
      exact div_ne_zero hL' hR'
    have g1 := left_ne_zero_of_mul hp0
    have g2 := right_ne_zero_of_mul hp0
    have i1 : ‖γ₁⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ h1
    have i2 : 1 < ‖γ₂⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr g2)).mpr h2
    have hs' : γ₁⁻¹ + γ₂⁻¹ = E / tL := by
      rw [inv_add_inv g1 g2, hs, hp]
      field_simp
    have hp' : γ₁⁻¹ * γ₂⁻¹ = tR / tL := by
      rw [← _root_.mul_inv, hp, inv_div]
    rw [symbolWinding_eq hL.ne' hs' hp' i1.ne i2.ne',
      windingNumber_of_norm_lt (by rwa [norm_neg, norm_one]),
      windingNumber_of_norm_gt (by rwa [norm_neg, norm_one])]
    ring

/-! ### The random walk with a drift -/

section Walk

variable {n : ℕ} [NeZero n]

/-- The plane wave `p j = e^{(E - (a+b)) t} e^{2πi m j/n}` solves the master equation
`ṗ j = a p (j-1) + b p (j+1) - (a + b) p j` of the walk on the ring. -/
theorem hasDerivAt_walk_planeWave (hn : 3 ≤ n) (a b : ℝ) (m j : ZMod n) (t : ℝ) :
    let p : ℝ → ZMod n → ℂ := fun s i =>
      exp ((ringSymbol a b (2 * π * m.val / n) - (a + b)) * s) * ZMod.stdAddChar (m * i)
    HasDerivAt (fun s => p s j)
      (a * p t (j - 1) + b * p t (j + 1) - (a + b) * p t j) t := by
  intro p
  set c := ringSymbol a b (2 * π * m.val / n) - (a + b) with hc
  have h := congrFun (ringMatrix_mulVec_planeWave hn a b m) j
  rw [ringMatrix_mulVec hn, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
    add_zero] at h
  have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
    simpa using (hasDerivAt_id t).ofReal_comp.const_mul c
  refine (h1.cexp.mul_const (ZMod.stdAddChar (m * j))).congr_deriv ?_
  simp only [p, ← hc]
  rw [hc]
  linear_combination -(exp (c * t)) * h

/-- **The walk conserves probability**: the right-hand sides of the master equation add up to
zero. -/
theorem sum_deriv_walk_eq_zero (a b : ℂ) (p : ZMod n → ℂ) :
    ∑ j, (a * p (j - 1) + b * p (j + 1) - (a + b) * p j) = 0 := by
  have h1 : ∑ j, p (j - 1) = ∑ j, p j := Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ => rfl
  have h2 : ∑ j, p (j + 1) = ∑ j, p j := Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h1, h2]
  ring

end Walk

end PhysicsMath.CondensedMatter.NonHermitian
