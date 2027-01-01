module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import PhysicsMath.CondensedMatter.NonHermitian.Ring
public import PhysicsMath.Mathematics.NormalApproximateEigenvector

/-!
# What the spectrum of the open chain does not show

The open chain of `HatanoNelson` has a real spectrum. Still, every energy inside the ellipse of
`Ring` is almost an eigenvalue: there are vectors with an exponentially small residual
`‖(H - E) ψ‖`, and the half-infinite chain has an exact eigenvector. For a normal matrix, in
particular a Hermitian one, this cannot happen.

## Physical assumptions
Those of `HatanoNelson`: the hopping amplitudes are inputs that describe the system.

## Main results
- `exists_halfChain_eigenvector`: for `tR < tL` the chain on `0, 1, 2, …` has a square summable
  eigenvector for every `E` strictly inside the ellipse
- `exists_pseudoEigenvector`: **the open chain of `n` sites has a vector with
  `‖(H - E) ψ‖ ≤ max(tR, tL) (n+1) ρ^n ‖ψ‖`, `ρ < 1`**, for every `E` strictly inside
- `eventually_not_normal`: long chains with `tR ≠ tL` are not normal; the residual becomes smaller
  than the distance to the spectrum

## References
- Z. Gong et al., *Topological phases of non-Hermitian systems*, Phys. Rev. X **8**, 031079 (2018)
- N. Okuma, K. Kawabata, K. Shiozaki, M. Sato, *Topological origin of non-Hermitian skin effects*,
  Phys. Rev. Lett. **124**, 086801 (2020)
-/

@[expose] public section

open Matrix Finset Filter Complex
open scoped Topology

namespace PhysicsMath.CondensedMatter.NonHermitian

open PhysicsMath.Mathematics

variable {tR tL : ℝ}

/-- The two roots of `tL β² - E β + tR` for `E` inside the ellipse, `tR < tL`: both lie in the
unit disc. -/
theorem exists_roots_of_inside (hR : 0 < tR) (h : tR < tL) {E : ℂ}
    (hE : (E.re / (tR + tL)) ^ 2 + (E.im / (tR - tL)) ^ 2 < 1) :
    ∃ β₁ β₂ : ℂ, β₁ + β₂ = E / tL ∧ β₁ * β₂ = tR / tL ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ‖β₁‖ ≤ ρ ∧ ‖β₂‖ ≤ ρ := by
  obtain ⟨β₁, β₂, hs, hp, h21, hin, -⟩ := exists_roots hR h E
  have h0 : β₁ * β₂ ≠ 0 := by
    rw [hp]
    exact div_ne_zero (ofReal_ne_zero.mpr hR.ne') (ofReal_ne_zero.mpr (hR.trans h).ne')
  exact ⟨β₁, β₂, hs, hp, ‖β₁‖, norm_pos_iff.mpr (left_ne_zero_of_mul h0), hin hE, le_rfl, h21⟩

/-- The sum `h j = ∑ i ≤ j, β₁^i β₂^(j-i)` solves the equations of the chain:
`E h 0 = tL h 1` and `E h (j+1) = tR h j + tL h (j+2)`. -/
theorem symmetricPowerSum_solves {E β₁ β₂ : ℂ} (hL : tL ≠ 0) (hs : β₁ + β₂ = E / tL)
    (hp : β₁ * β₂ = tR / tL) :
    E * symmetricPowerSum β₁ β₂ 0 = tL * symmetricPowerSum β₁ β₂ 1 ∧
      ∀ j, E * symmetricPowerSum β₁ β₂ (j + 1)
        = tR * symmetricPowerSum β₁ β₂ j + tL * symmetricPowerSum β₁ β₂ (j + 2) := by
  have hL' : (tL : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL
  have hE : (tL : ℂ) * (β₁ + β₂) = E := by rw [hs, mul_div_cancel₀ _ hL']
  have hR : (tL : ℂ) * (β₁ * β₂) = tR := by rw [hp, mul_div_cancel₀ _ hL']
  constructor
  · rw [symmetricPowerSum_zero, symmetricPowerSum_one, mul_one, hE]
  · intro j
    rw [symmetricPowerSum_add_two, ← hE, ← hR]
    ring

/-- On the open chain the same amplitudes miss the eigenvalue equation at the last site only. -/
theorem sub_mulVec_symmetricPowerSum (n : ℕ) {E β₁ β₂ : ℂ} (hL : tL ≠ 0)
    (hs : β₁ + β₂ = E / tL) (hp : β₁ * β₂ = tR / tL) :
    (scalar (Fin n) E - hoppingMatrix n tR tL) *ᵥ (fun j : Fin n => symmetricPowerSum β₁ β₂ j)
      = fun i : Fin n => if (i : ℕ) + 1 = n then tL * symmetricPowerSum β₁ β₂ n else 0 := by
  set g : ℕ → ℂ := fun j => if j = 0 then 0 else symmetricPowerSum β₁ β₂ (j - 1) with hg
  have hv : (fun j : Fin n => symmetricPowerSum β₁ β₂ j) = fun j : Fin n => g (j + 1) := by
    funext j
    simp [hg]
  obtain ⟨h0, hrec⟩ := symmetricPowerSum_solves hL hs hp
  have heq : ∀ i : ℕ, E * g (i + 1) = tR * g i + tL * g (i + 2) := by
    intro i
    rcases i with _ | i
    · simpa [hg] using h0
    · simpa [hg] using hrec i
  funext i
  rw [sub_mulVec, Pi.sub_apply, hv, hoppingMatrix_mulVec_of_left_boundary _ _ _ (by simp [hg]),
    scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    heq]
  have : g (n + 1) = symmetricPowerSum β₁ β₂ n := by simp [hg]
  rw [this]
  ring

/-- **The half-infinite chain has an eigenvector for every energy inside the ellipse** if
`tR < tL`, normalizable and largest near the end. -/
theorem exists_halfChain_eigenvector (hR : 0 < tR) (h : tR < tL) {E : ℂ}
    (hE : (E.re / (tR + tL)) ^ 2 + (E.im / (tR - tL)) ^ 2 < 1) :
    ∃ ψ : ℕ → ℂ, ψ 0 = 1 ∧ Summable (fun j => ‖ψ j‖ ^ 2) ∧ E * ψ 0 = tL * ψ 1 ∧
      ∀ j, E * ψ (j + 1) = tR * ψ j + tL * ψ (j + 2) := by
  have hL : 0 < tL := hR.trans h
  obtain ⟨β₁, β₂, hs, hp, ρ, hρ0, hρ1, h1, h2⟩ := exists_roots_of_inside hR h hE
  obtain ⟨e0, erec⟩ := symmetricPowerSum_solves hL.ne' hs hp
  refine ⟨symmetricPowerSum β₁ β₂, symmetricPowerSum_zero _ _, ?_, e0, erec⟩
  set q := ρ ^ 2 with hq
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q < 1 := pow_lt_one₀ hρ0.le hρ1 two_ne_zero
  have hsum : Summable fun j : ℕ => ((j : ℝ) + 1) ^ 2 * q ^ j :=
    summable_of_sum_range_le (fun _ => by positivity) (sum_succ_sq_mul_pow_le hq0 hq1)
  refine hsum.of_nonneg_of_le (fun _ => sq_nonneg _) fun j => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_symmetricPowerSum_le h1 h2 j) 2).trans_eq ?_
  rw [mul_pow, ← pow_mul, mul_comm j, pow_mul]

/-- The case `tR < tL` of `exists_pseudoEigenvector`, with the residual at the last site. -/
private theorem exists_pseudo_of_lt (hR : 0 < tR) (h : tR < tL) {E : ℂ}
    (hE : (E.re / (tR + tL)) ^ 2 + (E.im / (tR - tL)) ^ 2 < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n, 0 < n → ∃ ψ : Fin n → ℂ, ψ ≠ 0 ∧
      ‖WithLp.toLp 2 ((hoppingMatrix n tR tL - scalar (Fin n) E) *ᵥ ψ)‖
        ≤ tL * (n + 1) * ρ ^ n * ‖WithLp.toLp 2 ψ‖ := by
  have hL : 0 < tL := hR.trans h
  obtain ⟨β₁, β₂, hs, hp, ρ, hρ0, hρ1, h1, h2⟩ := exists_roots_of_inside hR h hE
  refine ⟨ρ, hρ0.le, hρ1, fun n hn => ?_⟩
  set ψ : Fin n → ℂ := fun j => symmetricPowerSum β₁ β₂ j with hψ
  have hψ1 : 1 ≤ ‖WithLp.toLp 2 ψ‖ := by
    have := PiLp.norm_apply_le (WithLp.toLp 2 ψ) ⟨0, hn⟩
    simpa [hψ] using this
  refine ⟨ψ, fun h0 => ?_, ?_⟩
  · have := congrFun h0 ⟨0, hn⟩
    simp [hψ] at this
  have hres : (hoppingMatrix n tR tL - scalar (Fin n) E) *ᵥ ψ
      = Pi.single (⟨n - 1, by omega⟩ : Fin n) (-(tL * symmetricPowerSum β₁ β₂ n)) := by
    rw [← neg_sub, neg_mulVec, sub_mulVec_symmetricPowerSum n hL.ne' hs hp]
    funext i
    rw [Pi.neg_apply, Pi.single_apply]
    have : (i : ℕ) + 1 = n ↔ i = ⟨n - 1, by omega⟩ := by
      rw [Fin.ext_iff]
      change _ ↔ (i : ℕ) = n - 1
      omega
    simp only [this]
    split_ifs <;> simp
  rw [hres, PiLp.toLp_single, PiLp.norm_single, norm_neg, norm_mul, norm_real,
    Real.norm_of_nonneg hL.le]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hψ1)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_symmetricPowerSum_le h1 h2 n) hL.le

/-- **Every energy strictly inside the ellipse is almost an eigenvalue of the open chain**: there
is `ρ < 1` such that every chain of `n` sites has a vector `ψ ≠ 0` with
`‖(H - E) ψ‖ ≤ max(tR, tL) (n + 1) ρ^n ‖ψ‖`. -/
theorem exists_pseudoEigenvector (hR : 0 < tR) (hL : 0 < tL) (h : tR ≠ tL) {E : ℂ}
    (hE : (E.re / (tR + tL)) ^ 2 + (E.im / (tR - tL)) ^ 2 < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n, 0 < n → ∃ ψ : Fin n → ℂ, ψ ≠ 0 ∧
      ‖WithLp.toLp 2 ((hoppingMatrix n tR tL - scalar (Fin n) E) *ᵥ ψ)‖
        ≤ max tR tL * (n + 1) * ρ ^ n * ‖WithLp.toLp 2 ψ‖ := by
  rcases h.lt_or_gt with hlt | hlt
  · rw [max_eq_right hlt.le]
    exact exists_pseudo_of_lt hR hlt hE
  rw [max_eq_left hlt.le]
  obtain ⟨ρ, hρ0, hρ1, H⟩ := exists_pseudo_of_lt hL hlt (E := E)
    (by rwa [add_comm tL, ← neg_sub tR, div_neg, neg_sq])
  refine ⟨ρ, hρ0, hρ1, fun n hn => ?_⟩
  obtain ⟨ψ, hψ0, hψ⟩ := H n hn
  have hnorm : ∀ v : Fin n → ℂ, ‖WithLp.toLp 2 (v ∘ Fin.rev)‖ = ‖WithLp.toLp 2 v‖ := fun v => by
    simp only [EuclideanSpace.norm_eq]
    exact congrArg _ (Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl)
  have hrev : (hoppingMatrix n tR tL - scalar (Fin n) E) *ᵥ (ψ ∘ Fin.rev)
      = ((hoppingMatrix n tL tR - scalar (Fin n) E) *ᵥ ψ) ∘ Fin.rev := by
    have e : hoppingMatrix n tR tL - scalar (Fin n) E
        = (hoppingMatrix n tL tR - scalar (Fin n) E).submatrix Fin.revPerm Fin.revPerm := by
      ext i j
      have := congrFun (congrFun (hoppingMatrix_submatrix_rev (n := n) (tR := tL) (tL := tR)) i) j
      rw [submatrix_apply] at this
      simp [← this, diagonal_apply, Fin.rev_inj]
    rw [e, submatrix_mulVec_equiv]
    congr 2
    funext i
    simp [Function.comp]
  refine ⟨ψ ∘ Fin.rev, fun h0 => hψ0 (funext fun i => ?_), ?_⟩
  · have := congrFun h0 i.rev
    rwa [Function.comp_apply, Fin.rev_rev] at this
  · rw [hrev, hnorm, hnorm]
    exact hψ

/-- **Long chains with `tR ≠ tL` are not normal.** At `E = i (tL - tR)/2` the residual of
`exists_pseudoEigenvector` becomes smaller than the distance `|Im E|` of `E` from the real
spectrum, which is impossible for a normal matrix. -/
theorem eventually_not_normal (hR : 0 < tR) (hL : 0 < tL) (h : tR ≠ tL) :
    ∀ᶠ n in atTop, ¬ Commute (hoppingMatrix n tR tL)ᴴ (hoppingMatrix n tR tL) := by
  set E : ℂ := ((tL - tR) / 2 : ℝ) * I with hEdef
  have hE : (E.re / (tR + tL)) ^ 2 + (E.im / (tR - tL)) ^ 2 < 1 := by
    have e : (tL - tR) / 2 / (tR - tL) = -(1 / 2) := by
      have : tR - tL ≠ 0 := sub_ne_zero.mpr h
      field_simp
      ring
    rw [hEdef, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, mul_one, zero_div, e]
    norm_num
  have him : E.im ≠ 0 := by
    rw [hEdef, im_ofReal_mul, I_im, mul_one]
    exact div_ne_zero (sub_ne_zero.mpr h.symm) two_ne_zero
  obtain ⟨ρ, hρ0, hρ1, H⟩ := exists_pseudoEigenvector hR hL h hE
  have hlim : Tendsto (fun n : ℕ => max tR tL * (n + 1) * ρ ^ n) atTop (𝓝 0) := by
    have := ((tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)).const_mul (max tR tL)
    rw [add_zero, mul_zero] at this
    exact this.congr fun n => by ring
  filter_upwards [hlim.eventually_lt_const (abs_pos.mpr him), eventually_gt_atTop 0]
    with n hsmall hn hcomm
  obtain ⟨ψ, hψ0, hψ⟩ := H n hn
  set A := hoppingMatrix n tR tL with hA
  set M := A - scalar (Fin n) E with hM
  have hMM : Commute Mᴴ M := by
    have hc : ∀ (c : ℂ) (B : Matrix (Fin n) (Fin n) ℂ), Commute (scalar (Fin n) c) B :=
      fun c B => scalar_commute c (Commute.all c) B
    rw [hM, conjTranspose_sub, show (scalar (Fin n) E)ᴴ = scalar (Fin n) (star E) by
      rw [scalar_apply, diagonal_conjTranspose]; rfl]
    exact (hcomm.sub_right (hc E _).symm).sub_left ((hc _ A).sub_right (hc _ _))
  have hN : Commute (toEuclideanLin M).adjoint (toEuclideanLin M) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact hMM.map (toLpLinAlgEquiv 2 : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _)
  have hv0 : WithLp.toLp 2 ψ ≠ 0 := fun h0 => hψ0 (by simpa using congrArg WithLp.ofLp h0)
  obtain ⟨μ, hμ, hμle⟩ := exists_hasEigenvalue_norm_le_of_isStarNormal hN hv0
    (ε := max tR tL * (n + 1) * ρ ^ n) hψ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hMv : M *ᵥ WithLp.ofLp v = μ • WithLp.ofLp v := by
    have := congrArg WithLp.ofLp hv.apply_eq_smul
    rwa [toLpLin_apply] at this
  have hspec : μ + E ∈ spectrum ℂ A := by
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly,
      ← exists_mulVec_eq_zero_iff]
    refine ⟨WithLp.ofLp v, fun h0 => hv.2 (WithLp.ofLp_injective 2 h0), ?_⟩
    rw [hM, sub_mulVec] at hMv
    rw [sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, add_smul,
      ← hMv, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
    abel
  rw [hA, spectrum_hoppingMatrix hR hL] at hspec
  obtain ⟨k, hk⟩ := hspec
  have : μ.im = -E.im := by
    have := congrArg Complex.im hk
    rw [ofReal_im, add_im] at this
    linarith
  have h1 : |E.im| ≤ ‖μ‖ := by
    rw [← abs_neg, ← this]
    exact abs_im_le_norm μ
  exact absurd (h1.trans hμle) (not_le.mpr hsmall)

end PhysicsMath.CondensedMatter.NonHermitian
