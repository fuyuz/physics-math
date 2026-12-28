module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Star
public import PhysicsMath.CondensedMatter.BoseCondensate.MeanField.Conservation
public import PhysicsMath.CondensedMatter.BoseCondensate.MeanField.Observables

/-!
# A condensate on two sites: oscillations and self-trapping

Two wells connected by tunneling, with a contact interaction: `h = -K σ_x`, `w = U δ`,
`iħ φ₀' = U |φ₀|² φ₀ - K φ₁`, `iħ φ₁' = U |φ₁|² φ₁ - K φ₀`. The imbalance `z = |φ₀|² - |φ₁|²`
oscillates if there is no interaction. A strong interaction locks the particles in one well:
`(U/4) z² - 2K Re(φ̄₀ φ₁)` is conserved, and if it exceeds `|K|` in absolute value, `z` never
changes its sign.

## Physical assumptions
- Those of `MeanField/Basic.lean`; the two-site Hamiltonian is an input.

## Main definitions
- `tunneling K`, `imbalance φ`, `coherence φ`

## Main results
- `SolvesHartree.twoSiteEnergy_eq`: the conserved quantity
- `two_mul_coherence_sq_le`: `(2 Re (φ̄₀ φ₁))² ≤ 1 - z²`
- `imbalance_ne_zero_of_lt_energy`, `imbalance_pos_iff_of_lt_energy`: **self-trapping**
- `le_imbalance_of_all_in_one_well`: `z t ≥ √(1 - (4K/U)²)` for `U > 4|K|`
- `imbalance_eq_cos`: `z t = cos (2Kt/ħ)` without interaction
- `abs_occupation_sub_imbalance_le`: the same imbalance in the system of `N` bosons, up to
  `O(1/√N)`

## Not covered
Times of order `N` or longer, where the system of `N` bosons shows collapse and revival and
tunnels between the two trapped states.

## References
- A. Smerzi, S. Fantoni, S. Giovanazzi, S. R. Shenoy, *Quantum coherent atomic tunneling between
  two trapped Bose–Einstein condensates*, Phys. Rev. Lett. **79**, 4950 (1997)
- G. J. Milburn, J. Corney, E. M. Wright, D. F. Walls, *Quantum dynamics of an atomic
  Bose–Einstein condensate in a double-well potential*, Phys. Rev. A **55**, 4318 (1997)
-/

@[expose] public section

open scoped InnerProductSpace Matrix ComplexConjugate
open Matrix PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Foundations

namespace PhysicsMath.CondensedMatter.BoseCondensate

variable {ħ K U : ℝ} {φ : ℝ → EuclideanSpace ℂ (Fin 2)}

/-- The tunneling Hamiltonian `-K σ_x` of two wells. -/
def tunneling (K : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, -K; -K, 0]

theorem isHermitian_tunneling (K : ℝ) : (tunneling K).IsHermitian := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [tunneling]

theorem contact_comm {ι : Type*} [DecidableEq ι] (g : ℝ) (a b : ι) :
    contact g a b = contact g b a := by
  simp [contact, eq_comm]

/-- The **imbalance** `z = |φ₀|² - |φ₁|²` of the two wells. -/
noncomputable def imbalance (f : EuclideanSpace ℂ (Fin 2)) : ℝ := ‖f 0‖ ^ 2 - ‖f 1‖ ^ 2

/-- The **coherence** `Re (φ̄₀ φ₁)` between the two wells. -/
noncomputable def coherence (f : EuclideanSpace ℂ (Fin 2)) : ℝ := (conj (f 0) * f 1).re

theorem norm_sq_add_norm_sq (f : EuclideanSpace ℂ (Fin 2)) :
    ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- The energy of Hartree of the two wells in terms of the imbalance and the coherence. -/
theorem hartreeEnergy_tunneling (K U : ℝ) (f : EuclideanSpace ℂ (Fin 2)) :
    hartreeEnergy (tunneling K) (contact U) f
      = U / 4 * imbalance f ^ 2 - 2 * K * coherence f + U / 4 * (‖f‖ ^ 2) ^ 2 := by
  have h1 : (⟪f, toEuclideanCLM (𝕜 := ℂ) (tunneling K) f⟫_ℂ).re = -(2 * K * coherence f) := by
    have h2 : (toEuclideanCLM (𝕜 := ℂ) (tunneling K) f).ofLp = ![-K * f 1, -K * f 0] := by
      rw [ofLp_toEuclideanCLM]
      funext i
      fin_cases i <;> simp [tunneling, mulVec, dotProduct, Fin.sum_univ_two]
    rw [PiLp.inner_apply, Fin.sum_univ_two, h2]
    simp only [cons_val_zero, cons_val_one, RCLike.inner_apply, coherence, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hartreeEnergy, expectation, h1, ← norm_sq_add_norm_sq, imbalance]
  simp only [Fin.sum_univ_two, contact, Fin.isValue, ite_true,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false, zero_mul,
    add_zero, zero_add]
  ring

/-- **The conserved energy of the two wells**: `(U/4) z² - 2K Re (φ̄₀ φ₁)`. -/
theorem SolvesHartree.twoSiteEnergy_eq (hφ : SolvesHartree ħ (tunneling K) (contact U) φ)
    (t₁ t₂ : ℝ) :
    U / 4 * imbalance (φ t₁) ^ 2 - 2 * K * coherence (φ t₁)
      = U / 4 * imbalance (φ t₂) ^ 2 - 2 * K * coherence (φ t₂) := by
  have h := hφ.hartreeEnergy_eq (isHermitian_tunneling K) (contact_comm U) t₁ t₂
  rw [hartreeEnergy_tunneling, hartreeEnergy_tunneling,
    hφ.norm_eq (isHermitian_tunneling K) t₁ t₂] at h
  exact add_right_cancel h

/-- The coherence is limited by the imbalance: `(2 Re (φ̄₀ φ₁))² ≤ 1 - z²`. -/
theorem two_mul_coherence_sq_le {f : EuclideanSpace ℂ (Fin 2)} (hf : ‖f‖ = 1) :
    (2 * coherence f) ^ 2 ≤ 1 - imbalance f ^ 2 := by
  have h1 : |coherence f| ≤ ‖f 0‖ * ‖f 1‖ := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, Complex.norm_conj]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow] at h2
  have h3 := norm_sq_add_norm_sq f
  rw [hf, one_pow] at h3
  have h4 : 1 - imbalance f ^ 2 = 4 * (‖f 0‖ ^ 2 * ‖f 1‖ ^ 2) := by
    rw [imbalance, ← one_pow 2, ← h3]
    ring
  rw [h4, mul_pow]
  linarith

theorem SolvesHartree.continuous_imbalance {h : Matrix (Fin 2) (Fin 2) ℂ}
    {w : Fin 2 → Fin 2 → ℝ} (hφ : SolvesHartree ħ h w φ) :
    Continuous fun t => imbalance (φ t) := by
  have hc : ∀ i, Continuous fun t => φ t i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp hφ.differentiable.continuous
  exact ((hc 0).norm.pow 2).sub ((hc 1).norm.pow 2)

/-- **Self-trapping**: if the conserved energy `(U/4) z² - 2K Re (φ̄₀ φ₁)` exceeds `|K|` in absolute
value at the start, the imbalance never vanishes. -/
theorem imbalance_ne_zero_of_lt_energy (hφ : SolvesHartree ħ (tunneling K) (contact U) φ)
    (h1 : ‖φ 0‖ = 1) (hE : |K| < |U / 4 * imbalance (φ 0) ^ 2 - 2 * K * coherence (φ 0)|)
    (t : ℝ) : imbalance (φ t) ≠ 0 := by
  intro hz
  rw [hφ.twoSiteEnergy_eq 0 t, hz] at hE
  have hn : ‖φ t‖ = 1 := (hφ.norm_eq (isHermitian_tunneling K) t 0).trans h1
  have h2 := two_mul_coherence_sq_le hn
  rw [hz] at h2
  have h3 : |2 * coherence (φ t)| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have h4 : |U / 4 * (0 : ℝ) ^ 2 - 2 * K * coherence (φ t)| ≤ |K| := by
    have e : U / 4 * (0 : ℝ) ^ 2 - 2 * K * coherence (φ t) = -(K * (2 * coherence (φ t))) := by
      ring
    rw [e, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h3
  exact absurd hE (not_lt.2 h4)

/-- **Self-trapping**: under the same condition the imbalance never changes its sign. -/
theorem imbalance_pos_iff_of_lt_energy (hφ : SolvesHartree ħ (tunneling K) (contact U) φ)
    (h1 : ‖φ 0‖ = 1) (hE : |K| < |U / 4 * imbalance (φ 0) ^ 2 - 2 * K * coherence (φ 0)|)
    (t : ℝ) : 0 < imbalance (φ t) ↔ 0 < imbalance (φ 0) := by
  have hne := imbalance_ne_zero_of_lt_energy hφ h1 hE
  have key : ∀ a b : ℝ, 0 < imbalance (φ a) → 0 < imbalance (φ b) := by
    intro a b ha
    refine lt_of_le_of_ne (le_of_not_gt fun hb => ?_) (hne b).symm
    obtain ⟨c, _, hc⟩ := intermediate_value_uIcc (a := a) (b := b)
      hφ.continuous_imbalance.continuousOn
      (show (0 : ℝ) ∈ Set.uIcc (imbalance (φ a)) (imbalance (φ b)) from
        Set.mem_uIcc.2 (Or.inr ⟨hb.le, ha.le⟩))
    exact hne c hc
  exact ⟨key t 0, key 0 t⟩

/-- **All particles start in one well** and the interaction is strong, `U > 4|K|`: at all times the
imbalance is at least `√(1 - (4K/U)²)`. -/
theorem le_imbalance_of_all_in_one_well (hφ : SolvesHartree ħ (tunneling K) (contact U) φ)
    (h0 : ‖φ 0 0‖ = 1) (h1 : φ 0 1 = 0) (hU : 4 * |K| < U) (t : ℝ) :
    √(1 - (4 * K / U) ^ 2) ≤ imbalance (φ t) := by
  have hU0 : 0 < U := lt_of_le_of_lt (by positivity) hU
  have hz0 : imbalance (φ 0) = 1 := by simp [imbalance, h0, h1]
  have hc0 : coherence (φ 0) = 0 := by simp [coherence, h1]
  have hn0 : ‖φ 0‖ = 1 := by
    have h := norm_sq_add_norm_sq (φ 0)
    rw [h0, h1, norm_zero] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by linarith)
  have hE : |K| < |U / 4 * imbalance (φ 0) ^ 2 - 2 * K * coherence (φ 0)| := by
    rw [hz0, hc0, one_pow, mul_one, mul_zero, sub_zero, abs_of_pos (by linarith : (0 : ℝ) < U / 4)]
    linarith
  have hpos : 0 < imbalance (φ t) :=
    (imbalance_pos_iff_of_lt_energy hφ hn0 hE t).2 (by rw [hz0]; exact one_pos)
  have hn : ‖φ t‖ = 1 := (hφ.norm_eq (isHermitian_tunneling K) t 0).trans hn0
  have hcons := hφ.twoSiteEnergy_eq t 0
  rw [hz0, hc0, one_pow, mul_one, mul_zero, sub_zero] at hcons
  have hco := two_mul_coherence_sq_le hn
  set z := imbalance (φ t) with hz
  set c := coherence (φ t) with hc
  have h2 : U * (1 - z ^ 2) = -(4 * K * (2 * c)) := by linear_combination -4 * hcons
  have h3 : (U * (1 - z ^ 2)) ^ 2 ≤ (4 * K) ^ 2 * (1 - z ^ 2) := by
    rw [h2, neg_sq, mul_pow]
    exact mul_le_mul_of_nonneg_left hco (sq_nonneg _)
  have hy : 0 ≤ 1 - z ^ 2 := le_trans (sq_nonneg _) hco
  have h4 : 1 - z ^ 2 ≤ (4 * K / U) ^ 2 := by
    rcases hy.eq_or_lt with h | h
    · rw [← h]; positivity
    · rw [div_pow, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ h
      calc (1 - z ^ 2) * U ^ 2 * (1 - z ^ 2) = (U * (1 - z ^ 2)) ^ 2 := by ring
        _ ≤ (4 * K) ^ 2 * (1 - z ^ 2) := h3
  rw [Real.sqrt_le_left hpos.le]
  linarith

/-! ### Without interaction -/

/-- The solution without interaction that starts in the first well. -/
noncomputable def rabiSolution (ħ K : ℝ) (t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(Real.cos (K * t / ħ) : ℂ), Complex.I * Real.sin (K * t / ħ)]

theorem solvesHartree_rabiSolution (hħ : 0 < ħ) (K : ℝ) :
    SolvesHartree ħ (tunneling K) (contact 0) (rabiSolution ħ K) := by
  have hx : ∀ t, HasDerivAt (fun s => K * s / ħ) (K / ħ) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul K).div_const ħ
  have hd : ∀ t, HasDerivAt (rabiSolution ħ K)
      !₂[((-Real.sin (K * t / ħ) * (K / ħ) : ℝ) : ℂ),
        Complex.I * ((Real.cos (K * t / ħ) * (K / ħ) : ℝ) : ℂ)] t := by
    intro t
    have h : HasDerivAt (fun s => ![(Real.cos (K * s / ħ) : ℂ),
        Complex.I * Real.sin (K * s / ħ)])
        ![((-Real.sin (K * t / ħ) * (K / ħ) : ℝ) : ℂ),
          Complex.I * ((Real.cos (K * t / ħ) * (K / ħ) : ℝ) : ℂ)] t := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact (hx t).cos.ofReal_comp
      · exact (hx t).sin.ofReal_comp.const_mul Complex.I
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t h
  refine ⟨hħ, fun t => (hd t).differentiableAt, fun t => ?_⟩
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  have hM : hartreeMatrix (tunneling K) (contact 0) (rabiSolution ħ K t) = tunneling K := by
    have h : (fun a => (meanPotential (contact 0) (rabiSolution ħ K t) a : ℂ)) = 0 := by
      funext a
      simp [meanPotential, contact]
    rw [hartreeMatrix, h, diagonal_zero', add_zero]
  rw [(hd t).deriv, hM]
  refine PiLp.ext fun i => ?_
  rw [ofLp_toEuclideanCLM]
  fin_cases i
  · simp [rabiSolution, tunneling, mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
  · simp [rabiSolution, tunneling, mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    rw [Complex.I_sq]
    ring

/-- **Without interaction the particles oscillate between the wells**: if all start in the first
one, `z t = cos (2Kt/ħ)`. -/
theorem imbalance_eq_cos (hφ : SolvesHartree ħ (tunneling K) (contact 0) φ)
    (h0 : φ 0 0 = 1) (h1 : φ 0 1 = 0) (t : ℝ) :
    imbalance (φ t) = Real.cos (2 * K * t / ħ) := by
  have hħ := hφ.hbar_pos
  have hr := solvesHartree_rabiSolution hħ K
  have hsa : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℂ) (tunneling K)) := by
    have : IsSelfAdjoint (tunneling K) := isHermitian_tunneling K
    exact this.map (toEuclideanCLM (𝕜 := ℂ))
  have hlin : ∀ {χ : ℝ → EuclideanSpace ℂ (Fin 2)},
      SolvesHartree ħ (tunneling K) (contact 0) χ → ∀ s,
      (Complex.I * ħ) • deriv χ s = toEuclideanCLM (𝕜 := ℂ) (tunneling K) (χ s) := by
    intro χ hχ s
    have h : (fun a => (meanPotential (contact 0) (χ s) a : ℂ)) = 0 := by
      funext a
      simp [meanPotential, contact]
    rw [hχ.eq s, hartreeMatrix, h, diagonal_zero', add_zero]
  have hd : IsSchrodingerEvolution ħ
      (⟨toEuclideanCLM (𝕜 := ℂ) (tunneling K), hsa⟩ : Observable (EuclideanSpace ℂ (Fin 2)))
      fun s => φ s - rabiSolution ħ K s := by
    refine ⟨hħ, hφ.differentiable.sub hr.differentiable, fun s => ?_⟩
    rw [deriv_fun_sub (hφ.differentiable s) (hr.differentiable s), smul_sub, hlin hφ, hlin hr,
      ← map_sub]
  have h2 := hd.norm_eq t 0
  have h3 : φ 0 - rabiSolution ħ K 0 = 0 := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [rabiSolution, h0, h1]
  rw [h3, norm_zero, norm_eq_zero, sub_eq_zero] at h2
  have e : 2 * K * t / ħ = 2 * (K * t / ħ) := by ring
  rw [h2, imbalance, e, Real.cos_two_mul']
  simp [rabiSolution, Complex.norm_real, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-! ### The system of `N` bosons -/

/-- **The imbalance in the system of `N` bosons** follows that of the equation of Hartree: if all
particles start in the state `φ 0`, `⟨n₀ - n₁⟩/N` differs from `z t` by at most
`6 √((e^{6|U|t/ħ} - 1)/(6(N-1)))`. -/
theorem abs_occupation_sub_imbalance_le {N : ℕ} (hN : 2 ≤ N)
    (hφ : SolvesHartree ħ (tunneling K) (contact U) φ) (hφ1 : ‖φ 0‖ = 1)
    {ψ : ℝ → PowerSpace (Fin 2) N}
    (hψ : IsSchrodingerEvolution ħ
      (nBodyHamiltonian N (isHermitian_tunneling K) (contact U)) ψ)
    (h0 : ψ 0 = productState N (φ 0)) {t : ℝ} (ht : 0 ≤ t) :
    |expectation (occupation 0 - occupation 1) (ψ t) / N - imbalance (φ t)|
      ≤ 6 * √((Real.exp (6 * |U| * t / ħ) - 1) / (6 * ((N : ℝ) - 1))) := by
  have hM : ∀ a b : Fin 2, |contact U a b| ≤ |U| := fun a b => by
    rw [contact]
    split_ifs
    · exact le_rfl
    · simp
  have hn : ‖φ t‖ = 1 := (hφ.norm_eq (isHermitian_tunneling K) t 0).trans hφ1
  obtain ⟨hs, hψ1⟩ := isSymmetricVector_and_norm_of_productState (contact_comm U) hφ1 hψ h0 t
  have hα := Real.sqrt_le_sqrt
    (depletion_le_of_productState hN (contact_comm U) hM hψ hφ hφ1 h0 ht)
  have hocc : ∀ a : Fin 2, |expectation (occupation a) (ψ t) / N - ‖φ t a‖ ^ 2|
      ≤ 3 * √(depletion (φ t) (ψ t)) := fun a =>
    abs_occupation_div_sub_le hn (by lia) hs hψ1 a
  have hsub : expectation (occupation 0 - occupation 1) (ψ t)
      = expectation (occupation 0) (ψ t) - expectation (occupation 1) (ψ t) := by
    simp only [expectation, _root_.sub_apply, inner_sub_right, Complex.sub_re]
  have e : expectation (occupation 0 - occupation 1) (ψ t) / N - imbalance (φ t)
      = (expectation (occupation 0) (ψ t) / N - ‖φ t 0‖ ^ 2)
        - (expectation (occupation 1) (ψ t) / N - ‖φ t 1‖ ^ 2) := by
    rw [hsub, imbalance]
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith [hocc 0, hocc 1]

end PhysicsMath.CondensedMatter.BoseCondensate
