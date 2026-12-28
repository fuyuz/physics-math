module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import PhysicsMath.CondensedMatter.BoseCondensate.MeanField.Depletion

/-!
# Observables of one particle in a condensate

If the fraction `α` of particles outside the state `φ` is small, the measurements on one particle
are those of the wave function `φ`: `|⟨ψ, B₁ ψ⟩ - ⟨φ, B φ⟩| ≤ 3 ‖B‖ √α`. With the main theorem of
`Depletion.lean` the one-particle density matrix of `N` bosons tends to `|φ t⟩⟨φ t|` and the mean
fraction of particles at a site to `|φ t x|²` as `N → ∞`.

## Physical assumptions
- Those of `Basic.lean`, and the Born rule for the meaning of expectation values.

## Main results
- `norm_inner_atFactor_sub_le`: the estimate for one-particle observables
- `abs_occupation_div_sub_le`: the mean fraction of particles at a site
- `tendsto_inner_atFactor`, `tendsto_densityMatrix`, `tendsto_occupation_div`: the limits

## Not covered
Correlations of several particles and the fluctuations around the mean values.

## References
- P. Pickl, *A simple derivation of mean field limits for quantum systems*, Lett. Math. Phys.
  **97**, 151 (2011)
- A. Knowles, P. Pickl, *Mean-field dynamics: singular potentials and rate of convergence*, Commun.
  Math. Phys. **298**, 101 (2010)
-/

@[expose] public section

open scoped InnerProductSpace Matrix ComplexConjugate Topology
open Matrix PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Foundations Filter

namespace PhysicsMath.CondensedMatter.BoseCondensate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
variable {ħ M : ℝ} {h : Matrix ι ι ℂ} {w : ι → ι → ℝ} {φ : ℝ → EuclideanSpace ℂ ι}

/-- `|φ⟩⟨φ| B |φ⟩⟨φ| = ⟨φ, B φ⟩ |φ⟩⟨φ|`. -/
theorem rankOne_mul_mul_rankOne (f : EuclideanSpace ℂ ι) (B : Matrix ι ι ℂ) :
    rankOneMatrix f * B * rankOneMatrix f
      = ⟪f, toEuclideanCLM (𝕜 := ℂ) B f⟫_ℂ • rankOneMatrix f := by
  have h : star f.ofLp ᵥ* B ⬝ᵥ f.ofLp = ⟪f, toEuclideanCLM (𝕜 := ℂ) B f⟫_ℂ := by
    rw [← dotProduct_mulVec, dotProduct_comm, EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  rw [rankOneMatrix, vecMulVec_mul, vecMulVec_mul_vecMulVec, h, vecMulVec_smul]

/-- **One-particle observables**: in a normalized vector with `δ = ‖q_j ψ‖`,
`|⟨ψ, B_j ψ⟩ - ⟨φ, B φ⟩| ≤ 3 ‖B‖ δ`. -/
theorem norm_inner_atFactor_sub_le {f : EuclideanSpace ℂ ι} (hf : ‖f‖ = 1) {ψ : PowerSpace ι N}
    (hψ : ‖ψ‖ = 1) (j : Fin N) (B : Matrix ι ι ℂ) :
    ‖⟪ψ, atFactor j B ψ⟫_ℂ - ⟪f, toEuclideanCLM (𝕜 := ℂ) B f⟫_ℂ‖
      ≤ 3 * ‖toEuclideanCLM (𝕜 := ℂ) B‖ * ‖atFactor j (1 - rankOneMatrix f) ψ‖ := by
  set P := atFactor (N := N) j (rankOneMatrix f) with hP
  set A := atFactor (N := N) j B with hA
  set β := ⟪f, toEuclideanCLM (𝕜 := ℂ) B f⟫_ℂ with hβ
  set b := ‖toEuclideanCLM (𝕜 := ℂ) B‖ with hb
  set r := atFactor j (1 - rankOneMatrix f) ψ with hr
  have hPp : IsStarProjection P := (isStarProjection_rankOneMatrix hf).map (atFactor j)
  have hsum : P ψ + r = ψ := by
    rw [hP, hr, map_sub, map_one, _root_.sub_apply, one_apply_eq_self, add_sub_cancel]
  have hsq : ((‖P ψ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, P ψ⟫_ℂ :=
    norm_sq_atFactor_of_isStarProjection (isStarProjection_rankOneMatrix hf) j ψ
  have hpyth : ‖P ψ‖ ^ 2 + ‖r‖ ^ 2 = 1 := by
    have h1 := norm_sq_atFactor_of_isStarProjection
      (isStarProjection_rankOneMatrix hf).one_sub j ψ
    rw [← hr] at h1
    have h2 : ⟪ψ, P ψ⟫_ℂ + ⟪ψ, r⟫_ℂ = 1 := by
      rw [← inner_add_right, hsum, inner_self_eq_norm_sq_to_K, hψ]
      simp
    rw [← h1, ← hsq] at h2
    exact_mod_cast h2
  have hr1 : ‖r‖ ≤ 1 := by
    have h1 : ‖r‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖P ψ‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h1
  have hp1 : ‖P ψ‖ ≤ 1 := by
    have h1 : ‖P ψ‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖r‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h1
  have hAn : ∀ v, ‖A v‖ ≤ b * ‖v‖ := norm_atFactor_apply_le j B
  have hb0 : 0 ≤ b := norm_nonneg _
  have hβb : ‖β‖ ≤ b := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hf, one_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
    rw [hf, mul_one]
  have hPAP : ⟪P ψ, A (P ψ)⟫_ℂ = β * (‖P ψ‖ ^ 2 : ℝ) := by
    have h1 : P (A (P ψ)) = β • P ψ := by
      have h2 := congrArg (atFactor (N := N) j) (rankOne_mul_mul_rankOne f B)
      rw [map_mul, map_mul, map_smul] at h2
      exact DFunLike.congr_fun h2 ψ
    have hs := hPp.isSelfAdjoint.isSymmetric ψ (A (P ψ))
    rw [ContinuousLinearMap.coe_coe] at hs
    rw [hs, h1, inner_smul_right, hsq]
  have hsplit : ⟪ψ, A ψ⟫_ℂ - β
      = -(β * (‖r‖ ^ 2 : ℝ)) + ⟪P ψ, A r⟫_ℂ + ⟪r, A ψ⟫_ℂ := by
    have h1 : ⟪ψ, A ψ⟫_ℂ = ⟪P ψ, A (P ψ)⟫_ℂ + ⟪P ψ, A r⟫_ℂ + ⟪r, A ψ⟫_ℂ := by
      rw [← inner_add_right, ← map_add, hsum, ← inner_add_left, hsum]
    have h2 : ‖P ψ‖ ^ 2 = 1 - ‖r‖ ^ 2 := by linarith
    rw [h1, hPAP, h2, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have t1 : ‖-(β * (‖r‖ ^ 2 : ℝ))‖ ≤ b * ‖r‖ := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    refine mul_le_mul hβb ?_ (sq_nonneg _) hb0
    rw [sq]
    exact mul_le_of_le_one_left (norm_nonneg _) hr1
  have t2 : ‖⟪P ψ, A r⟫_ℂ‖ ≤ b * ‖r‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    exact (mul_le_mul hp1 (hAn r) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have t3 : ‖⟪r, A ψ⟫_ℂ‖ ≤ b * ‖r‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 := hAn ψ
    rw [hψ, mul_one] at h1
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (mul_comm _ _)
  rw [hsplit]
  refine (norm_add₃_le ..).trans ?_
  linarith

/-- The estimate for one-particle observables in terms of the depletion of a symmetric state. -/
theorem norm_inner_atFactor_sub_le_sqrt_depletion {f : EuclideanSpace ℂ ι} (hf : ‖f‖ = 1)
    {ψ : PowerSpace ι N} (hs : IsSymmetricVector ψ) (hψ : ‖ψ‖ = 1) (j : Fin N)
    (B : Matrix ι ι ℂ) :
    ‖⟪ψ, atFactor j B ψ⟫_ℂ - ⟪f, toEuclideanCLM (𝕜 := ℂ) B f⟫_ℂ‖
      ≤ 3 * ‖toEuclideanCLM (𝕜 := ℂ) B‖ * √(depletion f ψ) := by
  rw [depletion_eq_of_isSymmetricVector hs f j, Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_atFactor_sub_le hf hψ j B

/-- **The mean fraction of particles at the site `a`** differs from `|φ a|²` by at most
`3 √α`. -/
theorem abs_occupation_div_sub_le {f : EuclideanSpace ℂ ι} (hf : ‖f‖ = 1) {ψ : PowerSpace ι N}
    (hN : N ≠ 0) (hs : IsSymmetricVector ψ) (hψ : ‖ψ‖ = 1) (a : ι) :
    |expectation (occupation a) ψ / N - ‖f a‖ ^ 2| ≤ 3 * √(depletion f ψ) := by
  set D : Matrix ι ι ℂ := diagonal fun b => ((if b = a then 1 else 0 : ℝ) : ℂ) with hD
  set j : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩ with hj
  have hDp : IsStarProjection (toEuclideanCLM (𝕜 := ℂ) D) := by
    refine IsStarProjection.map ?_ (toEuclideanCLM (𝕜 := ℂ))
    constructor
    · change D * D = D
      rw [hD, diagonal_mul_diagonal]
      congr 1
      funext b
      split_ifs <;> simp
    · change Dᴴ = D
      rw [hD, diagonal_conjTranspose]
      congr 1
      funext b
      simp
  have hDf : ⟪f, toEuclideanCLM (𝕜 := ℂ) D f⟫_ℂ = (‖f a‖ ^ 2 : ℝ) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single a]
    · have h1 : toEuclideanCLM (𝕜 := ℂ) D f a = f a := by
        refine (mulVec_diagonal _ _ a).trans ?_
        simp
      rw [h1, inner_self_eq_norm_sq_to_K]
      simp
    · intro b _ hb
      have h1 : toEuclideanCLM (𝕜 := ℂ) D f b = 0 := by
        refine (mulVec_diagonal _ _ b).trans ?_
        simp [hb]
      rw [h1, inner_zero_right]
    · simp
  have hocc : expectation (occupation a) ψ / N = (⟪ψ, atFactor j D ψ⟫_ℂ).re := by
    have h1 : ⟪ψ, occupation a ψ⟫_ℂ = N * ⟪ψ, atFactor j D ψ⟫_ℂ := by
      rw [occupation_eq_sum, _root_.sum_apply, inner_sum]
      simp only [← hD, fun i => hs.inner_atFactor_eq D i j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    rw [expectation, h1, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
      mul_div_cancel_left₀ _ hN']
  have h1 := norm_inner_atFactor_sub_le_sqrt_depletion hf hs hψ j D
  rw [hDf] at h1
  rw [hocc, ← Complex.ofReal_re (‖f a‖ ^ 2), ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (h1.trans ?_)
  have h2 : ‖toEuclideanCLM (𝕜 := ℂ) D‖ ≤ 1 := hDp.norm_le
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-! ### The limit of many particles -/

section Limit

variable {hh : h.IsHermitian} {ψ : (n : ℕ) → ℝ → PowerSpace ι (n + 2)}

/-- `√α → 0` as `N → ∞` for initial product states. -/
theorem tendsto_sqrt_depletion (hw : ∀ a b, w a b = w b a) (hM : ∀ a b, |w a b| ≤ M)
    (hφ : SolvesHartree ħ h w φ) (hφ1 : ‖φ 0‖ = 1)
    (hψ : ∀ n, IsSchrodingerEvolution ħ (nBodyHamiltonian (n + 2) hh w) (ψ n))
    (h0 : ∀ n, ψ n 0 = productState (n + 2) (φ 0)) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    Tendsto (fun n => c * √(depletion (φ t) (ψ n t))) atTop (𝓝 0) := by
  simpa using ((tendsto_depletion hw hM hφ hφ1 hψ h0 ht).sqrt).const_mul c

/-- The states of the `N` bosons stay symmetric and normalized. -/
theorem isSymmetricVector_and_norm_of_productState (hw : ∀ a b, w a b = w b a)
    {f : EuclideanSpace ℂ ι} (hf : ‖f‖ = 1) {χ : ℝ → PowerSpace ι N}
    (hχ : IsSchrodingerEvolution ħ (nBodyHamiltonian N hh w) χ) (h0 : χ 0 = productState N f)
    (t : ℝ) : IsSymmetricVector (χ t) ∧ ‖χ t‖ = 1 := by
  refine ⟨isSymmetricVector_of_schrodinger hw hχ ?_ t, (hχ.norm_eq t 0).trans ?_⟩
  · rw [h0]
    exact isSymmetricVector_productState _
  · rw [h0]
    exact norm_productState hf

/-- **The measurements on one particle tend to those of the wave function `φ t`**, which solves the
equation of Hartree, as `N → ∞`. -/
theorem tendsto_inner_atFactor (hw : ∀ a b, w a b = w b a) (hM : ∀ a b, |w a b| ≤ M)
    (hφ : SolvesHartree ħ h w φ) (hφ1 : ‖φ 0‖ = 1)
    (hψ : ∀ n, IsSchrodingerEvolution ħ (nBodyHamiltonian (n + 2) hh w) (ψ n))
    (h0 : ∀ n, ψ n 0 = productState (n + 2) (φ 0)) {t : ℝ} (ht : 0 ≤ t) (B : Matrix ι ι ℂ) :
    Tendsto (fun n => ⟪ψ n t, atFactor 0 B (ψ n t)⟫_ℂ) atTop
      (𝓝 ⟪φ t, toEuclideanCLM (𝕜 := ℂ) B (φ t)⟫_ℂ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_sqrt_depletion hw hM hφ hφ1 hψ h0 ht (3 * ‖toEuclideanCLM (𝕜 := ℂ) B‖))
  obtain ⟨hs, hn⟩ := isSymmetricVector_and_norm_of_productState hw hφ1 (hψ n) (h0 n) t
  exact norm_inner_atFactor_sub_le_sqrt_depletion ((hφ.norm_eq hh t 0).trans hφ1) hs hn 0 B

/-- **The one-particle density matrix tends to `|φ t⟩⟨φ t|`**: `⟨ψ, (|b⟩⟨a|)₁ ψ⟩ →
φ a conj (φ b)`. -/
theorem tendsto_densityMatrix (hw : ∀ a b, w a b = w b a) (hM : ∀ a b, |w a b| ≤ M)
    (hφ : SolvesHartree ħ h w φ) (hφ1 : ‖φ 0‖ = 1)
    (hψ : ∀ n, IsSchrodingerEvolution ħ (nBodyHamiltonian (n + 2) hh w) (ψ n))
    (h0 : ∀ n, ψ n 0 = productState (n + 2) (φ 0)) {t : ℝ} (ht : 0 ≤ t) (a b : ι) :
    Tendsto (fun n => ⟪ψ n t, atFactor 0 (single b a 1) (ψ n t)⟫_ℂ) atTop
      (𝓝 (rankOneMatrix (φ t) a b)) := by
  have h1 : ⟪φ t, toEuclideanCLM (𝕜 := ℂ) (single b a 1) (φ t)⟫_ℂ = rankOneMatrix (φ t) a b := by
    have h2 : (toEuclideanCLM (𝕜 := ℂ) (single b a 1) (φ t)).ofLp = Pi.single b (φ t a) := by
      rw [ofLp_toEuclideanCLM, single_mulVec, one_mul]
      rfl
    rw [EuclideanSpace.inner_eq_star_dotProduct, h2, single_dotProduct]
    rfl
  rw [← h1]
  exact tendsto_inner_atFactor hw hM hφ hφ1 hψ h0 ht _

/-- **The fraction of particles at a site tends to `|φ t a|²`** as `N → ∞`. -/
theorem tendsto_occupation_div (hw : ∀ a b, w a b = w b a) (hM : ∀ a b, |w a b| ≤ M)
    (hφ : SolvesHartree ħ h w φ) (hφ1 : ‖φ 0‖ = 1)
    (hψ : ∀ n, IsSchrodingerEvolution ħ (nBodyHamiltonian (n + 2) hh w) (ψ n))
    (h0 : ∀ n, ψ n 0 = productState (n + 2) (φ 0)) {t : ℝ} (ht : 0 ≤ t) (a : ι) :
    Tendsto (fun n => expectation (occupation a) (ψ n t) / (n + 2 : ℕ)) atTop
      (𝓝 (‖φ t a‖ ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_sqrt_depletion hw hM hφ hφ1 hψ h0 ht 3)
  obtain ⟨hs, hn⟩ := isSymmetricVector_and_norm_of_productState hw hφ1 (hψ n) (h0 n) t
  exact abs_occupation_div_sub_le ((hφ.norm_eq hh t 0).trans hφ1) (by lia) hs hn a

end Limit

end PhysicsMath.CondensedMatter.BoseCondensate
