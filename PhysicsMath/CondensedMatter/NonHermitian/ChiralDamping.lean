module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.CondensedMatter.NonHermitian.Loss
public import PhysicsMath.CondensedMatter.NonHermitian.Pseudospectrum
public import PhysicsMath.Mathematics.PartialPermutationSum
public import PhysicsMath.Mathematics.PropagatorResidual

/-!
# Relaxation that depends on the boundary

The chain of `HatanoNelson` with a uniform loss rate `κ` of the amplitude, `K = H - iκ`. The ring
and the open chain relax at different rates; a long open chain first follows the ring.

## Physical assumptions
Those of `HatanoNelson` and the uniform loss `κ`, an input; `Loss` gives a system with such a `K`
on a ring, with `κ = |tR - tL|`: there a ring with `4 ∣ n` has a state that does not decay at all.

## Main results
- `im_ring_chiralDamping_le`, `exists_ring_chiralDamping_eq`: **on the ring the slowest mode decays
  at the rate `κ - |tR - tL|`** (reached if `4 ∣ n`)
- `im_open_chiralDamping`: **with open ends every mode decays at the rate `κ`**
- `exists_transient_of_open`: **but a long open chain has states that for times of the order of
  its length decay no faster than `½ e^{-(κ - μ) t}`, for any `μ < |tR - tL|`**

## Not covered
The relaxation of the correlation matrix of fermions, for which Song, Yao and Wang found this
effect, and the exact time at which the open chain leaves the behaviour of the ring.

## References
- F. Song, S. Yao, Z. Wang, *Non-Hermitian skin effect and chiral damping in open quantum systems*,
  Phys. Rev. Lett. **123**, 170401 (2019)
-/

@[expose] public section

open Matrix Finset Filter Complex NormedSpace
open scoped Topology Real

namespace PhysicsMath.CondensedMatter.NonHermitian

open PhysicsMath.Mathematics

variable {tR tL : ℝ}

/-- On the ring no mode decays more slowly than at the rate `κ - |tR - tL|`. -/
theorem im_ring_chiralDamping_le (κ k : ℝ) :
    (ringSymbol tR tL k - I * κ).im ≤ |tR - tL| - κ := by
  rw [sub_im, ringSymbol_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add,
    abs_sub_comm]
  refine sub_le_sub_right ((le_abs_self _).trans ?_) κ
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one k)

/-- If the number of sites is a multiple of `4`, a plane wave of the ring decays at exactly the
rate `κ - |tR - tL|`. -/
theorem exists_ring_chiralDamping_eq {n : ℕ} [NeZero n] (hn : 4 ∣ n) (κ : ℝ) :
    ∃ m : ZMod n, (ringSymbol tR tL (2 * π * m.val / n) - I * κ).im = |tR - tL| - κ := by
  obtain ⟨q, hq⟩ := hn
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact NeZero.ne n (by simpa using hq)
  have key : ∀ j : ℕ, j < 4 → ((j * q : ℕ) : ZMod n).val = j * q := fun j hj =>
    ZMod.val_natCast_of_lt (by
      rw [hq]
      exact Nat.mul_lt_mul_of_pos_right hj (Nat.pos_of_ne_zero hq0))
  have hang : ∀ j : ℕ, 2 * π * (j * q : ℕ) / n = j * (π / 2) := fun j => by
    rw [hq]
    push_cast
    field_simp
    ring
  have him : ∀ k, (ringSymbol tR tL k - I * κ).im = (tL - tR) * Real.sin k - κ := fun k => by
    rw [sub_im, ringSymbol_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
      zero_add]
  rcases le_total tR tL with h | h
  · refine ⟨(1 * q : ℕ), ?_⟩
    rw [him, key 1 (by norm_num), hang, Nat.cast_one, one_mul, Real.sin_pi_div_two,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), mul_one]
  · refine ⟨(3 * q : ℕ), ?_⟩
    rw [him, key 3 (by norm_num), hang,
      show ((3 : ℕ) : ℝ) * (π / 2) = π / 2 + π by push_cast; ring, Real.sin_add_pi,
      Real.sin_pi_div_two, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- **With open ends every mode decays at the rate `κ`.** -/
theorem im_open_chiralDamping (hR : 0 < tR) (hL : 0 < tL) {n : ℕ} (κ : ℝ) {E : ℂ}
    {ψ : Fin n → ℂ} (hψ0 : ψ ≠ 0)
    (hψ : (hoppingMatrix n tR tL - scalar (Fin n) (I * κ)) *ᵥ ψ = E • ψ) : E.im = -κ := by
  have h : hoppingMatrix n tR tL *ᵥ ψ = (E + I * κ) • ψ := by
    rw [sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec,
      sub_eq_iff_eq_add] at hψ
    rw [hψ, add_smul]
  obtain ⟨k, -, c, hc⟩ := exists_eq_smul_skinMode hR hL h hψ0
  have hc0 : c ≠ 0 := fun h0 => hψ0 (by rw [hc, h0, zero_smul])
  have h2 : (E + I * κ) • ψ = (chainEnergy n tR tL k : ℂ) • ψ := by
    rw [← h, hc, mulVec_smul, hoppingMatrix_mulVec_skinMode hR hL, smul_comm]
  have h3 := congrArg Complex.im (smul_left_injective ℂ hψ0 h2)
  rw [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add,
    ofReal_im] at h3
  linarith

/-- The norm of the Hamiltonian of the open chain does not exceed `tR + tL`. -/
theorem norm_hoppingMatrix_le (hR : 0 ≤ tR) (hL : 0 ≤ tL) (n : ℕ) :
    ‖toEuclideanCLM (𝕜 := ℂ) (hoppingMatrix n tR tL)‖ ≤ tR + tL := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hR hL) fun v => ?_
  set u : Fin n → ℂ := WithLp.ofLp v with hu
  set a : Fin n → ℂ := fun i => ∑ j : Fin n, if (i : ℕ) = j + 1 then u j else 0 with ha
  set b : Fin n → ℂ := fun i => ∑ j : Fin n, if (j : ℕ) = i + 1 then u j else 0 with hb
  have hsplit : toEuclideanCLM (𝕜 := ℂ) (hoppingMatrix n tR tL) v
      = (tR : ℂ) • WithLp.toLp 2 a + (tL : ℂ) • WithLp.toLp 2 b := by
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    rw [ofLp_toEuclideanCLM]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha,
      hb, mul_sum, ← sum_add_distrib, mulVec, dotProduct, ← hu]
    refine sum_congr rfl fun j _ => ?_
    rw [hoppingMatrix, of_apply]
    by_cases h : (i : ℕ) = j + 1
    · have h' : (j : ℕ) ≠ i + 1 := by omega
      rw [ite_eq_left h, ite_eq_left h, ite_eq_right h', mul_zero, add_zero]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_add, ite_mul, zero_mul, mul_ite,
        mul_zero]
  have hle : ∀ w : Fin n → ℂ, ∑ i, ‖w i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2 → ‖WithLp.toLp 2 w‖ ≤ ‖v‖ := by
    intro w hw
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rwa [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h1 := hle a (sum_sq_partialPermutation_le u (fun i j => (i : ℕ) = j + 1)
    (fun i j k h h' => Fin.ext (by omega)) fun i k j h h' => Fin.ext (h.trans h'.symm))
  have h2 := hle b (sum_sq_partialPermutation_le u (fun i j => (j : ℕ) = i + 1)
    (fun i j k h h' => Fin.ext (h.trans h'.symm)) fun i k j h h' => Fin.ext (by omega))
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_real, norm_real, Real.norm_of_nonneg hR,
    Real.norm_of_nonneg hL, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hR) (mul_le_mul_of_nonneg_left h2 hL)

/-- **A long open chain first relaxes like the ring**: for `0 ≤ μ < |tR - tL|` there is `c > 0`
such that every sufficiently long open chain has an initial state `ψ ≠ 0` whose norm, for all
times `0 ≤ t ≤ c n`, is at least half of `e^{(μ - κ) t} ‖ψ‖`, although each of its modes decays
like `e^{-κt}`. -/
theorem exists_transient_of_open (hR : 0 < tR) (hL : 0 < tL) (κ : ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : μ < |tR - tL|) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ ψ : EuclideanSpace ℂ (Fin n), ψ ≠ 0 ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ c * n →
        Real.exp ((μ - κ) * t) / 2 * ‖ψ‖
          ≤ ‖nonHermitianPropagator (toEuclideanCLM (𝕜 := ℂ)
              (hoppingMatrix n tR tL - scalar (Fin n) (I * κ))) t ψ‖ := by
  have h : tR ≠ tL := fun h => by
    rw [h, sub_self, abs_zero] at hμ
    exact absurd hμ0 (not_le.mpr hμ)
  have hE : ((I * μ).re / (tR + tL)) ^ 2 + ((I * μ).im / (tR - tL)) ^ 2 < 1 := by
    rw [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    simp only [zero_mul, one_mul, sub_self, zero_add, zero_div]
    rw [zero_pow two_ne_zero, zero_add, div_pow,
      div_lt_one (sq_pos_of_ne_zero (sub_ne_zero.mpr h)), ← sq_abs (tR - tL)]
    exact pow_lt_pow_left₀ hμ hμ0 two_ne_zero
  obtain ⟨ρ, hρ0, hρ1, H⟩ := exists_pseudoEigenvector hR hL h hE
  have hmax : 0 ≤ max tR tL := le_max_of_le_left hR.le
  obtain ⟨c, hc0, hsmall⟩ := exists_eventually_mul_exp_mul_pow_le (K := tR + tL)
    (M := max tR tL) (ε := 1 / 2) (by positivity) hmax hρ0 hρ1 (by norm_num)
  refine ⟨c, hc0, ?_⟩
  filter_upwards [hsmall, eventually_gt_atTop 0] with n hsmall hn
  obtain ⟨φ, hφ0, hφ⟩ := H n hn
  set ψ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 φ with hψ
  refine ⟨ψ, fun h0 => hφ0 (by simpa [hψ] using congrArg WithLp.ofLp h0), fun t ht htc => ?_⟩
  set A := toEuclideanCLM (𝕜 := ℂ) (hoppingMatrix n tR tL) with hA
  set B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := -I • A with hB
  have hsplit : nonHermitianPropagator (toEuclideanCLM (𝕜 := ℂ)
      (hoppingMatrix n tR tL - scalar (Fin n) (I * κ))) t ψ
        = Real.exp (-κ * t) • exp (t • B) ψ := by
    have e1 : toEuclideanCLM (𝕜 := ℂ) (scalar (Fin n) (I * κ)) = (I * κ) • 1 := by
      rw [scalar_apply, ← smul_one_eq_diagonal, map_smul, map_one]
    rw [map_sub, e1, nonHermitianPropagator_sub_loss]
    rfl
  -- the vector is an approximate eigenvector of `-iH` with the eigenvalue `μ`
  have hres : ‖B ψ - (μ : ℂ) • ψ‖ ≤ max tR tL * (n + 1) * ρ ^ n * ‖ψ‖ := by
    have e : B ψ - (μ : ℂ) • ψ
        = -I • WithLp.toLp 2 ((hoppingMatrix n tR tL - scalar (Fin n) (I * μ)) *ᵥ φ) := by
      refine WithLp.ofLp_injective 2 ?_
      rw [hB, hψ, hA, _root_.smul_apply, toEuclideanCLM_toLp]
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, sub_mulVec, scalar_apply,
        ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, smul_sub, smul_smul]
      rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    rw [e, norm_smul, norm_neg, norm_I, one_mul]
    exact hφ
  have hBn : ‖B‖ ≤ tR + tL := by
    rw [hB, norm_smul, norm_neg, norm_I, one_mul]
    exact norm_hoppingMatrix_le hR.le hL.le n
  have hmain : Real.exp (μ * t) / 2 * ‖ψ‖ ≤ ‖exp (t • B) ψ‖ := by
    have herr : t * Real.exp (t * (‖B‖ + ‖(μ : ℂ)‖)) * (max tR tL * (n + 1) * ρ ^ n)
        ≤ Real.exp (t * (μ : ℂ).re) / 2 := by
      rw [norm_real, Real.norm_of_nonneg hμ0, ofReal_re, mul_add, Real.exp_add]
      have h1 : t * Real.exp (t * ‖B‖) * (max tR tL * (n + 1) * ρ ^ n) ≤ 1 / 2 := by
        refine le_trans ?_ (hsmall t ht htc)
        gcongr
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (t * μ)).le
      linear_combination this
    have := le_norm_exp_smul_apply B μ ψ ht hres herr
    rwa [ofReal_re, mul_comm t] at this
  rw [hsplit, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    show (μ - κ) * t = -κ * t + μ * t by ring, Real.exp_add, mul_div_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le

end PhysicsMath.CondensedMatter.NonHermitian
