module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import PhysicsMath.ParticlePhysics.NeutralMesons.Basic

/-!
# Mixing of a neutral meson with its antiparticle

The states `M` and `M̄` have the indices `0` and `1`, and `𝓗 = M - iΓ/2` with Hermitian
`2 × 2` matrices `M`, `Γ`. CPT symmetry makes the diagonal entries of `𝓗` equal. If both
off-diagonal entries are nonzero, the eigenvalues are `𝓗₀₀ ± r` with `r² = 𝓗₀₁ 𝓗₁₀`, with the
eigenvectors `(p, ±q)`, `q/p = r/𝓗₀₁`. A meson produced as `M` turns into `M̄` and back, with the
frequency `Δm/ħ`, while it decays.

If `|q/p| ≠ 1`, the transitions `M → M̄` and `M̄ → M` have different probabilities: CP is violated
in the mixing. This happens exactly if `Im (conj M₀₁ Γ₀₁) ≠ 0`.

## Physical assumptions
The equation of motion `iħ ψ' = (M - iΓ/2) ψ` (an input, see `Basic.lean`), CPT symmetry in the
form `𝓗₀₀ = 𝓗₁₁` (a hypothesis of the theorems), and the Born rule in the form `P = |⟨j, ψ⟩|²`.

## Main definitions
- `effectiveMatrix M Γ`, `mesonEvolution`, `mixingProbability`
- `mixingRatio M Γ = |𝓗₁₀|/|𝓗₀₁| = |q/p|²`

## Main results
- `eigenvector_add`, `eigenvector_sub`: eigenvalues and eigenvectors
- `mesonEvolution_eq`: the states at the time `t`
- `mixingProbability_self`, `mixingProbability_zero_one`, `mixingProbability_one_zero`
- `norm_sq_sub_norm_sq`, `mixingRatio_eq_one_iff`: CP violation in the mixing
- `mixing_asymmetry`: the asymmetry does not depend on the time
- `inner_eigenvectors_div`, `inner_mesonEigenvectors`: the overlap
  `⟨a, b⟩ = (|p|² - |q|²)/(|p|² + |q|²) = (1 - |q/p|²)/(1 + |q/p|²)`

## Not covered
The values of `M` and `Γ` (calculated from the weak interaction), a violation of CPT symmetry, the
eigenvectors in the case `𝓗₀₁ 𝓗₁₀ = 0`, and CP violation in the decays (see
`ParticlePhysics/CPViolatingDecays/`).

## References
- M. Gell-Mann, A. Pais, *Behavior of neutral particles under charge conjugation*, Phys. Rev. 97,
  1387 (1955)
- T. D. Lee, R. Oehme, C. N. Yang, *Remarks on possible noninvariance under time reversal and
  charge conjugation*, Phys. Rev. 106, 340 (1957)
-/

@[expose] public section

open Complex Matrix
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.ParticlePhysics.NeutralMesons

/-- The matrix `𝓗 = M - iΓ/2` in the basis of the meson and its antiparticle. -/
noncomputable def effectiveMatrix (M Γ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M - (I / 2) • Γ

/-- The state at the time `t` of a meson that was produced as `M` (`i = 0`) or `M̄` (`i = 1`). -/
noncomputable def mesonEvolution (ħ : ℝ) (M Γ : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) (t : ℝ) :
    EuclideanSpace ℂ (Fin 2) :=
  decayEvolution ħ (toEuclideanCLM (𝕜 := ℂ) M) (toEuclideanCLM (𝕜 := ℂ) Γ)
    (EuclideanSpace.single i 1) t

/-- The probability that a meson produced in the state `i` is found in the state `j` at the time
`t`. -/
noncomputable def mixingProbability (ħ : ℝ) (M Γ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2)
    (t : ℝ) : ℝ :=
  normSq (mesonEvolution ħ M Γ i t j)

/-- `|q/p|² = |𝓗₁₀|/|𝓗₀₁|`. -/
noncomputable def mixingRatio (M Γ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖effectiveMatrix M Γ 1 0‖ / ‖effectiveMatrix M Γ 0 1‖

variable {M Γ : Matrix (Fin 2) (Fin 2) ℂ} {r p q : ℂ}

/-- The operator of `𝓗` is the effective Hamiltonian of the operators of `M` and `Γ`. -/
theorem effectiveHamiltonian_toEuclideanCLM (M Γ : Matrix (Fin 2) (Fin 2) ℂ) :
    effectiveHamiltonian (toEuclideanCLM (𝕜 := ℂ) M) (toEuclideanCLM (𝕜 := ℂ) Γ)
      = toEuclideanCLM (𝕜 := ℂ) (effectiveMatrix M Γ) := by
  rw [effectiveHamiltonian, effectiveMatrix, map_sub, map_smul]

/-- The square roots `r` of `𝓗₀₁ 𝓗₁₀` exist. -/
theorem exists_sq_eq_offDiagonal (M Γ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ r : ℂ, r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0 :=
  IsAlgClosed.exists_pow_nat_eq _ two_pos

/-! ### Eigenvalues and eigenvectors -/

/-- **The eigenvector `(p, q)`** with `q = (r/𝓗₀₁) p` has the eigenvalue `𝓗₀₀ + r`. -/
theorem eigenvector_add (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1)
    (h01 : effectiveMatrix M Γ 0 1 ≠ 0)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0)
    (hq : q = r / effectiveMatrix M Γ 0 1 * p) :
    effectiveHamiltonian (toEuclideanCLM (𝕜 := ℂ) M) (toEuclideanCLM (𝕜 := ℂ) Γ) !₂[p, q]
      = (effectiveMatrix M Γ 0 0 + r) • !₂[p, q] := by
  rw [effectiveHamiltonian_toEuclideanCLM]
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  rw [ofLp_toEuclideanCLM]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, mulVec, dotProduct, Fin.sum_univ_two, WithLp.ofLp_smul,
      Pi.smul_apply, cons_val_zero, cons_val_one, cons_val_fin_one, smul_eq_mul, ← hCPT, hq]
  · field_simp
  · field_simp
    linear_combination (-p) * hr

/-- **The eigenvector `(p, -q)`** has the eigenvalue `𝓗₀₀ - r`. -/
theorem eigenvector_sub (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1)
    (h01 : effectiveMatrix M Γ 0 1 ≠ 0)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0)
    (hq : q = r / effectiveMatrix M Γ 0 1 * p) :
    effectiveHamiltonian (toEuclideanCLM (𝕜 := ℂ) M) (toEuclideanCLM (𝕜 := ℂ) Γ) !₂[p, -q]
      = (effectiveMatrix M Γ 0 0 - r) • !₂[p, -q] := by
  have h := eigenvector_add (r := -r) (p := p) (q := -q) hCPT h01 (by rw [neg_sq, hr])
    (by rw [hq, neg_div, neg_mul])
  rwa [← sub_eq_add_neg] at h

/-! ### The probabilities -/

/-- The amplitudes, with `η = q/p` and the factors `f± = exp (-i (𝓗₀₀ ± r) t/ħ)`. -/
theorem mesonEvolution_eq (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1)
    (h01 : effectiveMatrix M Γ 0 1 ≠ 0) (h10 : effectiveMatrix M Γ 1 0 ≠ 0)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (ħ t : ℝ) :
    let η := r / effectiveMatrix M Γ 0 1
    let fp := exp (-(I * (effectiveMatrix M Γ 0 0 + r) * t / ħ))
    let fm := exp (-(I * (effectiveMatrix M Γ 0 0 - r) * t / ħ))
    mesonEvolution ħ M Γ 0 t = !₂[(fp + fm) / 2, η * ((fp - fm) / 2)] ∧
      mesonEvolution ħ M Γ 1 t = !₂[η⁻¹ * ((fp - fm) / 2), (fp + fm) / 2] := by
  intro η fp fm
  have hr0 : r ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hr
    exact mul_ne_zero h01 h10 hr.symm
  have hη : η ≠ 0 := div_ne_zero hr0 h01
  have hp := eigenvector_add (p := 1) (q := η) hCPT h01 hr (mul_one _).symm
  have hm := eigenvector_sub (p := 1) (q := η) hCPT h01 hr (mul_one _).symm
  have evolve : ∀ c d : ℂ,
      decayEvolution ħ (toEuclideanCLM (𝕜 := ℂ) M) (toEuclideanCLM (𝕜 := ℂ) Γ)
        (c • !₂[1, η] + d • !₂[1, -η]) t = (c * fp) • !₂[1, η] + (d * fm) • !₂[1, -η] := by
    intro c d
    have ep := decayEvolution_of_eigenvector hp ħ t
    have em := decayEvolution_of_eigenvector hm ħ t
    rw [decayEvolution] at ep em ⊢
    rw [map_add, map_smul, map_smul, ep, em, smul_smul, smul_smul]
  have e0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))
      = (1 / 2 : ℂ) • !₂[1, η] + (1 / 2 : ℂ) • !₂[1, -η] := by
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    fin_cases i <;> simp; ring
  have e1 : (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 2))
      = (η⁻¹ / 2) • !₂[1, η] + (-(η⁻¹ / 2)) • !₂[1, -η] := by
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    fin_cases i <;> simp
    field_simp
    ring
  constructor
  · rw [mesonEvolution, e0, evolve]
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    fin_cases i <;> simp <;> ring
  · rw [mesonEvolution, e1, evolve]
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    fin_cases i <;> simp
    · ring
    · field_simp

/-- The amplitudes if `𝓗₀₁ 𝓗₁₀ = 0`: the part `N` of `𝓗` off the diagonal has `N² = 0`, and the
state `i` becomes `e^{-i𝓗₀₀t/ħ} (1 - itN/ħ)` applied to it. -/
private theorem mesonEvolution_apply_of_mul_eq_zero
    (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1)
    (h : effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0 = 0) (ħ t : ℝ) (i j : Fin 2) :
    mesonEvolution ħ M Γ i t j = exp (-(I * effectiveMatrix M Γ 0 0 * t / ħ))
      * if j = i then 1 else -(I * t / ħ) * effectiveMatrix M Γ j i := by
  set a := effectiveMatrix M Γ 0 0 with ha
  let v : ℝ → Fin 2 → ℂ := fun s j => exp (-(I * a * s / ħ))
    * if j = i then 1 else -(I * s / ħ) * effectiveMatrix M Γ j i
  let ψ : ℝ → EuclideanSpace ℂ (Fin 2) := fun s => WithLp.toLp 2 (v s)
  have hψ : IsDecayEvolution ħ (toEuclideanCLM (𝕜 := ℂ) M) (toEuclideanCLM (𝕜 := ℂ) Γ) ψ := by
    intro s
    rw [effectiveHamiltonian_toEuclideanCLM]
    have hv : HasDerivAt v ((-(I / ħ)) • (effectiveMatrix M Γ *ᵥ v s)) s := by
      refine hasDerivAt_pi.2 fun j => ?_
      have hlin : ∀ c : ℂ, HasDerivAt (fun u : ℝ => c * u) c s := fun c => by
        simpa using (hasDerivAt_id s).ofReal_comp.const_mul c
      have he : HasDerivAt (fun u : ℝ => exp (-(I * a * u / ħ)))
          (exp (-(I * a * s / ħ)) * -(I * a / ħ)) s := by
        convert (hlin (-(I * a / ħ))).cexp using 1
        · funext u
          ring_nf
        · ring_nf
      have hp : HasDerivAt (fun u : ℝ => if j = i then 1
            else -(I * u / ħ) * effectiveMatrix M Γ j i)
          (if j = i then 0 else -(I / ħ) * effectiveMatrix M Γ j i) s := by
        split_ifs
        · exact hasDerivAt_const _ _
        · convert hlin (-(I / ħ) * effectiveMatrix M Γ j i) using 1
          funext u
          ring
      refine (he.mul hp).congr_deriv ?_
      simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two, v]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, ← hCPT, ← ha, one_ne_zero, zero_ne_one, ite_true,
          ite_false]
      · linear_combination (-(I / ħ) * (I * s / ħ) * exp (-(I * a * s / ħ))) * h
      · ring
      · ring
      · linear_combination (-(I / ħ) * (I * s / ħ) * exp (-(I * a * s / ħ))) * h
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.hasFDerivAt.comp_hasDerivAt s
      hv
  have h0 : ψ 0 = EuclideanSpace.single i 1 := by
    refine WithLp.ofLp_injective 2 (funext fun j => ?_)
    rcases eq_or_ne j i with rfl | hji
    · simp [ψ, v]
    · simp [ψ, v, hji]
  rw [mesonEvolution, ← h0, ← hψ.eq_decayEvolution]

/-- `|e^{-iat} (e^{-irt} ± e^{irt})/2|²`. -/
private theorem normSq_exp_add (a r : ℂ) (ħ t : ℝ) (s : ℝ) (hs : s ^ 2 = 1) :
    normSq ((exp (-(I * (a + r) * t / ħ)) + s * exp (-(I * (a - r) * t / ħ))) / 2)
      = Real.exp (2 * (a.im * t / ħ)) / 2
        * (Real.cosh (2 * (r.im * t / ħ)) + s * Real.cos (2 * (r.re * t / ħ))) := by
  set z : ℂ := -(I * a * t / ħ) with hz
  set w : ℂ := -(I * r * t / ħ) with hw
  have h1 : -(I * (a + r) * t / ħ) = z + w := by rw [hz, hw]; ring
  have h2 : -(I * (a - r) * t / ħ) = z + -w := by rw [hz, hw]; ring
  have hzre : z.re = a.im * t / ħ := by
    rw [hz, neg_re, div_ofReal_re, re_mul_ofReal, I_mul_re]
    ring
  have hwre : w.re = r.im * t / ħ := by
    rw [hw, neg_re, div_ofReal_re, re_mul_ofReal, I_mul_re]
    ring
  have hwim : w.im = -(r.re * t / ħ) := by
    rw [hw, neg_im, div_ofReal_im, im_mul_ofReal, I_mul_im]
  clear_value z w
  have key : normSq (exp w + s * exp (-w))
      = 2 * Real.cosh (2 * w.re) + 2 * s * Real.cos (2 * w.im) := by
    have hc : exp w * conj (s * exp (-w)) = (s : ℂ) * exp ((2 * w.im : ℝ) * I) := by
      have e : w + -conj w = (2 * w.im : ℝ) * I := by rw [← sub_eq_add_neg, sub_conj]
      rw [map_mul, conj_ofReal, ← exp_conj, map_neg, mul_left_comm, ← Complex.exp_add, e]
    have hn : ∀ u : ℂ, normSq (exp u) = Real.exp (2 * u.re) := fun u => by
      rw [normSq_eq_norm_sq, norm_exp, ← Real.exp_natCast_mul, Nat.cast_ofNat]
    have hs' : normSq (s : ℂ) = 1 := by rw [normSq_ofReal, ← sq, hs]
    rw [normSq_add, normSq_mul, hs', one_mul, hn, hn, hc, re_ofReal_mul,
      exp_ofReal_mul_I_re, neg_re, mul_neg, Real.cosh_eq]
    ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add,
    show exp z * exp w + s * (exp z * exp (-w)) = exp z * (exp w + s * exp (-w)) by ring,
    normSq_div, normSq_mul, key, normSq_eq_norm_sq, norm_exp, ← Real.exp_natCast_mul,
    Nat.cast_ofNat, normSq_ofNat, hzre, hwre, hwim, mul_neg, Real.cos_neg]
  ring

/-- **The probabilities of a neutral meson**, with `Γ = Γ₀₀`, `Δm = m₊ - m₋` and
`ΔΓ = Γ₊ - Γ₋` for the eigenvalues `𝓗₀₀ ± r`. -/
private theorem mixing_terms (hM : M.IsHermitian) (ħ t : ℝ) (s : ℝ) (hs : s ^ 2 = 1) :
    let lp := effectiveMatrix M Γ 0 0 + r
    let lm := effectiveMatrix M Γ 0 0 - r
    normSq ((exp (-(I * lp * t / ħ)) + s * exp (-(I * lm * t / ħ))) / 2)
      = Real.exp (-((Γ 0 0).re * t / ħ)) / 2
        * (Real.cosh ((decayWidth lp - decayWidth lm) * t / (2 * ħ))
          + s * Real.cos ((restEnergy lp - restEnergy lm) * t / ħ)) := by
  intro lp lm
  have hM0 : (M 0 0).im = 0 := by
    have h := congrArg Complex.im (hM.apply 0 0)
    rw [star_def, conj_im] at h
    linarith
  have h0 : (effectiveMatrix M Γ 0 0).im = -((Γ 0 0).re / 2) := by
    have e : I / 2 * Γ 0 0 = I * (Γ 0 0 / 2) := by ring
    rw [effectiveMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e, sub_im, I_mul_im,
      div_ofNat_re,
      hM0, zero_sub]
  have hG : 2 * ((effectiveMatrix M Γ 0 0).im * t / ħ) = -((Γ 0 0).re * t / ħ) := by
    rw [h0]
    ring
  have hW : (decayWidth lp - decayWidth lm) * t / (2 * ħ) = -(2 * (r.im * t / ħ)) := by
    simp only [decayWidth, lp, lm, add_im, sub_im]
    ring
  have hE : (restEnergy lp - restEnergy lm) * t / ħ = 2 * (r.re * t / ħ) := by
    simp only [restEnergy, lp, lm, add_re, sub_re]
    ring
  rw [normSq_exp_add _ _ _ _ s hs, hG, hW, hE, Real.cosh_neg]

/-- **The probability to find the meson unchanged** is the same for `M` and `M̄`:
`e^{-Γt/ħ}/2 (cosh (ΔΓ t/(2ħ)) + cos (Δm t/ħ))`. -/
theorem mixingProbability_self (hM : M.IsHermitian)
    (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (ħ t : ℝ) (i : Fin 2) :
    let lp := effectiveMatrix M Γ 0 0 + r
    let lm := effectiveMatrix M Γ 0 0 - r
    mixingProbability ħ M Γ i i t
      = Real.exp (-((Γ 0 0).re * t / ħ)) / 2
        * (Real.cosh ((decayWidth lp - decayWidth lm) * t / (2 * ħ))
          + Real.cos ((restEnergy lp - restEnergy lm) * t / ħ)) := by
  intro lp lm
  have h := mixing_terms (Γ := Γ) (r := r) hM ħ t 1 (one_pow 2)
  simp only [ofReal_one, one_mul] at h
  by_cases h0 : effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0 = 0
  · have hr0 : r = 0 := pow_eq_zero_iff two_ne_zero |>.1 (hr.trans h0)
    simp only [hr0, add_zero, sub_zero, add_self_div_two] at h
    rw [mixingProbability, mesonEvolution_apply_of_mul_eq_zero hCPT h0, ite_eq_left rfl, mul_one, h]
    simp only [lp, lm, hr0, add_zero, sub_zero]
  have e := mesonEvolution_eq hCPT (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0) hr ħ t
  fin_cases i
  · rw [mixingProbability, Fin.zero_eta, e.1]
    exact h
  · rw [mixingProbability, Fin.mk_one, e.2]
    exact h

/-- `|q/p|²` is the mixing ratio `|𝓗₁₀|/|𝓗₀₁|`. -/
theorem norm_sq_ratio (h01 : effectiveMatrix M Γ 0 1 ≠ 0)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) :
    normSq (r / effectiveMatrix M Γ 0 1) = mixingRatio M Γ := by
  have h := congrArg (‖·‖) hr
  simp only [norm_pow, norm_mul] at h
  have h0 := norm_ne_zero_iff.2 h01
  rw [normSq_eq_norm_sq, norm_div, div_pow, h, mixingRatio]
  field_simp

/-- **The transition `M → M̄`**:
`|q/p|² e^{-Γt/ħ}/2 (cosh (ΔΓ t/(2ħ)) - cos (Δm t/ħ))`. -/
theorem mixingProbability_zero_one (hM : M.IsHermitian)
    (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1)
    (h01 : effectiveMatrix M Γ 0 1 ≠ 0)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (ħ t : ℝ) :
    let lp := effectiveMatrix M Γ 0 0 + r
    let lm := effectiveMatrix M Γ 0 0 - r
    mixingProbability ħ M Γ 0 1 t
      = mixingRatio M Γ * (Real.exp (-((Γ 0 0).re * t / ħ)) / 2
        * (Real.cosh ((decayWidth lp - decayWidth lm) * t / (2 * ħ))
          - Real.cos ((restEnergy lp - restEnergy lm) * t / ħ))) := by
  intro lp lm
  by_cases h10 : effectiveMatrix M Γ 1 0 = 0
  · rw [mixingProbability, mesonEvolution_apply_of_mul_eq_zero hCPT (by rw [h10, mul_zero])]
    simp [mixingRatio, h10]
  have h := mixing_terms (Γ := Γ) (r := r) hM ħ t (-1) neg_one_sq
  simp only [ofReal_neg, ofReal_one, neg_one_mul, ← sub_eq_add_neg] at h
  rw [mixingProbability, (mesonEvolution_eq hCPT h01 h10 hr ħ t).1, ← norm_sq_ratio h01 hr, ← h,
    ← normSq_mul]
  simp only [cons_val_one, cons_val_fin_one]

/-- **The transition `M̄ → M`**, with `|p/q|²`. -/
theorem mixingProbability_one_zero (hM : M.IsHermitian)
    (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1)
    (h10 : effectiveMatrix M Γ 1 0 ≠ 0)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (ħ t : ℝ) :
    let lp := effectiveMatrix M Γ 0 0 + r
    let lm := effectiveMatrix M Γ 0 0 - r
    mixingProbability ħ M Γ 1 0 t
      = (mixingRatio M Γ)⁻¹ * (Real.exp (-((Γ 0 0).re * t / ħ)) / 2
        * (Real.cosh ((decayWidth lp - decayWidth lm) * t / (2 * ħ))
          - Real.cos ((restEnergy lp - restEnergy lm) * t / ħ))) := by
  intro lp lm
  by_cases h01 : effectiveMatrix M Γ 0 1 = 0
  · rw [mixingProbability, mesonEvolution_apply_of_mul_eq_zero hCPT (by rw [h01, zero_mul])]
    simp [mixingRatio, h01]
  have h := mixing_terms (Γ := Γ) (r := r) hM ħ t (-1) neg_one_sq
  simp only [ofReal_neg, ofReal_one, neg_one_mul, ← sub_eq_add_neg] at h
  rw [mixingProbability, (mesonEvolution_eq hCPT h01 h10 hr ħ t).2, ← norm_sq_ratio h01 hr, ← h,
    ← map_inv₀, ← normSq_mul]
  simp only [cons_val_zero]

/-! ### CP violation in the mixing -/

/-- `|𝓗₀₁|² - |𝓗₁₀|² = 2 Im (conj M₀₁ Γ₀₁)`. -/
theorem norm_sq_sub_norm_sq (hM : M.IsHermitian) (hΓ : Γ.IsHermitian) :
    ‖effectiveMatrix M Γ 0 1‖ ^ 2 - ‖effectiveMatrix M Γ 1 0‖ ^ 2
      = 2 * (conj (M 0 1) * Γ 0 1).im := by
  have hM' : M 1 0 = conj (M 0 1) := (hM.apply 1 0).symm
  have hΓ' : Γ 1 0 = conj (Γ 0 1) := (hΓ.apply 1 0).symm
  simp only [effectiveMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hM', hΓ',
    Complex.sq_norm,
    normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, div_ofNat_re, div_ofNat_im,
    I_re, I_im]
  ring

/-- **CP violation in the mixing**: `|q/p| = 1` exactly if `Im (conj M₀₁ Γ₀₁) = 0`. -/
theorem mixingRatio_eq_one_iff (hM : M.IsHermitian) (hΓ : Γ.IsHermitian)
    (h01 : effectiveMatrix M Γ 0 1 ≠ 0) :
    mixingRatio M Γ = 1 ↔ (conj (M 0 1) * Γ 0 1).im = 0 := by
  have h := norm_sq_sub_norm_sq hM hΓ
  rw [mixingRatio, div_eq_one_iff_eq (norm_ne_zero_iff.2 h01),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro h' <;> linarith

/-- **The asymmetry** between `M̄ → M` and `M → M̄` is `(1 - |q/p|⁴)/(1 + |q/p|⁴)` at every time
at which there are transitions. -/
theorem mixing_asymmetry (hM : M.IsHermitian)
    (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1)
    (h01 : effectiveMatrix M Γ 0 1 ≠ 0) {ħ t : ℝ} (ht : mixingProbability ħ M Γ 0 1 t ≠ 0) :
    (mixingProbability ħ M Γ 1 0 t - mixingProbability ħ M Γ 0 1 t)
        / (mixingProbability ħ M Γ 1 0 t + mixingProbability ħ M Γ 0 1 t)
      = (1 - mixingRatio M Γ ^ 2) / (1 + mixingRatio M Γ ^ 2) := by
  obtain ⟨r, hr⟩ := exists_sq_eq_offDiagonal M Γ
  rw [mixingProbability_zero_one hM hCPT h01 hr] at ht
  have h10 : effectiveMatrix M Γ 1 0 ≠ 0 := fun h => ht (by simp [mixingRatio, h])
  rw [mixingProbability_zero_one hM hCPT h01 hr, mixingProbability_one_zero hM hCPT h10 hr]
  have hρ : mixingRatio M Γ ≠ 0 := left_ne_zero_of_mul ht
  have hf := right_ne_zero_of_mul ht
  have key : ∀ ρ f : ℝ, ρ ≠ 0 → f ≠ 0 →
      (ρ⁻¹ * f - ρ * f) / (ρ⁻¹ * f + ρ * f) = (1 - ρ ^ 2) / (1 + ρ ^ 2) := fun ρ f hρ hf => by
    have h1 : 1 + ρ ^ 2 ≠ 0 := by positivity
    rw [← sub_mul, ← add_mul, mul_div_mul_right _ _ hf, div_eq_div_iff ?_ h1]
    · field_simp
    · rw [show ρ⁻¹ + ρ = (1 + ρ ^ 2) / ρ by field_simp]
      exact div_ne_zero h1 hρ
  exact key _ _ hρ hf

/-! ### The overlap of the two states -/

/-- **The overlap of the two eigenvectors** `(p, q)` and `(p, -q)`, normalized:
`⟨a, b⟩ = (|p|² - |q|²)/(|p|² + |q|²)`. -/
theorem inner_eigenvectors_div (p q : ℂ) :
    ⟪!₂[p, q], !₂[p, -q]⟫_ℂ / (‖!₂[p, q]‖ * ‖!₂[p, -q]‖ : ℝ)
      = ((‖p‖ ^ 2 - ‖q‖ ^ 2) / (‖p‖ ^ 2 + ‖q‖ ^ 2) : ℝ) := by
  have h1 : ⟪!₂[p, q], !₂[p, -q]⟫_ℂ = ((‖p‖ ^ 2 - ‖q‖ ^ 2 : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one, RCLike.inner_apply, neg_mul,
      mul_conj, ← sub_eq_add_neg, normSq_eq_norm_sq, ofReal_sub]
  have h2 : ‖!₂[p, q]‖ * ‖!₂[p, -q]‖ = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    have h : ‖!₂[p, -q]‖ = ‖!₂[p, q]‖ := by
      simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, cons_val_zero, cons_val_one,
        cons_val_fin_one, norm_neg]
    rw [h, ← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
  rw [h1, h2, ← ofReal_div]

/-- **The two states overlap exactly if CP is violated in the mixing**: for the eigenvectors of
`eigenvector_add` and `eigenvector_sub`, `⟨a, b⟩ = (1 - |q/p|²)/(1 + |q/p|²)`. -/
theorem inner_mesonEigenvectors (h01 : effectiveMatrix M Γ 0 1 ≠ 0)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (hp : p ≠ 0)
    (hq : q = r / effectiveMatrix M Γ 0 1 * p) :
    ⟪!₂[p, q], !₂[p, -q]⟫_ℂ / (‖!₂[p, q]‖ * ‖!₂[p, -q]‖ : ℝ)
      = ((1 - mixingRatio M Γ) / (1 + mixingRatio M Γ) : ℝ) := by
  have h : ‖q‖ ^ 2 = mixingRatio M Γ * ‖p‖ ^ 2 := by
    rw [hq, norm_mul, mul_pow, ← normSq_eq_norm_sq, norm_sq_ratio h01 hr]
  have hp' : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hp)
  rw [inner_eigenvectors_div, h, ← one_sub_mul, ← one_add_mul, mul_div_mul_right _ _ hp']

end PhysicsMath.ParticlePhysics.NeutralMesons
