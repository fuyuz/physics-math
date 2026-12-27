module

public import PhysicsMath.Mathematics.GaussianSine
public import PhysicsMath.QuantumMechanics.ManyBody.SpectralGap.GroundState

/-!
# Correlations in a gapped ground state are controlled by commutators

Let `ψ` be a gapped ground state of `H` with gap `γ`, and let `A` and `B` commute (for example
because their supports are disjoint). Then for every `α > 0`

`|⟨A B⟩ - ⟨A⟩ ⟨B⟩| ≤ (1/2π) ∫_0^∞ (e^{-αt²}/t) (‖[τ_t A, B]‖ + ‖[τ_{-t} A, B]‖) dt`
`  + ‖A‖ ‖B‖ e^{-γ²/(4α)}`.

So two observables that commute now can be correlated only if the evolved observable `τ_t A` fails
to commute with `B` within times of order `1/γ`. This holds for every Hamiltonian with a gap; no
locality is used. The proof integrates the ground state expectation of the commutator against
`e^{-αt²}/(πt)`, which picks out the sign of the energy, smoothed by the Gaussian. It avoids the
contour integrals of the original proofs.

## Main results
- `norm_correlation_le_integral`: the inequality above

## References
- M. B. Hastings, T. Koma, Commun. Math. Phys. 265, 781 (2006)
- B. Nachtergaele, R. Sims, Commun. Math. Phys. 265, 119 (2006)
-/

@[expose] public section

open Matrix Finset Module MeasureTheory Set Real
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace PhysicsMath.QuantumMechanics.ManyBody

open Foundations Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]
variable (H : selfAdjoint (Op Q))

/-- On an eigenvector of `H` with energy `E`, `e^{itH}` is multiplication by `e^{itE}`. -/
theorem propagator_apply_eigenvector {v : StateSpace Q} {E : ℝ}
    (h : toEuclideanCLM (𝕜 := ℂ) (H : Op Q) v = (E : ℂ) • v) (t : ℝ) :
    toEuclideanCLM (𝕜 := ℂ) (propagator H t : Op Q) v
      = Complex.exp (Complex.I * E * t) • v := by
  set φ : ℝ → StateSpace Q := fun s => Complex.exp (-(Complex.I * E * s)) • v with hφ
  have hd : ∀ s : ℝ, HasDerivAt φ
      ((Complex.exp (-(Complex.I * E * s)) * -(Complex.I * E)) • v) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => -(Complex.I * E * s)) (-(Complex.I * E)) s := by
      have h2 := (((hasDerivAt_id s).ofReal_comp).const_mul (Complex.I * E)).neg
      simp only [id_eq, Complex.ofReal_one, mul_one] at h2
      exact h2
    exact h1.cexp.smul_const v
  have hS : IsSchrodingerEvolution 1 (toObservable H) φ := by
    refine ⟨one_pos, fun s => (hd s).differentiableAt, fun s => ?_⟩
    have hv : (toObservable H : StateSpace Q →L[ℂ] StateSpace Q) v = (E : ℂ) • v := h
    rw [(hd s).deriv, hφ, map_smul, hv, smul_smul, smul_smul, Complex.ofReal_one, mul_one]
    congr 1
    linear_combination (-(Complex.exp (-(Complex.I * E * s)) * E)) * Complex.I_mul_I
  have h0 : φ 0 = v := by simp [hφ]
  have h1 := eq_propagator_apply H hS (-t)
  rw [h0, neg_neg] at h1
  rw [← h1]
  change Complex.exp (-(Complex.I * E * ((-t : ℝ) : ℂ))) • v = _
  rw [Complex.ofReal_neg, mul_neg, neg_neg]

/-- The evolution backwards in time is the adjoint of `e^{itH}` moved to the other side of the
scalar product. -/
theorem inner_propagator_left (t : ℝ) (x y : StateSpace Q) :
    ⟪toEuclideanCLM (𝕜 := ℂ) (propagator H (-t) : Op Q) x, y⟫_ℂ
      = ⟪x, toEuclideanCLM (𝕜 := ℂ) (propagator H t : Op Q) y⟫_ℂ := by
  rw [inner_toEuclideanCLM_left, star_propagator, neg_neg]

/-- `‖τ_t A - A‖ ≤ |t| ‖[H, A]‖`. -/
theorem norm_heisenberg_sub_le (A : Op Q) (t : ℝ) :
    ‖heisenberg H t A - A‖ ≤ ‖(H : Op Q) * A - A * H‖ * |t| := by
  have hfix : ∀ s, heisenberg H s (H : Op Q) = H := by
    intro s
    have hc : Commute (propagator H s : Op Q) (H : Op Q) := by
      rw [coe_propagator]
      exact (((Commute.refl (H : Op Q)).smul_left Complex.I).smul_left s).exp_left
    rw [heisenberg_apply, hc.eq, mul_assoc, Unitary.mul_star_self_of_mem (propagator H s).2,
      mul_one]
  have hbound : ∀ s, ‖Complex.I • ((H : Op Q) * heisenberg H s A - heisenberg H s A * H)‖
      ≤ ‖(H : Op Q) * A - A * H‖ := by
    intro s
    have h : (H : Op Q) * heisenberg H s A - heisenberg H s A * H
        = heisenberg H s ((H : Op Q) * A - A * H) := by
      rw [map_sub, map_mul, map_mul, hfix]
    rw [h, norm_smul, Complex.norm_I, one_mul, norm_heisenberg]
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => heisenberg H s A)
    (fun s _ => (hasDerivAt_heisenberg H A s).hasDerivWithinAt) (fun s _ => hbound s)
    (mem_univ (0 : ℝ)) (mem_univ t)
  simpa [heisenberg_zero] using h

/-- The norm of the commutator `[τ_t A, B]`. -/
noncomputable def commutatorNorm (A B : Op Q) (t : ℝ) : ℝ :=
  ‖heisenberg H t A * B - B * heisenberg H t A‖

/-- The commutator norm is continuous in time. -/
theorem continuous_commutatorNorm (A B : Op Q) : Continuous (commutatorNorm H A B) :=
  (((continuous_heisenberg H A).mul continuous_const).sub
    (continuous_const.mul (continuous_heisenberg H A))).norm

/-- `‖[τ_t A, B]‖ ≤ 2 ‖A‖ ‖B‖`. -/
theorem commutatorNorm_le (A B : Op Q) (t : ℝ) : commutatorNorm H A B t ≤ 2 * ‖A‖ * ‖B‖ := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_mul_le (heisenberg H t A) B
  have h2 := norm_mul_le B (heisenberg H t A)
  rw [norm_heisenberg] at h1 h2
  linarith

/-- If `A` and `B` commute, `‖[τ_t A, B]‖` vanishes at least linearly at `t = 0`. -/
theorem commutatorNorm_le_mul_abs {A B : Op Q} (hAB : Commute A B) (t : ℝ) :
    commutatorNorm H A B t ≤ 2 * ‖(H : Op Q) * A - A * H‖ * ‖B‖ * |t| := by
  have h : heisenberg H t A * B - B * heisenberg H t A
      = (heisenberg H t A - A) * B - B * (heisenberg H t A - A) := by
    rw [sub_mul, mul_sub, hAB.eq]
    abel
  rw [commutatorNorm, h]
  have h1 := norm_heisenberg_sub_le H A t
  have h2 := norm_mul_le (heisenberg H t A - A) B
  have h3 := norm_mul_le B (heisenberg H t A - A)
  have h4 := mul_le_mul_of_nonneg_right h1 (norm_nonneg B)
  refine (norm_sub_le _ _).trans ?_
  nlinarith [h2, h3, h4]

/-- The integrand of the bound is integrable: it has no singularity at `t = 0`. -/
theorem integrableOn_commutatorNorm {A B : Op Q} (hAB : Commute A B) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t => exp (-α * t ^ 2) / t
      * (commutatorNorm H A B t + commutatorNorm H A B (-t))) (Ioi 0) := by
  set c := 4 * ‖(H : Op Q) * A - A * H‖ * ‖B‖ with hc
  have hm : Measurable fun t => exp (-α * t ^ 2) / t
      * (commutatorNorm H A B t + commutatorNorm H A B (-t)) := by
    have h := (continuous_commutatorNorm H A B).add
      ((continuous_commutatorNorm H A B).comp continuous_neg)
    exact (by fun_prop : Measurable fun t : ℝ => exp (-α * t ^ 2) / t).mul h.measurable
  refine Integrable.mono' (((integrable_exp_neg_mul_sq hα).const_mul c).integrableOn)
    hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
  have ht0 : (0 : ℝ) < t := ht
  have h1 := commutatorNorm_le_mul_abs H hAB t
  have h2 := commutatorNorm_le_mul_abs H hAB (-t)
  rw [abs_of_pos ht0] at h1
  rw [abs_neg, abs_of_pos ht0] at h2
  have hn : 0 ≤ exp (-α * t ^ 2) / t := div_nonneg (exp_pos _).le ht0.le
  have hnn : 0 ≤ commutatorNorm H A B t + commutatorNorm H A B (-t) :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [norm_of_nonneg (mul_nonneg hn hnn)]
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hn).trans_eq ?_
  rw [hc]
  field_simp
  ring

/-- **The ground state expectation of `[τ_t X, Y]`** in an eigenbasis `b` of `H`, with the energies
`ev`. The excitation energies `ω = ev i - E₀` enter with the phases `e^{∓iωt}`. -/
theorem mean_commutator_heisenberg {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (StateSpace Q))
    {ev : ι → ℝ} (hb : ∀ i, toEuclideanCLM (𝕜 := ℂ) (H : Op Q) (b i) = (ev i : ℂ) • b i)
    {ψ : StateSpace Q} {E₀ : ℝ} (hψ : toEuclideanCLM (𝕜 := ℂ) (H : Op Q) ψ = (E₀ : ℂ) • ψ)
    (X Y : Op Q) (t : ℝ) :
    mean ψ (heisenberg H t X * Y - Y * heisenberg H t X)
      = ∑ i, (Complex.exp (-(Complex.I * (ev i - E₀) * t))
            * (⟪toEuclideanCLM (𝕜 := ℂ) (star X) ψ, b i⟫_ℂ
              * ⟪b i, toEuclideanCLM (𝕜 := ℂ) Y ψ⟫_ℂ)
          - Complex.exp (Complex.I * (ev i - E₀) * t)
            * (⟪toEuclideanCLM (𝕜 := ℂ) (star Y) ψ, b i⟫_ℂ
              * ⟪b i, toEuclideanCLM (𝕜 := ℂ) X ψ⟫_ℂ)) := by
  set T := toEuclideanCLM (𝕜 := ℂ) (n := Config Q) with hT
  -- `⟨x, e^{isH} y⟩` in the eigenbasis
  have hexp : ∀ (s : ℝ) (x y : StateSpace Q), ⟪x, T (propagator H s : Op Q) y⟫_ℂ
      = ∑ i, Complex.exp (Complex.I * ev i * s) * (⟪x, b i⟫_ℂ * ⟪b i, y⟫_ℂ) := by
    intro s x y
    rw [← b.sum_inner_mul_inner x]
    refine sum_congr rfl fun i _ => ?_
    have h : ⟪b i, T (propagator H s : Op Q) y⟫_ℂ
        = Complex.exp (Complex.I * ev i * s) * ⟪b i, y⟫_ℂ := by
      have h1 := inner_propagator_left H s (b i) y
      rw [← hT] at h1
      rw [← h1, hT, propagator_apply_eigenvector H (hb i), inner_smul_left, ← Complex.exp_conj]
      congr 2
      simp
    rw [h]
    ring
  have hψU : T (propagator H (-t) : Op Q) ψ = Complex.exp (Complex.I * E₀ * (-t : ℝ)) • ψ :=
    propagator_apply_eigenvector H hψ (-t)
  have hconj : starRingEnd ℂ (Complex.exp (Complex.I * E₀ * (-t : ℝ)))
      = Complex.exp (Complex.I * E₀ * t) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  have h1 : mean ψ (heisenberg H t X * Y)
      = Complex.exp (Complex.I * E₀ * t)
        * ⟪T (star X) ψ, T (propagator H (-t) : Op Q) (T Y ψ)⟫_ℂ := by
    have h := inner_propagator_left H t ψ
      (T X (T (propagator H (-t) : Op Q) (T Y ψ)))
    rw [← hT] at h
    rw [mean, heisenberg_apply, star_propagator, ← hT, map_mul, map_mul, map_mul,
      mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, ← h, hψU, inner_smul_left, hconj,
      inner_toEuclideanCLM_left, star_star]
  have h2 : mean ψ (Y * heisenberg H t X)
      = Complex.exp (Complex.I * E₀ * (-t : ℝ))
        * ⟪T (star Y) ψ, T (propagator H t : Op Q) (T X ψ)⟫_ℂ := by
    rw [mean, heisenberg_apply, star_propagator, ← hT, map_mul, map_mul, map_mul,
      mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hψU, map_smul, map_smul, map_smul,
      inner_smul_right, inner_toEuclideanCLM_left (Q := Q) (star Y), star_star]
  have hsub : mean ψ (heisenberg H t X * Y - Y * heisenberg H t X)
      = mean ψ (heisenberg H t X * Y) - mean ψ (Y * heisenberg H t X) := by
    rw [mean, mean, mean, map_sub, _root_.sub_apply, inner_sub_right]
  rw [hsub, h1, h2, hexp, hexp, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e1 : Complex.exp (-(Complex.I * (ev i - E₀) * t))
      = Complex.exp (Complex.I * E₀ * t) * Complex.exp (Complex.I * ev i * (-t : ℝ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : Complex.exp (Complex.I * (ev i - E₀) * t)
      = Complex.exp (Complex.I * E₀ * (-t : ℝ)) * Complex.exp (Complex.I * ev i * t) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e1, e2]
  ring

/-- **Correlations in a gapped ground state are bounded by commutators.** For commuting `A`, `B`
and every `α > 0`. -/
theorem norm_correlation_le_integral {E₀ γ : ℝ} {ψ : StateSpace Q}
    (hg : IsGappedGroundState H E₀ γ ψ) {A B : Op Q} (hAB : Commute A B) {α : ℝ} (hα : 0 < α) :
    ‖correlation ψ A B‖
      ≤ (1 / (2 * π)) * (∫ t in Ioi (0 : ℝ), exp (-α * t ^ 2) / t
            * (commutatorNorm H A B t + commutatorNorm H A B (-t)))
        + ‖A‖ * ‖B‖ * exp (-γ ^ 2 / (4 * α)) := by
  have hsym := isSymmetric_toEuclideanCLM H
  set b := hsym.eigenvectorBasis (n := finrank ℂ (StateSpace Q)) rfl with hbdef
  set ev := hsym.eigenvalues (n := finrank ℂ (StateSpace Q)) rfl with hevdef
  have hb : ∀ i, toEuclideanCLM (𝕜 := ℂ) (H : Op Q) (b i) = (ev i : ℂ) • b i :=
    fun i => hsym.apply_eigenvectorBasis rfl i
  obtain ⟨hγ, hψ, heig, huniq, hev⟩ := (isGappedGroundState_iff_eigenvalues H E₀ γ ψ).1 hg
  set a : Fin (finrank ℂ (StateSpace Q)) → ℂ :=
    fun i => ⟪fluct ψ (star A), b i⟫_ℂ * ⟪b i, fluct ψ B⟫_ℂ with ha
  set c : Fin (finrank ℂ (StateSpace Q)) → ℂ :=
    fun i => ⟪fluct ψ (star B), b i⟫_ℂ * ⟪b i, fluct ψ A⟫_ℂ with hc
  set ω : Fin (finrank ℂ (StateSpace Q)) → ℝ := fun i => ev i - E₀ with hω
  -- sum rules
  have hBA : correlation ψ B A = correlation ψ A B := by
    rw [correlation, correlation, hAB.eq, mul_comm]
  have hsum_a : ∑ i, a i = correlation ψ A B := by
    rw [correlation_eq_inner_fluct hψ, ← b.sum_inner_mul_inner]
  have hsum_c : ∑ i, c i = correlation ψ A B := by
    rw [← hBA, correlation_eq_inner_fluct hψ, ← b.sum_inner_mul_inner]
  -- Cauchy-Schwarz
  have hCS : ∀ X Y : Op Q,
      ∑ i, ‖⟪fluct ψ (star X), b i⟫_ℂ * ⟪b i, fluct ψ Y⟫_ℂ‖ ≤ ‖X‖ * ‖Y‖ := by
    intro X Y
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖⟪b i, fluct ψ (star X)⟫_ℂ‖)
      (fun i => ‖⟪b i, fluct ψ Y⟫_ℂ‖)
    rw [b.sum_sq_norm_inner_right, b.sum_sq_norm_inner_right, sqrt_sq (norm_nonneg _),
      sqrt_sq (norm_nonneg _)] at h
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_))
      (h.trans (mul_le_mul ((norm_fluct_le hψ _).trans_eq (norm_star X)) (norm_fluct_le hψ Y)
        (norm_nonneg _) (norm_nonneg _)))
    rw [norm_mul, norm_inner_symm]
  -- only excitations above the gap contribute
  have hgapω : ∀ i, (a i = 0 ∧ c i = 0) ∨ γ ≤ ω i := by
    intro i
    by_cases hi : ev i = E₀
    · left
      obtain ⟨z, hz⟩ := huniq (b i) (by rw [hb, hi])
      have h : ∀ X : Op Q, ⟪b i, fluct ψ X⟫_ℂ = 0 := fun X => by
        rw [hz, inner_smul_left, inner_fluct hψ, mul_zero]
      simp [ha, hc, h]
    · right
      have h := hev (ev i) (b i) (b.orthonormal.ne_zero i) (hb i) hi
      simp only [hω]
      linarith
  -- the expectation value of the commutator
  set C : ℝ → ℂ := fun t => mean ψ (heisenberg H t A * B - B * heisenberg H t A) with hC
  have hfluct : ∀ X : Op Q, toEuclideanCLM (𝕜 := ℂ) (X - mean ψ X • 1) ψ = fluct ψ X := by
    intro X
    rw [fluct, map_sub, map_smul, map_one, _root_.sub_apply, _root_.smul_apply,
      one_apply_eq_self]
  have hstarX : ∀ X : Op Q, star (X - mean ψ X • 1) = star X - mean ψ (star X) • 1 := by
    intro X
    rw [star_sub, star_smul, star_one, mean_star, Complex.star_def]
  have hCsum : ∀ t, C t = ∑ i, (Complex.exp (-(Complex.I * ω i * t)) * a i
      - Complex.exp (Complex.I * ω i * t) * c i) := by
    intro t
    have hshift : heisenberg H t A * B - B * heisenberg H t A
        = heisenberg H t (A - mean ψ A • 1) * (B - mean ψ B • 1)
          - (B - mean ψ B • 1) * heisenberg H t (A - mean ψ A • 1) := by
      rw [map_sub, map_smul, map_one]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
        smul_smul, mul_comm (mean ψ B)]
      abel
    simp only [hC]
    rw [hshift, mean_commutator_heisenberg H b hb heig]
    simp only [hstarX, hfluct, ha, hc, hω, Complex.ofReal_sub]
  -- the integral against `e^{-α t²} / (π t)`
  have hdiff : ∀ t : ℝ, C t - C (-t)
      = ∑ i, (-2 * Complex.I * (a i + c i)) * (Real.sin (ω i * t) : ℂ) := by
    intro t
    rw [hCsum, hCsum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h1 : Complex.exp (Complex.I * ω i * t)
        = Complex.cos ((ω i : ℂ) * t) + Complex.sin ((ω i : ℂ) * t) * Complex.I := by
      rw [← Complex.exp_mul_I]
      congr 1
      ring
    have h2 : Complex.exp (-(Complex.I * ω i * t))
        = Complex.cos ((ω i : ℂ) * t) - Complex.sin ((ω i : ℂ) * t) * Complex.I := by
      have h : -(Complex.I * ω i * t) = -((ω i : ℂ) * t) * Complex.I := by ring
      rw [h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, neg_mul, ← sub_eq_add_neg]
    have h3 : -(Complex.I * ω i * (-t : ℝ)) = Complex.I * ω i * t := by push_cast; ring
    have h4 : Complex.I * ω i * (-t : ℝ) = -(Complex.I * ω i * t) := by push_cast; ring
    rw [h3, h4, h1, h2, Complex.ofReal_sin, Complex.ofReal_mul]
    ring
  set f : ℝ → ℂ := fun t => ((exp (-α * t ^ 2) / t / π : ℝ) : ℂ) * (C t - C (-t)) with hf
  have hterm : ∀ (t : ℝ) (i), ((exp (-α * t ^ 2) / t / π : ℝ) : ℂ)
        * ((-2 * Complex.I * (a i + c i)) * (Real.sin (ω i * t) : ℂ))
      = (-2 * Complex.I * (a i + c i) / π)
        * ((exp (-α * t ^ 2) * (Real.sin (ω i * t) / t) : ℝ) : ℂ) := by
    intro t i
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    ring
  have hint : ∫ t in Ioi (0 : ℝ), f t
      = -Complex.I * ∑ i, (a i + c i) * (gaussianSine α (ω i) : ℂ) := by
    have h : f = fun t => ∑ i, (-2 * Complex.I * (a i + c i) / π)
        * ((exp (-α * t ^ 2) * (Real.sin (ω i * t) / t) : ℝ) : ℂ) := by
      funext t
      simp only [hf, hdiff, mul_sum, hterm]
    rw [h, integral_finsetSum _ fun i _ =>
        ((integrableOn_gaussianSine hα (ω i)).ofReal).const_mul _,
      mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_complex_ofReal, gaussianSine]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
    push_cast
    ring
  have hbound : ‖∑ i, (a i + c i) * (gaussianSine α (ω i) : ℂ)‖
      ≤ (1 / π) * ∫ t in Ioi (0 : ℝ), exp (-α * t ^ 2) / t
          * (commutatorNorm H A B t + commutatorNorm H A B (-t)) := by
    have h1 : ‖∫ t in Ioi (0 : ℝ), f t‖ ≤ ∫ t in Ioi (0 : ℝ), (1 / π) * (exp (-α * t ^ 2) / t
        * (commutatorNorm H A B t + commutatorNorm H A B (-t))) := by
      refine norm_integral_le_of_norm_le ((integrableOn_commutatorNorm H hAB hα).const_mul _)
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
      have ht0 : (0 : ℝ) < t := ht
      have hn : 0 ≤ exp (-α * t ^ 2) / t / π :=
        div_nonneg (div_nonneg (exp_pos _).le ht0.le) pi_pos.le
      have hCn : ∀ s, ‖C s‖ ≤ commutatorNorm H A B s := by
        intro s
        refine (norm_inner_le_norm _ _).trans ?_
        rw [hψ, one_mul]
        refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
        rw [hψ, mul_one, l2_opNorm_toEuclideanCLM, commutatorNorm]
      simp only [hf]
      rw [norm_mul, Complex.norm_of_nonneg hn]
      refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hCn t) (hCn (-t))))
        hn).trans_eq ?_
      ring
    rw [hint, norm_mul, norm_neg, Complex.norm_I, one_mul, integral_const_mul] at h1
    exact h1
  -- the error of the smoothed sign function
  have herr : ‖∑ i, (a i + c i) * ((1 - gaussianSine α (ω i) : ℝ) : ℂ)‖
      ≤ 2 * (‖A‖ * ‖B‖) * exp (-γ ^ 2 / (4 * α)) := by
    have h1 : ∀ i, ‖(a i + c i) * ((1 - gaussianSine α (ω i) : ℝ) : ℂ)‖
        ≤ (‖a i‖ + ‖c i‖) * exp (-γ ^ 2 / (4 * α)) := by
      intro i
      rcases hgapω i with ⟨h1, h2⟩ | h
      · simp [h1, h2]
      rw [norm_mul, Complex.norm_of_nonneg (one_sub_gaussianSine_nonneg hα _)]
      refine mul_le_mul (norm_add_le _ _) ?_ (one_sub_gaussianSine_nonneg hα _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
      refine (one_sub_gaussianSine_le hα (hγ.le.trans h)).trans (exp_le_exp.2 ?_)
      refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
      exact pow_le_pow_left₀ hγ.le h 2
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h1 i).trans ?_)
    rw [← sum_mul, sum_add_distrib, two_mul]
    refine mul_le_mul_of_nonneg_right (add_le_add (hCS A B) ?_) (exp_pos _).le
    exact (hCS B A).trans_eq (mul_comm _ _)
  have hsplit : 2 * correlation ψ A B = ∑ i, (a i + c i) * (gaussianSine α (ω i) : ℂ)
      + ∑ i, (a i + c i) * ((1 - gaussianSine α (ω i) : ℝ) : ℂ) := by
    rw [← sum_add_distrib, two_mul]
    conv_lhs => rw [← hsum_a]; arg 2; rw [hsum_a, ← hsum_c]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have h := (congrArg norm hsplit).le.trans (norm_add_le _ _)
  rw [norm_mul, Complex.norm_two] at h
  have h2 := h.trans (add_le_add hbound herr)
  have e : (1 / (2 * π)) * (∫ t in Ioi (0 : ℝ), exp (-α * t ^ 2) / t
        * (commutatorNorm H A B t + commutatorNorm H A B (-t)))
      = ((1 / π) * ∫ t in Ioi (0 : ℝ), exp (-α * t ^ 2) / t
        * (commutatorNorm H A B t + commutatorNorm H A B (-t))) / 2 := by ring
  rw [e]
  linarith

end PhysicsMath.QuantumMechanics.ManyBody
