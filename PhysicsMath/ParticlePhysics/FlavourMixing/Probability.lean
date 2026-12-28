module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.LinearCombination

/-!
# Transition probabilities between mixed states

The algebra of the amplitude `∑_i U*_αi U_βi e^{-i φ_i}` for a unitary mixing matrix `U` and
phases `φ_i`. `Oscillation.lean` derives it from quantum mechanics, with `φ_i = E_i t/ħ`. The same
matrix describes the mixing of quarks (Cabibbo, Kobayashi and Maskawa) and of neutrinos
(Pontecorvo, Maki, Nakagawa and Sakata). Pure mathematics of the model; no physical assumption is
used here.

## Main definitions
- `amplitude`, `probability`, `antiMixing` (the mixing matrix of the antiparticles)
- `rephase a b U`: a change of the phases of the states

## Main results
- `sum_probability`: the probabilities add up to one
- `probability_of_phase_eq`: no oscillation if all phases agree
- `probability_eq`: the oscillation formula
- `probability_rephase`: phases of the states cannot be observed
- `probability_antiMixing_swap`: `P(α → β) = P(β̄ → ᾱ)` (the form of CPT symmetry)

## References
- C. Jarlskog, *Commutator of the quark mass matrices in the standard electroweak model and a
  measure of maximal CP nonconservation*, Phys. Rev. Lett. 55, 1039 (1985)
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.FlavourMixing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}

/-- The amplitude `∑_i U*_αi U_βi e^{-i φ_i}` for the transition from `α` to `β`. -/
noncomputable def amplitude (U : Matrix ι ι ℂ) (φ : ι → ℝ) (α β : ι) : ℂ :=
  ∑ i, conj (U α i) * U β i * exp (-(I * φ i))

/-- The probability of the transition from `α` to `β`. -/
noncomputable def probability (U : Matrix ι ι ℂ) (φ : ι → ℝ) (α β : ι) : ℝ :=
  normSq (amplitude U φ α β)

/-- The mixing matrix of the antiparticles, `U*`. -/
noncomputable def antiMixing (U : Matrix ι ι ℂ) : Matrix ι ι ℂ := U.map conj

/-- The change `U_αi → e^{i a_α} U_αi e^{-i b_i}` of the phases of the states. -/
noncomputable def rephase (a b : ι → ℝ) (U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun α i => exp (I * a α) * U α i * exp (-(I * b i))

/-! ### Unitarity -/

/-- The rows of a unitary matrix are orthonormal. -/
theorem sum_row_mul_conj (hU : U ∈ unitaryGroup ι ℂ) (α β : ι) :
    ∑ i, U α i * conj (U β i) = if α = β then 1 else 0 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.1 hU) α) β
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

/-- The columns of a unitary matrix are orthonormal. -/
theorem sum_col_conj_mul (hU : U ∈ unitaryGroup ι ℂ) (i j : ι) :
    ∑ α, conj (U α i) * U α j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 hU) i) j
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

/-! ### The probabilities -/

/-- **The probabilities add up to one.** -/
theorem sum_probability (hU : U ∈ unitaryGroup ι ℂ) (φ : ι → ℝ) (α : ι) :
    ∑ β, probability U φ α β = 1 := by
  set c : ι → ℂ := fun i => conj (U α i) * exp (-(I * φ i)) with hc
  have hamp : ∀ β, amplitude U φ α β = (U *ᵥ c) β := fun β => by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc]
    ring
  have hnorm : ∀ v : ι → ℂ, ((∑ i, normSq (v i) : ℝ) : ℂ) = star v ⬝ᵥ v := fun v => by
    rw [ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => normSq_eq_conj_mul_self
  have hU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have hexp : ∀ i, normSq (exp (-(I * φ i))) = 1 := fun i => by
    rw [normSq_eq_norm_sq, mul_comm, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_pow]
  apply ofReal_injective
  simp only [probability, hamp]
  rw [hnorm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU', one_mulVec, ← hnorm]
  congr 1
  simp only [hc, normSq_mul, normSq_conj, hexp, mul_one]
  apply ofReal_injective
  rw [ofReal_sum]
  refine Eq.trans ?_ ((sum_row_mul_conj hU α α).trans (by rw [ite_eq_left rfl, ofReal_one]))
  exact Finset.sum_congr rfl fun i _ => (mul_conj _).symm

/-- **No oscillation** without a difference of the phases, that is of the energies. -/
theorem probability_of_phase_eq (hU : U ∈ unitaryGroup ι ℂ) {φ : ι → ℝ} {c : ℝ}
    (h : ∀ i, φ i = c) (α β : ι) : probability U φ α β = if α = β then 1 else 0 := by
  have hamp : amplitude U φ α β = exp (-(I * c)) * if β = α then 1 else 0 := by
    rw [← sum_row_mul_conj hU β α, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h]
    ring
  rw [probability, hamp, normSq_mul, normSq_eq_norm_sq, mul_comm I, ← neg_mul, ← ofReal_neg,
    norm_exp_ofReal_mul_I, one_pow, one_mul]
  simp only [eq_comm (a := β)]
  split <;> simp

/-- The weight `U*_αi U_βi U_αj U*_βj` of the pair `(i, j)` in the transition from `α` to
`β`. -/
noncomputable def mixingWeight (U : Matrix ι ι ℂ) (α β i j : ι) : ℂ :=
  conj (U α i) * U β i * (U α j * conj (U β j))

omit [DecidableEq ι] in
private theorem normSq_sum_mul_exp (z : ι → ℂ) (φ : ι → ℝ) :
    normSq (∑ i, z i * exp (-(I * φ i)))
      = ∑ i, ∑ j, ((z i * conj (z j)).re * Real.cos (φ i - φ j)
          + (z i * conj (z j)).im * Real.sin (φ i - φ j)) := by
  have h : ∀ x : ℝ, exp (-(I * x)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * I := fun x => by
    rw [mul_comm, ← neg_mul, exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_cos,
      ofReal_sin]
    ring
  have e : ((normSq (∑ i, z i * exp (-(I * φ i))) : ℝ) : ℂ)
      = ∑ i, ∑ j, (z i * exp (-(I * φ i))) * conj (z j * exp (-(I * φ j))) := by
    rw [← mul_conj, map_sum, Finset.sum_mul_sum]
  have e' := congrArg re e
  rw [ofReal_re] at e'
  rw [e', re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h, h, Real.cos_sub, Real.sin_sub]
  simp only [map_mul, map_sub, conj_ofReal, conj_I, mul_re, mul_im, sub_re, sub_im, ofReal_re,
    ofReal_im, I_re, I_im, neg_re, neg_im, conj_re, conj_im]
  ring

/-- **The oscillation formula**: `P = δ_αβ - 2 ∑ Re W_ij sin² (Δ_ij/2) + ∑ Im W_ij sin Δ_ij` with
`Δ_ij = φ_i - φ_j`; both sums run over all pairs `(i, j)`. -/
theorem probability_eq (hU : U ∈ unitaryGroup ι ℂ) (φ : ι → ℝ) (α β : ι) :
    probability U φ α β = (if α = β then 1 else 0)
      - 2 * ∑ i, ∑ j, (mixingWeight U α β i j).re * Real.sin ((φ i - φ j) / 2) ^ 2
      + ∑ i, ∑ j, (mixingWeight U α β i j).im * Real.sin (φ i - φ j) := by
  have hw : ∀ i j, conj (U α i) * U β i * conj (conj (U α j) * U β j)
      = mixingWeight U α β i j := fun i j => by
    rw [mixingWeight, map_mul, conj_conj]
  have gen : ∀ ψ : ι → ℝ, probability U ψ α β
      = ∑ i, ∑ j, ((mixingWeight U α β i j).re * Real.cos (ψ i - ψ j)
          + (mixingWeight U α β i j).im * Real.sin (ψ i - ψ j)) := fun ψ => by
    simp only [probability, amplitude, normSq_sum_mul_exp, hw]
  have h0 : ∑ i, ∑ j, (mixingWeight U α β i j).re = if α = β then 1 else 0 := by
    have := (gen 0).symm.trans (probability_of_phase_eq hU (c := 0) (fun _ => rfl) α β)
    simpa only [Pi.zero_apply, sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      add_zero] using this
  have hc : ∀ x : ℝ, Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := fun x => by
    have h := Real.cos_two_mul' (x / 2)
    rw [mul_div_cancel₀ x two_ne_zero, Real.cos_sq'] at h
    rw [h]
    ring
  rw [gen, ← h0, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc]
  ring

/-! ### Symmetries -/

omit [DecidableEq ι] in
/-- **Phases of the states cannot be observed.** -/
theorem probability_rephase (a b : ι → ℝ) (U : Matrix ι ι ℂ) (φ : ι → ℝ) (α β : ι) :
    probability (rephase a b U) φ α β = probability U φ α β := by
  have h : amplitude (rephase a b U) φ α β
      = exp ((a β - a α : ℝ) * I) * amplitude U φ α β := by
    rw [amplitude, amplitude, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hb : conj (exp (-(I * b i))) * exp (-(I * b i)) = 1 := by
      rw [← exp_conj, map_neg, map_mul, conj_I, conj_ofReal, ← exp_add, neg_mul, neg_neg,
        add_neg_cancel, exp_zero]
    have ha : conj (exp (I * a α)) * exp (I * a β) = exp ((a β - a α : ℝ) * I) := by
      rw [← exp_conj, map_mul, conj_I, conj_ofReal, ← exp_add, ofReal_sub]
      congr 1
      ring
    simp only [rephase, of_apply, map_mul]
    rw [← ha]
    linear_combination (conj (exp (I * a α)) * exp (I * a β) * conj (U α i) * U β i
      * exp (-(I * φ i))) * hb
  rw [probability, probability, h, normSq_mul, normSq_eq_norm_sq, norm_exp_ofReal_mul_I,
    one_pow, one_mul]

omit [DecidableEq ι] in
/-- `P(α → β) = P(β̄ → ᾱ)`, the statement of CPT symmetry for oscillations. -/
theorem probability_antiMixing_swap (U : Matrix ι ι ℂ) (φ : ι → ℝ) (α β : ι) :
    probability (antiMixing U) φ β α = probability U φ α β := by
  refine congrArg normSq (Finset.sum_congr rfl fun i _ => ?_)
  simp only [antiMixing, map_apply, conj_conj]
  rw [mul_comm (U β i)]

/-! ### Two flavours -/

/-- The mixing matrix of two flavours with the angle `θ`. -/
noncomputable def rotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), Real.sin θ; -(Real.sin θ : ℂ), Real.cos θ]

theorem rotation_mem_unitaryGroup (θ : ℝ) : rotation θ ∈ unitaryGroup (Fin 2) ℂ := by
  have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotation, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, star_def,
      map_neg, conj_ofReal, one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      one_apply_ne] <;> first | linear_combination h | ring

/-- **Two-flavour oscillations**: `P = sin² 2θ sin² (Δ/2)`. -/
theorem probability_rotation (θ : ℝ) (φ : Fin 2 → ℝ) :
    probability (rotation θ) φ 0 1
      = Real.sin (2 * θ) ^ 2 * Real.sin ((φ 1 - φ 0) / 2) ^ 2 := by
  have hn : (1 : Fin 2) ≠ 0 := one_ne_zero
  have h01 : (φ 0 - φ 1) / 2 = -((φ 1 - φ 0) / 2) := by ring
  rw [probability_eq (rotation_mem_unitaryGroup θ), ite_eq_right hn.symm, Real.sin_two_mul]
  simp only [Fin.sum_univ_two, mixingWeight, rotation, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, map_neg, conj_ofReal, sub_self, zero_div,
    Real.sin_zero, neg_mul, mul_neg, neg_re, neg_im, mul_re, mul_im, ofReal_re,
    ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, zero_pow two_ne_zero,
    neg_zero, h01, Real.sin_neg, neg_sq]
  ring

end PhysicsMath.ParticlePhysics.FlavourMixing
