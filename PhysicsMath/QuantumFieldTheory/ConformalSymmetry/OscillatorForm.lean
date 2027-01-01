module

public import PhysicsMath.QuantumFieldTheory.ConformalSymmetry.OscillatorVirasoro
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The inner product of the oscillators

On the polynomials of `Oscillators.lean` the form with
`⟨x^a, x^b⟩ = δ_(ab) ∏ (σ_μ (k+1))^(a_(μ,k)) a_(μ,k)!`, where `σ_μ = ±1`, satisfies
`α_m† = σ α_(-m)` if `conj p_μ = σ_μ p_μ`, and therefore `L_n† = L_(-n)`. For `σ = 1` no
polynomial has a negative norm. An oscillator with `σ = -1` has states of negative norm: this is the
time component of a string.

## Physical assumptions
None.

## Main definitions
- `oscForm σ`: the form

## Main results
- `oscForm_alpha`: `α_m† = σ α_(-m)`
- `isAdjointPair_oscillatorRep`, `isAdjointPair_oscillatorSum`: `L_n† = L_(-n)`
- `oscForm_self_nonneg`: positivity for `σ = 1`

## References
- P. Goddard, J. Goldstone, C. Rebbi, C. B. Thorn, *Quantum dynamics of a massless relativistic
  string*, Nucl. Phys. B **56**, 109 (1973), doi 10.1016/0550-3213(73)90223-X
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumFieldTheory.ConformalSymmetry

open MvPolynomial Finset ComplexConjugate

variable {ι : Type*} (σ : ι → ℝ) (p : ι → ℂ)

/-- The norm squared of the monomial `x^a`, `∏ (σ_μ (k+1))^(a_(μ,k)) a_(μ,k)!`. -/
def monomialWeight (a : (ι × ℕ) →₀ ℕ) : ℝ :=
  a.prod fun i n => (σ i.1 * (i.2 + 1)) ^ n * n.factorial

private theorem monomialWeight_add_single (a : (ι × ℕ) →₀ ℕ) (i : ι × ℕ) :
    monomialWeight σ (a + Finsupp.single i 1)
      = monomialWeight σ a * (σ i.1 * (i.2 + 1)) * (a i + 1) := by
  classical
  set s := insert i a.support with hs
  have h0 : ∀ j : ι × ℕ, (σ j.1 * ((j.2 : ℝ) + 1)) ^ 0 * ((0 : ℕ).factorial : ℝ) = 1 := by
    simp
  have sub : (a + Finsupp.single i 1).support ⊆ s := by
    refine Finsupp.support_add.trans (union_subset (subset_insert _ _) ?_)
    exact Finsupp.support_single_subset.trans (by simp [hs])
  rw [monomialWeight, monomialWeight,
    Finsupp.prod_of_support_subset _ sub _ fun j _ => h0 j,
    Finsupp.prod_of_support_subset _ (subset_insert i a.support) _ fun j _ => h0 j, ← hs,
    ← mul_prod_erase s _ (mem_insert_self _ _), ← mul_prod_erase s _ (mem_insert_self _ _)]
  have rest : ∏ j ∈ s.erase i, (σ j.1 * ((j.2 : ℝ) + 1)) ^ (a + Finsupp.single i 1 : (ι × ℕ) →₀ ℕ) j
        * (((a + Finsupp.single i 1 : (ι × ℕ) →₀ ℕ) j).factorial : ℝ)
      = ∏ j ∈ s.erase i, (σ j.1 * ((j.2 : ℝ) + 1)) ^ a j * ((a j).factorial : ℝ) := by
    refine prod_congr rfl fun j hj => ?_
    rw [add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hj), add_zero]
  rw [rest, add_apply, Finsupp.single_eq_same, pow_succ, Nat.factorial_succ]
  push_cast
  ring

/-- **The inner product** of polynomials, conjugate linear in the first argument. -/
def oscForm :
    MvPolynomial (ι × ℕ) ℂ →ₗ⋆[ℂ] MvPolynomial (ι × ℕ) ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun f g => Finsupp.sum f.coeff fun a c => conj c * g.coeff a * monomialWeight σ a)
    (fun f f' g => by
      classical
      rw [AddMonoidAlgebra.coeff_add]
      refine Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => ?_
      rw [map_add, add_mul, add_mul])
    (fun c f g => by
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' fun _ => by simp, Finsupp.smul_sum]
      refine Finsupp.sum_congr fun a _ => ?_
      simp only [smul_eq_mul, map_mul]
      ring)
    (fun f g g' => by
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun a _ => ?_
      rw [AddMonoidAlgebra.coeff_add, add_apply]
      ring)
    (fun c f g => by
      rw [RingHom.id_apply, Finsupp.smul_sum]
      refine Finsupp.sum_congr fun a _ => ?_
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      ring)

theorem oscForm_apply (f g : MvPolynomial (ι × ℕ) ℂ) :
    oscForm σ f g = Finsupp.sum f.coeff fun a c => conj c * g.coeff a * monomialWeight σ a :=
  rfl

theorem oscForm_monomial (a : (ι × ℕ) →₀ ℕ) (c : ℂ) (g : MvPolynomial (ι × ℕ) ℂ) :
    oscForm σ (monomial a c) g = conj c * g.coeff a * monomialWeight σ a := by
  rw [oscForm_apply]
  exact Finsupp.sum_single_index (by simp)

theorem oscForm_one_one : oscForm σ (1 : MvPolynomial (ι × ℕ) ℂ) 1 = 1 := by
  classical
  have h := oscForm_monomial σ 0 1 (1 : MvPolynomial (ι × ℕ) ℂ)
  rw [monomial_zero', C_1] at h
  rw [h, coeff_one, ite_eq_left rfl, monomialWeight, Finsupp.prod_zero_index]
  simp

theorem oscForm_isSymm : (oscForm σ).IsSymm := by
  classical
  refine ⟨fun f g => ?_⟩
  have key : ∀ f g : MvPolynomial (ι × ℕ) ℂ, ∀ s : Finset ((ι × ℕ) →₀ ℕ),
      f.coeff.support ⊆ s → oscForm σ f g
        = ∑ a ∈ s, conj (f.coeff a) * g.coeff a * monomialWeight σ a := fun f g s h => by
    rw [oscForm_apply, Finsupp.sum_of_support_subset _ h _ fun _ _ => by simp]
  rw [key f g _ subset_union_left, key g f (f.coeff.support ∪ g.coeff.support)
    subset_union_right, map_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- For `σ = 1` the form is **positive**. -/
theorem oscForm_self_nonneg (f : MvPolynomial (ι × ℕ) ℂ) :
    0 ≤ (oscForm (fun _ : ι => 1) f f).re := by
  rw [oscForm_apply, Finsupp.sum, Complex.re_sum]
  refine sum_nonneg fun a _ => ?_
  have w : 0 ≤ monomialWeight (fun _ : ι => 1) a :=
    prod_nonneg fun i _ => mul_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (Complex.normSq_nonneg _) w

/-- The adjoint of the multiplication by a variable. -/
theorem oscForm_X_mul (i : ι × ℕ) (f g : MvPolynomial (ι × ℕ) ℂ) :
    oscForm σ (X i * f) g = σ i.1 * (i.2 + 1) * oscForm σ f (pderiv i g) := by
  induction f using MvPolynomial.induction_on' with
  | add f f' hf hf' => simp only [mul_add, map_add, LinearMap.add_apply, hf, hf']
  | monomial a c =>
    have e : X i * monomial a c = monomial (a + Finsupp.single i 1) c := by
      rw [X, monomial_mul_monomial, one_mul, add_comm]
    rw [e, oscForm_monomial, oscForm_monomial, coeff_pderiv, monomialWeight_add_single]
    push_cast
    ring

variable (hσ : ∀ μ, σ μ * σ μ = 1) (hp : ∀ μ, conj (p μ) = σ μ * p μ)
include hσ hp

/-- **`α_m† = σ α_(-m)`**. -/
theorem oscForm_alpha (μ : ι) (m : ℤ) (f g : MvPolynomial (ι × ℕ) ℂ) :
    oscForm σ (alpha p μ m f) g = σ μ * oscForm σ f (alpha p μ (-m) g) := by
  have raise : ∀ (k : ℕ) (f g : MvPolynomial (ι × ℕ) ℂ),
      oscForm σ (alpha p μ (Int.negSucc k) f) g = σ μ * oscForm σ f (alpha p μ (k + 1) g) := by
    intro k f g
    rw [alpha_neg, alpha_pos, oscForm_X_mul, map_smul, smul_eq_mul]
    ring
  have s : (σ μ : ℂ) * σ μ = 1 := by exact_mod_cast hσ μ
  rcases m with (_ | k) | k
  · change oscForm σ (alpha p μ 0 f) g = σ μ * oscForm σ f (alpha p μ 0 g)
    rw [alpha_zero, alpha_zero, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, hp,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  · change oscForm σ (alpha p μ (k + 1) f) g = σ μ * oscForm σ f (alpha p μ (Int.negSucc k) g)
    have h := raise k g f
    have sy := (oscForm_isSymm σ).eq
    have c := congrArg (starRingEnd ℂ) h
    rw [sy, map_mul, sy, Complex.conj_ofReal] at c
    rw [c, ← mul_assoc, s, one_mul]
  · exact raise k f g

/-- The adjoint of the normal ordered product. -/
private theorem oscForm_normalProduct (μ : ι) (a b : ℤ) (f g : MvPolynomial (ι × ℕ) ℂ) :
    oscForm σ (normalProduct p μ a b f) g = oscForm σ f (normalProduct p μ (-a) (-b) g) := by
  have s : (σ μ : ℂ) * σ μ = 1 := by exact_mod_cast hσ μ
  have two : ∀ a b : ℤ, oscForm σ (alpha p μ a (alpha p μ b f)) g
      = oscForm σ f (alpha p μ (-b) (alpha p μ (-a) g)) := fun a b => by
    rw [oscForm_alpha σ p hσ hp, oscForm_alpha σ p hσ hp, ← mul_assoc, s, one_mul]
  unfold normalProduct
  rcases lt_trichotomy a b with h | rfl | h
  · rw [ite_eq_left h.le, ite_eq_right (by omega)]
    exact two a b
  · rw [ite_eq_left le_rfl, ite_eq_left le_rfl]
    exact two a a
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact two b a

private theorem oscForm_oscL (μ : ι) (n : ℤ) (f g : MvPolynomial (ι × ℕ) ℂ) :
    oscForm σ (oscL p μ n f) g = oscForm σ f (oscL p μ (-n) g) := by
  have left := ((oscForm σ).flip g).toAddMonoidHom.map_finsum (finite_support_normal p μ n f)
  change oscForm σ (∑ᶠ k, normalProduct p μ (n - k) k f) g
    = ∑ᶠ k, oscForm σ (normalProduct p μ (n - k) k f) g at left
  have right := (oscForm σ f).toAddMonoidHom.map_finsum (finite_support_normal p μ (-n) g)
  change oscForm σ f (∑ᶠ k, normalProduct p μ (-n - k) k g)
    = ∑ᶠ k, oscForm σ f (normalProduct p μ (-n - k) k g) at right
  rw [oscL_apply, oscL_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, left, right,
    map_inv₀, map_ofNat]
  congr 1
  refine finsum_eq_of_bijective (fun k : ℤ => -k) neg_involutive.bijective fun k => ?_
  rw [oscForm_normalProduct σ p hσ hp, show -(n - k) = -n - -k by ring]

/-- **`L_n† = L_(-n)`** for one oscillator. -/
theorem isAdjointPair_oscillatorRep (μ : ι) :
    IsAdjointPair (oscillatorRep p μ) (oscForm σ) :=
  fun n f g => oscForm_oscL σ p hσ hp μ n f g

/-- `L_n† = L_(-n)` for all oscillators together. -/
theorem isAdjointPair_oscillatorSum [Fintype ι] [DecidableEq ι] :
    IsAdjointPair (oscillatorSum p) (oscForm σ) := fun n f g => by
  change oscForm σ ((∑ μ, oscL p μ n) f) g = oscForm σ f ((∑ μ, oscL p μ (-n)) g)
  simp only [LinearMap.sum_apply, map_sum]
  exact sum_congr rfl fun μ _ => oscForm_oscL σ p hσ hp μ n f g

end PhysicsMath.QuantumFieldTheory.ConformalSymmetry
