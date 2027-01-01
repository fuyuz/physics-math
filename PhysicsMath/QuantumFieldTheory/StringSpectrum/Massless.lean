module

public import PhysicsMath.QuantumFieldTheory.ConformalSymmetry.OscillatorForm
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The massless vector of the open string

The states `∑ ξ_μ α^μ_(-1) |p⟩` of the first level have `L_0 = p²/2 + 1`, so that a nonzero one can
be physical (`L_0 = 1`) only for `p² = 0`, and then it is physical iff `ξ · p = 0`. The norm is
`∑ σ_μ |ξ_μ|²`, with the signs `σ` of the oscillators. For a real physical polarization it is not
negative, and it vanishes iff `ξ` is proportional to `p`. There remain `D - 2` polarizations, as for
a massless vector field.

The signature is `(-, +, …, +)` for the sign `σ` of the oscillators of `Oscillators.lean`; for the
time component `p_0 = i E` and `ξ_0 = i e_0` with real `E`, `e_0`, so that
`∑ ξ_μ p_μ = e · k - e_0 E` and `∑ σ_μ |ξ_μ|² = |e|² - e_0²`.

## Physical assumptions
Those of `CriticalDimension.lean`: the model of the string. No experiment has confirmed that there
are such strings.

## Main definitions
- `vectorState ξ`: `∑ ξ_μ α^μ_(-1)` applied to the constant polynomial

## Main results
- `isPrimary_vectorState_iff`: for `p² = 0` the state is physical iff `∑ ξ_μ p_μ = 0`
- `oscForm_vectorState`: its norm is `∑ σ_μ |ξ_μ|²`
- `transverse_norm`: on the light cone the norm of a physical polarization is nonnegative and
  vanishes exactly on the multiples of the momentum
- `finrank_polarizations`: the quotient has the dimension `D - 2`

## Not covered
Complex polarizations `e` (they follow from the real and imaginary parts), the higher levels and
the theorem that there are no ghosts for `D ≤ 26`.

## References
- P. Goddard, J. Goldstone, C. Rebbi, C. B. Thorn, *Quantum dynamics of a massless relativistic
  string*, Nucl. Phys. B **56**, 109 (1973), doi 10.1016/0550-3213(73)90223-X
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumFieldTheory.StringSpectrum

open PhysicsMath.QuantumFieldTheory.ConformalSymmetry MvPolynomial Finset ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ℝ) (p ξ : ι → ℂ)

/-- The state `∑ ξ_μ α^μ_(-1) |p⟩` of the first level. -/
def vectorState (ξ : ι → ℂ) : MvPolynomial (ι × ℕ) ℂ := ∑ ν, ξ ν • X (ν, 0)

private theorem sum_oscL_X (n : ℤ) (ν : ι) :
    (oscillatorSum p).L n (X (ν, 0))
      = alpha p ν (-1) ((oscillatorSum p).L n 1) + alpha p ν (n - 1) 1 := by
  have L : ∀ f, (oscillatorSum p).L n f = ∑ μ, oscL p μ n f := fun f => LinearMap.sum_apply _ _ _
  have x : (X (ν, 0) : MvPolynomial (ι × ℕ) ℂ) = alpha p ν (-1) 1 := by
    rw [show (-1 : ℤ) = Int.negSucc 0 by rfl, alpha_neg, mul_one]
  rw [L, L, x, map_sum]
  simp only [oscL_alpha_comm, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, Int.cast_neg,
    Int.cast_one, neg_neg, one_smul]
  rw [show (-1 : ℤ) + n = n - 1 by ring]

/-- `L_n` annihilates the state for `n ≥ 2`, and `L_1` gives the number `∑ ξ_μ p_μ`. -/
theorem raise_vectorState {n : ℤ} (hn : 0 < n) :
    (oscillatorSum p).L n (vectorState ξ)
      = if n = 1 then (∑ ν, ξ ν * p ν) • 1 else 0 := by
  have low : (oscillatorSum p).L n (1 : MvPolynomial (ι × ℕ) ℂ) = 0 :=
    (isPrimary_one_sum p).pos n hn
  have each : ∀ ν, (oscillatorSum p).L n (X (ν, 0)) = if n = 1 then p ν • 1 else 0 := by
    intro ν
    rw [sum_oscL_X, low, map_zero, zero_add]
    split_ifs with h
    · rw [h, sub_self, alpha_zero]
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n - 1 = k + 1 := ⟨(n - 2).toNat, by omega⟩
      rw [hk, alpha_pos, pderiv_one, smul_zero]
  simp only [vectorState, map_sum, map_smul, each]
  split_ifs
  · rw [sum_smul]
    exact sum_congr rfl fun ν _ => smul_smul _ _ _
  · simp

/-- `L_0 = p²/2 + 1` on the states of the first level. -/
theorem zero_vectorState :
    (oscillatorSum p).L 0 (vectorState ξ) = (∑ μ, p μ ^ 2 / 2 + 1) • vectorState ξ := by
  have each : ∀ ν, (oscillatorSum p).L 0 (X (ν, 0))
      = (∑ μ, p μ ^ 2 / 2 + 1) • X (ν, 0) := by
    intro ν
    have x : alpha p ν (-1) (1 : MvPolynomial (ι × ℕ) ℂ) = X (ν, 0) := by
      rw [show (-1 : ℤ) = Int.negSucc 0 by rfl, alpha_neg, mul_one]
    rw [sum_oscL_X, (isPrimary_one_sum p).zero, map_smul, zero_sub, x, add_smul, one_smul]
  simp only [vectorState, map_sum, map_smul, each, smul_sum]
  exact sum_congr rfl fun ν _ => smul_comm _ _ _

private theorem coeff_vectorState (ν : ι) :
    (vectorState ξ).coeff (Finsupp.single (ν, 0) 1) = ξ ν := by
  classical
  rw [vectorState, coeff_sum, sum_eq_single ν]
  · rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_X_same, smul_eq_mul, mul_one]
  · intro μ _ h
    rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_X, ite_eq_right, smul_zero]
    intro c
    exact h (Prod.ext_iff.1 (Finsupp.single_left_injective one_ne_zero c)).1.symm
  · exact fun h => absurd (mem_univ ν) h

/-- **The state is physical** iff `∑ ξ_μ p_μ = 0`, for a momentum with `p² = 0`. -/
theorem isPrimary_vectorState_iff (hp : ∑ μ, p μ ^ 2 = 0) :
    IsPrimary (oscillatorSum p) 1 (vectorState ξ) ↔ ∑ μ, ξ μ * p μ = 0 := by
  have h0 : (oscillatorSum p).L 0 (vectorState ξ) = (1 : ℂ) • vectorState ξ := by
    rw [zero_vectorState, ← sum_div, hp, zero_div, zero_add]
  constructor
  · intro h
    have := h.pos 1 one_pos
    rw [raise_vectorState p ξ one_pos, ite_eq_left rfl] at this
    exact (smul_eq_zero.1 this).resolve_right one_ne_zero
  · refine fun h => ⟨h0, fun n hn => ?_⟩
    rw [raise_vectorState p ξ hn, h, zero_smul, ite_self]

/-- **The norm** `∑ σ_μ |ξ_μ|²`. -/
theorem oscForm_vectorState :
    oscForm σ (vectorState ξ) (vectorState ξ) = ∑ μ, σ μ * (conj (ξ μ) * ξ μ) := by
  have each : ∀ ν (g : MvPolynomial (ι × ℕ) ℂ),
      oscForm σ (X (ν, 0)) g = σ ν * g.coeff (Finsupp.single (ν, 0) 1) := by
    intro ν g
    rw [X, oscForm_monomial, map_one, one_mul, monomialWeight,
      Finsupp.prod_single_index (by simp)]
    simp [mul_comm]
  conv_lhs => enter [1, 2]; rw [vectorState]
  rw [map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun ν _ => ?_
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, each, coeff_vectorState, smul_eq_mul]
  ring

/-! ### The polarizations on the light cone -/

variable {d : ℕ}

/-- **The norm of a physical polarization**: if `E² = |k|²`, `E ≠ 0` and `e_0 E = e · k`, then
`|e|² - e_0² ≥ 0`, with equality iff `(e_0, e)` is a multiple of `(E, k)`. -/
theorem transverse_norm {E e₀ : ℝ} {k e : Fin d → ℝ} (hE : E ≠ 0) (null : E ^ 2 = ∑ j, k j ^ 2)
    (phys : e₀ * E = ∑ j, e j * k j) :
    0 ≤ ∑ j, e j ^ 2 - e₀ ^ 2 ∧
      (∑ j, e j ^ 2 - e₀ ^ 2 = 0 ↔ ∃ t : ℝ, e₀ = t * E ∧ ∀ j, e j = t * k j) := by
  have square : ∑ j, (E * e j - e₀ * k j) ^ 2 = E ^ 2 * (∑ j, e j ^ 2 - e₀ ^ 2) := by
    have expand : ∀ j, (E * e j - e₀ * k j) ^ 2
        = E ^ 2 * e j ^ 2 - 2 * E * e₀ * (e j * k j) + e₀ ^ 2 * k j ^ 2 := fun j => by ring
    simp only [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [← phys, ← null]
    ring
  have E2 : 0 < E ^ 2 := by positivity
  have nonneg : 0 ≤ E ^ 2 * (∑ j, e j ^ 2 - e₀ ^ 2) :=
    square ▸ sum_nonneg fun j _ => sq_nonneg _
  refine ⟨nonneg_of_mul_nonneg_right nonneg E2, fun h => ?_, ?_⟩
  · rw [h, mul_zero, sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _] at square
    refine ⟨e₀ / E, (div_mul_cancel₀ _ hE).symm, fun j => ?_⟩
    have := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (square j (mem_univ j)))
    field_simp
    linear_combination this
  · rintro ⟨t, h0, h⟩
    simp only [h, h0, mul_pow, ← mul_sum, ← null, sub_self]

/-- The condition `ξ · p = 0` on a polarization: `(e_0, e) ↦ e · k - e_0 E`. -/
def transversality (E : ℝ) (k : Fin d → ℝ) : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ :=
  (∑ j, k j • (LinearMap.proj j).comp (LinearMap.snd ℝ ℝ (Fin d → ℝ)))
    - E • LinearMap.fst ℝ ℝ (Fin d → ℝ)

theorem transversality_apply (E : ℝ) (k : Fin d → ℝ) (q : ℝ × (Fin d → ℝ)) :
    transversality E k q = ∑ j, q.2 j * k j - q.1 * E := by
  simp [transversality, mul_comm]

/-- **`D - 2` polarizations**: for `D = d + 1` dimensions the momentum `(E, k)` on the light cone is
a physical polarization, and the physical polarizations modulo the momentum have the dimension
`d - 1`. -/
theorem finrank_polarizations {E : ℝ} {k : Fin d → ℝ} (hE : E ≠ 0) (null : E ^ 2 = ∑ j, k j ^ 2) :
    ∃ h : (E, k) ∈ LinearMap.ker (transversality E k),
      Module.finrank ℝ (LinearMap.ker (transversality E k)
        ⧸ ℝ ∙ (⟨(E, k), h⟩ : LinearMap.ker (transversality E k))) = d - 1 := by
  set f := transversality E k with hf
  have mem : (E, k) ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, hf, transversality_apply, sub_eq_zero]
    dsimp only
    rw [← sq, null]
    exact sum_congr rfl fun j _ => (sq _).symm
  have surj : Function.Surjective f := fun y => by
    refine ⟨(-y / E, 0), ?_⟩
    rw [hf, transversality_apply]
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_sub]
    field_simp
  have rank := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 surj, finrank_top, Module.finrank_self, Module.finrank_prod,
    Module.finrank_self, Module.finrank_fin_fun] at rank
  have ne : (⟨(E, k), mem⟩ : LinearMap.ker f) ≠ 0 := fun h =>
    hE (congrArg (fun q : LinearMap.ker f => q.1.1) h)
  have quot := Submodule.finrank_quotient_add_finrank
    (ℝ ∙ (⟨(E, k), mem⟩ : LinearMap.ker f))
  rw [finrank_span_singleton ne] at quot
  exact ⟨mem, by omega⟩

end PhysicsMath.QuantumFieldTheory.StringSpectrum
