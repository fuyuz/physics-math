module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Int.Interval

/-!
# Oscillators and their quadratic sums

On the polynomials in variables `x_(μ,k)`, where `μ` labels the oscillator and `k + 1` the mode, let
`α^μ_(-m)` be the multiplication by the variable of the mode `m`, `α^μ_m = m ∂/∂x` and
`α^μ_0 = p_μ`. Then `[α^μ_m, α^ν_n] = m δ_(m+n,0) δ_(μν)`. The sums
`L_n = (1/2) ∑_k :α_(n-k) α_k:` act on every polynomial as finite sums.

## Physical assumptions
None: these are operators on polynomials. That they describe the modes of a free field on a circle,
or of a string, is a matter of interpretation.

## Main definitions
- `alpha p μ m`: `α^μ_m`
- `oscL p μ n`: `L^μ_n`

## Main results
- `alpha_comm`: `[α^μ_m, α^ν_n] = m δ_(m+n,0) δ_(μν)`
- `finite_support_normal`: the sums are finite
- `oscL_alpha_comm`: `[L^μ_n, α^ν_m] = -m α^μ_(m+n) δ_(μν)`

That the `L_n` represent Virasoro's algebra is shown in `OscillatorVirasoro.lean`.

## Not covered
Fermionic oscillators.

## References
- M. A. Virasoro, *Subsidiary Conditions and Ghosts in Dual-Resonance Models*, Phys. Rev. D **1**,
  2933 (1970), doi 10.1103/PhysRevD.1.2933
- P. Goddard, J. Goldstone, C. Rebbi, C. B. Thorn, *Quantum dynamics of a massless relativistic
  string*, Nucl. Phys. B **56**, 109 (1973), doi 10.1016/0550-3213(73)90223-X
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumFieldTheory.ConformalSymmetry

open MvPolynomial

variable {ι : Type*} (p : ι → ℂ) (μ ν : ι)

/-- The oscillator `α^μ_m`: `m ∂/∂x_(μ,m)` for `m > 0`, the number `p μ` for `m = 0`, and the
multiplication by `x_(μ,-m)` for `m < 0`. The variable `(μ, k)` belongs to the mode `k + 1`. -/
def alpha (p : ι → ℂ) (μ : ι) : ℤ → Module.End ℂ (MvPolynomial (ι × ℕ) ℂ)
  | .ofNat 0 => p μ • 1
  | .ofNat (k + 1) => ((k : ℂ) + 1) • (pderiv (μ, k)).toLinearMap
  | .negSucc k => LinearMap.mulLeft ℂ (X (μ, k))

theorem alpha_zero (f : MvPolynomial (ι × ℕ) ℂ) : alpha p μ 0 f = p μ • f :=
  rfl

theorem alpha_pos (k : ℕ) (f : MvPolynomial (ι × ℕ) ℂ) :
    alpha p μ (k + 1) f = ((k : ℂ) + 1) • pderiv (μ, k) f :=
  rfl

theorem alpha_neg (k : ℕ) (f : MvPolynomial (ι × ℕ) ℂ) :
    alpha p μ (Int.negSucc k) f = X (μ, k) * f :=
  rfl

private theorem int_cases (m : ℤ) : m = 0 ∨ (∃ k : ℕ, m = k + 1) ∨ ∃ k : ℕ, m = Int.negSucc k := by
  rcases m with (_ | k) | k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨k, rfl⟩)
  · exact Or.inr (Or.inr ⟨k, rfl⟩)

/-- The commutator of `α^μ_m` and `α^ν_n` is this number. -/
def alphaPairing [DecidableEq ι] (μ ν : ι) (m n : ℤ) : ℂ := if m + n = 0 ∧ μ = ν then m else 0

/-- The commutator of a derivative and a multiplication by a variable. -/
private theorem pderiv_X_mul [DecidableEq ι] (i j : ι × ℕ) (f : MvPolynomial (ι × ℕ) ℂ) :
    pderiv i (X j * f) = X j * pderiv i f + if i = j then f else 0 := by
  rw [pderiv_mul, add_comm]
  split_ifs with h
  · rw [h, pderiv_X_self, one_mul]
  · rw [pderiv_X_of_ne (Ne.symm h), zero_mul]

private theorem alpha_comm_pos_neg [DecidableEq ι] (j k : ℕ) (f : MvPolynomial (ι × ℕ) ℂ) :
    alpha p μ (j + 1) (alpha p ν (Int.negSucc k) f)
      = alpha p ν (Int.negSucc k) (alpha p μ (j + 1) f)
        + alphaPairing μ ν (j + 1) (Int.negSucc k) • f := by
  simp only [alpha_pos, alpha_neg, pderiv_X_mul, smul_add, mul_smul_comm]
  have e : ((j : ℤ) + 1 + Int.negSucc k = 0 ∧ μ = ν) ↔ (μ, j) = (ν, k) := by
    rw [Prod.mk.injEq, and_comm]
    exact and_congr_right fun _ => by omega
  unfold alphaPairing
  simp only [e]
  split_ifs
  · push_cast
    rfl
  · rw [smul_zero, zero_smul]

/-- **The commutation relations** `[α^μ_m, α^ν_n] = m δ_(m+n,0) δ_(μν)`. -/
theorem alpha_comm [DecidableEq ι] (m n : ℤ) (f : MvPolynomial (ι × ℕ) ℂ) :
    alpha p μ m (alpha p ν n f)
      = alpha p ν n (alpha p μ m f) + alphaPairing μ ν m n • f := by
  rcases int_cases m with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have z : alphaPairing μ ν 0 n = 0 := by simp [alphaPairing]
    rw [alpha_zero, alpha_zero, map_smul, z, zero_smul, add_zero]
  all_goals rcases int_cases n with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have z : alphaPairing μ ν (j + 1) 0 = 0 := ite_eq_right fun h => by omega
    rw [alpha_zero, alpha_zero, map_smul, z, zero_smul, add_zero]
  · have z : alphaPairing μ ν (j + 1) (k + 1) = 0 := ite_eq_right fun h => by omega
    rw [z, zero_smul, add_zero]
    simp only [alpha_pos, map_smul]
    rw [smul_comm]
    congr 2
    exact pderiv_comm _ _ _
  · exact alpha_comm_pos_neg p μ ν j k f
  · have z : alphaPairing μ ν (Int.negSucc j) 0 = 0 := ite_eq_right fun h => by omega
    rw [alpha_zero, alpha_zero, map_smul, z, zero_smul, add_zero]
  · have s : alphaPairing μ ν (Int.negSucc j) (k + 1)
        = -alphaPairing ν μ (k + 1) (Int.negSucc j) := by
      unfold alphaPairing
      by_cases h : μ = ν
      · subst h
        simp only [and_true]
        rw [add_comm (Int.negSucc j)]
        split_ifs with h
        · rw [show Int.negSucc j = -((k : ℤ) + 1) by omega, Int.cast_neg]
        · rw [neg_zero]
      · rw [ite_eq_right fun c => h c.2, ite_eq_right fun c => h c.2.symm, neg_zero]
    rw [alpha_comm_pos_neg p ν μ k j f, s, neg_smul, add_neg_cancel_right]
  · have z : alphaPairing μ ν (Int.negSucc j) (Int.negSucc k) = 0 :=
      ite_eq_right fun h => by omega
    rw [z, zero_smul, add_zero]
    simp only [alpha_neg]
    exact mul_left_comm _ _ _

/-! ### Normal ordering and the generators -/

/-- The **normal ordered product** `:α_a α_b:`: the oscillator with the larger index acts first. -/
def normalProduct (a b : ℤ) : Module.End ℂ (MvPolynomial (ι × ℕ) ℂ) :=
  if a ≤ b then alpha p μ a * alpha p μ b else alpha p μ b * alpha p μ a

/-- The oscillators of modes beyond those that occur in `f` annihilate it. -/
private theorem exists_alpha_eq_zero (f : MvPolynomial (ι × ℕ) ℂ) :
    ∃ K : ℕ, ∀ (μ : ι) (m : ℤ), (K : ℤ) < m → alpha p μ m f = 0 := by
  classical
  refine ⟨f.vars.sup fun i => i.2 + 1, fun μ m hm => ?_⟩
  rcases int_cases m with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact absurd hm (by omega)
  · rw [alpha_pos, pderiv_eq_zero_of_notMem_vars, smul_zero]
    intro h
    have := Finset.le_sup (f := fun i : ι × ℕ => i.2 + 1) h
    exact absurd hm (by omega)
  · exact absurd hm (by omega)

private theorem normalProduct_eq_zero {f : MvPolynomial (ι × ℕ) ℂ} {K : ℕ}
    (hK : ∀ (μ : ι) (m : ℤ), (K : ℤ) < m → alpha p μ m f = 0) {a b : ℤ}
    (h : (K : ℤ) < max a b) : normalProduct p μ a b f = 0 := by
  unfold normalProduct
  split_ifs with hab
  · rw [max_eq_right hab] at h
    rw [Module.End.mul_eq_comp, LinearMap.comp_apply, hK μ b h, map_zero]
  · rw [max_eq_left (le_of_not_ge hab)] at h
    rw [Module.End.mul_eq_comp, LinearMap.comp_apply, hK μ a h, map_zero]

private theorem support_subset_Icc {f : MvPolynomial (ι × ℕ) ℂ} {K : ℕ}
    (hK : ∀ (μ : ι) (m : ℤ), (K : ℤ) < m → alpha p μ m f = 0) (n : ℤ) :
    (Function.support fun k => normalProduct p μ (n - k) k f) ⊆ Finset.Icc (n - K) K := by
  intro k hk
  rw [Finset.coe_Icc, Set.mem_Icc]
  by_contra h
  refine hk (normalProduct_eq_zero p μ hK ?_)
  rw [lt_max_iff]
  omega

/-- **The sums are finite**: only finitely many `:α_(n-k) α_k:` do not annihilate `f`. -/
theorem finite_support_normal (n : ℤ) (f : MvPolynomial (ι × ℕ) ℂ) :
    (Function.support fun k => normalProduct p μ (n - k) k f).Finite := by
  obtain ⟨K, hK⟩ := exists_alpha_eq_zero p f
  exact (Finset.finite_toSet _).subset (support_subset_Icc p μ hK n)

/-- The generator `L_n = (1/2) ∑_k :α_(n-k) α_k:` of the oscillator `μ`. -/
def oscL (n : ℤ) : Module.End ℂ (MvPolynomial (ι × ℕ) ℂ) where
  toFun f := (2 : ℂ)⁻¹ • ∑ᶠ k : ℤ, normalProduct p μ (n - k) k f
  map_add' f g := by
    simp only [map_add]
    rw [finsum_add_distrib (finite_support_normal p μ n f) (finite_support_normal p μ n g),
      smul_add]
  map_smul' c f := by
    simp only [map_smul, RingHom.id_apply]
    rw [← smul_finsum' c (finite_support_normal p μ n f), smul_comm]

theorem oscL_apply (n : ℤ) (f : MvPolynomial (ι × ℕ) ℂ) :
    oscL p μ n f = (2 : ℂ)⁻¹ • ∑ᶠ k : ℤ, normalProduct p μ (n - k) k f :=
  rfl

/-- `L_n f` as a sum over the modes up to a bound of those that occur in `f`. -/
theorem oscL_eq_sum {f : MvPolynomial (ι × ℕ) ℂ} {K : ℕ}
    (hK : ∀ (μ : ι) (m : ℤ), (K : ℤ) < m → alpha p μ m f = 0) (n : ℤ) :
    oscL p μ n f = (2 : ℂ)⁻¹ • ∑ k ∈ Finset.Icc (n - K) K, normalProduct p μ (n - k) k f := by
  rw [oscL_apply, finsum_eq_sum_of_support_subset _ (support_subset_Icc p μ hK n)]

/-! ### The commutator with the oscillators -/

/-- `[:α_a α_b:, α^ν_m] = [α_b, α_m] α_a + [α_a, α_m] α_b`. -/
private theorem normalProduct_alpha [DecidableEq ι] (a b m : ℤ) (f : MvPolynomial (ι × ℕ) ℂ) :
    normalProduct p μ a b (alpha p ν m f)
      = alpha p ν m (normalProduct p μ a b f)
        + (alphaPairing μ ν b m • alpha p μ a f + alphaPairing μ ν a m • alpha p μ b f) := by
  have key : ∀ a b : ℤ, alpha p μ a (alpha p μ b (alpha p ν m f))
      = alpha p ν m (alpha p μ a (alpha p μ b f))
        + (alphaPairing μ ν b m • alpha p μ a f + alphaPairing μ ν a m • alpha p μ b f) := by
    intro a b
    rw [alpha_comm p μ ν b m f, map_add, map_smul, alpha_comm p μ ν a m, add_assoc,
      add_comm (alphaPairing μ ν a m • _)]
  unfold normalProduct
  split_ifs
  · exact key a b
  · rw [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply, key b a,
      add_comm (alphaPairing μ ν a m • _)]

/-- **`[L^μ_n, α^ν_m] = -m α^μ_(m+n) δ_(μν)`**: the oscillators are the components of a conformal
current. -/
theorem oscL_alpha_comm [DecidableEq ι] (n m : ℤ) (f : MvPolynomial (ι × ℕ) ℂ) :
    oscL p μ n (alpha p ν m f)
      = alpha p ν m (oscL p μ n f)
        + if μ = ν then -(m : ℂ) • alpha p μ (m + n) f else 0 := by
  have s1 : (fun k => alphaPairing μ ν k m • alpha p μ (n - k) f).support ⊆ {-m} := fun k hk => by
    by_contra h
    refine hk ?_
    dsimp only
    rw [alphaPairing, ite_eq_right fun c => h (by simp; omega), zero_smul]
  have s2 : (fun k => alphaPairing μ ν (n - k) m • alpha p μ k f).support ⊆ {n + m} :=
    fun k hk => by
      by_contra h
      refine hk ?_
      dsimp only
      rw [alphaPairing, ite_eq_right fun c => h (by simp; omega), zero_smul]
  have f1 := (Set.finite_singleton _).subset s1
  have f2 := (Set.finite_singleton _).subset s2
  have N := finite_support_normal p μ n f
  have aN : (Function.support fun k => alpha p ν m (normalProduct p μ (n - k) k f)).Finite :=
    N.subset (Function.support_comp_subset (map_zero _) _)
  have f12 : (Function.support fun k => alphaPairing μ ν k m • alpha p μ (n - k) f
      + alphaPairing μ ν (n - k) m • alpha p μ k f).Finite :=
    (f1.union f2).subset (Function.support_add _ _)
  have pull : alpha p ν m (∑ᶠ k : ℤ, normalProduct p μ (n - k) k f)
      = ∑ᶠ k : ℤ, alpha p ν m (normalProduct p μ (n - k) k f) :=
    (alpha p ν m).toAddMonoidHom.map_finsum N
  have one : ∀ (g : ℤ → MvPolynomial (ι × ℕ) ℂ) (a : ℤ), g.support ⊆ {a} → ∑ᶠ k, g k = g a :=
    fun g a h => finsum_eq_single g a fun k hk => by
      by_contra c
      exact hk (h c)
  rw [oscL_apply, oscL_apply, map_smul, pull]
  simp only [normalProduct_alpha p μ ν]
  rw [finsum_add_distrib aN f12, finsum_add_distrib f1 f2, one _ _ s1, one _ _ s2, smul_add]
  refine congrArg _ ?_
  have e1 : n - -m = m + n := by ring
  have e2 : n - (n + m) = -m := by ring
  have e3 : n + m = m + n := add_comm _ _
  have c : alphaPairing μ ν (-m) m = if μ = ν then -(m : ℂ) else 0 := by
    simp [alphaPairing]
  rw [e1, e2, e3, c]
  split_ifs
  · rw [← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · rw [zero_smul, add_zero, smul_zero]

end PhysicsMath.QuantumFieldTheory.ConformalSymmetry
