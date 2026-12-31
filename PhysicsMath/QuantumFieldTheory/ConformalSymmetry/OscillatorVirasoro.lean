module

public import PhysicsMath.QuantumFieldTheory.ConformalSymmetry.Oscillators
public import PhysicsMath.QuantumFieldTheory.ConformalSymmetry.Representations
public import PhysicsMath.Mathematics.PolynomialConstant

/-!
# Oscillators with conformal symmetry

The sums `L_n` of `Oscillators.lean` form a representation of Virasoro's algebra with the central
charge `1` for each oscillator, and the constant polynomial is a primary state with the energy
`p²/2`.

The central charge is found without computing the sums of the commutators:
`[L_n, α_m] = -m α_(m+n)`, so `[L_m, L_n] - (m - n) L_(m+n)` commutes with all `α` and is a number;
by the classification of the central terms (`IsWittCocycle.existsUnique`) two values of it on the
constant polynomial fix the whole central term.

## Physical assumptions
None: these are operators on polynomials.

## Main definitions
- `oscillatorRep p μ`, `oscillatorSum p`: the representations of one and of all oscillators

## Main results
- `oscillatorRep`: central charge `1`
- `oscillatorSum`: **the central charges add**: `D` oscillators have `c = D`
- `isPrimary_one`, `isPrimary_one_sum`: `h = p²/2`

The inner product with `L_n† = L_(-n)` is in `OscillatorForm.lean`.

## Not covered
The decomposition into irreducible representations.

## References
- M. A. Virasoro, *Subsidiary Conditions and Ghosts in Dual-Resonance Models*, Phys. Rev. D **1**,
  2933 (1970), doi 10.1103/PhysRevD.1.2933
- P. Goddard, J. Goldstone, C. Rebbi, C. B. Thorn, *Quantum dynamics of a massless relativistic
  string*, Nucl. Phys. B **56**, 109 (1973), doi 10.1016/0550-3213(73)90223-X
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumFieldTheory.ConformalSymmetry

open MvPolynomial PhysicsMath.Mathematics

variable {ι : Type*} (p : ι → ℂ) (μ ν : ι)

/-! ### The constant term -/

/-- An operator that commutes with all oscillators is a number. -/
private theorem eq_smul_of_commute_alpha
    (D : Module.End ℂ (MvPolynomial (ι × ℕ) ℂ))
    (h : ∀ (ν : ι) (k : ℤ) f, D (alpha p ν k f) = alpha p ν k (D f)) :
    D = constantCoeff (D 1) • 1 := by
  have mul : ∀ f, D f = f * D 1 := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [C_eq_smul_one, map_smul, smul_mul_assoc, one_mul]
    | add f g hf hg => rw [map_add, hf, hg, add_mul]
    | mul_X f i hf =>
      have := h i.1 (Int.negSucc i.2) f
      rw [alpha_neg, alpha_neg, hf] at this
      rw [mul_comm f, this, mul_assoc]
  have const : D 1 = C (constantCoeff (D 1)) := by
    refine eq_C_of_pderiv_eq_zero fun i => ?_
    have := h i.1 (i.2 + 1) 1
    rw [alpha_pos, alpha_pos, pderiv_one, smul_zero, map_zero, eq_comm, smul_eq_zero] at this
    exact this.resolve_left (by exact_mod_cast Nat.succ_ne_zero i.2)
  refine LinearMap.ext fun f => ?_
  rw [mul f, LinearMap.smul_apply, one_apply_eq_self, smul_eq_C_mul, mul_comm, ← const]

/-- `L_n 1 = 0` for `n > 0`. -/
theorem oscL_one_pos {n : ℤ} (hn : 0 < n) : oscL p μ n 1 = 0 := by
  have hK : ∀ (μ : ι) (m : ℤ), ((0 : ℕ) : ℤ) < m → alpha p μ m 1 = 0 := fun μ m hm => by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
    rw [alpha_pos, pderiv_one, smul_zero]
  rw [oscL_eq_sum p μ hK, Finset.Icc_eq_empty (by omega), Finset.sum_empty, smul_zero]

/-- `L_0 1 = (p²/2) 1`. -/
theorem oscL_one_zero : oscL p μ 0 1 = (p μ ^ 2 / 2) • 1 := by
  have hK : ∀ (μ : ι) (m : ℤ), ((0 : ℕ) : ℤ) < m → alpha p μ m 1 = 0 := fun μ m hm => by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
    rw [alpha_pos, pderiv_one, smul_zero]
  have s : Finset.Icc ((0 : ℤ) - (0 : ℕ)) (0 : ℕ) = {0} := by
    rw [Nat.cast_zero, sub_zero, Finset.Icc_self]
  rw [oscL_eq_sum p μ hK, s, Finset.sum_singleton, sub_zero, normalProduct, ite_eq_left le_rfl,
    Module.End.mul_eq_comp, LinearMap.comp_apply, alpha_zero, alpha_zero, smul_smul,
    smul_smul]
  congr 1
  ring

/-- For `n < 0` the polynomial `L_n f` has no constant term. -/
private theorem constantCoeff_oscL_neg {n : ℤ} (hn : n < 0) (f : MvPolynomial (ι × ℕ) ℂ) :
    constantCoeff (oscL p μ n f) = 0 := by
  have z : ∀ k, constantCoeff (normalProduct p μ (n - k) k f) = 0 := by
    intro k
    have neg : ∀ m : ℤ, m < 0 → ∀ g, constantCoeff (alpha p μ m g) = 0 := fun m hm g => by
      obtain ⟨j, rfl⟩ := Int.eq_negSucc_of_lt_zero hm
      rw [alpha_neg, map_mul, constantCoeff_X, zero_mul]
    unfold normalProduct
    split_ifs with h
    · rw [Module.End.mul_eq_comp, LinearMap.comp_apply, neg _ (by omega)]
    · rw [Module.End.mul_eq_comp, LinearMap.comp_apply, neg _ (by omega)]
  have h := constantCoeff.toAddMonoidHom.map_finsum (finite_support_normal p μ n f)
  change constantCoeff (∑ᶠ k, normalProduct p μ (n - k) k f)
    = ∑ᶠ k, constantCoeff (normalProduct p μ (n - k) k f) at h
  rw [oscL_apply, smul_eq_C_mul, map_mul, h, finsum_eq_zero_of_forall_eq_zero z, mul_zero]

/-- `L_(-1) 1 = p x_1`. -/
theorem oscL_neg_one_one : oscL p μ (-1) 1 = p μ • X (μ, 0) := by
  have hK : ∀ (μ : ι) (m : ℤ), ((0 : ℕ) : ℤ) < m → alpha p μ m 1 = 0 := fun μ m hm => by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
    rw [alpha_pos, pderiv_one, smul_zero]
  have s : Finset.Icc ((-1 : ℤ) - (0 : ℕ)) (0 : ℕ) = {-1, 0} := rfl
  have v : alpha p μ (-1) (alpha p μ 0 1) = p μ • X (μ, 0) := by
    rw [alpha_zero, show (-1 : ℤ) = Int.negSucc 0 by rfl, alpha_neg, mul_smul_comm, mul_one]
  have a : normalProduct p μ (-1 - -1) (-1) 1 = p μ • X (μ, 0) := by
    rw [normalProduct, ite_eq_right (by omega), show (-1 : ℤ) - -1 = 0 by rfl]
    exact v
  have b : normalProduct p μ (-1 - 0) 0 1 = p μ • X (μ, 0) := by
    rw [normalProduct, ite_eq_left (by omega), sub_zero]
    exact v
  rw [oscL_eq_sum p μ hK, s, Finset.sum_pair (by omega), a, b, ← two_smul ℂ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- `L_1 L_(-1) 1 = p²`. -/
private theorem oscL_one_neg_one : oscL p μ 1 (oscL p μ (-1) 1) = p μ ^ 2 • 1 := by
  classical
  have hK : ∀ (μ : ι) (m : ℤ), ((0 : ℕ) : ℤ) < m → alpha p μ m 1 = 0 := fun μ m hm => by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
    rw [alpha_pos, pderiv_one, smul_zero]
  have lower := oscL_neg_one_one p μ
  have d1 : alpha p μ 1 (X (μ, 0)) = 1 := by
    rw [show (1 : ℤ) = ((0 : ℕ) : ℤ) + 1 by rfl, alpha_pos, pderiv_X_self, Nat.cast_zero,
      zero_add, one_smul]
  have hK1 : ∀ (ν : ι) (m : ℤ), ((1 : ℕ) : ℤ) < m → alpha p ν m (X (μ, 0)) = 0 :=
    fun ν m hm => by
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
      rw [alpha_pos, pderiv_X_of_ne, smul_zero]
      intro h
      simp only [Prod.mk.injEq] at h
      omega
  have raise : oscL p μ 1 (X (μ, 0)) = p μ • 1 := by
    have s : Finset.Icc ((1 : ℤ) - (1 : ℕ)) (1 : ℕ) = {0, 1} := rfl
    have v : alpha p μ 0 (alpha p μ 1 (X (μ, 0))) = p μ • 1 := by rw [d1, alpha_zero]
    have a : normalProduct p μ (1 - 0) 0 (X (μ, 0)) = p μ • 1 := by
      rw [normalProduct, ite_eq_right (by omega), sub_zero]
      exact v
    have b : normalProduct p μ (1 - 1) 1 (X (μ, 0)) = p μ • 1 := by
      rw [sub_self, normalProduct, ite_eq_left zero_le_one]
      exact v
    rw [oscL_eq_sum p μ hK1, s, Finset.sum_pair zero_ne_one, a, b, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [lower, map_smul, raise, smul_smul, sq]

/-- `L_2 L_(-2) 1 = (2 p² + 1/2) 1`. -/
private theorem oscL_two_neg_two : oscL p μ 2 (oscL p μ (-2) 1) = (2 * p μ ^ 2 + 1 / 2) • 1 := by
  classical
  have hK : ∀ (μ : ι) (m : ℤ), ((0 : ℕ) : ℤ) < m → alpha p μ m 1 = 0 := fun μ m hm => by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
    rw [alpha_pos, pderiv_one, smul_zero]
  set g : MvPolynomial (ι × ℕ) ℂ := p μ • X (μ, 1) + (2 : ℂ)⁻¹ • (X (μ, 0) * X (μ, 0)) with hg
  have lower : oscL p μ (-2) 1 = g := by
    have s : Finset.Icc ((-2 : ℤ) - (0 : ℕ)) (0 : ℕ) = {-2, -1, 0} := rfl
    have v : alpha p μ (-2) (alpha p μ 0 1) = p μ • X (μ, 1) := by
      rw [alpha_zero, show (-2 : ℤ) = Int.negSucc 1 by rfl, alpha_neg, mul_smul_comm, mul_one]
    have a : normalProduct p μ (-2 - -2) (-2) 1 = p μ • X (μ, 1) := by
      rw [normalProduct, ite_eq_right (by omega), show (-2 : ℤ) - -2 = 0 by rfl]
      exact v
    have b : normalProduct p μ (-2 - -1) (-1) 1 = X (μ, 0) * X (μ, 0) := by
      rw [show (-2 : ℤ) - -1 = -1 by rfl, normalProduct, ite_eq_left le_rfl,
        Module.End.mul_eq_comp, LinearMap.comp_apply, show (-1 : ℤ) = Int.negSucc 0 by rfl,
        alpha_neg, alpha_neg, mul_one]
    have c : normalProduct p μ (-2 - 0) 0 1 = p μ • X (μ, 1) := by
      rw [normalProduct, ite_eq_left (by omega), sub_zero]
      exact v
    rw [oscL_eq_sum p μ hK, s, Finset.sum_insert (by decide), Finset.sum_pair (by omega), a, b,
      c, hg]
    module
  have d2 : alpha p μ 2 g = (2 * p μ) • 1 := by
    rw [show (2 : ℤ) = ((1 : ℕ) : ℤ) + 1 by rfl, alpha_pos, hg]
    simp only [map_add, Derivation.map_smul, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (show (μ, 0) ≠ (μ, 1) by simp), zero_mul, mul_zero, add_zero, smul_zero]
    rw [smul_smul]
    congr 1
    push_cast
    ring
  have d1 : alpha p μ 1 g = X (μ, 0) := by
    rw [show (1 : ℤ) = ((0 : ℕ) : ℤ) + 1 by rfl, alpha_pos, hg]
    simp only [map_add, Derivation.map_smul, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (show (μ, 1) ≠ (μ, 0) by simp), smul_zero, zero_add, one_mul, mul_one]
    rw [Nat.cast_zero, zero_add, one_smul, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have d11 : alpha p μ 1 (X (μ, 0)) = 1 := by
    rw [show (1 : ℤ) = ((0 : ℕ) : ℤ) + 1 by rfl, alpha_pos, pderiv_X_self, Nat.cast_zero,
      zero_add, one_smul]
  have hK2 : ∀ (ν : ι) (m : ℤ), ((2 : ℕ) : ℤ) < m → alpha p ν m g = 0 := fun ν m hm => by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
    have h0 : (μ, 0) ≠ (ν, k) := fun h => by
      simp only [Prod.mk.injEq] at h
      omega
    have h1 : (μ, 1) ≠ (ν, k) := fun h => by
      simp only [Prod.mk.injEq] at h
      omega
    rw [alpha_pos, hg]
    simp only [map_add, Derivation.map_smul, pderiv_mul, pderiv_X_of_ne h0, pderiv_X_of_ne h1,
      zero_mul,      mul_zero, add_zero, smul_zero]
  have s : Finset.Icc ((2 : ℤ) - (2 : ℕ)) (2 : ℕ) = {0, 1, 2} := rfl
  have v : alpha p μ 0 (alpha p μ 2 g) = (2 * p μ ^ 2) • 1 := by
    rw [d2, alpha_zero, smul_smul]
    congr 1
    ring
  have a : normalProduct p μ (2 - 0) 0 g = (2 * p μ ^ 2) • 1 := by
    rw [normalProduct, ite_eq_right (by omega), sub_zero]
    exact v
  have b : normalProduct p μ (2 - 1) 1 g = 1 := by
    rw [show (2 : ℤ) - 1 = 1 by rfl, normalProduct, ite_eq_left le_rfl, Module.End.mul_eq_comp,
      LinearMap.comp_apply, d1, d11]
  have c : normalProduct p μ (2 - 2) 2 g = (2 * p μ ^ 2) • 1 := by
    rw [sub_self, normalProduct, ite_eq_left zero_le_two]
    exact v
  rw [lower, oscL_eq_sum p μ hK2, s, Finset.sum_insert (by decide), Finset.sum_pair (by omega),
    a, b, c]
  module

/-! ### Virasoro's algebra -/

/-- The difference `[L_m, L_n] - (m - n) L_(m+n)`. -/
private def anomaly (m n : ℤ) : Module.End ℂ (MvPolynomial (ι × ℕ) ℂ) :=
  oscL p μ m * oscL p μ n - oscL p μ n * oscL p μ m - ((m : ℂ) - n) • oscL p μ (m + n)

private theorem anomaly_apply (m n : ℤ) (f : MvPolynomial (ι × ℕ) ℂ) :
    anomaly p μ m n f = oscL p μ m (oscL p μ n f) - oscL p μ n (oscL p μ m f)
      - ((m : ℂ) - n) • oscL p μ (m + n) f :=
  rfl

/-- The central term: the constant term of the difference on the constant polynomial. -/
private def centralTerm (m n : ℤ) : ℂ := constantCoeff (anomaly p μ m n 1)

private theorem anomaly_eq (m n : ℤ) : anomaly p μ m n = centralTerm p μ m n • 1 := by
  classical
  refine eq_smul_of_commute_alpha p _ fun ν k f => ?_
  have c : ∀ (n k : ℤ) (f : MvPolynomial (ι × ℕ) ℂ), oscL p μ n (alpha p ν k f)
      = alpha p ν k (oscL p μ n f)
        + if μ = ν then -(k : ℂ) • alpha p μ (k + n) f else 0 := fun n k f =>
    oscL_alpha_comm p μ ν n k f
  rw [anomaly_apply, anomaly_apply]
  by_cases h : μ = ν
  · subst h
    have c' : ∀ (n k : ℤ) (f : MvPolynomial (ι × ℕ) ℂ), oscL p μ n (alpha p μ k f)
        = alpha p μ k (oscL p μ n f) + -(k : ℂ) • alpha p μ (k + n) f := fun n k f => by
      rw [c, ite_eq_left rfl]
    simp only [c', map_add, map_smul, map_sub]
    rw [show k + n + m = k + (m + n) by ring, show k + m + n = k + (m + n) by ring]
    push_cast
    module
  · simp only [c, ite_eq_right h, add_zero, map_sub, map_smul]

private theorem isWittCocycle_centralTerm : IsWittCocycle (centralTerm p μ) := by
  have scalar : ∀ m n f, oscL p μ m (oscL p μ n f) = oscL p μ n (oscL p μ m f)
      + ((m : ℂ) - n) • oscL p μ (m + n) f + centralTerm p μ m n • f := by
    intro m n f
    have h := LinearMap.congr_fun (anomaly_eq p μ m n) f
    rw [anomaly_apply, LinearMap.smul_apply, one_apply_eq_self] at h
    rw [← h]
    abel
  refine ⟨fun m n => ?_, fun m n k => ?_⟩
  · have e : anomaly p μ n m 1 = -anomaly p μ m n 1 := by
      rw [anomaly_apply, anomaly_apply, add_comm n m, ← neg_sub (m : ℂ), neg_smul]
      abel
    rw [centralTerm, centralTerm, e, map_neg]
  · -- the Jacobi identity on the constant polynomial
    have br : ∀ a b d : ℤ, oscL p μ (a + b) (oscL p μ d 1)
        - oscL p μ d (oscL p μ (a + b) 1)
        = ((a : ℂ) + b - d) • oscL p μ (a + b + d) 1 + centralTerm p μ (a + b) d • 1 := by
      intro a b d
      rw [scalar (a + b) d, Int.cast_add]
      abel
    have double : ∀ a b d : ℤ,
        (oscL p μ a (oscL p μ b (oscL p μ d 1)) - oscL p μ b (oscL p μ a (oscL p μ d 1)))
          - (oscL p μ d (oscL p μ a (oscL p μ b 1)) - oscL p μ d (oscL p μ b (oscL p μ a 1)))
        = ((a : ℂ) - b) • (((a : ℂ) + b - d) • oscL p μ (a + b + d) 1
            + centralTerm p μ (a + b) d • 1) := by
      intro a b d
      have c : centralTerm p μ a b • oscL p μ d 1
          = oscL p μ d (centralTerm p μ a b • 1) := (map_smul _ _ _).symm
      rw [scalar a b (oscL p μ d 1), ← br a b d, scalar a b 1, map_add, map_add, map_smul, c,
        smul_sub]
      abel
    have total : ((m : ℂ) - n) • (((m : ℂ) + n - k) • oscL p μ (m + n + k) 1
          + centralTerm p μ (m + n) k • 1)
        + ((n : ℂ) - k) • (((n : ℂ) + k - m) • oscL p μ (n + k + m) 1
          + centralTerm p μ (n + k) m • 1)
        + ((k : ℂ) - m) • (((k : ℂ) + m - n) • oscL p μ (k + m + n) 1
          + centralTerm p μ (k + m) n • 1) = 0 := by
      rw [← double, ← double, ← double]
      abel
    rw [show n + k + m = m + n + k by ring, show k + m + n = m + n + k by ring] at total
    have z : (((m : ℂ) - n) * centralTerm p μ (m + n) k
        + ((n : ℂ) - k) * centralTerm p μ (n + k) m
        + ((k : ℂ) - m) * centralTerm p μ (k + m) n) • (1 : MvPolynomial (ι × ℕ) ℂ) = 0 := by
      rw [← total]
      module
    exact (smul_eq_zero.1 z).resolve_right one_ne_zero

/-- The central term on the constant polynomial. -/
private theorem centralTerm_eq (m n : ℤ) :
    centralTerm p μ m n = virasoroCocycle 1 m n := by
  have h := isWittCocycle_centralTerm p μ
  obtain ⟨c, ⟨f, hf⟩, -⟩ := h.existsUnique
  have value : ∀ m n, centralTerm p μ m n
      = constantCoeff (oscL p μ m (oscL p μ n 1)) - constantCoeff (oscL p μ n (oscL p μ m 1))
        - ((m : ℂ) - n) * constantCoeff (oscL p μ (m + n) 1) := fun m n => by
    rw [centralTerm, anomaly_apply, map_sub, map_sub, smul_eq_C_mul, map_mul, constantCoeff_C]
  have c0 : ∀ g : MvPolynomial (ι × ℕ) ℂ, constantCoeff (oscL p μ 0 g)
      = p μ ^ 2 / 2 * constantCoeff g := by
    intro g
    have other : ∀ k : ℤ, k ≠ 0 → constantCoeff (normalProduct p μ (0 - k) k g) = 0 := by
      intro k hk
      have neg : ∀ m : ℤ, m < 0 → ∀ f, constantCoeff (alpha p μ m f) = 0 := fun m hm f => by
        obtain ⟨j, rfl⟩ := Int.eq_negSucc_of_lt_zero hm
        rw [alpha_neg, map_mul, constantCoeff_X, zero_mul]
      unfold normalProduct
      split_ifs
      · rw [Module.End.mul_eq_comp, LinearMap.comp_apply, neg _ (by omega)]
      · rw [Module.End.mul_eq_comp, LinearMap.comp_apply, neg _ (by omega)]
    have s := constantCoeff.toAddMonoidHom.map_finsum (finite_support_normal p μ 0 g)
    change constantCoeff (∑ᶠ k, normalProduct p μ (0 - k) k g)
      = ∑ᶠ k, constantCoeff (normalProduct p μ (0 - k) k g) at s
    have z : normalProduct p μ (0 - 0) 0 g = p μ ^ 2 • g := by
      rw [sub_zero, normalProduct, ite_eq_left le_rfl, Module.End.mul_eq_comp,
        LinearMap.comp_apply, alpha_zero, alpha_zero, smul_smul, sq]
    rw [oscL_apply, smul_eq_C_mul, map_mul, constantCoeff_C, s, finsum_eq_single _ 0 other, z,
      smul_eq_C_mul, map_mul, constantCoeff_C]
    ring
  have vanish : ∀ n : ℤ, n ≠ 0 → f n = 0 := by
    intro n hn
    have z : centralTerm p μ n 0 = 0 := by
      rcases lt_or_gt_of_ne hn with hn | hn
      · rw [value, oscL_one_zero, map_smul, add_zero, smul_eq_C_mul, map_mul, constantCoeff_C,
          c0, constantCoeff_oscL_neg p μ hn]
        ring
      · rw [value, oscL_one_zero, map_smul, add_zero, oscL_one_pos p μ hn, map_zero, smul_zero,
          map_zero, mul_zero, sub_zero, sub_zero]
    rw [hf, virasoroCocycle, ite_eq_right (by omega), zero_add, add_zero, Int.cast_zero,
      sub_zero] at z
    exact (mul_eq_zero.1 z).resolve_left (Int.cast_ne_zero.2 hn)
  have f0 : f 0 = 0 := by
    have z : centralTerm p μ 1 (-1) = 0 := by
      rw [value, show (1 : ℤ) + -1 = 0 by rfl, oscL_one_neg_one, oscL_one_pos p μ one_pos,
        map_zero, oscL_one_zero]
      simp only [map_zero, sub_zero, smul_eq_C_mul, map_mul, constantCoeff_C, map_one]
      push_cast
      ring
    rw [hf, virasoroCocycle, ite_eq_left (by omega), show (1 : ℤ) + -1 = 0 by rfl] at z
    push_cast at z
    have : (2 : ℂ) * f 0 = 0 := by linear_combination z
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have c1 : c = 1 := by
    have z : centralTerm p μ 2 (-2) = 1 / 2 := by
      rw [value, show (2 : ℤ) + -2 = 0 by rfl, oscL_two_neg_two, oscL_one_pos p μ two_pos,
        map_zero, oscL_one_zero]
      simp only [map_zero, sub_zero, smul_eq_C_mul, map_mul, constantCoeff_C, map_one]
      push_cast
      ring
    rw [hf, virasoroCocycle, ite_eq_left (by omega), show (2 : ℤ) + -2 = 0 by rfl, f0] at z
    push_cast at z
    linear_combination 2 * z
  rw [hf, c1]
  by_cases hmn : m + n = 0
  · rw [hmn, f0, mul_zero, add_zero]
  · rw [vanish _ hmn, mul_zero, add_zero]

/-- **One oscillator has the central charge `1`.** -/
def oscillatorRep (p : ι → ℂ) (μ : ι) : VirasoroRep (MvPolynomial (ι × ℕ) ℂ) 1 where
  L := oscL p μ
  comm m n := by
    have h := anomaly_eq p μ m n
    rw [centralTerm_eq, anomaly, sub_eq_iff_eq_add'] at h
    exact h

/-- The generators of different oscillators commute. -/
theorem commute_oscL [DecidableEq ι] {μ ν : ι} (h : μ ≠ ν) (m n : ℤ) :
    Commute (oscL p μ m) (oscL p ν n) := by
  have a : ∀ (k : ℤ) f, oscL p μ m (alpha p ν k f) = alpha p ν k (oscL p μ m f) := fun k f => by
    rw [oscL_alpha_comm, ite_eq_right h, add_zero]
  have N : ∀ (k : ℤ) f, oscL p μ m (normalProduct p ν (n - k) k f)
      = normalProduct p ν (n - k) k (oscL p μ m f) := fun k f => by
    unfold normalProduct
    split_ifs <;>
      rw [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply, a, a]
  refine LinearMap.ext fun f => ?_
  have s := (oscL p μ m).toAddMonoidHom.map_finsum (finite_support_normal p ν n f)
  change oscL p μ m (∑ᶠ k, normalProduct p ν (n - k) k f)
    = ∑ᶠ k, oscL p μ m (normalProduct p ν (n - k) k f) at s
  change oscL p μ m (oscL p ν n f) = oscL p ν n (oscL p μ m f)
  rw [oscL_apply p ν, oscL_apply p ν, map_smul, s]
  simp only [N]

/-- **The central charges add**: the oscillators `μ ∈ ι` together have the central charge equal to
their number. -/
def oscillatorSum [Fintype ι] [DecidableEq ι] (p : ι → ℂ) :
    VirasoroRep (MvPolynomial (ι × ℕ) ℂ) (∑ _ : ι, (1 : ℂ)) :=
  VirasoroRep.sum Finset.univ (fun μ => oscillatorRep p μ) fun _ _ h => commute_oscL p h

/-- **The constant polynomial is a primary state** with the energy `p_μ²/2`. -/
theorem isPrimary_one : IsPrimary (oscillatorRep p μ) (p μ ^ 2 / 2) 1 :=
  ⟨oscL_one_zero p μ, fun _ hn => oscL_one_pos p μ hn⟩

/-- For all oscillators together the energy is `p²/2`. -/
theorem isPrimary_one_sum [Fintype ι] [DecidableEq ι] :
    IsPrimary (oscillatorSum p) (∑ μ, p μ ^ 2 / 2) 1 := by
  refine ⟨?_, fun n hn => ?_⟩
  · change (∑ μ, oscL p μ 0) 1 = _
    rw [LinearMap.sum_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun μ _ => oscL_one_zero p μ
  · change (∑ μ, oscL p μ n) 1 = 0
    rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun μ _ => oscL_one_pos p μ hn

end PhysicsMath.QuantumFieldTheory.ConformalSymmetry
