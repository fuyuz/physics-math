module

public import PhysicsMath.CondensedMatter.TopologicalChains.Fermions
public import PhysicsMath.Mathematics.CliffordPairs
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Transfer

/-!
# The transfer matrix in terms of Majorana operators

In the basis of the characters of a row, the transfer matrix is, on the states that are even
under the reversal of all spins, the product

`W = (2 sinh 2K₁)^(N/2) e^(K₂ H₂ / 2) e^(K₁* H₁) e^(K₂ H₂ / 2)`,

where `H₁ = ∑_j i b_j a_j` and `H₂ = ∑_j i τ_j a_(j+1) b_j` are quadratic in the Majorana
operators of `N` fermion sites (Jordan–Wigner), and `K₁*` is the dual coupling. The bond that
closes the ring has the sign `τ_j = -1` on the even states, which gives antiperiodic momenta. On
the odd states the same product with `τ_j = 1`, and so periodic momenta, is the transfer matrix.
Both signs are written `(-1)^s`.

## Physical assumptions
Those of `Transfer`.

## Main definitions
- `rowExp`, `bondExp`: `e^(θ H₂)` and `e^(θ H₁)`
- `fockTransfer`: `W`; `fockTransferClosing`: the same with the closing sign `(-1)^s`

## Main results
- `fockTransferClosing_mulVec_charMatrix`: `W H g = H V g` for every `g` with
  `g(-s) = (-1)^(s+1) g(s)` under spin reversal, `H` the matrix of characters
- `posDef_fockTransfer`, `det_fockTransfer`, `commute_parity_fockTransfer`
- `fockTransfer_mul_majoranaLin`: `W γ(v) = γ(R v) W` with a linear map `R`

## References
- T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of many
  fermions*, Rev. Mod. Phys. **36**, 856 (1964)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Matrix Finset Real Complex PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains
open scoped ComplexOrder

variable {N : ℕ}

theorem isCliffordFamily_majorana : IsCliffordFamily (majorana (N := N)) :=
  ⟨isHermitian_majorana, majorana_anticomm⟩

/-- The pairs `(a_(j+1), b_j)` of the bonds inside a row. -/
def rowPairs (N : ℕ) [NeZero N] : Fin N ⊕ Fin N ≃ Fin N ⊕ Fin N :=
  Equiv.sumCongr (Equiv.addRight 1) (Equiv.refl _)

/-- The signs `τ_j` of the bonds from `j` to `j + 1`, with the sign `(-1)^s` for the bond that
closes the ring. -/
def closingSign [NeZero N] (s : ℕ) (j : Fin N) : ℝ := if j + 1 = 0 then (-1) ^ s else 1

theorem closingSign_mul_self [NeZero N] (s : ℕ) (j : Fin N) :
    closingSign s j * closingSign s j = 1 := by
  unfold closingSign
  split_ifs
  · rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  · exact mul_one 1

/-- The sign `τ_j` of the bond from `j` to `j + 1` in the even sector: it is `-1` for the bond
that closes the ring. -/
def bondSign [NeZero N] : Fin N → ℝ := closingSign 1

theorem bondSign_mul_self [NeZero N] (j : Fin N) : bondSign j * bondSign j = 1 :=
  closingSign_mul_self 1 j

/-- `e^(θ H₂)`, `H₂ = ∑_j i τ_j a_(j+1) b_j`, with the closing sign `(-1)^s`. -/
noncomputable def rowExpClosing (N : ℕ) [NeZero N] (s : ℕ) (θ : ℝ) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  pairExp majorana (rowPairs N) (closingSign s) isCliffordFamily_majorana θ

/-- `e^(θ H₂)` in the even sector. -/
noncomputable def rowExp (N : ℕ) [NeZero N] (θ : ℝ) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  rowExpClosing N 1 θ

/-- `e^(θ H₁)`, `H₁ = ∑_j i b_j a_j`. -/
noncomputable def bondExp (N : ℕ) (θ : ℝ) : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  pairExp majorana (Equiv.sumComm (Fin N) (Fin N)) (fun _ => 1) isCliffordFamily_majorana θ

/-- `i b_j a_j` is the spin `s_j` in the basis of the sets. -/
theorem pairTerm_bond_mulVec (j : Fin N) (f : Finset (Fin N) → ℂ) :
    pairTerm majorana (Equiv.sumComm (Fin N) (Fin N)) (fun _ => (1 : ℝ)) j *ᵥ f
      = fun S => (rowSpin S j : ℂ) * f S := by
  funext S
  simp only [pairTerm, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, smul_mulVec,
    ← mulVec_mulVec, Pi.smul_apply, smul_eq_mul, majorana_mulVec, majoranaPhase, majoranaSite,
    Sum.elim_inl, Sum.elim_inr, id, flipSite_flipSite, jwSign_flipSite, lt_irrefl, ite_false,
    one_mul, ofReal_one, mul_one, rowSpin]
  split_ifs
  · push_cast
    linear_combination (jwSign j S * jwSign j S * f S) * I_mul_I - f S * jwSign_mul_self j S
  · push_cast
    linear_combination -(jwSign j S * jwSign j S * f S) * I_mul_I + f S * jwSign_mul_self j S

/-- For the last site the Jordan–Wigner string is the parity. -/
theorem jwSign_last [NeZero N] {j : Fin N} (hj : j + 1 = 0) (S : Finset (Fin N)) :
    jwSign j S * (rowSpin S j : ℂ) = (-1) ^ S.card := by
  have hfilter : S.filter (· < j) = S.erase j := by
    ext i
    have hle : i ≤ j := by
      have h1 : j.val + 1 = N := by
        have h := congrArg Fin.val hj
        rw [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.add_mod_mod] at h
        have hle : j.val + 1 ≤ N := j.isLt
        refine hle.antisymm (not_lt.mp fun hlt => ?_)
        rw [Nat.mod_eq_of_lt hlt] at h
        exact Nat.succ_ne_zero _ h
      exact Fin.le_iff_val_le_val.mpr (by have := i.isLt; omega)
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.2.ne, h.1⟩, fun h => ⟨h.2, lt_of_le_of_ne hle h.1⟩⟩
  rw [jwSign, hfilter, rowSpin]
  split_ifs with h
  · rw [← card_erase_add_one h, pow_succ]
    push_cast
    ring
  · rw [erase_eq_of_notMem h, ofReal_one, mul_one]

/-- The set with the sites `j` and `j + 1` flipped. -/
def bondFlip [NeZero N] (j : Fin N) (S : Finset (Fin N)) : Finset (Fin N) :=
  flipSite j (flipSite (j + 1) S)

/-- `i τ_j a_(j+1) b_j` flips the sites `j` and `j + 1`, up to the parity and the sign for the
closing bond. -/
theorem pairTerm_closing_mulVec [NeZero N] (s : ℕ) (j : Fin N) (f : Finset (Fin N) → ℂ)
    (S : Finset (Fin N)) :
    (pairTerm majorana (rowPairs N) (closingSign s) j *ᵥ f) S
      = (if j + 1 = 0 then (-1) ^ (S.card + s + 1) else 1) * f (bondFlip j S) := by
  have happ : (pairTerm majorana (rowPairs N) (closingSign s) j *ᵥ f) S
      = I * closingSign s j * (jwSign (j + 1) S
        * (majoranaPhase (Sum.inr j) (flipSite (j + 1) S) * f (bondFlip j S))) := by
    simp only [pairTerm, rowPairs, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.coe_addRight, Equiv.coe_refl, id, smul_mulVec, ← mulVec_mulVec, Pi.smul_apply,
      smul_eq_mul, majorana_mulVec, majoranaSite, Sum.elim_inl, Sum.elim_inr, bondFlip]
    rfl
  have hI : ∀ x : ℂ, I * (x * I) = -x := fun x => by linear_combination x * I_mul_I
  rw [happ]
  by_cases hj : j + 1 = 0
  · have hphase : majoranaPhase (Sum.inr j) (flipSite (j + 1) S)
        = -majoranaPhase (Sum.inr j) S := by
      rw [hj]
      simp only [majoranaPhase, jwSign_flipSite, mem_flipSite]
      by_cases h0 : j = 0
      · subst h0
        by_cases hm : (0 : Fin N) ∈ S <;> simp [hm, jwSign]
      · have hlt : (0 : Fin N) < j := Fin.pos_iff_ne_zero.mpr h0
        simp only [ite_eq_left hlt, ite_eq_right h0, neg_mul, one_mul]
    have h0 : jwSign (j + 1) S = 1 := by
      rw [hj, jwSign, filter_false_of_mem (fun i _ => Fin.not_lt_zero i), card_empty, pow_zero]
    rw [hphase, h0, closingSign, ite_eq_left hj, ite_eq_left hj, pow_succ, pow_add,
      ← jwSign_last hj S]
    simp only [majoranaPhase, rowSpin]
    split_ifs <;> push_cast <;>
      linear_combination (norm := ring_nf) ((-1) ^ s * jwSign j S * f (bondFlip j S)) * I_mul_I
    simp only [I_sq]; ring
  · have hval : (j + 1).val = j.val + 1 := by
      have hN : j.val + 1 < N := by
        refine lt_of_le_of_ne j.isLt fun h => hj (Fin.ext ?_)
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, show j.val + 1 = N from h, Nat.mod_self,
          Fin.val_zero]
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hN]
    have hlt : j < j + 1 := Fin.lt_def.mpr (by omega)
    have hsign : jwSign (j + 1) S = jwSign j S * (rowSpin S j : ℂ) := by
      have hfilter : S.filter (· < j + 1) = S.filter (· < j) ∪ S.filter (· = j) := by
        rw [← filter_or]
        refine filter_congr fun i _ => ?_
        rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff]
        omega
      have hdisj : Disjoint (S.filter (· < j)) (S.filter (· = j)) :=
        disjoint_filter.mpr fun i _ h h' => absurd h' h.ne
      rw [jwSign, jwSign, hfilter, card_union_of_disjoint hdisj, pow_add, filter_eq', rowSpin]
      split_ifs <;> simp
    have hphase : majoranaPhase (Sum.inr j) (flipSite (j + 1) S)
        = majoranaPhase (Sum.inr j) S := by
      simp only [majoranaPhase, jwSign_flipSite, mem_flipSite, ite_eq_right hlt.not_gt, one_mul,
        ite_eq_right hlt.ne]
    rw [hphase, hsign, closingSign, ite_eq_right hj, ite_eq_right hj]
    simp only [majoranaPhase, rowSpin]
    split_ifs <;> push_cast <;>
      linear_combination (norm := ring_nf)
        -(jwSign j S * jwSign j S * f (bondFlip j S)) * I_mul_I
          + f (bondFlip j S) * jwSign_mul_self j S

theorem pairTerm_row_mulVec [NeZero N] (j : Fin N) (f : Finset (Fin N) → ℂ)
    (S : Finset (Fin N)) :
    (pairTerm majorana (rowPairs N) bondSign j *ᵥ f) S
      = (if j + 1 = 0 then (-1) ^ S.card else 1) * f (bondFlip j S) := by
  rw [bondSign, pairTerm_closing_mulVec]
  simp only [add_assoc, one_add_one_eq_two, pow_add, neg_one_sq, mul_one]

theorem rowChar_flipSite (j : Fin N) (S T : Finset (Fin N)) :
    rowChar (flipSite j S) T = rowSpin T j * rowChar S T := by
  unfold flipSite rowChar
  split_ifs with h
  · rw [← mul_prod_erase S _ h, ← mul_assoc, rowSpin_mul_self, one_mul]
  · rw [prod_insert h]

theorem charMatrix_mulVec_apply (g : Finset (Fin N) → ℂ) (S : Finset (Fin N)) :
    (charMatrix N *ᵥ g) S = ∑ T, (rowChar S T : ℂ) * g T := by
  simp only [mulVec, dotProduct, charMatrix, of_apply]

/-- Reversing all spins multiplies the characters by the parity: a function with
`g(-s) = (-1)^(t) g(s)` becomes a state of parity `(-1)^t`. -/
theorem neg_one_pow_mul_charMatrix_mulVec_of_compl {t : ℕ} {g : Finset (Fin N) → ℂ}
    (hg : ∀ T, g Tᶜ = (-1) ^ t * g T) (S : Finset (Fin N)) :
    (-1) ^ S.card * (charMatrix N *ᵥ g) S = (-1) ^ t * (charMatrix N *ᵥ g) S := by
  rw [charMatrix_mulVec_apply, mul_sum, mul_sum]
  refine Fintype.sum_bijective compl compl_bijective _ _ fun T => ?_
  have h : ((-1 : ℂ) ^ t) * (-1) ^ t = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [rowChar_compl, hg]
  push_cast
  linear_combination (-((-1) ^ S.card * (rowChar S T : ℂ) * g T)) * h

/-- The characters turn a function that is invariant under spin reversal into an even state. -/
theorem neg_one_pow_mul_charMatrix_mulVec {g : Finset (Fin N) → ℂ} (hg : ∀ T, g Tᶜ = g T)
    (S : Finset (Fin N)) :
    (-1) ^ S.card * (charMatrix N *ᵥ g) S = (charMatrix N *ᵥ g) S := by
  rw [neg_one_pow_mul_charMatrix_mulVec_of_compl (t := 0) (by simpa using hg), pow_zero, one_mul]

theorem pairTerm_closing_mulVec_charMatrix [NeZero N] (s : ℕ) (j : Fin N)
    {g : Finset (Fin N) → ℂ} (hg : ∀ T, g Tᶜ = (-1) ^ (s + 1) * g T) :
    pairTerm majorana (rowPairs N) (closingSign s) j *ᵥ (charMatrix N *ᵥ g)
      = charMatrix N *ᵥ fun T => ((rowSpin T j * rowSpin T (j + 1) : ℝ) : ℂ) * g T := by
  have hflip : ∀ S, (charMatrix N *ᵥ g) (bondFlip j S)
      = (charMatrix N *ᵥ fun T => ((rowSpin T j * rowSpin T (j + 1) : ℝ) : ℂ) * g T) S := by
    intro S
    simp only [charMatrix_mulVec_apply, bondFlip, rowChar_flipSite]
    refine sum_congr rfl fun T _ => ?_
    push_cast
    ring
  funext S
  rw [pairTerm_closing_mulVec, ← hflip]
  split_ifs
  · have hcard : (-1 : ℂ) ^ S.card = (-1) ^ (bondFlip j S).card := by
      have h : ∀ (i : Fin N) (A : Finset (Fin N)),
          (-1 : ℂ) ^ (flipSite i A).card = -(-1) ^ A.card := by
        intro i A
        unfold flipSite
        split_ifs with h
        · rw [← card_erase_add_one h, pow_succ]
          ring
        · rw [card_insert_of_notMem h, pow_succ]
          ring
      rw [bondFlip, h, h, neg_neg]
    have h1 : ((-1 : ℂ) ^ (s + 1)) * (-1) ^ (s + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [add_assoc, pow_add, hcard, mul_right_comm,
      neg_one_pow_mul_charMatrix_mulVec_of_compl hg, mul_right_comm, h1, one_mul]
  · rw [one_mul]

theorem pairTerm_row_mulVec_charMatrix [NeZero N] (j : Fin N) {g : Finset (Fin N) → ℂ}
    (hg : ∀ T, g Tᶜ = g T) :
    pairTerm majorana (rowPairs N) bondSign j *ᵥ (charMatrix N *ᵥ g)
      = charMatrix N *ᵥ fun T => ((rowSpin T j * rowSpin T (j + 1) : ℝ) : ℂ) * g T :=
  pairTerm_closing_mulVec_charMatrix 1 j (by simpa using hg)

/-- `e^(θ H₂)` multiplies by the weight of the bonds inside a row. -/
theorem rowExpClosing_mulVec_charMatrix [NeZero N] (s : ℕ) (θ : ℝ) {g : Finset (Fin N) → ℂ}
    (hg : ∀ T, g Tᶜ = (-1) ^ (s + 1) * g T) :
    rowExpClosing N s θ *ᵥ (charMatrix N *ᵥ g)
      = charMatrix N *ᵥ fun T =>
          (Real.exp (θ * ∑ j, rowSpin T j * rowSpin T (j + 1)) : ℂ) * g T := by
  refine pairExp_mulVec isCliffordFamily_majorana (fun x => charMatrix N *ᵥ x)
    (fun x => ∀ T, x Tᶜ = (-1) ^ (s + 1) * x T)
    (fun j T => rowSpin T j * rowSpin T (j + 1)) ?_ θ ?_ ?_ ?_ hg
  · intro j T
    unfold rowSpin
    split_ifs <;> norm_num
  · intro c d x y
    rw [mulVec_add, mulVec_smul, mulVec_smul]
  · intro j x hx T
    simp only [rowSpin_compl, neg_mul_neg, hx T]
    ring
  · exact fun j x hx => pairTerm_closing_mulVec_charMatrix s j hx

/-- `e^(θ H₂)` multiplies by the weight of the bonds inside a row, on the even states. -/
theorem rowExp_mulVec_charMatrix [NeZero N] (θ : ℝ) {g : Finset (Fin N) → ℂ}
    (hg : ∀ T, g Tᶜ = g T) :
    rowExp N θ *ᵥ (charMatrix N *ᵥ g)
      = charMatrix N *ᵥ fun T =>
          (Real.exp (θ * ∑ j, rowSpin T j * rowSpin T (j + 1)) : ℂ) * g T :=
  rowExpClosing_mulVec_charMatrix 1 θ (by simpa using hg)

/-- `e^(θ H₁)` is diagonal. -/
theorem bondExp_mulVec (θ : ℝ) (f : Finset (Fin N) → ℂ) :
    bondExp N θ *ᵥ f = fun S => (Real.exp (θ * ∑ j, rowSpin S j) : ℂ) * f S := by
  refine pairExp_mulVec isCliffordFamily_majorana (fun x => x) (fun _ => True)
    (fun j S => rowSpin S j) ?_ θ (fun _ _ _ _ => rfl) (fun _ _ _ => trivial)
    (fun j x _ => pairTerm_bond_mulVec j x) (g := f) trivial
  intro j S
  unfold rowSpin
  split_ifs <;> norm_num

/-- The prefactor `(2 sinh 2K₁)^(N/2)`. -/
noncomputable def transferScale (N : ℕ) (K₁ : ℝ) : ℝ := √(2 * Real.sinh (2 * K₁)) ^ N

theorem transferScale_pos {K₁ : ℝ} (hK : 0 < K₁) : 0 < transferScale N K₁ := by
  have : 0 < Real.sinh (2 * K₁) := Real.sinh_pos_iff.mpr (by positivity)
  exact pow_pos (Real.sqrt_pos.mpr (by positivity)) _

theorem bondEigenvalue_eq {K₁ : ℝ} (hK : 0 < K₁) (S : Finset (Fin N)) :
    bondEigenvalue K₁ S
      = transferScale N K₁ * Real.exp (dualCoupling K₁ * ∑ j, rowSpin S j) := by
  have h : ∀ j, Real.exp K₁ + rowSpin S j * Real.exp (-K₁)
      = √(2 * Real.sinh (2 * K₁)) * Real.exp (dualCoupling K₁ * rowSpin S j) := by
    intro j
    unfold rowSpin
    split_ifs
    · rw [neg_one_mul, mul_neg_one, ← sub_eq_add_neg, exp_sub_exp_neg_eq_dual hK]
    · rw [one_mul, mul_one, exp_add_exp_neg_eq_dual hK]
  rw [bondEigenvalue, prod_congr rfl fun j _ => h j, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← mul_sum, transferScale]

/-- `(2 sinh 2K₁)^(N/2) e^(K₁* H₁)` is the matrix `V₁` of the bonds between rows. -/
theorem smul_bondExp_mulVec_charMatrix {K₁ : ℝ} (hK : 0 < K₁) (g : Finset (Fin N) → ℂ) :
    (transferScale N K₁ : ℂ) • (bondExp N (dualCoupling K₁) *ᵥ (charMatrix N *ᵥ g))
      = charMatrix N *ᵥ fun T => ∑ U, (bondWeight K₁ T U : ℂ) * g U := by
  funext S
  rw [bondExp_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← bondEigenvalue_eq hK, charMatrix_mulVec_apply, charMatrix_mulVec_apply, mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_bondWeight_mul_rowChar K₁ S U)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h
  have hsymm : ∀ T, bondWeight K₁ T U = bondWeight K₁ U T := fun T => by
    simp only [bondWeight, mul_comm (rowSpin T _)]
  rw [← mul_assoc, ← h, sum_mul]
  refine sum_congr rfl fun T _ => ?_
  rw [hsymm]
  ring

/-- `(2 sinh 2K₁)^(N/2) e^(K₂ H₂ / 2) e^(K₁* H₁) e^(K₂ H₂ / 2)` with the closing sign `(-1)^s`:
the transfer matrix of the even sector for `s = 1` and of the odd one for `s = 0`. -/
noncomputable def fockTransferClosing (N : ℕ) [NeZero N] (s : ℕ) (K₁ K₂ : ℝ) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  (transferScale N K₁ : ℂ)
    • (rowExpClosing N s (K₂ / 2) * bondExp N (dualCoupling K₁) * rowExpClosing N s (K₂ / 2))

/-- The transfer matrix of the even sector,
`(2 sinh 2K₁)^(N/2) e^(K₂ H₂ / 2) e^(K₁* H₁) e^(K₂ H₂ / 2)`. -/
noncomputable def fockTransfer (N : ℕ) [NeZero N] (K₁ K₂ : ℝ) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  fockTransferClosing N 1 K₁ K₂

variable [NeZero N] {K₁ K₂ : ℝ}

/-- **The transfer matrix is quadratic in fermions** on the states of one parity under spin
reversal, with the closing sign that belongs to it. -/
theorem fockTransferClosing_mulVec_charMatrix (s : ℕ) (hK : 0 < K₁) (K₂ : ℝ)
    {g : Finset (Fin N) → ℂ} (hg : ∀ T, g Tᶜ = (-1) ^ (s + 1) * g T) :
    fockTransferClosing N s K₁ K₂ *ᵥ (charMatrix N *ᵥ g)
      = charMatrix N *ᵥ (transferMatrix N K₁ K₂ *ᵥ g) := by
  set h : Finset (Fin N) → ℂ := fun T => (rowWeight K₂ T : ℂ) * g T with hh
  set x : Finset (Fin N) → ℂ := fun T => ∑ U, (bondWeight K₁ T U : ℂ) * h U with hx
  have hhinv : ∀ T, h Tᶜ = (-1) ^ (s + 1) * h T := fun T => by
    simp only [hh, rowWeight_compl, hg T]
    ring
  have hxinv : ∀ T, x Tᶜ = (-1) ^ (s + 1) * x T := fun T => by
    rw [hx, mul_sum]
    refine Fintype.sum_bijective compl compl_bijective _ _ fun U => ?_
    have hb : bondWeight K₁ Tᶜ U = bondWeight K₁ T Uᶜ := by
      simp only [bondWeight, rowSpin_compl, neg_mul, mul_neg]
    have h1 : ((-1 : ℂ) ^ (s + 1)) * (-1) ^ (s + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hb, hhinv U]
    linear_combination (-((bondWeight K₁ T Uᶜ : ℂ) * h U)) * h1
  have h1 : rowExpClosing N s (K₂ / 2) *ᵥ (charMatrix N *ᵥ g) = charMatrix N *ᵥ h := by
    rw [rowExpClosing_mulVec_charMatrix _ _ hg]
    simp only [hh, rowWeight]
  have h3 : rowExpClosing N s (K₂ / 2) *ᵥ (charMatrix N *ᵥ x)
      = charMatrix N *ᵥ fun T => (rowWeight K₂ T : ℂ) * x T := by
    rw [rowExpClosing_mulVec_charMatrix _ _ hxinv]
    simp only [rowWeight]
  have hV : (transferMatrix N K₁ K₂ *ᵥ g) = fun T => (rowWeight K₂ T : ℂ) * x T := by
    funext T
    simp only [mulVec, dotProduct, transferMatrix, of_apply, hx, hh, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    push_cast
    ring
  rw [fockTransferClosing, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1, ← mulVec_smul,
    smul_bondExp_mulVec_charMatrix hK, ← hx, h3, hV]

/-- **The transfer matrix is quadratic in fermions** on the states invariant under spin
reversal. -/
theorem fockTransfer_mulVec_charMatrix (hK : 0 < K₁) (K₂ : ℝ) {g : Finset (Fin N) → ℂ}
    (hg : ∀ T, g Tᶜ = g T) :
    fockTransfer N K₁ K₂ *ᵥ (charMatrix N *ᵥ g)
      = charMatrix N *ᵥ (transferMatrix N K₁ K₂ *ᵥ g) :=
  fockTransferClosing_mulVec_charMatrix 1 hK K₂ (by simpa using hg)

theorem posDef_fockTransferClosing (s : ℕ) (hK : 0 < K₁) (K₂ : ℝ) :
    (fockTransferClosing N s K₁ K₂).PosDef := by
  set A := rowExpClosing N s (K₂ / 2) * bondExp N (dualCoupling K₁ / 2) with hA
  have hAu : IsUnit A :=
    (isUnit_pairExp isCliffordFamily_majorana (closingSign_mul_self s) _).mul
      (isUnit_pairExp isCliffordFamily_majorana (fun _ => mul_one 1) _)
  have hB : bondExp N (dualCoupling K₁ / 2) * bondExp N (dualCoupling K₁ / 2)
      = bondExp N (dualCoupling K₁) := by
    rw [bondExp, bondExp, pairExp_mul_pairExp isCliffordFamily_majorana (fun _ => mul_one 1),
      add_halves]
  have hfac : rowExpClosing N s (K₂ / 2) * bondExp N (dualCoupling K₁)
      * rowExpClosing N s (K₂ / 2) = A * Aᴴ := by
    have h1 : (rowExpClosing N s (K₂ / 2))ᴴ = rowExpClosing N s (K₂ / 2) :=
      isHermitian_pairExp isCliffordFamily_majorana _
    have h2 : (bondExp N (dualCoupling K₁ / 2))ᴴ = bondExp N (dualCoupling K₁ / 2) :=
      isHermitian_pairExp isCliffordFamily_majorana _
    rw [hA, conjTranspose_mul, h1, h2, ← hB]
    simp only [Matrix.mul_assoc]
  have hc : (0 : ℂ) < (transferScale N K₁ : ℂ) := Complex.zero_lt_real.mpr (transferScale_pos hK)
  rw [fockTransferClosing, hfac]
  have h := PosDef.one.mul_mul_conjTranspose_same (B := A) (vecMul_injective_iff_isUnit.mpr hAu)
  rw [Matrix.mul_one] at h
  exact h.smul hc

theorem posDef_fockTransfer (hK : 0 < K₁) (K₂ : ℝ) : (fockTransfer N K₁ K₂).PosDef :=
  posDef_fockTransferClosing 1 hK K₂

theorem det_fockTransferClosing (s : ℕ) (K₁ K₂ : ℝ) :
    (fockTransferClosing N s K₁ K₂).det
      = (transferScale N K₁ : ℂ) ^ Fintype.card (Finset (Fin N)) := by
  rw [fockTransferClosing, det_smul, det_mul, det_mul, rowExpClosing, bondExp,
    det_pairExp isCliffordFamily_majorana (closingSign_mul_self s),
    det_pairExp isCliffordFamily_majorana (fun _ => mul_one 1), mul_one, mul_one, mul_one]

theorem det_fockTransfer (K₁ K₂ : ℝ) :
    (fockTransfer N K₁ K₂).det
      = (transferScale N K₁ : ℂ) ^ Fintype.card (Finset (Fin N)) :=
  det_fockTransferClosing 1 K₁ K₂

theorem commute_parity_fockTransferClosing (s : ℕ) (K₁ K₂ : ℝ) :
    Commute (parity N) (fockTransferClosing N s K₁ K₂) := by
  have h : ∀ x y : Fin N ⊕ Fin N, Commute (parity N) (majorana x * majorana y) := by
    intro x y
    have h' : ∀ z : Fin N ⊕ Fin N, parity N * majorana z = -(majorana z * parity N) :=
      fun z => by rw [majorana_mul_parity, neg_neg]
    rw [commute_iff_eq, ← Matrix.mul_assoc, h', Matrix.neg_mul, Matrix.mul_assoc, h',
      Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have h1 : ∀ θ, Commute (parity N) (rowExpClosing N s θ) := fun θ =>
    commute_pairExp _ θ fun j => (h _ _).smul_right _
  have h2 : ∀ θ, Commute (parity N) (bondExp N θ) := fun θ =>
    commute_pairExp _ θ fun j => (h _ _).smul_right _
  exact (((h1 _).mul_right (h2 _)).mul_right (h1 _)).smul_right _

theorem commute_parity_fockTransfer (K₁ K₂ : ℝ) :
    Commute (parity N) (fockTransfer N K₁ K₂) :=
  commute_parity_fockTransferClosing 1 K₁ K₂

/-- The linear map `R` with `W γ(v) = γ(R v) W`, with the closing sign `(-1)^s`. -/
noncomputable def fockRotateClosing (N : ℕ) [NeZero N] (s : ℕ) (K₁ K₂ : ℝ) :
    (Fin N ⊕ Fin N → ℂ) →ₗ[ℂ] (Fin N ⊕ Fin N → ℂ) :=
  pairRotate (rowPairs N) (closingSign s) (K₂ / 2) ∘ₗ
    pairRotate (Equiv.sumComm (Fin N) (Fin N)) (fun _ => 1) (dualCoupling K₁) ∘ₗ
      pairRotate (rowPairs N) (closingSign s) (K₂ / 2)

/-- The linear map `R` of the even sector. -/
noncomputable def fockRotate (N : ℕ) [NeZero N] (K₁ K₂ : ℝ) :
    (Fin N ⊕ Fin N → ℂ) →ₗ[ℂ] (Fin N ⊕ Fin N → ℂ) :=
  fockRotateClosing N 1 K₁ K₂

theorem fockTransferClosing_mul_majoranaLin (s : ℕ) (K₁ K₂ : ℝ) (v : Fin N ⊕ Fin N → ℂ) :
    fockTransferClosing N s K₁ K₂ * majoranaLin majorana v
      = majoranaLin majorana (fockRotateClosing N s K₁ K₂ v) * fockTransferClosing N s K₁ K₂ := by
  have h1 : ∀ θ w, rowExpClosing N s θ * majoranaLin majorana w
      = majoranaLin majorana (pairRotate (rowPairs N) (closingSign s) θ w)
        * rowExpClosing N s θ := fun θ w =>
    pairExp_mul_majoranaLin isCliffordFamily_majorana (closingSign_mul_self s) θ w
  have h2 : ∀ θ w, bondExp N θ * majoranaLin majorana w
      = majoranaLin majorana
          (pairRotate (Equiv.sumComm (Fin N) (Fin N)) (fun _ => 1) θ w) * bondExp N θ :=
    fun θ w => pairExp_mul_majoranaLin isCliffordFamily_majorana (fun _ => mul_one 1) θ w
  have h3 : rowExpClosing N s (K₂ / 2) * bondExp N (dualCoupling K₁) * rowExpClosing N s (K₂ / 2)
        * majoranaLin majorana v
      = majoranaLin majorana (fockRotateClosing N s K₁ K₂ v)
        * (rowExpClosing N s (K₂ / 2) * bondExp N (dualCoupling K₁)
          * rowExpClosing N s (K₂ / 2)) := by
    simp only [fockRotateClosing, LinearMap.comp_apply]
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, Matrix.mul_assoc (rowExpClosing N s (K₂ / 2)),
      h2, ← Matrix.mul_assoc (rowExpClosing N s (K₂ / 2)), h1]
    simp only [Matrix.mul_assoc]
  rw [fockTransferClosing, Matrix.smul_mul, h3, Matrix.mul_smul]

theorem fockTransfer_mul_majoranaLin (K₁ K₂ : ℝ) (v : Fin N ⊕ Fin N → ℂ) :
    fockTransfer N K₁ K₂ * majoranaLin majorana v
      = majoranaLin majorana (fockRotate N K₁ K₂ v) * fockTransfer N K₁ K₂ :=
  fockTransferClosing_mul_majoranaLin 1 K₁ K₂ v

end PhysicsMath.StatisticalMechanics.IsingModel
