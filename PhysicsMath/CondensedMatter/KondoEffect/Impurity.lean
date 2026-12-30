module

public import PhysicsMath.CondensedMatter.KondoEffect.Exchange

/-!
# The Hamiltonian of a spin that is coupled to a chain, and the signs of its matrix elements

The impurity is the site `0`, which holds exactly one electron and takes no part in the hopping.
The sites `1, …, N + 1` are an open chain, and the impurity spin is coupled to the spin of the
electrons at the first site, `H = H_chain + J S_0 · S_1`, where `H_chain` is as in
`HubbardModel/OpenChain/LiebMattis.lean`: hopping between neighbours and any potential that depends
on the occupations only. After a change of signs of the basis states no off-diagonal element of
`H` is positive, for `J > 0` with the signs of the chain alone, and for `J < 0` with a further sign
for the impurity pointing down.

## Physical assumptions
Those of `HubbardModel/Basic.lean`. The Hamiltonian is an input that describes the system (one
orbital for the impurity, which is always singly occupied, and its exchange with one orbital of
the band).

## Main definitions
- `kondoHamiltonian t v J`, `HasImpurity`
- `kondoSign η J S`

## Main results
- `kondoSign_offDiag_nonpos`
- `kondoHamiltonian_apply_ne_zero`: what the Hamiltonian conserves

## References
- D. C. Mattis, *Symmetry of Ground State in a Dilute Magnetic Metal Alloy*, Phys. Rev. Lett. 19,
  1478 (1967)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.KondoEffect

open PhysicsMath.CondensedMatter.HubbardModel PhysicsMath.Mathematics

variable {N a b n m : ℕ} {t : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ} {v : ModeSet (N + 2) → ℝ}
  {J : ℝ} {η : Fin (N + 2) → ℝ}

/-- The chain with the impurity spin `S_0` coupled to the spin at the first site of the chain. -/
noncomputable def kondoHamiltonian (t : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)
    (v : ModeSet (N + 2) → ℝ) (J : ℝ) : HubbardOp (N + 2) :=
  chainHamiltonian t v + (J : ℂ) • exchange 0 1

/-- The impurity holds exactly one electron. -/
def HasImpurity (occ : Fin (N + 2) → ℕ) : Prop := occ 0 = 1

theorem zero_ne_one_site : (0 : Fin (N + 2)) ≠ 1 := zero_ne_one

theorem isHermitian_kondoHamiltonian (ht : t.IsSymm) (v : ModeSet (N + 2) → ℝ) (J : ℝ) :
    (kondoHamiltonian t v J).IsHermitian :=
  (isHermitian_chainHamiltonian ht v).add
    ((isHermitian_exchange zero_ne_one_site).smul (Complex.conj_ofReal J))

theorem commute_kondoHamiltonian_electronSpin
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i))
    (t : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) (J : ℝ) (i : Fin 3) :
    Commute (kondoHamiltonian t v J) (electronSpin i) :=
  (commute_chainHamiltonian_electronSpin hv t i).add_left
    ((commute_exchange_electronSpin 0 1 i).smul_left _)

/-! ### The matrix elements -/

private theorem siteSpin_two_apply_of_ne (x : Fin (N + 2)) {S T : ModeSet (N + 2)} (h : S ≠ T) :
    siteSpin x 2 S T = 0 := by
  have e : (2⁻¹ : ℂ) • pauliSigma 2
      = (2⁻¹ : ℂ) • Matrix.single 0 0 1 + (-2⁻¹ : ℂ) • Matrix.single 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma]
  rw [siteSpin, e, siteBilinear_add, siteBilinear_smul, siteBilinear_smul, siteBilinear_single,
    siteBilinear_single, ← density, ← density, density_eq_diagonal, density_eq_diagonal,
    Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, diagonal_apply_ne _ h,
    diagonal_apply_ne _ h, smul_zero, smul_zero, add_zero]

private theorem siteSpin_mul_apply_of_ne {S T : ModeSet (N + 2)} (h : S ≠ T) :
    (siteSpin 0 2 * siteSpin 1 2 : HubbardOp (N + 2)) S T = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun U _ => ?_
  rcases eq_or_ne S U with rfl | hU
  · rw [siteSpin_two_apply_of_ne 1 h, mul_zero]
  · rw [siteSpin_two_apply_of_ne 0 hU, zero_mul]

theorem kondoHamiltonian_apply_of_ne {S T : ModeSet (N + 2)} (h : S ≠ T) :
    kondoHamiltonian t v J S T
      = kinetic t S T + (J : ℂ) * (2⁻¹ * (flip 0 1 S T + flip 1 0 S T)) := by
  rw [kondoHamiltonian, Matrix.add_apply, chainHamiltonian_apply_of_ne v h, Matrix.smul_apply,
    exchange_eq_flip zero_ne_one_site, Matrix.add_apply, siteSpin_mul_apply_of_ne h, add_zero,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, smul_eq_mul]

/-! ### The exchange of the two spins -/

private theorem mode_eq_iff {x y : Fin (N + 2)} {σ τ : Fin 2} :
    mode (x, σ) = mode (y, τ) ↔ x = y ∧ σ = τ :=
  finProdFinEquiv.injective.eq_iff.trans Prod.mk_inj

theorem spinSet_flipSet (x y : Fin (N + 2)) (T : ModeSet (N + 2)) :
    spinSet (flipSet x y T) 0 = insert x ((spinSet T 0).erase y) ∧
      spinSet (flipSet x y T) 1 = (insert y (spinSet T 1)).erase x := by
  constructor <;> ext z <;> simp [flipSet]

private theorem CanFlip.spin {x y : Fin (N + 2)} {T : ModeSet (N + 2)} (h : CanFlip x y T) :
    y ∈ spinSet T 0 ∧ y ∉ spinSet T 1 ∧ x ∈ spinSet T 1 ∧ x ∉ spinSet T 0 := by
  unfold CanFlip at h
  simpa only [mem_spinSet] using h

theorem CanFlip.reverse {x y : Fin (N + 2)} (hxy : x ≠ y) {T : ModeSet (N + 2)}
    (h : CanFlip x y T) : CanFlip y x (flipSet x y T) ∧ flipSet y x (flipSet x y T) = T := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor
  · simp [CanFlip, flipSet, hxy, hxy.symm, h2, h4]
  · ext j
    obtain ⟨⟨z, σ⟩, rfl⟩ := finProdFinEquiv.surjective j
    rcases eq_or_ne z x with rfl | hx
    · fin_cases σ <;> simp [flipSet, hxy, h3, h4]
    rcases eq_or_ne z y with rfl | hy
    · fin_cases σ <;> simp [flipSet, hx, h1, h2]
    fin_cases σ <;> simp [flipSet, hx, hy]

/-- An exchange keeps the numbers of electrons of each spin and at each site. -/
theorem CanFlip.conserves {x y : Fin (N + 2)} (hxy : x ≠ y) {T : ModeSet (N + 2)}
    (h : CanFlip x y T) :
    (spinSet (flipSet x y T) 0).card = (spinSet T 0).card
      ∧ (spinSet (flipSet x y T) 1).card = (spinSet T 1).card
      ∧ siteOccupation (flipSet x y T) = siteOccupation T := by
  obtain ⟨h1, h2, h3, h4⟩ := h.spin
  obtain ⟨e0, e1⟩ := spinSet_flipSet x y T
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, card_insert_of_notMem fun h' => h4 (mem_of_mem_erase h'), card_erase_add_one h1]
  · rw [e1, card_erase_of_mem (mem_insert_of_mem h3), card_insert_of_notMem h2,
      Nat.add_sub_cancel]
  · funext z
    simp only [siteOccupation, ← mem_spinSet, e0, e1]
    rcases eq_or_ne z x with rfl | hx
    · simp [h3, h4]
    rcases eq_or_ne z y with rfl | hy
    · simp [h1, h2, hx]
    simp [hx, hy]

/-! ### The signs -/

private theorem chainSign_eq (η : Fin (N + 2) → ℝ) (S : ModeSet (N + 2)) :
    chainSign η S = (exchangeSign (spinSet S 0) (spinSet S 1)).re
      * ((∏ x ∈ spinSet S 0, η x) * ∏ x ∈ spinSet S 1, η x) := by
  have h := sum_modeSet (M := Additive ℝ) S
    fun j => Additive.ofMul (η (finProdFinEquiv.symm j).1)
  simp only [← ofMul_prod] at h
  have h' := Additive.ofMul.injective h
  simp only [mode, Equiv.symm_apply_apply, Fin.prod_univ_two] at h'
  rw [chainSign, h']

/-- The exchange of the spins of the sites `0` and `1` reverses the sign of a basis state. -/
theorem chainSign_flipSet (hη : ∀ x, η x * η x = 1) {T : ModeSet (N + 2)} (h : CanFlip 0 1 T) :
    chainSign η (flipSet 0 1 T) * chainSign η T = -1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.spin
  obtain ⟨e0, e1⟩ := spinSet_flipSet 0 1 T
  set A := (spinSet T 0).erase 1 with hA
  set B := (spinSet T 1).erase 0 with hB
  have hα : spinSet T 0 = insert 1 A := (insert_erase h1).symm
  have hβ : spinSet T 1 = insert 0 B := (insert_erase h3).symm
  have hA0 : (0 : Fin (N + 2)) ∉ A := fun h => h4 (mem_of_mem_erase h)
  have hA1 : (1 : Fin (N + 2)) ∉ A := notMem_erase _ _
  have hB0 : (0 : Fin (N + 2)) ∉ B := notMem_erase _ _
  have hB1 : (1 : Fin (N + 2)) ∉ B := fun h => h2 (mem_of_mem_erase h)
  have hβ' : spinSet (flipSet 0 1 T) 1 = insert 1 B := by
    rw [e1, erase_insert_of_ne zero_ne_one_site.symm]
  have hsq : (exchangeSign (insert 1 A) (insert 0 B)).re
      * (exchangeSign (insert 1 A) (insert 0 B)).re = 1 := by
    have h := exchangeSign_mul_self (insert 1 A) (insert 0 B)
    rw [← ofReal_re_exchangeSign] at h
    exact_mod_cast h
  have hp : ∀ s : Finset (Fin (N + 2)), (∏ x ∈ s, η x) * ∏ x ∈ s, η x = 1 := fun s => by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun x _ => hη x
  rw [chainSign_eq, chainSign_eq, e0, hβ', hα, hβ, exchangeSign_swap_first hA0 hA1 hB0 hB1,
    Complex.neg_re, prod_insert hA0, prod_insert hB1, prod_insert hA1, prod_insert hB0]
  set e := (exchangeSign (insert 1 A) (insert 0 B)).re
  set p := ∏ x ∈ A, η x
  set q := ∏ x ∈ B, η x
  have hp2 : p * p = 1 := hp A
  have hq2 : q * q = 1 := hp B
  linear_combination (-(η 0 * η 0 * η 1 * η 1 * p * p * q * q)) * hsq
    - (η 1 * η 1 * p * p * q * q) * hη 0 - (p * p * q * q) * hη 1 - (q * q) * hp2 - hq2

/-- The sign of the basis state `S`: that of the chain, and for a ferromagnetic coupling a further
sign for the impurity pointing down. -/
noncomputable def kondoSign (η : Fin (N + 2) → ℝ) (J : ℝ) (S : ModeSet (N + 2)) : ℝ :=
  chainSign η S * if J < 0 ∧ mode (0, 1) ∈ S then -1 else 1

theorem kondoSign_mul_self (hη : ∀ x, η x * η x = 1) (J : ℝ) (S : ModeSet (N + 2)) :
    kondoSign η J S * kondoSign η J S = 1 := by
  rw [kondoSign, mul_mul_mul_comm, chainSign_mul_self hη, one_mul]
  split_ifs <;> norm_num

/-- A hop on the chain does not move the impurity. -/
theorem impurity_of_hop {S T : ModeSet (N + 2)} (h : HopStep 1 S T) (σ : Fin 2) :
    mode (0, σ) ∈ S ↔ mode (0, σ) ∈ T := by
  rw [← mem_spinSet, ← mem_spinSet]
  exact (h.spinSet σ).2 0 Nat.one_pos

theorem flip_cases {S T : ModeSet (N + 2)} (h : flip 0 1 S T + flip 1 0 S T ≠ 0) :
    (CanFlip 0 1 T ∧ S = flipSet 0 1 T) ∨ (CanFlip 1 0 T ∧ S = flipSet 1 0 T) := by
  rw [flip_apply zero_ne_one_site, flip_apply zero_ne_one_site.symm] at h
  by_contra hc
  rw [not_or] at hc
  rw [ite_eq_right hc.1, ite_eq_right hc.2, add_zero] at h
  exact h rfl

theorem kondoSign_flip (hη : ∀ x, η x * η x = 1) {S T : ModeSet (N + 2)}
    (h : (CanFlip 0 1 T ∧ S = flipSet 0 1 T) ∨ (CanFlip 1 0 T ∧ S = flipSet 1 0 T)) :
    kondoSign η J S * kondoSign η J T = -(if J < 0 then -1 else 1) := by
  have key : ∀ T : ModeSet (N + 2), CanFlip 0 1 T →
      kondoSign η J (flipSet 0 1 T) * kondoSign η J T = -(if J < 0 then -1 else 1) := by
    intro T hT
    have hd : mode (0, 1) ∉ flipSet 0 1 T := by simp [flipSet]
    rw [kondoSign, kondoSign, mul_mul_mul_comm, chainSign_flipSet hη hT,
      ite_eq_right (fun h' => hd h'.2), one_mul, neg_one_mul]
    simp [hT.2.2.1]
  rcases h with ⟨hT, rfl⟩ | ⟨hT, rfl⟩
  · exact key T hT
  · obtain ⟨h1, h2⟩ := hT.reverse zero_ne_one_site.symm
    have := key _ h1
    rw [h2, mul_comm] at this
    exact this

/-- **After the change of signs no off-diagonal element is positive.** -/
theorem kondoSign_offDiag_nonpos (ht : IsOpenChain t 1) (hη : ∀ x, η x * η x = 1)
    (hpos : ∀ x y, IsChainBond 1 x y → 0 < t x y * (η x * η y)) {S T : ModeSet (N + 2)}
    (hST : S ≠ T) :
    (kondoSign η J S : ℂ) * kondoHamiltonian t v J S T * kondoSign η J T ≤ 0 := by
  rw [kondoHamiltonian_apply_of_ne hST, mul_add, add_mul]
  refine add_nonpos ?_ ?_
  · by_cases h : kinetic t S T = 0
    · rw [h, mul_zero, zero_mul]
    have hstep := hopStep_of_kinetic_ne_zero ht hST h
    have hκ : (if J < 0 ∧ mode (0, 1) ∈ S then (-1 : ℝ) else 1)
        = if J < 0 ∧ mode (0, 1) ∈ T then -1 else 1 := by
      simp only [impurity_of_hop hstep]
    have hκ2 : (if J < 0 ∧ mode (0, 1) ∈ T then (-1 : ℝ) else 1)
        * (if J < 0 ∧ mode (0, 1) ∈ T then -1 else 1) = 1 := by split_ifs <;> norm_num
    have hκ2' := congrArg (fun r : ℝ => (r : ℂ)) hκ2
    push_cast at hκ2'
    refine le_of_eq_of_le ?_ (chainSign_kinetic_nonpos ht hη hpos hST)
    rw [kondoSign, kondoSign, hκ]
    push_cast
    linear_combination ((chainSign η S : ℂ) * kinetic t S T * chainSign η T) * hκ2'
  · by_cases h : flip 0 1 S T + flip 1 0 S T = 0
    · rw [h, mul_zero, mul_zero, mul_zero, zero_mul]
    have hc := flip_cases h
    have hsum : flip 0 1 S T + flip 1 0 S T = 1 := by
      rw [flip_apply zero_ne_one_site, flip_apply zero_ne_one_site.symm]
      have hexcl : ¬((CanFlip 0 1 T ∧ S = flipSet 0 1 T)
          ∧ (CanFlip 1 0 T ∧ S = flipSet 1 0 T)) := fun h' => h'.1.1.2.2.2 h'.2.1.1
      rcases hc with h' | h'
      · rw [ite_eq_left h', ite_eq_right fun h'' => hexcl ⟨h', h''⟩, add_zero]
      · rw [ite_eq_left h', ite_eq_right fun h'' => hexcl ⟨h'', h'⟩, zero_add]
    have hs := kondoSign_flip (J := J) hη hc
    have e : (kondoSign η J S : ℂ) * ((J : ℂ) * (2⁻¹ * (flip 0 1 S T + flip 1 0 S T)))
        * kondoSign η J T = (((-(2⁻¹ * |J|)) : ℝ) : ℂ) := by
      have hJ : J * (if J < 0 then -1 else 1) = |J| := by
        split_ifs with h
        · rw [abs_of_neg h, mul_neg_one]
        · rw [abs_of_nonneg (not_lt.1 h), mul_one]
      have h1 : kondoSign η J S * (J * 2⁻¹) * kondoSign η J T = -(2⁻¹ * |J|) := by
        linear_combination (J * 2⁻¹) * hs - 2⁻¹ * hJ
      rw [hsum, mul_one, ← h1]
      push_cast
      ring
    rw [e, ← Complex.ofReal_zero, Complex.real_le_real, neg_nonpos]
    positivity

/-- The Hamiltonian conserves the numbers of electrons of each spin and the occupation of the
impurity. -/
theorem kondoHamiltonian_apply_ne_zero (ht : IsOpenChain t 1) {S T : ModeSet (N + 2)}
    (h : kondoHamiltonian t v J S T ≠ 0) :
    (spinSet S 0).card = (spinSet T 0).card ∧ (spinSet S 1).card = (spinSet T 1).card
      ∧ siteOccupation S 0 = siteOccupation T 0 := by
  rcases eq_or_ne S T with rfl | hST
  · exact ⟨rfl, rfl, rfl⟩
  rw [kondoHamiltonian_apply_of_ne hST] at h
  by_cases hk : kinetic t S T = 0
  swap
  · have hstep := hopStep_of_kinetic_ne_zero ht hST hk
    exact ⟨(hstep.spinSet 0).1, (hstep.spinSet 1).1,
      by simp only [siteOccupation, impurity_of_hop hstep]⟩
  have hf : flip 0 1 S T + flip 1 0 S T ≠ 0 := fun h0 => h (by
    rw [hk, h0, mul_zero, mul_zero, add_zero])
  rcases flip_cases hf with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · have h := hc.conserves zero_ne_one_site
    exact ⟨h.1, h.2.1, congrFun h.2.2 0⟩
  · have h := hc.conserves zero_ne_one_site.symm
    exact ⟨h.1, h.2.1, congrFun h.2.2 0⟩

end PhysicsMath.CondensedMatter.KondoEffect
