module

public import PhysicsMath.CondensedMatter.HubbardModel.OpenChain.LiebMattis

/-!
# Anderson's impurity with one orbital: antiferromagnetic exchange from hybridization

An impurity orbital with the energy `ε < 0` and the repulsion `U > -ε` between its two electrons
exchanges electrons, with the amplitude `V`, with one orbital at the energy `0`. It is an open
chain of two sites, so by Lieb and Mattis the ground state of the two electrons is a singlet.

* The triplet has the energy `ε`: one electron on each site, and no hop is possible.
* The lowest singlet has the energy `ε - δ` with `δ = 2V² (1/(U + ε + δ) + 1/(δ - ε))`, below the
  triplet for every `V ≠ 0`.
* `δ / V² → 2 (1/(-ε) + 1/(U + ε))` as `V → 0`: at weak hybridization the impurity, which holds one
  electron, has an **antiferromagnetic exchange** with the band (Schrieffer and Wolff).

## Physical assumptions
Those of `HubbardModel/Basic.lean`. The Hamiltonian is an input that describes the system; the
band is replaced by a single orbital.

## Main definitions
- `andersonHamiltonian ε U V`, `andersonShift ε U V`

## Main results
- `anderson_triplet`, `anderson_singlet`
- `tendsto_andersonShift_div_sq`

## References
- P. W. Anderson, *Localized Magnetic States in Metals*, Phys. Rev. 124, 41 (1961)
- J. R. Schrieffer, P. A. Wolff, *Relation between the Anderson and Kondo Hamiltonians*, Phys.
  Rev. 149, 491 (1966)
-/

@[expose] public section

open Matrix Finset Filter
open scoped Topology ComplexOrder

namespace PhysicsMath.CondensedMatter.KondoEffect

open PhysicsMath.CondensedMatter.HubbardModel PhysicsMath.Mathematics

variable {ε U V : ℝ}

/-- The hybridization as the hopping between the two sites. -/
def andersonHopping (V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun x y => if x = y then 0 else V

/-- The energy of the impurity, the site `0`, in a basis state. -/
def andersonPotential (ε U : ℝ) (S : ModeSet 2) : ℝ :=
  ε * ((if mode (0, 0) ∈ S then 1 else 0) + if mode (0, 1) ∈ S then 1 else 0)
    + U * ((if mode (0, 0) ∈ S then 1 else 0) * if mode (0, 1) ∈ S then 1 else 0)

/-- **Anderson's Hamiltonian** with one orbital for the band. -/
noncomputable def andersonHamiltonian (ε U V : ℝ) : HubbardOp 2 :=
  chainHamiltonian (andersonHopping V) (andersonPotential ε U)

private theorem isOpenChain_anderson (hV : V ≠ 0) : IsOpenChain (andersonHopping V) 0 where
  symm := IsSymm.ext fun x y => by simp [andersonHopping, eq_comm]
  neighbour x y _ h := by
    have hxy : x ≠ y := fun e => by rw [e] at h; omega
    simpa [andersonHopping, hxy] using hV
  zero x y hxy h := absurd ⟨Nat.zero_le _, Nat.zero_le _, by omega⟩ h

private theorem commute_andersonPotential (i : Fin 3) :
    Commute (diagonal fun S => (andersonPotential ε U S : ℂ)) (electronSpin i) := by
  have h : (diagonal fun S => (andersonPotential ε U S : ℂ))
      = (ε : ℂ) • siteDensity (0 : Fin 2)
        + (U : ℂ) • (density ((0 : Fin 2), 0) * density (0, 1)) := by
    rw [siteDensity, density_eq_diagonal, density_eq_diagonal, diagonal_mul_diagonal,
      diagonal_add, ← diagonal_smul, ← diagonal_smul, diagonal_add]
    congr 1
    funext S
    simp only [andersonPotential]
    by_cases h0 : mode (0, 0) ∈ S <;> by_cases h1 : mode (0, 1) ∈ S <;> simp [h0, h1]
  rw [h, density_mul_density_eq, electronSpin]
  have h0 := commute_siteDensity_spinBilinear (0 : Fin 2) ((2⁻¹ : ℂ) • pauliSigma i)
  exact (h0.smul_left _).add_left ((((h0.mul_left h0).sub_left h0).smul_left _).smul_left _)

/-! ### The matrix elements -/

/-- The basis state with the up electrons on the sites `α` and the down electrons on `β`. -/
private def ket (α β : Finset (Fin 2)) : ModeSet 2 → ℂ := occupationKet (pairSet α β)

private theorem kinetic_anderson (V : ℝ) :
    kinetic (andersonHopping V) = -(V : ℂ) • ∑ σ : Fin 2,
      ((electron (0, σ))ᴴ * electron (1, σ) + (electron (1, σ))ᴴ * electron (0, σ)) := by
  rw [kinetic_eq_sum]
  simp only [andersonHopping, Fin.sum_univ_two, of_apply, ite_true, zero_ne_one,
    one_ne_zero, ite_false, Complex.ofReal_zero, zero_smul]
  module

private theorem bond01 : IsChainBond (N := 2) 0 0 1 := ⟨le_rfl, Nat.zero_le _, Or.inl rfl⟩

private theorem hop {x y : Fin 2} (h : IsChainBond 0 x y) (σ : Fin 2) (α β α' β' : Finset (Fin 2))
    (hc : mode (y, σ) ∈ pairSet α β ∧ mode (x, σ) ∉ pairSet α β)
    (hs : hopSet x y σ (pairSet α β) = pairSet α' β') :
    ((electron (x, σ))ᴴ * electron (y, σ)) *ᵥ ket α β
      = (exchangeSign α β * exchangeSign α' β') • ket α' β' := by
  rw [ket, hop_mulVec_occupationKet_of_isChainBond h, ite_eq_left hc, hs, spinSet_pairSet_zero,
    spinSet_pairSet_one, spinSet_pairSet_zero, spinSet_pairSet_one, ket]

private theorem no_hop {x y : Fin 2} (h : IsChainBond 0 x y) (σ : Fin 2) (α β : Finset (Fin 2))
    (hc : ¬(mode (y, σ) ∈ pairSet α β ∧ mode (x, σ) ∉ pairSet α β)) :
    ((electron (x, σ))ᴴ * electron (y, σ)) *ᵥ ket α β = 0 := by
  rw [ket, hop_mulVec_occupationKet_of_isChainBond h, ite_eq_right hc]

private theorem potential_ket (α β : Finset (Fin 2)) :
    (diagonal fun S => (andersonPotential ε U S : ℂ)) *ᵥ ket α β
      = (andersonPotential ε U (pairSet α β) : ℂ) • ket α β := by
  rw [ket, occupationKet, diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]

private theorem potential_pairSet (α β : Finset (Fin 2)) :
    andersonPotential ε U (pairSet α β)
      = ε * ((if (0 : Fin 2) ∈ α then 1 else 0) + if (0 : Fin 2) ∈ β then 1 else 0)
        + U * ((if (0 : Fin 2) ∈ α then 1 else 0) * if (0 : Fin 2) ∈ β then 1 else 0) := by
  simp only [andersonPotential, mode_mem_pairSet, ite_true, one_ne_zero, ite_false]

private theorem andersonHamiltonian_ket (α β : Finset (Fin 2)) :
    andersonHamiltonian ε U V *ᵥ ket α β
      = -(V : ℂ) • ∑ σ : Fin 2, (((electron (0, σ))ᴴ * electron (1, σ)) *ᵥ ket α β
          + ((electron (1, σ))ᴴ * electron (0, σ)) *ᵥ ket α β)
        + (andersonPotential ε U (pairSet α β) : ℂ) • ket α β := by
  rw [andersonHamiltonian, chainHamiltonian, add_mulVec, kinetic_anderson, smul_mulVec,
    sum_mulVec, potential_ket]
  simp only [add_mulVec]

private theorem H_up_down :
    andersonHamiltonian ε U V *ᵥ ket {0} {1}
      = -(V : ℂ) • (ket {0} {0} + ket {1} {1}) + (ε : ℂ) • ket {0} {1} := by
  rw [andersonHamiltonian_ket, Fin.sum_univ_two, no_hop bond01 0 _ _ (by decide),
    hop bond01.symm 0 _ _ {1} {1} (by decide) (by decide),
    hop bond01 1 _ _ {0} {0} (by decide) (by decide), no_hop bond01.symm 1 _ _ (by decide),
    potential_pairSet]
  simp [exchangeSign, filter_singleton, add_comm]

private theorem H_down_up :
    andersonHamiltonian ε U V *ᵥ ket {1} {0}
      = (V : ℂ) • (ket {0} {0} + ket {1} {1}) + (ε : ℂ) • ket {1} {0} := by
  rw [andersonHamiltonian_ket, Fin.sum_univ_two, hop bond01 0 _ _ {0} {0} (by decide) (by decide),
    no_hop bond01.symm 0 _ _ (by decide), no_hop bond01 1 _ _ (by decide),
    hop bond01.symm 1 _ _ {1} {1} (by decide) (by decide), potential_pairSet]
  simp [exchangeSign, filter_singleton]

private theorem H_double :
    andersonHamiltonian ε U V *ᵥ ket {0} {0}
      = -(V : ℂ) • (ket {0} {1} - ket {1} {0}) + ((2 * ε + U : ℝ) : ℂ) • ket {0} {0} := by
  rw [andersonHamiltonian_ket, Fin.sum_univ_two, no_hop bond01 0 _ _ (by decide),
    hop bond01.symm 0 _ _ {1} {0} (by decide) (by decide), no_hop bond01 1 _ _ (by decide),
    hop bond01.symm 1 _ _ {0} {1} (by decide) (by decide), potential_pairSet]
  simp [exchangeSign, filter_singleton, two_mul, mul_add]
  module

private theorem H_empty :
    andersonHamiltonian ε U V *ᵥ ket {1} {1} = -(V : ℂ) • (ket {0} {1} - ket {1} {0}) := by
  rw [andersonHamiltonian_ket, Fin.sum_univ_two, hop bond01 0 _ _ {0} {1} (by decide) (by decide),
    no_hop bond01.symm 0 _ _ (by decide), hop bond01 1 _ _ {1} {0} (by decide) (by decide),
    no_hop bond01.symm 1 _ _ (by decide), potential_pairSet]
  simp [exchangeSign, filter_singleton]
  module

/-! ### The triplet -/

/-- **The triplet has the energy `ε`**: the state with an up electron on each site. -/
theorem anderson_triplet (ε U V : ℝ) :
    ∃ ψ : ModeSet 2 → ℂ, ψ ≠ 0 ∧ IsSupported (SpinShell (fun _ => True) 2) ψ
      ∧ andersonHamiltonian ε U V *ᵥ ψ = (ε : ℂ) • ψ ∧ electronSpinSq 2 *ᵥ ψ = (2 : ℂ) • ψ := by
  refine ⟨ket univ ∅, fun h => ?_, fun S hS => ?_, ?_, ?_⟩
  · have := congrFun h (pairSet univ ∅)
    rw [ket, occupationKet, Pi.single_eq_same] at this
    exact one_ne_zero this
  · rw [ket, occupationKet, Pi.single_eq_of_ne]
    rintro rfl
    exact hS ⟨by decide, trivial⟩
  · rw [andersonHamiltonian_ket, Fin.sum_univ_two, no_hop bond01 0 _ _ (by decide),
      no_hop bond01.symm 0 _ _ (by decide), no_hop bond01 1 _ _ (by decide),
      no_hop bond01.symm 1 _ _ (by decide), potential_pairSet]
    simp
  · have h := electronSpinSq_mulVec_nested (S := pairSet (univ : Finset (Fin 2)) ∅)
      (by rw [spinSet_pairSet_zero, spinSet_pairSet_one]; exact Or.inl (empty_subset _)) rfl
    rw [ket, h, spinSet_pairSet_zero, spinSet_pairSet_one]
    congr 1
    norm_num

/-! ### The singlet -/

private theorem exists_andersonShift (hε : ε < 0) (hU : -ε < U) (V : ℝ) :
    ∃ δ, 0 ≤ δ ∧ δ ≤ 2 * V ^ 2 * (1 / (U + ε) + 1 / (-ε))
      ∧ δ = 2 * V ^ 2 * (1 / (U + ε + δ) + 1 / (δ - ε)) := by
  set M := 2 * V ^ 2 * (1 / (U + ε) + 1 / (-ε)) with hM
  have h1 : 0 < U + ε := by linarith
  have h2 : 0 < -ε := by linarith
  have hM0 : 0 ≤ M := by positivity
  set f : ℝ → ℝ := fun δ => δ - 2 * V ^ 2 * (1 / (U + ε + δ) + 1 / (δ - ε)) with hf
  have hc : ContinuousOn f (Set.Icc 0 M) := by
    refine continuousOn_id.sub (continuousOn_const.mul ((continuousOn_const.div
      (continuousOn_const.add continuousOn_id) fun δ hδ => ?_).add (continuousOn_const.div
      (continuousOn_id.sub continuousOn_const) fun δ hδ => ?_)))
    · exact (add_pos_of_pos_of_nonneg h1 hδ.1).ne'
    · have := hδ.1
      exact ne_of_gt (show 0 < δ - ε by linarith)
  have h0 : f 0 ≤ 0 := by
    simp only [hf, add_zero, zero_sub]
    exact neg_nonpos.2 (by positivity)
  have hfM : 0 ≤ f M := by
    have a : 1 / (U + ε + M) ≤ 1 / (U + ε) := one_div_le_one_div_of_le h1 (by linarith)
    have b : 1 / (M - ε) ≤ 1 / (-ε) := one_div_le_one_div_of_le h2 (by linarith)
    have := mul_le_mul_of_nonneg_left (add_le_add a b) (show 0 ≤ 2 * V ^ 2 by positivity)
    exact sub_nonneg.2 this
  obtain ⟨δ, hδ, h⟩ := intermediate_value_Icc hM0 hc ⟨h0, hfM⟩
  exact ⟨δ, hδ.1, hδ.2, sub_eq_zero.1 h⟩

open Classical in
/-- The distance `δ` of the lowest singlet below the triplet, the solution of
`δ = 2V² (1/(U + ε + δ) + 1/(δ - ε))` with `δ ≥ 0`; `0` if there is none. -/
noncomputable def andersonShift (ε U V : ℝ) : ℝ :=
  if h : ∃ δ, 0 ≤ δ ∧ δ ≤ 2 * V ^ 2 * (1 / (U + ε) + 1 / (-ε))
      ∧ δ = 2 * V ^ 2 * (1 / (U + ε + δ) + 1 / (δ - ε)) then h.choose else 0

private theorem andersonShift_spec (hε : ε < 0) (hU : -ε < U) (V : ℝ) :
    0 ≤ andersonShift ε U V ∧ andersonShift ε U V ≤ 2 * V ^ 2 * (1 / (U + ε) + 1 / (-ε))
      ∧ andersonShift ε U V = 2 * V ^ 2
          * (1 / (U + ε + andersonShift ε U V) + 1 / (andersonShift ε U V - ε)) := by
  have h := exists_andersonShift hε hU V
  rw [andersonShift, dite_eq_left h]
  exact h.choose_spec

/-- The singlet `s + p D + q Z`: `s` has one electron on each site, `D` both on the impurity and
`Z` both on the band orbital. -/
private def singlet (p q : ℝ) : ModeSet 2 → ℂ :=
  ket {0} {1} - ket {1} {0} + (p : ℂ) • ket {0} {0} + (q : ℂ) • ket {1} {1}

/-- The singlet is an eigenvector with the energy `ε - δ` if `δ = V (p + q)`,
`p = 2V/(U + ε + δ)` and `q = 2V/(δ - ε)`. -/
private theorem andersonHamiltonian_singlet {p q δ : ℝ} (hpq : V * (p + q) = δ)
    (hD : (2 * ε + U) * p - 2 * V = (ε - δ) * p) (hZ : -(2 * V) = (ε - δ) * q) :
    andersonHamiltonian ε U V *ᵥ singlet p q = ((ε - δ : ℝ) : ℂ) • singlet p q := by
  have c1 : ((ε - δ : ℝ) : ℂ) = ε - V * (p + q) := by
    rw [← hpq]
    push_cast
    ring
  have c2 : ((2 * ε + U : ℝ) : ℂ) * p - 2 * V = ((ε - δ : ℝ) : ℂ) * p := by
    exact_mod_cast hD
  have c3 : -(2 * (V : ℂ)) = ((ε - δ : ℝ) : ℂ) * q := by exact_mod_cast hZ
  rw [singlet, mulVec_add, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, H_up_down, H_down_up,
    H_double, H_empty]
  funext S
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (ket {0} {0} S) * c2 + (ket {1} {1} S) * c3
    - (ket {0} {1} S - ket {1} {0} S) * c1

private theorem spinSector_pairSet (x y : Fin 2) :
    SpinSector (fun _ => True) 1 1 (pairSet {x} {y}) :=
  ⟨by rw [spinSet_pairSet_zero, card_singleton], by rw [spinSet_pairSet_one, card_singleton],
    trivial⟩

private theorem isSupported_singlet (p q : ℝ) :
    IsSupported (SpinSector (fun _ => True) 1 1) (singlet p q) := by
  intro S hS
  have h : ∀ x y : Fin 2, ket {x} {y} S = 0 := fun x y => by
    rw [ket, occupationKet, Pi.single_eq_of_ne]
    rintro rfl
    exact hS (spinSector_pairSet x y)
  simp only [singlet, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, h, smul_zero, sub_zero, add_zero]

/-- **The singlet overlaps with every state whose amplitudes have the signs of a ground state**:
`σ` is the sign of the hopping, and `η` changes the sign of the orbital of the band. -/
private theorem dotProduct_singlet_ne_zero {σ p q : ℝ} (hσ2 : σ * σ = 1) (hσp : 0 < σ * p)
    (hσq : 0 < σ * q) {g : ModeSet 2 → ℂ}
    (hgpos : ∀ x y : Fin 2,
      0 < (chainSign ![1, σ] (pairSet {x} {y}) : ℂ) * g (pairSet {x} {y})) :
    star (singlet p q) ⬝ᵥ g ≠ 0 := by
  set η : Fin 2 → ℝ := ![1, σ] with hη
  have hchain : ∀ x y : Fin 2, chainSign η (pairSet {x} {y})
      = (exchangeSign {x} {y}).re * (η x * η y) := fun x y => by
    rw [chainSign, spinSet_pairSet_zero, spinSet_pairSet_one]
    congr 1
    have h : ∀ x y : Fin 2, pairSet {x} {y} = {mode (x, 0), mode (y, 1)}
        ∧ mode (x, 0) ≠ mode (y, 1) := by decide
    rw [(h x y).1, prod_pair (h x y).2]
    simp only [mode, Equiv.symm_apply_apply]
  have h01 := hgpos 0 1
  have h10 := hgpos 1 0
  have h00 := hgpos 0 0
  have h11 := hgpos 1 1
  have e01 : chainSign η (pairSet {0} {1}) = σ := by
    rw [hchain]
    simp [exchangeSign, filter_singleton, hη]
  have e10 : chainSign η (pairSet {1} {0}) = -σ := by
    rw [hchain]
    simp [exchangeSign, filter_singleton, hη]
  have e00 : chainSign η (pairSet {0} {0}) = 1 := by
    rw [hchain]
    simp [exchangeSign, filter_singleton, hη]
  have e11 : chainSign η (pairSet {1} {1}) = 1 := by
    rw [hchain]
    simp [exchangeSign, filter_singleton, hη, hσ2]
  rw [e01] at h01
  rw [e10, Complex.ofReal_neg] at h10
  rw [e00, Complex.ofReal_one, one_mul] at h00
  rw [e11, Complex.ofReal_one, one_mul] at h11
  have hp' : (0 : ℂ) < σ * p := by
    rw [← Complex.ofReal_mul, Complex.zero_lt_real]
    exact hσp
  have hq' : (0 : ℂ) < σ * q := by
    rw [← Complex.ofReal_mul, Complex.zero_lt_real]
    exact hσq
  have hsum : (σ : ℂ) * (star (singlet p q) ⬝ᵥ g)
      = (σ : ℂ) * g (pairSet {0} {1}) + -(σ : ℂ) * g (pairSet {1} {0})
        + (σ * p) * g (pairSet {0} {0}) + (σ * q) * g (pairSet {1} {1}) := by
    simp only [singlet, ket, star_add, star_sub, star_smul, add_dotProduct, sub_dotProduct,
      smul_dotProduct, star_occupationKet_dotProduct, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal]
    ring
  intro h
  rw [h, mul_zero] at hsum
  exact (add_pos (add_pos (add_pos h01 h10) (mul_pos hp' h00)) (mul_pos hq' h11)).ne hsum

/-- In the sector with one up and one down electron the lowest energy is
`ε - andersonShift ε U V`: the singlet has this energy, and it overlaps with the ground state of
the sector, whose amplitudes have known signs. -/
private theorem isLeastEnergy_anderson_sector (hε : ε < 0) (hU : -ε < U) (hV : V ≠ 0) :
    IsLeastEnergy (andersonHamiltonian ε U V) (SpinSector (fun _ => True) 1 1)
      (ε - andersonShift ε U V) := by
  obtain ⟨hδ0, -, hδ⟩ := andersonShift_spec hε hU V
  set δ := andersonShift ε U V with hδd
  have h1 : 0 < U + ε + δ := by linarith
  have h2 : 0 < δ - ε := by linarith
  set p : ℝ := 2 * V / (U + ε + δ) with hp
  set q : ℝ := 2 * V / (δ - ε) with hq
  have hpq : V * (p + q) = δ := by
    conv_rhs => rw [hδ]
    rw [hp, hq]
    ring
  have hD : (2 * ε + U) * p - 2 * V = (ε - δ) * p := by
    have : (U + ε + δ) * p = 2 * V := by rw [hp, mul_div_cancel₀ _ h1.ne']
    linear_combination this
  have hZ : -(2 * V) = (ε - δ) * q := by
    have : (δ - ε) * q = 2 * V := by rw [hq, mul_div_cancel₀ _ h2.ne']
    linear_combination this
  have hE := andersonHamiltonian_singlet (ε := ε) (U := U) hpq hD hZ
  -- the ground state of the sector has positive amplitudes after the change of signs
  have ht := isOpenChain_anderson hV
  set σ : ℝ := if 0 < V then 1 else -1 with hσ
  have hσ2 : σ * σ = 1 := by
    rw [hσ]
    split_ifs <;> norm_num
  have hσV : 0 < σ * V := by
    rw [hσ]
    split_ifs with h
    · rwa [one_mul]
    · rw [neg_one_mul]
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hV)
  set η : Fin 2 → ℝ := ![1, σ] with hη
  have hη2 : ∀ x, η x * η x = 1 := fun x => by
    fin_cases x <;> simp [hη, hσ2]
  have hpos : ∀ x y, IsChainBond 0 x y → 0 < andersonHopping V x y * (η x * η y) := by
    intro x y h
    have hxy := h.ne
    fin_cases x <;> fin_cases y <;> simp [andersonHopping, hη, mul_comm V] at hxy ⊢ <;>
      exact hσV
  have hv := commute_andersonPotential (ε := ε) (U := U)
  obtain ⟨E₀, g, hmin, hg0, hgpos, -⟩ := chain_sector_ground (a := 1) (b := 1)
    (v := andersonPotential ε U) ht hv (by norm_num) (by norm_num) hη2 hpos
  have hover : star (singlet p q) ⬝ᵥ g ≠ 0 := by
    refine dotProduct_singlet_ne_zero hσ2 ?_ ?_ fun x y => hgpos _ (spinSector_pairSet x y)
    · rw [hp, ← mul_div_assoc]
      exact div_pos (by linarith) h1
    · rw [hq, ← mul_div_assoc]
      exact div_pos (by linarith) h2
  have hH : (andersonHamiltonian ε U V).IsHermitian := isHermitian_chainHamiltonian ht.symm _
  have hEE : E₀ = ε - δ := by
    by_contra hne
    apply hover
    have h3 : star (singlet p q) ⬝ᵥ (andersonHamiltonian ε U V *ᵥ g)
        = (E₀ : ℂ) * (star (singlet p q) ⬝ᵥ g) := by
      rw [show andersonHamiltonian ε U V *ᵥ g = (E₀ : ℂ) • g from hg0.energy, dotProduct_smul,
        smul_eq_mul]
    have h4 : star (singlet p q) ⬝ᵥ (andersonHamiltonian ε U V *ᵥ g)
        = ((ε - δ : ℝ) : ℂ) * (star (singlet p q) ⬝ᵥ g) := by
      rw [dotProduct_mulVec, ← hH.eq, ← star_mulVec, hE, star_smul, smul_dotProduct,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    have h5 : ((E₀ : ℂ) - ((ε - δ : ℝ) : ℂ)) * (star (singlet p q) ⬝ᵥ g) = 0 := by
      rw [sub_mul, ← h3, ← h4, sub_self]
    exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 (by exact_mod_cast hne))
  exact hEE ▸ hmin

/-- **The lowest state of two electrons is a singlet below the triplet**: its energy is
`ε - andersonShift ε U V`, and it is unique. -/
theorem anderson_singlet (hε : ε < 0) (hU : -ε < U) (hV : V ≠ 0) :
    0 < andersonShift ε U V ∧ ∃ ψ : ModeSet 2 → ℂ,
      IsLeastEnergy (andersonHamiltonian ε U V) (SpinShell (fun _ => True) 2)
        (ε - andersonShift ε U V)
      ∧ ψ ≠ 0 ∧ IsSupported (SpinShell (fun _ => True) 2) ψ
      ∧ andersonHamiltonian ε U V *ᵥ ψ = ((ε - andersonShift ε U V : ℝ) : ℂ) • ψ
      ∧ electronSpinSq 2 *ᵥ ψ = 0
      ∧ ∀ φ, IsSupported (SpinShell (fun _ => True) 2) φ →
          andersonHamiltonian ε U V *ᵥ φ = ((ε - andersonShift ε U V : ℝ) : ℂ) • φ →
            ∃ c : ℂ, φ = c • ψ := by
  have hδpos : 0 < andersonShift ε U V := by
    obtain ⟨hδ0, -, hδ⟩ := andersonShift_spec hε hU V
    have h1 : 0 < U + ε + andersonShift ε U V := by linarith
    have h2 : 0 < andersonShift ε U V - ε := by linarith
    have hV2 : 0 < V ^ 2 := by positivity
    have : 0 < 2 * V ^ 2 * (1 / (U + ε + andersonShift ε U V)
        + 1 / (andersonShift ε U V - ε)) := by positivity
    linarith
  refine ⟨hδpos, ?_⟩
  -- the sector and the shell of two electrons have the same ground energy
  have ht := isOpenChain_anderson hV
  have hv := commute_andersonPotential (ε := ε) (U := U)
  have hsector := isLeastEnergy_anderson_sector hε hU hV
  obtain ⟨E₁, φ, hE₁, hφ, -⟩ := lieb_mattis_multiplet (n := 2) (v := andersonPotential ε U) ht hv
    (by norm_num)
  have hφ1 := hφ 1 one_le_two (by norm_num)
  obtain ⟨g, hg0, hgs, hgE⟩ := hsector.exists_eigenvector
  have h01 : E₁ = ε - andersonShift ε U V := le_antisymm
    (hE₁.le_of_eigenvector (hgs.shell rfl) hg0 hgE)
    (hsector.le_of_eigenvector hφ1.supported hφ1.ne_zero hφ1.energy)
  rw [h01] at hE₁
  obtain ⟨E₂, χ, hE₂, hχ0, hχs, hχE, hχS, hχu⟩ := lieb_mattis_singlet (k := 1)
    (v := andersonPotential ε U) ht hv one_le_two
  obtain rfl : E₂ = ε - andersonShift ε U V := hE₂.unique hE₁
  exact ⟨χ, hE₁, hχ0, hχs, hχE, hχS, hχu⟩

/-- **Schrieffer and Wolff**: for weak hybridization the singlet lies below the triplet by
`2 V² (1/(-ε) + 1/(U + ε))`. -/
theorem tendsto_andersonShift_div_sq (hε : ε < 0) (hU : -ε < U) :
    Tendsto (fun V => andersonShift ε U V / V ^ 2) (𝓝[≠] 0)
      (𝓝 (2 * (1 / (-ε) + 1 / (U + ε)))) := by
  have h1 : U + ε ≠ 0 := ne_of_gt (by linarith)
  have h2 : -ε ≠ 0 := ne_of_gt (by linarith)
  have hδ : Tendsto (andersonShift ε U) (𝓝 0) (𝓝 0) := by
    have hM : Tendsto (fun V : ℝ => 2 * V ^ 2 * (1 / (U + ε) + 1 / (-ε))) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun V : ℝ => 2 * V ^ 2 * (1 / (U + ε) + 1 / (-ε)) := by fun_prop
      simpa using hc.tendsto 0
    exact squeeze_zero (fun V => (andersonShift_spec hε hU V).1)
      (fun V => (andersonShift_spec hε hU V).2.1) hM
  have h : Tendsto (fun V => 2 * (1 / (U + ε + andersonShift ε U V)
      + 1 / (andersonShift ε U V - ε))) (𝓝 0) (𝓝 (2 * (1 / (-ε) + 1 / (U + ε)))) := by
    have a := (tendsto_const_nhds (x := (1 : ℝ))).div (hδ.const_add (U + ε)) (by rwa [add_zero])
    have b := (tendsto_const_nhds (x := (1 : ℝ))).div (hδ.sub_const ε) (by rwa [zero_sub])
    have c := (a.add b).const_mul 2
    rw [add_zero, zero_sub, add_comm (1 / (U + ε))] at c
    exact c
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with V (hV : V ≠ 0)
  rw [eq_div_iff (pow_ne_zero 2 hV)]
  conv_rhs => rw [(andersonShift_spec hε hU V).2.2]
  ring

end PhysicsMath.CondensedMatter.KondoEffect
