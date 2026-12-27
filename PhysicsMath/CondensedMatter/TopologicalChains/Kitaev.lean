module

public import PhysicsMath.CondensedMatter.TopologicalChains.Fermions

/-!
# The Kitaev chain

Spinless fermions on the sites `0, …, n` of an open chain (`N = n + 1` sites) with hopping `t`,
pairing `Δ` and chemical potential `μ`, all real:

`H = -μ ∑_j (n_j - 1/2) - ∑_{j<n} (t c_j† c_{j+1} - Δ c_j c_{j+1} + h.c.)`.

## Physical assumptions
A mean-field (quadratic) Hamiltonian of spinless fermions: the pairing term is an external input,
as for a wire in contact with a superconductor. It is an input that describes the system, not a law.

## Main definitions
- `kitaevHamiltonian n t Δ μ`
- `edgeFermion n`: the fermion `(a_0 + i b_n) / 2` made of the two end Majorana operators

## Main results
- `isHermitian_kitaevHamiltonian`
- `kitaevHamiltonian_eq_majorana`: the form in Majorana operators
- `commute_kitaevHamiltonian_parity`: fermion parity is conserved
- `commute_kitaevHamiltonian_majorana_first`, `..._last`: at `Δ = t`, `μ = 0` the two end Majorana
  operators commute with `H`
- `exists_opposite_parity_eigenvectors`: then every energy is at least twofold degenerate, with
  states of opposite parity
- `edgeFermion_mul_self`, `edgeFermion_anticomm`, `commute_kitaevHamiltonian_edgeFermion`: the two
  end operators form one fermion of zero energy, shared by both ends
- `trivialChain_groundState_iff`: at `t = Δ = 0`, `μ < 0` the ground state is unique

## References
- A. Kitaev, *Unpaired Majorana fermions in quantum wires*, Phys.-Usp. **44**, 131 (2001)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TopologicalChains

open Matrix Complex

variable (n : ℕ) (t Δ μ : ℝ)

/-- The term `t c_j† c_k - Δ c_j c_k` of the bond from `j` to `k`, without its conjugate. -/
noncomputable def bondTerm {N : ℕ} (t Δ : ℝ) (j k : Fin N) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  (t : ℂ) • ((annihilate j)ᴴ * annihilate k) - (Δ : ℂ) • (annihilate j * annihilate k)

/-- The **Hamiltonian of the Kitaev chain** with `n + 1` sites. -/
noncomputable def kitaevHamiltonian :
    Matrix (Finset (Fin (n + 1))) (Finset (Fin (n + 1))) ℂ :=
  -(μ : ℂ) • ∑ j : Fin (n + 1), ((annihilate j)ᴴ * annihilate j - (1 / 2 : ℂ) • 1)
    - ∑ j : Fin n, (bondTerm t Δ j.castSucc j.succ + (bondTerm t Δ j.castSucc j.succ)ᴴ)

/-- The Hamiltonian is Hermitian. -/
theorem isHermitian_kitaevHamiltonian : Matrix.IsHermitian (kitaevHamiltonian n t Δ μ) := by
  unfold Matrix.IsHermitian kitaevHamiltonian
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_sum, conjTranspose_add,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one, star_neg, Complex.star_def,
    conj_ofReal]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [map_ofNat]
  · exact Finset.sum_congr rfl fun j _ => add_comm _ _

variable {n}

/-- Majorana operators that are different anticommute. -/
theorem majorana_swap {N : ℕ} {x y : Fin N ⊕ Fin N} (h : x ≠ y) :
    majorana x * majorana y = -(majorana y * majorana x) := by
  have := majorana_anticomm x y
  rw [ite_eq_right h] at this
  exact eq_neg_of_add_eq_zero_left this

/-- `n_j - 1/2 = (i/2) a_j b_j`. -/
theorem number_sub_half {N : ℕ} (j : Fin N) :
    (annihilate j)ᴴ * annihilate j - (1 / 2 : ℂ) • 1
      = (I / 2) • (majorana (Sum.inl j) * majorana (Sum.inr j)) := by
  rw [conjTranspose_annihilate_eq_majorana j, annihilate_eq_majorana j]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, sub_mul, smul_add,
    smul_sub, majorana_mul_self]
  rw [majorana_swap (x := Sum.inr j) (y := Sum.inl j) (by simp)]
  match_scalars
  all_goals ring_nf
  rw [I_sq]
  ring

/-- The bond term and its conjugate in Majorana operators. -/
theorem bondTerm_add_conjTranspose {N : ℕ} (t Δ : ℝ) {j k : Fin N} (h : j ≠ k) :
    bondTerm t Δ j k + (bondTerm t Δ j k)ᴴ
      = -(I / 2) • (((t : ℂ) + Δ) • (majorana (Sum.inr j) * majorana (Sum.inl k))
          + ((Δ : ℂ) - t) • (majorana (Sum.inl j) * majorana (Sum.inr k))) := by
  simp only [bondTerm, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, Complex.star_def, conj_ofReal]
  rw [conjTranspose_annihilate_eq_majorana j, conjTranspose_annihilate_eq_majorana k,
    annihilate_eq_majorana j, annihilate_eq_majorana k]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, sub_mul, mul_sub,
    smul_add, smul_sub]
  rw [majorana_swap (x := Sum.inl k) (y := Sum.inl j) (by simpa using h.symm),
    majorana_swap (x := Sum.inr k) (y := Sum.inr j) (by simpa using h.symm),
    majorana_swap (x := Sum.inl k) (y := Sum.inr j) (by simp),
    majorana_swap (x := Sum.inr k) (y := Sum.inl j) (by simp)]
  match_scalars <;> ring_nf

/-- **The Kitaev chain in Majorana operators**:
`H = (i/2) ∑ (-μ) a_j b_j + (i/2) ∑ ((t + Δ) b_j a_{j+1} + (Δ - t) a_j b_{j+1})`. -/
theorem kitaevHamiltonian_eq_majorana :
    kitaevHamiltonian n t Δ μ
      = (I / 2) • ∑ j : Fin (n + 1), -(μ : ℂ) • (majorana (Sum.inl j) * majorana (Sum.inr j))
        + (I / 2) • ∑ j : Fin n,
            (((t : ℂ) + Δ) • (majorana (Sum.inr j.castSucc) * majorana (Sum.inl j.succ))
              + ((Δ : ℂ) - t) • (majorana (Sum.inl j.castSucc) * majorana (Sum.inr j.succ))) := by
  rw [kitaevHamiltonian, sub_eq_add_neg]
  congr 1
  · rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [number_sub_half, smul_comm]
  · rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bondTerm_add_conjTranspose t Δ j.castSucc_lt_succ.ne, neg_smul, neg_neg]

/-- A product of two Majorana operators conserves the parity. -/
theorem commute_majorana_mul_parity {N : ℕ} (x y : Fin N ⊕ Fin N) :
    Commute (majorana x * majorana y) (parity N) := by
  unfold Commute SemiconjBy
  rw [mul_assoc, majorana_mul_parity, mul_neg, ← mul_assoc, majorana_mul_parity, neg_mul,
    neg_neg, mul_assoc]

/-- **Fermion parity is conserved.** -/
theorem commute_kitaevHamiltonian_parity :
    Commute (kitaevHamiltonian n t Δ μ) (parity (n + 1)) := by
  rw [kitaevHamiltonian_eq_majorana]
  refine Commute.add_left ?_ ?_
  · refine (Commute.sum_left _ _ _ fun j _ => ?_).smul_left _
    exact (commute_majorana_mul_parity _ _).smul_left _
  · refine (Commute.sum_left _ _ _ fun j _ => ?_).smul_left _
    exact ((commute_majorana_mul_parity _ _).smul_left _).add_left
      ((commute_majorana_mul_parity _ _).smul_left _)

/-- The commutator of a product of two Majorana operators with a third. -/
theorem majorana_mul_commutator {N : ℕ} (p q r : Fin N ⊕ Fin N) :
    majorana p * majorana q * majorana r - majorana r * (majorana p * majorana q)
      = (if q = r then (2 : ℂ) else 0) • majorana p
        - (if p = r then (2 : ℂ) else 0) • majorana q := by
  have h : ∀ x y : Fin N ⊕ Fin N, majorana x * majorana y + majorana y * majorana x
      = (if x = y then (2 : ℂ) else 0) • 1 := by
    intro x y
    rw [majorana_anticomm]
    split_ifs
    · rw [two_smul, one_add_one_eq_two]
    · rw [zero_smul]
  have : majorana p * majorana q * majorana r - majorana r * (majorana p * majorana q)
      = majorana p * (majorana q * majorana r + majorana r * majorana q)
        - (majorana p * majorana r + majorana r * majorana p) * majorana q := by
    noncomm_ring
  rw [this, h, h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- At `Δ = t`, `μ = 0` only the bonds `b_j a_{j+1}` remain. -/
theorem kitaevHamiltonian_sweetSpot :
    kitaevHamiltonian n t t 0
      = (I * t) • ∑ j : Fin n, majorana (Sum.inr j.castSucc) * majorana (Sum.inl j.succ) := by
  rw [kitaevHamiltonian_eq_majorana]
  simp only [ofReal_zero, neg_zero, zero_smul, Finset.sum_const_zero, smul_zero, zero_add,
    sub_self, add_zero]
  rw [← Finset.smul_sum, smul_smul]
  congr 1
  ring

private theorem commute_sweetSpot_majorana (x : Fin (n + 1) ⊕ Fin (n + 1))
    (h₁ : ∀ j : Fin n, (Sum.inr j.castSucc : Fin (n + 1) ⊕ Fin (n + 1)) ≠ x)
    (h₂ : ∀ j : Fin n, (Sum.inl j.succ : Fin (n + 1) ⊕ Fin (n + 1)) ≠ x) :
    Commute (kitaevHamiltonian n t t 0) (majorana x) := by
  rw [kitaevHamiltonian_sweetSpot]
  refine (Commute.sum_left _ _ _ fun j _ => ?_).smul_left _
  have h := majorana_mul_commutator (Sum.inr j.castSucc) (Sum.inl j.succ) x
  rw [ite_eq_right (h₁ j), ite_eq_right (h₂ j), zero_smul, zero_smul, sub_zero, sub_eq_zero] at h
  exact h

/-- **The first Majorana operator commutes with the Hamiltonian** at `Δ = t`, `μ = 0`. -/
theorem commute_kitaevHamiltonian_majorana_first :
    Commute (kitaevHamiltonian n t t 0) (majorana (Sum.inl 0)) :=
  commute_sweetSpot_majorana t _ (fun _ => by simp)
    (fun j => by simp [Fin.succ_ne_zero])

/-- **The last Majorana operator commutes with the Hamiltonian** at `Δ = t`, `μ = 0`. -/
theorem commute_kitaevHamiltonian_majorana_last :
    Commute (kitaevHamiltonian n t t 0) (majorana (Sum.inr (Fin.last n))) :=
  commute_sweetSpot_majorana t _
    (fun j => by simp [(Fin.castSucc_lt_last j).ne]) (fun _ => by simp)

/-- A Hamiltonian that conserves parity and commutes with a Majorana operator has at every energy
eigenstates of both parities. -/
theorem exists_opposite_parity_of_commute {N : ℕ}
    {H : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ} {x : Fin N ⊕ Fin N}
    (hP : Commute H (parity N)) (hx : Commute H (majorana x)) {E : ℂ}
    {f : Finset (Fin N) → ℂ} (hf : f ≠ 0) (hE : H *ᵥ f = E • f) :
    ∃ g h : Finset (Fin N) → ℂ, H *ᵥ g = E • g ∧ H *ᵥ h = E • h ∧
      parity N *ᵥ g = g ∧ parity N *ᵥ h = -h ∧ LinearIndependent ℂ ![g, h] := by
  have hHP : H *ᵥ (parity N *ᵥ f) = E • (parity N *ᵥ f) := by
    rw [mulVec_mulVec, hP.eq, ← mulVec_mulVec, hE, mulVec_smul]
  have hPP : ∀ u, parity N *ᵥ (parity N *ᵥ u) = u := fun u => by
    rw [mulVec_mulVec, parity_mul_self, one_mulVec]
  have hxx : ∀ u, majorana x *ᵥ (majorana x *ᵥ u) = u := fun u => by
    rw [mulVec_mulVec, majorana_mul_self, one_mulVec]
  have hHx : ∀ u, H *ᵥ u = E • u → H *ᵥ (majorana x *ᵥ u) = E • (majorana x *ᵥ u) :=
    fun u hu => by rw [mulVec_mulVec, hx.eq, ← mulVec_mulVec, hu, mulVec_smul]
  have hPx : ∀ u, parity N *ᵥ (majorana x *ᵥ u) = -(majorana x *ᵥ (parity N *ᵥ u)) :=
    fun u => by
      rw [mulVec_mulVec, mulVec_mulVec, majorana_mul_parity, neg_mulVec, neg_neg]
  have hx0 : ∀ u, u ≠ 0 → majorana x *ᵥ u ≠ 0 := fun u hu h => hu (by
    rw [← hxx u, h, mulVec_zero])
  have indep : ∀ g h : Finset (Fin N) → ℂ, g ≠ 0 → h ≠ 0 → parity N *ᵥ g = g →
      parity N *ᵥ h = -h → LinearIndependent ℂ ![g, h] := by
    intro g h hg hh hPg hPh
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hab' := congrArg (parity N *ᵥ ·) hab
    simp only [mulVec_add, mulVec_smul, hPg, hPh, smul_neg, mulVec_zero] at hab'
    have ha : (2 : ℂ) • (a • g) = 0 := by
      rw [two_smul]
      calc a • g + a • g = (a • g + b • h) + (a • g + -(b • h)) := by abel
        _ = 0 := by rw [hab, hab', add_zero]
    have ha0 : a = 0 := by
      rcases smul_eq_zero.mp ha with h2 | h2
      · exact absurd h2 two_ne_zero
      · exact (smul_eq_zero.mp h2).resolve_right hg
    rw [ha0, zero_smul, zero_add] at hab
    exact ⟨ha0, (smul_eq_zero.mp hab).resolve_right hh⟩
  by_cases hg : f + parity N *ᵥ f = 0
  · have hodd : parity N *ᵥ f = -f := eq_neg_of_add_eq_zero_right hg
    have heven : parity N *ᵥ (majorana x *ᵥ f) = majorana x *ᵥ f := by
      rw [hPx, hodd, mulVec_neg, neg_neg]
    exact ⟨_, f, hHx f hE, hE, heven, hodd, indep _ _ (hx0 f hf) hf heven hodd⟩
  · set g := f + parity N *ᵥ f with hgdef
    have hHg : H *ᵥ g = E • g := by rw [hgdef, mulVec_add, hE, hHP, smul_add]
    have heven : parity N *ᵥ g = g := by rw [hgdef, mulVec_add, hPP, add_comm]
    have hodd : parity N *ᵥ (majorana x *ᵥ g) = -(majorana x *ᵥ g) := by rw [hPx, heven]
    exact ⟨g, _, hHg, hHx g hHg, heven, hodd, indep _ _ hg (hx0 g hg) heven hodd⟩

/-- **Every energy of the chain at `Δ = t`, `μ = 0` is at least twofold degenerate**, with one state
of even and one of odd fermion parity. -/
theorem exists_opposite_parity_eigenvectors {E : ℂ} {f : Finset (Fin (n + 1)) → ℂ} (hf : f ≠ 0)
    (hE : kitaevHamiltonian n t t 0 *ᵥ f = E • f) :
    ∃ g h : Finset (Fin (n + 1)) → ℂ,
      kitaevHamiltonian n t t 0 *ᵥ g = E • g ∧ kitaevHamiltonian n t t 0 *ᵥ h = E • h ∧
        parity (n + 1) *ᵥ g = g ∧ parity (n + 1) *ᵥ h = -h ∧ LinearIndependent ℂ ![g, h] :=
  exists_opposite_parity_of_commute (commute_kitaevHamiltonian_parity t t 0)
    (commute_kitaevHamiltonian_majorana_first t) hf hE

variable (n) in
/-- The **edge fermion** `d = (a_0 + i b_n) / 2`, built from the Majorana operators of the two
ends. -/
noncomputable def edgeFermion : Matrix (Finset (Fin (n + 1))) (Finset (Fin (n + 1))) ℂ :=
  (1 / 2 : ℂ) • (majorana (Sum.inl 0) + I • majorana (Sum.inr (Fin.last n)))

theorem conjTranspose_edgeFermion :
    (edgeFermion n)ᴴ
      = (1 / 2 : ℂ) • (majorana (Sum.inl 0) - I • majorana (Sum.inr (Fin.last n))) := by
  rw [edgeFermion, conjTranspose_smul, conjTranspose_add, conjTranspose_smul,
    (isHermitian_majorana _).eq, (isHermitian_majorana _).eq]
  simp only [Complex.star_def, conj_I, neg_smul, ← sub_eq_add_neg, map_div₀, map_one, map_ofNat]

/-- The edge fermion satisfies `d² = 0`. -/
theorem edgeFermion_mul_self : edgeFermion n * edgeFermion n = 0 := by
  rw [edgeFermion]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, smul_add,
    majorana_mul_self]
  rw [majorana_swap (x := Sum.inr (Fin.last n)) (y := Sum.inl 0) (by simp)]
  match_scalars
  all_goals ring_nf
  rw [I_sq]
  ring

/-- The edge fermion satisfies `d d† + d† d = 1`. -/
theorem edgeFermion_anticomm :
    edgeFermion n * (edgeFermion n)ᴴ + (edgeFermion n)ᴴ * edgeFermion n = 1 := by
  rw [conjTranspose_edgeFermion, edgeFermion]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, sub_mul, mul_sub,
    smul_add, smul_sub, majorana_mul_self]
  rw [majorana_swap (x := Sum.inr (Fin.last n)) (y := Sum.inl 0) (by simp)]
  match_scalars
  all_goals ring_nf
  rw [I_sq]
  ring

/-- **The edge fermion costs no energy**: it commutes with the Hamiltonian at `Δ = t`,
`μ = 0`. -/
theorem commute_kitaevHamiltonian_edgeFermion :
    Commute (kitaevHamiltonian n t t 0) (edgeFermion n) :=
  ((commute_kitaevHamiltonian_majorana_first t).add_right
    ((commute_kitaevHamiltonian_majorana_last t).smul_right _)).smul_right _

/-- At `t = Δ = 0` the Hamiltonian counts the particles. -/
theorem kitaevHamiltonian_trivial :
    kitaevHamiltonian n 0 0 μ
      = diagonal fun S => -(μ : ℂ) * (S.card - (n + 1) / 2) := by
  have hnum : ∀ j : Fin (n + 1), (annihilate j)ᴴ * annihilate j
      = diagonal fun S => if j ∈ S then 1 else 0 := by
    intro j
    refine Matrix.toLin'.injective (LinearMap.ext fun f => funext fun S => ?_)
    simp only [toLin'_apply', mulVecLin_apply, ← mulVec_mulVec, conjTranspose_annihilate_mulVec,
      annihilate_mulVec, mulVec_diagonal]
    by_cases h : j ∈ S
    · have h1 : j ∉ flipSite j S := by simp [mem_flipSite, h]
      have h2 : jwSign j (flipSite j S) = jwSign j S := by
        rw [jwSign_flipSite, ite_eq_right (lt_irrefl j), one_mul]
      rw [ite_eq_left h, ite_eq_right h1, ite_eq_left h, flipSite_flipSite, h2, ← mul_assoc,
        jwSign_mul_self]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  have hb : ∀ j : Fin n, bondTerm 0 0 j.castSucc j.succ = 0 := fun j => by
    simp [bondTerm]
  have hsum : ∑ j : Fin (n + 1),
      ((diagonal fun S : Finset (Fin (n + 1)) => if j ∈ S then (1 : ℂ) else 0) - (1 / 2 : ℂ) • 1)
      = diagonal fun S => (S.card : ℂ) - (n + 1) / 2 := by
    have hterm : ∀ j : Fin (n + 1),
        (diagonal fun S : Finset (Fin (n + 1)) => if j ∈ S then (1 : ℂ) else 0) - (1 / 2 : ℂ) • 1
          = diagonal fun S => (if j ∈ S then (1 : ℂ) else 0) - 1 / 2 := by
      intro j
      rw [smul_one_eq_diagonal, diagonal_sub]
    ext S T
    simp only [hterm, Matrix.sum_apply]
    by_cases h : S = T
    · subst h
      simp only [diagonal_apply_eq, Finset.sum_sub_distrib, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    · simp [h]
  simp only [kitaevHamiltonian, hb, conjTranspose_zero, add_zero, Finset.sum_const_zero, sub_zero,
    hnum, hsum]
  rw [← diagonal_smul]
  rfl

/-- **The trivial phase has a unique ground state**: at `t = Δ = 0`, `μ < 0`, a state has the energy
`μ (n + 1) / 2` exactly if only the empty chain occurs in it. -/
theorem trivialChain_groundState_iff (hμ : μ < 0) (f : Finset (Fin (n + 1)) → ℂ) :
    kitaevHamiltonian n 0 0 μ *ᵥ f = (μ * (n + 1) / 2 : ℂ) • f ↔ ∀ S, S ≠ ∅ → f S = 0 := by
  have hμ' : (μ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ.ne
  have key : ∀ S : Finset (Fin (n + 1)),
      (kitaevHamiltonian n 0 0 μ *ᵥ f) S = ((μ * (n + 1) / 2 : ℂ) • f) S
        ↔ (S.card : ℂ) * f S = 0 := by
    intro S
    rw [kitaevHamiltonian_trivial, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ← sub_eq_zero]
    have : -(μ : ℂ) * (S.card - (n + 1) / 2) * f S - μ * (n + 1) / 2 * f S
        = -(μ : ℂ) * (S.card * f S) := by ring
    rw [this, mul_eq_zero, neg_eq_zero, or_iff_right hμ']
  rw [funext_iff]
  refine forall_congr' fun S => ?_
  rw [key, mul_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero, or_iff_not_imp_left]

/-- At `t = Δ = 0`, `μ < 0`, every energy is at least the ground state energy `μ (n + 1) / 2`:
the energies are `μ (n + 1) / 2 + |μ| k` with `k` particles. -/
theorem trivialChain_energy {E : ℂ} {f : Finset (Fin (n + 1)) → ℂ} (hf : f ≠ 0)
    (hE : kitaevHamiltonian n 0 0 μ *ᵥ f = E • f) :
    ∃ k : ℕ, E = μ * (n + 1) / 2 - μ * k := by
  obtain ⟨S, hS⟩ := Function.ne_iff.mp hf
  refine ⟨S.card, mul_right_cancel₀ hS ?_⟩
  have := congrFun hE S
  rw [kitaevHamiltonian_trivial, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
  rw [← this]
  ring

end PhysicsMath.CondensedMatter.TopologicalChains
