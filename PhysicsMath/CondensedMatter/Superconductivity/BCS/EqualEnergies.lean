module

public import Mathlib.Algebra.Order.Chebyshev
public import PhysicsMath.CondensedMatter.Superconductivity.BCS.Diagonalization

/-!
# Equal energies: an exact test of the mean-field approximation

If all `n` pairs of states have the same energy `ξ`, the pairing Hamiltonian
`ξ N - G B* B` can be solved exactly. Its lowest energy is

`min_{M ≤ n} (2 ξ M - G M (n - M + 1))`,

where `M` is the number of pairs. The smallest ground state energy of the mean-field Hamiltonians
`H_Δ` lies above it by at most `G n`. So with `g = G n` fixed, the difference per pair of states is
at most `g/n` and tends to zero.

The bound from below is a Cauchy–Schwarz inequality: `B* B ≤ d (e + 1)` in the basis of occupied
states, where `d` counts the doubly occupied and `e` the empty pairs of states. The bound is
reached by the uniform superposition of all states of `M` pairs.

## Physical assumptions
Those of `MeanField.lean`; here all energies `ξ_k` are equal. The statements concern ground states,
`T = 0`.

## What is not proved
Only this case. That the mean-field free energy is exact in the limit of many pairs for general
`ξ_k` or at positive temperature is not proved. The other eigenvalues of `ξ N - G B* B` are not
determined.

## Main results
- `isLeast_eigenvalues_pairingHamiltonian`: the exact ground state energy
- `exactEnergy_le_meanFieldEnergy`, `meanFieldEnergy_sub_exactEnergy_le`
- `tendsto_meanFieldEnergy_sub_exactEnergy`

## References
- J. Bardeen, L. N. Cooper, J. R. Schrieffer, *Theory of superconductivity*, Phys. Rev. **108**
  (1957) 1175
-/

@[expose] public section

open Matrix Complex Filter PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains
open scoped Topology ComplexConjugate ComplexOrder

namespace PhysicsMath.CondensedMatter.Superconductivity.BCS

variable {n M : ℕ} {ξ G : ℝ}

/-! ### The pairs of states in a basis state -/

/-- The occupied states after the pair `k` has been added. -/
def addPair (k : Fin n) (S : Finset (Fin (n * 2))) : Finset (Fin (n * 2)) :=
  insert (mode k 0) (insert (mode k 1) S)

/-- The occupied states after the pair `k` has been removed. -/
def removePair (k : Fin n) (S : Finset (Fin (n * 2))) : Finset (Fin (n * 2)) :=
  (S.erase (mode k 0)).erase (mode k 1)

/-- The pairs of states of which none is occupied. -/
def emptyPairs (S : Finset (Fin (n * 2))) : Finset (Fin n) :=
  Finset.univ.filter fun k => mode k 0 ∉ S ∧ mode k 1 ∉ S

/-- The pairs of states of which both are occupied. -/
def fullPairs (S : Finset (Fin (n * 2))) : Finset (Fin n) :=
  Finset.univ.filter fun k => mode k 0 ∈ S ∧ mode k 1 ∈ S

theorem mem_emptyPairs {S : Finset (Fin (n * 2))} {k : Fin n} :
    k ∈ emptyPairs S ↔ mode k 0 ∉ S ∧ mode k 1 ∉ S := by simp [emptyPairs]

theorem mem_fullPairs {S : Finset (Fin (n * 2))} {k : Fin n} :
    k ∈ fullPairs S ↔ mode k 0 ∈ S ∧ mode k 1 ∈ S := by simp [fullPairs]

private theorem mode_zero_ne_one (j k : Fin n) : mode j 0 ≠ mode k 1 := by simp [mode_inj]

private theorem mem_addPair_iff {S : Finset (Fin (n * 2))} {j k : Fin n} (σ : Fin 2) :
    mode j σ ∈ addPair k S ↔ j = k ∨ mode j σ ∈ S := by
  simp only [addPair, Finset.mem_insert, mode_inj, ← or_assoc, ← and_or_left]
  have : σ = 0 ∨ σ = 1 := by omega
  simp [this]

theorem removePair_addPair {S : Finset (Fin (n * 2))} {k : Fin n} (h : k ∈ emptyPairs S) :
    removePair k (addPair k S) = S := by
  obtain ⟨h0, h1⟩ := mem_emptyPairs.1 h
  rw [removePair, addPair, Finset.erase_insert, Finset.erase_insert h1]
  rw [Finset.mem_insert, not_or]
  exact ⟨mode_zero_ne_one k k, h0⟩

theorem addPair_removePair {S : Finset (Fin (n * 2))} {k : Fin n} (h : k ∈ fullPairs S) :
    addPair k (removePair k S) = S := by
  obtain ⟨h0, h1⟩ := mem_fullPairs.1 h
  have h1' : mode k 1 ∈ S.erase (mode k 0) :=
    Finset.mem_erase.2 ⟨(mode_zero_ne_one k k).symm, h1⟩
  rw [addPair, removePair, Finset.insert_erase h1', Finset.insert_erase h0]

theorem mem_fullPairs_addPair (S : Finset (Fin (n * 2))) (k : Fin n) :
    k ∈ fullPairs (addPair k S) := by
  simp [mem_fullPairs, mem_addPair_iff]

theorem mem_emptyPairs_removePair (S : Finset (Fin (n * 2))) (k : Fin n) :
    k ∈ emptyPairs (removePair k S) := by
  simp [mem_emptyPairs, removePair, mode_zero_ne_one]

theorem card_emptyPairs_addPair {S : Finset (Fin (n * 2))} {k : Fin n} (h : k ∈ emptyPairs S) :
    (emptyPairs (addPair k S)).card + 1 = (emptyPairs S).card := by
  have he : emptyPairs (addPair k S) = (emptyPairs S).erase k := by
    ext j
    rw [Finset.mem_erase, mem_emptyPairs, mem_emptyPairs, mem_addPair_iff, mem_addPair_iff]
    tauto
  rw [he, Finset.card_erase_add_one h]

/-- `|S| + e = n + d`: the number of particles in terms of the empty and full pairs. -/
theorem card_add_card_emptyPairs (S : Finset (Fin (n * 2))) :
    S.card + (emptyPairs S).card = n + (fullPairs S).card := by
  have hS : S.card = ∑ k : Fin n,
      ((if mode k 0 ∈ S then 1 else 0) + (if mode k 1 ∈ S then 1 else 0)) := by
    rw [← sum_modes (fun m => if m ∈ S then 1 else 0), Finset.sum_boole, Finset.filter_univ_mem,
      Nat.cast_id]
  have hn : n = ∑ _k : Fin n, 1 := by simp
  rw [hS, emptyPairs, fullPairs, Finset.card_filter, Finset.card_filter]
  conv_rhs => arg 1; rw [hn]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h0 : mode k 0 ∈ S <;> by_cases h1 : mode k 1 ∈ S <;> simp [h0, h1]

theorem card_emptyPairs_add_card_fullPairs_le (S : Finset (Fin (n * 2))) :
    (emptyPairs S).card + (fullPairs S).card ≤ n := by
  have hd : Disjoint (emptyPairs S) (fullPairs S) :=
    Finset.disjoint_left.2 fun k h h' => (mem_emptyPairs.1 h).1 (mem_fullPairs.1 h').1
  rw [← Finset.card_union_of_disjoint hd]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-! ### The action of the pair operators -/

/-- The two states of a pair are neighbours, so that their Jordan–Wigner signs agree if the first
one is empty. -/
private theorem jwSign_mode_one {S : Finset (Fin (n * 2))} {k : Fin n} (h : mode k 0 ∉ S) :
    jwSign (mode k 1) S = jwSign (mode k 0) S := by
  have hv : ∀ σ : Fin 2, (mode k σ : ℕ) = σ + 2 * k := fun σ => by
    simp [mode, finProdFinEquiv_apply_val]
  rw [jwSign, jwSign]
  congr 2
  refine Finset.filter_congr fun m hm => ?_
  have hne : (m : ℕ) ≠ mode k 0 := fun he => h (Fin.ext he ▸ hm)
  rw [Fin.lt_def, Fin.lt_def, hv, Fin.val_one]
  rw [hv, Fin.val_zero] at hne ⊢
  omega

/-- `(b k f)(S) = f(S + pair k)` if the pair `k` is empty in `S`: no sign appears. -/
theorem pairOp_mulVec (k : Fin n) (f : Finset (Fin (n * 2)) → ℂ) (S : Finset (Fin (n * 2))) :
    (pairOp k *ᵥ f) S = if k ∈ emptyPairs S then f (addPair k S) else 0 := by
  rw [pairOp, downOp, upOp, ← mulVec_mulVec, annihilate_mulVec, annihilate_mulVec]
  simp only [mem_emptyPairs]
  by_cases h1 : mode k 1 ∈ S
  · rw [ite_eq_left h1, ite_eq_right fun h => h.2 h1]
  have h0' : (mode k 0 ∈ flipSite (mode k 1) S) = (mode k 0 ∈ S) := by
    rw [mem_flipSite, ite_eq_right (mode_zero_ne_one k k)]
  rw [ite_eq_right h1]
  by_cases h0 : mode k 0 ∈ S
  · rw [ite_eq_left (h0' ▸ h0), mul_zero, ite_eq_right fun h => h.1 h0]
  have hlt : ¬ mode k 1 < mode k 0 := by
    rw [Fin.lt_def]
    simp [mode, finProdFinEquiv_apply_val]
  have hflip : flipSite (mode k 0) (flipSite (mode k 1) S) = addPair k S := by
    have e1 : flipSite (mode k 1) S = insert (mode k 1) S := by rw [flipSite, ite_eq_right h1]
    rw [flipSite, ite_eq_right (h0' ▸ h0), e1, addPair]
  rw [ite_eq_right (h0' ▸ h0), ite_eq_left ⟨h0, h1⟩, jwSign_flipSite, ite_eq_right hlt, one_mul,
    jwSign_mode_one h0, hflip, ← mul_assoc, jwSign_mul_self, one_mul]

/-- `(b k* f)(S) = f(S - pair k)` if the pair `k` is full in `S`. -/
theorem star_pairOp_mulVec (k : Fin n) (f : Finset (Fin (n * 2)) → ℂ)
    (S : Finset (Fin (n * 2))) :
    (star (pairOp k) *ᵥ f) S = if k ∈ fullPairs S then f (removePair k S) else 0 := by
  rw [pairOp, downOp, upOp, star_mul, ← mulVec_mulVec, star_eq_conjTranspose,
    star_eq_conjTranspose, conjTranspose_annihilate_mulVec, conjTranspose_annihilate_mulVec]
  simp only [mem_fullPairs]
  by_cases h0 : mode k 0 ∈ S
  swap
  · rw [ite_eq_right h0, ite_eq_right fun h => h0 h.1]
  have h1' : (mode k 1 ∈ flipSite (mode k 0) S) = (mode k 1 ∈ S) := by
    rw [mem_flipSite, ite_eq_right (mode_zero_ne_one k k).symm]
  rw [ite_eq_left h0]
  by_cases h1 : mode k 1 ∈ S
  swap
  · rw [ite_eq_right (h1' ▸ h1), mul_zero, ite_eq_right fun h => h1 h.2]
  have e0 : flipSite (mode k 0) S = S.erase (mode k 0) := by rw [flipSite, ite_eq_left h0]
  have hflip : flipSite (mode k 1) (flipSite (mode k 0) S) = removePair k S := by
    rw [flipSite, ite_eq_left (h1' ▸ h1), e0, removePair]
  have hsign : jwSign (mode k 1) (flipSite (mode k 0) S) = jwSign (mode k 0) S := by
    rw [jwSign_mode_one (by rw [e0]; exact Finset.notMem_erase _ _), jwSign_flipSite,
      ite_eq_right (lt_irrefl _), one_mul]
  rw [ite_eq_left (h1' ▸ h1), ite_eq_left ⟨h0, h1⟩, hsign, hflip, ← mul_assoc, jwSign_mul_self,
    one_mul]

theorem totalPairOp_mulVec (f : Finset (Fin (n * 2)) → ℂ) (S : Finset (Fin (n * 2))) :
    (totalPairOp n *ᵥ f) S = ∑ k ∈ emptyPairs S, f (addPair k S) := by
  rw [totalPairOp, sum_mulVec, Finset.sum_apply]
  simp only [pairOp_mulVec, Finset.sum_ite_mem, Finset.univ_inter]

theorem star_totalPairOp_mulVec (f : Finset (Fin (n * 2)) → ℂ) (S : Finset (Fin (n * 2))) :
    (star (totalPairOp n) *ᵥ f) S = ∑ k ∈ fullPairs S, f (removePair k S) := by
  rw [totalPairOp, star_sum, sum_mulVec, Finset.sum_apply]
  simp only [star_pairOp_mulVec, Finset.sum_ite_mem, Finset.univ_inter]

/-- **`‖B f‖² ≤ ∑ d (e + 1) |f|²`**, by the Cauchy–Schwarz inequality. -/
theorem sum_norm_sq_totalPairOp_le (f : Finset (Fin (n * 2)) → ℂ) :
    ∑ T, ‖(totalPairOp n *ᵥ f) T‖ ^ 2
      ≤ ∑ S, ((fullPairs S).card * ((emptyPairs S).card + 1) : ℝ) * ‖f S‖ ^ 2 := by
  have h1 : ∀ T, ‖(totalPairOp n *ᵥ f) T‖ ^ 2
      ≤ ∑ k ∈ emptyPairs T, ((emptyPairs (addPair k T)).card + 1 : ℝ) * ‖f (addPair k T)‖ ^ 2 := by
    intro T
    rw [totalPairOp_mulVec]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← card_emptyPairs_addPair hk]
    push_cast
    ring
  refine (Finset.sum_le_sum fun T _ => h1 T).trans_eq ?_
  -- a state `T` with an empty pair `k` is the same as a state `S = T + k` with a full pair `k`
  have h2 : ∀ S : Finset (Fin (n * 2)),
      ((fullPairs S).card * ((emptyPairs S).card + 1) : ℝ) * ‖f S‖ ^ 2
        = ∑ _k ∈ fullPairs S, ((emptyPairs S).card + 1 : ℝ) * ‖f S‖ ^ 2 := fun S => by
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  simp only [h2]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨addPair p.2 p.1, p.2⟩) (fun p _ => ⟨removePair p.2 p.1, p.2⟩)
    (fun p _ => ?_) (fun p _ => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p _ => rfl)
  · exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, mem_fullPairs_addPair _ _⟩
  · exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, mem_emptyPairs_removePair _ _⟩
  · exact Sigma.ext (removePair_addPair (Finset.mem_sigma.1 hp).2) HEq.rfl
  · exact Sigma.ext (addPair_removePair (Finset.mem_sigma.1 hp).2) HEq.rfl

/-! ### The exact ground state energy -/

/-- The energy `2 ξ M - G M (n - M + 1)` of `M` pairs. -/
def pairsEnergy (n : ℕ) (ξ G : ℝ) (M : ℕ) : ℝ := 2 * ξ * M - G * M * (n - M + 1)

/-- The smallest of the energies `pairsEnergy` over `M ≤ n`. -/
noncomputable def exactEnergy (n : ℕ) (ξ G : ℝ) : ℝ :=
  (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (pairsEnergy n ξ G)

theorem exactEnergy_le (ξ G : ℝ) (h : M ≤ n) : exactEnergy n ξ G ≤ pairsEnergy n ξ G M :=
  Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le h))

theorem exists_exactEnergy_eq (n : ℕ) (ξ G : ℝ) :
    ∃ M ≤ n, exactEnergy n ξ G = pairsEnergy n ξ G M := by
  obtain ⟨M, hM, h⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := n))
    (pairsEnergy n ξ G)
  exact ⟨M, Nat.le_of_lt_succ (Finset.mem_range.1 hM), h⟩

/-- Unpaired electrons do not lower the energy below `exactEnergy`. -/
private theorem exactEnergy_le_level (hG : 0 ≤ G) (ξ : ℝ) {d s : ℕ} (h : d + s ≤ n) :
    exactEnergy n ξ G ≤ ξ * (2 * d + s) - G * d * (n - d - s + 1) := by
  have hds : (d : ℝ) + s ≤ n := by exact_mod_cast h
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' s
  · refine (exactEnergy_le ξ G (M := d + t) (by omega)).trans ?_
    have ht : (0 : ℝ) ≤ t := t.cast_nonneg
    push_cast at hds ⊢
    have : 0 ≤ G * t * (n + 1 - t) := mul_nonneg (mul_nonneg hG ht) (by linarith)
    rw [pairsEnergy]
    push_cast
    linear_combination this
  · have h1 := exactEnergy_le (n := n) ξ G (M := d + t) (by omega)
    have h2 := exactEnergy_le (n := n) ξ G (M := d + t + 1) (by omega)
    have ht : (0 : ℝ) ≤ t := t.cast_nonneg
    push_cast at hds ⊢
    have h3 : 0 ≤ G * t * (n - t) := mul_nonneg (mul_nonneg hG ht) (by linarith)
    have h4 : 0 ≤ G * n := mul_nonneg hG n.cast_nonneg
    rw [pairsEnergy] at h1 h2
    push_cast at h1 h2
    linear_combination (h1 + h2) / 2 + h3 + h4 / 2

/-- The kinetic energy of equal energies is `ξ N`. -/
theorem kineticHamiltonian_const (ξ : ℝ) :
    kineticHamiltonian (fun _ : Fin n => ξ) = diagonal fun S => (ξ : ℂ) * S.card := by
  rw [kineticHamiltonian, ← Finset.smul_sum, ← numberOp, numberOp_eq_diagonal, ← diagonal_smul]
  congr 1

private theorem dotProduct_self_eq (f : Finset (Fin (n * 2)) → ℂ) :
    star f ⬝ᵥ f = ((∑ S, ‖f S‖ ^ 2 : ℝ) : ℂ) := by
  rw [ofReal_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Pi.star_apply, Complex.star_def, conj_mul', ofReal_pow]

/-- **The bound from below**: no state has an energy below `exactEnergy`. -/
theorem exactEnergy_le_quadraticForm (hG : 0 ≤ G) (ξ : ℝ) (f : Finset (Fin (n * 2)) → ℂ) :
    exactEnergy n ξ G * ∑ S, ‖f S‖ ^ 2
      ≤ (star f ⬝ᵥ (pairingHamiltonian (fun _ : Fin n => ξ) G *ᵥ f)).re := by
  have hkin : star f ⬝ᵥ (kineticHamiltonian (fun _ : Fin n => ξ) *ᵥ f)
      = ((∑ S, ξ * S.card * ‖f S‖ ^ 2 : ℝ) : ℂ) := by
    rw [kineticHamiltonian_const, ofReal_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Pi.star_apply, mulVec_diagonal, Complex.star_def, mul_left_comm, conj_mul']
    push_cast
    ring
  have hint : star f ⬝ᵥ ((star (totalPairOp n) * totalPairOp n) *ᵥ f)
      = ((∑ S, ‖(totalPairOp n *ᵥ f) S‖ ^ 2 : ℝ) : ℂ) := by
    rw [← dotProduct_self_eq, ← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose,
      star_mulVec]
  rw [pairingHamiltonian, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hkin, hint,
    smul_eq_mul, ← ofReal_mul, ← ofReal_sub, ofReal_re]
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sum_norm_sq_totalPairOp_le f) hG) _)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  have hc := card_add_card_emptyPairs S
  have hle := card_emptyPairs_add_card_fullPairs_le S
  set d := (fullPairs S).card with hd
  set e := (emptyPairs S).card with he
  have hl := exactEnergy_le_level hG ξ (n := n) (d := d) (s := n - d - e) (by omega)
  have hs : ((n - d - e : ℕ) : ℝ) = n - d - e := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hS : (S.card : ℝ) = n + d - e := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hc
  rw [hs] at hl
  rw [hS, ← mul_assoc G, ← sub_mul]
  refine mul_le_mul_of_nonneg_right (hl.trans_eq ?_) (sq_nonneg _)
  ring

/-- The uniform superposition of all states with `M` pairs and no unpaired electron. -/
def pairsState (n M : ℕ) : Finset (Fin (n * 2)) → ℂ := fun S =>
  if (emptyPairs S).card + (fullPairs S).card = n ∧ (fullPairs S).card = M then 1 else 0

private theorem emptyPairs_add_fullPairs_addPair {S : Finset (Fin (n * 2))} {k : Fin n}
    (h : k ∈ emptyPairs S) :
    (emptyPairs (addPair k S)).card + 1 = (emptyPairs S).card
      ∧ (fullPairs (addPair k S)).card = (fullPairs S).card + 1 := by
  refine ⟨card_emptyPairs_addPair h, ?_⟩
  have he : fullPairs (addPair k S) = insert k (fullPairs S) := by
    ext j
    rw [Finset.mem_insert, mem_fullPairs, mem_fullPairs, mem_addPair_iff, mem_addPair_iff]
    tauto
  rw [he, Finset.card_insert_of_notMem fun hf =>
    (mem_emptyPairs.1 h).1 (mem_fullPairs.1 hf).1]

private theorem totalPairOp_mulVec_pairsState (S : Finset (Fin (n * 2))) :
    (totalPairOp n *ᵥ pairsState n M) S
      = if (emptyPairs S).card + (fullPairs S).card = n ∧ (fullPairs S).card + 1 = M
        then ((emptyPairs S).card : ℂ) else 0 := by
  rw [totalPairOp_mulVec]
  have h : ∀ k ∈ emptyPairs S, pairsState n M (addPair k S)
      = if (emptyPairs S).card + (fullPairs S).card = n ∧ (fullPairs S).card + 1 = M
        then 1 else 0 := by
    intro k hk
    obtain ⟨h1, h2⟩ := emptyPairs_add_fullPairs_addPair hk
    have h3 : (emptyPairs (addPair k S)).card + (fullPairs (addPair k S)).card
        = (emptyPairs S).card + (fullPairs S).card := by omega
    rw [pairsState, h3, h2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The uniform superposition of the states of `M` pairs is an eigenvector of `B* B` with the
eigenvalue `M (n - M + 1)`. -/
theorem star_totalPairOp_mul_mulVec_pairsState (n M : ℕ) :
    (star (totalPairOp n) * totalPairOp n) *ᵥ pairsState n M
      = ((M * (n - M + 1) : ℝ) : ℂ) • pairsState n M := by
  funext S
  rw [← mulVec_mulVec, star_totalPairOp_mulVec, Pi.smul_apply, smul_eq_mul]
  have h : ∀ k ∈ fullPairs S, (totalPairOp n *ᵥ pairsState n M) (removePair k S)
      = if (emptyPairs S).card + (fullPairs S).card = n ∧ (fullPairs S).card = M
        then ((n - M + 1 : ℝ) : ℂ) else 0 := by
    intro k hk
    obtain ⟨h1, h2⟩ := emptyPairs_add_fullPairs_addPair (mem_emptyPairs_removePair S k)
    rw [addPair_removePair hk] at h1 h2
    have h3 : (emptyPairs (removePair k S)).card + (fullPairs (removePair k S)).card
        = (emptyPairs S).card + (fullPairs S).card := by omega
    rw [totalPairOp_mulVec_pairsState, h3, ← h2]
    by_cases hc : (emptyPairs S).card + (fullPairs S).card = n ∧ (fullPairs S).card = M
    · have h4 : (emptyPairs (removePair k S)).card + M = n + 1 := by omega
      have h5 : ((emptyPairs (removePair k S)).card : ℝ) = n - M + 1 := by
        have : ((emptyPairs (removePair k S)).card : ℝ) + M = n + 1 := by exact_mod_cast h4
        linarith
      rw [ite_eq_left hc, ite_eq_left hc, ← h5, ofReal_natCast]
    · rw [ite_eq_right hc, ite_eq_right hc]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, pairsState]
  split_ifs with hc
  · rw [hc.2]
    push_cast
    ring
  · rw [mul_zero, mul_zero]

/-- The state of `M` pairs is an eigenvector of the pairing Hamiltonian. -/
theorem pairingHamiltonian_mulVec_pairsState (ξ G : ℝ) (M : ℕ) :
    pairingHamiltonian (fun _ : Fin n => ξ) G *ᵥ pairsState n M
      = (pairsEnergy n ξ G M : ℂ) • pairsState n M := by
  have hkin : kineticHamiltonian (fun _ : Fin n => ξ) *ᵥ pairsState n M
      = ((2 * ξ * M : ℝ) : ℂ) • pairsState n M := by
    funext S
    rw [kineticHamiltonian_const, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, pairsState]
    split_ifs with hc
    · have h : S.card = 2 * M := by
        have := card_add_card_emptyPairs S
        omega
      rw [h]
      push_cast
      ring
    · rw [mul_zero, mul_zero]
  rw [pairingHamiltonian, sub_mulVec, smul_mulVec, hkin,
    star_totalPairOp_mul_mulVec_pairsState, smul_smul, ← sub_smul, pairsEnergy]
  push_cast
  ring_nf

theorem pairsState_ne_zero (h : M ≤ n) : pairsState n M ≠ 0 := by
  -- the states with momentum label below `M` are occupied
  set S : Finset (Fin (n * 2)) := Finset.univ.filter fun m => (m : ℕ) < 2 * M with hS
  have hmem : ∀ (k : Fin n) (σ : Fin 2), mode k σ ∈ S ↔ (k : ℕ) < M := by
    intro k σ
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, mode, finProdFinEquiv_apply_val]
    omega
  have hf : fullPairs S = Finset.univ.filter fun k : Fin n => (k : ℕ) < M := by
    ext k
    simp [mem_fullPairs, hmem]
  have he : emptyPairs S = Finset.univ.filter fun k : Fin n => ¬(k : ℕ) < M := by
    ext k
    simp [mem_emptyPairs, hmem]
  have hcard : (Finset.univ.filter fun k : Fin n => (k : ℕ) < M).card = M := by
    rw [Fin.card_filter_val_lt, min_eq_right h]
  intro h0
  have hS1 : pairsState n M S = 1 := by
    rw [pairsState, ite_eq_left]
    refine ⟨?_, by rw [hf, hcard]⟩
    rw [he, hf, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  rw [h0, Pi.zero_apply] at hS1
  exact zero_ne_one hS1

/-- **The exact ground state energy** of the pairing Hamiltonian with equal energies is
`min_{M ≤ n} (2 ξ M - G M (n - M + 1))`: it is its smallest eigenvalue. -/
theorem isLeast_eigenvalues_pairingHamiltonian (hG : 0 ≤ G) (n : ℕ) (ξ : ℝ) :
    IsLeast {E : ℝ | ∃ f ≠ 0, pairingHamiltonian (fun _ : Fin n => ξ) G *ᵥ f = (E : ℂ) • f}
      (exactEnergy n ξ G) := by
  constructor
  · obtain ⟨M, hM, h⟩ := exists_exactEnergy_eq n ξ G
    refine ⟨pairsState n M, pairsState_ne_zero hM, ?_⟩
    rw [h, pairingHamiltonian_mulVec_pairsState]
  · rintro E ⟨f, hf, h⟩
    have h1 := exactEnergy_le_quadraticForm hG ξ f
    rw [h, dotProduct_smul, dotProduct_self_eq, smul_eq_mul, ← ofReal_mul, ofReal_re] at h1
    obtain ⟨S, hS⟩ := Function.ne_iff.1 hf
    have hpos : 0 < ∑ S, ‖f S‖ ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨S, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hS) 2⟩
    exact le_of_mul_le_mul_right h1 hpos

/-! ### Comparison with the mean-field approximation -/

/-- The smallest ground state energy `levelEnergy ∅` of the mean-field Hamiltonians `H_Δ`. -/
noncomputable def meanFieldEnergy (n : ℕ) (ξ G : ℝ) : ℝ :=
  ⨅ Δ : ℂ, levelEnergy (fun _ : Fin n => ξ) G Δ ∅

/-- The exact ground state energy lies below that of every mean-field Hamiltonian. -/
theorem exactEnergy_le_levelEnergy (hG : 0 < G) (n : ℕ) (ξ : ℝ) (Δ : ℂ) :
    exactEnergy n ξ G ≤ levelEnergy (fun _ : Fin n => ξ) G Δ ∅ := by
  set g := groundState (fun _ : Fin n => ξ) Δ with hg
  have hmf := meanFieldHamiltonian_mulVec_groundState (fun _ : Fin n => ξ) G Δ
  have hpsd := (posSemidef_meanField_sub_pairing hG (fun _ : Fin n => ξ) Δ).re_dotProduct_nonneg g
  rw [sub_mulVec, dotProduct_sub, hmf, ← hg, dotProduct_smul, dotProduct_self_eq, smul_eq_mul,
    ← ofReal_mul, map_sub, sub_nonneg] at hpsd
  have h := (exactEnergy_le_quadraticForm hG.le ξ g).trans hpsd
  replace h : exactEnergy n ξ G * ∑ S, ‖g S‖ ^ 2
      ≤ levelEnergy (fun _ : Fin n => ξ) G Δ ∅ * ∑ S, ‖g S‖ ^ 2 := h.trans_eq (ofReal_re _)
  refine le_of_mul_le_mul_right h (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_)
  intro h0
  -- the mean-field ground state is not zero
  have hz : g = 0 := by
    funext S
    have := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => sq_nonneg ‖g S‖).1 h0.symm S
      (Finset.mem_univ _)
    exact norm_eq_zero.1 (eq_zero_of_pow_eq_zero this)
  have h1 := congrArg (star (bogoliubovUnitary (fun _ : Fin n => ξ) Δ) *ᵥ ·) hz
  simp only [hg, groundState, mulVec_mulVec, mulVec_zero,
    Unitary.star_mul_self_of_mem (bogoliubovUnitary_mem_unitary _ Δ), one_mulVec] at h1
  have h2 := congrFun h1 ∅
  rw [Pi.single_eq_same, Pi.zero_apply] at h2
  exact one_ne_zero h2

theorem exactEnergy_le_meanFieldEnergy (hG : 0 < G) (n : ℕ) (ξ : ℝ) :
    exactEnergy n ξ G ≤ meanFieldEnergy n ξ G :=
  le_ciInf (exactEnergy_le_levelEnergy hG n ξ)

/-- **The mean-field energy is at most `G n` above the exact one.** -/
theorem meanFieldEnergy_sub_exactEnergy_le (hG : 0 < G) (n : ℕ) (ξ : ℝ) :
    meanFieldEnergy n ξ G - exactEnergy n ξ G ≤ G * n := by
  obtain ⟨M, hM, hex⟩ := exists_exactEnergy_eq n ξ G
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast hM
  set P : ℝ := M * (n - M) with hP
  have hP0 : 0 ≤ P := mul_nonneg M.cast_nonneg (sub_nonneg.2 hMn)
  -- the trial value `Δ = G √(M (n - M))`
  set Δ : ℂ := ((G * √P : ℝ) : ℂ) with hΔ
  have hbdd : BddBelow (Set.range fun Δ : ℂ => levelEnergy (fun _ : Fin n => ξ) G Δ ∅) :=
    ⟨exactEnergy n ξ G, Set.forall_mem_range.2 (exactEnergy_le_levelEnergy hG n ξ)⟩
  have hn : ‖Δ‖ ^ 2 = G ^ 2 * P := by
    rw [hΔ, norm_real, Real.norm_of_nonneg (mul_nonneg hG.le (Real.sqrt_nonneg _)), mul_pow,
      Real.sq_sqrt hP0]
  have hlevel : levelEnergy (fun _ : Fin n => ξ) G Δ ∅
      = G * P + n * ξ - n * √(ξ ^ 2 + G ^ 2 * P) := by
    have h : G ^ 2 * P / G = G * P := by
      have := hG.ne'
      field_simp
    rw [levelEnergy_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      quasiEnergy, hn, h]
    ring
  have hkey : 2 * G * P + ξ * (n - 2 * M) ≤ n * √(ξ ^ 2 + G ^ 2 * P) := by
    have h : (n * √(ξ ^ 2 + G ^ 2 * P)) ^ 2
        = (2 * G * P + ξ * (n - 2 * M)) ^ 2 + P * (2 * ξ - G * (n - 2 * M)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hP]
      ring
    have h2 : 0 ≤ P * (2 * ξ - G * (n - 2 * M)) ^ 2 := mul_nonneg hP0 (sq_nonneg _)
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith)
      (mul_nonneg n.cast_nonneg (Real.sqrt_nonneg _)))
  have h := ciInf_le hbdd Δ
  rw [hlevel] at h
  have h2 : 0 ≤ G * (n - M) := mul_nonneg hG.le (sub_nonneg.2 hMn)
  have hex' : exactEnergy n ξ G = 2 * ξ * M - G * P - G * M := by
    rw [hex, pairsEnergy, hP]
    ring
  rw [meanFieldEnergy, hex']
  linear_combination h + hkey + h2

/-- **The mean-field approximation is exact per pair of states in the limit**: with `g = G n`
fixed, the difference of the ground state energies divided by `n` tends to zero. -/
theorem tendsto_meanFieldEnergy_sub_exactEnergy {g : ℝ} (hg : 0 < g) (ξ : ℝ) :
    Tendsto (fun n : ℕ => (meanFieldEnergy n ξ (g / n) - exactEnergy n ξ (g / n)) / n)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat g) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hG : 0 < g / n := div_pos hg (Nat.cast_pos.2 hn)
    exact div_nonneg (sub_nonneg.2 (exactEnergy_le_meanFieldEnergy hG n ξ)) n.cast_nonneg
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h := meanFieldEnergy_sub_exactEnergy_le (div_pos hg hn') n ξ
    rw [div_mul_cancel₀ _ hn'.ne'] at h
    exact div_le_div_of_nonneg_right h hn'.le

end PhysicsMath.CondensedMatter.Superconductivity.BCS
