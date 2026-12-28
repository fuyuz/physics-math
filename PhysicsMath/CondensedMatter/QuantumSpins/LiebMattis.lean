module

public import PhysicsMath.CondensedMatter.QuantumSpins.GroundState
public import PhysicsMath.CondensedMatter.QuantumSpins.LiebSchultzMattis
public import PhysicsMath.CondensedMatter.QuantumSpins.Marshall
public import PhysicsMath.CondensedMatter.QuantumSpins.SublatticeSinglet

/-!
# The theorem of Lieb and Mattis

The Heisenberg antiferromagnet on a connected lattice that consists of two sublattices of equal
size, with couplings only between them, has exactly one ground state. It is a singlet and its
coefficients have the signs of Marshall. For the ring of even length this supplies the uniqueness
that the theorem of Lieb, Schultz and Mattis assumes, so that the gap of the half-odd-integer
chain is at most `2π² J s (s+1) / L` without further assumptions.

## Physical assumptions
None beyond the postulates of quantum mechanics; the Hamiltonian describes the system.

## Main results
- `liebMattis`: a unique ground state, which is a singlet and obeys Marshall's sign rule
- `chain_gap`: the gap of the antiferromagnetic chain of half-odd-integer spins

## Not covered
Sublattices of different size, for which the ground states form a multiplet of total spin
`s ||A| - |B||`.

## References
- E. Lieb, D. Mattis, J. Math. Phys. 3, 749 (1962)
- W. Marshall, Proc. R. Soc. A 232, 48 (1955)
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), ch. 2
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ} {J : Λ → Λ → ℝ} {A : Finset Λ}

/-! ### Singlets and the sector of `S^z = 0` -/

/-- A state with total spin zero is annihilated by all three components of the total spin. -/
private theorem totalSpin_mulVec_of_singlet {v : Config (fun _ : Λ => Fin (n + 1)) → ℂ}
    (h : totalSpinSq n univ *ᵥ v = 0) (a : Fin 3) : totalSpin n univ a *ᵥ v = 0 := by
  have hsum : (∑ b, totalSpin n univ b * totalSpin n univ b) *ᵥ v = 0 := h
  have hpos : ∀ b ∈ univ, (totalSpin n univ b * totalSpin n univ b : SpinOp Λ n).PosSemidef := by
    intro b _
    have h := posSemidef_conjTranspose_mul_self (totalSpin n (univ : Finset Λ) b)
    rwa [(isHermitian_totalSpin n univ b).eq] at h
  have h1 := mulVec_eq_zero_of_sum_posSemidef hpos hsum (mem_univ a)
  have h2 := congrArg (star v ⬝ᵥ ·) h1
  rw [dotProduct_zero, ← mulVec_mulVec, dotProduct_mulVec] at h2
  nth_rewrite 1 [← (isHermitian_totalSpin n (univ : Finset Λ) a).eq] at h2
  rw [← star_mulVec, dotProduct_star_self_eq_zero] at h2
  exact h2

/-- `S^z` is `K - ∑ σ_x` if the two sublattices have `K` units each. -/
private theorem totalSpin_two_mulVec_apply {K : ℕ} (hK : (Fintype.card Λ : ℝ) * (n / 2) = K)
    (v : Config (fun _ : Λ => Fin (n + 1)) → ℂ) (σ : Config fun _ : Λ => Fin (n + 1)) :
    (totalSpin n univ 2 *ᵥ v) σ = (((K : ℝ) - sectorSum σ : ℝ) : ℂ) * v σ := by
  rw [totalSpin_two_eq_diagonal, mulVec_diagonal, ← Complex.ofReal_sum, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, hK, sectorSum, Nat.cast_sum]

/-- The states with `S^z = 0` are those of the sector `K`. -/
private theorem totalSpin_two_mulVec_eq_zero_iff {K : ℕ}
    (hK : (Fintype.card Λ : ℝ) * (n / 2) = K) (v : Config (fun _ : Λ => Fin (n + 1)) → ℂ) :
    totalSpin n univ 2 *ᵥ v = 0 ↔ ∀ σ, sectorSum σ ≠ K → v σ = 0 := by
  rw [funext_iff]
  refine forall_congr' fun σ => ?_
  rw [totalSpin_two_mulVec_apply hK, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero,
    sub_eq_zero, Nat.cast_inj, eq_comm, or_iff_not_imp_left]

/-! ### The ground state of the sector is a singlet -/

/-- The couplings between all pairs of the two sublattices. -/
private def completeBipartite (A : Finset Λ) (x y : Λ) : ℝ := if x ∈ A ∧ y ∉ A then 1 else 0

omit [Fintype Λ] in
private theorem completeBipartite_nonneg (x y : Λ) : 0 ≤ completeBipartite A x y := by
  unfold completeBipartite
  split_ifs <;> norm_num

omit [Fintype Λ] in
private theorem completeBipartite_bip (x y : Λ) (h : completeBipartite A x y ≠ 0) :
    x ∈ A ↔ y ∉ A := by
  unfold completeBipartite at h
  split_ifs at h with h'
  · exact iff_of_true h'.1 h'.2
  · exact absurd rfl h

private theorem completeBipartite_preconnected (h1 : A.Nonempty) (h2 : Aᶜ.Nonempty) :
    (couplingGraph (completeBipartite A)).Preconnected := by
  have hadj : ∀ x y, x ∈ A → y ∉ A → (couplingGraph (completeBipartite A)).Adj x y := by
    intro x y hx hy
    exact ⟨fun e => hy (e ▸ hx), Or.inl (by simp [completeBipartite, hx, hy])⟩
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  rw [mem_compl] at hb
  have h : ∀ x, (couplingGraph (completeBipartite A)).Reachable x a := by
    intro x
    by_cases hx : x ∈ A
    · exact ((hadj x b hx hb).reachable).trans (hadj a b ha hb).symm.reachable
    · exact (hadj a x ha hx).symm.reachable
  exact fun x y => (h x).trans (h y).symm

/-- The Hamiltonian of the complete bipartite lattice in terms of the total spins. -/
private theorem two_smul_heisenberg_completeBipartite :
    (2 : ℂ) • heisenberg n (completeBipartite A)
      = totalSpinSq n univ - totalSpinSq n A - totalSpinSq n Aᶜ := by
  have h : heisenberg n (completeBipartite A) = ∑ x ∈ A, ∑ y ∈ Aᶜ, spinDot n x y := by
    have h1 : ∀ x y, (completeBipartite A x y : ℂ) • spinDot n x y
        = if x ∈ A then (if y ∈ Aᶜ then spinDot n x y else 0) else 0 := by
      intro x y
      unfold completeBipartite
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]
    simp only [heisenberg, h1, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  have h' : ∑ x ∈ Aᶜ, ∑ y ∈ A, spinDot n x y = ∑ x ∈ A, ∑ y ∈ Aᶜ, spinDot n x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => spinDot_comm n _ _
  rw [h, totalSpinSq_eq_sum, totalSpinSq_eq_sum, totalSpinSq_eq_sum]
  simp only [← sum_add_sum_compl A, sum_add_distrib]
  rw [h']
  module

/-- **The lowest state of the sector `S^z = 0` is a singlet.** It has a positive overlap with the
ground state of the complete bipartite lattice, which is the singlet of the two sublattice
spins. -/
private theorem totalSpinSq_mulVec_sectorGroundState [Nonempty Λ]
    (hA : Aᶜ.card = A.card) (hK : (Fintype.card Λ : ℝ) * (n / 2) = (A.card * n : ℕ)) {E : ℝ}
    {ψ : Config (fun _ : Λ => Fin (n + 1)) → ℂ}
    (hψ : IsSectorGroundState (heisenberg n J) A (A.card * n) E ψ)
    (hk : ∃ σ : Config fun _ : Λ => Fin (n + 1), sectorSum σ = A.card * n) :
    totalSpinSq n univ *ᵥ ψ = 0 := by
  have hne : A.Nonempty ∧ Aᶜ.Nonempty := by
    have h := card_add_card_compl A
    have := Fintype.card_pos (α := Λ)
    rw [← card_pos, ← card_pos]
    omega
  obtain ⟨E', ψ', hψ'⟩ := exists_sectorGroundState (J := completeBipartite A) (A := A)
    (fun x y _ => completeBipartite_nonneg x y) (fun x y _ => completeBipartite_bip x y)
    (completeBipartite_preconnected hne.1 hne.2) hk
  obtain ⟨φ, hφ0, hφA, hφB, hφ, hφz⟩ := exists_sublatticeSinglet n hA
  set a : ℝ := A.card * (n / 2) with ha
  have hsupp := (totalSpin_two_mulVec_eq_zero_iff hK φ).1 hφz
  -- the singlet is the ground state of the complete bipartite lattice
  have hH : heisenberg n (completeBipartite A) *ᵥ φ = ((-(a * (a + 1)) : ℝ) : ℂ) • φ := by
    have h := congrArg (· *ᵥ φ) (two_smul_heisenberg_completeBipartite (n := n) (A := A))
    simp only [smul_mulVec, sub_mulVec, hφ, hφA, hφB, zero_sub] at h
    refine smul_right_injective _ (two_ne_zero' ℂ) (h.trans ?_)
    simp only [Complex.ofReal_neg]
    module
  have hlow : (heisenberg n (completeBipartite A)
      - ((-(a * (a + 1)) : ℝ) : ℂ) • 1).PosSemidef := by
    have hsq : (totalSpinSq n (univ : Finset Λ)).PosSemidef := by
      refine posSemidef_sum univ fun b _ => ?_
      have h := posSemidef_conjTranspose_mul_self (totalSpin n (univ : Finset Λ) b)
      rwa [(isHermitian_totalSpin n univ b).eq] at h
    have h := (hsq.add (posSemidef_totalSpinSq n A)).add (posSemidef_totalSpinSq n Aᶜ)
    rw [hA, ← ha] at h
    have hid : heisenberg n (completeBipartite A) - ((-(a * (a + 1)) : ℝ) : ℂ) • 1
        = (2⁻¹ : ℂ) • (totalSpinSq n univ
          + (((a * (a + 1) : ℝ) : ℂ) • 1 - totalSpinSq n A)
          + (((a * (a + 1) : ℝ) : ℂ) • 1 - totalSpinSq n Aᶜ)) := by
      have h2 : heisenberg n (completeBipartite A) = (2⁻¹ : ℂ)
          • (totalSpinSq n univ - totalSpinSq n A - totalSpinSq n Aᶜ) := by
        rw [← two_smul_heisenberg_completeBipartite, inv_smul_smul₀ two_ne_zero]
      rw [h2, Complex.ofReal_neg]
      module
    rw [hid]
    have h4 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
    exact h.smul (h4 ▸ Complex.zero_le_real.2 (inv_nonneg.2 zero_le_two))
  have hE' : E' = -(a * (a + 1)) := by
    have hψ'0 : ψ' ≠ 0 := by
      intro h0
      obtain ⟨σ, hσ⟩ := hk
      have := hψ'.sign σ hσ
      rw [h0, Pi.zero_apply, mul_zero] at this
      exact lt_irrefl _ this
    obtain ⟨r, hr, hφr⟩ := exists_pos_star_dotProduct_self hφ0
    obtain ⟨t, ht, hψt⟩ := exists_pos_star_dotProduct_self hψ'0
    have h1 := hψ'.lowest φ hsupp
    rw [hH, dotProduct_smul, smul_eq_mul, hφr, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.real_le_real] at h1
    have h2 := hlow.dotProduct_mulVec_nonneg ψ'
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, hψ'.eigen, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hψt, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.zero_le_real, ← sub_mul] at h2
    have h3 := le_of_mul_le_mul_right h1 hr
    have h4 := nonneg_of_mul_nonneg_left h2 ht
    linarith
  obtain ⟨c, hc⟩ := hψ'.unique φ hsupp (by rw [hE', hH])
  have hc0 : c ≠ 0 := fun h => hφ0 (by rw [hc, h, zero_smul])
  have hsing : totalSpinSq n univ *ᵥ ψ' = 0 := by
    rw [hc, mulVec_smul] at hφ
    exact (smul_eq_zero.1 hφ).resolve_left hc0
  -- the ground state of the sector is an eigenvector of the square of the total spin
  have hcomm : ∀ M : SpinOp Λ n, (∀ b, Commute (totalSpin n univ b) M) →
      Commute (totalSpinSq n univ) M := fun M h =>
    Commute.sum_left _ _ _ fun b _ => (h b).mul_left (h b)
  have hz : totalSpin n univ 2 *ᵥ (totalSpinSq n univ *ᵥ ψ) = 0 := by
    have h : Commute (totalSpinSq n univ) (totalSpin n (univ : Finset Λ) 2) := by
      have hdot : ∀ x y : Λ, Commute (totalSpin n univ 2) (spinDot n x y) := fun x y =>
        totalSpin_commute_spinDot n 2 x y
      rw [totalSpinSq_eq_sum]
      exact Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => (hdot x y).symm
    rw [mulVec_mulVec, ← h.eq, ← mulVec_mulVec,
      (totalSpin_two_mulVec_eq_zero_iff hK ψ).2 hψ.support, mulVec_zero]
  obtain ⟨μ, hμ⟩ := hψ.unique _ ((totalSpin_two_mulVec_eq_zero_iff hK _).1 hz) (by
    rw [mulVec_mulVec, ← (hcomm _ fun b => totalSpin_commute_heisenberg n J b).eq,
      ← mulVec_mulVec, hψ.eigen, mulVec_smul])
  have hover : 0 < star ψ' ⬝ᵥ ψ := by
    have hterm : ∀ σ, sectorSum σ = A.card * n → 0 < star (ψ' σ) * ψ σ := by
      intro σ hσ
      have h1 := hψ'.sign σ hσ
      have h2 := hψ.sign σ hσ
      have h3 := mul_pos (star_pos_iff.2 h1) h2
      rwa [star_mul', star_marshallSign, mul_mul_mul_comm, marshallSign_mul_self, one_mul] at h3
    obtain ⟨σ, hσ⟩ := hk
    refine sum_pos' (fun τ _ => ?_) ⟨σ, mem_univ σ, hterm σ hσ⟩
    by_cases h : sectorSum τ = A.card * n
    · exact (hterm τ h).le
    · rw [hψ.support τ h, mul_zero]
  have h0 : star ψ' ⬝ᵥ (totalSpinSq n univ *ᵥ ψ) = 0 := by
    rw [dotProduct_mulVec, ← (isHermitian_totalSpinSq n univ).eq, ← star_mulVec, hsing,
      star_zero, zero_dotProduct]
  rw [hμ, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h0
  rw [hμ, h0.resolve_right hover.ne', zero_smul]

/-! ### All other sectors -/

/-- A state with `S^z = m ≠ 0` can be moved towards `S^z = 0`: the ladder operator in that
direction does not annihilate it. -/
private theorem ladder_mulVec_ne_zero {w : Config (fun _ : Λ => Fin (n + 1)) → ℂ} {m e : ℝ}
    (he : e ^ 2 = 1) (hem : e * m < 0) (hw : w ≠ 0)
    (hz : totalSpin n univ 2 *ᵥ w = (m : ℂ) • w) :
    (totalSpin n univ 0 + (Complex.I * e) • totalSpin n univ 1) *ᵥ w ≠ 0 := by
  intro h
  set X := totalSpin n (univ : Finset Λ) 0 with hX
  set Y := totalSpin n (univ : Finset Λ) 1 with hY
  set Z := totalSpin n (univ : Finset Λ) 2 with hZ
  have hcomm : X * Y - Y * X = Complex.I • Z := totalSpin_lie₀₁ n univ
  have he' : (e : ℂ) * e = 1 := by rw [← Complex.ofReal_mul, ← sq, he, Complex.ofReal_one]
  have hprod : (X - (Complex.I * e) • Y) * (X + (Complex.I * e) • Y)
      = X * X + Y * Y - (e : ℂ) • Z := by
    have h1 : (X - (Complex.I * e) • Y) * (X + (Complex.I * e) • Y)
        = X * X + Y * Y + (Complex.I * e) • (X * Y - Y * X) := by
      have h2 : (Complex.I * e) * (Complex.I * e) = -1 := by
        linear_combination (e : ℂ) * e * Complex.I_sq - he'
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h2, neg_one_smul,
        smul_sub]
      abel
    have h3 : (Complex.I * e) * Complex.I = -e := by
      linear_combination (e : ℂ) * Complex.I_sq
    rw [h1, hcomm, smul_smul, h3, neg_smul, ← sub_eq_add_neg]
  have h0 := congrArg (fun u => star w ⬝ᵥ ((X - (Complex.I * e) • Y) *ᵥ u)) h
  rw [mulVec_zero, dotProduct_zero, mulVec_mulVec, hprod, sub_mulVec, add_mulVec, smul_mulVec,
    hz, smul_smul] at h0
  have hsq : ∀ M : SpinOp Λ n, M.IsHermitian → 0 ≤ star w ⬝ᵥ ((M * M) *ᵥ w) := by
    intro M hM
    have h := (posSemidef_conjTranspose_mul_self M).dotProduct_mulVec_nonneg w
    rwa [hM.eq] at h
  have h1 := add_nonneg (hsq X (isHermitian_totalSpin n _ 0))
    (hsq Y (isHermitian_totalSpin n _ 1))
  rw [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, sub_eq_zero] at h0
  rw [h0] at h1
  obtain ⟨r, hr, hwr⟩ := exists_pos_star_dotProduct_self hw
  rw [hwr, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.zero_le_real] at h1
  exact (nonneg_of_mul_nonneg_left h1 hr).not_gt hem

/-- The ladder operator `S^x + i e S^y` changes `S^z` by `e = ±1`. -/
private theorem totalSpin_two_mulVec_ladder {w : Config (fun _ : Λ => Fin (n + 1)) → ℂ}
    {m e : ℝ} (he : e ^ 2 = 1) (hz : totalSpin n univ 2 *ᵥ w = (m : ℂ) • w) :
    totalSpin n univ 2 *ᵥ ((totalSpin n univ 0 + (Complex.I * e) • totalSpin n univ 1) *ᵥ w)
      = ((m + e : ℝ) : ℂ)
        • ((totalSpin n univ 0 + (Complex.I * e) • totalSpin n univ 1) *ᵥ w) := by
  set X := totalSpin n (univ : Finset Λ) 0 with hX
  set Y := totalSpin n (univ : Finset Λ) 1 with hY
  set Z := totalSpin n (univ : Finset Λ) 2 with hZ
  have h20 : Z * X - X * Z = Complex.I • Y := totalSpin_lie₂₀ n univ
  have h12 : Y * Z - Z * Y = Complex.I • X := totalSpin_lie₁₂ n univ
  have he' : (e : ℂ) * e = 1 := by rw [← Complex.ofReal_mul, ← sq, he, Complex.ofReal_one]
  have hcomm : Z * (X + (Complex.I * e) • Y)
      = (X + (Complex.I * e) • Y) * Z + (e : ℂ) • (X + (Complex.I * e) • Y) := by
    have hZX : Z * X = X * Z + Complex.I • Y := by rw [← h20, add_sub_cancel]
    have hZY : Z * Y = Y * Z - Complex.I • X := by rw [← h12, sub_sub_cancel]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hZX, hZY, smul_sub, smul_add, smul_smul,
      smul_smul]
    have h1 : (Complex.I * e) * Complex.I = -e := by linear_combination (e : ℂ) * Complex.I_sq
    have h2 : (e : ℂ) * (Complex.I * e) = Complex.I := by linear_combination Complex.I * he'
    rw [h1, h2]
    module
  rw [mulVec_mulVec, hcomm, add_mulVec, ← mulVec_mulVec, hz, mulVec_smul, smul_mulVec,
    Complex.ofReal_add, add_smul]

/-- A state with `S^z = e d`, `d ≥ 0`, of the energy `E` is moved by `d` steps to a nonzero state
with `S^z = 0` and the same energy. -/
private theorem exists_ladder_to_zero {H : SpinOp Λ n} (hH : ∀ a, Commute (totalSpin n univ a) H)
    {E e : ℝ} (he : e ^ 2 = 1) (d : ℕ) {w : Config (fun _ : Λ => Fin (n + 1)) → ℂ} (hw : w ≠ 0)
    (hE : H *ᵥ w = (E : ℂ) • w) (hz : totalSpin n univ 2 *ᵥ w = ((e * d : ℝ) : ℂ) • w) :
    ∃ u, u ≠ 0 ∧ H *ᵥ u = (E : ℂ) • u ∧ totalSpin n univ 2 *ᵥ u = 0
      ∧ u = ((totalSpin n univ 0 - (Complex.I * e) • totalSpin n univ 1) ^ d) *ᵥ w := by
  induction d generalizing w with
  | zero =>
    refine ⟨w, hw, hE, ?_, by rw [pow_zero, one_mulVec]⟩
    rw [hz, Nat.cast_zero, mul_zero, Complex.ofReal_zero, zero_smul]
  | succ d ih =>
    set L := totalSpin n (univ : Finset Λ) 0 - (Complex.I * e) • totalSpin n univ 1 with hL
    have hL' : L = totalSpin n univ 0 + (Complex.I * ((-e : ℝ) : ℂ)) • totalSpin n univ 1 := by
      rw [hL, Complex.ofReal_neg, mul_neg, neg_smul, ← sub_eq_add_neg]
    have he' : (-e) ^ 2 = 1 := by rw [neg_sq, he]
    have h0 : L *ᵥ w ≠ 0 := by
      rw [hL']
      refine ladder_mulVec_ne_zero he' ?_ hw hz
      have : -e * (e * ((d + 1 : ℕ) : ℝ)) = -((d : ℝ) + 1) := by
        rw [Nat.cast_add_one]
        linear_combination -((d : ℝ) + 1) * he
      rw [this]
      exact neg_neg_of_pos (by positivity)
    have hzL : totalSpin n univ 2 *ᵥ (L *ᵥ w) = ((e * d : ℝ) : ℂ) • (L *ᵥ w) := by
      rw [hL']
      refine (totalSpin_two_mulVec_ladder he' hz).trans ?_
      rw [show e * ((d + 1 : ℕ) : ℝ) + -e = e * d by rw [Nat.cast_add_one]; ring]
    have hEL : H *ᵥ (L *ᵥ w) = (E : ℂ) • (L *ᵥ w) := by
      have hc : Commute L H := (hH 0).sub_left ((hH 1).smul_left _)
      rw [mulVec_mulVec, ← hc.eq, ← mulVec_mulVec, hE, mulVec_smul]
    obtain ⟨u, hu, hEu, hzu, huw⟩ := ih h0 hEL hzL
    exact ⟨u, hu, hEu, hzu, by rw [huw, mulVec_mulVec, ← pow_succ]⟩

/-! ### The theorem -/

/-- A state of energy at most `E` with a definite `S^z` lies in the sector `S^z = 0` and has the
energy `E`. -/
private theorem eq_energy_of_sector {K : ℕ} (hK : (Fintype.card Λ : ℝ) * (n / 2) = K)
    {H : SpinOp Λ n} (hH : ∀ a, Commute (totalSpin n univ a) H) {E E' : ℝ}
    {ψ : Config (fun _ : Λ => Fin (n + 1)) → ℂ} (hψ : IsSectorGroundState H A K E ψ)
    (hsing : totalSpinSq n univ *ᵥ ψ = 0) (hE' : E' ≤ E) {k : ℕ}
    {w : Config (fun _ : Λ => Fin (n + 1)) → ℂ} (hw : w ≠ 0)
    (hsupp : ∀ σ, sectorSum σ ≠ k → w σ = 0) (hHw : H *ᵥ w = (E' : ℂ) • w) :
    E' = E ∧ k = K := by
  -- `S^z = e d` with `e = ±1` and `d = |K - k|`
  obtain ⟨e, d, he, hed, hd⟩ : ∃ (e : ℝ) (d : ℕ), e ^ 2 = 1 ∧ (K : ℝ) - k = e * d
      ∧ (d = 0 → k = K) := by
    rcases le_total k K with h | h
    · exact ⟨1, K - k, one_pow 2, by rw [one_mul, Nat.cast_sub h], by omega⟩
    · exact ⟨-1, k - K, by norm_num, by rw [neg_one_mul, Nat.cast_sub h, neg_sub], by omega⟩
  have hz : totalSpin n univ 2 *ᵥ w = ((e * d : ℝ) : ℂ) • w := by
    funext σ
    rw [totalSpin_two_mulVec_apply hK, Pi.smul_apply, smul_eq_mul, ← hed]
    rcases eq_or_ne (sectorSum σ) k with h | h
    · rw [h]
    · rw [hsupp σ h, mul_zero, mul_zero]
  have hlevel : ∀ u, u ≠ 0 → H *ᵥ u = (E' : ℂ) • u → totalSpin n univ 2 *ᵥ u = 0 →
      E' = E ∧ ∃ c : ℂ, c ≠ 0 ∧ u = c • ψ := by
    intro u hu hHu hzu
    have hus := (totalSpin_two_mulVec_eq_zero_iff hK u).1 hzu
    have h := hψ.lowest u hus
    rw [hHu, dotProduct_smul, smul_eq_mul] at h
    have h' : (E : ℂ) ≤ E' := le_of_mul_le_mul_right h (dotProduct_star_self_pos_iff.2 hu)
    rw [Complex.real_le_real] at h'
    have hEE : E' = E := le_antisymm hE' h'
    obtain ⟨c, hc⟩ := hψ.unique u hus (hEE ▸ hHu)
    exact ⟨hEE, c, fun h0 => hu (by rw [hc, h0, zero_smul]), hc⟩
  obtain ⟨u, hu, hHu, hzu, huw⟩ := exists_ladder_to_zero hH he d hw hHw hz
  obtain ⟨hEE, c, hc0, hc⟩ := hlevel u hu hHu hzu
  refine ⟨hEE, hd (by
    by_contra hd0
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    set L := totalSpin n (univ : Finset Λ) 0 - (Complex.I * e) • totalSpin n univ 1 with hL
    set R := totalSpin n (univ : Finset Λ) 0 + (Complex.I * e) • totalSpin n univ 1 with hR
    set v := (L ^ d') *ᵥ w with hv
    have hLv : L *ᵥ v = u := by rw [huw, hv, mulVec_mulVec, ← pow_succ']
    have hRu : R *ᵥ u = 0 := by
      rw [hc, mulVec_smul, hR, add_mulVec, smul_mulVec, totalSpin_mulVec_of_singlet hsing,
        totalSpin_mulVec_of_singlet hsing, smul_zero, add_zero, smul_zero]
    have hadj : Lᴴ = R := by
      rw [hL, hR, conjTranspose_sub, conjTranspose_smul, (isHermitian_totalSpin n _ 0).eq,
        (isHermitian_totalSpin n _ 1).eq, Complex.star_def, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul, neg_smul, sub_neg_eq_add]
    -- `‖L v‖² = ⟨v, R L v⟩ = 0`
    have h0 : star u ⬝ᵥ u = 0 := by
      nth_rewrite 1 [← hLv]
      rw [star_mulVec, ← dotProduct_mulVec, hadj, hRu, dotProduct_zero]
    exact hu (dotProduct_star_self_eq_zero.1 h0))⟩

/-- **Lieb–Mattis**: the Heisenberg antiferromagnet on a connected lattice with two sublattices of
equal size, coupled only with each other, has a unique ground state. It has total spin zero, and
its coefficients are those of the sector `S^z = 0` with the signs of Marshall. -/
theorem liebMattis (hJ : ∀ x y, x ≠ y → 0 ≤ J x y)
    (hbip : ∀ x y, x ≠ y → J x y ≠ 0 → (x ∈ A ↔ y ∉ A)) (hG : (couplingGraph J).Preconnected)
    (hA : Aᶜ.card = A.card) :
    ∃ E ψ, IsUniqueGroundState (heisenberg n J) E ψ ∧ totalSpinSq n univ *ᵥ ψ = 0
      ∧ (∀ σ, sectorSum σ = A.card * n → 0 < marshallSign A σ * ψ σ)
      ∧ ∀ σ, sectorSum σ ≠ A.card * n → ψ σ = 0 := by
  set K := A.card * n with hKdef
  have hcard : Fintype.card Λ = 2 * A.card := by
    rw [← card_add_card_compl A, hA, two_mul]
  have hK : (Fintype.card Λ : ℝ) * (n / 2) = K := by
    rw [hcard, hKdef]
    push_cast
    ring
  have hk : ∃ σ : Config fun _ : Λ => Fin (n + 1), sectorSum σ = K := by
    refine ⟨fun x => if x ∈ A then Fin.last n else 0, ?_⟩
    have h : ∀ x, ((if x ∈ A then Fin.last n else 0 : Fin (n + 1)) : ℕ)
        = if x ∈ A then n else 0 := fun x => by split_ifs <;> simp
    simp only [sectorSum, h, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, hKdef]
  have hH : ∀ a, Commute (totalSpin n univ a) (heisenberg n J) := fun a =>
    totalSpin_commute_heisenberg n J a
  obtain ⟨E, ψ₀, hψ₀⟩ := exists_sectorGroundState (A := A) hJ hbip hG hk
  have hsing : totalSpinSq n univ *ᵥ ψ₀ = 0 := by
    rcases isEmpty_or_nonempty Λ with h | h
    · rw [totalSpinSq_eq_sum, univ_eq_empty, sum_empty, zero_mulVec]
    · exact totalSpinSq_mulVec_sectorGroundState hA hK hψ₀ hk
  have hψ0 : ψ₀ ≠ 0 := by
    intro h0
    obtain ⟨σ, hσ⟩ := hk
    have := hψ₀.sign σ hσ
    rw [h0, Pi.zero_apply, mul_zero] at this
    exact lt_irrefl _ this
  -- every eigenvector with energy at most `E` is a multiple of `ψ₀`
  have key : ∀ (E' : ℝ) (v : Config (fun _ : Λ => Fin (n + 1)) → ℂ), v ≠ 0 → E' ≤ E →
      heisenberg n J *ᵥ v = (E' : ℂ) • v → E' = E ∧ ∃ c : ℂ, v = c • ψ₀ := by
    intro E' v hv hE' hHv
    set P : ℕ → Config (fun _ : Λ => Fin (n + 1)) → ℂ :=
      fun k σ => if sectorSum σ = k then v σ else 0 with hP
    have hPsupp : ∀ k σ, sectorSum σ ≠ k → P k σ = 0 := fun k σ h => ite_eq_right h
    have hPH : ∀ k, heisenberg n J *ᵥ P k = (E' : ℂ) • P k := by
      intro k
      -- the Hamiltonian commutes with the projection onto a sector
      have hcomm : ∀ σ τ, heisenberg n J σ τ ≠ 0 → sectorSum σ = sectorSum τ := by
        intro σ τ h
        have hz := congrFun (congrFun (totalSpin_commute_heisenberg n J 2).eq σ) τ
        rw [totalSpin_two_eq_diagonal, diagonal_mul, mul_diagonal, mul_comm] at hz
        have h' := mul_left_cancel₀ h hz
        rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, Complex.ofReal_inj, sum_sub_distrib,
          sum_sub_distrib, sub_right_inj, ← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_inj] at h'
        exact h'
      funext σ
      have h : (heisenberg n J *ᵥ P k) σ
          = if sectorSum σ = k then (heisenberg n J *ᵥ v) σ else 0 := by
        rw [mulVec, mulVec, dotProduct, dotProduct]
        split_ifs with hσ <;> [refine sum_congr rfl fun τ _ => ?_;
          refine sum_eq_zero fun τ _ => ?_]
        all_goals
          rcases eq_or_ne (heisenberg n J σ τ) 0 with h0 | h0
          · simp only [h0, zero_mul]
          simp only [hP, ← hcomm σ τ h0, hσ, ite_true, ite_false, mul_zero]
      rw [h, hHv, Pi.smul_apply, Pi.smul_apply]
      simp only [hP, smul_ite, smul_zero]
    have hlevel : ∀ k, P k ≠ 0 → E' = E ∧ k = K := fun k h =>
      eq_energy_of_sector hK hH hψ₀ hsing hE' h (hPsupp k) (hPH k)
    obtain ⟨σ, hσ⟩ := Function.ne_iff.1 hv
    have hPσ : P (sectorSum σ) ≠ 0 := fun h => by
      have := congrFun h σ
      rw [hP] at this
      exact hσ (by simpa using this)
    have hEE := (hlevel _ hPσ).1
    refine ⟨hEE, hψ₀.unique v (fun τ hτ => ?_) (hEE ▸ hHv)⟩
    by_contra h
    refine hτ (hlevel _ fun h0 => h ?_).2
    have := congrFun h0 τ
    simpa [hP] using this
  -- normalization
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ (r : ℂ) * r * (star ψ₀ ⬝ᵥ ψ₀) = 1 := by
    obtain ⟨t, ht, hψt⟩ := exists_pos_star_dotProduct_self hψ0
    refine ⟨(√t)⁻¹, inv_pos.2 (Real.sqrt_pos.2 ht), ?_⟩
    rw [hψt, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt ht.le,
      inv_mul_cancel₀ ht.ne', Complex.ofReal_one]
  have hrc : (0 : ℂ) < r := Complex.zero_lt_real.2 hr
  refine ⟨E, (r : ℂ) • ψ₀, ⟨?_, ?_, ?_, ?_⟩, ?_, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, hr2]
  · rw [mulVec_smul, hψ₀.eigen, smul_comm]
  · have hHerm : (heisenberg n J - (E : ℂ) • 1).IsHermitian :=
      (isHermitian_heisenberg n J).sub (isHermitian_one.smul (Complex.conj_ofReal _))
    refine posSemidef_of_forall_eigenvalue_nonneg hHerm fun μ v hv h => ?_
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add, ← add_smul,
      ← Complex.ofReal_add] at h
    by_contra hμ
    have := (key (μ + E) v hv (by linarith [not_le.1 hμ]) h).1
    exact hμ (by linarith)
  · intro v hv
    rcases eq_or_ne v 0 with h0 | h0
    · exact ⟨0, by rw [h0, zero_smul]⟩
    obtain ⟨-, c, hc⟩ := key E v h0 le_rfl hv
    exact ⟨c / r, by rw [hc, smul_smul, div_mul_cancel₀ _ hrc.ne']⟩
  · rw [mulVec_smul, hsing, smul_zero]
  · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_pos hrc (hψ₀.sign σ hσ)
  · rw [Pi.smul_apply, hψ₀.support σ hσ, smul_zero]

/-! ### The antiferromagnetic chain -/

/-- **The antiferromagnetic chain of half-odd-integer spins has no gap above a unique ground
state**: on the ring of even length `L` the ground state is unique and there is an energy level
above it by at most `2π² J s (s+1) / L`. -/
theorem chain_gap {L : ℕ} [NeZero L] (hL : Even L) (hn : Odd n) {J : ℝ} (hJ : 0 < J) :
    ∃ E E' : ℝ, ∃ ψ, IsUniqueGroundState (heisenberg n (ringCoupling (L := L) J)) E ψ
      ∧ E < E' ∧ E' ≤ E + 2 * Real.pi ^ 2 * J * (n / 2 * (n / 2 + 1)) / L
      ∧ ∃ v, v ≠ 0 ∧ heisenberg n (ringCoupling (L := L) J) *ᵥ v = (E' : ℂ) • v := by
  obtain ⟨M, hM⟩ := hL
  have hM0 : 0 < M := by
    have := NeZero.ne L
    omega
  have : Fact (1 < L) := ⟨by omega⟩
  -- the sites with an even number
  set A : Finset (ZMod L) := univ.filter fun x => Even x.val with hA
  have hpar : ∀ x : ZMod L, x + 1 ∈ A ↔ x ∉ A := by
    intro x
    simp only [hA, mem_filter, mem_univ, true_and]
    have h1 : (x + 1).val = (x.val + 1) % L := by rw [ZMod.val_add, ZMod.val_one]
    have h2 : (x.val + 1) % L % 2 = (x.val + 1) % 2 :=
      Nat.mod_mod_of_dvd _ ⟨M, by omega⟩
    rw [h1, Nat.even_iff, Nat.even_iff, h2]
    omega
  have hcard : Aᶜ.card = A.card := by
    refine card_bij' (fun x _ => x + 1) (fun x _ => x - 1) (fun x hx => ?_) (fun x hx => ?_)
      (fun x _ => add_sub_cancel_right x 1) fun x _ => sub_add_cancel x 1
    · exact (hpar x).2 (mem_compl.1 hx)
    · rw [mem_compl]
      have h := hpar (x - 1)
      rw [sub_add_cancel] at h
      exact h.1 hx
  have hbip : ∀ x y : ZMod L, x ≠ y → ringCoupling J x y ≠ 0 → (x ∈ A ↔ y ∉ A) := by
    intro x y _ h
    unfold ringCoupling at h
    split_ifs at h with hy
    · rw [hy, hpar, not_not]
    · exact absurd rfl h
  have hG : (couplingGraph (ringCoupling (L := L) J)).Preconnected := by
    have hstep : ∀ k : ℕ, (couplingGraph (ringCoupling (L := L) J)).Reachable 0 (k : ZMod L) := by
      intro k
      induction k with
      | zero => rw [Nat.cast_zero]
      | succ k ih =>
        refine ih.trans (SimpleGraph.Adj.reachable ⟨fun h => ?_, Or.inl ?_⟩)
        · rw [Nat.cast_add_one] at h
          exact one_ne_zero (add_left_cancel (h.symm.trans (add_zero _).symm))
        · simp [ringCoupling, hJ.ne']
    have h : ∀ x : ZMod L, (couplingGraph (ringCoupling (L := L) J)).Reachable 0 x := fun x => by
      simpa using hstep x.val
    exact fun x y => (h x).symm.trans (h y)
  have hnn : ∀ x y : ZMod L, x ≠ y → 0 ≤ ringCoupling J x y := fun x y _ => by
    unfold ringCoupling
    split_ifs
    exacts [hJ.le, le_rfl]
  obtain ⟨E, ψ, hψ, -⟩ := liebMattis (n := n) hnn hbip hG hcard
  obtain ⟨E', h1, h2, h3⟩ := liebSchultzMattis_gap n ⟨M, hM⟩ hn hJ.le hψ
  exact ⟨E, E', ψ, hψ, h1, h2, h3⟩

end PhysicsMath.CondensedMatter.QuantumSpins
