module

public import PhysicsMath.CondensedMatter.QuantumSpins.Heisenberg
public import PhysicsMath.Mathematics.PerronGroundState
public import PhysicsMath.Mathematics.UnitTransfer
public import PhysicsMath.CondensedMatter.QuantumSpins.SpinLadders

/-!
# Marshall's sign rule

Let the couplings `J_xy ≥ 0` of the Heisenberg model connect only the two sublattices `A` and its
complement. After the signs `(-1)^{∑_{x ∈ A} (s - S_x^z)}` are taken out, the matrix of the
Hamiltonian in the basis of configurations has no positive off-diagonal entry. If the couplings
connect the lattice, then in each sector of fixed total `S^z` the lowest energy is therefore not
degenerate, and the coefficients of its state have exactly these signs.

## Physical assumptions
None beyond the postulates of quantum mechanics; the Hamiltonian describes the system.

## Main definitions
- `couplingGraph J`: the sites that are coupled
  (`sectorSum σ`, the number `∑_x (s - S_x^z)` of a configuration, is in `SpinLadders.lean`)
- `marshallSign A σ`: `(-1)^{∑_{x ∈ A} σ_x}`
- `IsSectorGroundState H A k E ψ`

## Main results
- `exists_sectorGroundState`

## References
- W. Marshall, *Antiferromagnetism*, Proc. R. Soc. A 232, 48 (1955)
- E. Lieb, D. Mattis, *Ordering energy levels of interacting spin systems*, J. Math. Phys. 3, 749
  (1962)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.QuantumMechanics.AngularMomentum
  PhysicsMath.Mathematics PhysicsMath.Mathematics.PerronFrobenius

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ} {J : Λ → Λ → ℝ} {A : Finset Λ}

/-- Two sites are joined if they are coupled. -/
def couplingGraph (J : Λ → Λ → ℝ) : SimpleGraph Λ := SimpleGraph.fromRel fun x y => J x y ≠ 0

/-- **Marshall's sign** `(-1)^{∑_{x ∈ A} σ_x}`. -/
def marshallSign (A : Finset Λ) (σ : Config fun _ : Λ => Fin (n + 1)) : ℂ :=
  (-1) ^ ∑ x ∈ A, (σ x : ℕ)

omit [Fintype Λ] [DecidableEq Λ] in
/-- The sign squares to one. -/
theorem marshallSign_mul_self (σ : Config fun _ : Λ => Fin (n + 1)) :
    marshallSign A σ * marshallSign A σ = 1 := by
  rw [marshallSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

omit [Fintype Λ] [DecidableEq Λ] in
/-- The sign is real. -/
theorem star_marshallSign (σ : Config fun _ : Λ => Fin (n + 1)) :
    star (marshallSign A σ) = marshallSign A σ := by
  rw [marshallSign, star_pow, star_neg, star_one]

/-! ### The entries of the Hamiltonian -/

/-- The entries of `S_x^+ S_y^-` are not negative. -/
private theorem ladder_apply_nonneg (x y : Λ) (σ τ : Config fun _ : Λ => Fin (n + 1)) :
    0 ≤ (ladderUp n x * ladderDown n y) σ τ := by
  have h : ∀ k l, (0 : ℂ) ≤ raiseMatrix 1 n k l := fun k l => by
    unfold raiseMatrix
    split_ifs
    · exact Complex.zero_le_real.2 (mul_nonneg zero_le_one (Real.sqrt_nonneg _))
    · exact le_rfl
  rw [Matrix.mul_apply]
  refine sum_nonneg fun ρ _ => mul_nonneg ?_ ?_
  · rw [ladderUp_eq, onSite_apply]
    split_ifs
    exacts [h _ _, le_rfl]
  · rw [ladderDown_eq, onSite_apply]
    split_ifs
    exacts [star_nonneg_iff.2 (h _ _), le_rfl]

/-- `S_x^+ S_y^-` has a positive entry between two configurations that differ by the transfer of
a unit. -/
private theorem ladder_apply_pos {x y : Λ} (hxy : x ≠ y) {σ τ : Config fun _ : Λ => Fin (n + 1)}
    (h : IsUnitTransfer σ τ x y) : 0 < (ladderUp n x * ladderDown n y) σ τ := by
  obtain ⟨hx, hy, hz⟩ := h
  have hpos : ∀ k l : Fin (n + 1), (k : ℕ) + 1 = l → (0 : ℂ) < raiseMatrix 1 n k l := by
    intro k l hkl
    rw [raiseMatrix, ite_eq_left hkl, Complex.zero_lt_real, one_mul, Real.sqrt_pos]
    have h1 : (1 : ℝ) ≤ (l : ℕ) := by exact_mod_cast Nat.le_of_lt_succ (by omega : 1 < (l : ℕ) + 1)
    have h2 : ((l : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ l.2
    exact mul_pos (by linarith) (by linarith)
  set ρ := Function.update σ x (τ x) with hρ
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun ρ => ladderUp n x σ ρ * ladderDown n y ρ τ)
    (fun ρ' _ => mul_nonneg ?_ ?_) (mem_univ ρ))
  · have h1 : ∀ w, w ≠ x → σ w = ρ w := fun w hw => (Function.update_of_ne hw _ _).symm
    have h2 : ∀ w, w ≠ y → ρ w = τ w := fun w hw => by
      rcases eq_or_ne w x with rfl | hwx
      · rw [hρ, Function.update_self]
      · rw [hρ, Function.update_of_ne hwx, hz w hwx hw]
    rw [ladderUp_eq, ladderDown_eq, onSite_apply, onSite_apply, ite_eq_left h1, ite_eq_left h2,
      conjTranspose_apply]
    refine mul_pos (hpos _ _ ?_) (star_pos_iff.2 (hpos _ _ ?_))
    · rw [hρ, Function.update_self, hx]
    · rw [hρ, Function.update_of_ne hxy.symm, hy]
  · rw [ladderUp_eq, onSite_apply]
    split_ifs
    · unfold raiseMatrix
      split_ifs
      · exact Complex.zero_le_real.2 (mul_nonneg zero_le_one (Real.sqrt_nonneg _))
      · exact le_rfl
    · exact le_rfl
  · rw [ladderDown_eq, onSite_apply]
    split_ifs
    · rw [conjTranspose_apply]
      refine star_nonneg_iff.2 ?_
      unfold raiseMatrix
      split_ifs
      · exact Complex.zero_le_real.2 (mul_nonneg zero_le_one (Real.sqrt_nonneg _))
      · exact le_rfl
    · exact le_rfl

/-- Off the diagonal, `S_x · S_y` consists of the two flips. -/
private theorem spinDot_apply_of_ne {x y : Λ} (hxy : x ≠ y)
    {σ τ : Config fun _ : Λ => Fin (n + 1)} (h : σ ≠ τ) :
    spinDot n x y σ τ = (2⁻¹ : ℂ) * ((ladderUp n x * ladderDown n y) σ τ
      + (ladderUp n y * ladderDown n x) σ τ) := by
  have hc : ladderDown n x * ladderUp n y = ladderUp n y * ladderDown n x := by
    rw [ladderUp_eq, ladderDown_eq]
    exact ((isSupportedOn_onSite x _).commute (isSupportedOn_onSite y _)
      (disjoint_singleton.2 hxy)).eq
  have hz : (spin n x 2 * spin n y 2) σ τ = 0 := by
    rw [spin_two_eq_diagonal, spin_two_eq_diagonal, diagonal_mul_diagonal, diagonal_apply_ne _ h]
  rw [spinDot_eq_ladder, Matrix.add_apply, hz, zero_add, hc, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]

private theorem half_nonneg : (0 : ℂ) ≤ 2⁻¹ := by
  have h : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
  exact h ▸ Complex.zero_le_real.2 (inv_nonneg.2 zero_le_two)

/-- Every term of the Hamiltonian has nonnegative entries off the diagonal. -/
private theorem term_apply_nonneg (hJ : ∀ x y, x ≠ y → 0 ≤ J x y) (x y : Λ)
    {σ τ : Config fun _ : Λ => Fin (n + 1)} (h : σ ≠ τ) :
    0 ≤ (J x y : ℂ) * spinDot n x y σ τ := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [spinDot_self, Matrix.smul_apply, one_apply_ne h, smul_zero, mul_zero]
  refine mul_nonneg (Complex.zero_le_real.2 (hJ x y hxy)) ?_
  rw [spinDot_apply_of_ne hxy h]
  exact mul_nonneg half_nonneg (add_nonneg (ladder_apply_nonneg _ _ _ _)
    (ladder_apply_nonneg _ _ _ _))

/-- The Hamiltonian as a double sum of entries. -/
private theorem heisenberg_apply (σ τ : Config fun _ : Λ => Fin (n + 1)) :
    heisenberg n J σ τ = ∑ x, ∑ y, (J x y : ℂ) * spinDot n x y σ τ := by
  simp only [heisenberg, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The entries of the Hamiltonian are real. -/
private theorem heisenberg_apply_real (hJ : ∀ x y, x ≠ y → 0 ≤ J x y)
    (σ τ : Config fun _ : Λ => Fin (n + 1)) :
    heisenberg n J σ τ = ((heisenberg n J σ τ).re : ℂ) := by
  rcases eq_or_ne σ τ with rfl | h
  · exact ((isHermitian_heisenberg n J).coe_re_apply_self σ).symm
  have h0 : 0 ≤ heisenberg n J σ τ := by
    rw [heisenberg_apply]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => term_apply_nonneg hJ x y h
  exact Complex.ext rfl (by rw [Complex.ofReal_im, ← (Complex.nonneg_iff.1 h0).2])

/-- An entry between different configurations connects the two sublattices. -/
private theorem marshallSign_of_apply_ne_zero
    (hbip : ∀ x y, x ≠ y → J x y ≠ 0 → (x ∈ A ↔ y ∉ A))
    {σ τ : Config fun _ : Λ => Fin (n + 1)} (h : σ ≠ τ) (h0 : heisenberg n J σ τ ≠ 0) :
    sectorSum σ = sectorSum τ ∧ marshallSign A σ * marshallSign A τ = -1 := by
  rw [heisenberg_apply] at h0
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨hJxy, hdot⟩ := mul_ne_zero_iff.1 hy
  rw [Complex.ofReal_ne_zero] at hJxy
  have hxy : x ≠ y := by
    rintro rfl
    exact hdot (by rw [spinDot_self, Matrix.smul_apply, one_apply_ne h, smul_zero])
  -- the two configurations differ by the transfer of a unit
  have htr : ∃ u v, (u = x ∧ v = y ∨ u = y ∧ v = x) ∧ IsUnitTransfer σ τ u v := by
    rw [spinDot_apply_of_ne hxy h] at hdot
    rcases ne_or_eq ((ladderUp n x * ladderDown n y) σ τ) 0 with h1 | h1
    · obtain ⟨h2, h3, h4⟩ := hop_of_ladder_ne_zero n hxy h1
      exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, h3.symm, h4, fun z hx hy => (h2 z hx hy).symm⟩
    · rw [h1, zero_add] at hdot
      obtain ⟨h2, h3, h4⟩ := hop_of_ladder_ne_zero n hxy.symm (right_ne_zero_of_mul hdot)
      exact ⟨y, x, Or.inr ⟨rfl, rfl⟩, h3.symm, h4, fun z hy hx => (h2 z hy hx).symm⟩
  obtain ⟨u, v, huv, hu, hv, hz⟩ := htr
  have huv' : u ≠ v := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hxy, hxy.symm]
  have hbip' : u ∈ A ↔ v ∉ A := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbip u v hxy hJxy
    · have := hbip v u hxy hJxy
      tauto
  have hsum : ∀ B : Finset Λ, ∑ z ∈ B, (τ z : ℕ) + (if v ∈ B then 1 else 0)
      = ∑ z ∈ B, (σ z : ℕ) + (if u ∈ B then 1 else 0) := by
    intro B
    have hpt : ∀ z, (τ z : ℕ) + (if v = z then 1 else 0) = σ z + if u = z then 1 else 0 := by
      intro z
      rcases eq_or_ne z u with rfl | h1
      · rw [ite_eq_right huv'.symm, ite_eq_left rfl, add_zero, hu]
      rcases eq_or_ne z v with rfl | h2
      · rw [ite_eq_left rfl, ite_eq_right h1.symm, add_zero, hv]
      rw [ite_eq_right h2.symm, ite_eq_right h1.symm, hz z h1 h2]
    have := sum_congr rfl fun z (_ : z ∈ B) => hpt z
    simpa only [sum_add_distrib, sum_ite_eq] using this
  constructor
  · have := hsum univ
    simp only [mem_univ, ite_true] at this
    unfold sectorSum
    omega
  have hodd : Odd (∑ z ∈ A, (σ z : ℕ) + ∑ z ∈ A, (τ z : ℕ)) := by
    have := hsum A
    by_cases huA : u ∈ A
    · have hvA := hbip'.1 huA
      rw [ite_eq_right hvA, ite_eq_left huA, add_zero] at this
      exact ⟨∑ z ∈ A, (σ z : ℕ), by omega⟩
    · have hvA : v ∈ A := by
        by_contra hv
        exact huA (hbip'.2 hv)
      rw [ite_eq_left hvA, ite_eq_right huA, add_zero] at this
      exact ⟨∑ z ∈ A, (τ z : ℕ), by omega⟩
  rw [marshallSign, marshallSign, ← pow_add, hodd.neg_one_pow]

/-! ### The sectors -/

/-- The configurations of a sector. -/
private abbrev Sector (Λ : Type*) [Fintype Λ] (n k : ℕ) :=
  {σ : Config fun _ : Λ => Fin (n + 1) // sectorSum σ = k}

/-- The matrix of the Hamiltonian in a sector, without Marshall's signs. -/
private noncomputable def sectorMatrix (n : ℕ) (J : Λ → Λ → ℝ) (A : Finset Λ) (k : ℕ) :
    Matrix (Sector Λ n k) (Sector Λ n k) ℝ :=
  Matrix.of fun σ τ => (marshallSign A σ.1 * marshallSign A τ.1 * heisenberg n J σ.1 τ.1).re

/-- A vector of a sector, with Marshall's signs, as a vector of the whole space. -/
private noncomputable def extend (A : Finset Λ) {k : ℕ} (w : Sector Λ n k → ℂ) :
    Config (fun _ : Λ => Fin (n + 1)) → ℂ :=
  fun σ => if h : sectorSum σ = k then marshallSign A σ * w ⟨σ, h⟩ else 0

private theorem sectorMatrix_apply (hJ : ∀ x y, x ≠ y → 0 ≤ J x y) {k : ℕ}
    (σ τ : Sector Λ n k) :
    (sectorMatrix n J A k σ τ : ℂ)
      = marshallSign A σ.1 * marshallSign A τ.1 * heisenberg n J σ.1 τ.1 := by
  have h : ∀ ρ : Config fun _ : Λ => Fin (n + 1), ∃ r : ℝ, marshallSign A ρ = r := fun ρ =>
    ⟨(-1) ^ ∑ x ∈ A, (ρ x : ℕ), by rw [marshallSign]; push_cast; rfl⟩
  obtain ⟨a, ha⟩ := h σ.1
  obtain ⟨b, hb⟩ := h τ.1
  rw [sectorMatrix, of_apply, ha, hb, heisenberg_apply_real hJ, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The Hamiltonian preserves the sectors, and acts there by the sector matrix. -/
private theorem heisenberg_mulVec_extend (hJ : ∀ x y, x ≠ y → 0 ≤ J x y)
    (hbip : ∀ x y, x ≠ y → J x y ≠ 0 → (x ∈ A ↔ y ∉ A)) {k : ℕ} (w : Sector Λ n k → ℂ) :
    heisenberg n J *ᵥ extend A w
      = extend A ((sectorMatrix n J A k).map Complex.ofReal *ᵥ w) := by
  funext σ
  have hsum : (heisenberg n J *ᵥ extend A w) σ
      = ∑ τ : Sector Λ n k, heisenberg n J σ τ.1 * (marshallSign A τ.1 * w τ) := by
    rw [mulVec, dotProduct]
    refine (sum_congr_of_eq_on_inter (s₂ := univ.filter fun τ => sectorSum τ = k)
      (fun τ _ hτ => ?_) (fun τ _ hτ => absurd (mem_univ τ) hτ) fun _ _ _ => rfl).trans ?_
    · rw [mem_filter, not_and] at hτ
      rw [extend, dite_eq_right (hτ (mem_univ τ)), mul_zero]
    · rw [sum_subtype (p := fun τ => sectorSum τ = k) (univ.filter fun τ => sectorSum τ = k)
        (fun τ => by simp)]
      exact sum_congr rfl fun τ _ => by rw [extend, dite_eq_left τ.2]
  rw [hsum, extend]
  split_ifs with h
  · rw [mulVec, dotProduct, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [map_apply, sectorMatrix_apply hJ ⟨σ, h⟩]
    linear_combination -(heisenberg n J σ τ.1 * marshallSign A τ.1 * w τ)
      * marshallSign_mul_self (A := A) σ
  · refine sum_eq_zero fun τ _ => ?_
    have h0 : heisenberg n J σ τ.1 = 0 := by
      by_contra h0
      have hne : σ ≠ τ.1 := fun e => h (e ▸ τ.2)
      exact h ((marshallSign_of_apply_ne_zero hbip hne h0).1.trans τ.2)
    rw [h0, zero_mul]

/-- The sector matrix is irreducible with nonpositive off-diagonal entries. -/
private theorem isIrreducibleMetzler_sectorMatrix (hJ : ∀ x y, x ≠ y → 0 ≤ J x y)
    (hbip : ∀ x y, x ≠ y → J x y ≠ 0 → (x ∈ A ↔ y ∉ A)) (hG : (couplingGraph J).Preconnected)
    (k : ℕ) : IsIrreducibleMetzler (-sectorMatrix n J A k) := by
  have hentry : ∀ σ τ : Sector Λ n k, σ ≠ τ →
      (((-sectorMatrix n J A k) σ τ : ℝ) : ℂ) = heisenberg n J σ.1 τ.1 := by
    intro σ τ h
    rw [Matrix.neg_apply, Complex.ofReal_neg, sectorMatrix_apply hJ]
    by_cases h0 : heisenberg n J σ.1 τ.1 = 0
    · rw [h0, mul_zero, neg_zero]
    rw [(marshallSign_of_apply_ne_zero hbip (fun e => h (Subtype.ext e)) h0).2, neg_one_mul,
      neg_neg]
  refine ⟨fun σ τ h => ?_, fun σ τ => ?_⟩
  · rw [← Complex.zero_le_real, hentry σ τ h, heisenberg_apply]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
      term_apply_nonneg hJ x y fun e => h (Subtype.ext e)
  have key : ∀ c, Relation.ReflTransGen (UnitMove (couplingGraph J)) σ.1 c →
      ∃ hc : sectorSum c = k, Relation.ReflTransGen
        (fun a b => a ≠ b ∧ 0 < (-sectorMatrix n J A k) a b) σ ⟨c, hc⟩ := by
    intro c h
    induction h with
    | refl => exact ⟨σ.2, .refl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hb, ih⟩ := ih
      obtain ⟨x, y, hadj, htr⟩ := hbc
      have hxy : x ≠ y := hadj.ne
      have hbc' : b ≠ c := fun e => by
        have := htr.1
        rw [e] at this
        omega
      have hdot : 0 < spinDot n x y b c := by
        rw [spinDot_apply_of_ne hxy hbc']
        have h2 : (0 : ℂ) < 2⁻¹ := by
          refine lt_of_le_of_ne half_nonneg (Ne.symm ?_)
          exact inv_ne_zero two_ne_zero
        exact mul_pos h2 (add_pos_of_pos_of_nonneg (ladder_apply_pos hxy htr)
          (ladder_apply_nonneg _ _ _ _))
      have hpos : 0 < heisenberg n J b c := by
        have hle : ∀ u v : Λ, (J u v : ℂ) * spinDot n u v b c ≤ heisenberg n J b c := by
          intro u v
          rw [heisenberg_apply, ← Fintype.sum_prod_type']
          exact single_le_sum (f := fun p : Λ × Λ => (J p.1 p.2 : ℂ) * spinDot n p.1 p.2 b c)
            (fun p _ => term_apply_nonneg hJ p.1 p.2 hbc') (mem_univ (u, v))
        rcases hadj.2 with h | h
        · exact lt_of_lt_of_le (mul_pos (Complex.zero_lt_real.2 ((hJ x y hxy).lt_of_ne h.symm))
            hdot) (hle x y)
        · refine lt_of_lt_of_le (mul_pos (Complex.zero_lt_real.2
            ((hJ y x hxy.symm).lt_of_ne h.symm)) ?_) (hle y x)
          rwa [spinDot_comm]
      have hsec : sectorSum c = k := by
        have hne : heisenberg n J b c ≠ 0 := hpos.ne'
        exact (marshallSign_of_apply_ne_zero hbip hbc' hne).1.symm.trans hb
      refine ⟨hsec, ih.tail ⟨fun e => hbc' (congrArg Subtype.val e), ?_⟩⟩
      rw [← Complex.zero_lt_real, hentry ⟨b, hb⟩ ⟨c, hsec⟩ fun e => hbc' (congrArg Subtype.val e)]
      exact hpos
  obtain ⟨_, h⟩ := key τ.1 (reflTransGen_unitMove hG (σ.2.trans τ.2.symm))
  exact h

/-! ### The ground state of a sector -/

/-- `ψ` is the lowest state of `H` in the sector `k`, it is not degenerate there, and its
coefficients have Marshall's signs. -/
structure IsSectorGroundState (H : SpinOp Λ n) (A : Finset Λ) (k : ℕ) (E : ℝ)
    (ψ : Config (fun _ : Λ => Fin (n + 1)) → ℂ) : Prop where
  /-- The state lies in the sector. -/
  support : ∀ σ, sectorSum σ ≠ k → ψ σ = 0
  /-- **Marshall's sign rule.** -/
  sign : ∀ σ, sectorSum σ = k → 0 < marshallSign A σ * ψ σ
  /-- The state has the energy `E`. -/
  eigen : H *ᵥ ψ = (E : ℂ) • ψ
  /-- No state of the sector has a smaller energy. -/
  lowest : ∀ u, (∀ σ, sectorSum σ ≠ k → u σ = 0) →
    (E : ℂ) * (star u ⬝ᵥ u) ≤ star u ⬝ᵥ (H *ᵥ u)
  /-- Every state of the sector with the energy `E` is a multiple of `ψ`. -/
  unique : ∀ u, (∀ σ, sectorSum σ ≠ k → u σ = 0) → H *ᵥ u = (E : ℂ) • u →
    ∃ c : ℂ, u = c • ψ

/-- A sector ground state of a sector that contains a configuration does not vanish. -/
theorem IsSectorGroundState.ne_zero {H : SpinOp Λ n} {k : ℕ} {E : ℝ}
    {ψ : Config (fun _ : Λ => Fin (n + 1)) → ℂ} (h : IsSectorGroundState H A k E ψ)
    (hk : ∃ σ : Config fun _ : Λ => Fin (n + 1), sectorSum σ = k) : ψ ≠ 0 := by
  intro h0
  obtain ⟨σ, hσ⟩ := hk
  have := h.sign σ hσ
  rw [h0, Pi.zero_apply, mul_zero] at this
  exact lt_irrefl _ this

/-- Two sector ground states with Marshall's signs, possibly of different Hamiltonians, have a
positive overlap. -/
theorem IsSectorGroundState.star_dotProduct_pos {H H' : SpinOp Λ n} {k : ℕ} {E E' : ℝ}
    {ψ ψ' : Config (fun _ : Λ => Fin (n + 1)) → ℂ} (h : IsSectorGroundState H A k E ψ)
    (h' : IsSectorGroundState H' A k E' ψ')
    (hk : ∃ σ : Config fun _ : Λ => Fin (n + 1), sectorSum σ = k) : 0 < star ψ ⬝ᵥ ψ' := by
  have hterm : ∀ σ, sectorSum σ = k → 0 < star (ψ σ) * ψ' σ := by
    intro σ hσ
    have h3 := mul_pos (star_pos_iff.2 (h.sign σ hσ)) (h'.sign σ hσ)
    rwa [star_mul', star_marshallSign, mul_mul_mul_comm, marshallSign_mul_self, one_mul] at h3
  obtain ⟨σ, hσ⟩ := hk
  refine sum_pos' (fun τ _ => ?_) ⟨σ, mem_univ σ, hterm σ hσ⟩
  by_cases hτ : sectorSum τ = k
  · exact (hterm τ hτ).le
  · rw [h'.support τ hτ, mul_zero]

/-- **Marshall's theorem**: in every sector of fixed total `S^z` the Heisenberg antiferromagnet on
a connected lattice with two sublattices has a unique ground state, with the signs of
Marshall. -/
theorem exists_sectorGroundState (hJ : ∀ x y, x ≠ y → 0 ≤ J x y)
    (hbip : ∀ x y, x ≠ y → J x y ≠ 0 → (x ∈ A ↔ y ∉ A)) (hG : (couplingGraph J).Preconnected)
    {k : ℕ} (hk : ∃ σ : Config fun _ : Λ => Fin (n + 1), sectorSum σ = k) :
    ∃ E ψ, IsSectorGroundState (heisenberg n J) A k E ψ := by
  have : Nonempty (Sector Λ n k) := hk.elim fun σ h => ⟨⟨σ, h⟩⟩
  set M := sectorMatrix n J A k with hM
  have hsymm : M.IsSymm := by
    refine IsSymm.ext fun σ τ => ?_
    apply Complex.ofReal_injective
    rw [hM, sectorMatrix_apply hJ, sectorMatrix_apply hJ]
    have h := (isHermitian_heisenberg n J).apply σ.1 τ.1
    rw [heisenberg_apply_real hJ τ.1, Complex.star_def, Complex.conj_ofReal,
      ← heisenberg_apply_real hJ] at h
    rw [h]
    ring
  obtain ⟨E, v, hv, hMv, hpos, huniq⟩ :=
    exists_pos_eigenvector_smallest hsymm (isIrreducibleMetzler_sectorMatrix hJ hbip hG k)
  -- restriction to the sector
  have hres : ∀ u : Config (fun _ : Λ => Fin (n + 1)) → ℂ, (∀ σ, sectorSum σ ≠ k → u σ = 0) →
      extend A (fun τ : Sector Λ n k => marshallSign A τ.1 * u τ.1) = u := by
    intro u hu
    funext σ
    unfold extend
    split_ifs with h
    · rw [← mul_assoc, marshallSign_mul_self, one_mul]
    · exact (hu σ h).symm
  have hinner : ∀ a b : Sector Λ n k → ℂ, star (extend A a) ⬝ᵥ extend A b = star a ⬝ᵥ b := by
    intro a b
    rw [dotProduct, dotProduct]
    refine (sum_congr_of_eq_on_inter (s₂ := univ.filter fun τ => sectorSum τ = k)
      (fun τ _ hτ => ?_) (fun τ _ hτ => absurd (mem_univ τ) hτ) fun _ _ _ => rfl).trans ?_
    · rw [mem_filter, not_and] at hτ
      rw [Pi.star_apply, extend, extend, dite_eq_right (hτ (mem_univ τ)),
        dite_eq_right (hτ (mem_univ τ)), mul_zero]
    rw [sum_subtype (p := fun τ => sectorSum τ = k) (univ.filter fun τ => sectorSum τ = k)
      (fun τ => by simp)]
    refine sum_congr rfl fun τ _ => ?_
    rw [Pi.star_apply, Pi.star_apply, extend, extend, dite_eq_left τ.2, dite_eq_left τ.2,
      star_mul', star_marshallSign, mul_mul_mul_comm, marshallSign_mul_self, one_mul]
  have hextsmul : ∀ (c : ℂ) (a : Sector Λ n k → ℂ), extend A (c • a) = c • extend A a := by
    intro c a
    funext σ
    rw [Pi.smul_apply, extend, extend]
    split_ifs
    · rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    · rw [smul_zero]
  have hMc : M.map Complex.ofReal *ᵥ (fun τ => (v τ : ℂ)) = (E : ℂ) • fun τ => (v τ : ℂ) := by
    funext σ
    have h := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hMv σ)
    simpa only [mulVec, dotProduct, map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Pi.smul_apply, smul_eq_mul] using h
  refine ⟨E, extend A fun τ => (v τ : ℂ), fun σ h => dite_eq_right h, fun σ h => ?_, ?_,
    fun u hu => ?_, fun u hu hHu => ?_⟩
  · rw [extend, dite_eq_left h, ← mul_assoc, marshallSign_mul_self, one_mul]
    exact Complex.zero_lt_real.2 (hv _)
  · rw [heisenberg_mulVec_extend hJ hbip, ← hM, hMc, hextsmul]
  · rw [← hres u hu, heisenberg_mulVec_extend hJ hbip, ← hM, hinner, hinner]
    have h := hpos.dotProduct_mulVec_nonneg fun τ : Sector Λ n k => marshallSign A τ.1 * u τ.1
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      sub_nonneg] at h
    exact h
  · set w := fun τ : Sector Λ n k => marshallSign A τ.1 * u τ.1 with hw
    have hw' : M.map Complex.ofReal *ᵥ w = (E : ℂ) • w := by
      have h : extend A (M.map Complex.ofReal *ᵥ w) = extend A ((E : ℂ) • w) := by
        rw [hM, ← heisenberg_mulVec_extend hJ hbip, hextsmul, hres u hu, hHu]
      funext τ
      have := congrFun h τ.1
      rw [extend, extend, dite_eq_left τ.2, dite_eq_left τ.2] at this
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (marshallSign_mul_self (A := A) τ.1)) this
    obtain ⟨c, hc⟩ := huniq w hw'
    exact ⟨c, by rw [← hres u hu, ← hw, hc, hextsmul]⟩

end PhysicsMath.CondensedMatter.QuantumSpins
