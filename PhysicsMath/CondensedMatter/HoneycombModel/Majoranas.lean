module

public import PhysicsMath.CondensedMatter.HoneycombModel.Lattice
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Fock

/-!
# The fermions of the honeycomb model

Kitaev represents every spin by four Majorana operators `b^x, b^y, b^z, c`: elements of an algebra
over `ℂ` of square one that anticommute with each other, at the same site and at different sites.
With `σ̃^γ = i b^γ c` and `D = b^x b^y b^z c` one has `D² = 1`, `σ̃^γ` commutes with `D`, and
`σ̃^x σ̃^y σ̃^z = i D`: on the subspace `D = 1` the `σ̃^γ` satisfy the relations of Pauli matrices.
A link operator is `σ̃^γ_j σ̃^γ_k = -i u_jk c_j c_k` with `u_jk = i b^γ_j b^γ_k`, and the `u`
commute with each other and with all link operators. On a subspace where the `u` are numbers `±1`,
the Hamiltonian is quadratic in the `c`: `H̃ = i ∑ J_γ u_jk c_j c_k`.

Such algebras exist: the matrices of the Majorana operators of the Ising chain.

## Physical assumptions
Those of `Lattice`. The representation is a way to write the spins; that the states of the spins
are the states with `D = 1` at every site is not proved here.

## Main definitions
- `IsMajoranaFamily m`
- `spinMajorana m γ j`, `gaugeD m j`, `gaugeLink m γ j k`, `gaugeBond m γ v`, `majoranaLinkOp`
- `majoranaHamiltonian m J`

## Main results
- `gaugeD_mul_self`, `commute_spinMajorana_gaugeD`, `spinMajorana_xyz`
- `spinMajorana_mul_self`, `spinMajorana_anticommute`, `commute_spinMajorana`
- `spinMajorana_link`, `gaugeLink_mul_self`, `commute_gaugeLink`, `commute_gaugeLink_linkOp`
- `majoranaHamiltonian_eq`, `majoranaHamiltonian_mul_of_gauge`
- `exists_isMajoranaFamily`

## Not covered
The projection on the physical states of all sites and the parity of the fermions.

## References
- A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Phys. **321**, 2 (2006),
  doi 10.1016/j.aop.2005.10.005
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.HoneycombModel

open Matrix Finset Complex PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.StatisticalMechanics.IsingModel

/-- A family of **Majorana operators**: elements of square one that anticommute. -/
structure IsMajoranaFamily {ι A : Type*} [Ring A] (m : ι → A) : Prop where
  /-- `m_x² = 1`. -/
  mul_self : ∀ x, m x * m x = 1
  /-- `m_x m_y = - m_y m_x` for `x ≠ y`. -/
  anticomm : ∀ x y, x ≠ y → m x * m y = -(m y * m x)

/-- **Such families exist**, with four Hermitian matrices at every site of a finite set. -/
theorem exists_isMajoranaFamily (S : Type*) [Fintype S] :
    ∃ (n : ℕ) (m : S × Fin 4 → Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ),
      IsMajoranaFamily m ∧ ∀ x, (m x).IsHermitian := by
  have hcard : Fintype.card (S × Fin 4)
      = Fintype.card (Fin (2 * Fintype.card S) ⊕ Fin (2 * Fintype.card S)) := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  set e := Fintype.equivOfCardEq hcard
  have h := isCliffordFamily_majorana (N := 2 * Fintype.card S)
  exact ⟨_, fun x => majorana (e x), ⟨fun x => h.mul_self _,
    fun x y hxy => h.mul_eq_neg (e.injective.ne hxy)⟩, fun x => h.isHermitian _⟩

section Algebra

variable {S A : Type*} [Ring A] [Algebra ℂ A] (m : S × Fin 4 → A)

/-- The operator `σ̃^γ_j = i b^γ_j c_j`; here `b^γ_j = m (j, γ)` and `c_j = m (j, 3)`. -/
def spinMajorana (γ : Fin 3) (j : S) : A := I • (m (j, γ.castSucc) * m (j, 3))

/-- The operator `D_j = b^x b^y b^z c` of the site `j`. -/
def gaugeD (j : S) : A := m (j, 0) * m (j, 1) * m (j, 2) * m (j, 3)

/-- The operator `u_jk = i b^γ_j b^γ_k` of a link. -/
def gaugeLink (γ : Fin 3) (j k : S) : A := I • (m (j, γ.castSucc) * m (k, γ.castSucc))

variable {m} (hm : IsMajoranaFamily m)
include hm

omit [Algebra ℂ A] in
/-- A generator commutes with a product of two others. -/
private theorem commute_pair {x y z : S × Fin 4} (hy : x ≠ y) (hz : x ≠ z) :
    Commute (m x) (m y * m z) := by
  rw [commute_iff_eq, ← mul_assoc, hm.anticomm x y hy, neg_mul, mul_assoc,
    hm.anticomm x z hz, mul_neg, neg_neg, mul_assoc]

omit [Algebra ℂ A] in
/-- Two products of two generators commute if no generator is in both. -/
private theorem commute_pairs {x y z w : S × Fin 4} (h1 : x ≠ z) (h2 : x ≠ w) (h3 : y ≠ z)
    (h4 : y ≠ w) : Commute (m x * m y) (m z * m w) :=
  (commute_pair hm h1 h2).mul_left (commute_pair hm h3 h4)

omit [Algebra ℂ A] in
private theorem swap {x y : S × Fin 4} (h : x ≠ y) (t : A) :
    m x * (m y * t) = -(m y * (m x * t)) := by
  rw [← mul_assoc, hm.anticomm x y h, neg_mul, mul_assoc]

omit [Algebra ℂ A] in
private theorem cancel (x : S × Fin 4) (t : A) : m x * (m x * t) = t := by
  rw [← mul_assoc, hm.mul_self, one_mul]

omit [Algebra ℂ A] in
/-- `(m_x m_y)² = -1`. -/
private theorem pair_mul_self {x y : S × Fin 4} (h : x ≠ y) :
    m x * m y * (m x * m y) = -1 := by
  rw [mul_assoc, swap hm h.symm, mul_neg, cancel hm, hm.mul_self]

omit [Algebra ℂ A] in
/-- The rules that bring a word of the four operators of a site into the order
`b^x, b^y, b^z, c`. -/
private theorem sort_site (j : S) :
    ∀ a b : Fin 4, b < a → (∀ t, m (j, a) * (m (j, b) * t) = -(m (j, b) * (m (j, a) * t)))
      ∧ m (j, a) * m (j, b) = -(m (j, b) * m (j, a)) := fun a b hab => by
  have h : (j, a) ≠ (j, b) := fun e => hab.ne' (Prod.ext_iff.1 e).2
  exact ⟨swap hm h, hm.anticomm _ _ h⟩

omit [Algebra ℂ A] in
/-- **`D² = 1`.** -/
theorem gaugeD_mul_self (j : S) : gaugeD m j * gaugeD m j = 1 := by
  have s := sort_site hm j
  simp only [gaugeD, mul_assoc, (s 1 0 (by decide)).1, (s 2 0 (by decide)).1,
    (s 2 1 (by decide)).1, (s 3 0 (by decide)).1, (s 3 1 (by decide)).1, (s 3 2 (by decide)).1,
    mul_neg, neg_neg, cancel hm, hm.mul_self]

omit [Algebra ℂ A] in
/-- `D_j` anticommutes with the four operators of its site and commutes with all others. -/
private theorem gaugeD_mul_gen (j : S) (x : S × Fin 4) :
    (x.1 = j → gaugeD m j * m x = -(m x * gaugeD m j))
      ∧ (x.1 ≠ j → Commute (gaugeD m j) (m x)) := by
  constructor
  · rintro rfl
    obtain ⟨j, i⟩ := x
    have s := sort_site hm j
    fin_cases i <;>
      simp only [gaugeD, mul_assoc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        (s 1 0 (by decide)).1, (s 2 0 (by decide)).1, (s 2 1 (by decide)).1,
        (s 3 0 (by decide)).1, (s 3 1 (by decide)).1, (s 3 2 (by decide)).1,
        (s 3 0 (by decide)).2, (s 3 1 (by decide)).2, (s 3 2 (by decide)).2, mul_neg, neg_neg,
        cancel hm, hm.mul_self, mul_one]
  · intro hx
    have h : ∀ a : Fin 4, x ≠ (j, a) := fun a e => hx (Prod.ext_iff.1 e).1
    rw [gaugeD, mul_assoc]
    exact ((commute_pair hm (h 0) (h 1)).symm).mul_left (commute_pair hm (h 2) (h 3)).symm

/-- **`σ̃^γ` commutes with `D`**, at every site. -/
theorem commute_spinMajorana_gaugeD (γ : Fin 3) (j k : S) :
    Commute (spinMajorana m γ j) (gaugeD m k) := by
  refine Commute.smul_left (Commute.symm ?_) I
  by_cases h : j = k
  · have h1 := (gaugeD_mul_gen hm k (j, γ.castSucc)).1 h
    have h2 := (gaugeD_mul_gen hm k (j, 3)).1 h
    rw [commute_iff_eq, ← mul_assoc, h1, neg_mul, mul_assoc, h2, mul_neg, neg_neg, mul_assoc]
  · exact ((gaugeD_mul_gen hm k (j, γ.castSucc)).2 h).mul_right
      ((gaugeD_mul_gen hm k (j, 3)).2 h)

/-- **`σ̃^x σ̃^y σ̃^z = i D`.** -/
theorem spinMajorana_xyz (j : S) :
    spinMajorana m 0 j * spinMajorana m 1 j * spinMajorana m 2 j = I • gaugeD m j := by
  have s := sort_site hm j
  have key : m (j, 0) * m (j, 3) * (m (j, 1) * m (j, 3)) * (m (j, 2) * m (j, 3))
      = -gaugeD m j := by
    simp only [gaugeD, mul_assoc, (s 3 1 (by decide)).1, mul_neg, neg_mul, cancel hm]
  have hI : I * I * I = -I := by rw [I_mul_I, neg_one_mul]
  simp only [spinMajorana, Fin.castSucc_zero, Fin.castSucc_one, smul_mul_smul_comm]
  rw [show Fin.castSucc (2 : Fin 3) = (2 : Fin 4) from rfl, key, hI, neg_smul, smul_neg,
    neg_neg]

/-- `σ̃² = 1`. -/
theorem spinMajorana_mul_self (γ : Fin 3) (j : S) :
    spinMajorana m γ j * spinMajorana m γ j = 1 := by
  have h : (j, γ.castSucc) ≠ (j, 3) := fun e =>
    Fin.castSucc_ne_last γ (Prod.ext_iff.1 e).2
  rw [spinMajorana, smul_mul_smul_comm, pair_mul_self hm h, I_mul_I, neg_smul, one_smul, neg_neg]

/-- On the states with `D = 1` the product of two of the `σ̃` is `i` times the third one. -/
theorem spinMajorana_mul_of_gaugeD {j : S} {P : A} (hP : gaugeD m j * P = P) :
    spinMajorana m 0 j * spinMajorana m 1 j * P = I • (spinMajorana m 2 j * P) := by
  have h : spinMajorana m 0 j * spinMajorana m 1 j
      = I • (gaugeD m j * spinMajorana m 2 j) := by
    rw [← smul_mul_assoc, ← spinMajorana_xyz hm, mul_assoc _ _ (spinMajorana m 2 j),
      spinMajorana_mul_self hm, mul_one]
  rw [h, ← (commute_spinMajorana_gaugeD hm 2 j j).eq, smul_mul_assoc, mul_assoc, hP]

/-- Different `σ̃` of one site anticommute. -/
theorem spinMajorana_anticommute {γ δ : Fin 3} (hγδ : γ ≠ δ) (j : S) :
    spinMajorana m γ j * spinMajorana m δ j
      = -(spinMajorana m δ j * spinMajorana m γ j) := by
  have h : ∀ a : Fin 3, (j, (3 : Fin 4)) ≠ (j, a.castSucc) := fun a e =>
    Fin.castSucc_ne_last a (Prod.ext_iff.1 e).2.symm
  have hb : (j, γ.castSucc) ≠ (j, δ.castSucc) := fun e =>
    hγδ (Fin.castSucc_injective _ (Prod.ext_iff.1 e).2)
  have key : ∀ a b : Fin 3, m (j, a.castSucc) * m (j, 3) * (m (j, b.castSucc) * m (j, 3))
      = -(m (j, a.castSucc) * m (j, b.castSucc)) := fun a b => by
    rw [mul_assoc, swap hm (h b), hm.mul_self, mul_one, mul_neg]
  rw [spinMajorana, spinMajorana, smul_mul_smul_comm, smul_mul_smul_comm, key, key,
    hm.anticomm _ _ hb, neg_neg, smul_neg, neg_neg]

/-- The `σ̃` of different sites commute. -/
theorem commute_spinMajorana (γ δ : Fin 3) {j k : S} (h : j ≠ k) :
    Commute (spinMajorana m γ j) (spinMajorana m δ k) := by
  have n : ∀ a b : Fin 4, (j, a) ≠ (k, b) := fun a b e => h (Prod.ext_iff.1 e).1
  exact ((commute_pairs hm (n _ _) (n _ _) (n _ _) (n _ _)).smul_left I).smul_right I

/-- **A link operator**: `σ̃^γ_j σ̃^γ_k = -i u_jk c_j c_k`. -/
theorem spinMajorana_link (γ : Fin 3) {j k : S} (h : j ≠ k) :
    spinMajorana m γ j * spinMajorana m γ k
      = -I • (gaugeLink m γ j k * (m (j, 3) * m (k, 3))) := by
  have n : (j, (3 : Fin 4)) ≠ (k, γ.castSucc) := fun e => h (Prod.ext_iff.1 e).1
  have key : m (j, γ.castSucc) * m (j, 3) * (m (k, γ.castSucc) * m (k, 3))
      = -(m (j, γ.castSucc) * m (k, γ.castSucc) * (m (j, 3) * m (k, 3))) := by
    rw [mul_assoc, swap hm n, mul_neg, mul_assoc]
  rw [spinMajorana, spinMajorana, gaugeLink, smul_mul_smul_comm, key, smul_mul_assoc, smul_smul,
    neg_mul, I_mul_I, neg_neg, one_smul, neg_one_smul, neg_neg]

/-- `u² = 1`. -/
theorem gaugeLink_mul_self (γ : Fin 3) {j k : S} (h : j ≠ k) :
    gaugeLink m γ j k * gaugeLink m γ j k = 1 := by
  have n : (j, γ.castSucc) ≠ (k, γ.castSucc) := fun e => h (Prod.ext_iff.1 e).1
  rw [gaugeLink, smul_mul_smul_comm, pair_mul_self hm n, I_mul_I, neg_smul, one_smul, neg_neg]

/-- `u` commutes with the product `c_l c_n` of any two sites. -/
theorem commute_gaugeLink_pair (γ : Fin 3) (j k l n : S) :
    Commute (gaugeLink m γ j k) (m (l, 3) * m (n, 3)) := by
  have h : ∀ j l : S, (j, γ.castSucc) ≠ (l, 3) := fun j l e =>
    Fin.castSucc_ne_last γ (Prod.ext_iff.1 e).2
  exact (commute_pairs hm (h _ _) (h _ _) (h _ _) (h _ _)).smul_left I

end Algebra

/-! ### The honeycomb lattice -/

variable {L₁ L₂ : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {m : Site L₁ L₂ × Fin 4 → A}

/-- The `u` of the link of the kind `γ` in the cell `v`. -/
def gaugeBond (m : Site L₁ L₂ × Fin 4 → A) (γ : Fin 3) (v : Cell L₁ L₂) : A :=
  gaugeLink m γ (v, 0) (v + linkOffset γ, 1)

/-- The product `σ̃^γ σ̃^γ` of the link of the kind `γ` in the cell `v`. -/
def majoranaLinkOp (m : Site L₁ L₂ × Fin 4 → A) (γ : Fin 3) (v : Cell L₁ L₂) : A :=
  spinMajorana m γ (v, 0) * spinMajorana m γ (v + linkOffset γ, 1)

variable (hm : IsMajoranaFamily m)
include hm

omit [Ring A] [Algebra ℂ A] hm in
private theorem sites_ne (v w : Cell L₁ L₂) : ((v, 0) : Site L₁ L₂) ≠ (w, 1) := by simp

/-- `σ̃^γ σ̃^γ = -i u c c`. -/
theorem majoranaLinkOp_eq (γ : Fin 3) (v : Cell L₁ L₂) :
    majoranaLinkOp m γ v
      = -I • (gaugeBond m γ v * (m ((v, 0), 3) * m ((v + linkOffset γ, 1), 3))) :=
  spinMajorana_link hm γ (sites_ne _ _)

/-- **The `u` commute with each other.** -/
theorem commute_gaugeLink (γ δ : Fin 3) (v w : Cell L₁ L₂) :
    Commute (gaugeBond m γ v) (gaugeBond m δ w) := by
  by_cases h : γ = δ ∧ v = w
  · rw [h.1, h.2]
  have n : ∀ (j k : Site L₁ L₂) (a b : Fin 3),
      (a = b → j ≠ k) → (j, a.castSucc) ≠ (k, b.castSucc) :=
    fun j k a b hjk e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact hjk (Fin.castSucc_injective _ e2) e1
  refine ((commute_pairs hm (n _ _ _ _ fun e he => ?_) (n _ _ _ _ fun _ => sites_ne _ _)
    (n _ _ _ _ fun _ => (sites_ne _ _).symm)
    (n _ _ _ _ fun e he => ?_)).smul_left I).smul_right I
  · exact h ⟨e, (Prod.ext_iff.1 he).1⟩
  · have h1 := (Prod.ext_iff.1 he).1
    subst e
    exact h ⟨rfl, add_right_cancel h1⟩

/-- **The `u` commute with all link operators**: they are conserved. -/
theorem commute_gaugeLink_linkOp (γ δ : Fin 3) (v w : Cell L₁ L₂) :
    Commute (gaugeBond m γ v) (majoranaLinkOp m δ w) := by
  rw [majoranaLinkOp_eq hm]
  exact ((commute_gaugeLink hm γ δ v w).mul_right
    (commute_gaugeLink_pair hm γ _ _ _ _)).smul_right _

omit hm

variable [NeZero L₁] [NeZero L₂]

/-- The Hamiltonian written with the Majorana operators. -/
def majoranaHamiltonian (m : Site L₁ L₂ × Fin 4 → A) (J : Fin 3 → ℝ) : A :=
  -∑ γ, (J γ : ℂ) • ∑ v, majoranaLinkOp m γ v

include hm

/-- `H̃ = i ∑ J_γ u c c`. -/
theorem majoranaHamiltonian_eq (J : Fin 3 → ℝ) :
    majoranaHamiltonian m J = I • ∑ γ, (J γ : ℂ) • ∑ v : Cell L₁ L₂,
      gaugeBond m γ v * (m ((v, 0), 3) * m ((v + linkOffset γ, 1), 3)) := by
  simp only [majoranaHamiltonian, majoranaLinkOp_eq hm, neg_smul, smul_neg, sum_neg_distrib,
    neg_neg, smul_sum, smul_comm _ I]

/-- **Without the gauge operators the Hamiltonian is quadratic**: on a subspace (`P`) where the `u`
are the numbers `η`, `H̃ = i ∑ J_γ η c c`. -/
theorem majoranaHamiltonian_mul_of_gauge (J : Fin 3 → ℝ) (η : Fin 3 → Cell L₁ L₂ → ℂ) {P : A}
    (hP : ∀ γ v, gaugeBond m γ v * P = η γ v • P) :
    majoranaHamiltonian m J * P = (I • ∑ γ, (J γ : ℂ) • ∑ v : Cell L₁ L₂,
      η γ v • (m ((v, 0), 3) * m ((v + linkOffset γ, 1), 3))) * P := by
  have h : ∀ (γ : Fin 3) (v : Cell L₁ L₂),
      gaugeBond m γ v * (m ((v, 0), 3) * m ((v + linkOffset γ, 1), 3)) * P
        = η γ v • (m ((v, 0), 3) * m ((v + linkOffset γ, 1), 3)) * P := fun γ v => by
    have hc : Commute (gaugeBond m γ v) (m ((v, 0), 3) * m ((v + linkOffset γ, 1), 3)) :=
      commute_gaugeLink_pair hm γ _ _ _ _
    rw [hc.eq, mul_assoc, hP, mul_smul_comm, smul_mul_assoc]
  rw [majoranaHamiltonian_eq hm]
  simp only [smul_mul_assoc, sum_mul, h]

end PhysicsMath.CondensedMatter.HoneycombModel
