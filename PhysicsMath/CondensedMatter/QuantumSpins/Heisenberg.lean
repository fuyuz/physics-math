module

public import PhysicsMath.CondensedMatter.QuantumSpins.Basic
public import PhysicsMath.Mathematics.PosSemidefMatrix

/-!
# The Heisenberg model: total spin and the ferromagnet

The Hamiltonian `H = ∑_{x,y} J_xy S_x · S_y` of spins `s = n/2` on a finite set of sites is
invariant under rotations. For ferromagnetic couplings, `H = -∑ J_xy S_x · S_y` with `J ≥ 0`
between different sites, its smallest eigenvalue is found, and every state of maximal total spin
has this energy: in particular every state in which all spins point in the same direction.

## Physical assumptions
None beyond the postulates of quantum mechanics; the Hamiltonian describes the system.

## Main definitions
- `heisenberg n J`: `∑ x, ∑ y, J x y • S_x · S_y`
- `totalSpinSq n X`: `(∑_{x ∈ X} S_x)²`
- `totalTriple n X`: the total spin of `X` as an angular momentum
- `maxSpinDot n x y`: `s (s + 1)` if `x = y`, and `s²` otherwise
- `ferromagnetEnergy n J`: `-∑ x, ∑ y, J x y * maxSpinDot n x y`

## Main results
- `totalSpin_commute_heisenberg`: the total spin is conserved
- `posSemidef_totalSpinSq`: `(∑_{x ∈ X} S_x)² ≤ |X| s (|X| s + 1)`
- `posSemidef_spinDot`: `S_x · S_y ≤ s²` for `x ≠ y`
- `posSemidef_heisenberg_ferromagnet`: `ferromagnetEnergy` is a lower bound of the energy
- `heisenberg_mulVec_of_maxSpin`: every state of maximal total spin attains it
- `heisenberg_mulVec_allUp`, `totalSpinSq_mulVec_allUp`: the state with all spins up is one

## Not covered
That for a connected lattice there are no other ground states is not proved.

## References
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), ch. 2
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.QuantumMechanics.AngularMomentum
  PhysicsMath.Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (n : ℕ)

/-! ### The Hamiltonian -/

/-- The **Heisenberg Hamiltonian** `∑_{x,y} J_xy S_x · S_y`. -/
noncomputable def heisenberg (J : Λ → Λ → ℝ) : SpinOp Λ n :=
  ∑ x, ∑ y, (J x y : ℂ) • spinDot n x y

/-- The Heisenberg Hamiltonian is Hermitian. -/
theorem isHermitian_heisenberg (J : Λ → Λ → ℝ) : (heisenberg n J).IsHermitian := by
  change (heisenberg n J)ᴴ = heisenberg n J
  simp only [heisenberg, conjTranspose_sum, conjTranspose_smul, (isHermitian_spinDot n _ _).eq,
    Complex.star_def, Complex.conj_ofReal]

/-- **Conservation of the total spin**: it commutes with the Hamiltonian. -/
theorem totalSpin_commute_heisenberg (J : Λ → Λ → ℝ) (a : Fin 3) :
    Commute (totalSpin n univ a) (heisenberg n J) :=
  Commute.sum_right _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ =>
    (totalSpin_commute_spinDot n a x y).smul_right _

/-- Relabelling the sites moves a spin operator to the new site. -/
theorem spin_submatrix_sites {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ'] (f : Λ ≃ Λ') (x : Λ)
    (a : Fin 3) :
    (spin n (f x) a).submatrix (Equiv.arrowCongr f (Equiv.refl (Fin (n + 1))))
        (Equiv.arrowCongr f (Equiv.refl (Fin (n + 1))))
      = spin n x a := by
  set e := Equiv.arrowCongr f (Equiv.refl (Fin (n + 1))) with he
  have happ : ∀ (c : Config fun _ : Λ => Fin (n + 1)) x, e c (f x) = c x := fun c x => by
    simp [he, Equiv.arrowCongr]
    exact congrArg c (f.symm_apply_apply x)
  ext c d
  have h : (∀ y, y ≠ f x → e c y = e d y) ↔ ∀ y, y ≠ x → c y = d y := by
    refine ⟨fun h y hy => ?_, fun h y hy => ?_⟩
    · rw [← happ c, ← happ d]
      exact h _ fun he => hy (f.injective he)
    · obtain ⟨z, rfl⟩ := f.surjective y
      rw [happ, happ]
      exact h z fun he => hy (congrArg f he)
  simp only [submatrix_apply, spin, onSite_apply, h, happ]

/-- Relabelling the sites relabels the couplings of a Heisenberg Hamiltonian. -/
theorem heisenberg_submatrix_sites {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ'] (f : Λ ≃ Λ')
    (C : Λ' → Λ' → ℝ) :
    (heisenberg n C).submatrix (Equiv.arrowCongr f (Equiv.refl (Fin (n + 1))))
        (Equiv.arrowCongr f (Equiv.refl (Fin (n + 1))))
      = heisenberg n fun x y => C (f x) (f y) := by
  set e := Equiv.arrowCongr f (Equiv.refl (Fin (n + 1))) with he
  have hdot : ∀ x y : Λ, (spinDot n (f x) (f y)).submatrix e e = spinDot n x y := by
    intro x y
    have hmul : ∀ a, (spin n (f x) a * spin n (f y) a).submatrix e e
        = spin n x a * spin n y a := fun a => by
      rw [← submatrix_mul_equiv _ _ _ e, spin_submatrix_sites, spin_submatrix_sites]
    ext c d
    simp only [spinDot, submatrix_apply, Matrix.sum_apply]
    exact sum_congr rfl fun a _ => congrFun (congrFun (hmul a) c) d
  rw [heisenberg, heisenberg]
  conv_lhs => rw [← f.sum_comp]
  ext c d
  simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [← f.sum_comp]
  exact sum_congr rfl fun y _ => congrArg _ (congrFun (congrFun (hdot x y) c) d)

/-! ### The square of the total spin -/

/-- The square `(∑_{x ∈ X} S_x)²` of the total spin of the sites in `X`. -/
noncomputable def totalSpinSq (X : Finset Λ) : SpinOp Λ n :=
  ∑ a, totalSpin n X a * totalSpin n X a

/-- `(∑ S_x)² = ∑_{x,y} S_x · S_y`. -/
theorem totalSpinSq_eq_sum (X : Finset Λ) :
    totalSpinSq n X = ∑ x ∈ X, ∑ y ∈ X, spinDot n x y := by
  simp only [totalSpinSq, totalSpin, sum_mul_sum, spinDot]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

/-- The square of the total spin is Hermitian. -/
theorem isHermitian_totalSpinSq (X : Finset Λ) : (totalSpinSq n X).IsHermitian := by
  change (totalSpinSq n X)ᴴ = totalSpinSq n X
  simp only [totalSpinSq, conjTranspose_sum, conjTranspose_mul, (isHermitian_totalSpin n X _).eq]

/-- The total spin of the sites in `X` is an angular momentum, with `ħ = 1`. -/
noncomputable def totalTriple (X : Finset Λ) :
    Triple 1 (EuclideanSpace ℂ (Config fun _ : Λ => Fin (n + 1))) where
  obs a := ⟨toEuclideanCLM (𝕜 := ℂ) (totalSpin n X a), by
    rw [selfAdjoint.mem_iff, ← map_star, star_eq_conjTranspose,
      (isHermitian_totalSpin n X a).eq]⟩
  hbar_pos := one_pos
  comm₁₂ := by
    rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, totalSpin_lie₀₁, map_smul,
      Complex.ofReal_one, mul_one]
  comm₂₃ := by
    rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, totalSpin_lie₁₂, map_smul,
      Complex.ofReal_one, mul_one]
  comm₃₁ := by
    rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, totalSpin_lie₂₀, map_smul,
      Complex.ofReal_one, mul_one]

/-- The `z` component of the total spin is diagonal in the basis of configurations. -/
theorem totalSpin_two_eq_diagonal (X : Finset Λ) :
    totalSpin n X 2
      = diagonal fun σ : Λ → Fin (n + 1) => ∑ x ∈ X, ((n / 2 - (σ x : ℕ) : ℝ) : ℂ) := by
  simp only [totalSpin, spin_two_eq_diagonal]
  ext σ τ
  rw [Matrix.sum_apply]
  simp only [diagonal_apply]
  split_ifs
  · rfl
  · exact sum_const_zero

/-- Every eigenvalue of `(∑_{x ∈ X} S_x)²` is at most `|X| s (|X| s + 1)`. -/
private theorem totalSpinSq_eigenvalue_le (X : Finset Λ) (μ : ℝ)
    (v : Config (fun _ : Λ => Fin (n + 1)) → ℂ) (hv : v ≠ 0)
    (h : totalSpinSq n X *ᵥ v = (μ : ℂ) • v) :
    μ ≤ (X.card * (n / 2)) * (X.card * (n / 2) + 1) := by
  set A := totalTriple n X with hA
  have hsq : A.sq = toEuclideanCLM (𝕜 := ℂ) (totalSpinSq n X) := by
    rw [totalSpinSq, Fin.sum_univ_three, map_add, map_add, map_mul, map_mul, map_mul]
    rfl
  have hw : (WithLp.toLp 2 v : EuclideanSpace ℂ (Config fun _ : Λ => Fin (n + 1))) ≠ 0 :=
    fun h0 => hv ((WithLp.toLp_eq_zero 2).1 h0)
  have heig : A.sq (WithLp.toLp 2 v) = (μ : ℂ) • WithLp.toLp 2 v := by
    rw [hsq, toEuclideanCLM_toLp, h, WithLp.toLp_smul]
  obtain ⟨m, hm⟩ := A.exists_sq_eq_casimir hw heig
  obtain ⟨u, hu, -, h3⟩ := (A.third_eigenvalue_iff ⟨_, hw, hm ▸ heig⟩ _).2 ⟨0, m.zero_le, rfl⟩
  have h3' : totalSpin n X 2 *ᵥ u.ofLp = ((1 * (m / 2 - (0 : ℕ)) : ℝ) : ℂ) • u.ofLp := by
    have := congrArg WithLp.ofLp h3
    rwa [WithLp.ofLp_smul] at this
  obtain ⟨σ, hσ⟩ : ∃ σ, u.ofLp σ ≠ 0 :=
    Function.ne_iff.1 fun h0 => hu ((WithLp.ofLp_eq_zero 2).1 h0)
  have hentry := congrFun h3' σ
  rw [totalSpin_two_eq_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hentry
  have hval : ∑ x ∈ X, ((n : ℝ) / 2 - (σ x : ℕ)) = m / 2 := by
    have := mul_right_cancel₀ hσ hentry
    rw [one_mul, Nat.cast_zero, sub_zero, ← Complex.ofReal_sum] at this
    exact Complex.ofReal_injective this
  have hle : (m : ℝ) / 2 ≤ X.card * (n / 2) := by
    rw [← hval, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => sub_le_self _ (Nat.cast_nonneg _)
  have hμ : μ = m / 2 * (m / 2 + 1) := by
    rw [casimir, one_pow, one_mul] at hm
    exact_mod_cast hm
  rw [hμ]
  have h0 : (0 : ℝ) ≤ m / 2 := by positivity
  exact mul_le_mul hle (by linarith) (by linarith) (h0.trans hle)

/-- **The largest total spin** of `|X|` spins `s` is `|X| s`:
`(∑_{x ∈ X} S_x)² ≤ |X| s (|X| s + 1)`. -/
theorem posSemidef_totalSpinSq (X : Finset Λ) :
    ((((X.card * (n / 2)) * (X.card * (n / 2) + 1) : ℝ) : ℂ) • 1 - totalSpinSq n X).PosSemidef := by
  have hH : ((((X.card * (n / 2)) * (X.card * (n / 2) + 1) : ℝ) : ℂ) • (1 : SpinOp Λ n)
      - totalSpinSq n X).IsHermitian := by
    refine IsHermitian.sub ?_ (isHermitian_totalSpinSq n X)
    exact isHermitian_one.smul (Complex.conj_ofReal _)
  refine posSemidef_of_forall_eigenvalue_nonneg hH fun μ v hv h => ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec] at h
  have h' : totalSpinSq n X *ᵥ v
      = ((((X.card * (n / 2)) * (X.card * (n / 2) + 1) - μ : ℝ)) : ℂ) • v := by
    rw [Complex.ofReal_sub, sub_smul, ← h, sub_sub_cancel]
  have := totalSpinSq_eigenvalue_le n X _ v hv h'
  linarith

/-! ### The ferromagnet -/

/-- The largest value of `S_x · S_y`: `s (s + 1)` at one site, `s²` for two sites. -/
noncomputable def maxSpinDot (x y : Λ) : ℝ :=
  if x = y then n / 2 * (n / 2 + 1) else (n / 2) ^ 2

/-- **`S_x · S_y ≤ s²`** for two different sites (and `= s (s + 1)` at one site). -/
theorem posSemidef_spinDot (x y : Λ) :
    ((maxSpinDot n x y : ℂ) • 1 - spinDot n x y).PosSemidef := by
  rcases eq_or_ne x y with rfl | h
  · rw [maxSpinDot, ite_eq_left rfl, spinDot_self, sub_self]
    exact PosSemidef.zero
  have htot : totalSpinSq n {x, y}
      = ((2 * (n / 2 * (n / 2 + 1)) : ℝ) : ℂ) • 1 + (2 : ℂ) • spinDot n x y := by
    rw [totalSpinSq_eq_sum, sum_pair h, sum_pair h, sum_pair h, spinDot_self, spinDot_self,
      spinDot_comm n y x]
    push_cast
    module
  have key : (maxSpinDot n x y : ℂ) • 1 - spinDot n x y
      = (2⁻¹ : ℂ) • ((((({x, y} : Finset Λ).card * (n / 2))
          * (({x, y} : Finset Λ).card * (n / 2) + 1) : ℝ) : ℂ) • 1 - totalSpinSq n {x, y}) := by
    rw [htot, card_pair h, maxSpinDot, ite_eq_right h]
    push_cast
    module
  rw [key]
  exact (posSemidef_totalSpinSq n {x, y}).smul (inv_nonneg.2 zero_le_two)

/-- The energy `-∑ J_xy maxSpinDot` of the ferromagnet. -/
noncomputable def ferromagnetEnergy (J : Λ → Λ → ℝ) : ℝ :=
  -∑ x, ∑ y, J x y * maxSpinDot n x y

/-- `H - E` of the ferromagnet is the sum of the positive operators `J_xy (s² - S_x · S_y)`. -/
private theorem heisenberg_neg_sub (J : Λ → Λ → ℝ) :
    heisenberg n (-J) - (ferromagnetEnergy n J : ℂ) • 1
      = ∑ x, ∑ y, (J x y : ℂ) • ((maxSpinDot n x y : ℂ) • 1 - spinDot n x y) := by
  simp only [heisenberg, ferromagnetEnergy, Pi.neg_apply, Complex.ofReal_neg, neg_smul,
    sum_neg_distrib, smul_sub, smul_smul, sum_sub_distrib, Complex.ofReal_sum, Complex.ofReal_mul,
    sum_smul]
  abel

/-- **The ground state energy of the ferromagnet**: `H = -∑ J_xy S_x · S_y` with `J_xy ≥ 0` for
`x ≠ y` has no energy below `ferromagnetEnergy`. -/
theorem posSemidef_heisenberg_ferromagnet {J : Λ → Λ → ℝ} (hJ : ∀ x y, x ≠ y → 0 ≤ J x y) :
    (heisenberg n (-J) - (ferromagnetEnergy n J : ℂ) • 1).PosSemidef := by
  rw [heisenberg_neg_sub]
  refine posSemidef_sum _ fun x _ => posSemidef_sum _ fun y _ => ?_
  rcases eq_or_ne x y with rfl | h
  · rw [maxSpinDot, ite_eq_left rfl, spinDot_self, sub_self, smul_zero]
    exact PosSemidef.zero
  · exact (posSemidef_spinDot n x y).smul (Complex.zero_le_real.2 (hJ x y h))

omit [Fintype Λ] in
/-- `∑_{x,y ∈ X} maxSpinDot = |X| s (|X| s + 1)`. -/
theorem sum_maxSpinDot (X : Finset Λ) :
    ∑ x ∈ X, ∑ y ∈ X, maxSpinDot n x y = (X.card * (n / 2)) * (X.card * (n / 2) + 1) := by
  have h : ∀ x y : Λ, maxSpinDot n x y
      = ((n : ℝ) / 2) ^ 2 + if x = y then (n : ℝ) / 2 else 0 := by
    intro x y
    unfold maxSpinDot
    split_ifs <;> ring
  simp only [h, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, sum_ite_mem, inter_self]
  ring

/-- **Every state of maximal total spin is a ground state of the ferromagnet**: if
`(∑ S_x)² v = N s (N s + 1) v`, then `H v = E v` with `E = ferromagnetEnergy`. -/
theorem heisenberg_mulVec_of_maxSpin (J : Λ → Λ → ℝ) {v : Config (fun _ : Λ => Fin (n + 1)) → ℂ}
    (hv : totalSpinSq n univ *ᵥ v
      = (((Fintype.card Λ * (n / 2)) * (Fintype.card Λ * (n / 2) + 1) : ℝ) : ℂ) • v) :
    heisenberg n (-J) *ᵥ v = (ferromagnetEnergy n J : ℂ) • v := by
  have hsum : (∑ p : Λ × Λ, ((maxSpinDot n p.1 p.2 : ℂ) • 1 - spinDot n p.1 p.2)) *ᵥ v = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_sub_distrib]
    rw [← totalSpinSq_eq_sum, sub_mulVec, hv, ← card_univ, ← sum_maxSpinDot]
    simp only [Complex.ofReal_sum, sum_smul, sum_mulVec, smul_mulVec, one_mulVec, sub_self]
  have hzero : ∀ x y : Λ, ((maxSpinDot n x y : ℂ) • 1 - spinDot n x y) *ᵥ v = 0 := fun x y =>
    mulVec_eq_zero_of_sum_posSemidef (fun p _ => posSemidef_spinDot n p.1 p.2) hsum
      (mem_univ (x, y))
  have h : (heisenberg n (-J) - (ferromagnetEnergy n J : ℂ) • 1) *ᵥ v = 0 := by
    rw [heisenberg_neg_sub]
    simp only [sum_mulVec, smul_mulVec (_ : ℂ) ((_ : ℂ) • (1 : SpinOp Λ n) - _), hzero,
      smul_zero, sum_const_zero]
  rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h

/-! ### The state with all spins up -/

/-- The state in which every spin has `S^z = s`. -/
def allUp : Config (fun _ : Λ => Fin (n + 1)) → ℂ := ket 0

/-- `S_x^+` annihilates the state with all spins up. -/
theorem ladderUp_mulVec_allUp (x : Λ) : ladderUp n x *ᵥ allUp n = 0 := by
  rw [ladderUp_eq, allUp, onSite_mulVec_ket]
  refine sum_eq_zero fun q _ => ?_
  rw [raiseMatrix, ite_eq_right (by simp), zero_smul]

/-- `S_x · S_y` has its largest value on the state with all spins up. -/
theorem spinDot_mulVec_allUp (x y : Λ) :
    spinDot n x y *ᵥ allUp n = (maxSpinDot n x y : ℂ) • allUp n := by
  rcases eq_or_ne x y with rfl | h
  · rw [maxSpinDot, ite_eq_left rfl, spinDot_self, smul_mulVec, one_mulVec]
  have hz : ∀ z : Λ, spin n z 2 *ᵥ allUp n = ((n / 2 : ℝ) : ℂ) • allUp n := fun z => by
    rw [allUp, spin_two_mulVec_ket, Pi.zero_apply, Fin.val_zero, Nat.cast_zero, sub_zero]
  have hcomm : Commute (ladderUp n x) (ladderDown n y) := by
    rw [ladderUp_eq, ladderDown_eq]
    exact (isSupportedOn_onSite x _).commute (isSupportedOn_onSite y _) (disjoint_singleton.2 h)
  rw [spinDot_eq_ladder, add_mulVec, smul_mulVec, add_mulVec, hcomm.eq, ← mulVec_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, ladderUp_mulVec_allUp, ladderUp_mulVec_allUp, mulVec_zero,
    mulVec_zero, add_zero, smul_zero, add_zero, hz, mulVec_smul, hz, smul_smul, maxSpinDot,
    ite_eq_right h]
  push_cast
  ring_nf

/-- In the state with all spins up the spins of any set `X` of sites have their largest total
spin `|X| s`. -/
theorem totalSpinSq_mulVec_allUp (X : Finset Λ) :
    totalSpinSq n X *ᵥ (allUp n : Config (fun _ : Λ => Fin (n + 1)) → ℂ)
      = (((X.card * (n / 2)) * (X.card * (n / 2) + 1) : ℝ) : ℂ) • allUp n := by
  rw [totalSpinSq_eq_sum, ← sum_maxSpinDot]
  simp only [sum_mulVec, spinDot_mulVec_allUp, Complex.ofReal_sum, sum_smul]

/-- The state with all spins up is a ground state of the ferromagnet. Together with
`posSemidef_heisenberg_ferromagnet` this shows that the lower bound is the smallest eigenvalue. -/
theorem heisenberg_mulVec_allUp (J : Λ → Λ → ℝ) :
    heisenberg n (-J) *ᵥ (allUp n : Config (fun _ : Λ => Fin (n + 1)) → ℂ)
      = (ferromagnetEnergy n J : ℂ) • allUp n :=
  heisenberg_mulVec_of_maxSpin n J (card_univ (α := Λ) ▸ totalSpinSq_mulVec_allUp n univ)

end PhysicsMath.CondensedMatter.QuantumSpins
