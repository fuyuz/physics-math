module

public import PhysicsMath.StatisticalMechanics.HeatConduction.Basic

/-!
# The equations of the single correlations and the current of energy

The matrix equation of the second moments, written for the correlations `⟨qₐqᵦ⟩`, `⟨qₐpᵦ⟩` and
`⟨pₐpᵦ⟩` of the particles `a`, `b`, where sites outside `1 … N` are walls. The bonds are
`rₓ = q_{x+1} - qₓ`, `x = 0 … N`.

The **current of energy** from particle `i` to particle `i+1` is the mean power
`-k ⟨rᵢ p_{i+1}⟩` with which the spring between them works on particle `i+1`.

## Physical assumptions
As in `Basic.lean`.

## Main definitions
- `posPos`, `posVel`, `velVel`, `bondVel`, `bondBond`, `current`

## Main results
- `Chain.IsStationaryMoments.posVel_antisymm`: `⟨qₐpᵦ⟩ = -⟨qᵦpₐ⟩`
- `Chain.IsStationaryMoments.velVel_add`: `⟨pₐpᵦ⟩ + ⟨qₐF_b⟩ - (γᵦ + 2λ) ⟨qₐpᵦ⟩ = 0`
- `Chain.IsStationaryMoments.force_balance`
- `Chain.IsStationaryMoments.current_sub_current`: the balance of energy at each particle

## References
- Z. Rieder, J. L. Lebowitz, E. Lieb, *Properties of a harmonic crystal in a stationary
  nonequilibrium state*, J. Math. Phys. **8**, 1073 (1967)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.StatisticalMechanics.HeatConduction

variable {N : ℕ}

/-- The vector that picks out the site `a`; zero for a wall. -/
def siteVec (N a : ℕ) : Fin N → ℝ := fun i => if i.val + 1 = a then 1 else 0

/-- The displacement `qₐ` as a linear function of the state. -/
def posObs (N a : ℕ) : PhaseSpace N := Sum.elim (siteVec N a) 0

/-- The velocity `pₐ` as a linear function of the state. -/
def velObs (N a : ℕ) : PhaseSpace N := Sum.elim 0 (siteVec N a)

/-- The bond `rₓ = q_{x+1} - qₓ` as a linear function of the state. -/
def bondObs (N x : ℕ) : PhaseSpace N := posObs N (x + 1) - posObs N x

/-- The correlation `⟨(u·z)(v·z)⟩` of two linear functions of the state `z`. -/
def corr (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (u v : PhaseSpace N) : ℝ :=
  u ⬝ᵥ (C *ᵥ v)

/-- `⟨qₐqᵦ⟩`. -/
def posPos (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (a b : ℕ) : ℝ :=
  corr C (posObs N a) (posObs N b)

/-- `⟨qₐpᵦ⟩`. -/
def posVel (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (a b : ℕ) : ℝ :=
  corr C (posObs N a) (velObs N b)

/-- `⟨pₐpᵦ⟩`. -/
def velVel (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (a b : ℕ) : ℝ :=
  corr C (velObs N a) (velObs N b)

/-- `⟨rₓpᵦ⟩`. -/
def bondVel (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (x b : ℕ) : ℝ :=
  corr C (bondObs N x) (velObs N b)

/-- `⟨rₓr_y⟩`. -/
def bondBond (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (x y : ℕ) : ℝ :=
  corr C (bondObs N x) (bondObs N y)

variable (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)

theorem siteVec_eq_zero {a : ℕ} (h : ¬(1 ≤ a ∧ a ≤ N)) : siteVec N a = 0 := by
  funext i
  exact ite_eq_right (by omega)

theorem siteVec_val (i : Fin N) : siteVec N (i + 1) = Pi.single i 1 := by
  funext j
  simp [siteVec, Pi.single_apply, Fin.val_inj]

@[simp] theorem siteVec_zero : siteVec N 0 = 0 := siteVec_eq_zero (by omega)

@[simp] theorem posObs_zero : posObs N 0 = 0 := by simp [posObs]

theorem posObs_of_lt {a : ℕ} (h : N < a) : posObs N a = 0 := by
  rw [posObs, siteVec_eq_zero (by omega), Sum.elim_zero_zero]

theorem velObs_val (i : Fin N) : velObs N (i + 1) = Pi.single (.inr i) 1 := by
  rw [velObs, siteVec_val]
  ext (j | j) <;> simp [Pi.single_apply]

theorem velObs_eq_zero {a : ℕ} (h : ¬(1 ≤ a ∧ a ≤ N)) : velObs N a = 0 := by
  rw [velObs, siteVec_eq_zero h, Sum.elim_zero_zero]

@[simp] theorem corr_zero_left (v : PhaseSpace N) : corr C 0 v = 0 := zero_dotProduct _

@[simp] theorem corr_zero_right (u : PhaseSpace N) : corr C u 0 = 0 := by simp [corr]

theorem corr_sub_left (u u' v : PhaseSpace N) : corr C (u - u') v = corr C u v - corr C u' v :=
  sub_dotProduct _ _ _

theorem corr_sub_right (u v v' : PhaseSpace N) : corr C u (v - v') = corr C u v - corr C u v' := by
  rw [corr, mulVec_sub, dotProduct_sub]
  rfl

theorem corr_comm {C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (h : C.IsSymm)
    (u v : PhaseSpace N) : corr C u v = corr C v u := by
  rw [corr, dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  rfl

theorem velVel_val (i j : Fin N) : velVel C (i + 1) (j + 1) = C (.inr i) (.inr j) := by
  rw [velVel, corr, velObs_val, velObs_val, mulVec_single_one, single_one_dotProduct]
  rfl

theorem bondVel_eq (x b : ℕ) : bondVel C x b = posVel C (x + 1) b - posVel C x b :=
  corr_sub_left C _ _ _

theorem bondBond_eq (x y : ℕ) :
    bondBond C x y = posPos C (x + 1) (y + 1) - posPos C (x + 1) y
      - (posPos C x (y + 1) - posPos C x y) := by
  simp only [bondBond, bondObs, corr_sub_left, corr_sub_right, posPos]
  ring

private theorem sum_mul_siteVec (v : Fin N → ℝ) (a : ℕ) :
    ∑ j, v j * siteVec N a j = wall v a := by
  simp only [siteVec, mul_ite, mul_one, mul_zero]
  exact sum_ite_eq_wall v a

private theorem siteVec_dotProduct (v : Fin N → ℝ) (a : ℕ) : siteVec N a ⬝ᵥ v = wall v a := by
  rw [dotProduct_comm]
  exact sum_mul_siteVec v a

namespace Chain

/-- The current of energy from particle `i` to particle `i+1`, `-k ⟨rᵢ p_{i+1}⟩`. -/
def current (S : Chain N) (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (i : ℕ) : ℝ :=
  -(S.stiffness * bondVel C i (i + 1))

namespace IsStationaryMoments

variable {S : Chain N} {C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
  (h : S.IsStationaryMoments C)
include h

/-- The entries of the equation `A C + C Aᵀ + D = 0` in the block of the positions. -/
private theorem entry_pos_pos (i j : Fin N) :
    C (.inr i) (.inl j) + C (.inl i) (.inr j) = 0 := by
  have := congrFun (congrFun h.balance (.inl i)) (.inl j)
  simp only [momentMatrix, momentSource, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply,
    transpose_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, zero_mul,
    sum_const_zero, zero_add, Matrix.one_apply, ite_mul, one_mul, sum_ite_eq, mem_univ, ite_true,
    mul_zero, mul_ite, mul_one, diagonal_apply, Sum.inl.injEq, Sum.elim_inl,
    Pi.zero_apply, ite_self, add_zero] at this
  exact this

omit h in
/-- The rows of `A C` that belong to the velocities. -/
private theorem momentMatrix_mul_apply (i : Fin N) (c : Fin N ⊕ Fin N) :
    (S.momentMatrix * C) (.inr i) c
      = -(springMatrix N S.stiffness *ᵥ fun l => C (.inl l) c) i
        - (S.friction i + 2 * S.rate) * C (.inr i) c := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [momentMatrix, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply, neg_mul,
    sum_neg_distrib, diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mulVec,
    dotProduct]
  ring

private theorem mul_momentMatrix_transpose_apply (a b : Fin N ⊕ Fin N) :
    (C * S.momentMatrixᵀ) a b = (S.momentMatrix * C) b a := by
  rw [← transpose_apply (C * S.momentMatrixᵀ), transpose_mul, transpose_transpose, h.isSymm.eq]

/-- `⟨qₐpᵦ⟩ + ⟨qᵦpₐ⟩ = 0`. -/
theorem posVel_antisymm (a b : ℕ) : posVel C a b + posVel C b a = 0 := by
  by_cases ha : 1 ≤ a ∧ a ≤ N
  swap
  · simp [posVel, posObs, velObs, siteVec_eq_zero ha]
  by_cases hb : 1 ≤ b ∧ b ≤ N
  swap
  · simp [posVel, posObs, velObs, siteVec_eq_zero hb]
  obtain ⟨i, rfl⟩ : ∃ i : Fin N, a = i + 1 := ⟨⟨a - 1, by omega⟩, by simp; omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin N, b = j + 1 := ⟨⟨b - 1, by omega⟩, by simp; omega⟩
  have hP : ∀ i j : Fin N, posVel C (i + 1) (j + 1) = C (.inl i) (.inr j) := by
    intro i j
    have e : posObs N (i + 1) = Pi.single (.inl i) 1 := by
      rw [posObs, siteVec_val]
      ext (l | l) <;> simp [Pi.single_apply]
    rw [posVel, corr, e, velObs_val, mulVec_single_one, single_one_dotProduct]
    rfl
  rw [hP, hP]
  linear_combination h.entry_pos_pos i j + h.isSymm.apply (.inr i) (.inl j)

theorem posVel_self (a : ℕ) : posVel C a a = 0 := by
  linarith [h.posVel_antisymm a a]

/-- `⟨pₐpᵦ⟩ + ⟨qₐ F_b⟩ - (γᵦ + 2λ) ⟨qₐpᵦ⟩ = 0` for a particle `b`, where `a` is any site. -/
theorem velVel_add (a : ℕ) {b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) :
    velVel C a b + S.stiffness * (posPos C a (b + 1) - 2 * posPos C a b + posPos C a (b - 1))
      - (wall S.friction b + 2 * S.rate) * posVel C a b = 0 := by
  by_cases ha : 1 ≤ a ∧ a ≤ N
  swap
  · simp [velVel, posPos, posVel, posObs, velObs, siteVec_eq_zero ha]
  obtain ⟨i, rfl⟩ : ∃ i : Fin N, a = i + 1 := ⟨⟨a - 1, by omega⟩, by simp; omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin N, b = j + 1 := ⟨⟨b - 1, by omega⟩, by simp; omega⟩
  have e : posObs N (i + 1) = Pi.single (.inl i) 1 := by
    rw [posObs, siteVec_val]
    ext (l | l) <;> simp [Pi.single_apply]
  have hV : posVel C (i + 1) (j + 1) = C (.inl i) (.inr j) := by
    rw [posVel, corr, e, velObs_val, mulVec_single_one, single_one_dotProduct]
    rfl
  have hX : ∀ c, posPos C (i + 1) c = wall (fun l => C (.inl i) (.inl l)) c := by
    intro c
    rw [posPos, corr, e, single_one_dotProduct, ← sum_mul_siteVec]
    simp [mulVec, dotProduct, Fintype.sum_sum_type, posObs]
  have hb2 := congrFun (congrFun h.balance (.inl i)) (.inr j)
  have hAC : (S.momentMatrix * C) (.inl i) (.inr j) = C (.inr i) (.inr j) := by
    simp [Matrix.mul_apply, momentMatrix, Fintype.sum_sum_type, Matrix.one_apply]
  have hD : S.momentSource C (.inl i) (.inr j) = 0 := by simp [momentSource]
  have hsym : (fun l => C (.inl l) (.inl i)) = fun l => C (.inl i) (.inl l) :=
    funext fun l => h.isSymm.apply _ _
  rw [Matrix.add_apply, Matrix.add_apply, hAC, h.mul_momentMatrix_transpose_apply,
    momentMatrix_mul_apply, hD, hsym, springMatrix_mulVec, h.isSymm.apply (.inl i) (.inr j),
    add_zero, Matrix.zero_apply] at hb2
  simp only [wall_apply] at hb2
  simp only [velVel_val, hX, hV, wall_apply, Nat.add_sub_cancel]
  linear_combination hb2

/-- The correlations of the velocities with the forces:
`⟨F_a pᵦ⟩ + ⟨pₐ F_b⟩ - (γₐ + γᵦ + 4λ) ⟨pₐpᵦ⟩ + δₐᵦ (2γₐθₐ + 4λ⟨pₐ²⟩) = 0`. -/
theorem force_balance {a b : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) (hb : 1 ≤ b) (hbN : b ≤ N) :
    S.stiffness * (posVel C (a + 1) b - 2 * posVel C a b + posVel C (a - 1) b)
      + S.stiffness * (posVel C (b + 1) a - 2 * posVel C b a + posVel C (b - 1) a)
      - (wall S.friction a + wall S.friction b + 4 * S.rate) * velVel C a b
      + (if a = b then 2 * wall S.friction a * wall S.temperature a + 4 * S.rate * velVel C a a
        else 0) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin N, a = i + 1 := ⟨⟨a - 1, by omega⟩, by simp; omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin N, b = j + 1 := ⟨⟨b - 1, by omega⟩, by simp; omega⟩
  have hZ : ∀ (j : Fin N) c, posVel C c (j + 1) = wall (fun l => C (.inl l) (.inr j)) c := by
    intro j c
    rw [posVel, corr, velObs_val, mulVec_single_one, ← siteVec_dotProduct]
    simp [dotProduct, Fintype.sum_sum_type, posObs, Matrix.col]
  have hb2 := congrFun (congrFun h.balance (.inr i)) (.inr j)
  rw [Matrix.add_apply, Matrix.add_apply, h.mul_momentMatrix_transpose_apply,
    momentMatrix_mul_apply, momentMatrix_mul_apply, springMatrix_mulVec,
    springMatrix_mulVec, h.isSymm.apply (.inr i) (.inr j), Matrix.zero_apply] at hb2
  have hD : S.momentSource C (.inr i) (.inr j)
      = if i = j then 2 * S.friction i * S.temperature i + 4 * S.rate * C (.inr i) (.inr i)
        else 0 := by
    simp [momentSource, diagonal_apply]
  have hij : (i.val + 1 = j.val + 1) = (i = j) := by simp [Fin.val_inj]
  rw [hD] at hb2
  simp only [wall_apply] at hb2
  simp only [hZ, velVel_val, wall_apply, Nat.add_sub_cancel, hij]
  linear_combination hb2

/-- **The balance of energy at a particle**: the current that leaves minus the current that arrives
is the power of the bath. The reversals do not change the energy. -/
theorem current_sub_current {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) :
    S.current C i - S.current C (i - 1)
      = wall S.friction i * (wall S.temperature i - velVel C i i) := by
  have h1 := h.force_balance hi hiN hi hiN
  rw [ite_eq_left rfl, h.posVel_self] at h1
  have h2 := h.posVel_antisymm (i + 1) i
  have h3 : i - 1 + 1 = i := by omega
  simp only [current, bondVel_eq, h3, h.posVel_self]
  linear_combination -h1 / 2 + S.stiffness * h2

omit h in
@[simp] theorem current_zero : S.current C 0 = -(S.stiffness * posVel C 1 1) := by
  simp [current, bondVel_eq, posVel]

omit h in
theorem current_last : S.current C N = S.stiffness * posVel C N (N + 1) := by
  have h1 : posVel C (N + 1) (N + 1) = 0 := by simp [posVel, posObs_of_lt]
  simp [current, bondVel_eq, h1]

end IsStationaryMoments

end Chain

end PhysicsMath.StatisticalMechanics.HeatConduction
