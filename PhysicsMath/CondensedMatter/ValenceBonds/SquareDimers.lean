module

public import PhysicsMath.CondensedMatter.ValenceBonds.RokhsarKivelson

/-!
# Dimers on the square lattice

On the torus `L₁ × L₂` (both even) a dimer configuration covers every site exactly once. A move
turns two parallel dimers of a square. The Hamiltonian of Rokhsar and Kivelson,
`∑_squares (-t (|=⟩⟨‖| + h.c.) + V (|=⟩⟨=| + |‖⟩⟨‖|))`, is at `V = t` of the form of
`RokhsarKivelson`, and for `V ≥ t ≥ 0` it is positive. A configuration without two parallel dimers
on a square has energy zero.

The winding numbers and the ground states that they separate are in `DimerWindings`.

## Physical assumptions
The Hamiltonian on the configurations of dimers is a model: it is an input that describes the
system. The configurations are taken as an orthonormal basis.

## Main definitions
- `DimerCovering L₁ L₂`, `IsFlippable v C`, `flipCovering v C`
- `dimerHamiltonian t V`, `dimerWeight t`

## Main results
- `dimerHamiltonian_eq`, `posSemidef_dimerHamiltonian`
- `dimerHamiltonian_mulVec_single_of_not_flippable`

## Not covered
The liquid of dimers on the triangular lattice, correlations of the ground states, the relation to
spins one half.

## References
- D. S. Rokhsar, S. A. Kivelson, *Superconductivity and the quantum hard-core dimer gas*,
  Phys. Rev. Lett. **61**, 2376 (1988), doi 10.1103/PhysRevLett.61.2376
- C. L. Henley, *From classical to quantum dynamics at Rokhsar–Kivelson points*,
  J. Phys.: Condens. Matter **16**, S891 (2004), doi 10.1088/0953-8984/16/11/045
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ValenceBonds

open Matrix Finset

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

variable (L₁ L₂) in
/-- The bonds of the torus: `(v, 0)` joins `v` and `v + (1,0)`, `(v, 1)` joins `v` and
`v + (0,1)`. -/
abbrev Bond := (ZMod L₁ × ZMod L₂) × Fin 2

/-- The step along the direction `j`. -/
def step (j : Fin 2) : ZMod L₁ × ZMod L₂ := if j = 0 then (1, 0) else (0, 1)

/-- The number of dimers of `C` at the site `w`. -/
def dimerCount (C : Finset (Bond L₁ L₂)) (w : ZMod L₁ × ZMod L₂) : ℕ :=
  ∑ e ∈ C, ((if e.1 = w then 1 else 0) + if e.1 + step e.2 = w then 1 else 0)

variable (L₁ L₂) in
/-- **A dimer covering**: a set of bonds with exactly one dimer at every site. -/
abbrev DimerCovering := {C : Finset (Bond L₁ L₂) // ∀ w, dimerCount C w = 1}

/-- The two parallel bonds in the direction `j` of the square with the lower left corner `v`. -/
def squarePair (v : ZMod L₁ × ZMod L₂) (j : Fin 2) : Finset (Bond L₁ L₂) :=
  {(v, j), (v + step (j + 1), j)}

/-- The square at `v` carries two parallel dimers. -/
def IsFlippable (v : ZMod L₁ × ZMod L₂) (C : DimerCovering L₁ L₂) : Prop :=
  squarePair v 0 ⊆ C.1 ∨ squarePair v 1 ⊆ C.1

instance (v : ZMod L₁ × ZMod L₂) (C : DimerCovering L₁ L₂) : Decidable (IsFlippable v C) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by omega

/-! ### The moves -/

section Moves

variable [Fact (1 < L₁)] [Fact (1 < L₂)]

omit [NeZero L₁] [NeZero L₂] in
private theorem step_ne_zero (j : Fin 2) : (step j : ZMod L₁ × ZMod L₂) ≠ 0 := by
  rcases fin_two_cases j with rfl | rfl <;> simp [step, Prod.ext_iff]

omit [NeZero L₁] [NeZero L₂] in
/-- A sum over a pair of parallel bonds. -/
theorem sum_squarePair {A : Type*} [AddCommMonoid A] (v : ZMod L₁ × ZMod L₂) (j : Fin 2)
    (g : Bond L₁ L₂ → A) :
    ∑ e ∈ squarePair v j, g e = g (v, j) + g (v + step (j + 1), j) :=
  sum_pair fun h => step_ne_zero (j + 1) (left_eq_add.1 (Prod.ext_iff.1 h).1)

omit [NeZero L₁] [NeZero L₂] in
/-- Both pairs of a square cover its four corners. -/
private theorem dimerCount_squarePair (v w : ZMod L₁ × ZMod L₂) (j : Fin 2) :
    dimerCount (squarePair v j) w = dimerCount (squarePair v 0) w := by
  have e : v + step 1 + step 0 = v + step 0 + (step 1 : ZMod L₁ × ZMod L₂) := add_right_comm _ _ _
  rcases fin_two_cases j with rfl | rfl
  · rfl
  simp only [dimerCount, sum_squarePair, zero_add, show (1 : Fin 2) + 1 = 0 from rfl, e]
  abel

omit [NeZero L₁] [NeZero L₂] in
/-- Two parallel dimers on a square exclude the two other bonds. -/
theorem disjoint_squarePair (C : DimerCovering L₁ L₂) (v : ZMod L₁ × ZMod L₂) (j : Fin 2)
    (h : squarePair v j ⊆ C.1) : Disjoint C.1 (squarePair v (j + 1)) := by
  refine disjoint_left.2 fun e heC he => ?_
  have hj : e.2 = j + 1 := by
    rcases mem_insert.1 he with rfl | he
    · rfl
    · rw [mem_singleton.1 he]
  have henot : e ∉ squarePair v j := fun h' => by
    have : e.2 = j := by
      rcases mem_insert.1 h' with rfl | h'
      · rfl
      · rw [mem_singleton.1 h']
    rw [this] at hj
    exact absurd hj ((by decide : ∀ x : Fin 2, x ≠ x + 1) j)
  -- the site of `e` would carry two dimers
  have h1 : dimerCount (squarePair v j) e.1 + dimerCount {e} e.1 ≤ dimerCount C.1 e.1 := by
    rw [dimerCount, dimerCount, ← sum_union (disjoint_singleton_right.2 henot)]
    exact sum_le_sum_of_subset (union_subset h (singleton_subset_iff.2 heC))
  have h2 : 1 ≤ dimerCount {e} e.1 := by simp [dimerCount]
  have h3 : dimerCount {e} e.1 ≤ dimerCount (squarePair v (j + 1)) e.1 :=
    sum_le_sum_of_subset (singleton_subset_iff.2 he)
  rw [dimerCount_squarePair, ← dimerCount_squarePair v e.1 j] at h3
  rw [C.2] at h1
  omega

omit [NeZero L₁] [NeZero L₂] in
/-- A move takes away one pair of the square and puts in the other one. -/
theorem symmDiff_squarePair (C : DimerCovering L₁ L₂) (v : ZMod L₁ × ZMod L₂) (j : Fin 2)
    (h : squarePair v j ⊆ C.1) :
    symmDiff C.1 (squarePair v 0 ∪ squarePair v 1)
      = (C.1 \ squarePair v j) ∪ squarePair v (j + 1) := by
  have hd := disjoint_squarePair C v j h
  have hu : squarePair v 0 ∪ squarePair v 1 = squarePair v j ∪ squarePair v (j + 1) := by
    rcases fin_two_cases j with rfl | rfl
    · rfl
    · exact union_comm _ _
  ext e
  have h1 : e ∈ squarePair v j → e ∈ C.1 := fun he => h he
  have h2 : e ∈ C.1 → e ∉ squarePair v (j + 1) := fun he => disjoint_left.1 hd he
  rw [hu]
  simp only [mem_symmDiff, mem_union, mem_sdiff]
  tauto

omit [NeZero L₁] [NeZero L₂] in
/-- Turning the dimers of a flippable square gives a covering. -/
theorem dimerCount_symmDiff (C : DimerCovering L₁ L₂) (v : ZMod L₁ × ZMod L₂)
    (hf : IsFlippable v C) (w : ZMod L₁ × ZMod L₂) :
    dimerCount (symmDiff C.1 (squarePair v 0 ∪ squarePair v 1)) w = 1 := by
  obtain ⟨j, h⟩ : ∃ j, squarePair v j ⊆ C.1 := hf.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  have hd := disjoint_squarePair C v j h
  have h1 : dimerCount (C.1 \ squarePair v j) w + dimerCount (squarePair v j) w
      = dimerCount C.1 w := sum_sdiff h
  have h2 : dimerCount ((C.1 \ squarePair v j) ∪ squarePair v (j + 1)) w
      = dimerCount (C.1 \ squarePair v j) w + dimerCount (squarePair v (j + 1)) w :=
    sum_union (hd.mono_left sdiff_subset)
  rw [dimerCount_squarePair, ← dimerCount_squarePair v w j] at h2
  rw [symmDiff_squarePair C v j h, h2, h1, C.2]

/-- **A move**: the two parallel dimers of the square at `v` are turned. A covering without them is
not changed. -/
def flipCovering (v : ZMod L₁ × ZMod L₂) (C : DimerCovering L₁ L₂) : DimerCovering L₁ L₂ :=
  if h : IsFlippable v C then
    ⟨symmDiff C.1 (squarePair v 0 ∪ squarePair v 1), dimerCount_symmDiff C v h⟩
  else C

omit [NeZero L₁] [NeZero L₂] in
theorem isFlippable_flipCovering {v : ZMod L₁ × ZMod L₂} {C : DimerCovering L₁ L₂}
    (h : IsFlippable v C) : IsFlippable v (flipCovering v C) := by
  have key : ∀ j, squarePair v j ⊆ C.1 → squarePair v (j + 1) ⊆ (flipCovering v C).1 := by
    intro j hj
    rw [flipCovering, dite_eq_left h]
    change _ ⊆ symmDiff C.1 (squarePair v 0 ∪ squarePair v 1)
    rw [symmDiff_squarePair C v j hj]
    exact subset_union_right
  rcases h with h0 | h1
  · exact Or.inr (key 0 h0)
  · exact Or.inl (key 1 h1)

omit [NeZero L₁] [NeZero L₂] in
/-- A move is its own inverse. -/
theorem flipCovering_flipCovering (v : ZMod L₁ × ZMod L₂) (C : DimerCovering L₁ L₂) :
    flipCovering v (flipCovering v C) = C := by
  by_cases h : IsFlippable v C
  · have h' := isFlippable_flipCovering h
    refine Subtype.ext ?_
    rw [flipCovering, dite_eq_left h']
    change symmDiff (flipCovering v C).1 _ = C.1
    rw [flipCovering, dite_eq_left h]
    exact symmDiff_symmDiff_cancel_right _ _
  · have e : flipCovering v C = C := dite_eq_right h
    rw [e, e]

/-! ### The Hamiltonian -/

/-- The rates of the moves. -/
def dimerWeight (t : ℝ) (C C' : DimerCovering L₁ L₂) : ℝ :=
  t * ∑ v, if IsFlippable v C ∧ C' = flipCovering v C then 1 else 0

/-- **The Hamiltonian of Rokhsar and Kivelson** on the coverings of the square lattice. -/
def dimerHamiltonian (t V : ℝ) : Matrix (DimerCovering L₁ L₂) (DimerCovering L₁ L₂) ℝ :=
  Matrix.of fun C C' => ∑ v, if IsFlippable v C then
    (V * if C' = C then 1 else 0) - t * (if C' = flipCovering v C then 1 else 0) else 0

theorem dimerWeight_comm (t : ℝ) (C C' : DimerCovering L₁ L₂) :
    dimerWeight t C C' = dimerWeight t C' C := by
  have h : ∀ (v : ZMod L₁ × ZMod L₂) (C C' : DimerCovering L₁ L₂),
      IsFlippable v C ∧ C' = flipCovering v C → IsFlippable v C' ∧ C = flipCovering v C' := by
    rintro v C _ ⟨h, rfl⟩
    exact ⟨isFlippable_flipCovering h, (flipCovering_flipCovering v C).symm⟩
  exact congrArg _ (sum_congr rfl fun v _ => if_congr ⟨h v _ _, h v _ _⟩ rfl rfl)

theorem dimerWeight_nonneg {t : ℝ} (ht : 0 ≤ t) (C C' : DimerCovering L₁ L₂) :
    0 ≤ dimerWeight t C C' :=
  mul_nonneg ht (sum_nonneg fun _ _ => by split_ifs <;> norm_num)

theorem isSymm_dimerHamiltonian (t V : ℝ) :
    (dimerHamiltonian (L₁ := L₁) (L₂ := L₂) t V).IsSymm := by
  refine IsSymm.ext fun C C' => sum_congr rfl fun v _ => ?_
  have h : ∀ C C' : DimerCovering L₁ L₂, IsFlippable v C ∧ C' = flipCovering v C
      → IsFlippable v C' ∧ C = flipCovering v C' := by
    rintro C _ ⟨h, rfl⟩
    exact ⟨isFlippable_flipCovering h, (flipCovering_flipCovering v C).symm⟩
  have split : ∀ C C' : DimerCovering L₁ L₂,
      (if IsFlippable v C then (V * if C' = C then 1 else 0)
          - t * (if C' = flipCovering v C then 1 else 0) else 0)
        = V * (if IsFlippable v C ∧ C' = C then 1 else 0)
          - t * (if IsFlippable v C ∧ C' = flipCovering v C then 1 else 0) := fun C C' => by
    by_cases hC : IsFlippable v C <;> simp [hC]
  rw [split, split]
  refine congrArg₂ _ (congrArg _ (if_congr ?_ rfl rfl)) (congrArg _ (if_congr ?_ rfl rfl))
  · constructor <;> rintro ⟨h, rfl⟩ <;> exact ⟨h, rfl⟩
  · exact ⟨h _ _, h _ _⟩

/-- **The Hamiltonian is that of the rates plus `V - t` times the number of flippable squares.** -/
theorem dimerHamiltonian_eq (t V : ℝ) :
    dimerHamiltonian (L₁ := L₁) (L₂ := L₂) t V
      = rkHamiltonian (dimerWeight t)
        + diagonal fun C => (V - t) * ∑ v, if IsFlippable v C then 1 else 0 := by
  refine toLin'.injective (LinearMap.ext fun ψ => funext fun C => ?_)
  have hrk : (rkHamiltonian (dimerWeight (L₁ := L₁) (L₂ := L₂) t) *ᵥ ψ) C
      = ∑ C', dimerWeight t C C' * (ψ C - ψ C') := by
    have h := congrFun (neg_rkHamiltonian_mulVec (dimerWeight_comm t) ψ) C
    rw [Pi.neg_apply, neg_eq_iff_eq_neg] at h
    rw [h, PhysicsMath.Mathematics.chainGenerator, ← sum_neg_distrib]
    exact sum_congr rfl fun C' _ => by ring
  have hH : (dimerHamiltonian t V *ᵥ ψ) C
      = ∑ v, if IsFlippable v C then V * ψ C - t * ψ (flipCovering v C) else 0 := by
    simp only [mulVec, dotProduct, dimerHamiltonian, of_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    split_ifs
    · simp only [sub_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_sub_distrib,
        sum_ite_eq', mem_univ, ite_true]
    · simp only [zero_mul, sum_const_zero]
  have hw : ∑ C', dimerWeight t C C' * (ψ C - ψ C')
      = ∑ v, if IsFlippable v C then t * (ψ C - ψ (flipCovering v C)) else 0 := by
    simp only [dimerWeight, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    by_cases hC : IsFlippable v C
    · simp only [hC, true_and, ite_true, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        sum_ite_eq', mem_univ]
    · simp only [hC, false_and, ite_false, mul_zero, zero_mul, sum_const_zero]
  simp only [toLin'_apply', mulVecLin_apply, add_mulVec, Pi.add_apply, mulVec_diagonal, hH, hrk,
    hw, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

/-- **For `V ≥ t ≥ 0` no energy is negative.** -/
theorem posSemidef_dimerHamiltonian {t V : ℝ} (ht : 0 ≤ t) (hV : t ≤ V) :
    (dimerHamiltonian (L₁ := L₁) (L₂ := L₂) t V).PosSemidef := by
  rw [dimerHamiltonian_eq]
  exact (posSemidef_rkHamiltonian (dimerWeight_nonneg ht)).add (PosSemidef.diagonal fun C =>
    mul_nonneg (sub_nonneg.2 hV) (sum_nonneg fun _ _ => by split_ifs <;> norm_num))

/-- **A covering without two parallel dimers on any square has the energy zero.** -/
theorem dimerHamiltonian_mulVec_single_of_not_flippable (t V : ℝ) {C : DimerCovering L₁ L₂}
    (h : ∀ v, ¬IsFlippable v C) : dimerHamiltonian t V *ᵥ Pi.single C 1 = 0 := by
  funext C'
  rw [mulVec_single_one, Pi.zero_apply]
  refine sum_eq_zero fun v _ => ?_
  split_ifs with hf h1 h2 h2
  · exact absurd (h1 ▸ hf) (h v)
  · exact absurd (h1 ▸ hf) (h v)
  · exact absurd (h2 ▸ isFlippable_flipCovering hf) (h v)
  · ring
  · rfl

end Moves

end PhysicsMath.CondensedMatter.ValenceBonds
