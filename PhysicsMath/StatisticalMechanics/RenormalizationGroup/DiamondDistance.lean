module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PhysicsMath.StatisticalMechanics.RenormalizationGroup.DiamondLattice

/-!
# Distances on the diamond lattice

In the graph of the bonds of the diamond lattice of step `n` the two end sites have the distance
`2^n`: every step doubles all lengths. The lower bound comes from a height function, `0` and `2^n`
at the end sites, that differs by one between the two ends of every bond.

## Physical assumptions
None.

## Main definitions
- `diamondGraph n`: two sites are adjacent if a bond joins them

## Main results
- `dist_endSite`: the distance of the end sites is `2^n`

## References
- R. B. Griffiths, M. Kaufman, *Spin systems on hierarchical lattices. Introduction and
  thermodynamic limit*, Phys. Rev. B 26, 5022 (1982)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.RenormalizationGroup

open SimpleGraph

/-- The graph of the lattice of step `n`: two sites are adjacent if a bond joins them. -/
def diamondGraph (n : ℕ) : SimpleGraph (DiamondSite n) :=
  SimpleGraph.fromRel fun x y => ∃ b, bondEnds n b = (x, y)

/-- A height on the sites: doubled in every step, and at a new site the mean of the two
neighbours. -/
def diamondHeight : (n : ℕ) → DiamondSite n → ℕ
  | 0, e => cond e 1 0
  | n + 1, Sum.inl x => 2 * diamondHeight n x
  | n + 1, Sum.inr (b, _) =>
    diamondHeight n (bondEnds n b).1 + diamondHeight n (bondEnds n b).2

/-- The height grows by one along every bond. -/
theorem diamondHeight_bondEnds (n : ℕ) (b : DiamondBond n) :
    diamondHeight n (bondEnds n b).2 = diamondHeight n (bondEnds n b).1 + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, c, half⟩ := b
    cases half <;> simp only [bondEnds, diamondHeight, ih b] <;> lia

theorem diamondHeight_endSite (n : ℕ) (e : Bool) :
    diamondHeight n (endSite n e) = cond e (2 ^ n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [endSite, diamondHeight, ih]
    cases e <;> simp [pow_succ']

theorem diamondGraph_adj_bondEnds (n : ℕ) (b : DiamondBond n) :
    (diamondGraph n).Adj (bondEnds n b).1 (bondEnds n b).2 := by
  refine ⟨fun h => ?_, Or.inl ⟨b, rfl⟩⟩
  have := diamondHeight_bondEnds n b
  rw [h] at this
  lia

/-- A walk cannot climb faster than by one in every step. -/
theorem diamondHeight_le_add_length {n : ℕ} {x y : DiamondSite n} (p : (diamondGraph n).Walk x y) :
    diamondHeight n y ≤ diamondHeight n x + p.length := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have hv : diamondHeight n v ≤ diamondHeight n u + 1 := by
      obtain ⟨-, ⟨b, hb⟩ | ⟨b, hb⟩⟩ := h <;> have h1 := diamondHeight_bondEnds n b <;>
        rw [hb] at h1 <;> dsimp only at h1 <;> lia
    rw [Walk.length_cons]
    lia

/-- A site of step `n` as a site of step `n + 1`. -/
def oldSite (n : ℕ) (x : DiamondSite n) : DiamondSite (n + 1) := Sum.inl x

/-- An edge of step `n` becomes a path of two edges in step `n + 1`. -/
private theorem exists_walk_of_adj {n : ℕ} {x y : DiamondSite n} (h : (diamondGraph n).Adj x y) :
    ∃ q : (diamondGraph (n + 1)).Walk (oldSite n x) (oldSite n y), q.length = 2 := by
  obtain ⟨m, h1, h2⟩ : ∃ m, (diamondGraph (n + 1)).Adj (oldSite n x) m
      ∧ (diamondGraph (n + 1)).Adj m (oldSite n y) := by
    obtain ⟨-, ⟨b, hb⟩ | ⟨b, hb⟩⟩ := h
    all_goals
      have e1 := diamondGraph_adj_bondEnds (n + 1) (b, false, false)
      have e2 := diamondGraph_adj_bondEnds (n + 1) (b, false, true)
      simp only [bondEnds, hb] at e1 e2
    · exact ⟨_, e1, e2⟩
    · exact ⟨_, e2.symm, e1.symm⟩
  exact ⟨.cons h1 (.cons h2 .nil), rfl⟩

/-- Every walk of step `n` gives a walk of twice the length in step `n + 1`. -/
theorem exists_walk_succ {n : ℕ} {x y : DiamondSite n} (p : (diamondGraph n).Walk x y) :
    ∃ q : (diamondGraph (n + 1)).Walk (oldSite n x) (oldSite n y),
      q.length = 2 * p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons h p ih =>
    obtain ⟨q₁, h₁⟩ := exists_walk_of_adj h
    obtain ⟨q₂, h₂⟩ := ih
    refine ⟨q₁.append q₂, ?_⟩
    rw [Walk.length_append, Walk.length_cons, h₁, h₂]
    lia

private theorem exists_walk_endSite (n : ℕ) :
    ∃ p : (diamondGraph n).Walk (endSite n false) (endSite n true), p.length = 2 ^ n := by
  induction n with
  | zero => exact ⟨.cons (diamondGraph_adj_bondEnds 0 ()) .nil, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := exists_walk_succ p
    exact ⟨q, hq.trans (by rw [hp, pow_succ'])⟩

/-- **The end sites of the lattice of step `n` have the distance `2^n`.** -/
theorem dist_endSite (n : ℕ) :
    (diamondGraph n).dist (endSite n false) (endSite n true) = 2 ^ n := by
  obtain ⟨p, hp⟩ := exists_walk_endSite n
  refine le_antisymm (hp ▸ dist_le p) ?_
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have h := diamondHeight_le_add_length q
  rw [diamondHeight_endSite, diamondHeight_endSite, hq] at h
  simpa using h

end PhysicsMath.StatisticalMechanics.RenormalizationGroup
