module

public import Mathlib.Data.List.OfFn
public import Mathlib.Order.Fin.Basic
public import PhysicsMath.GaugeTheory.Lattice.Basic

/-!
# The hypercubic lattice in a box, and rectangular loops

The sites of the box are the points of `{0, …, L}^d`. An edge joins a site to its neighbour in a
coordinate direction, and a plaquette is an elementary square; both lie entirely in the box (free
boundary conditions).

## Physical assumptions
None beyond `Lattice/Basic.lean`; the box is an input.

## Main definitions
- `boxLattice`: the lattice of the box
- `rectangle`: the boundary of a rectangle with sides `R` and `T` in a coordinate plane
-/

@[expose] public section

open Finset

namespace PhysicsMath.GaugeTheory.Lattice.Box

variable {d L : ℕ}

/-- A site of the box `{0, …, L}^d`. -/
abbrev Site (d L : ℕ) := Fin d → Fin (L + 1)

/-- An edge: a site `x` and a direction `μ` with `x + e_μ` in the box. -/
abbrev Edge (d L : ℕ) := {e : Site d L × Fin d // (e.1 e.2 : ℕ) < L}

/-- A plaquette: a site `x` and directions `μ < ν` with `x + e_μ` and `x + e_ν` in the box. -/
abbrev Plaquette (d L : ℕ) :=
  {p : Site d L × Fin d × Fin d // p.2.1 < p.2.2 ∧ (p.1 p.2.1 : ℕ) < L ∧ (p.1 p.2.2 : ℕ) < L}

/-- The coordinate `m`, or `L` if `m` exceeds it. -/
def clamp (L m : ℕ) : Fin (L + 1) := ⟨min m L, by omega⟩

/-- The neighbour `x + e_μ` (the site itself on the face `x μ = L`). -/
def shift (x : Site d L) (μ : Fin d) : Site d L := Function.update x μ (clamp L (x μ + 1))

theorem shift_apply_of_ne (x : Site d L) {μ ν : Fin d} (h : ν ≠ μ) : shift x μ ν = x ν :=
  Function.update_of_ne h _ _

theorem val_shift_apply_self (x : Site d L) {μ : Fin d} (h : (x μ : ℕ) < L) :
    (shift x μ μ : ℕ) = x μ + 1 := by
  simp only [shift, Function.update_self, clamp]
  omega

/-- The other two edges of a plaquette lie in the box. -/
theorem shift_apply_lt (p : Plaquette d L) :
    (shift p.1.1 p.1.2.1 p.1.2.2 : ℕ) < L ∧ (shift p.1.1 p.1.2.2 p.1.2.1 : ℕ) < L := by
  obtain ⟨⟨x, μ, ν⟩, h, hμ, hν⟩ := p
  dsimp only at *
  rw [shift_apply_of_ne x h.ne', shift_apply_of_ne x h.ne]
  exact ⟨hν, hμ⟩

/-- The boundary of a plaquette `(x, μ, ν)`: along `μ`, along `ν`, back along `μ`, back along
`ν`. -/
def plaquetteBoundary (p : Plaquette d L) : List (Edge d L × Bool) :=
  [(⟨(p.1.1, p.1.2.1), p.2.2.1⟩, true),
    (⟨(shift p.1.1 p.1.2.1, p.1.2.2), (shift_apply_lt p).1⟩, true),
    (⟨(shift p.1.1 p.1.2.2, p.1.2.1), (shift_apply_lt p).2⟩, false),
    (⟨(p.1.1, p.1.2.2), p.2.2.2⟩, false)]

/-- The two ways around a square end at the same site. -/
theorem shift_comm (x : Site d L) (μ ν : Fin d) : shift (shift x μ) ν = shift (shift x ν) μ := by
  rcases eq_or_ne μ ν with rfl | h
  · rfl
  unfold shift
  rw [Function.update_of_ne h.symm, Function.update_of_ne h, Function.update_comm h]

/-- The hypercubic lattice in the box `{0, …, L}^d`. -/
def boxLattice (d L : ℕ) : PlaquetteLattice (Site d L) (Edge d L) (Plaquette d L) where
  src e := e.1.1
  tgt e := shift e.1.1 e.1.2
  base p := p.1.1
  boundary := plaquetteBoundary
  isPath_boundary _ := ⟨rfl, rfl, shift_comm _ _ _, rfl, rfl⟩

theorem length_boundary (p : Plaquette d L) : ((boxLattice d L).boundary p).length = 4 := rfl

/-! ### Rectangles -/

section Rectangle

variable (a : Site d L) {μ ν : Fin d} (hμν : μ ≠ ν) {R T : ℕ}

/-- The site `a + i e_μ + j e_ν`. -/
def corner (a : Site d L) (μ ν : Fin d) (i j : ℕ) : Site d L :=
  Function.update (Function.update a μ (clamp L (a μ + i))) ν (clamp L (a ν + j))

include hμν in
theorem val_corner_left {i j : ℕ} (hi : (a μ : ℕ) + i ≤ L) :
    (corner a μ ν i j μ : ℕ) = a μ + i := by
  rw [corner, Function.update_of_ne hμν, Function.update_self]
  exact min_eq_left hi

theorem val_corner_right {i j : ℕ} (hj : (a ν : ℕ) + j ≤ L) :
    (corner a μ ν i j ν : ℕ) = a ν + j := by
  rw [corner, Function.update_self]
  exact min_eq_left hj

include hμν in
/-- One step in the direction `μ` along the sides of a rectangle. -/
theorem shift_corner_left {i j : ℕ} (hi : (a μ : ℕ) + i < L) :
    shift (corner a μ ν i j) μ = corner a μ ν (i + 1) j := by
  have h : clamp L (corner a μ ν i j μ + 1) = clamp L (a μ + (i + 1)) := by
    rw [val_corner_left a hμν hi.le, add_assoc]
  rw [shift, h, corner, corner, Function.update_comm hμν.symm, Function.update_idem,
    Function.update_comm hμν]

/-- One step in the direction `ν`. -/
theorem shift_corner_right {i j : ℕ} (hj : (a ν : ℕ) + j < L) :
    shift (corner a μ ν i j) ν = corner a μ ν i (j + 1) := by
  have h : clamp L (corner a μ ν i j ν + 1) = clamp L (a ν + (j + 1)) := by
    rw [val_corner_right a hj.le, add_assoc]
  rw [shift, h, corner, corner, Function.update_idem]

/-- The side of length `R` at height `j`, in the direction `μ`. -/
def sideμ (hR : (a μ : ℕ) + R ≤ L) (j : ℕ) : List (Edge d L × Bool) :=
  List.ofFn fun i : Fin R => (⟨(corner a μ ν i j, μ), by
    rw [val_corner_left a hμν (by omega)]; omega⟩, true)

/-- The side of length `T` at position `i`, in the direction `ν`. -/
def sideν (μ : Fin d) (hT : (a ν : ℕ) + T ≤ L) (i : ℕ) : List (Edge d L × Bool) :=
  List.ofFn fun j : Fin T => (⟨(corner a μ ν i j, ν), by
    rw [val_corner_right a (by omega)]; omega⟩, true)

variable (hR : (a μ : ℕ) + R ≤ L) (hT : (a ν : ℕ) + T ≤ L)

/-- The boundary of the rectangle with corner `a` and sides `R e_μ`, `T e_ν`. -/
def rectangle : List (Edge d L × Bool) :=
  sideμ a hμν hR 0 ++ sideν a μ hT R ++ reversePath (sideμ a hμν hR T)
    ++ reversePath (sideν a μ hT 0)

theorem length_rectangle : (rectangle a hμν hR hT).length = 2 * (R + T) := by
  simp only [rectangle, sideμ, sideν, reversePath, List.length_append, List.length_reverse,
    List.length_map, List.length_ofFn]
  omega

/-- The rectangle is a closed path. -/
theorem isPath_rectangle :
    IsPath (boxLattice d L).src (boxLattice d L).tgt (corner a μ ν 0 0) (corner a μ ν 0 0)
      (rectangle a hμν hR hT) := by
  have h1 : ∀ j, IsPath (boxLattice d L).src (boxLattice d L).tgt (corner a μ ν 0 j)
      (corner a μ ν R j) (sideμ a hμν hR j) := fun j =>
    isPath_ofFn _ _ (fun i => corner a μ ν i j) _ (fun _ => rfl) fun i =>
      shift_corner_left a hμν (by omega)
  have h2 : ∀ i, IsPath (boxLattice d L).src (boxLattice d L).tgt (corner a μ ν i 0)
      (corner a μ ν i T) (sideν a μ hT i) := fun i =>
    isPath_ofFn _ _ (fun j => corner a μ ν i j) _ (fun _ => rfl) fun j =>
      shift_corner_right a (ν := ν) (by have := j.isLt; omega)
  exact (((h1 0).append _ _ (h2 R)).append _ _ ((h1 T).reverse _ _)).append _ _
    ((h2 0).reverse _ _)

end Rectangle

end PhysicsMath.GaugeTheory.Lattice.Box
