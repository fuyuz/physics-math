module

public import PhysicsMath.QuantumMechanics.QuantumCircuits.Gates

/-!
# Brickwork circuits on a chain, and the light cone

The sites `0, …, N - 1` of an open chain. A *brick layer* of parity `π` applies a gate to every
pair of sites `(x, x + 1)` with `x ≡ π (mod 2)`; a *brickwork circuit* alternates the two
parities. The gates may depend on the layer and on the position: `U k x` is the gate of the layer
`k` on the sites `x` and `x + 1`. The chain, the arrangement and the gates are inputs that describe
the system; no new physical assumption is used.

In Heisenberg's picture the layer `k = 0` acts first on the operator, so it is the *last* one in
time. Since `π` and `U` are arbitrary, this covers circuits of any length and either parity.

## Main definitions
- `brickLayer U π`, `brickwork U π t`: one layer, and `t` alternating layers

## Main results
- `isSupportedOn_heisenberg_brickwork`: **a strict light cone**: after `t` layers an operator acts
  only on sites within the distance `t` of its support
- `isSupportedOn_heisenberg_brickwork_single`: for an operator of the site `x` these are the sites
  `x - t, …, x + t`
- `commute_heisenberg_brickwork`: it commutes with every operator outside the light cone

## Not covered
Rings (periodic boundary conditions).

## References
- E. H. Lieb, D. W. Robinson, *The finite group velocity of quantum spin systems*,
  Commun. Math. Phys. **28**, 251 (1972)
- A. Nahum, S. Vijay, J. Haah, *Operator spreading in random unitary circuits*,
  Phys. Rev. X **8**, 021014 (2018)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.QuantumMechanics.QuantumCircuits

open ManyBody

variable {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}

/-- The gates of a brickwork circuit on a chain: `U k x` is the gate of the layer `k` on the sites
`x` and `x + 1`. -/
structure BrickGates (α : Type*) [Fintype α] [DecidableEq α] where
  /-- The matrix of the gate of the layer `k` on the sites `x`, `x + 1`. -/
  U : ℕ → ℕ → Matrix (α × α) (α × α) ℂ
  /-- The time evolution of a closed system is unitary. -/
  U_mem : ∀ k x, U k x ∈ unitaryGroup (α × α) ℂ

/-- The gate of the layer `k` on the neighbouring sites `x` and `x + 1` of the chain. -/
def BrickGates.gate (G : BrickGates α) (k x : ℕ) (h : x + 1 < N) : Gate (Fin N) α where
  left := ⟨x, Nat.lt_of_succ_lt h⟩
  right := ⟨x + 1, h⟩
  left_ne_right := by simp [Fin.ext_iff]
  U := G.U k x
  U_mem := G.U_mem k x

/-- The **brick layer** of parity `π` with the gates of the layer `k`: all pairs `(x, x + 1)` with
`x ≡ π (mod 2)`. -/
def brickLayer (G : BrickGates α) (k π : ℕ) : List (Gate (Fin N) α) :=
  (List.range N).filterMap fun x =>
    if h : x % 2 = π % 2 ∧ x + 1 < N then some (G.gate k x h.2) else none

/-- The **brickwork circuit** of `t` layers, with alternating parities, beginning with `π`. -/
def brickwork (G : BrickGates α) (π t : ℕ) : List (Gate (Fin N) α) :=
  (List.range t).flatMap fun k => brickLayer G k (π + k)

variable (G : BrickGates α)

/-- The gates of a layer. -/
theorem mem_brickLayer {k π : ℕ} {g : Gate (Fin N) α} :
    g ∈ brickLayer G k π ↔ ∃ (x : ℕ) (h : x + 1 < N), x % 2 = π % 2 ∧ g = G.gate k x h := by
  simp only [brickLayer, List.mem_filterMap, List.mem_range, Option.dite_none_right_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨x, _, h, rfl⟩
    exact ⟨x, h.2, h.1, rfl⟩
  · rintro ⟨x, h, hx, rfl⟩
    exact ⟨x, by omega, ⟨hx, h⟩, rfl⟩

/-- The two sites of a gate of the chain. -/
theorem mem_sites_gate {k x : ℕ} {h : x + 1 < N} {z : Fin N} :
    z ∈ (G.gate k x h).sites ↔ z.val = x ∨ z.val = x + 1 := by
  simp [Gate.sites, BrickGates.gate, Fin.ext_iff]

/-- Gates of equal parity on different pairs do not overlap. -/
theorem disjoint_sites_gate {k x y : ℕ} {hx : x + 1 < N} {hy : y + 1 < N}
    (h : x % 2 = y % 2) (hne : x ≠ y) : Disjoint (G.gate k x hx).sites (G.gate k y hy).sites := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  rw [mem_sites_gate] at h1 h2
  omega

/-- A brick layer is a layer: its gates act on disjoint pairs. -/
theorem isLayer_brickLayer (k π : ℕ) : IsLayer (brickLayer G k π : List (Gate (Fin N) α)) := by
  rw [IsLayer, brickLayer, List.pairwise_filterMap]
  refine (List.nodup_range (n := N)).imp fun {x y} hne g hg h hh => ?_
  simp only [Option.dite_none_right_eq_some, Option.some.injEq] at hg hh
  obtain ⟨hx, rfl⟩ := hg
  obtain ⟨hy, rfl⟩ := hh
  exact disjoint_sites_gate G (hx.1.trans hy.1.symm) hne

@[simp] theorem brickwork_zero (π : ℕ) : (brickwork G π 0 : List (Gate (Fin N) α)) = [] := rfl

theorem brickwork_succ (π t : ℕ) :
    (brickwork G π (t + 1) : List (Gate (Fin N) α))
      = brickwork G π t ++ brickLayer G t (π + t) := by
  simp [brickwork, List.range_succ]

/-- The sites within the distance `t` of the set `X`. -/
def thicken (t : ℕ) (X : Finset (Fin N)) : Finset (Fin N) :=
  {y | ∃ x ∈ X, y.val ≤ x.val + t ∧ x.val ≤ y.val + t}

theorem mem_thicken {t : ℕ} {X : Finset (Fin N)} {y : Fin N} :
    y ∈ thicken t X ↔ ∃ x ∈ X, y.val ≤ x.val + t ∧ x.val ≤ y.val + t := by
  simp [thicken]

/-- **A strict light cone**: after `t` layers of gates an operator acts only on sites within the
distance `t` of the sites on which it acted before. -/
theorem isSupportedOn_heisenberg_brickwork (π t : ℕ) {X : Finset (Fin N)} {a : SiteOp (Fin N) α}
    (ha : IsSupportedOn X a) : IsSupportedOn (thicken t X) (heisenberg (brickwork G π t) a) := by
  induction t with
  | zero =>
    refine ha.mono fun x hx => mem_thicken.2 ⟨x, hx, ?_⟩
    omega
  | succ t ih =>
    rw [brickwork_succ, heisenberg_append]
    refine isSupportedOn_heisenberg_layer (isLayer_brickLayer G _ _) ih (fun y hy => ?_)
      fun g hg hd z hz => ?_
    · obtain ⟨x, hx, h⟩ := mem_thicken.1 hy
      exact mem_thicken.2 ⟨x, hx, by omega⟩
    · obtain ⟨w, hw, -, rfl⟩ := (mem_brickLayer G).1 hg
      obtain ⟨y, hyg, hy⟩ := Finset.not_disjoint_iff.1 hd
      obtain ⟨x, hx, h⟩ := mem_thicken.1 hy
      rw [mem_sites_gate] at hyg hz
      exact mem_thicken.2 ⟨x, hx, by omega⟩

/-- The light cone of an operator of the single site `x`: the sites `x - t, …, x + t`. -/
theorem isSupportedOn_heisenberg_brickwork_single (π t : ℕ) (x : Fin N) (a : Matrix α α ℂ) :
    IsSupportedOn {y : Fin N | y.val ≤ x.val + t ∧ x.val ≤ y.val + t}
      (heisenberg (brickwork G π t) (onSite (Q := fun _ : Fin N => α) x a)) := by
  refine (isSupportedOn_heisenberg_brickwork G π t (isSupportedOn_onSite x a)).mono fun y hy => ?_
  obtain ⟨z, hz, h⟩ := mem_thicken.1 hy
  rw [mem_singleton] at hz
  subst hz
  simpa using h

/-- **Nothing is felt outside the light cone**: the evolved operator of the site `x` commutes with
every operator of sites farther than `t` from `x`. -/
theorem commute_heisenberg_brickwork (π t : ℕ) (x : Fin N) (a : Matrix α α ℂ) {Y : Finset (Fin N)}
    {b : SiteOp (Fin N) α} (hb : IsSupportedOn Y b)
    (hY : ∀ y ∈ Y, x.val + t < y.val ∨ y.val + t < x.val) :
    Commute (heisenberg (brickwork G π t) (onSite (Q := fun _ : Fin N => α) x a)) b := by
  refine (isSupportedOn_heisenberg_brickwork_single G π t x a).commute hb ?_
  rw [Finset.disjoint_left]
  intro y hy hyY
  simp only [mem_filter, mem_univ, true_and] at hy
  have := hY y hyY
  omega

end PhysicsMath.QuantumMechanics.QuantumCircuits
