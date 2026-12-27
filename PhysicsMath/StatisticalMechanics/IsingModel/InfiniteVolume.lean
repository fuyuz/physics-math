module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import PhysicsMath.StatisticalMechanics.IsingModel.FiniteVolume

/-!
# The spontaneous magnetization

With plus boundary conditions the magnetization `⟨σ_0⟩` decreases when the region grows, so it has
a limit along the boxes `[-L, L]^d`, the spontaneous magnetization `m⁺_d(β)`. It is also the
infimum over all finite regions. The inverse temperature `β` is measured in units of the coupling:
it stands for `β J`.

This is a limit of finite systems. Gibbs measures on the infinite lattice are not constructed.

## Main definitions
- `box`: the sites `[-L, L]^d`
- `spontaneousMagnetization`: `m⁺_d(β)`

## Main results
- `tendsto_spontaneousMagnetization`: `⟨σ_0⟩⁺` in the box of size `L` tends to `m⁺_d(β)`
- `spontaneousMagnetization_le`: `m⁺_d(β) ≤ ⟨σ_0⟩⁺` in every finite region
- `monotoneOn_spontaneousMagnetization`: `m⁺_d` increases with `β`
-/

@[expose] public section

open Finset Filter Topology

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {d : ℕ} {β : ℝ}

/-- The sites of the box `[-L, L]^d`. -/
def box (d L : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Icc (-(L : ℤ)) L

theorem mem_box {L : ℕ} {x : Site d} : x ∈ box d L ↔ ∀ i, |x i| ≤ L := by
  simp [box, Fintype.mem_piFinset, abs_le]

theorem box_mono {L L' : ℕ} (h : L ≤ L') : box d L ⊆ box d L' := fun _ hx =>
  mem_box.mpr fun i => (mem_box.mp hx i).trans (by exact_mod_cast h)

/-- Every finite set of sites lies in a box. -/
theorem exists_subset_box (Λ : Finset (Site d)) : ∃ L, Λ ⊆ box d L :=
  ⟨Λ.sup fun x => univ.sup fun i => (x i).natAbs, fun x hx => mem_box.mpr fun i => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (le_sup (f := fun j => (x j).natAbs) (mem_univ i)).trans
      (le_sup (f := fun y : Site d => univ.sup fun j => (y j).natAbs) hx)⟩

/-- The **spontaneous magnetization** `m⁺_d(β)`: the infimum, and limit, of the magnetizations
`⟨σ_0⟩⁺` in the boxes `[-L, L]^d` with plus boundary conditions. -/
noncomputable def spontaneousMagnetization (d : ℕ) (β : ℝ) : ℝ :=
  ⨅ L, magnetization (box d L) 1 β

theorem magnetization_nonneg (Λ : Finset (Site d)) (hβ : 0 ≤ β) : 0 ≤ magnetization Λ 1 β :=
  magnetizationAt_nonneg zero_le_one (fun _ => hβ) 0

theorem magnetization_le_one (Λ : Finset (Site d)) : magnetization Λ 1 β ≤ 1 :=
  magnetizationAt_le_one le_rfl 0

/-- `⟨σ_0⟩⁺` decreases when the region grows. -/
theorem magnetization_anti_region {Λ Λ' : Finset (Site d)} (h : Λ ⊆ Λ') (hβ : 0 ≤ β) :
    magnetization Λ' 1 β ≤ magnetization Λ 1 β :=
  magnetizationAt_anti_region h (fun _ => hβ) 0

private theorem bddBelow_magnetization (hβ : 0 ≤ β) :
    BddBelow (Set.range fun L => magnetization (box d L) 1 β) :=
  ⟨0, Set.forall_mem_range.mpr fun _ => magnetization_nonneg _ hβ⟩

/-- The magnetizations in growing boxes converge to the spontaneous magnetization. -/
theorem tendsto_spontaneousMagnetization (hβ : 0 ≤ β) :
    Tendsto (fun L => magnetization (box d L) 1 β) atTop (𝓝 (spontaneousMagnetization d β)) :=
  tendsto_atTop_ciInf (fun _ _ h => magnetization_anti_region (box_mono h) hβ)
    (bddBelow_magnetization hβ)

/-- The spontaneous magnetization is at most `⟨σ_0⟩⁺` in any finite region. -/
theorem spontaneousMagnetization_le (hβ : 0 ≤ β) (Λ : Finset (Site d)) :
    spontaneousMagnetization d β ≤ magnetization Λ 1 β := by
  obtain ⟨L, hL⟩ := exists_subset_box Λ
  exact (ciInf_le (bddBelow_magnetization hβ) L).trans (magnetization_anti_region hL hβ)

theorem spontaneousMagnetization_nonneg (hβ : 0 ≤ β) : 0 ≤ spontaneousMagnetization d β :=
  le_ciInf fun _ => magnetization_nonneg _ hβ

theorem spontaneousMagnetization_le_one (hβ : 0 ≤ β) : spontaneousMagnetization d β ≤ 1 :=
  (spontaneousMagnetization_le hβ ∅).trans (magnetization_le_one _)

/-- **The spontaneous magnetization increases with the inverse temperature.** -/
theorem monotoneOn_spontaneousMagnetization :
    MonotoneOn (spontaneousMagnetization d) (Set.Ici 0) := fun _ h _ _ hle =>
  le_ciInf fun _ => (spontaneousMagnetization_le h _).trans
    (magnetizationAt_mono_coupling zero_le_one (fun _ => h) (fun _ => hle) 0)

end PhysicsMath.StatisticalMechanics.IsingModel
