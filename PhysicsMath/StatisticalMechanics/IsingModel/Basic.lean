module

public import Mathlib.Data.Finset.Prod
public import PhysicsMath.Mathematics.GriffithsInequalities
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution

/-!
# The Ising model in a finite region of `ℤ^d`

Spins `±1` sit on the sites of a finite set `Λ ⊆ ℤ^d` and interact with their nearest neighbours.
All spins outside `Λ` are held at one value `η`, and the energy is
`E σ = -J ∑ σ_x σ_y`, the sum running over the bonds of which at least one end is in `Λ`.

* `η = 1`: plus boundary conditions;
* `η = -1`: minus boundary conditions;
* `η = 0`: free boundary conditions, since bonds leaving `Λ` then carry no energy.

The Gibbs state is the canonical distribution `canonical` of this energy, so that no physical
assumption beyond the principle of maximum entropy is used (`Canonical/Postulates.lean`). The
ferromagnetic case is `J ≥ 0`. The model itself, that is the energy, is an input.

For the inequalities it is convenient to allow one coupling `κ b` for every bond, with the inverse
temperature included in it: `expectation Λ η κ` is the state with the weight
`exp (∑ b, κ b σ_x σ_y)`. The Gibbs state at inverse temperature `β` is the case `κ b = β J`
(`sum_canonical_energy`).

## Main definitions
- `bonds`: the bonds that touch `Λ`
- `spin`: the spin at any site, equal to `η` outside `Λ`
- `energy`: the energy of a configuration
- `expectation`: the expectation value in the state with bond couplings `κ`
- `magnetizationAt`, `magnetization`: the mean spin

## Main results
- `sum_canonical_energy`: the canonical distribution gives `expectation` with `κ = β J`

## References
- S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, chapter 3
-/

@[expose] public section

open Real Finset PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {d : ℕ}

/-- `0 ≤ tanh β` for `0 ≤ β`. -/
theorem tanh_nonneg_of_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ tanh β := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.mpr hβ) (cosh_pos _).le

/-- A site of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- The bond `(x, i)` joins the site `x` to the site `x + e_i`. -/
abbrev Bond (d : ℕ) := Site d × Fin d

/-- The unit vector `e_i`. -/
def unitVec (i : Fin d) : Site d := Pi.single i 1

/-- The second end of a bond. -/
def Bond.head (b : Bond d) : Site d := b.1 + unitVec b.2

/-- The bonds with at least one end in `Λ`. -/
def bonds (Λ : Finset (Site d)) : Finset (Bond d) :=
  Λ ×ˢ univ ∪ (Λ ×ˢ univ).image fun b => (b.1 - unitVec b.2, b.2)

theorem mem_bonds {Λ : Finset (Site d)} {b : Bond d} : b ∈ bonds Λ ↔ b.1 ∈ Λ ∨ b.head ∈ Λ := by
  simp only [bonds, mem_union, mem_product, mem_univ, and_true, mem_image, Bond.head]
  refine or_congr_right ⟨?_, fun h => ⟨(b.1 + unitVec b.2, b.2), h, by simp⟩⟩
  rintro ⟨a, ha, rfl⟩
  simpa using ha

theorem bonds_mono {Λ Λ' : Finset (Site d)} (h : Λ ⊆ Λ') : bonds Λ ⊆ bonds Λ' := fun _ hb =>
  mem_bonds.mpr ((mem_bonds.mp hb).imp (@h _) (@h _))

/-- A configuration of the spins in `Λ`. -/
abbrev Config (Λ : Finset (Site d)) := Λ → ℤˣ

variable (Λ : Finset (Site d)) (η : ℝ)

/-- The spin at the site `x`: that of the configuration inside `Λ`, and `η` outside. -/
def spin (σ : Config Λ) (x : Site d) : ℝ :=
  if h : x ∈ Λ then signValue (σ ⟨x, h⟩) else η

/-- The energy `-J ∑ σ_x σ_y` over the bonds that touch `Λ`, with all spins outside `Λ` equal to
`η`. -/
def energy (J : ℝ) (σ : Config Λ) : ℝ :=
  -J * ∑ b ∈ bonds Λ, spin Λ η σ b.1 * spin Λ η σ b.head

/-- The spin at `x` as a character of the group of configurations, trivial outside `Λ`. -/
def siteChar (x : Site d) : Config Λ →* ℤˣ :=
  if h : x ∈ Λ then Pi.evalMonoidHom (fun _ : Λ => ℤˣ) ⟨x, h⟩ else 1

/-- The product of the spins of `Λ` at the ends of the bond `b`. -/
def bondChar (b : Bond d) : Config Λ →* ℤˣ := siteChar Λ b.1 * siteChar Λ b.head

/-- The factor that the fixed spins contribute to the bond `b`: it is `η` for a bond that leaves
`Λ`. -/
def bondFactor (b : Bond d) : ℝ := if b.1 ∈ Λ ∧ b.head ∈ Λ then 1 else η

/-- The expectation value of `f` in the state with weight `exp (∑ b, κ b σ_x σ_y)`. -/
noncomputable def expectation (κ : Bond d → ℝ) (f : Config Λ → ℝ) : ℝ :=
  characterExpect (fun b : bonds Λ => κ b.1 * bondFactor Λ η b.1) (fun b => bondChar Λ b.1) f

/-- The mean spin at the site `x`, for bond couplings `κ`. -/
noncomputable def magnetizationAt (κ : Bond d → ℝ) (x : Site d) : ℝ :=
  expectation Λ η κ fun σ => spin Λ η σ x

/-- The mean spin `⟨σ_0⟩` at the origin when all couplings are equal to `K = β J`. -/
noncomputable def magnetization (K : ℝ) : ℝ := magnetizationAt Λ η (fun _ => K) 0

variable {Λ η}

theorem spin_of_mem {x : Site d} (hx : x ∈ Λ) (σ : Config Λ) :
    spin Λ η σ x = signValue (siteChar Λ x σ) := by
  simp [spin, siteChar, hx]

theorem spin_of_notMem {x : Site d} (hx : x ∉ Λ) (σ : Config Λ) : spin Λ η σ x = η := by
  simp [spin, hx]

/-- The product of the spins at the ends of a bond is a constant times a character. -/
theorem spin_mul_spin {b : Bond d} (hb : b ∈ bonds Λ) (σ : Config Λ) :
    spin Λ η σ b.1 * spin Λ η σ b.head = bondFactor Λ η b * signValue (bondChar Λ b σ) := by
  rcases mem_bonds.mp hb with h | h <;> by_cases h1 : b.1 ∈ Λ <;> by_cases h2 : b.head ∈ Λ <;>
    simp_all [spin, siteChar, bondChar, bondFactor, mul_comm]

/-- The Boltzmann factor of the state with bond couplings `κ`. -/
theorem characterWeight_eq_exp (κ : Bond d → ℝ) (σ : Config Λ) :
    characterWeight (fun b : bonds Λ => κ b.1 * bondFactor Λ η b.1) (fun b => bondChar Λ b.1) σ
      = exp (∑ b ∈ bonds Λ, κ b * (spin Λ η σ b.1 * spin Λ η σ b.head)) := by
  rw [characterWeight, ← sum_coe_sort (bonds Λ)]
  exact congrArg _ (sum_congr rfl fun b _ => by rw [spin_mul_spin b.2, mul_assoc])

/-- **The Gibbs state**: averaging with the canonical distribution of the energy at inverse
temperature `β` gives the state with all bond couplings equal to `β J`. -/
theorem sum_canonical_energy (J β : ℝ) (f : Config Λ → ℝ) :
    ∑ σ, canonical (energy Λ η J) β σ * f σ = expectation Λ η (fun _ => β * J) f := by
  have h : ∀ σ : Config Λ, exp (-β * energy Λ η J σ)
      = characterWeight (fun b : bonds Λ => β * J * bondFactor Λ η b.1)
          (fun b => bondChar Λ b.1) σ := fun σ => by
    rw [characterWeight_eq_exp (fun _ => β * J), energy, ← mul_sum]
    congr 1
    ring
  simp only [canonical, partitionFunction, expectation, characterExpect, h, div_mul_eq_mul_div,
    ← sum_div, mul_comm (characterWeight _ _ _)]

end PhysicsMath.StatisticalMechanics.IsingModel
