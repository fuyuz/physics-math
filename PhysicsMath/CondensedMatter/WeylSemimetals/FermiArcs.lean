module

public import PhysicsMath.CondensedMatter.QuantumSpinHall.EdgeStates
public import PhysicsMath.CondensedMatter.WeylSemimetals.TwoNodeModel

/-!
# Fermi arcs

The model of `TwoNodeModel.lean` on the half space `n ≥ 1` in the first direction, with the
momentum `(k₁, k₂)` along the surface. For each `k₂` it is the Qi–Wu–Zhang model with the mass
`m(k₂)` on a half plane (`QuantumSpinHall/EdgeStates.lean`). There is a surface state of energy
zero exactly for `k₁ = 0` and `|k₂| < κ`: the **Fermi arc**, an open line in the surface
Brillouin zone that ends at the projections of the two Weyl points (Wan, Turner, Vishwanath and
Savrasov). The state is `Mⁿ (1, -i)` with `M = 1 + cos κ - cos k₂`, and `M → 1` at the ends of the
arc: there it goes over into the bulk.

## Physical assumptions
Non-interacting electrons in a clean half space with a flat surface. The Hamiltonian is an input.

## Main definitions
- `TwoNodes.surfaceHamiltonian κ k₁ k₂`

## Main results
- `TwoNodes.bulkHamiltonian_surface`: the bulk of the chain is the three-dimensional model
- `TwoNodes.exists_surfaceState_iff`: **the Fermi arc**
- `TwoNodes.surfaceHamiltonian_edgeState`, `TwoNodes.spinor_surfaceState`
- `TwoNodes.tendsto_decayFactor`

## Not covered
Other surfaces, the shape of the arcs of real materials, the surface states of finite slabs.

## References
- X. Wan, A. M. Turner, A. Vishwanath, S. Y. Savrasov, *Topological semimetal and Fermi-arc
  surface states in the electronic structure of pyrochlore iridates*, Phys. Rev. B **83**, 205101
  (2011)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals.TwoNodes

open Matrix Complex Filter
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.CondensedMatter.QuantumSpinHall
open scoped Real Topology

/-- The Hamiltonian of the half space at the surface momentum `(k₁, k₂)`. -/
noncomputable def surfaceHamiltonian (κ k₁ k₂ : ℝ) : ChainSpace →L[ℂ] ChainSpace :=
  edgeHamiltonian (mass κ k₂) k₁

/-- **The bulk of the chain is the three-dimensional model**: on a plane wave `e^{iqn}` it acts as
`d(q, k₁, k₂)·σ`. -/
theorem bulkHamiltonian_surface (κ q k₁ k₂ : ℝ) :
    onSite (mass κ k₂) k₁ + exp (q * I) • edgeHop + exp (-(q * I)) • edgeHopᴴ
      = pauliVector (d κ ![q, k₁, k₂]) := by
  rw [bulkHamiltonian_eq, twoBandHamiltonian, ← d_slicePoint κ k₂]
  simp only [slicePoint_two]

/-- The surface state `Mⁿ (1, -i)` has the energy `-sin k₁`. -/
theorem surfaceHamiltonian_edgeState {κ k₁ k₂ : ℝ} (h : |mass κ k₂ - Real.cos k₁| < 1) :
    surfaceHamiltonian κ k₁ k₂ (edgeState (mass κ k₂) k₁)
      = (-(Real.sin k₁) : ℂ) • edgeState (mass κ k₂) k₁ :=
  edgeHamiltonian_edgeState h

/-- The decay factor of the zero mode on the arc is `M = 1 + cos κ - cos k₂`. -/
theorem spinor_surfaceState {κ k₂ : ℝ} (h : |mass κ k₂ - 1| < 1) (n : ℕ) :
    spinor (edgeState (mass κ k₂) 0) n = ((mass κ k₂ - 1 : ℝ) : ℂ) ^ n • ![1, -I] := by
  have h' := spinor_edgeState (m := mass κ k₂) (k := 0) (by rwa [Real.cos_zero]) n
  rwa [Real.cos_zero] at h'

/-- **The Fermi arc**: in one surface Brillouin zone there is a surface state of energy zero
exactly for `k₁ = 0` and `|k₂| < κ`. -/
theorem exists_surfaceState_iff {κ k₁ k₂ : ℝ} (h0 : 0 < κ) (hπ : κ < π)
    (h₁ : k₁ ∈ Set.Ioc (-π) π) (h₂ : k₂ ∈ Set.Icc (-π) π) :
    (∃ x ≠ 0, surfaceHamiltonian κ k₁ k₂ x = 0) ↔ k₁ = 0 ∧ |k₂| < κ := by
  have hm := mass_pos h0 hπ k₂
  have hcos : Real.cos κ < Real.cos k₂ ↔ |k₂| < κ := by
    rw [← Real.cos_abs k₂]
    exact Real.strictAntiOn_cos.lt_iff_gt ⟨h0.le, hπ.le⟩ ⟨abs_nonneg _, abs_le.2 h₂⟩
  have harc : |mass κ k₂ - 1| < 1 ↔ |k₂| < κ := by
    rw [abs_lt, ← hcos, mass]
    rw [mass] at hm
    constructor
    · rintro ⟨-, h⟩
      linarith
    · exact fun h => ⟨by linarith, by linarith⟩
  rw [surfaceHamiltonian, exists_zeroEnergy_iff]
  constructor
  · rintro ⟨hs, hM⟩
    rcases eq_or_lt_of_le h₁.2 with h | h
    · rw [h, Real.cos_pi, sub_neg_eq_add, abs_lt] at hM
      linarith [hM.2]
    · have hk : k₁ = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt h₁.1 h).1 hs
      rw [hk, Real.cos_zero] at hM
      exact ⟨hk, harc.1 hM⟩
  · rintro ⟨rfl, h⟩
    rw [Real.sin_zero, Real.cos_zero]
    exact ⟨rfl, harc.2 h⟩

/-- **At the ends of the arc the surface state goes over into the bulk**: its decay factor tends
to `1`. -/
theorem tendsto_decayFactor (κ : ℝ) {z : ℝ} (hz : |z| = κ) :
    Tendsto (fun k₂ => mass κ k₂ - 1) (𝓝 z) (𝓝 1) := by
  have h : Continuous fun k₂ => mass κ k₂ - 1 := by
    unfold mass
    fun_prop
  have e : mass κ z - 1 = 1 := by
    rw [mass, ← Real.cos_abs z, hz]
    ring
  have h' := h.tendsto z
  rwa [e] at h'

end PhysicsMath.CondensedMatter.WeylSemimetals.TwoNodes
