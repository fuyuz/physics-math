module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.ConstantOfDerivZero
public import PhysicsMath.Thermodynamics.PhaseRule.GibbsDuhem

/-!
# The equation of Duhem and Margules

Along the compositions of a binary solution at a fixed temperature and pressure,
`x dμ₁ + (1 - x) dμ₂ = 0`. With an ideal vapour, `μᵢ = cᵢ + T ln pᵢ`, this relates the partial
pressures `p₁`, `p₂`: if the solvent obeys Raoult's law on an interval of dilute solutions, the
solute obeys Henry's law there.

## Physical assumptions
- **Extensivity** (`IsExtensive`, from `Equilibrium/Postulates.lean`) for `duhem_margules`.
- **Ideal vapour**: the chemical potential of a substance in the vapour is `c + T ln p` with its
  partial pressure `p`, and is that of the solution in equilibrium with it. An approximation that
  describes the vapour.
- Raoult's law `p₁ = x p₁*` for the solvent is a **hypothesis** of `henry_of_raoult`.

## Main results
- `duhem_margules`
- `isDuhemMargulesAt_of_chemicalPotential`
- `henry_of_raoult`

## Not covered
Vapours that are not ideal.

## References
- J. W. Gibbs, *On the Equilibrium of Heterogeneous Substances*, Trans. Conn. Acad. Arts Sci.
  **3**, 108 and 343 (1875–1878)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics PhysicsMath.Thermodynamics.Equilibrium
open PhysicsMath.Thermodynamics.PhaseRule
open scoped Topology

namespace PhysicsMath.Thermodynamics.Mixtures

/-- **Duhem and Margules**: along a path of states of a binary system with constant temperature and
pressure, the changes of the chemical potentials obey `x μ₁' + (1 - x) μ₂' = 0`, with the mole
fraction `x = N₁/(N₁ + N₂)`. -/
theorem duhem_margules {D : Set (MixtureState (Fin 2))} {S : MixtureState (Fin 2) → ℝ}
    (hS : IsExtensive D S) {γ : ℝ → MixtureState (Fin 2)} {s : ℝ} (hγ : ∀ᶠ r in 𝓝 s, γ r ∈ D)
    (hT : invTemperature S (γ s) ≠ 0) {γ' : MixtureState (Fin 2)} (h : HasDerivAt γ γ' s)
    (hT' : ∀ᶠ r in 𝓝 s, temperature S (γ r) = temperature S (γ s))
    (hp' : ∀ᶠ r in 𝓝 s, pressure S (γ r) = pressure S (γ s)) {μ' : Fin 2 → ℝ}
    (hμ' : ∀ i, HasDerivAt (fun r => chemicalPotential S (γ r) i) (μ' i) s)
    (hN : (γ s).2.2 0 + (γ s).2.2 1 ≠ 0) :
    (γ s).2.2 0 / ((γ s).2.2 0 + (γ s).2.2 1) * μ' 0
      + (1 - (γ s).2.2 0 / ((γ s).2.2 0 + (γ s).2.2 1)) * μ' 1 = 0 := by
  have key := gibbs_duhem hS hγ hT h
    ((hasDerivAt_const s _).congr_of_eventuallyEq hT')
    ((hasDerivAt_const s _).congr_of_eventuallyEq hp') hμ'
  rw [mul_zero, mul_zero, sub_zero, zero_add, Fin.sum_univ_two] at key
  field_simp
  linear_combination key

/-- The partial pressures `p₁`, `p₂` of a binary solution, as functions of the mole fraction of the
first substance, obey the equation of **Duhem and Margules** at `x`:
`x (ln p₁)' + (1 - x) (ln p₂)' = 0`. -/
def IsDuhemMargulesAt (p₁ p₂ : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ l₁ l₂ : ℝ, HasDerivAt (fun y => log (p₁ y)) l₁ x ∧ HasDerivAt (fun y => log (p₂ y)) l₂ x
    ∧ x * l₁ + (1 - x) * l₂ = 0

/-- With an ideal vapour, `μᵢ = cᵢ + T ln pᵢ`, the equation of Duhem and Margules for the chemical
potentials is that for the partial pressures. -/
theorem isDuhemMargulesAt_of_chemicalPotential {p₁ p₂ μ₁ μ₂ : ℝ → ℝ} {T c₁ c₂ m₁ m₂ x : ℝ}
    (hT : T ≠ 0) (h₁ : ∀ᶠ y in 𝓝 x, μ₁ y = c₁ + T * log (p₁ y))
    (h₂ : ∀ᶠ y in 𝓝 x, μ₂ y = c₂ + T * log (p₂ y)) (hm₁ : HasDerivAt μ₁ m₁ x)
    (hm₂ : HasDerivAt μ₂ m₂ x) (h : x * m₁ + (1 - x) * m₂ = 0) : IsDuhemMargulesAt p₁ p₂ x := by
  have key : ∀ {p μ : ℝ → ℝ} {c m : ℝ}, (∀ᶠ y in 𝓝 x, μ y = c + T * log (p y)) →
      HasDerivAt μ m x → HasDerivAt (fun y => log (p y)) (m / T) x := by
    intro p μ c m he hm
    refine ((hm.sub_const c).div_const T).congr_of_eventuallyEq ?_
    filter_upwards [he] with y hy
    rw [hy, add_sub_cancel_left, mul_div_cancel_left₀ _ hT]
  refine ⟨m₁ / T, m₂ / T, key h₁ hm₁, key h₂ hm₂, ?_⟩
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, h, zero_div]

/-- **Raoult's law for the solvent implies Henry's law for the solute**: if `p₁ = x p₁*` on the
interval `a < x < 1` of dilute solutions and the equation of Duhem and Margules holds there, then
`p₂ = K (1 - x)` there, with a constant `K > 0`. -/
theorem henry_of_raoult {p₁ p₂ : ℝ → ℝ} {p a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hp : p ≠ 0)
    (hr : ∀ x ∈ Ioo a 1, p₁ x = x * p) (h₂ : ∀ x ∈ Ioo a 1, 0 < p₂ x)
    (hdm : ∀ x ∈ Ioo a 1, IsDuhemMargulesAt p₁ p₂ x) :
    ∃ K, 0 < K ∧ ∀ x ∈ Ioo a 1, p₂ x = K * (1 - x) := by
  have hd : ∀ x ∈ Ioo a 1, HasDerivAt (fun y => log (p₂ y) - log (1 - y)) 0 x := by
    intro x hx
    obtain ⟨l₁, l₂, hl₁, hl₂, h⟩ := hdm x hx
    have hx0 : x ≠ 0 := (ha.trans_lt hx.1).ne'
    have hx1 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx.2).ne'
    have hl : HasDerivAt (fun y => log (p₁ y)) x⁻¹ x := by
      refine ((hasDerivAt_log hx0).add_const (log p)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [hr y hy, log_mul (ha.trans_lt hy.1).ne' hp]
    rw [hl₁.unique hl, mul_inv_cancel₀ hx0] at h
    have hs : HasDerivAt (fun y => log (1 - y)) (-1 / (1 - x)) x :=
      ((hasDerivAt_id' x).const_sub 1).log hx1
    refine (hl₂.sub hs).congr_deriv ?_
    field_simp
    linear_combination h
  obtain ⟨x₀, hx₀⟩ := nonempty_Ioo.2 ha1
  have h0 : (0 : ℝ) < 1 - x₀ := sub_pos.2 hx₀.2
  refine ⟨p₂ x₀ / (1 - x₀), div_pos (h₂ _ hx₀) h0, fun x hx => ?_⟩
  have h1 : (0 : ℝ) < 1 - x := sub_pos.2 hx.2
  have h := eq_of_hasDerivAt_zero isOpen_Ioo isPreconnected_Ioo hd hx hx₀
  rw [← log_div (h₂ x hx).ne' h1.ne', ← log_div (h₂ x₀ hx₀).ne' h0.ne'] at h
  have h' := log_injOn_pos (div_pos (h₂ x hx) h1) (div_pos (h₂ _ hx₀) h0) h
  rw [← h', div_mul_cancel₀ _ h1.ne']

end PhysicsMath.Thermodynamics.Mixtures
