module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Thermodynamics.Equilibrium.Euler
public import PhysicsMath.Thermodynamics.PhaseRule.Variables

/-!
# Euler's relation and the relation of Gibbs and Duhem for a mixture

For an extensive entropy `S` of any number of substances, `U = T S - p V + ∑ μ_i N_i`, and along
every differentiable path `S T' - V p' + ∑ N_i μ_i' = 0`: the `r + 2` intensive quantities of one
phase are not independent.

## Physical assumptions
- **Extensivity** (`IsExtensive`, from `Equilibrium/Postulates.lean`).
- The set of possible values contains the path near the point considered. No concavity is used.

## Main results
- `fderiv_derivative_apply_self`: the general form, in any space of extensive quantities
- `euler_relation`, `gibbs_duhem`

## Not covered
That the entropy of a given substance is differentiable.

## References
- J. W. Gibbs, *On the Equilibrium of Heterogeneous Substances*, Trans. Conn. Acad. Arts Sci.
  **3**, 108 and 343 (1875–1878)
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace PhysicsMath.Thermodynamics.PhaseRule

open Equilibrium

/-- **The relation of Gibbs and Duhem** in any space of extensive quantities: along a path in `D`,
the derivative `φ'` of the gradient `dS` of an extensive entropy vanishes on the state itself. -/
theorem fderiv_derivative_apply_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {S : E → ℝ} (hS : IsExtensive D S) {γ : ℝ → E} {s : ℝ} {γ' : E}
    (hγ : ∀ᶠ r in 𝓝 s, γ r ∈ D) (hd : ∀ᶠ r in 𝓝 s, DifferentiableAt ℝ S (γ r))
    (h : HasDerivAt γ γ' s) {φ' : E →L[ℝ] ℝ}
    (hφ : HasDerivAt (fun r => fderiv ℝ S (γ r)) φ' s) : φ' (γ s) = 0 := by
  have h1 : HasDerivAt (fun r => S (γ r)) (fderiv ℝ S (γ s) γ') s :=
    hd.self_of_nhds.hasFDerivAt.comp_hasDerivAt s h
  have h2 : HasDerivAt (fun r => S (γ r)) (φ' (γ s) + fderiv ℝ S (γ s) γ') s := by
    refine (hφ.clm_apply h).congr_of_eventuallyEq ?_
    filter_upwards [hγ, hd] with r hr hr'
    exact (hS.fderiv_self hr hr').symm
  exact add_eq_right.1 (h2.unique h1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Set (MixtureState ι)}
  {S : MixtureState ι → ℝ}

/-- **Euler's relation** `U = T S - p V + ∑ μ_i N_i`. -/
theorem euler_relation (hS : IsExtensive D S) {X : MixtureState ι} (hX : X ∈ D)
    (hT : invTemperature S X ≠ 0) :
    X.1 = temperature S X * S X - pressure S X * X.2.1
      + ∑ i, chemicalPotential S X i * X.2.2 i := by
  have h := hS.fderiv_self hX (differentiableAt_of_invTemperature_ne_zero hT)
  rw [fderiv_apply_mixture] at h
  have h0 : temperature S X * fderiv ℝ S X (1, 0, 0) = 1 := inv_mul_cancel₀ hT
  have hsum : ∑ i, chemicalPotential S X i * X.2.2 i
      = -(temperature S X * ∑ i, X.2.2 i * fderiv ℝ S X (0, 0, Pi.single i 1)) := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [chemicalPotential]; ring
  rw [hsum, pressure]
  linear_combination temperature S X * h - X.1 * h0

/-- **The relation of Gibbs and Duhem** `S T' - V p' + ∑ N_i μ_i' = 0`, along every differentiable
path that stays in `D` near `s` and along which `T`, `p` and the `μ_i` are differentiable. -/
theorem gibbs_duhem (hS : IsExtensive D S) {γ : ℝ → MixtureState ι} {s : ℝ}
    (hγ : ∀ᶠ r in 𝓝 s, γ r ∈ D) (hT : invTemperature S (γ s) ≠ 0) {γ' : MixtureState ι}
    (h : HasDerivAt γ γ' s) {T' p' : ℝ} {μ' : ι → ℝ}
    (hT' : HasDerivAt (fun r => temperature S (γ r)) T' s)
    (hp' : HasDerivAt (fun r => pressure S (γ r)) p' s)
    (hμ' : ∀ i, HasDerivAt (fun r => chemicalPotential S (γ r) i) (μ' i) s) :
    S (γ s) * T' - (γ s).2.1 * p' + ∑ i, (γ s).2.2 i * μ' i = 0 := by
  have hU : HasDerivAt (fun r => (γ r).1) γ'.1 s := h.fst
  have hV : HasDerivAt (fun r => (γ r).2.1) γ'.2.1 s := h.snd.fst
  have hN : ∀ i, HasDerivAt (fun r => (γ r).2.2 i) (γ'.2.2 i) s :=
    fun i => hasDerivAt_pi.1 h.snd.snd i
  have hSγ : HasDerivAt (fun r => S (γ r)) (fderiv ℝ S (γ s) γ') s :=
    (differentiableAt_of_invTemperature_ne_zero hT).hasFDerivAt.comp_hasDerivAt s h
  have hne : ∀ᶠ r in 𝓝 s, invTemperature S (γ r) ≠ 0 := by
    have h0 : temperature S (γ s) ≠ 0 := inv_ne_zero hT
    filter_upwards [hT'.continuousAt.eventually_ne h0] with r hr
    exact fun h1 => hr (by rw [temperature, h1, inv_zero])
  have hE := ((hT'.mul hSγ).sub (hp'.mul hV)).add
    (HasDerivAt.fun_sum (u := univ) fun i _ => (hμ' i).mul (hN i))
  have key := hU.unique (hE.congr_of_eventuallyEq (by
    filter_upwards [hγ, hne] with r hr hr'
    exact euler_relation hS hr hr'))
  have h0 : temperature S (γ s) * fderiv ℝ S (γ s) (1, 0, 0) = 1 := inv_mul_cancel₀ hT
  have hchain := fderiv_apply_mixture (fderiv ℝ S (γ s)) γ'
  have hsum : ∑ i, (μ' i * (γ s).2.2 i + chemicalPotential S (γ s) i * γ'.2.2 i)
      = ∑ i, (γ s).2.2 i * μ' i - temperature S (γ s)
        * ∑ i, γ'.2.2 i * fderiv ℝ S (γ s) (0, 0, Pi.single i 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [chemicalPotential]; ring
  rw [hsum, pressure] at key
  linear_combination -key - temperature S (γ s) * hchain - γ'.1 * h0

end PhysicsMath.Thermodynamics.PhaseRule
