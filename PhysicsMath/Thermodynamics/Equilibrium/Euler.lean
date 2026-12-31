module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Thermodynamics.Equilibrium.Variables

/-!
# Euler's relation and the Gibbs–Duhem relation

## Main results
- `IsExtensive.fderiv_self`: `dS_X X = S X`
- `IsExtensive.fderiv_smul`: the derivative of the entropy does not change when the system is
  scaled; hence `T`, `p`, `μ` are intensive
- `fderiv_derivative_apply_self`: Gibbs and Duhem in any space of extensive quantities
- `euler_relation`: `U = T S - p V + μ N`
- `gibbs_duhem`: `S T' - V p' + N μ' = 0`

Neither relation needs concavity.

## References
- H. B. Callen, *Thermodynamics*, 2nd ed., Ch. 3
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Thermodynamics.Equilibrium

open Mathematics

section Homogeneity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {S : E → ℝ} {X : E}

/-- **Euler's theorem** for an extensive entropy: `dS_X X = S X`. -/
theorem IsExtensive.fderiv_self (hS : IsExtensive D S) (hX : X ∈ D)
    (hd : DifferentiableAt ℝ S X) : fderiv ℝ S X X = S X := by
  have h₁ := hasDerivAt_comp_line (f := S) (X := 0) (d := X) (s := 1) (by simpa using hd)
  simp only [zero_add, one_smul] at h₁
  have h₂ : HasDerivAt (fun t : ℝ => S (t • X)) (S X) 1 := by
    have h : HasDerivAt (fun t : ℝ => t * S X) (S X) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (S X)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds one_pos] with t ht
    exact hS t ht X hX
  exact h₁.unique h₂

private theorem IsExtensive.hasFDerivAt_smul (hS : IsExtensive D S) (hD : IsStateCone D)
    (hX : X ∈ D) (hd : DifferentiableAt ℝ S X) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt S (fderiv ℝ S X) (t • X) := by
  have htX := hD.smul_mem t ht X hX
  have hinv : t⁻¹ • t • X = X := inv_smul_smul₀ ht.ne' X
  have hcomp : HasFDerivAt (fun Z => t * S (t⁻¹ • Z)) (fderiv ℝ S X) (t • X) := by
    have hl : HasFDerivAt (fun Z : E => t⁻¹ • Z) (t⁻¹ • ContinuousLinearMap.id ℝ E) (t • X) :=
      (hasFDerivAt_id _).const_smul t⁻¹
    have hS' : HasFDerivAt S (fderiv ℝ S X) (t⁻¹ • t • X) := by
      rw [hinv]; exact hd.hasFDerivAt
    refine ((hS'.comp (t • X) hl).const_mul t).congr_fderiv ?_
    ext v
    simp [mul_inv_cancel_left₀ ht.ne']
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hD.isOpen.mem_nhds htX] with Z hZ
  rw [← hS t ht _ (hD.smul_mem _ (inv_pos.mpr ht) Z hZ), smul_inv_smul₀ ht.ne']

/-- The derivative of an extensive entropy is the same for a system and for a scaled copy of it. -/
theorem IsExtensive.fderiv_smul (hS : IsExtensive D S) (hD : IsStateCone D) (hX : X ∈ D) {t : ℝ}
    (ht : 0 < t) : fderiv ℝ S (t • X) = fderiv ℝ S X := by
  by_cases hd : DifferentiableAt ℝ S X
  · exact (hS.hasFDerivAt_smul hD hX hd ht).fderiv
  have hd' : ¬DifferentiableAt ℝ S (t • X) := fun h => hd (by
    have := (hS.hasFDerivAt_smul hD (hD.smul_mem t ht X hX) h (inv_pos.mpr ht)).differentiableAt
    rwa [inv_smul_smul₀ ht.ne'] at this)
  rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']

/-- **The relation of Gibbs and Duhem** in any space of extensive quantities: along a path in `D`,
the derivative `φ'` of the gradient `dS` of an extensive entropy vanishes on the state itself. -/
theorem fderiv_derivative_apply_self (hS : IsExtensive D S) {γ : ℝ → E} {s : ℝ} {γ' : E}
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

end Homogeneity

variable {D : Set State} {S : State → ℝ}

/-- `T`, `p` and `μ` do not change when the system is scaled: they are intensive. -/
theorem intensive_smul (hD : IsStateCone D) (hS : IsExtensive D S) {X : State} (hX : X ∈ D)
    {t : ℝ} (ht : 0 < t) :
    temperature S (t • X) = temperature S X ∧ pressure S (t • X) = pressure S X
      ∧ chemicalPotential S (t • X) = chemicalPotential S X := by
  simp [temperature, pressure, chemicalPotential, invTemperature, hS.fderiv_smul hD hX ht]

/-- A derivative applied to `v` is the sum of its partial derivatives times the components. -/
private theorem fderiv_apply_eq_sum (f : State →L[ℝ] ℝ) (v : State) :
    f v = v 0 * f (Pi.single 0 1) + v 1 * f (Pi.single 1 1) + v 2 * f (Pi.single 2 1) := by
  simpa [Mathematics.partialDeriv, Fin.sum_univ_three] using
    Mathematics.fderiv_apply_eq_sum f 0 v

/-- **Euler's relation** `U = T S - p V + μ N`. -/
theorem euler_relation (hS : IsExtensive D S) {X : State} (hX : X ∈ D)
    (hT : invTemperature S X ≠ 0) :
    X 0 = temperature S X * S X - pressure S X * X 1 + chemicalPotential S X * X 2 := by
  have h := hS.fderiv_self hX (differentiableAt_of_invTemperature_ne_zero hT)
  rw [fderiv_apply_eq_sum] at h
  have h0 : temperature S X * fderiv ℝ S X (Pi.single 0 1) = 1 := inv_mul_cancel₀ hT
  unfold pressure chemicalPotential
  linear_combination temperature S X * h - X 0 * h0

/-- **Gibbs–Duhem relation** `S T' - V p' + N μ' = 0`: along every differentiable path that stays
in `D` near `s` and along which `T`, `p` and `μ` are differentiable at `s`, the changes of the
intensive quantities are not independent. -/
theorem gibbs_duhem (hS : IsExtensive D S) {γ : ℝ → State} {s : ℝ} (hγ : ∀ᶠ r in 𝓝 s, γ r ∈ D)
    (hT : invTemperature S (γ s) ≠ 0) {γ' : State} (h : HasDerivAt γ γ' s)
    {T' p' μ' : ℝ} (hT' : HasDerivAt (fun r => temperature S (γ r)) T' s)
    (hp' : HasDerivAt (fun r => pressure S (γ r)) p' s)
    (hμ' : HasDerivAt (fun r => chemicalPotential S (γ r)) μ' s) :
    S (γ s) * T' - γ s 1 * p' + γ s 2 * μ' = 0 := by
  have hX : γ s ∈ D := hγ.self_of_nhds
  have hc := fun i => hasDerivAt_pi.mp h i
  have hSγ : HasDerivAt (fun r => S (γ r)) (fderiv ℝ S (γ s) γ') s :=
    (differentiableAt_of_invTemperature_ne_zero hT).hasFDerivAt.comp_hasDerivAt s h
  have hne : ∀ᶠ r in 𝓝 s, invTemperature S (γ r) ≠ 0 := by
    filter_upwards [hT'.continuousAt.eventually_ne (show temperature S (γ s) ≠ 0 from
      inv_ne_zero hT)] with r hr
    exact fun h0 => hr (by rw [temperature, h0, inv_zero])
  have hE : HasDerivAt (fun r => γ r 0)
      (T' * S (γ s) + temperature S (γ s) * fderiv ℝ S (γ s) γ'
        - (p' * γ s 1 + pressure S (γ s) * γ' 1)
        + (μ' * γ s 2 + chemicalPotential S (γ s) * γ' 2)) s := by
    have := ((hT'.mul hSγ).sub (hp'.mul (hc 1))).add (hμ'.mul (hc 2))
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hγ, hne] with r hr hr'
    exact euler_relation hS hr hr'
  have key := (hc 0).unique hE
  have h0 : temperature S (γ s) * fderiv ℝ S (γ s) (Pi.single 0 1) = 1 := inv_mul_cancel₀ hT
  have hchain := fderiv_apply_eq_sum (fderiv ℝ S (γ s)) γ'
  unfold pressure chemicalPotential at key
  linear_combination -key - temperature S (γ s) * hchain - γ' 0 * h0

end PhysicsMath.Thermodynamics.Equilibrium
