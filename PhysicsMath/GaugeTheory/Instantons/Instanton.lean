module

public import PhysicsMath.GaugeTheory.Instantons.Bound
public import PhysicsMath.GaugeTheory.Instantons.Su2Fields
public import PhysicsMath.Mathematics.RadialIntegralFour
public import PhysicsMath.Mathematics.ThooftSymbols

/-!
# The instanton

For `s = ±1` and any size `ρ ≠ 0` the potential
`A_μ = ∑_a 2 η_aμν x_ν / (|x|² + ρ²) t_a`, with the symbols `η` of 't Hooft, has the field
strength `F_μν = -4ρ² η_aμν / (|x|² + ρ²)² t_a`. It is self-dual for `s = 1` and anti-self-dual for
`s = -1`, so it solves the Euclidean Yang-Mills equations. It is smooth, its action is `8π²/g²`
**for every size `ρ`**, and its charge is `k = s`: it saturates the bound.

## Physical assumptions
The Euclidean action and field equations are inputs that describe the system.

## Main definitions
- `instantonPotential s ρ`

## Main results
- `fieldStrength_instantonPotential`, `dualStrength_instantonPotential`
- `solvesEuclideanYangMills_instantonPotential`
- `euclideanAction_instantonPotential`: `S = 8π²/g²`
- `instantonNumber_instantonPotential`: `k = s`

## References
- A. A. Belavin, A. M. Polyakov, A. S. Schwartz, Yu. S. Tyupkin, *Pseudoparticle solutions of the
  Yang-Mills equations*, Phys. Lett. B **59**, 85 (1975)
- G. 't Hooft, *Computation of the quantum effects due to a four-dimensional pseudoparticle*,
  Phys. Rev. D **14**, 3432 (1976)
-/

@[expose] public section

open Real Matrix MeasureTheory PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.GaugeTheory.YangMills
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.Instantons

variable {s ρ g : ℝ}

/-- The **instanton** `A_μ = ∑_a 2 η_aμν x_ν / (|x|² + ρ²) t_a` of size `ρ`, centred at the
origin. -/
noncomputable def instantonPotential (s ρ : ℝ) : Potential 2 :=
  su2Potential fun x a μ => 2 * (thooftSymbol s a *ᵥ x) μ / (radiusSq x + ρ ^ 2)

private theorem radiusSq_add_sq_pos (hρ : ρ ≠ 0) (x : FourVector) : 0 < radiusSq x + ρ ^ 2 :=
  add_pos_of_nonneg_of_pos (radiusSq_nonneg x) (by positivity)

private theorem contDiff_instantonComponent (hρ : ρ ≠ 0) (s : ℝ) (a : Fin 3) (μ : Fin 4)
    {m : ℕ∞ω} : ContDiff ℝ m fun x : FourVector =>
      2 * (thooftSymbol s a *ᵥ x) μ / (radiusSq x + ρ ^ 2) := by
  refine ContDiff.div ?_ (contDiff_radiusSq.add contDiff_const)
    fun x => (radiusSq_add_sq_pos hρ x).ne'
  simp only [mulVec, dotProduct]
  exact contDiff_const.mul (ContDiff.sum fun κ _ =>
    contDiff_const.mul (contDiff_pi.1 contDiff_id κ))

/-- The instanton is smooth. -/
theorem contDiff_instantonPotential (hρ : ρ ≠ 0) (s : ℝ) {m : ℕ∞ω} :
    ContDiff ℝ m (instantonPotential s ρ) :=
  contDiff_su2Potential fun a μ => contDiff_instantonComponent hρ s a μ

/-- `∂_μ (2 (M x)_ν / (|x|² + c)) = 2 M_νμ / D - 4 (M x)_ν x_μ / D²`. -/
private theorem partialDeriv_instantonComponent (M : Matrix (Fin 4) (Fin 4) ℝ) {c : ℝ}
    (x : FourVector) (μ ν : Fin 4) (hD : radiusSq x + c ≠ 0)
    (hdiff : DifferentiableAt ℝ (fun y : FourVector => 2 * (M *ᵥ y) ν / (radiusSq y + c)) x) :
    partialDeriv μ (fun y => 2 * (M *ᵥ y) ν / (radiusSq y + c)) x
      = 2 * M ν μ / (radiusSq x + c)
        - 4 * (M *ᵥ x) ν * x μ / (radiusSq x + c) ^ 2 := by
  have h0 : x + (0 : ℝ) • (Pi.single μ 1 : FourVector) = x := by simp
  have h1 := hasDerivAt_line_partialDeriv
    (f := fun y : FourVector => 2 * (M *ᵥ y) ν / (radiusSq y + c)) (x := x) (i := μ) (t := 0)
    (by rwa [h0])
  rw [h0] at h1
  have hn : HasDerivAt (fun t : ℝ => 2 * (M *ᵥ (x + t • Pi.single μ 1)) ν) (2 * M ν μ) 0 := by
    have h : (fun t : ℝ => 2 * (M *ᵥ (x + t • Pi.single μ 1)) ν)
        = fun t => 2 * ((M *ᵥ x) ν + t * M ν μ) := by
      funext t
      rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, mulVec_single_one, col_apply,
        smul_eq_mul]
    rw [h]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (M ν μ)).const_add ((M *ᵥ x) ν)).const_mul 2
  have hr := (hasDerivAt_radiusSq_line x μ 0).add_const c
  have h2 := hn.fun_div hr (by rwa [h0])
  rw [h1.unique h2, h0]
  simp only [add_zero]
  field_simp
  ring

/-- **The field strength of the instanton**: `F_μν = -4ρ² η_aμν / (|x|² + ρ²)² t_a`. -/
theorem fieldStrength_instantonPotential (hs : s ^ 2 = 1) (hρ : ρ ≠ 0) (x : FourVector)
    (μ ν : Fin 4) :
    fieldStrength (instantonPotential s ρ) x μ ν
      = su2Combination fun a => -(4 * ρ ^ 2 / (radiusSq x + ρ ^ 2) ^ 2)
        * thooftSymbol s a μ ν := by
  have hD := (radiusSq_add_sq_pos hρ x).ne'
  have hd : ∀ a κ, DifferentiableAt ℝ (fun y : FourVector =>
      2 * (thooftSymbol s a *ᵥ y) κ / (radiusSq y + ρ ^ 2)) x := fun a κ =>
    (contDiff_instantonComponent (m := 1) hρ s a κ).differentiable one_ne_zero x
  unfold instantonPotential
  rw [fieldStrength_su2Potential hd]
  congr 1
  funext a
  have hc : ∀ κ, (fun b => 2 * (thooftSymbol s b *ᵥ x) κ / (radiusSq x + ρ ^ 2))
      = (2 / (radiusSq x + ρ ^ 2)) • fun b => (thooftSymbol s b *ᵥ x) κ := fun κ => by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hr : ∑ κ, x κ ^ 2 = radiusSq x := rfl
  unfold su2Strength
  rw [partialDeriv_instantonComponent _ x μ ν hD (hd a ν),
    partialDeriv_instantonComponent _ x ν μ hD (hd a μ), hc μ, hc ν]
  simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [crossProduct_thooftSymbol_mulVec hs, hr, thooftSymbol_antisymm s a ν μ]
  field_simp
  ring

/-- **The instanton is (anti-)self-dual**: `*F = s F`. -/
theorem dualStrength_instantonPotential (hs : s ^ 2 = 1) (hρ : ρ ≠ 0) (x : FourVector) :
    dualStrength (instantonPotential s ρ) x
      = fun μ ν => s • fieldStrength (instantonPotential s ρ) x μ ν := by
  set c := -(4 * ρ ^ 2 / (radiusSq x + ρ ^ 2) ^ 2) with hc
  set G : Fin 4 → Fin 4 → Fin 3 → ℝ := fun μ ν a => c * thooftSymbol s a μ ν with hG
  have hF : fieldStrength (instantonPotential s ρ) x = fun μ ν => su2Combination (G μ ν) :=
    funext fun μ => funext fun ν => fieldStrength_instantonPotential hs hρ x μ ν
  have hdual : dualTwoForm G = fun μ ν => s • G μ ν := by
    funext μ ν a
    have h1 := map_dualTwoForm (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a) G μ ν
    have h2 : (fun ρ σ => LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a (G ρ σ))
        = fun ρ σ => c • thooftSymbol s a ρ σ := rfl
    rw [h2, dualTwoForm_smul c fun ρ σ => thooftSymbol s a ρ σ, dualTwoForm_thooftSymbol hs] at h1
    rw [show dualTwoForm G μ ν a = c • (s * thooftSymbol s a μ ν) from h1]
    simp only [hG, Pi.smul_apply, smul_eq_mul]
    ring
  funext μ ν
  unfold dualStrength
  rw [hF, ← map_dualTwoForm su2Combination G μ ν, hdual, map_smul]

/-- The instanton solves the Euclidean Yang-Mills equations. -/
theorem solvesEuclideanYangMills_instantonPotential (hs : s ^ 2 = 1) (hρ : ρ ≠ 0) :
    SolvesEuclideanYangMills (instantonPotential s ρ) :=
  solvesEuclideanYangMills_of_dual_eq (contDiff_instantonPotential hρ s)
    (by rintro rfl; norm_num at hs) (dualStrength_instantonPotential hs hρ)

/-- The density of the action is `96 ρ⁴ / (|x|² + ρ²)⁴`. -/
theorem actionDensity_instantonPotential (hs : s ^ 2 = 1) (hρ : ρ ≠ 0) (x : FourVector) :
    actionDensity (instantonPotential s ρ) x
      = 96 * ρ ^ 4 * ((radiusSq x + ρ ^ 2) ^ 4)⁻¹ := by
  have hD := (radiusSq_add_sq_pos hρ x).ne'
  unfold actionDensity
  simp only [fieldStrength_instantonPotential hs hρ]
  rw [sum_traceForm_su2Combination]
  have h : ∀ c : ℝ, ∑ μ, ∑ ν, ∑ a, (c * thooftSymbol s a μ ν) ^ 2 = 12 * c ^ 2 := fun c => by
    simp only [mul_pow, ← Finset.mul_sum]
    have h1 : ∑ μ, ∑ ν, ∑ a, thooftSymbol s a μ ν ^ 2
        = ∑ a, ∑ μ, ∑ ν, thooftSymbol s a μ ν ^ 2 := by
      rw [eq_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    rw [h1, sum_thooftSymbol_sq hs, mul_comm]
  rw [h]
  field_simp
  ring

theorem hasFiniteAction_instantonPotential (hs : s ^ 2 = 1) (hρ : ρ ≠ 0) :
    HasFiniteAction (instantonPotential s ρ) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  exact ((integrable_inv_radiusSq_add_pow_four hρ2).const_mul (96 * ρ ^ 4)).congr
    (Filter.Eventually.of_forall fun x => (actionDensity_instantonPotential hs hρ x).symm)

private theorem integral_actionDensity_instantonPotential (hs : s ^ 2 = 1) (hρ : ρ ≠ 0) :
    ∫ x, actionDensity (instantonPotential s ρ) x = 16 * π ^ 2 := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  simp only [actionDensity_instantonPotential hs hρ]
  rw [integral_const_mul]
  refine (congrArg _ (integral_inv_radiusSq_add_pow_four hρ2)).trans ?_
  field_simp
  ring

/-- **The action of the instanton** is `8π²/g²` for every size `ρ`. -/
theorem euclideanAction_instantonPotential (hs : s ^ 2 = 1) (hρ : ρ ≠ 0) (g : ℝ) :
    euclideanAction g (instantonPotential s ρ) = 8 * π ^ 2 / g ^ 2 := by
  rw [euclideanAction, integral_actionDensity_instantonPotential hs hρ]
  ring

/-- **The charge of the instanton** is `k = s`. -/
theorem instantonNumber_instantonPotential (hs : s ^ 2 = 1) (hρ : ρ ≠ 0) :
    instantonNumber (instantonPotential s ρ) = s := by
  have h : ∀ x, pseudoscalarContract (fieldStrength (instantonPotential s ρ) x)
      = -(2 * s) * actionDensity (instantonPotential s ρ) x := fun x => by
    have h1 := sum_traceForm_dualStrength (instantonPotential s ρ) x
    rw [dualStrength_instantonPotential hs hρ] at h1
    simp only [map_smul, smul_eq_mul, ← Finset.mul_sum] at h1
    rw [actionDensity]
    linear_combination -2 * h1
  have hπ := pi_ne_zero
  simp only [instantonNumber, h]
  rw [integral_const_mul, integral_actionDensity_instantonPotential hs hρ]
  field_simp
  ring

end PhysicsMath.GaugeTheory.Instantons
