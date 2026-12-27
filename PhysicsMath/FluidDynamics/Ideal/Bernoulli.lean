module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.FluidDynamics.Ideal.Calculus
public import PhysicsMath.FluidDynamics.Ideal.Euler

/-!
# Bernoulli's theorem

In a steady flow of an ideal fluid in a potential force field `b = -∇Φ`, the quantity
`½ |v|² + h + Φ` does not change along the way of a fluid particle. Here `h` is a function with
`∇h = ∇p / ρ` (the enthalpy per mass of a barotropic fluid); for a constant density it is `p / ρ`.
If the flow is also irrotational, the quantity is the same everywhere.

## Physical assumptions
- Euler's equation (`SolvesEuler`, from `Postulates.lean` and the balance of momentum).
- The body force has a potential, the flow is steady, and the density is constant or the fluid is
  barotropic. The density is nowhere zero.

## Main definitions
- `potentialForce Φ`: the body force `-∇Φ` per mass
- `bernoulli v h Φ`: `½ |v|² + h + Φ`
- `IsIrrotational v`: `∂_j v_i = ∂_i v_j`

## Main results
- `SolvesEuler.materialDeriv_bernoulli`: the material derivative of `½ |v|² + h + Φ` is zero
- `SolvesEuler.bernoulli_streamline`: it is constant along streamlines
- `SolvesEuler.bernoulli_eq_of_irrotational`: it is constant everywhere if the flow is irrotational
- `SolvesEuler.materialDeriv_bernoulli_const_density` and the two other `_const_density` theorems:
  the same with `p / ρ` for a constant density

## Not covered
- Boundaries, shock waves and viscosity. The construction of `h` from an equation of state.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §5, §9
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Ideal

/-- The body force per mass `-∇Φ` of the potential `Φ`. -/
noncomputable def potentialForce (Φ : ScalarField) : VectorField :=
  fun x i => -partialDeriv i.succ Φ x

/-- Bernoulli's function `½ |v|² + h + Φ`. -/
noncomputable def bernoulli (v : VectorField) (h Φ : ScalarField) : ScalarField :=
  fun x => 1 / 2 * ∑ i, v x i ^ 2 + h x + Φ x

/-- A flow is **irrotational** if its velocity gradient is symmetric, that is, its curl is zero. -/
def IsIrrotational (v : VectorField) : Prop :=
  ∀ x, (gradient v x).IsSymm

variable {ρ p h Φ : ScalarField} {v : VectorField} {ρ₀ : ℝ}

theorem contDiff_bernoulli (hv : ContDiff ℝ 1 v) (hh : ContDiff ℝ 1 h) (hΦ : ContDiff ℝ 1 Φ) :
    ContDiff ℝ 1 (bernoulli v h Φ) :=
  ((contDiff_const.mul (ContDiff.sum fun i _ => (contDiff_pi.1 hv i).pow 2)).add hh).add hΦ

/-- `∂_κ (½ |v|² + h + Φ) = v_i ∂_κ v_i + ∂_κ h + ∂_κ Φ`. -/
theorem partialDeriv_bernoulli (hv : ContDiff ℝ 1 v) (hh : ContDiff ℝ 1 h) (hΦ : ContDiff ℝ 1 Φ)
    (κ : Fin 4) (x : Event) :
    partialDeriv κ (bernoulli v h Φ) x
      = ∑ i, v x i * partialDeriv κ (fun y => v y i) x + partialDeriv κ h x
        + partialDeriv κ Φ x := by
  have hvi : ∀ i, HasFDerivAt (fun y => v y i) (fderiv ℝ (fun y => v y i) x) x := fun i =>
    ((contDiff_pi.1 hv i).differentiable one_ne_zero x).hasFDerivAt
  have hB := (((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hvi i).pow 2).const_mul
      (1 / 2 : ℝ)).add (hh.differentiable one_ne_zero x).hasFDerivAt).add
    (hΦ.differentiable one_ne_zero x).hasFDerivAt
  unfold bernoulli partialDeriv
  erw [hB.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, smul_eq_mul, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

/-- **Bernoulli's theorem**, barotropic form: in a steady flow, `½ |v|² + h + Φ` has zero material
derivative. -/
theorem SolvesEuler.materialDeriv_bernoulli (he : SolvesEuler ρ v p (potentialForce Φ))
    (hρ : ∀ x, ρ x ≠ 0) (hh : ContDiff ℝ 1 h)
    (hhp : ∀ x (i : Fin 3), partialDeriv i.succ h x = partialDeriv i.succ p x / ρ x)
    (hΦ : ContDiff ℝ 1 Φ) (svt : IsSteady v) (sht : IsSteady h) (sΦt : IsSteady Φ) (x : Event) :
    materialDeriv v (bernoulli v h Φ) x = 0 := by
  have hvt : ∀ i, partialDeriv 0 (fun y => v y i) x = 0 := fun i =>
    IsSteady.partialDeriv_zero (f := fun y => v y i)
      (fun t t' z => congrFun (svt t t' z) i) x
  have heq : ∀ i : Fin 3, ∑ j, v x j * partialDeriv j.succ (fun y => v y i) x
      = -partialDeriv i.succ h x - partialDeriv i.succ Φ x := by
    intro i
    have := he.eq x i
    simp only [materialDeriv, hvt, zero_add, potentialForce] at this
    refine mul_left_cancel₀ (hρ x) ?_
    have hr := hρ x
    rw [this, hhp]
    field_simp
    ring
  simp only [materialDeriv, partialDeriv_bernoulli he.contDiff_velocity hh hΦ, hvt,
    sht.partialDeriv_zero, sΦt.partialDeriv_zero, mul_zero, Finset.sum_const_zero, add_zero,
    zero_add]
  simp only [Fin.sum_univ_three] at heq ⊢
  linear_combination v x 0 * heq 0 + v x 1 * heq 1 + v x 2 * heq 2

/-- **Bernoulli's theorem** along streamlines: `½ |v|² + h + Φ` has the same value at all points of
a curve `γ` in space with `γ' = v`. In a steady flow these curves are the paths of the fluid
particles. -/
theorem SolvesEuler.bernoulli_streamline (he : SolvesEuler ρ v p (potentialForce Φ))
    (hρ : ∀ x, ρ x ≠ 0) (hh : ContDiff ℝ 1 h)
    (hhp : ∀ x (i : Fin 3), partialDeriv i.succ h x = partialDeriv i.succ p x / ρ x)
    (hΦ : ContDiff ℝ 1 Φ) (svt : IsSteady v) (sht : IsSteady h) (sΦt : IsSteady Φ)
    {t : ℝ} {γ : ℝ → Fin 3 → ℝ} (hγ : ∀ s, HasDerivAt γ (v (event t (γ s))) s) (s₁ s₂ : ℝ) :
    bernoulli v h Φ (event t (γ s₁)) = bernoulli v h Φ (event t (γ s₂)) := by
  have hB := contDiff_bernoulli he.contDiff_velocity hh hΦ
  have hd : ∀ s, HasDerivAt (fun r => bernoulli v h Φ (event t (γ r))) 0 s := by
    intro s
    have h1 := hasDerivAt_along (f := bernoulli v h Φ) (τ := fun _ => t)
      (hB.differentiable one_ne_zero _) (hasDerivAt_const s t) (hγ s)
    have h2 := he.materialDeriv_bernoulli hρ hh hhp hΦ svt sht sΦt (event t (γ s))
    have h3 : partialDeriv 0 (bernoulli v h Φ) (event t (γ s)) = 0 :=
      IsSteady.partialDeriv_zero (fun a a' z => by
        simp only [bernoulli, svt a a' z, sht a a' z, sΦt a a' z]) _
    rw [materialDeriv, h3, zero_add] at h2
    rwa [zero_mul, zero_add, h2] at h1
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s₁ s₂

/-- **Bernoulli's theorem** for a steady irrotational flow: `½ |v|² + h + Φ` has the same value
everywhere. -/
theorem SolvesEuler.bernoulli_eq_of_irrotational (he : SolvesEuler ρ v p (potentialForce Φ))
    (hρ : ∀ x, ρ x ≠ 0) (hh : ContDiff ℝ 1 h)
    (hhp : ∀ x (i : Fin 3), partialDeriv i.succ h x = partialDeriv i.succ p x / ρ x)
    (hΦ : ContDiff ℝ 1 Φ) (svt : IsSteady v) (sht : IsSteady h) (sΦt : IsSteady Φ)
    (hirr : IsIrrotational v) (x y : Event) :
    bernoulli v h Φ x = bernoulli v h Φ y := by
  have hB := contDiff_bernoulli he.contDiff_velocity hh hΦ
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hB.differentiable one_ne_zero) (fun z => ?_) x y
  have hvt : ∀ i, partialDeriv 0 (fun y => v y i) z = 0 := fun i =>
    IsSteady.partialDeriv_zero (f := fun y => v y i)
      (fun t t' w => congrFun (svt t t' w) i) z
  have h0 : partialDeriv 0 (bernoulli v h Φ) z = 0 :=
    IsSteady.partialDeriv_zero (fun a a' w => by
      simp only [bernoulli, svt a a' w, sht a a' w, sΦt a a' w]) _
  have hi : ∀ i : Fin 3, partialDeriv i.succ (bernoulli v h Φ) z = 0 := by
    intro i
    have := he.eq z i
    simp only [materialDeriv, hvt, zero_add, potentialForce] at this
    have hsym : ∀ j : Fin 3, partialDeriv i.succ (fun y => v y j) z
        = partialDeriv j.succ (fun y => v y i) z := fun j => (hirr z).apply i j
    have hacc : ∑ j, v z j * partialDeriv j.succ (fun y => v y i) z
        = -partialDeriv i.succ h z - partialDeriv i.succ Φ z := by
      refine mul_left_cancel₀ (hρ z) ?_
      have hr := hρ z
      rw [this, hhp]
      field_simp
      ring
    rw [partialDeriv_bernoulli he.contDiff_velocity hh hΦ]
    simp only [hsym, hacc]
    ring
  have hall : ∀ κ : Fin 4, partialDeriv κ (bernoulli v h Φ) z = 0 := fun κ =>
    Fin.cases h0 hi κ
  refine ContinuousLinearMap.ext fun w => ?_
  rw [fderiv_apply_eq_sum]
  simp [hall]

/-- For a constant density, `p / ρ₀` is a function with `∇h = ∇p / ρ₀`. -/
theorem partialDeriv_div_const (hp : ContDiff ℝ 1 p) (κ : Fin 4) (x : Event) :
    partialDeriv κ (fun y => p y / ρ₀) x = partialDeriv κ p x / ρ₀ := by
  simp only [div_eq_inv_mul]
  exact partialDeriv_const_mul _ (hp.differentiable one_ne_zero x)

/-- **Bernoulli's theorem** for a constant density: `½ |v|² + p / ρ₀ + Φ` has zero material
derivative in a steady flow. -/
theorem SolvesEuler.materialDeriv_bernoulli_const_density
    (he : SolvesEuler (fun _ => ρ₀) v p (potentialForce Φ)) (hρ : ρ₀ ≠ 0) (hΦ : ContDiff ℝ 1 Φ)
    (svt : IsSteady v) (spt : IsSteady p) (sΦt : IsSteady Φ) (x : Event) :
    materialDeriv v (bernoulli v (fun y => p y / ρ₀) Φ) x = 0 :=
  he.materialDeriv_bernoulli (fun _ => hρ) (he.contDiff_pressure.div_const _)
    (fun y i => partialDeriv_div_const he.contDiff_pressure i.succ y) hΦ svt
    (fun t t' z => by simp only [spt t t' z]) sΦt x

/-- **Bernoulli's theorem** for a constant density: `½ |v|² + p / ρ₀ + Φ` is constant along
streamlines of a steady flow. -/
theorem SolvesEuler.bernoulli_streamline_const_density
    (he : SolvesEuler (fun _ => ρ₀) v p (potentialForce Φ)) (hρ : ρ₀ ≠ 0) (hΦ : ContDiff ℝ 1 Φ)
    (svt : IsSteady v) (spt : IsSteady p) (sΦt : IsSteady Φ)
    {t : ℝ} {γ : ℝ → Fin 3 → ℝ} (hγ : ∀ s, HasDerivAt γ (v (event t (γ s))) s) (s₁ s₂ : ℝ) :
    bernoulli v (fun y => p y / ρ₀) Φ (event t (γ s₁))
      = bernoulli v (fun y => p y / ρ₀) Φ (event t (γ s₂)) :=
  he.bernoulli_streamline (fun _ => hρ) (he.contDiff_pressure.div_const _)
    (fun y i => partialDeriv_div_const he.contDiff_pressure i.succ y) hΦ svt
    (fun t t' z => by simp only [spt t t' z]) sΦt hγ s₁ s₂

/-- **Bernoulli's theorem** for a constant density: `½ |v|² + p / ρ₀ + Φ` is the same everywhere in
a steady irrotational flow. -/
theorem SolvesEuler.bernoulli_eq_of_irrotational_const_density
    (he : SolvesEuler (fun _ => ρ₀) v p (potentialForce Φ)) (hρ : ρ₀ ≠ 0) (hΦ : ContDiff ℝ 1 Φ)
    (svt : IsSteady v) (spt : IsSteady p) (sΦt : IsSteady Φ) (hirr : IsIrrotational v)
    (x y : Event) :
    bernoulli v (fun y => p y / ρ₀) Φ x = bernoulli v (fun y => p y / ρ₀) Φ y :=
  he.bernoulli_eq_of_irrotational (fun _ => hρ) (he.contDiff_pressure.div_const _)
    (fun y i => partialDeriv_div_const he.contDiff_pressure i.succ y) hΦ svt
    (fun t t' z => by simp only [spt t t' z]) sΦt hirr x y

end PhysicsMath.FluidDynamics.Ideal
