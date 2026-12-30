module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Elasticity.Statics.Basic

/-!
# Waves that travel along a surface

A half space or a layer with its surface normal to `z = x₃`. The waves travel in the direction
`x = x₁` with the speed `c` and the wave number `k`, with profiles that depend on the depth:
`u = (U(z) cos θ, V(z) cos θ, W(z) sin θ)`, `θ = k (x - c t)`. The equations of motion become
ordinary differential equations for the profiles.

## Physical assumptions
- The equation of motion of linear elasticity, `IsSolutionAt` (`Statics/Basic.lean`).

## Main definitions
- `surfaceWave k c U V W`
- `SatisfiesProfileEquations ρ lam mu k c U V W z`

## Main results
- `isSolutionAt_surfaceWave`, `isSolutionAt_surfaceWave_iff`: the equations of motion at all
  events at the depth `z` are the equations
  of the profiles at `z`
- `stress_surfaceWave`: the traction on the planes `z = const`

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §24
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics PhysicsMath.Elasticity.Linear
  PhysicsMath.Elasticity.Statics
open Real

namespace PhysicsMath.Elasticity.SurfaceWaves

variable {g h U V W : ℝ → ℝ} {ρ lam mu k c : ℝ} {x : Event}

/-- The phase `k (x₁ - c t)` of a wave along the surface. -/
def phase (k c : ℝ) (x : Event) : ℝ := k * (x 1 - c * x 0)

/-- A product of a profile in the depth `x₃` and a function of the phase. -/
noncomputable def mode (k c : ℝ) (g h : ℝ → ℝ) (x : Event) : ℝ := g (x 3) * h (phase k c x)

/-- The wave `u = (U(z) cos θ, V(z) cos θ, W(z) sin θ)` with `θ = k (x - c t)` and `z = x₃`. -/
noncomputable def surfaceWave (k c : ℝ) (U V W : ℝ → ℝ) : VectorField :=
  fun x => ![mode k c U cos x, mode k c V cos x, mode k c W sin x]

private theorem hasFDerivAt_mode (hg : DifferentiableAt ℝ g (x 3))
    (hh : DifferentiableAt ℝ h (phase k c x)) :
    HasFDerivAt (mode k c g h)
      (g (x 3) • (deriv h (phase k c x) • (k • (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 4 => ℝ) 1 - c • ContinuousLinearMap.proj 0)))
        + h (phase k c x) • (deriv g (x 3) • ContinuousLinearMap.proj 3)) x := by
  have h1 : HasFDerivAt (fun y : Event => g (y 3))
      (deriv g (x 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) x :=
    hg.hasDerivAt.comp_hasFDerivAt (f := fun y : Event => y 3) x (hasFDerivAt_apply 3 x)
  have h2 : HasFDerivAt (phase k c) (k • (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 => ℝ) 1 - c • ContinuousLinearMap.proj 0)) x :=
    ((hasFDerivAt_apply 1 x).sub ((hasFDerivAt_apply 0 x).const_mul c)).const_mul k
  have h3 := hh.hasDerivAt.comp_hasFDerivAt x h2
  exact h1.mul h3

/-- The derivatives of a mode: `-kc`, `k`, `0` for the phase and `∂_3` for the profile. -/
theorem partialDeriv_mode (hg : DifferentiableAt ℝ g (x 3))
    (hh : DifferentiableAt ℝ h (phase k c x)) (α : Fin 4) :
    partialDeriv α (mode k c g h) x
      = (![-(k * c), k, 0, 0] : Fin 4 → ℝ) α * mode k c g (deriv h) x
        + (![0, 0, 0, 1] : Fin 4 → ℝ) α * mode k c (deriv g) h x := by
  rw [partialDeriv, (hasFDerivAt_mode hg hh).fderiv]
  fin_cases α <;> simp [mode] <;> ring

theorem contDiff_mode (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 2 (mode k c g h) := by
  unfold mode phase
  fun_prop

/-- The second derivatives of a mode. -/
theorem partialDeriv_partialDeriv_mode (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (α β : Fin 4) (x : Event) :
    partialDeriv α (partialDeriv β (mode k c g h)) x
      = (![-(k * c), k, 0, 0] : Fin 4 → ℝ) β
          * ((![-(k * c), k, 0, 0] : Fin 4 → ℝ) α * mode k c g (deriv (deriv h)) x
            + (![0, 0, 0, 1] : Fin 4 → ℝ) α * mode k c (deriv g) (deriv h) x)
        + (![0, 0, 0, 1] : Fin 4 → ℝ) β
          * ((![-(k * c), k, 0, 0] : Fin 4 → ℝ) α * mode k c (deriv g) (deriv h) x
            + (![0, 0, 0, 1] : Fin 4 → ℝ) α * mode k c (deriv (deriv g)) h x) := by
  have hg1 : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hh1 : Differentiable ℝ h := hh.differentiable two_ne_zero
  have hg2 : Differentiable ℝ (deriv g) := (hg.deriv' (n := 1)).differentiable one_ne_zero
  have hh2 : Differentiable ℝ (deriv h) := (hh.deriv' (n := 1)).differentiable one_ne_zero
  have hfun : partialDeriv β (mode k c g h) = fun y =>
      (![-(k * c), k, 0, 0] : Fin 4 → ℝ) β * mode k c g (deriv h) y
        + (![0, 0, 0, 1] : Fin 4 → ℝ) β * mode k c (deriv g) h y :=
    funext fun y => partialDeriv_mode (hg1 _) (hh1 _) β
  have h1 := (hasFDerivAt_mode (k := k) (c := c) (x := x) (hg1 _) (hh2 _)).differentiableAt
  have h2 := (hasFDerivAt_mode (k := k) (c := c) (x := x) (hg2 _) (hh1 _)).differentiableAt
  rw [hfun, partialDeriv_add (h1.const_mul _) (h2.const_mul _), partialDeriv_const_mul _ h1,
    partialDeriv_const_mul _ h2, partialDeriv_mode (hg1 _) (hh2 _),
    partialDeriv_mode (hg2 _) (hh1 _)]

theorem contDiff_surfaceWave (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 2 W) :
    ContDiff ℝ 2 (surfaceWave k c U V W) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_mode hU contDiff_cos
  · exact contDiff_mode hV contDiff_cos
  · exact contDiff_mode hW contDiff_sin

private theorem deriv_deriv_cos : deriv (deriv cos) = fun t => -cos t := by
  rw [Real.deriv_cos', deriv.fun_neg', Real.deriv_sin]

private theorem deriv_deriv_sin : deriv (deriv sin) = fun t => -sin t := by
  rw [Real.deriv_sin, Real.deriv_cos']

/-- The divergence of a surface wave is `(W' - k U) sin θ`. -/
theorem spatialDiv_surfaceWave (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (hW : Differentiable ℝ W) :
    spatialDiv (surfaceWave k c U V W) = mode k c (fun z => deriv W z - k * U z) sin := by
  funext x
  have h1 : (fun y => surfaceWave k c U V W y 0) = mode k c U cos := rfl
  have h2 : (fun y => surfaceWave k c U V W y 1) = mode k c V cos := rfl
  have h3 : (fun y => surfaceWave k c U V W y 2) = mode k c W sin := rfl
  simp only [spatialDiv, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, h1, h2, h3]
  rw [partialDeriv_mode (hU _) (differentiable_cos _),
    partialDeriv_mode (hV _) (differentiable_cos _),
    partialDeriv_mode (hW _) (differentiable_sin _)]
  simp [mode, Real.deriv_cos', Real.deriv_sin]
  ring

/-- The equations of motion for the profiles of a surface wave at the depth `z`. -/
structure SatisfiesProfileEquations (ρ lam mu k c : ℝ) (U V W : ℝ → ℝ) (z : ℝ) : Prop where
  /-- The component along the direction of travel. -/
  along : -(ρ * (k * c) ^ 2 * U z)
    = (lam + mu) * k * (deriv W z - k * U z) + mu * (deriv (deriv U) z - k ^ 2 * U z)
  /-- The component along the surface, across the direction of travel. -/
  across : -(ρ * (k * c) ^ 2 * V z) = mu * (deriv (deriv V) z - k ^ 2 * V z)
  /-- The component normal to the surface. -/
  normal : -(ρ * (k * c) ^ 2 * W z)
    = (lam + mu) * (deriv (deriv W) z - k * deriv U z)
      + mu * (deriv (deriv W) z - k ^ 2 * W z)

/-- The two sides of the equations of motion of a surface wave. -/
private theorem sides_surfaceWave (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hW : ContDiff ℝ 2 W) (x : Event) (i : Fin 3) :
    ρ * partialDeriv 0 (partialDeriv 0 fun y => surfaceWave k c U V W y i) x
        = (![-(ρ * (k * c) ^ 2 * U (x 3)) * cos (phase k c x),
            -(ρ * (k * c) ^ 2 * V (x 3)) * cos (phase k c x),
            -(ρ * (k * c) ^ 2 * W (x 3)) * sin (phase k c x)] : Fin 3 → ℝ) i ∧
      (lam + mu) * partialDeriv i.succ (spatialDiv (surfaceWave k c U V W)) x
          + mu * spatialLaplacian (fun y => surfaceWave k c U V W y i) x
        = (![((lam + mu) * k * (deriv W (x 3) - k * U (x 3))
              + mu * (deriv (deriv U) (x 3) - k ^ 2 * U (x 3))) * cos (phase k c x),
            (mu * (deriv (deriv V) (x 3) - k ^ 2 * V (x 3))) * cos (phase k c x),
            ((lam + mu) * (deriv (deriv W) (x 3) - k * deriv U (x 3))
              + mu * (deriv (deriv W) (x 3) - k ^ 2 * W (x 3))) * sin (phase k c x)] :
            Fin 3 → ℝ) i := by
  have hU1 : Differentiable ℝ U := hU.differentiable two_ne_zero
  have hV1 : Differentiable ℝ V := hV.differentiable two_ne_zero
  have hW1 : Differentiable ℝ W := hW.differentiable two_ne_zero
  have hU2 : Differentiable ℝ (deriv U) := (hU.deriv' (n := 1)).differentiable one_ne_zero
  have hW2 : Differentiable ℝ (deriv W) := (hW.deriv' (n := 1)).differentiable one_ne_zero
  have hD : Differentiable ℝ (fun z => deriv W z - k * U z) := hW2.sub (hU1.const_mul k)
  have hDd : deriv (fun z => deriv W z - k * U z) (x 3)
      = deriv (deriv W) (x 3) - k * deriv U (x 3) := by
    rw [deriv_fun_sub (hW2 _) ((hU1.const_mul k) _), deriv_const_mul _ (hU1 _)]
  have h1 : (fun y => surfaceWave k c U V W y 0) = mode k c U cos := rfl
  have h2 : (fun y => surfaceWave k c U V W y 1) = mode k c V cos := rfl
  have h3 : (fun y => surfaceWave k c U V W y 2) = mode k c W sin := rfl
  have hgd : ∀ α : Fin 4, partialDeriv α (spatialDiv (surfaceWave k c U V W)) x
      = (![-(k * c), k, 0, 0] : Fin 4 → ℝ) α
          * ((deriv W (x 3) - k * U (x 3)) * cos (phase k c x))
        + (![0, 0, 0, 1] : Fin 4 → ℝ) α
          * ((deriv (deriv W) (x 3) - k * deriv U (x 3)) * sin (phase k c x)) := by
    intro α
    rw [spatialDiv_surfaceWave hU1 hV1 hW1,
      partialDeriv_mode (hD _) (differentiable_sin _)]
    simp only [mode, Real.deriv_sin, hDd]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h1, h2, h3, spatialLaplacian,
      Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, hgd,
      partialDeriv_partialDeriv_mode hU contDiff_cos,
      partialDeriv_partialDeriv_mode hV contDiff_cos,
      partialDeriv_partialDeriv_mode hW contDiff_sin, deriv_deriv_cos, deriv_deriv_sin] <;>
    simp [mode] <;> constructor <;> ring

/-- A surface wave whose profiles satisfy their equations at the depth of the event `x` satisfies
the equations of motion at `x`. -/
theorem isSolutionAt_surfaceWave (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hW : ContDiff ℝ 2 W) (h : SatisfiesProfileEquations ρ lam mu k c U V W (x 3)) :
    IsSolutionAt ρ lam mu (surfaceWave k c U V W) x := by
  refine ⟨(contDiff_surfaceWave hU hV hW).contDiffAt, fun i => ?_⟩
  rw [(sides_surfaceWave (ρ := ρ) (lam := lam) (mu := mu) hU hV hW x i).1,
    (sides_surfaceWave (ρ := ρ) (lam := lam) (mu := mu) hU hV hW x i).2]
  fin_cases i
  · simp [h.along]
  · simp [h.across]
  · simp [h.normal]

/-- A surface wave with `k ≠ 0` satisfies the equations of motion at all events at the depth `z`
iff its profiles satisfy their equations at `z`. -/
theorem isSolutionAt_surfaceWave_iff (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hW : ContDiff ℝ 2 W) (hk : k ≠ 0) (z : ℝ) :
    (∀ x : Event, x 3 = z → IsSolutionAt ρ lam mu (surfaceWave k c U V W) x) ↔
      SatisfiesProfileEquations ρ lam mu k c U V W z := by
  refine ⟨fun h => ?_, fun h x hx => isSolutionAt_surfaceWave hU hV hW (hx ▸ h)⟩
  -- the events with the phases `0` and `π/2`
  have hx : ∀ θ : ℝ, ∃ x : Event, x 3 = z ∧ phase k c x = θ := fun θ =>
    ⟨![0, θ / k, 0, z], rfl, by simp [phase]; field_simp⟩
  obtain ⟨x0, hx0, hθ0⟩ := hx 0
  obtain ⟨x1, hx1, hθ1⟩ := hx (π / 2)
  have e : ∀ x : Event, x 3 = z → ∀ i : Fin 3, _ := fun x hx i =>
    ((sides_surfaceWave (ρ := ρ) (lam := lam) (mu := mu) (k := k) (c := c) hU hV hW x
        i).1.symm.trans (((h x hx).eq i).trans
      (sides_surfaceWave (ρ := ρ) (lam := lam) (mu := mu) hU hV hW x i).2))
  have ha := e x0 hx0 0
  have hb := e x0 hx0 1
  have hc := e x1 hx1 2
  simp only [Matrix.cons_val, hx0, hθ0, hx1, hθ1, cos_zero, sin_pi_div_two, mul_one] at ha hb hc
  exact ⟨ha, hb, hc⟩

/-- The traction `σ_i3` of a surface wave on the planes `z = const`. -/
theorem stress_surfaceWave (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (hW : Differentiable ℝ W) (x : Event) (i : Fin 3) :
    stress lam mu (surfaceWave k c U V W) x i 2
      = (![mu * (deriv U (x 3) + k * W (x 3)) * cos (phase k c x),
          mu * deriv V (x 3) * cos (phase k c x),
          (lam * (deriv W (x 3) - k * U (x 3)) + 2 * mu * deriv W (x 3))
            * sin (phase k c x)] : Fin 3 → ℝ) i := by
  have h1 : (fun y => surfaceWave k c U V W y 0) = mode k c U cos := rfl
  have h2 : (fun y => surfaceWave k c U V W y 1) = mode k c V cos := rfl
  have h3 : (fun y => surfaceWave k c U V W y 2) = mode k c W sin := rfl
  have htr : (gradient (surfaceWave k c U V W) x).trace
      = (deriv W (x 3) - k * U (x 3)) * sin (phase k c x) := by
    rw [trace_gradient, spatialDiv_surfaceWave hU hV hW]
    rfl
  simp only [stress, isotropicStress, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul, htr]
  simp only [gradient, Matrix.of_apply, show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h1, h2, h3, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl,
      partialDeriv_mode (hU _) (differentiable_cos _),
      partialDeriv_mode (hV _) (differentiable_cos _),
      partialDeriv_mode (hW _) (differentiable_sin _)] <;>
    simp [mode, Matrix.one_apply, Real.deriv_cos', Real.deriv_sin] <;> ring

end PhysicsMath.Elasticity.SurfaceWaves
