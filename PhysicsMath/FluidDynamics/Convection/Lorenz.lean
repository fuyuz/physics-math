module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.ClassicalMechanics.Chaos.Lorenz
public import PhysicsMath.ContinuumMechanics.Foundations.Basic

/-!
# Where the equations of Lorenz come from

Rolls between free walls with the three amplitudes `A`, `B`, `C`:
`u = (−Aπ sin kx₁ cos πx₃, 0, Ak cos kx₁ sin πx₃)`,
`θ = B cos kx₁ sin πx₃ − C sin 2πx₃`.
With `a² = k² + π²` the equations of motion of Boussinesq hold **exactly**, with a suitable
pressure, iff `A' = Pr (Ra k B/a² − a² A)`. The equation of heat holds **up to the single term**
`−πkAC cos kx₁ sin 3πx₃` iff `B' = kA − a²B − πkAC` and `C' = πkAB/2 − 4π²C`. In the variables
`A = (√2 a²/(πk)) X`, `B = (√2/(πr)) Y`, `C = Z/(πr)` and the time `a²t` these are the equations
of Lorenz with `r = Ra k²/a⁶`, `b = 4π²/a²` and `σ = Pr`.

The neglected term is why this is a model near the onset of convection only: it does not vanish
when `A C ≠ 0`. For the rolls with `k² = π²/2`, which set in first, `r < 1` is `Ra < 27π⁴/4`, the
threshold below which `Stability.lean` shows exactly that every motion dies out.

## Physical assumptions
The equations of Boussinesq in the form of `Boussinesq.lean`; the ansatz of three modes is an
approximation.

## Main definitions
- `rollVelocity`, `rollTemperature`, `rollPressure`, `heatResidual`

## Main results
- `roll_momentum_iff`, `roll_heat_iff`
- `roll_of_isLorenzSolution`

## References
- B. Saltzman, *Finite Amplitude Free Convection as an Initial Value Problem—I*, J. Atmos. Sci.
  **19**, 329 (1962)
- E. N. Lorenz, *Deterministic nonperiodic flow*, J. Atmos. Sci. **20**, 130 (1963)
-/

@[expose] public section

open Set Real Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.ClassicalMechanics.Chaos
open scoped Topology

namespace PhysicsMath.FluidDynamics.Convection

/-- The velocity of the rolls. -/
noncomputable def rollVelocity (k : ℝ) (A : ℝ → ℝ) : VectorField := fun x =>
  ![-(A (x 0) * π) * sin (k * x 1) * cos (π * x 3), 0,
    A (x 0) * k * cos (k * x 1) * sin (π * x 3)]

/-- The temperature of the rolls, without the profile of conduction. -/
noncomputable def rollTemperature (k : ℝ) (B C : ℝ → ℝ) : ScalarField := fun x =>
  B (x 0) * cos (k * x 1) * sin (π * x 3) - C (x 0) * sin (2 * π * x 3)

/-- The pressure of the rolls. -/
noncomputable def rollPressure (Pr Ra k : ℝ) (A B C : ℝ → ℝ) : ScalarField := fun x =>
  -(π * Ra / (k ^ 2 + π ^ 2)) * B (x 0) * cos (k * x 1) * cos (π * x 3)
    + Ra * C (x 0) * cos (2 * π * x 3) / (2 * π)
    - A (x 0) ^ 2 / (2 * Pr) * (π ^ 2 * sin (k * x 1) ^ 2 + k ^ 2 * sin (π * x 3) ^ 2)

/-- The left side minus the right side of the equation of heat. -/
noncomputable def heatResidual (u : VectorField) (θ : ScalarField) (x : Event) : ℝ :=
  materialDeriv u θ x - u x 2 - spatialLaplacian θ x

/-- A sum of two separated fields `A(t) g(x₁) h(x₃) + D(t) p(x₁) q(x₃)`. -/
private def twoModes (A g h D p q : ℝ → ℝ) : ScalarField := fun x =>
  A (x 0) * g (x 1) * h (x 3) + D (x 0) * p (x 1) * q (x 3)

private theorem partialDeriv_twoModes {A g h D p q g' h' p' q' : ℝ → ℝ} {A' D' : ℝ} {x : Event}
    (hA : HasDerivAt A A' (x 0)) (hD : HasDerivAt D D' (x 0))
    (hg : ∀ y, HasDerivAt g (g' y) y) (hh : ∀ y, HasDerivAt h (h' y) y)
    (hp : ∀ y, HasDerivAt p (p' y) y) (hq : ∀ y, HasDerivAt q (q' y) y) (κ : Fin 4) :
    partialDeriv κ (twoModes A g h D p q) x
      = (if κ = 0 then A' * g (x 1) * h (x 3) + D' * p (x 1) * q (x 3) else 0)
        + (if κ = 1 then A (x 0) * g' (x 1) * h (x 3) + D (x 0) * p' (x 1) * q (x 3) else 0)
        + (if κ = 3 then A (x 0) * g (x 1) * h' (x 3) + D (x 0) * p (x 1) * q' (x 3) else 0) := by
  have c : ∀ {f : ℝ → ℝ} {f' : ℝ} (i : Fin 4), HasDerivAt f f' (x i) →
      HasFDerivAt (fun y : Event => f (y i)) (f' • ContinuousLinearMap.proj (R := ℝ) i) x :=
    fun i hf => hf.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) i x)
  have H : HasFDerivAt (twoModes A g h D p q) _ x :=
    (((c 0 hA).mul (c 1 (hg _))).mul (c 3 (hh _))).add
      (((c 0 hD).mul (c 1 (hp _))).mul (c 3 (hq _)))
  unfold partialDeriv
  rw [H.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.mul_apply]
  fin_cases κ <;> simp <;> ring

/-- The Laplacian of a sum of two separated fields. -/
private theorem laplacian_twoModes {A g h D p q g' h' p' q' g'' h'' p'' q'' A' D' : ℝ → ℝ}
    {J : Set ℝ} (hJ : IsOpen J) (hA : ∀ t ∈ J, HasDerivAt A (A' t) t)
    (hD : ∀ t ∈ J, HasDerivAt D (D' t) t)
    (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : ∀ y, HasDerivAt g' (g'' y) y)
    (hh : ∀ y, HasDerivAt h (h' y) y) (hh' : ∀ y, HasDerivAt h' (h'' y) y)
    (hp : ∀ y, HasDerivAt p (p' y) y) (hp' : ∀ y, HasDerivAt p' (p'' y) y)
    (hq : ∀ y, HasDerivAt q (q' y) y) (hq' : ∀ y, HasDerivAt q' (q'' y) y) {x : Event}
    (hx : x 0 ∈ J) :
    spatialLaplacian (twoModes A g h D p q) x
      = A (x 0) * (g'' (x 1) * h (x 3) + g (x 1) * h'' (x 3))
        + D (x 0) * (p'' (x 1) * q (x 3) + p (x 1) * q'' (x 3)) := by
  have near : ∀ᶠ y : Event in 𝓝 x, y 0 ∈ J :=
    (continuous_apply (0 : Fin 4)).continuousAt.preimage_mem_nhds (hJ.mem_nhds hx)
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n21 : (2 : Fin 4) ≠ 1 := by decide
  have n23 : (2 : Fin 4) ≠ 3 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have d1 : partialDeriv 1 (twoModes A g h D p q) =ᶠ[𝓝 x] twoModes A g' h D p' q :=
    near.mono fun y hy => by
      rw [partialDeriv_twoModes (hA _ hy) (hD _ hy) hg hh hp hq]
      simp only [n10, n13, ite_true, ite_false, zero_add, add_zero, twoModes]
  have d2 : partialDeriv 2 (twoModes A g h D p q) =ᶠ[𝓝 x] fun _ => 0 :=
    near.mono fun y hy => by
      rw [partialDeriv_twoModes (hA _ hy) (hD _ hy) hg hh hp hq]
      simp only [n20, n21, n23, ite_false, add_zero]
  have d3 : partialDeriv 3 (twoModes A g h D p q) =ᶠ[𝓝 x] twoModes A g h' D p q' :=
    near.mono fun y hy => by
      rw [partialDeriv_twoModes (hA _ hy) (hD _ hy) hg hh hp hq]
      simp only [n30, n31, ite_true, ite_false, zero_add, twoModes]
  have congr : ∀ {f g : ScalarField} (κ : Fin 4), f =ᶠ[𝓝 x] g
      → partialDeriv κ f x = partialDeriv κ g x := fun κ e => by
    unfold partialDeriv
    rw [e.fderiv_eq]
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  rw [spatialLaplacian, Fin.sum_univ_three, e0, e1, e2, congr 1 d1, congr 2 d2, congr 3 d3,
    partialDeriv_const, partialDeriv_twoModes (hA _ hx) (hD _ hx) hg' hh hp' hq,
    partialDeriv_twoModes (hA _ hx) (hD _ hx) hg hh' hp hq']
  simp only [n10, n13, n30, n31, ite_true, ite_false, zero_add, add_zero]
  ring

private theorem hasDerivAt_sin_mul (k y : ℝ) :
    HasDerivAt (fun y => sin (k * y)) (k * cos (k * y)) y := by
  simpa [mul_comm] using ((hasDerivAt_id' y).const_mul k).sin

private theorem hasDerivAt_cos_mul (k y : ℝ) :
    HasDerivAt (fun y => cos (k * y)) (-k * sin (k * y)) y := by
  simpa [mul_comm] using ((hasDerivAt_id' y).const_mul k).cos

/-- The components of the velocity and the temperature as separated fields. -/
private theorem roll_modes (k : ℝ) (A B C : ℝ → ℝ) :
    (fun y => rollVelocity k A y 0) = twoModes (fun t => -(A t * π)) (fun y => sin (k * y))
        (fun z => cos (π * z)) 0 0 0
      ∧ (fun y => rollVelocity k A y 1) = (fun _ => 0)
      ∧ (fun y => rollVelocity k A y 2) = twoModes (fun t => A t * k) (fun y => cos (k * y))
        (fun z => sin (π * z)) 0 0 0
      ∧ rollTemperature k B C = twoModes B (fun y => cos (k * y)) (fun z => sin (π * z))
        (fun t => -C t) (fun _ => 1) (fun z => sin (2 * π * z)) := by
  refine ⟨funext fun y => ?_, rfl, funext fun y => ?_, funext fun y => ?_⟩
  · simp [rollVelocity, twoModes]
  · simp [rollVelocity, twoModes]
  · simp only [rollTemperature, twoModes]
    ring

/-- The acceleration of the fluid in the rolls. -/
private theorem materialDeriv_rollVelocity {k : ℝ} {A A' : ℝ → ℝ} {J : Set ℝ}
    (hA : ∀ t ∈ J, HasDerivAt A (A' t) t) {x : Event} (hx : x 0 ∈ J) :
    materialDeriv (rollVelocity k A) (fun y => rollVelocity k A y 0) x
        = -(A' (x 0) * π) * sin (k * x 1) * cos (π * x 3)
          + A (x 0) ^ 2 * π ^ 2 * k * sin (k * x 1) * cos (k * x 1)
      ∧ materialDeriv (rollVelocity k A) (fun y => rollVelocity k A y 2) x
        = A' (x 0) * k * cos (k * x 1) * sin (π * x 3)
          + A (x 0) ^ 2 * k ^ 2 * π * sin (π * x 3) * cos (π * x 3) := by
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n03 : (0 : Fin 4) ≠ 3 := by decide
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  obtain ⟨m0, -, m2, -⟩ := roll_modes k A 0 0
  have zero : ∀ y : ℝ, HasDerivAt (0 : ℝ → ℝ) ((0 : ℝ → ℝ) y) y := fun y => hasDerivAt_const y 0
  have z0 : HasDerivAt (0 : ℝ → ℝ) ((0 : ℝ → ℝ) (x 0)) (x 0) := zero _
  have d0 := fun κ => partialDeriv_twoModes (x := x) ((hA _ hx).mul_const π).neg z0
    (hasDerivAt_sin_mul k) (hasDerivAt_cos_mul π) zero zero κ (p := 0) (q := 0)
  have d2 := fun κ => partialDeriv_twoModes (x := x) ((hA _ hx).mul_const k) z0
    (hasDerivAt_cos_mul k) (hasDerivAt_sin_mul π) zero zero κ (p := 0) (q := 0)
  have e : (fun t => -(A t * π)) = -fun y => A y * π := rfl
  have u0 : rollVelocity k A x 0 = -(A (x 0) * π) * sin (k * x 1) * cos (π * x 3) := rfl
  have u1 : rollVelocity k A x 1 = 0 := rfl
  have u2 : rollVelocity k A x 2 = A (x 0) * k * cos (k * x 1) * sin (π * x 3) := rfl
  have pyth := sin_sq_add_cos_sq (k * x 1)
  have pythz := sin_sq_add_cos_sq (π * x 3)
  refine ⟨?_, ?_⟩
  · simp only [materialDeriv, Fin.sum_univ_three, e0, e1, e2, m0, e, u0, u1, u2, d0, n01, n03, n10,
      n13, n30, n31, ite_true, ite_false, zero_add, add_zero, Pi.zero_apply, zero_mul, Pi.neg_apply]
    linear_combination (A (x 0) ^ 2 * π ^ 2 * k * sin (k * x 1) * cos (k * x 1)) * pythz
  · simp only [materialDeriv, Fin.sum_univ_three, e0, e1, e2, m2, u0, u1, u2, d2, n01, n03, n10,
      n13, n30, n31, ite_true, ite_false, zero_add, add_zero, Pi.zero_apply, zero_mul]
    linear_combination (A (x 0) ^ 2 * π * k ^ 2 * sin (π * x 3) * cos (π * x 3)) * pyth


/-- The Laplacian of the velocity of the rolls. -/
private theorem laplacian_rollVelocity {k : ℝ} {A A' : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hA : ∀ t ∈ J, HasDerivAt A (A' t) t) {x : Event} (hx : x 0 ∈ J) :
    spatialLaplacian (fun y => rollVelocity k A y 0) x
        = (k ^ 2 + π ^ 2) * (A (x 0) * π) * sin (k * x 1) * cos (π * x 3)
      ∧ spatialLaplacian (fun y => rollVelocity k A y 2) x
        = -(k ^ 2 + π ^ 2) * (A (x 0) * k) * cos (k * x 1) * sin (π * x 3) := by
  obtain ⟨m0, -, m2, -⟩ := roll_modes k A 0 0
  have hs := hasDerivAt_sin_mul k
  have hc := hasDerivAt_cos_mul k
  have hsz := hasDerivAt_sin_mul π
  have hcz := hasDerivAt_cos_mul π
  have zero : ∀ y : ℝ, HasDerivAt (0 : ℝ → ℝ) ((0 : ℝ → ℝ) y) y := fun y => hasDerivAt_const y 0
  have z0 : ∀ t ∈ J, HasDerivAt (0 : ℝ → ℝ) ((0 : ℝ → ℝ) t) t := fun t _ => zero t
  have hA0 : ∀ t ∈ J, HasDerivAt (fun t => -(A t * π)) (-(A' t * π)) t :=
    fun t ht => ((hA t ht).mul_const π).neg
  have hA2 : ∀ t ∈ J, HasDerivAt (fun t => A t * k) (A' t * k) t :=
    fun t ht => (hA t ht).mul_const k
  refine ⟨?_, ?_⟩
  · rw [m0, laplacian_twoModes hJ (p := 0) (q := 0) (p' := 0) (q' := 0) (p'' := 0) (q'' := 0)
      hA0 z0 hs (fun y => (hc y).const_mul k) hcz (fun z => (hsz z).const_mul (-π)) zero zero
      zero zero hx]
    simp only [Pi.zero_apply]
    ring
  · rw [m2, laplacian_twoModes hJ (p := 0) (q := 0) (p' := 0) (q' := 0) (p'' := 0) (q'' := 0)
      hA2 z0 hc (fun y => (hs y).const_mul (-k)) hsz (fun z => (hcz z).const_mul π) zero zero
      zero zero hx]
    simp only [Pi.zero_apply]
    ring

/-- The gradient of the pressure of the rolls. -/
private theorem partialDeriv_rollPressure {Pr Ra k : ℝ} {A B C A' B' C' : ℝ → ℝ} {J : Set ℝ}
    (hA : ∀ t ∈ J, HasDerivAt A (A' t) t) (hB : ∀ t ∈ J, HasDerivAt B (B' t) t)
    (hC : ∀ t ∈ J, HasDerivAt C (C' t) t) {x : Event} (hx : x 0 ∈ J) :
    partialDeriv 1 (rollPressure Pr Ra k A B C) x
        = π * Ra / (k ^ 2 + π ^ 2) * B (x 0) * k * sin (k * x 1) * cos (π * x 3)
          - A (x 0) ^ 2 / Pr * π ^ 2 * k * sin (k * x 1) * cos (k * x 1)
      ∧ partialDeriv 2 (rollPressure Pr Ra k A B C) x = 0
      ∧ partialDeriv 3 (rollPressure Pr Ra k A B C) x
        = π * Ra / (k ^ 2 + π ^ 2) * B (x 0) * π * cos (k * x 1) * sin (π * x 3)
          - Ra * C (x 0) * sin (2 * π * x 3)
          - A (x 0) ^ 2 / Pr * k ^ 2 * π * sin (π * x 3) * cos (π * x 3) := by
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n21 : (2 : Fin 4) ≠ 1 := by decide
  have n23 : (2 : Fin 4) ≠ 3 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have hs := hasDerivAt_sin_mul k
  have hc := hasDerivAt_cos_mul k
  have hsz := hasDerivAt_sin_mul π
  have hcz := hasDerivAt_cos_mul π
  have pc : ∀ {f : ℝ → ℝ} {f' : ℝ} (i : Fin 4), HasDerivAt f f' (x i) →
      HasFDerivAt (fun y : Event => f (y i)) (f' • ContinuousLinearMap.proj (R := ℝ) i) x :=
    fun i hf => hf.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) i x)
  have H : HasFDerivAt (rollPressure Pr Ra k A B C) _ x :=
    (((((pc 0 ((hB _ hx).const_mul (-(π * Ra / (k ^ 2 + π ^ 2))))).mul (pc 1 (hc _))).mul
      (pc 3 (hcz _))).add ((((pc 0 ((hC _ hx).const_mul Ra)).mul
        (pc 3 (hasDerivAt_cos_mul (2 * π) _))).mul_const (2 * π)⁻¹))).sub
      ((pc 0 (((hA _ hx).pow 2).div_const (2 * Pr))).mul
        (((pc 1 ((hs _).pow 2)).const_mul (π ^ 2)).add
          ((pc 3 ((hsz _).pow 2)).const_mul (k ^ 2)))))
  unfold partialDeriv
  rw [H.fderiv]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne n10.symm, Pi.single_eq_of_ne n13.symm, Pi.single_eq_of_ne n20.symm,
    Pi.single_eq_of_ne n21.symm, Pi.single_eq_of_ne n23.symm, Pi.single_eq_of_ne n30.symm,
    Pi.single_eq_of_ne n31.symm]
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    ring
  · ring
  · have := pi_pos.ne'
    have s2 : sin (2 * π * x 3) = 2 * sin (π * x 3) * cos (π * x 3) := by
      rw [mul_assoc, sin_two_mul]
    rw [s2]
    push_cast
    field_simp
    ring

/-- The residual of the equation of heat for the rolls. -/
private theorem heatResidual_roll {k : ℝ} {A B C B' C' : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hB : ∀ t ∈ J, HasDerivAt B (B' t) t)
    (hC : ∀ t ∈ J, HasDerivAt C (C' t) t) {x : Event} (hx : x 0 ∈ J) :
    heatResidual (rollVelocity k A) (rollTemperature k B C) x
      = cos (k * x 1) * sin (π * x 3)
          * (B' (x 0) + π * k * A (x 0) * C (x 0) - k * A (x 0) + (k ^ 2 + π ^ 2) * B (x 0))
        + sin (2 * π * x 3)
          * (-C' (x 0) + π * k * A (x 0) * B (x 0) / 2 - 4 * π ^ 2 * C (x 0))
        - π * k * A (x 0) * C (x 0) * cos (k * x 1) * sin (3 * π * x 3) := by
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n03 : (0 : Fin 4) ≠ 3 := by decide
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  obtain ⟨-, -, -, mθ⟩ := roll_modes k A B C
  have hs := hasDerivAt_sin_mul k
  have hc := hasDerivAt_cos_mul k
  have hsz := hasDerivAt_sin_mul π
  have hcz := hasDerivAt_cos_mul π
  have h2z := hasDerivAt_sin_mul (2 * π)
  have zero : ∀ y : ℝ, HasDerivAt (0 : ℝ → ℝ) ((0 : ℝ → ℝ) y) y := fun y => hasDerivAt_const y 0
  have one : ∀ y : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((0 : ℝ → ℝ) y) y :=
    fun y => hasDerivAt_const y 1
  have hC0 : ∀ t ∈ J, HasDerivAt (fun t => -C t) (-C' t) t := fun t ht => (hC t ht).neg
  have dθ := fun κ => partialDeriv_twoModes (hB _ hx) (hC0 _ hx) hc hsz one h2z κ
    (p := fun _ => 1) (q := fun z => sin (2 * π * z))
  have u0 : rollVelocity k A x 0 = -(A (x 0) * π) * sin (k * x 1) * cos (π * x 3) := rfl
  have u1 : rollVelocity k A x 1 = 0 := rfl
  have u2 : rollVelocity k A x 2 = A (x 0) * k * cos (k * x 1) * sin (π * x 3) := rfl
  have pyth := sin_sq_add_cos_sq (k * x 1)
  have s2 : sin (2 * π * x 3) = 2 * sin (π * x 3) * cos (π * x 3) := by rw [mul_assoc, sin_two_mul]
  have c2 : cos (2 * π * x 3) = cos (π * x 3) ^ 2 - sin (π * x 3) ^ 2 := by
    rw [mul_assoc, cos_two_mul']
  have s3 : sin (3 * π * x 3) = sin (π * x 3) * (cos (π * x 3) ^ 2 - sin (π * x 3) ^ 2)
        + cos (π * x 3) * (2 * sin (π * x 3) * cos (π * x 3)) := by
    rw [show 3 * π * x 3 = π * x 3 + 2 * π * x 3 by ring, sin_add, s2, c2]
  have lap := laplacian_twoModes hJ (p := fun _ => 1) (q := fun z => sin (2 * π * z))
    (p' := 0) (p'' := 0) hB hC0 hc (fun y => (hs y).const_mul (-k)) hsz
    (fun z => (hcz z).const_mul π) one zero h2z
    (fun z => (hasDerivAt_cos_mul (2 * π) z).const_mul (2 * π)) hx
  rw [← mθ] at lap
  unfold heatResidual
  rw [lap]
  simp only [materialDeriv, mθ, Fin.sum_univ_three, e0, e1, e2, u0, u1, u2, dθ, n01, n03, n10,
    n13, n30, n31, ite_true, ite_false, zero_add, add_zero, Pi.zero_apply, zero_mul, mul_zero]
  rw [s3, s2, c2]
  linear_combination (π * k * A (x 0) * B (x 0) * sin (π * x 3) * cos (π * x 3)) * pyth
    + (π * k * A (x 0) * C (x 0) * cos (k * x 1) * sin (π * x 3))
      * (sin_sq_add_cos_sq (π * x 3))

/-- **The momentum of the rolls**: with the pressure `rollPressure` all three equations of motion
hold everywhere at the times of the open set `J` iff `A' = Pr (Ra k B/a² − a² A)`. -/
theorem roll_momentum_iff {Pr Ra k : ℝ} (hPr : Pr ≠ 0) (hk : k ≠ 0) {A B C A' B' C' : ℝ → ℝ}
    {J : Set ℝ} (hJ : IsOpen J) (hA : ∀ t ∈ J, HasDerivAt A (A' t) t)
    (hB : ∀ t ∈ J, HasDerivAt B (B' t) t) (hC : ∀ t ∈ J, HasDerivAt C (C' t) t) {t : ℝ}
    (ht : t ∈ J) :
    (∀ x : Event, x 0 = t → ∀ i,
        materialDeriv (rollVelocity k A) (fun y => rollVelocity k A y i) x / Pr
          = -partialDeriv i.succ (rollPressure Pr Ra k A B C) x
            + (![0, 0, Ra * rollTemperature k B C x] : Fin 3 → ℝ) i
            + spatialLaplacian (fun y => rollVelocity k A y i) x)
      ↔ A' t = Pr * (Ra * k * B t / (k ^ 2 + π ^ 2) - (k ^ 2 + π ^ 2) * A t) := by
  have a0 : k ^ 2 + π ^ 2 ≠ 0 := by positivity
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  set E := A' t - Pr * (Ra * k * B t / (k ^ 2 + π ^ 2) - (k ^ 2 + π ^ 2) * A t) with hE
  -- the residuals of the three equations
  have res : ∀ x : Event, x 0 = t → ∀ i : Fin 3,
      materialDeriv (rollVelocity k A) (fun y => rollVelocity k A y i) x / Pr
        - (-partialDeriv i.succ (rollPressure Pr Ra k A B C) x
            + (![0, 0, Ra * rollTemperature k B C x] : Fin 3 → ℝ) i
            + spatialLaplacian (fun y => rollVelocity k A y i) x)
        = E / Pr * (![-(π * sin (k * x 1) * cos (π * x 3)), 0,
            k * cos (k * x 1) * sin (π * x 3)] : Fin 3 → ℝ) i := by
    intro x hx i
    obtain ⟨m0, m2⟩ := materialDeriv_rollVelocity (k := k) hA (x := x) (hx ▸ ht)
    obtain ⟨l0, l2⟩ := laplacian_rollVelocity (k := k) hJ hA (x := x) (hx ▸ ht)
    obtain ⟨p1, p2, p3⟩ := partialDeriv_rollPressure (Pr := Pr) (Ra := Ra) (k := k) hA hB hC
      (x := x) (hx ▸ ht)
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, e0]
      rw [m0, p1, l0, hE, hx]
      field_simp
      ring
    · have m1 : (fun y => rollVelocity k A y 1) = fun _ => 0 := rfl
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, e1]
      rw [m1, p2]
      have z : ∀ κ : Fin 4, partialDeriv κ (fun _ : Event => (0 : ℝ)) = fun _ => 0 := fun κ =>
        funext fun y => partialDeriv_const κ (0 : ℝ) y
      simp [materialDeriv, spatialLaplacian, z]
    · simp only [Fin.reduceFinMk, Matrix.cons_val, e2]
      rw [m2, p3, l2, hE, hx]
      simp only [rollTemperature, hx]
      field_simp
      ring
  constructor
  · intro h
    set x : Event := ![t, 0, 0, 1 / 2] with hx
    have x0 : x 0 = t := rfl
    have r := res x x0 2
    rw [h x x0 2, sub_self] at r
    have x1 : x 1 = 0 := rfl
    have x3 : x 3 = 1 / 2 := rfl
    simp only [Matrix.cons_val, x1, x3, mul_zero, cos_zero, mul_one,
      show π * (1 / 2) = π / 2 by ring, sin_pi_div_two] at r
    have := (mul_eq_zero.1 r.symm).resolve_right hk
    rw [div_eq_zero_iff, or_iff_left hPr, hE, sub_eq_zero] at this
    exact this
  · intro h x hx i
    have E0 : E = 0 := by rw [hE, h, sub_self]
    have r := res x hx i
    rw [E0, zero_div, zero_mul, sub_eq_zero] at r
    exact r

/-- **The heat of the rolls**: the equation of heat holds up to the single term
`−πkAC cos kx₁ sin 3πx₃` everywhere at the time `t` iff
`B' = kA − a²B − πkAC` and `C' = πkAB/2 − 4π²C`. -/
theorem roll_heat_iff {k : ℝ} (hk : k ≠ 0) {A B C B' C' : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hB : ∀ t ∈ J, HasDerivAt B (B' t) t)
    (hC : ∀ t ∈ J, HasDerivAt C (C' t) t) {t : ℝ} (ht : t ∈ J) :
    (∀ x : Event, x 0 = t → heatResidual (rollVelocity k A) (rollTemperature k B C) x
        = -(π * k * A t * C t * cos (k * x 1) * sin (3 * π * x 3)))
      ↔ B' t = k * A t - (k ^ 2 + π ^ 2) * B t - π * k * A t * C t
        ∧ C' t = π * k * A t * B t / 2 - 4 * π ^ 2 * C t := by
  have res : ∀ x : Event, x 0 = t → heatResidual (rollVelocity k A) (rollTemperature k B C) x
      = cos (k * x 1) * sin (π * x 3)
          * (B' t + π * k * A t * C t - k * A t + (k ^ 2 + π ^ 2) * B t)
        + sin (2 * π * x 3) * (-C' t + π * k * A t * B t / 2 - 4 * π ^ 2 * C t)
        - π * k * A t * C t * cos (k * x 1) * sin (3 * π * x 3) := fun x hx => by
    rw [heatResidual_roll hJ hB hC (hx ▸ ht), hx]
  constructor
  · intro h
    have x1 : ∀ a b : ℝ, (![t, a, 0, b] : Event) 1 = a := fun _ _ => rfl
    have x3 : ∀ a b : ℝ, (![t, a, 0, b] : Event) 3 = b := fun _ _ => rfl
    constructor
    · have r := (res ![t, 0, 0, 1 / 2] rfl).symm.trans (h _ rfl)
      rw [x1, x3] at r
      rw [mul_zero, cos_zero, show π * (1 / 2) = π / 2 by ring, sin_pi_div_two,
        show 2 * π * (1 / 2) = π by ring, sin_pi] at r
      linear_combination r
    · have r := (res ![t, π / 2 / k, 0, 1 / 4] rfl).symm.trans (h _ rfl)
      rw [x1, x3] at r
      rw [mul_div_cancel₀ _ hk, cos_pi_div_two,
        show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two] at r
      linear_combination -r
  · rintro ⟨h1, h2⟩ x hx
    rw [res x hx, h1, h2]
    ring

/-- The rolls satisfy the conditions at free walls: `u₃ = 0`, `θ = 0` and `∂₃u₁ = ∂₃u₂ = 0` at
`x₃ = 0, 1`, and they are incompressible. -/
theorem roll_walls {k : ℝ} {A B C A' : ℝ → ℝ} {J : Set ℝ}
    (hA : ∀ t ∈ J, HasDerivAt A (A' t) t) {x : Event} (hx : x 0 ∈ J) :
    spatialDiv (rollVelocity k A) x = 0 ∧ (x 3 = 0 ∨ x 3 = 1 →
      rollVelocity k A x 2 = 0 ∧ rollTemperature k B C x = 0
        ∧ partialDeriv 3 (fun y => rollVelocity k A y 0) x = 0
        ∧ partialDeriv 3 (fun y => rollVelocity k A y 1) x = 0) := by
  obtain ⟨m0, m1, m2, -⟩ := roll_modes k A B C
  have zero : ∀ y : ℝ, HasDerivAt (0 : ℝ → ℝ) ((0 : ℝ → ℝ) y) y := fun y => hasDerivAt_const y 0
  have d0 := fun κ => partialDeriv_twoModes (x := x) (((hA _ hx).mul_const π).neg) (zero _)
    (hasDerivAt_sin_mul k) (hasDerivAt_cos_mul π) zero zero κ (p := 0) (q := 0)
  have d2 := fun κ => partialDeriv_twoModes (x := x) ((hA _ hx).mul_const k) (zero _)
    (hasDerivAt_cos_mul k) (hasDerivAt_sin_mul π) zero zero κ (p := 0) (q := 0)
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have e : (fun t => -(A t * π)) = -fun y => A y * π := rfl
  refine ⟨?_, fun hw => ?_⟩
  · rw [spatialDiv, Fin.sum_univ_three, e0, e1, e2, m0, m1, m2, e, d0, d2, partialDeriv_const]
    simp only [n10, n13, n30, n31, ite_true, ite_false, zero_add, add_zero, Pi.zero_apply,
      zero_mul, Pi.neg_apply]
    ring
  · have sz : sin (π * x 3) = 0 := by
      rcases hw with h | h <;> rw [h] <;> simp
    have s2 : sin (2 * π * x 3) = 0 := by
      rw [mul_assoc, sin_two_mul, sz, mul_zero, zero_mul]
    refine ⟨?_, ?_, ?_, by rw [m1, partialDeriv_const]⟩
    · simp [rollVelocity, sz]
    · simp [rollTemperature, sz, s2]
    · rw [m0, e, d0]
      simp only [n30, n31, ite_true, ite_false, Pi.zero_apply, add_zero, sz, mul_zero]

/-- The parameter `b = 4π²/(k² + π²)` is `8/3` for the rolls that set in first, `k² = π²/2`. -/
theorem four_pi_sq_div_eq {k : ℝ} (hk : k ^ 2 = π ^ 2 / 2) :
    4 * π ^ 2 / (k ^ 2 + π ^ 2) = 8 / 3 := by
  have := pi_pos.ne'
  rw [hk]
  field_simp
  ring

/-- **The equations of Lorenz**: let `(X, Y, Z)` solve them with `σ = Pr`, `r = Ra k²/a⁶`,
`b = 4π²/a²`, where `a² = k² + π²`, and let `A = (√2 a²/(πk)) X(a²t)`, `B = (√2/(πr)) Y(a²t)`,
`C = Z(a²t)/(πr)`. Then at all times `t > 0` the rolls obey the three equations of motion exactly
and the equation of heat up to the one term `−πkAC cos kx₁ sin 3πx₃`. -/
theorem roll_of_isLorenzSolution {Pr Ra k : ℝ} (hPr : Pr ≠ 0) (hRa : Ra ≠ 0) (hk : k ≠ 0)
    {X : ℝ → Fin 3 → ℝ}
    (hX : IsLorenzSolution Pr (Ra * k ^ 2 / (k ^ 2 + π ^ 2) ^ 3)
      (4 * π ^ 2 / (k ^ 2 + π ^ 2)) X) :
    let a2 := k ^ 2 + π ^ 2
    let r := Ra * k ^ 2 / a2 ^ 3
    let A := fun t => √2 * a2 / (π * k) * X (a2 * t) 0
    let B := fun t => √2 / (π * r) * X (a2 * t) 1
    let C := fun t => X (a2 * t) 2 / (π * r)
    ∀ x : Event, 0 < x 0 →
      (∀ i, materialDeriv (rollVelocity k A) (fun y => rollVelocity k A y i) x / Pr
          = -partialDeriv i.succ (rollPressure Pr Ra k A B C) x
            + (![0, 0, Ra * rollTemperature k B C x] : Fin 3 → ℝ) i
            + spatialLaplacian (fun y => rollVelocity k A y i) x)
      ∧ heatResidual (rollVelocity k A) (rollTemperature k B C) x
          = -(π * k * A (x 0) * C (x 0) * cos (k * x 1) * sin (3 * π * x 3)) := by
  intro a2 r A B C x hx
  have a0 : 0 < a2 := by positivity
  have hr : r ≠ 0 := div_ne_zero (mul_ne_zero hRa (pow_ne_zero 2 hk)) (pow_ne_zero 3 a0.ne')
  have hπ := pi_pos.ne'
  -- the derivatives of the amplitudes
  have der : ∀ t ∈ Ioi (0 : ℝ), ∀ i : Fin 3, HasDerivAt (fun t => X (a2 * t) i)
      (a2 * lorenzField Pr r (4 * π ^ 2 / a2) (X (a2 * t)) i) t := by
    intro t ht i
    have pos : 0 < a2 * t := mul_pos a0 ht
    have h := (hX _ pos.le).hasDerivAt (Ici_mem_nhds pos)
    have h' := (hasDerivAt_pi.1 h i).comp t ((hasDerivAt_id' t).const_mul a2)
    exact h'.congr_deriv (by rw [mul_one, mul_comm])
  have hA : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt A
      (√2 * a2 / (π * k) * (a2 * (Pr * (X (a2 * t) 1 - X (a2 * t) 0)))) t :=
    fun t ht => (der t ht 0).const_mul _
  have hB : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt B (√2 / (π * r)
      * (a2 * (r * X (a2 * t) 0 - X (a2 * t) 1 - X (a2 * t) 0 * X (a2 * t) 2))) t :=
    fun t ht => (der t ht 1).const_mul _
  have hC : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt C (a2 * (X (a2 * t) 0 * X (a2 * t) 1
      - 4 * π ^ 2 / a2 * X (a2 * t) 2) / (π * r)) t :=
    fun t ht => (der t ht 2).div_const _
  have s2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have rdef : r * a2 ^ 3 = Ra * k ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 3 a0.ne')
  have hRa' : Ra = r * a2 ^ 3 / k ^ 2 := by
    rw [rdef, mul_div_cancel_right₀ _ (pow_ne_zero 2 hk)]
  have momentum := (roll_momentum_iff (Ra := Ra) hPr hk isOpen_Ioi hA hB hC (t := x 0) hx).2 (by
    change _ = Pr * (Ra * k * B (x 0) / a2 - a2 * A (x 0))
    simp only [A, B]
    rw [hRa']
    field_simp)
  have heat := (roll_heat_iff hk isOpen_Ioi hB hC (t := x 0) hx).2 (by
    constructor
    · change _ = k * A (x 0) - a2 * B (x 0) - π * k * A (x 0) * C (x 0)
      simp only [A, B, C]
      field_simp
    · simp only [A, B, C]
      field_simp
      linear_combination (-(X (a2 * x 0) 0 * X (a2 * x 0) 1 * (k ^ 2 + π ^ 2))) * s2)
  exact ⟨momentum x rfl, heat x rfl⟩

end PhysicsMath.FluidDynamics.Convection
