module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.FluidDynamics.Rotating.Basic
public import PhysicsMath.Mathematics.PlaneWaveDerivatives

/-!
# Rossby waves

On the **beta plane**, the Coriolis parameter `f = f₀ + β x₂` grows towards the pole `+x₂`. A
barotropic flow with the stream function `ψ` (velocity `(−∂₂ψ, ∂₁ψ)`) and the relative vorticity
`ζ = Δψ` keeps the absolute vorticity `ζ + f` of every particle:
`∂ₜζ + J(ψ, ζ) + β ∂₁ψ = 0`.
The wave `ψ = −U x₂ + A cos(kx₁ + lx₂ − ωt)` on a uniform current `U` is an exact solution of this
nonlinear equation exactly if `ω = Uk − βk/(k² + l²)`.

## Physical assumptions
The **barotropic vorticity equation on the beta plane** (`IsBarotropicFlow`) is an input that
describes the system; it is not derived here. The fluid fills all of space.

## Main definitions
- `horizontalLaplacian`, `jacobian`, `IsBarotropicFlow`, `rossbyFrequency`, `rossbyWave`

## Main results
- `isBarotropicFlow_rossbyWave_iff`: the dispersion relation, nonlinear and exact
- `rossbyFrequency_div_sub`, `rossbyFrequency_div_lt`: relative to the current the crests move to
  the west for `β > 0`
- `exists_rossbyFrequency_eq_zero_iff`: standing waves exist exactly for a current from the west
- `hasDerivAt_rossbyFrequency_zonal`, `hasDerivAt_rossbyFrequency_meridional`: the group
  velocity `(U + β(k² − l²)/K⁴, 2βkl/K⁴)`

## Not covered
The sphere and the derivation of the beta plane.

## References
- C.-G. Rossby, *Relation between variations in the intensity of the zonal circulation of the
  atmosphere and the displacements of the semi-permanent centers of action*, J. Mar. Res. **2**,
  38 (1939)
-/

@[expose] public section

open Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Rotating

/-- The horizontal Laplacian `∂₁²ψ + ∂₂²ψ`, the relative vorticity of the stream function. -/
noncomputable def horizontalLaplacian (ψ : ScalarField) : ScalarField :=
  fun x => partialDeriv 1 (partialDeriv 1 ψ) x + partialDeriv 2 (partialDeriv 2 ψ) x

/-- The Jacobian `J(a, b) = ∂₁a ∂₂b − ∂₂a ∂₁b`: with `a = ψ` it is `u · ∇b`. -/
noncomputable def jacobian (a b : ScalarField) : ScalarField :=
  fun x => partialDeriv 1 a x * partialDeriv 2 b x - partialDeriv 2 a x * partialDeriv 1 b x

/-- The **barotropic vorticity equation on the beta plane**,
`∂ₜζ + J(ψ, ζ) + β ∂₁ψ = 0` with `ζ = Δψ`. -/
structure IsBarotropicFlow (β : ℝ) (ψ : ScalarField) : Prop where
  contDiff_stream : ContDiff ℝ 3 ψ
  eq : ∀ x, partialDeriv 0 (horizontalLaplacian ψ) x + jacobian ψ (horizontalLaplacian ψ) x
    + β * partialDeriv 1 ψ x = 0

/-- The frequency `Uk − βk/(k² + l²)` of the Rossby wave on the current `U`. -/
noncomputable def rossbyFrequency (β U k l : ℝ) : ℝ := U * k - β * k / (k ^ 2 + l ^ 2)

/-- The stream function `−U x₂ + A cos(k x₁ + l x₂ − ω t)`. -/
noncomputable def rossbyWave (U A k l ω : ℝ) : ScalarField :=
  fun x => -U * x 2 + A * cos (wavePhase ![k, l, 0] ω x)

private theorem partialDeriv_linear_add_wave {g g' : ℝ → ℝ} (hg : ∀ θ, HasDerivAt g (g' θ) θ)
    (c : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) (κ : Fin 4) :
    partialDeriv κ (fun y : Event => c * y 2 + g (wavePhase k ω y))
      = fun x => c * (Pi.single κ 1 : Event) 2
        + g' (wavePhase k ω x) * (Matrix.vecCons (-ω) k : Fin 4 → ℝ) κ := by
  funext x
  have h : HasFDerivAt (fun y : Event => c * y 2 + g (wavePhase k ω y))
      (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2
        + g' (wavePhase k ω x) • wavePhase k ω) x :=
    ((hasFDerivAt_apply 2 x).const_mul c).add
      ((hg _).comp_hasFDerivAt x (wavePhase k ω).hasFDerivAt)
  rw [partialDeriv, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    wavePhase_single, smul_eq_mul]

/-- **Rossby waves** are exact solutions of the nonlinear barotropic vorticity equation: for
`A ≠ 0` and `(k, l) ≠ 0` the wave on a uniform current solves it if and only if
`ω = Uk − βk/(k² + l²)`. -/
theorem isBarotropicFlow_rossbyWave_iff (β U : ℝ) {A k l ω : ℝ} (hA : A ≠ 0)
    (hkl : k ≠ 0 ∨ l ≠ 0) :
    IsBarotropicFlow β (rossbyWave U A k l ω) ↔ ω = rossbyFrequency β U k l := by
  have hK : 0 < k ^ 2 + l ^ 2 := by
    rcases hkl with h | h
    · have := sq_pos_of_ne_zero h
      positivity
    · have := sq_pos_of_ne_zero h
      positivity
  set p := wavePhase ![k, l, 0] ω with hp
  have c3 : ContDiff ℝ 3 (rossbyWave U A k l ω) := by
    refine (contDiff_const.mul (contDiff_pi.1 contDiff_id 2)).add
      (contDiff_const.mul (contDiff_cos.comp contDiff_wavePhase))
  have dc : ∀ a θ : ℝ, HasDerivAt (fun θ => a * cos θ) (-a * sin θ) θ := fun a θ =>
    ((hasDerivAt_cos θ).const_mul a).congr_deriv (by ring)
  have ds : ∀ a θ : ℝ, HasDerivAt (fun θ => a * sin θ) (a * cos θ) θ := fun a θ =>
    (hasDerivAt_sin θ).const_mul a
  have d : ∀ κ : Fin 4, partialDeriv κ (rossbyWave U A k l ω)
      = fun x => -U * (Pi.single κ 1 : Event) 2
        + -A * sin (p x) * (Matrix.vecCons (-ω) ![k, l, 0] : Fin 4 → ℝ) κ := fun κ =>
    partialDeriv_linear_add_wave (dc A) (-U) _ ω κ
  have d1 : partialDeriv 1 (rossbyWave U A k l ω) = fun x => 0 * x 2 + -A * k * sin (p x) := by
    rw [d]
    funext x
    simp
    ring
  have d2 : partialDeriv 2 (rossbyWave U A k l ω)
      = fun x => 0 * x 2 + (-U + -A * l * sin (p x)) := by
    rw [d]
    funext x
    simp
    ring
  have lap : horizontalLaplacian (rossbyWave U A k l ω)
      = fun x => 0 * x 2 + -A * (k ^ 2 + l ^ 2) * cos (p x) := by
    funext x
    have h1 := congrFun (partialDeriv_linear_add_wave (ds (-A * k)) 0 ![k, l, 0] ω 1) x
    have h2 := congrFun (partialDeriv_linear_add_wave
      (fun θ => (ds (-A * l) θ).const_add (-U)) 0 ![k, l, 0] ω 2) x
    rw [horizontalLaplacian, d1, d2, h1, h2]
    simp [← hp]
    ring
  have dlap : ∀ κ : Fin 4, partialDeriv κ (horizontalLaplacian (rossbyWave U A k l ω))
      = fun x => A * (k ^ 2 + l ^ 2) * sin (p x)
        * (Matrix.vecCons (-ω) ![k, l, 0] : Fin 4 → ℝ) κ := by
    intro κ
    rw [lap, partialDeriv_linear_add_wave (dc _)]
    funext x
    simp only [hp, zero_mul, zero_add]
    ring
  have key : ∀ x, partialDeriv 0 (horizontalLaplacian (rossbyWave U A k l ω)) x
      + jacobian (rossbyWave U A k l ω) (horizontalLaplacian (rossbyWave U A k l ω)) x
      + β * partialDeriv 1 (rossbyWave U A k l ω) x
      = sin (p x) * (A * ((k ^ 2 + l ^ 2) * (rossbyFrequency β U k l - ω))) := by
    intro x
    rw [jacobian]
    simp only [dlap, d1, d2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      rossbyFrequency]
    field_simp
    ring
  constructor
  · intro H
    have hk' : (![k, l, 0] : Fin 3 → ℝ) ≠ 0 := by
      intro h
      rcases hkl with h' | h'
      · exact h' (by simpa using congrFun h 0)
      · exact h' (by simpa using congrFun h 1)
    have h := eq_zero_of_forall_sin_wavePhase (k := ![k, l, 0]) (ω := ω) (.inl hk')
      (c := A * ((k ^ 2 + l ^ 2) * (rossbyFrequency β U k l - ω)))
      fun x => (key x).symm.trans (H.eq x)
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hA
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hK.ne'
    exact (sub_eq_zero.1 h).symm
  · intro h
    exact ⟨c3, fun x => by rw [key, h, sub_self, mul_zero, mul_zero, mul_zero]⟩

/-- Relative to the current the phase speed in `x₁` is `−β/(k² + l²)`. -/
theorem rossbyFrequency_div_sub (β U l : ℝ) {k : ℝ} (hk : k ≠ 0) :
    rossbyFrequency β U k l / k - U = -(β / (k ^ 2 + l ^ 2)) := by
  rw [rossbyFrequency]
  field_simp
  ring

/-- **Rossby waves move to the west** relative to the current, for `β > 0`. -/
theorem rossbyFrequency_div_lt {β : ℝ} (hβ : 0 < β) (U l : ℝ) {k : ℝ} (hk : k ≠ 0) :
    rossbyFrequency β U k l / k < U := by
  have h : 0 < β / (k ^ 2 + l ^ 2) := by
    have := sq_pos_of_ne_zero hk
    positivity
  linarith [rossbyFrequency_div_sub β U l hk]

/-- The waves that stand still have `U (k² + l²) = β`. -/
theorem rossbyFrequency_eq_zero_iff (β U l : ℝ) {k : ℝ} (hk : k ≠ 0) :
    rossbyFrequency β U k l = 0 ↔ U * (k ^ 2 + l ^ 2) = β := by
  have hK : k ^ 2 + l ^ 2 ≠ 0 := by
    have := sq_pos_of_ne_zero hk
    positivity
  rw [rossbyFrequency, sub_eq_zero, eq_div_iff hK, mul_right_comm, mul_left_inj' hk]

/-- **Standing Rossby waves exist exactly in a current from the west**, `U > 0`. -/
theorem exists_rossbyFrequency_eq_zero_iff {β : ℝ} (hβ : 0 < β) (U : ℝ) :
    (∃ k l : ℝ, k ≠ 0 ∧ rossbyFrequency β U k l = 0) ↔ 0 < U := by
  constructor
  · rintro ⟨k, l, hk, h⟩
    rw [rossbyFrequency_eq_zero_iff β U l hk] at h
    have hK : 0 < k ^ 2 + l ^ 2 := by
      have := sq_pos_of_ne_zero hk
      positivity
    exact pos_of_mul_pos_left (h ▸ hβ) hK.le
  · intro hU
    have h : 0 < β / U := div_pos hβ hU
    refine ⟨√(β / U), 0, (sqrt_pos.2 h).ne', ?_⟩
    rw [rossbyFrequency_eq_zero_iff β U 0 (sqrt_pos.2 h).ne', sq_sqrt h.le]
    field_simp
    ring

/-- The **group velocity** towards the east: `∂ω/∂k = U + β(k² − l²)/(k² + l²)²`. Relative to the
current, waves with `k² < l²` carry energy to the west and waves with `k² > l²` to the east. -/
theorem hasDerivAt_rossbyFrequency_zonal (β U : ℝ) {k l : ℝ} (h : k ^ 2 + l ^ 2 ≠ 0) :
    HasDerivAt (fun k => rossbyFrequency β U k l)
      (U + β * (k ^ 2 - l ^ 2) / (k ^ 2 + l ^ 2) ^ 2) k := by
  have d := ((hasDerivAt_id k).const_mul U).sub
    (((hasDerivAt_id k).const_mul β).div ((hasDerivAt_pow 2 k).add_const (l ^ 2)) h)
  refine d.congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

/-- The group velocity towards the pole: `∂ω/∂l = 2βkl/(k² + l²)²`. -/
theorem hasDerivAt_rossbyFrequency_meridional (β U : ℝ) {k l : ℝ} (h : k ^ 2 + l ^ 2 ≠ 0) :
    HasDerivAt (fun l => rossbyFrequency β U k l)
      (2 * β * k * l / (k ^ 2 + l ^ 2) ^ 2) l := by
  have d := (hasDerivAt_const l (U * k)).sub
    ((hasDerivAt_const l (β * k)).div ((hasDerivAt_pow 2 l).const_add (k ^ 2)) h)
  refine d.congr_deriv ?_
  field_simp
  ring

end PhysicsMath.FluidDynamics.Rotating
