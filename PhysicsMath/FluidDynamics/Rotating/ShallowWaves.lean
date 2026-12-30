module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import PhysicsMath.ContinuumMechanics.Foundations.Basic
public import PhysicsMath.Mathematics.ComplexPlaneWaves

/-!
# The rotating shallow layer: waves of Poincaré and of Kelvin

A shallow layer of the depth `H` with the surface elevation `η` and the horizontal velocity
`(u, v)` obeys, for small disturbances,
`∂ₜu − f v = −g ∂ₓη`, `∂ₜv + f u = −g ∂_yη`, `∂ₜη + H (∂ₓu + ∂_yv) = 0`,
with `x = x₁`, `y = x₂`.

## Physical assumptions
The linear equations of the shallow layer (`IsLinearShallowLayer`): the **shallow layer** (long
waves, hydrostatic pressure) and the linearization about rest are inputs that describe the system.

## Main definitions
- `IsLinearShallowLayer`

## Main results
- `exists_isLinearShallowLayer_wave_iff`: plane waves have `ω = 0` (geostrophic) or
  `ω² = f² + gH (k² + l²)` (**Poincaré**)
- `isLinearShallowLayer_kelvinWave`: **Kelvin's wave** `η = F(x − ct) e^{−fy/c}`, `v = 0`,
  `u = √(g/H) η`, `c = √(gH)`, along the wall `y = 0`
- `isLinearShallowLayer_reverseKelvinWave`, `not_bddAbove_reverseKelvinWave`: the wave in the
  other direction grows with the distance from the wall for `f > 0`

## Not covered
Waves in closed basins and at the equator.

## References
- W. Thomson (Kelvin), *On Gravitational Oscillations of Rotating Water*, Proc. R. Soc. Edinb.
  **10**, 92 (1880)
-/

@[expose] public section

open Complex Matrix Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Rotating

/-- The **linear equations of the rotating shallow layer** of the depth `H`. -/
structure IsLinearShallowLayer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g H : ℝ)
    (u v η : Event → E) : Prop where
  contDiff_velocity_one : ContDiff ℝ 1 u
  contDiff_velocity_two : ContDiff ℝ 1 v
  contDiff_elevation : ContDiff ℝ 1 η
  /-- `∂ₜu − f v = −g ∂ₓη`. -/
  momentum_one : ∀ x, partialDeriv 0 u x - f • v x = -(g • partialDeriv 1 η x)
  /-- `∂ₜv + f u = −g ∂_yη`. -/
  momentum_two : ∀ x, partialDeriv 0 v x + f • u x = -(g • partialDeriv 2 η x)
  /-- Conservation of mass, `∂ₜη + H (∂ₓu + ∂_yv) = 0`. -/
  mass : ∀ x, partialDeriv 0 η x + H • (partialDeriv 1 u x + partialDeriv 2 v x) = 0

/-- The matrix of the amplitudes `(U, V, Z)` of a plane wave. -/
private noncomputable def shallowMatrix (f g H ω k l : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-(I * ω), -f, I * g * k;
     f, -(I * ω), I * g * l;
     I * H * k, I * H * l, -(I * ω)]

private theorem det_shallowMatrix (f g H ω k l : ℝ) :
    (shallowMatrix f g H ω k l).det
      = I * ω * (ω ^ 2 - f ^ 2 - g * H * (k ^ 2 + l ^ 2)) := by
  simp [shallowMatrix, det_fin_three]
  ring_nf
  simp only [I_pow_three]
  ring

private theorem isLinearShallowLayer_wave_iff (f g H ω k l : ℝ) (U V Z : ℂ) :
    IsLinearShallowLayer f g H (fun x => U * complexWave ![k, l, 0] ω x)
        (fun x => V * complexWave ![k, l, 0] ω x) (fun x => Z * complexWave ![k, l, 0] ω x) ↔
      shallowMatrix f g H ω k l *ᵥ ![U, V, Z] = 0 := by
  set w := complexWave ![k, l, 0] ω with hw
  have key : ∀ x : Event,
      (partialDeriv 0 (fun y => U * w y) x - f • (V * w x)
          = -(g • partialDeriv 1 (fun y => Z * w y) x)
        ∧ partialDeriv 0 (fun y => V * w y) x + f • (U * w x)
          = -(g • partialDeriv 2 (fun y => Z * w y) x)
        ∧ partialDeriv 0 (fun y => Z * w y) x
          + H • (partialDeriv 1 (fun y => U * w y) x + partialDeriv 2 (fun y => V * w y) x) = 0) ↔
      shallowMatrix f g H ω k l *ᵥ ![U, V, Z] = 0 := by
    intro x
    have e : w x ≠ 0 := complexWave_ne_zero x
    have z : ∀ c d : ℂ, c = d * w x → (c = 0 ↔ d = 0) := fun c d h => by
      rw [h, mul_eq_zero, or_iff_left e]
    rw [funext_iff]
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    refine and_congr ?_ (and_congr ?_ ?_)
    on_goal 1 => rw [← sub_eq_zero]
    on_goal 2 => rw [← sub_eq_zero]
    all_goals
      refine z _ _ ?_
      simp [hw, partialDeriv_complexWave, shallowMatrix, mulVec, dotProduct, Fin.sum_univ_succ,
        real_smul]
      ring
  constructor
  · intro h
    exact (key 0).1 ⟨h.momentum_one 0, h.momentum_two 0, h.mass 0⟩
  · intro h
    have c : ∀ d : ℂ, ContDiff ℝ 1 fun x => d * w x := fun d =>
      contDiff_const.mul contDiff_complexWave
    exact ⟨c _, c _, c _, fun x => ((key x).2 h).1, fun x => ((key x).2 h).2.1,
      fun x => ((key x).2 h).2.2⟩

/-- **Plane waves of the rotating shallow layer**: a nonzero wave `e^{i(kx + ly − ωt)}` exists if
and only if `ω = 0`, the geostrophic flow, or `ω² = f² + gH (k² + l²)`, the waves of Poincaré. -/
theorem exists_isLinearShallowLayer_wave_iff (f g H ω k l : ℝ) :
    (∃ U V Z : ℂ, (U ≠ 0 ∨ V ≠ 0 ∨ Z ≠ 0) ∧
        IsLinearShallowLayer f g H (fun x => U * complexWave ![k, l, 0] ω x)
          (fun x => V * complexWave ![k, l, 0] ω x) (fun x => Z * complexWave ![k, l, 0] ω x)) ↔
      ω = 0 ∨ ω ^ 2 = f ^ 2 + g * H * (k ^ 2 + l ^ 2) := by
  have det : (shallowMatrix f g H ω k l).det = 0 ↔
      ω = 0 ∨ ω ^ 2 = f ^ 2 + g * H * (k ^ 2 + l ^ 2) := by
    rw [det_shallowMatrix, mul_eq_zero, mul_eq_zero, or_iff_right I_ne_zero, ofReal_eq_zero,
      sub_sub, sub_eq_zero]
    exact or_congr Iff.rfl (by exact_mod_cast Iff.rfl)
  rw [← det, ← exists_mulVec_eq_zero_iff]
  have vec : ∀ U V Z : ℂ, (![U, V, Z] : Fin 3 → ℂ) ≠ 0 ↔ (U ≠ 0 ∨ V ≠ 0 ∨ Z ≠ 0) := by
    intro U V Z
    simp only [ne_eq, funext_iff, Fin.forall_fin_succ, Pi.zero_apply, IsEmpty.forall_iff,
      and_true, cons_val_zero, cons_val_succ]
    tauto
  constructor
  · rintro ⟨U, V, Z, hne, h⟩
    exact ⟨_, (vec U V Z).2 hne, (isLinearShallowLayer_wave_iff f g H ω k l U V Z).1 h⟩
  · rintro ⟨a, ha, h⟩
    have e : (![a 0, a 1, a 2] : Fin 3 → ℂ) = a := by
      funext i
      fin_cases i <;> rfl
    refine ⟨a 0, a 1, a 2, (vec _ _ _).1 (e.symm ▸ ha),
      (isLinearShallowLayer_wave_iff f g H ω k l _ _ _).2 ?_⟩
    rw [e]
    exact h

/-- The elevation `F(x − ct) e^{−fy/c}` of a wave along the wall `y = 0`. -/
noncomputable def kelvinElevation (f c : ℝ) (F : ℝ → ℝ) : ScalarField :=
  fun x => F (x 1 - c * x 0) * Real.exp (-(f * x 2 / c))

private theorem partialDeriv_kelvinElevation {f c : ℝ} {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (κ : Fin 4) (x : Event) :
    partialDeriv κ (kelvinElevation f c F) x
      = Real.exp (-(f * x 2 / c)) * (deriv F (x 1 - c * x 0)
          * ((Pi.single κ 1 : Event) 1 - c * (Pi.single κ 1 : Event) 0))
        + F (x 1 - c * x 0) * (Real.exp (-(f * x 2 / c))
          * -(f * (Pi.single κ 1 : Event) 2 / c)) := by
  have p : ∀ i : Fin 4, HasFDerivAt (fun y : Event => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x := fun i =>
    hasFDerivAt_apply i x
  have h1 := ((hF.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x
    ((p 1).sub ((p 0).const_mul c)))
  have h2 := (((p 2).const_mul f).mul_const c⁻¹).neg.exp
  have h := h1.mul h2
  have h' := h.congr_of_eventuallyEq (f₁ := kelvinElevation f c F)
    (.of_forall fun y => by simp [kelvinElevation, div_eq_mul_inv])
  rw [partialDeriv, h'.fderiv]
  simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, _root_.add_apply,
    _root_.smul_apply, _root_.neg_apply, _root_.sub_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, div_eq_mul_inv]
  ring

private theorem contDiff_kelvinElevation {f c : ℝ} {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (kelvinElevation f c F) := by
  have p : ∀ i : Fin 4, ContDiff ℝ 1 fun y : Event => y i := fun i =>
    contDiff_pi.1 contDiff_id i
  exact (hF.comp ((p 1).sub (contDiff_const.mul (p 0)))).mul
    (((contDiff_const.mul (p 2)).div_const c).neg.exp)

/-- A wave `η = F(x − ct) e^{−fy/c}`, `u = a η`, `v = 0` solves the linear equations if `a c = g`
and `c² = gH`, for either sign of `c`. -/
private theorem isLinearShallowLayer_wall {f g H c a : ℝ} (hc : c ≠ 0) (hac : a * c = g)
    (hc2 : c ^ 2 = g * H) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    IsLinearShallowLayer f g H (fun x => a * kelvinElevation f c F x) 0
      (kelvinElevation f c F) := by
  have dη : Differentiable ℝ (kelvinElevation f c F) :=
    (contDiff_kelvinElevation hF).differentiable one_ne_zero
  have dz : ∀ (κ : Fin 4) (x : Event), partialDeriv κ (0 : ScalarField) x = 0 := fun κ x =>
    partialDeriv_const κ 0 x
  refine ⟨contDiff_const.mul (contDiff_kelvinElevation hF), contDiff_const,
    contDiff_kelvinElevation hF, fun x => ?_, fun x => ?_, fun x => ?_⟩
  all_goals
    simp only [dz, partialDeriv_const_mul _ (dη x), partialDeriv_kelvinElevation hF,
      Pi.zero_apply, smul_eq_mul, mul_zero, sub_zero, zero_add, add_zero, ne_eq,
      Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne, Pi.single_eq_same]
    try simp only [kelvinElevation]
  · subst hac
    ring
  · have hac' : g = a * c := hac.symm
    subst hac'
    field_simp
  · have hH : H * a = c := by
      have hg : g ≠ 0 := fun h => hc (by
        have : c ^ 2 = 0 := by rw [hc2, h, zero_mul]
        exact pow_eq_zero_iff two_ne_zero |>.1 this)
      refine mul_left_cancel₀ hg ?_
      linear_combination a * hc2.symm + c * hac
    linear_combination (Real.exp (-(f * x 2 / c)) * deriv F (x 1 - c * x 0)) * hH

private theorem speed_facts {g H : ℝ} (hg : 0 < g) (hH : 0 < H) :
    √(g * H) ≠ 0 ∧ √(g / H) * √(g * H) = g ∧ √(g * H) ^ 2 = g * H := by
  refine ⟨(Real.sqrt_pos.2 (by positivity)).ne', ?_, Real.sq_sqrt (by positivity)⟩
  rw [← Real.sqrt_mul (by positivity), show g / H * (g * H) = g ^ 2 by field_simp,
    Real.sqrt_sq hg.le]

/-- **Kelvin's wave**: for every `C¹` profile `F`, the wave `η = F(x − ct) e^{−fy/c}`,
`u = √(g/H) η`, `v = 0` with `c = √(gH)` solves the linear equations. It has no velocity across
the wall `y = 0`, moves towards `+x` with the wall on its right for `f > 0`, and decays away
from the wall. -/
theorem isLinearShallowLayer_kelvinWave {g H : ℝ} (hg : 0 < g) (hH : 0 < H) (f : ℝ) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) :
    IsLinearShallowLayer f g H (fun x => √(g / H) * kelvinElevation f (√(g * H)) F x) 0
      (kelvinElevation f (√(g * H)) F) := by
  obtain ⟨h0, h1, h2⟩ := speed_facts hg hH
  exact isLinearShallowLayer_wall h0 h1 h2 hF

/-- The wave towards `−x`, `η = F(x + ct) e^{fy/c}`, `u = −√(g/H) η`, also solves the
equations. -/
theorem isLinearShallowLayer_reverseKelvinWave {g H : ℝ} (hg : 0 < g) (hH : 0 < H) (f : ℝ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    IsLinearShallowLayer f g H (fun x => -√(g / H) * kelvinElevation f (-√(g * H)) F x) 0
      (kelvinElevation f (-√(g * H)) F) := by
  obtain ⟨h0, h1, h2⟩ := speed_facts hg hH
  exact isLinearShallowLayer_wall (neg_ne_zero.2 h0) (by rwa [neg_mul_neg])
    (by rwa [neg_sq]) hF

/-- The wave towards `−x` is unbounded in the half plane `y ≥ 0` for `f > 0`: it cannot run along
the wall on that side. -/
theorem not_bddAbove_reverseKelvinWave {g H f : ℝ} (hg : 0 < g) (hH : 0 < H) (hf : 0 < f)
    {F : ℝ → ℝ} {s : ℝ} (hs : F s ≠ 0) (t : ℝ) :
    ¬ BddAbove ((fun y => |kelvinElevation f (-√(g * H)) F
      ![t, s - √(g * H) * t, y, 0]|) '' Ici 0) := by
  rintro ⟨C, hC⟩
  have hc : 0 < √(g * H) := Real.sqrt_pos.2 (by positivity)
  set c := √(g * H) with hcdef
  set r : ℝ := f / c with hr
  have hr0 : 0 < r := div_pos hf hc
  set y := max 0 (C / |F s| / r) with hy
  have h := hC ⟨y, mem_Ici.2 (le_max_left _ _), rfl⟩
  have e : kelvinElevation f (-c) F ![t, s - c * t, y, 0] = F s * Real.exp (r * y) := by
    simp only [kelvinElevation, cons_val_zero, cons_val_one, cons_val]
    congr 2
    · ring
    · rw [hr]
      field_simp
  simp only [e, abs_mul, Real.abs_exp] at h
  have h1 : C / |F s| ≤ r * y := by
    rw [mul_comm, ← div_le_iff₀ hr0]
    exact le_max_right _ _
  have h2 := Real.add_one_le_exp (r * y)
  rw [div_le_iff₀ (abs_pos.2 hs)] at h1
  nlinarith [abs_pos.2 hs]

end PhysicsMath.FluidDynamics.Rotating
