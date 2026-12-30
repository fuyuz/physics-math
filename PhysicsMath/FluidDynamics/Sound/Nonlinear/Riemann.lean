module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.FluidDynamics.Ideal.Euler
public import PhysicsMath.Mathematics.PlaneDerivativesAt
public import PhysicsMath.Mathematics.SphericalWave

/-!
# One-dimensional flow of a gas and the invariants of Riemann

For a flow along one direction of a gas with `p = Kρ^γ`, `γ > 1`, the functions
`u ± 2c/(γ - 1)`, with the local speed of sound `c = √(γKρ^{γ-1})`, are constant along the curves
`x' = u ± c`. No approximation of small amplitude is made.

## Physical assumptions
- The equation of continuity and Euler's equation without a body force, written for fields of one
  coordinate (`IsGasFlow.solvesEuler` shows that they are the equations of the library).
- The equation of state `p = Kρ^γ` (an input: an ideal gas with the same entropy everywhere).
- Smooth flows with `ρ > 0`: the equations no longer hold in this form after a shock has formed.

## Main definitions
- `IsGasFlow K γ s ρ u`, `localSoundSpeed K γ ρ`, `riemannInvariant K γ σ ρ u`

## Main results
- `IsGasFlow.solvesContinuity`, `IsGasFlow.solvesEuler`
- `IsGasFlow.hasDerivAt_riemannInvariant`

## References
- B. Riemann, *Über die Fortpflanzung ebener Luftwellen von endlicher Schwingungsweite*,
  Abh. Ges. Wiss. Göttingen **8**, 43 (1860)
- S. Earnshaw, *On the mathematical theory of sound*, Phil. Trans. R. Soc. Lond. **150**, 133
  (1860), doi 10.1098/rstl.1860.0009
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §101, §103
-/

@[expose] public section

open Set Real Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.FluidDynamics.Ideal
open scoped Topology

namespace PhysicsMath.FluidDynamics.Sound

/-- A smooth **one-dimensional flow of a gas** with the pressure `Kρ^γ` in the region `s` of the
`(t, x)` plane: density `ρ t x > 0` and velocity `u t x`. -/
structure IsGasFlow (K γ : ℝ) (s : Set (ℝ × ℝ)) (ρ u : ℝ → ℝ → ℝ) : Prop where
  isOpen : IsOpen s
  contDiffOn_density : ContDiffOn ℝ 1 ↿ρ s
  contDiffOn_velocity : ContDiffOn ℝ 1 ↿u s
  density_pos : ∀ t x, (t, x) ∈ s → 0 < ρ t x
  /-- `∂_t ρ + ∂_x (ρu) = 0`. -/
  continuity : ∀ t x, (t, x) ∈ s →
    deriv (fun τ => ρ τ x) t + deriv (fun y => ρ t y * u t y) x = 0
  /-- `∂_t u + u ∂_x u = -∂_x p / ρ`. -/
  euler : ∀ t x, (t, x) ∈ s →
    deriv (fun τ => u τ x) t + u t x * deriv (u t) x
      = -(deriv (fun y => K * ρ t y ^ γ) x) / ρ t x

/-- The local speed of sound `c = √(γKρ^{γ-1})`, with `c² = dp/dρ`. -/
noncomputable def localSoundSpeed (K γ ρ : ℝ) : ℝ := √(γ * K * ρ ^ (γ - 1))

/-- The **invariant of Riemann** `u + σ · 2c/(γ - 1)` with the sign `σ = ±1`. -/
noncomputable def riemannInvariant (K γ σ : ℝ) (ρ u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  u t x + σ * (2 * localSoundSpeed K γ (ρ t x) / (γ - 1))

/-- A gas at rest with a uniform density is a flow. -/
theorem isGasFlow_rest (K γ : ℝ) {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    IsGasFlow K γ univ (fun _ _ => ρ₀) fun _ _ => 0 where
  isOpen := isOpen_univ
  contDiffOn_density := contDiffOn_const
  contDiffOn_velocity := contDiffOn_const
  density_pos := fun _ _ _ => hρ
  continuity := fun _ _ _ => by simp
  euler := fun _ _ _ => by simp

theorem hasDerivAt_localSoundSpeed {K γ ρ : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hρ : 0 < ρ) :
    HasDerivAt (localSoundSpeed K γ)
      ((γ - 1) / 2 * localSoundSpeed K γ ρ / ρ) ρ := by
  have hpos : 0 < γ * K * ρ ^ (γ - 1) := mul_pos (mul_pos hγ hK) (rpow_pos_of_pos hρ _)
  have h := ((hasDerivAt_rpow_const (p := γ - 1) (Or.inl hρ.ne')).const_mul (γ * K)).sqrt hpos.ne'
  refine h.congr_deriv ?_
  have hc : 0 < √(γ * K * ρ ^ (γ - 1)) := sqrt_pos.2 hpos
  have hsq : √(γ * K * ρ ^ (γ - 1)) ^ 2 = γ * K * ρ ^ (γ - 1) := sq_sqrt hpos.le
  rw [localSoundSpeed, rpow_sub_one hρ.ne' (γ - 1)]
  have := hρ.ne'
  field_simp
  linear_combination (-(γ - 1)) * hsq

private theorem hasDerivAt_slice_time {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ ↿f (t, x)) :
    HasDerivAt (fun τ => f τ x) (fderiv ℝ ↿f (t, x) (1, 0)) t :=
  hf.hasFDerivAt.comp_hasDerivAt (f := fun τ => (τ, x)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private theorem hasDerivAt_slice_space {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ ↿f (t, x)) :
    HasDerivAt (f t) (fderiv ℝ ↿f (t, x) (0, 1)) x :=
  hf.hasFDerivAt.comp_hasDerivAt (f := fun y => (t, y)) x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

namespace IsGasFlow

variable {K γ t x : ℝ} {s : Set (ℝ × ℝ)} {ρ u : ℝ → ℝ → ℝ}

theorem differentiableAt_density (h : IsGasFlow K γ s ρ u) (hm : (t, x) ∈ s) :
    DifferentiableAt ℝ ↿ρ (t, x) :=
  (h.contDiffOn_density.contDiffAt (h.isOpen.mem_nhds hm)).differentiableAt one_ne_zero

theorem differentiableAt_velocity (h : IsGasFlow K γ s ρ u) (hm : (t, x) ∈ s) :
    DifferentiableAt ℝ ↿u (t, x) :=
  (h.contDiffOn_velocity.contDiffAt (h.isOpen.mem_nhds hm)).differentiableAt one_ne_zero

/-- **The invariants of Riemann**: `u ± 2c/(γ - 1)` is constant along the curves `x' = u ± c`. -/
theorem hasDerivAt_riemannInvariant (h : IsGasFlow K γ s ρ u) (hK : 0 < K) (hγ : 1 < γ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {X : ℝ → ℝ} (hm : (t, X t) ∈ s)
    (hX : HasDerivAt X (u t (X t) + σ * localSoundSpeed K γ (ρ t (X t))) t) :
    HasDerivAt (fun τ => riemannInvariant K γ σ ρ u τ (X τ)) 0 t := by
  set x := X t with hx
  have hr := h.density_pos t x hm
  have hdρ := h.differentiableAt_density hm
  have hdu := h.differentiableAt_velocity hm
  have hρt := (hasDerivAt_slice_time hdρ).differentiableAt.hasDerivAt
  have hρx := (hasDerivAt_slice_space hdρ).differentiableAt.hasDerivAt
  have hut := (hasDerivAt_slice_time hdu).differentiableAt.hasDerivAt
  have hux := (hasDerivAt_slice_space hdu).differentiableAt.hasDerivAt
  set rt := deriv (fun τ => ρ τ x) t
  set rx := deriv (ρ t) x
  set ut := deriv (fun τ => u τ x) t
  set ux := deriv (u t) x
  set r := ρ t x with hrdef
  set c := localSoundSpeed K γ r with hc
  have hγ0 : 0 < γ := one_pos.trans hγ
  -- the two equations
  have hcont : rt + (rx * u t x + r * ux) = 0 := by
    have e := h.continuity t x hm
    rwa [(show HasDerivAt (fun y => ρ t y * u t y) (rx * u t x + r * ux) x from
      hρx.mul hux).deriv] at e
  have heuler : ut + u t x * ux = -(c ^ 2 * rx / r) := by
    have e := h.euler t x hm
    have hp := (hρx.rpow_const (p := γ) (Or.inl hr.ne')).const_mul K
    rw [hp.deriv] at e
    rw [e, hc, localSoundSpeed, sq_sqrt (mul_nonneg (mul_nonneg hγ0.le hK.le)
      (rpow_nonneg hr.le _))]
    ring
  -- derivatives of the invariant
  have hspeed := hasDerivAt_localSoundSpeed hK hγ0 hr
  have hJt : HasDerivAt (fun τ => riemannInvariant K γ σ ρ u τ x)
      (ut + σ * (2 * ((γ - 1) / 2 * c / r * rt) / (γ - 1))) t :=
    hut.add (((hspeed.comp t hρt).const_mul 2).div_const (γ - 1) |>.const_mul σ)
  have hJx : HasDerivAt (riemannInvariant K γ σ ρ u t)
      (ux + σ * (2 * ((γ - 1) / 2 * c / r * rx) / (γ - 1))) x :=
    hux.add (((hspeed.comp x hρx).const_mul 2).div_const (γ - 1) |>.const_mul σ)
  have hJ : DifferentiableAt ℝ ↿(riemannInvariant K γ σ ρ u) (t, x) := by
    have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => localSoundSpeed K γ (↿ρ q)) (t, x) :=
      DifferentiableAt.comp (g := localSoundSpeed K γ) (f := ↿ρ) (t, x)
        hspeed.differentiableAt hdρ
    exact hdu.add (((h1.const_mul 2).mul_const (γ - 1)⁻¹).const_mul σ)
  refine (hasDerivAt_along_curve hJ hX).congr_deriv ?_
  rw [← hx, hJt.deriv, hJx.deriv]
  have h1 : γ - 1 ≠ 0 := (sub_pos.2 hγ).ne'
  have h2 := hr.ne'
  have e1 : rt = -(rx * u t x + r * ux) := by linear_combination hcont
  have e2 : ut = -(c ^ 2 * rx / r) - u t x * ux := by linear_combination heuler
  rw [e1, e2]
  field_simp
  linear_combination (c ^ 2 * rx) * hσ

/-! ### The equations of the library -/

private theorem partialDeriv_plane {f : ℝ → ℝ → ℝ} {y : Event}
    (hf : DifferentiableAt ℝ ↿f (y 0, y 1)) (μ : Fin 4) :
    partialDeriv μ (fun z : Event => f (z 0) (z 1)) y
      = if μ = 0 then deriv (fun τ => f τ (y 1)) (y 0)
        else if μ = 1 then deriv (f (y 0)) (y 1) else 0 := by
  have hd : DifferentiableAt ℝ (fun z : Event => f (z 0) (z 1)) y :=
    DifferentiableAt.comp (g := ↿f) (f := fun z : Event => (z 0, z 1)) y hf
      ((differentiableAt_pi.1 differentiableAt_fun_id 0).prodMk
        (differentiableAt_pi.1 differentiableAt_fun_id 1))
  refine partialDeriv_eq_of_hasDerivAt hd ?_
  split_ifs with h0 h1
  · subst h0
    have h := (hasDerivAt_slice_time hf).differentiableAt.hasDerivAt
    rw [← add_zero (y 0)] at h
    have h2 := h.comp_const_add (y 0) 0
    rw [add_zero] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    simp
  · subst h1
    have h := (hasDerivAt_slice_space hf).differentiableAt.hasDerivAt
    rw [← add_zero (y 1)] at h
    have h2 := h.comp_const_add (y 1) 0
    rw [add_zero] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    simp
  · refine (hasDerivAt_const (0 : ℝ) (f (y 0) (y 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun τ => ?_)
    simp [Pi.single_eq_of_ne (Ne.symm h0), Pi.single_eq_of_ne (Ne.symm h1)]

/-- A flow of one coordinate, read in space, obeys the **equation of continuity** of the
library. -/
theorem solvesContinuity (h : IsGasFlow K γ univ ρ u) :
    SolvesContinuity (fun y => ρ (y 0) (y 1))
      (fun y => ![u (y 0) (y 1), 0, 0]) := by
  have hpr : ContDiff ℝ 1 fun y : Event => (y 0, y 1) :=
    (contDiff_pi.1 contDiff_id 0).prodMk (contDiff_pi.1 contDiff_id 1)
  have hρ : ContDiff ℝ 1 fun y : Event => ρ (y 0) (y 1) :=
    (contDiffOn_univ.1 h.contDiffOn_density).comp hpr
  have hu : ContDiff ℝ 1 fun y : Event => u (y 0) (y 1) :=
    (contDiffOn_univ.1 h.contDiffOn_velocity).comp hpr
  refine ⟨hρ, contDiff_pi.2 fun i => ?_, fun y => ?_⟩
  · fin_cases i
    · exact hu
    · exact contDiff_const
    · exact contDiff_const
  · have hdρ := h.differentiableAt_density (mem_univ (y 0, y 1))
    have hdu := h.differentiableAt_velocity (mem_univ (y 0, y 1))
    have hm : DifferentiableAt ℝ ↿(fun t x => ρ t x * u t x) (y 0, y 1) := hdρ.mul hdu
    have e1 := partialDeriv_plane (f := ρ) hdρ 0
    have e2 := partialDeriv_plane (f := fun t x => ρ t x * u t x) hm 1
    rw [ite_eq_left rfl] at e1
    rw [ite_eq_right (show (1 : Fin 4) ≠ 0 by decide), ite_eq_left rfl] at e2
    simp only [spatialDiv, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = 3 from rfl, Matrix.cons_val, mul_zero, partialDeriv_const, add_zero]
    rw [e1, e2]
    exact h.continuity _ _ (mem_univ _)

/-- A flow of one coordinate, read in space, obeys **Euler's equation** of the library with the
pressure `Kρ^γ` and no body force. -/
theorem solvesEuler (h : IsGasFlow K γ univ ρ u) :
    SolvesEuler (fun y => ρ (y 0) (y 1)) (fun y => ![u (y 0) (y 1), 0, 0])
      (fun y => K * ρ (y 0) (y 1) ^ γ) 0 := by
  have hpr : ContDiff ℝ 1 fun y : Event => (y 0, y 1) :=
    (contDiff_pi.1 contDiff_id 0).prodMk (contDiff_pi.1 contDiff_id 1)
  have hρ : ContDiff ℝ 1 fun y : Event => ρ (y 0) (y 1) :=
    (contDiffOn_univ.1 h.contDiffOn_density).comp hpr
  refine ⟨h.solvesContinuity.contDiff_velocity,
    contDiff_const.mul (hρ.rpow_const_of_ne fun y => (h.density_pos _ _ (mem_univ _)).ne'),
    fun y i => ?_⟩
  have hdρ := h.differentiableAt_density (mem_univ (y 0, y 1))
  have hdu := h.differentiableAt_velocity (mem_univ (y 0, y 1))
  have hr := h.density_pos _ _ (mem_univ (y 0, y 1))
  have hdp : DifferentiableAt ℝ ↿(fun t x => K * ρ t x ^ γ) (y 0, y 1) :=
    (hdρ.rpow_const (Or.inl hr.ne')).const_mul K
  have hp := partialDeriv_plane (f := fun t x => K * ρ t x ^ γ) hdp i.succ
  have hv := partialDeriv_plane (f := u) hdu
  rw [ite_eq_right (Fin.succ_ne_zero i)] at hp
  simp only [Pi.zero_apply, mul_zero, add_zero]
  rw [hp]
  have e := h.euler _ _ (mem_univ (y 0, y 1))
  fin_cases i
  · simp only [materialDeriv, Fin.sum_univ_three, Fin.zero_eta, Matrix.cons_val, zero_mul,
      add_zero, Fin.succ_zero_eq_one, ite_true]
    rw [hv 0, hv 1, ite_eq_left rfl, ite_eq_right (show (1 : Fin 4) ≠ 0 by decide), ite_eq_left rfl, e]
    field_simp
  · simp [materialDeriv, partialDeriv_const, show (2 : Fin 4) ≠ 1 by decide]
  · simp [materialDeriv, partialDeriv_const, show (3 : Fin 4) ≠ 1 by decide]

end IsGasFlow

end PhysicsMath.FluidDynamics.Sound
