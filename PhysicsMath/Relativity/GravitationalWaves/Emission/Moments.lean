module

public import PhysicsMath.Mathematics.SliceIntegrals
public import PhysicsMath.Relativity.GravitationalWaves.Emission.Source

/-!
# The moments of a conserved source (virial theorem)

For a conserved source the total energy and momentum are constant, the dipole moment of the energy
grows with the momentum, and the integral of the stresses is half the second time derivative of the
second moment of the energy,
`∫ T^ij dy = ½ ∂₀² ∫ T^00 y^i y^j dy`.
So neither the monopole nor the dipole of a conserved source depends on time in a way that could
radiate.

## Physical assumptions
- **The source is an input** with `∂_μ T^μν = 0` in flat spacetime, `ConservedSource`
  (`Emission/Source.lean`). `x⁰ = c t` and `∂₀ = c⁻¹ ∂/∂t`.

## Main definitions
- `ConservedSource.moment μ ν w u = ∫ T^μν(u, y) w(y) dy`
- `energy`, `momentum`, `dipole`, `secondMoment`, `totalStress`

## Main results
- `energy_eq`, `momentum_eq`: they are constant
- `hasDerivAt_dipole`
- `deriv_deriv_secondMoment`: `∂₀² I^ij = 2 ∫ T^ij`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.Relativity.GravitationalWaves.ConservedSource

variable {R : ℝ} (T : ConservedSource R)

/-- The moment `∫ T^μν(u, y) w(y) dy` of a component with the weight `w`, at the time `x⁰ = u`. -/
noncomputable def moment (μ ν : Fin 4) (w : (Fin 3 → ℝ) → ℝ) (u : ℝ) : ℝ :=
  sliceIntegral (fun x => T.stress x μ ν) w u

/-- The total energy `∫ T^00 dy`. -/
noncomputable def energy (u : ℝ) : ℝ := T.moment 0 0 (fun _ => 1) u

/-- The total momentum `∫ T^0i dy` (times `c`). -/
noncomputable def momentum (i : Fin 3) (u : ℝ) : ℝ := T.moment 0 i.succ (fun _ => 1) u

/-- The dipole moment `∫ T^00 y^i dy` of the energy. -/
noncomputable def dipole (i : Fin 3) (u : ℝ) : ℝ := T.moment 0 0 (fun y => y i) u

/-- The second moment `I^ij = ∫ T^00 y^i y^j dy` of the energy. -/
noncomputable def secondMoment (u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => T.moment 0 0 (fun y => y i * y j) u

/-- The integral `∫ T^ij dy` of the stresses. -/
noncomputable def totalStress (u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => T.moment i.succ j.succ (fun _ => 1) u

theorem contDiff_moment (μ ν : Fin 4) {w : (Fin 3 → ℝ) → ℝ} (hw : Continuous w) :
    ContDiff ℝ ∞ (T.moment μ ν w) :=
  contDiff_sliceIntegral (T.smooth μ ν) (T.spatiallySupported μ ν) hw

theorem contDiff_secondMoment (i j : Fin 3) : ContDiff ℝ ∞ fun u => T.secondMoment u i j :=
  T.contDiff_moment 0 0 ((continuous_apply i).mul (continuous_apply j))

theorem secondMoment_isSymm (u : ℝ) : (T.secondMoment u).IsSymm :=
  Matrix.IsSymm.ext fun i j => by simp only [secondMoment, Matrix.of_apply, mul_comm]

/-- **The balance of a moment**: `∂₀ ∫ T^0ν w = ∫ T^jν ∂_j w`. -/
theorem hasDerivAt_moment (ν : Fin 4) {w : (Fin 3 → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) (u : ℝ) :
    HasDerivAt (T.moment 0 ν w) (∑ j : Fin 3, T.moment j.succ ν (partialDeriv j w) u) u := by
  have h1 : ∀ μ, ContDiff ℝ 1 fun x => T.stress x μ ν := fun μ => contDiff_infty.1 (T.smooth μ ν) 1
  have h := hasDerivAt_sliceIntegral (h1 0) (T.spatiallySupported 0 ν) hw.continuous u
  refine h.congr_deriv ?_
  have hi : ∀ μ,
      Integrable fun y => partialDeriv μ (fun x => T.stress x μ ν) (Fin.cons u y) * w y :=
    fun μ => ((T.spatiallySupported μ ν).partialDeriv μ).integrable_slice
      (continuous_partialDeriv (h1 μ)) hw.continuous u
  have h0 : sliceIntegral (partialDeriv 0 fun x => T.stress x 0 ν) w u
      + ∑ j : Fin 3, sliceIntegral (partialDeriv j.succ fun x => T.stress x j.succ ν) w u = 0 := by
    simp only [sliceIntegral]
    rw [← integral_finsetSum _ fun j _ => hi j.succ, ← integral_add (hi 0)
      (integrable_finsetSum _ fun j _ => hi j.succ)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    have hc := T.conserved (Fin.cons u y) ν
    rw [Fin.sum_univ_succ] at hc
    simp only [← Finset.sum_mul, ← add_mul, hc, zero_mul, Pi.zero_apply]
  have hp : ∀ j : Fin 3, sliceIntegral (partialDeriv j.succ fun x => T.stress x j.succ ν) w u
      = -T.moment j.succ ν (partialDeriv j w) u := fun j =>
    sliceIntegral_partialDeriv_succ (h1 j.succ) (T.spatiallySupported j.succ ν) hw j u
  simp only [hp, Finset.sum_neg_distrib] at h0
  linarith

/-- **Conservation of energy and momentum**: `∫ T^0ν dy` does not depend on time. -/
theorem moment_one_eq (ν : Fin 4) (u v : ℝ) :
    T.moment 0 ν (fun _ => 1) u = T.moment 0 ν (fun _ => 1) v := by
  have h : ∀ s, HasDerivAt (T.moment 0 ν fun _ => 1) 0 s := fun s => by
    refine (T.hasDerivAt_moment ν contDiff_const s).congr_deriv (Finset.sum_eq_zero fun j _ => ?_)
    simp [moment, sliceIntegral, partialDeriv_const]
  exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) u v

theorem energy_eq (u v : ℝ) : T.energy u = T.energy v := T.moment_one_eq 0 u v

theorem momentum_eq (i : Fin 3) (u v : ℝ) : T.momentum i u = T.momentum i v :=
  T.moment_one_eq i.succ u v

private theorem partialDeriv_coordinate (i j : Fin 3) (y : Fin 3 → ℝ) :
    partialDeriv j (fun z : Fin 3 → ℝ => z i) y = if i = j then 1 else 0 := by
  rw [partialDeriv_coord, Pi.single_apply]

/-- The dipole moment of the energy changes at the rate of the momentum, which is constant. -/
theorem hasDerivAt_dipole (i : Fin 3) (u : ℝ) :
    HasDerivAt (T.dipole i) (T.momentum i u) u := by
  refine (T.hasDerivAt_moment 0 (w := fun y => y i) (contDiff_pi.1 contDiff_id i) u).congr_deriv ?_
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  · have e : partialDeriv i (fun z : Fin 3 → ℝ => z i) = fun _ => 1 := funext fun y => by
      rw [partialDeriv_coordinate, ite_eq_left rfl]
    have hsym : ∀ x, T.stress x i.succ 0 = T.stress x 0 i.succ := fun x =>
      (T.symm x).apply 0 i.succ
    rw [e, momentum, moment, moment]
    simp only [hsym]
  · have e : partialDeriv j (fun z : Fin 3 → ℝ => z i) = fun _ => 0 := funext fun y => by
      rw [partialDeriv_coordinate, ite_eq_right hj.symm]
    simp [e, moment, sliceIntegral]

/-- `∂₀ ∫ T^0ν y^k = ∫ T^kν`. -/
theorem hasDerivAt_moment_coordinate (ν : Fin 4) (k : Fin 3) (u : ℝ) :
    HasDerivAt (T.moment 0 ν fun y => y k) (T.moment k.succ ν (fun _ => 1) u) u := by
  refine (T.hasDerivAt_moment ν (w := fun y => y k) (contDiff_pi.1 contDiff_id k) u).congr_deriv ?_
  rw [Finset.sum_eq_single k (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ k) h)]
  · have e : partialDeriv k (fun z : Fin 3 → ℝ => z k) = fun _ => 1 := funext fun y => by
      rw [partialDeriv_coordinate, ite_eq_left rfl]
    rw [e]
  · have e : partialDeriv j (fun z : Fin 3 → ℝ => z k) = fun _ => 0 := funext fun y => by
      rw [partialDeriv_coordinate, ite_eq_right hj.symm]
    simp [e, moment, sliceIntegral]

/-- The first derivative of the second moment of the energy. -/
theorem hasDerivAt_secondMoment (i j : Fin 3) (u : ℝ) :
    HasDerivAt (fun s => T.secondMoment s i j)
      (T.moment 0 i.succ (fun y => y j) u + T.moment 0 j.succ (fun y => y i) u) u := by
  have hw : ContDiff ℝ 1 fun y : Fin 3 → ℝ => y i * y j :=
    (contDiff_pi.1 contDiff_id i).mul (contDiff_pi.1 contDiff_id j)
  refine (T.hasDerivAt_moment 0 hw u).congr_deriv ?_
  have hd : ∀ (k : Fin 3) (y : Fin 3 → ℝ), partialDeriv k (fun y => y i * y j) y
      = (if i = k then 1 else 0) * y j + (if j = k then 1 else 0) * y i := by
    intro k y
    have d : ∀ l : Fin 3, DifferentiableAt ℝ (fun z : Fin 3 → ℝ => z l) y := fun l => by fun_prop
    simp only [partialDeriv, fderiv_fun_mul (d i) (d j), _root_.add_apply, _root_.smul_apply,
      smul_eq_mul]
    have h := partialDeriv_coordinate i k y
    have h' := partialDeriv_coordinate j k y
    rw [partialDeriv] at h h'
    rw [h, h']
    ring
  have hs : ∀ (k : Fin 3) x, T.stress x k.succ 0 = T.stress x 0 k.succ := fun k x =>
    (T.symm x).apply 0 k.succ
  have hm : ∀ k : Fin 3, T.moment k.succ 0 (partialDeriv k fun y => y i * y j) u
      = (if i = k then T.moment 0 k.succ (fun y => y j) u else 0)
        + (if j = k then T.moment 0 k.succ (fun y => y i) u else 0) := by
    intro k
    have hint : ∀ l : Fin 3, Integrable fun y => T.stress (Fin.cons u y) 0 k.succ * y l :=
      fun l => (T.spatiallySupported 0 k.succ).integrable_slice (T.smooth 0 k.succ).continuous
        (continuous_apply l) u
    simp only [moment, sliceIntegral, hs, hd]
    by_cases h1 : i = k <;> by_cases h2 : j = k <;>
      simp only [h1, h2, ite_true, ite_false, one_mul, zero_mul, add_zero, zero_add, mul_add,
        mul_zero, integral_zero]
    exact integral_add (hint k) (hint k)
  simp only [hm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The virial theorem** for a conserved source: `∂₀² ∫ T^00 y^i y^j = 2 ∫ T^ij`. -/
theorem deriv_deriv_secondMoment (i j : Fin 3) (u : ℝ) :
    deriv (deriv fun s => T.secondMoment s i j) u = 2 * T.totalStress u i j := by
  rw [funext fun s => (T.hasDerivAt_secondMoment i j s).deriv]
  have h := (T.hasDerivAt_moment_coordinate i.succ j u).add
    (T.hasDerivAt_moment_coordinate j.succ i u)
  have hs : ∀ x, T.stress x j.succ i.succ = T.stress x i.succ j.succ := fun x =>
    (T.symm x).apply i.succ j.succ
  refine h.deriv.trans ?_
  simp only [totalStress, Matrix.of_apply, moment, hs]
  ring

end PhysicsMath.Relativity.GravitationalWaves.ConservedSource
