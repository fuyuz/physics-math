module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Electromagnetism.Maxwell.ThreeVector
public import PhysicsMath.Electromagnetism.Radiation.Lorenz
public import PhysicsMath.Mathematics.SphericalWave

/-!
# The field of a point dipole

The potentials of an electric dipole at the origin with a time-dependent moment `p(t)`, in any
direction and not necessarily oscillating, are, with `r = |x|`, `n = x/r` and `p` evaluated at the
retarded time `t - r`,
`a = p'/(4πr)`, `φ = -∇·(p/(4πr)) = n·p'/(4πr) + n·p/(4πr²)`.
Away from the origin they solve Maxwell's equations without sources, and
`E = {n (n·p'') - p''}/(4πr) + {3n (n·p') - p'}/(4πr²) + {3n (n·p) - p}/(4πr³)`,
`B = (p''/r + p'/r²) × n /(4π)`.
That these are the potentials of a source, a limit of smooth charge and current distributions, is
proved in `DipoleSource.lean`.

For a point charge `q` moving on the path `x(t)` near the origin the dipole moment is `p = q x`.
This is the leading term for a slowly moving charge; the exact potentials of a moving charge
(Liénard, Wiechert) are in `Electromagnetism/MovingCharge/`.
The dipole potential does not include the Coulomb field of the total charge `q`; that field is
radial, so it would not change the flux through a sphere around the origin.

## Physical assumptions
- None beyond the Maxwell theory. The moment `p` describes the system; it is assumed `C³`.

## Main definitions
- `dipolePotential p`, `dipoleElectricField`, `dipoleMagneticField`

## Main results
- `scalarPotential_dipolePotential`, `vectorPotential_dipolePotential`
- `electricField_dipolePotential`, `magneticField_dipolePotential`
- `maxwell_dipolePotential`: Maxwell's equations without sources for `x ≠ 0`

## References
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §9.1, §9.2
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §66, §67
-/

@[expose] public section

open Filter Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell
open scoped Topology ContDiff Real

namespace PhysicsMath.Electromagnetism.Radiation

variable {p : ℝ → Fin 3 → ℝ} {x : FourVector}

/-- The spherical wave `p_i(t - r)/(4πr)`. -/
noncomputable def dipoleWave (p : ℝ → Fin 3 → ℝ) (i : Fin 3) : FourVector → ℝ :=
  sphericalWave fun s => p s i / (4 * π)

/-- The potential of a point dipole with moment `p`: `φ = -∑ ∂_i w_i` and `a_i = ∂_t w_i`, where
`w_i = p_i(t - r)/(4πr)`. -/
noncomputable def dipolePotential (p : ℝ → Fin 3 → ℝ) : Potential :=
  fun x => Fin.cons (-∑ i : Fin 3, partialDeriv i.succ (dipoleWave p i) x)
    fun i => -partialDeriv 0 (dipoleWave p i) x

/-- The electric field of a dipole, as a function of the values `q`, `v`, `a` of the moment and of
its first two derivatives at the retarded time, and of the position `y`. -/
noncomputable def dipoleElectricField (q v a y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (4 * π)⁻¹ * (((y ⬝ᵥ a) * y i / radius y ^ 3 - a i / radius y)
    + (3 * (y ⬝ᵥ v) * y i / radius y ^ 4 - v i / radius y ^ 2)
    + (3 * (y ⬝ᵥ q) * y i / radius y ^ 5 - q i / radius y ^ 3))

/-- The magnetic field of a dipole: `(p''/r + p'/r²) × n /(4π)`. -/
noncomputable def dipoleMagneticField (v a y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (4 * π)⁻¹ • crossProduct ((radius y ^ 2)⁻¹ • a + (radius y ^ 3)⁻¹ • v) y

theorem contDiff_dipoleProfile {n : ℕ∞ω} (hp : ContDiff ℝ n p) (i : Fin 3) :
    ContDiff ℝ n fun s => p s i / (4 * π) :=
  (contDiff_pi.1 hp i).div_const _

theorem contDiffAt_dipoleWave {n : ℕ∞ω} (hp : ContDiff ℝ n p) (i : Fin 3)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) : ContDiffAt ℝ n (dipoleWave p i) x :=
  contDiffAt_sphericalWave (contDiff_dipoleProfile hp i) hx

theorem deriv_dipoleProfile (hp : Differentiable ℝ p) (i : Fin 3) :
    (deriv fun s => p s i / (4 * π)) = fun s => deriv p s i / (4 * π) := by
  funext s
  rw [deriv_div_const, deriv_pi fun j => differentiableAt_pi.1 (hp s) j]

/-- The scalar potential `φ = n·p'/(4πr) + n·p/(4πr²)` at the retarded time. -/
theorem scalarPotential_dipolePotential (hp : ContDiff ℝ 1 p)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) :
    scalarPotential (dipolePotential p) x
      = (4 * π)⁻¹ * ((Fin.tail x ⬝ᵥ deriv p (x 0 - radius (Fin.tail x : Fin 3 → ℝ)))
          / radius (Fin.tail x : Fin 3 → ℝ) ^ 2
        + (Fin.tail x ⬝ᵥ p (x 0 - radius (Fin.tail x : Fin 3 → ℝ)))
          / radius (Fin.tail x : Fin 3 → ℝ) ^ 3) := by
  have hr : radius (Fin.tail x : Fin 3 → ℝ) ≠ 0 := (radius_pos hx).ne'
  have h : ∀ i : Fin 3, partialDeriv i.succ (dipoleWave p i) x = _ := fun i =>
    partialDeriv_succ_sphericalWave (contDiff_dipoleProfile hp i) hx i
  simp only [scalarPotential, dipolePotential, Fin.cons_zero, h,
    deriv_dipoleProfile (hp.differentiable one_ne_zero), dotProduct, Fin.sum_univ_three, Fin.tail]
  field_simp
  ring

/-- The vector potential `a = p'(t - r)/(4πr)`. -/
theorem vectorPotential_dipolePotential (hp : ContDiff ℝ 1 p)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) :
    vectorPotential (dipolePotential p) x
      = (4 * π * radius (Fin.tail x : Fin 3 → ℝ))⁻¹
        • deriv p (x 0 - radius (Fin.tail x : Fin 3 → ℝ)) := by
  funext i
  have h : partialDeriv 0 (dipoleWave p i) x = _ :=
    partialDeriv_zero_sphericalWave (contDiff_dipoleProfile hp i) hx
  simp only [vectorPotential, dipolePotential, Fin.cons_succ, neg_neg, h, sphericalWave,
    deriv_dipoleProfile (hp.differentiable one_ne_zero), Pi.smul_apply, smul_eq_mul]
  rw [mul_inv]
  ring

theorem contDiffAt_dipolePotential (hp : ContDiff ℝ 3 p) (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) :
    ContDiffAt ℝ 2 (dipolePotential p) x := by
  have h : ∀ (i : Fin 3) (μ : Fin 4), ContDiffAt ℝ 2 (partialDeriv μ (dipoleWave p i)) x :=
    fun i μ => ((contDiffAt_dipoleWave hp i hx).fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiffAt_const
  refine contDiffAt_pi.2 fun μ => ?_
  refine Fin.cases ?_ (fun i => ?_) μ
  · simpa only [dipolePotential, Fin.cons_zero] using (ContDiffAt.sum fun i _ => h i i.succ).neg
  · simpa only [dipolePotential, Fin.cons_succ] using (h i 0).neg

theorem differentiableAt_partialDeriv_dipoleWave (hp : ContDiff ℝ 2 p)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) (i : Fin 3) (μ : Fin 4) :
    DifferentiableAt ℝ (partialDeriv μ (dipoleWave p i)) x :=
  differentiableAt_partialDeriv_of_contDiffAt (contDiffAt_dipoleWave hp i hx) μ

/-- The derivatives of the components of the dipole potential. -/
theorem partialDeriv_dipolePotential_zero (hp : ContDiff ℝ 2 p)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) (μ : Fin 4) :
    partialDeriv μ (fun y => dipolePotential p y 0) x
      = -∑ i : Fin 3, partialDeriv μ (partialDeriv i.succ (dipoleWave p i)) x := by
  simp only [dipolePotential, Fin.cons_zero]
  rw [partialDeriv_neg,
    partialDeriv_sum fun i _ => differentiableAt_partialDeriv_dipoleWave hp hx i i.succ]

theorem partialDeriv_dipolePotential_succ (μ : Fin 4) (i : Fin 3) :
    partialDeriv μ (fun y => dipolePotential p y i.succ) x
      = -partialDeriv μ (partialDeriv 0 (dipoleWave p i)) x := by
  simp only [dipolePotential, Fin.cons_succ]
  rw [partialDeriv_neg]

/-- **The electric field of a dipole.** -/
theorem electricField_dipolePotential (hp : ContDiff ℝ 2 p)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) :
    electricField (dipolePotential p) x
      = dipoleElectricField (p (x 0 - radius (Fin.tail x : Fin 3 → ℝ)))
        (deriv p (x 0 - radius (Fin.tail x : Fin 3 → ℝ)))
        (deriv (deriv p) (x 0 - radius (Fin.tail x : Fin 3 → ℝ))) (Fin.tail x) := by
  funext i
  have hr : radius (Fin.tail x : Fin 3 → ℝ) ≠ 0 := (radius_pos hx).ne'
  have h00 : ∀ i : Fin 3, partialDeriv 0 (partialDeriv 0 (dipoleWave p i)) x = _ := fun i =>
    partialDeriv_zero_partialDeriv_zero_sphericalWave (contDiff_dipoleProfile hp i) hx
  have hjk : ∀ j k : Fin 3, partialDeriv j.succ (partialDeriv k.succ (dipoleWave p k)) x = _ :=
    fun j k => partialDeriv_succ_partialDeriv_succ_sphericalWave
      (contDiff_dipoleProfile hp k) hx j k
  simp only [electricField, fieldStrength]
  rw [partialDeriv_dipolePotential_succ, partialDeriv_dipolePotential_zero hp hx, h00]
  simp only [hjk, sphericalWave, deriv_dipoleProfile (hp.differentiable two_ne_zero),
    deriv_dipoleProfile (hp.deriv'.differentiable one_ne_zero), dipoleElectricField, dotProduct,
    Fin.sum_univ_three, Fin.tail]
  have hr' : radius (fun i : Fin 3 => x i.succ) ≠ 0 := hr
  fin_cases i <;> simp [Fin.ext_iff] <;> field_simp <;> ring

/-- **The magnetic field of a dipole.** -/
theorem magneticField_dipolePotential (hp : ContDiff ℝ 2 p)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) :
    magneticField (dipolePotential p) x
      = dipoleMagneticField (deriv p (x 0 - radius (Fin.tail x : Fin 3 → ℝ)))
        (deriv (deriv p) (x 0 - radius (Fin.tail x : Fin 3 → ℝ))) (Fin.tail x) := by
  have hr : radius (Fin.tail x : Fin 3 → ℝ) ≠ 0 := (radius_pos hx).ne'
  have hj0 : ∀ j k : Fin 3, partialDeriv j.succ (partialDeriv 0 (dipoleWave p k)) x = _ :=
    fun j k => partialDeriv_succ_partialDeriv_zero_sphericalWave
      (contDiff_dipoleProfile hp k) hx j
  have hF : ∀ j k : Fin 3, fieldStrength (dipolePotential p) x j.succ k.succ
      = partialDeriv k.succ (partialDeriv 0 (dipoleWave p j)) x
        - partialDeriv j.succ (partialDeriv 0 (dipoleWave p k)) x := by
    intro j k
    rw [fieldStrength, partialDeriv_dipolePotential_succ, partialDeriv_dipolePotential_succ]
    ring
  have h32 : fieldStrength (dipolePotential p) x 3 2 = _ := hF 2 1
  have h13 : fieldStrength (dipolePotential p) x 1 3 = _ := hF 0 2
  have h21 : fieldStrength (dipolePotential p) x 2 1 = _ := hF 1 0
  rw [hj0, hj0] at h32 h13 h21
  simp only [deriv_dipoleProfile (hp.differentiable two_ne_zero),
    deriv_dipoleProfile (hp.deriv'.differentiable one_ne_zero)] at h32 h13 h21
  have hr' : radius (fun i : Fin 3 => x i.succ) ≠ 0 := hr
  have s1 : (1 : Fin 3).succ = 2 := rfl
  have s2 : (2 : Fin 3).succ = 3 := rfl
  funext i
  fin_cases i <;>
  · simp [magneticField, h32, h13, h21, dipoleMagneticField, cross_apply, Fin.tail, s1, s2]
    field_simp
    ring

/-- The dipole potential is in the Lorenz gauge. -/
theorem lorenzDivergence_dipolePotential (hp : ContDiff ℝ 3 p)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) : lorenzDivergence (dipolePotential p) x = 0 := by
  have hp2 : ContDiff ℝ 2 p := hp.of_le (by norm_num)
  have hc : ∀ i : Fin 3, partialDeriv 0 (partialDeriv i.succ (dipoleWave p i)) x
      = partialDeriv i.succ (partialDeriv 0 (dipoleWave p i)) x := fun i =>
    partialDeriv_comm_of_contDiffAt (contDiffAt_dipoleWave hp2 i hx) _ _
  have hi : ∀ i : Fin 3, metricSign i.succ = -1 := fun i => by fin_cases i <;> rfl
  have h0 : metricSign 0 = 1 := rfl
  rw [lorenzDivergence, Fin.sum_univ_succ, partialDeriv_dipolePotential_zero hp2 hx]
  simp only [partialDeriv_dipolePotential_succ, hi, h0, hc, one_mul, neg_mul_neg]
  exact neg_add_cancel _

/-- Every derivative of a dipole wave is again annihilated by the wave operator. -/
theorem dalembertian_partialDeriv_dipoleWave (hp : ContDiff ℝ 3 p)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) (i : Fin 3) (κ : Fin 4) :
    dalembertian (partialDeriv κ (dipoleWave p i)) x = 0 := by
  have hp2 : ContDiff ℝ 2 p := hp.of_le (by norm_num)
  set w := dipoleWave p i with hw
  have hw3 : ∀ y : FourVector, (Fin.tail y : Fin 3 → ℝ) ≠ 0 → ContDiffAt ℝ 3 w y :=
    fun y hy => contDiffAt_dipoleWave hp i hy
  have hd : ∀ μ ν : Fin 4, ∀ y : FourVector, (Fin.tail y : Fin 3 → ℝ) ≠ 0 →
      ContDiffAt ℝ 1 (partialDeriv μ (partialDeriv ν w)) y := by
    intro μ ν y hy
    have h1 : ContDiffAt ℝ 2 (partialDeriv ν w) y :=
      ((hw3 y hy).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    exact (h1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have h1 : ∀ μ : Fin 4, partialDeriv μ (partialDeriv μ (partialDeriv κ w)) x
      = partialDeriv κ (partialDeriv μ (partialDeriv μ w)) x := by
    intro μ
    have he : partialDeriv μ (partialDeriv κ w) =ᶠ[𝓝 x] partialDeriv κ (partialDeriv μ w) := by
      filter_upwards [eventually_tail_ne_zero hx] with y hy
      exact partialDeriv_comm_of_contDiffAt ((hw3 y hy).of_le (by norm_num)) μ κ
    rw [partialDeriv_congr_of_eventuallyEq he]
    exact partialDeriv_comm_of_contDiffAt
      (((hw3 x hx).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const) μ κ
  have h0 : partialDeriv κ (dalembertian w) x = 0 := by
    have he : dalembertian w =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_tail_ne_zero hx] with y hy
      have h := wave_sphericalWave (contDiff_dipoleProfile hp2 i) hy
      rw [← dipoleWave.eq_def p i, ← hw] at h
      have hi : ∀ k : Fin 3, metricSign k.succ = -1 := fun k => by fin_cases k <;> rfl
      have hz : metricSign 0 = 1 := rfl
      rw [dalembertian, Fin.sum_univ_succ]
      simp only [hi, hz, one_mul, neg_one_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      exact h
    rw [partialDeriv_congr_of_eventuallyEq he, partialDeriv_const]
  have hdd : ∀ μ : Fin 4, DifferentiableAt ℝ (partialDeriv μ (partialDeriv μ w)) x :=
    fun μ => (hd μ μ x hx).differentiableAt one_ne_zero
  have h2 : dalembertian w = fun y => ∑ μ, metricSign μ * partialDeriv μ (partialDeriv μ w) y :=
    rfl
  rw [h2, partialDeriv_sum fun μ _ => (hdd μ).const_mul _] at h0
  rw [dalembertian, ← h0]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [h1, partialDeriv_const_mul _ (hdd μ)]

/-- **The dipole potential solves Maxwell's equations without sources** away from the dipole. -/
theorem maxwell_dipolePotential (hp : ContDiff ℝ 3 p) (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0)
    (ν : Fin 4) :
    ∑ μ, partialDeriv μ (fun y => fieldStrengthUp (dipolePotential p) y μ ν) x = 0 := by
  have hp2 : ContDiff ℝ 2 p := hp.of_le (by norm_num)
  rw [sum_partialDeriv_fieldStrengthUp_of_lorenz (contDiffAt_dipolePotential hp hx)
    ((eventually_tail_ne_zero hx).mono fun y hy => lorenzDivergence_dipolePotential hp hy)]
  suffices h : dalembertian (fun y => dipolePotential p y ν) x = 0 by rw [h, mul_zero]
  have hd : ∀ (i : Fin 3) (μ κ : Fin 4),
      DifferentiableAt ℝ (partialDeriv μ (partialDeriv κ (dipoleWave p i))) x := by
    intro i μ κ
    have h1 : ContDiffAt ℝ 2 (partialDeriv κ (dipoleWave p i)) x :=
      ((contDiffAt_dipoleWave hp i hx).fderiv_right (m := 2) (by norm_num)).clm_apply
        contDiffAt_const
    exact differentiableAt_partialDeriv_of_contDiffAt h1 μ
  refine Fin.cases ?_ (fun i => ?_) ν
  · have h1 : ∀ μ : Fin 4, partialDeriv μ (partialDeriv μ fun y => dipolePotential p y 0) x
        = -∑ i : Fin 3,
          partialDeriv μ (partialDeriv μ (partialDeriv i.succ (dipoleWave p i))) x := by
      intro μ
      have he : (partialDeriv μ fun y => dipolePotential p y 0) =ᶠ[𝓝 x]
          fun y => -∑ i : Fin 3, partialDeriv μ (partialDeriv i.succ (dipoleWave p i)) y := by
        filter_upwards [eventually_tail_ne_zero hx] with y hy
        exact partialDeriv_dipolePotential_zero hp2 hy μ
      rw [partialDeriv_congr_of_eventuallyEq he, partialDeriv_neg,
        partialDeriv_sum fun i _ => hd i μ i.succ]
    have h2 : ∀ i : Fin 3, ∑ μ, metricSign μ
        * partialDeriv μ (partialDeriv μ (partialDeriv i.succ (dipoleWave p i))) x = 0 :=
      fun i => dalembertian_partialDeriv_dipoleWave hp hx i i.succ
    simp only [dalembertian, h1, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [h2, Finset.sum_const_zero, neg_zero]
  · have h1 : ∀ μ : Fin 4, partialDeriv μ (partialDeriv μ fun y => dipolePotential p y i.succ) x
        = -partialDeriv μ (partialDeriv μ (partialDeriv 0 (dipoleWave p i))) x := by
      intro μ
      have he : (partialDeriv μ fun y => dipolePotential p y i.succ)
          = fun y => -partialDeriv μ (partialDeriv 0 (dipoleWave p i)) y :=
        funext fun y => partialDeriv_dipolePotential_succ μ i
      rw [he, partialDeriv_neg]
    have h2 : ∑ μ, metricSign μ
        * partialDeriv μ (partialDeriv μ (partialDeriv 0 (dipoleWave p i))) x = 0 :=
      dalembertian_partialDeriv_dipoleWave hp hx i 0
    simp only [dalembertian, h1, mul_neg, Finset.sum_neg_distrib, h2, neg_zero]

end PhysicsMath.Electromagnetism.Radiation
