module

public import PhysicsMath.Mathematics.MaximumPrinciple
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.Radius

/-!
# The linear and the dipole potential

The functions `E·x` and `E·x/|x|³` on three-dimensional space, their derivatives, and that they are
harmonic (away from the origin for the second). Pure analysis; no physical assumption is used.

## Main results
- `partialDeriv_dot`, `partialDeriv_dipole`
- `isHarmonicOn_dot`, `isHarmonicOn_dipole`
-/

@[expose] public section

open Filter Matrix
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

theorem hasFDerivAt_dot (E x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ => E ⬝ᵥ y)
      (∑ i, E i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := by
  have h : (fun y : Fin 3 → ℝ => E ⬝ᵥ y)
      = ⇑(∑ i, E i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) := by
    funext y
    simp [dotProduct]
  rw [h]
  exact ContinuousLinearMap.hasFDerivAt _

theorem differentiable_dot (E : Fin 3 → ℝ) :
    Differentiable ℝ fun y : Fin 3 → ℝ => E ⬝ᵥ y :=
  fun x => (hasFDerivAt_dot E x).differentiableAt

theorem contDiff_dot (E : Fin 3 → ℝ) {n : ℕ∞ω} : ContDiff ℝ n fun y : Fin 3 → ℝ => E ⬝ᵥ y :=
  ContDiff.sum fun i _ => contDiff_const.mul (contDiff_pi.1 contDiff_id i)

theorem partialDeriv_dot (E x : Fin 3 → ℝ) (i : Fin 3) :
    partialDeriv i (fun y => E ⬝ᵥ y) x = E i := by
  rw [partialDeriv, (hasFDerivAt_dot E x).fderiv]
  simp [Pi.single_apply]

variable {x : Fin 3 → ℝ}

private theorem differentiableAt_radiusSq_rpow (hx : x ≠ 0) (p : ℝ) :
    DifferentiableAt ℝ (fun y : Fin 3 → ℝ => radiusSq y ^ p) x :=
  (contDiffAt_radiusSq_rpow hx p (n := 1)).differentiableAt one_ne_zero

/-- The radial part: `|x|² ⋅ (|x|²)^(p-1) = (|x|²)^p`. -/
private theorem sum_sq_mul_rpow (hx : x ≠ 0) (p : ℝ) :
    ∑ i, x i ^ 2 * radiusSq x ^ (p - 1) = radiusSq x ^ p := by
  rw [← Finset.sum_mul, ← radiusSq, mul_comm, ← Real.rpow_add_one (radiusSq_pos hx).ne',
    sub_add_cancel]

/-- The dipole potential `E·x/|x|³` has the gradient `E/|x|³ - 3 (E·x) x/|x|⁵`. -/
theorem partialDeriv_dipole (E : Fin 3 → ℝ) (hx : x ≠ 0) (i : Fin 3) :
    partialDeriv i (fun y => (E ⬝ᵥ y) * radiusSq y ^ (-(3 / 2) : ℝ)) x
      = E i * radiusSq x ^ (-(3 / 2) : ℝ)
        - 3 * (E ⬝ᵥ x) * (x i * radiusSq x ^ (-(5 / 2) : ℝ)) := by
  have he : (-(3 / 2) : ℝ) - 1 = -(5 / 2) := by norm_num
  rw [partialDeriv_mul (differentiable_dot E x) (differentiableAt_radiusSq_rpow hx _),
    partialDeriv_dot, partialDeriv_radiusSq_rpow hx, he]
  ring

theorem isHarmonicOn_dot (E : Fin 3 → ℝ) (U : Set (Fin 3 → ℝ)) :
    IsHarmonicOn (fun y => E ⬝ᵥ y) U := by
  refine ⟨(contDiff_dot E).contDiffOn, fun x _ => ?_⟩
  have h : ∀ i : Fin 3, partialDeriv i (fun y : Fin 3 → ℝ => E ⬝ᵥ y) = fun _ => E i := fun i =>
    funext fun y => partialDeriv_dot E y i
  simp [laplacian, h]

theorem isHarmonicOn_dipole (E : Fin 3 → ℝ) {U : Set (Fin 3 → ℝ)} (hU : (0 : Fin 3 → ℝ) ∉ U) :
    IsHarmonicOn (fun y => (E ⬝ᵥ y) * radiusSq y ^ (-(3 / 2) : ℝ)) U := by
  have hne : ∀ x ∈ U, x ≠ 0 := fun x hx h => hU (h ▸ hx)
  refine ⟨fun x hx => ((contDiff_dot E).contDiffAt.mul
    (contDiffAt_radiusSq_rpow (hne x hx) _)).contDiffWithinAt, fun x hxU => ?_⟩
  have hx := hne x hxU
  have h5 : (-(5 / 2) : ℝ) - 1 = -(7 / 2) := by norm_num
  have h2 : ∀ i : Fin 3,
      partialDeriv i (partialDeriv i fun y => (E ⬝ᵥ y) * radiusSq y ^ (-(3 / 2) : ℝ)) x
      = -6 * (E i * x i) * radiusSq x ^ (-(5 / 2) : ℝ)
        - 3 * (E ⬝ᵥ x) * radiusSq x ^ (-(5 / 2) : ℝ)
        + 15 * (E ⬝ᵥ x) * (x i ^ 2 * radiusSq x ^ (-(5 / 2) - 1 : ℝ)) := by
    intro i
    have he : (partialDeriv i fun y => (E ⬝ᵥ y) * radiusSq y ^ (-(3 / 2) : ℝ))
        =ᶠ[𝓝 x] fun y => E i * radiusSq y ^ (-(3 / 2) : ℝ)
          - 3 * (E ⬝ᵥ y) * (y i * radiusSq y ^ (-(5 / 2) : ℝ)) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact partialDeriv_dipole E hy i
    have hA : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => E i * radiusSq y ^ (-(3 / 2) : ℝ)) x :=
      (differentiableAt_radiusSq_rpow hx _).const_mul _
    have hB : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => 3 * (E ⬝ᵥ y)) x :=
      (differentiable_dot E x).const_mul _
    have hyi : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y i) x := differentiableAt_apply i x
    have hC : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y i * radiusSq y ^ (-(5 / 2) : ℝ)) x :=
      hyi.mul (differentiableAt_radiusSq_rpow hx _)
    have he3 : (-(3 / 2) : ℝ) - 1 = -(5 / 2) := by norm_num
    have hBC : DifferentiableAt ℝ
        (fun y : Fin 3 → ℝ => 3 * (E ⬝ᵥ y) * (y i * radiusSq y ^ (-(5 / 2) : ℝ))) x :=
      hB.mul hC
    rw [partialDeriv_congr_of_eventuallyEq he, partialDeriv_sub hA hBC,
      partialDeriv_const_mul _ (differentiableAt_radiusSq_rpow hx _),
      partialDeriv_mul hB hC, partialDeriv_const_mul _ (differentiable_dot E x),
      partialDeriv_mul hyi (differentiableAt_radiusSq_rpow hx _), partialDeriv_dot,
      partialDeriv_radiusSq_rpow hx, partialDeriv_radiusSq_rpow hx, partialDeriv_coord, he3,
      Pi.single_eq_same]
    ring
  simp only [laplacian, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  have hs := sum_sq_mul_rpow hx (-(5 / 2))
  rw [← Finset.sum_mul] at hs
  have hE : ∑ i, E i * x i = E ⬝ᵥ x := by simp only [dotProduct]
  rw [hs, hE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end PhysicsMath.Mathematics
