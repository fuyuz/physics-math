module

public import PhysicsMath.Mathematics.ConservationLaw
public import PhysicsMath.Mathematics.DeterminantRows
public import PhysicsMath.ParticlePhysics.Skyrmions.EnergyBound

/-!
# The baryon number does not change

The baryon current `B^μ ∝ ε^{μνκλ} tr (L_ν L_κ L_λ)`, `L = U† ∂U`, of a field that depends on time
is conserved identically, without any equation of motion: `∂_μ B^μ = 0` for every twice
continuously differentiable field with values in `SU(2)`. In terms of `φ = (σ, π)`,

  `B^μ = -(1/2π²) (-1)^μ det (φ, ∂_a φ, ∂_b φ, ∂_c φ)`

with `a < b < c` the three indices other than `μ`. The derivative has two parts: the second
derivatives of `φ` cancel in pairs, and four derivatives `∂_μ φ` are linearly dependent because they
are all tangent to the three-sphere. Hence `B = ∫ B⁰ d³x` is constant in time for fields that are
constant in space outside of a ball. This is the integer of Skyrme.

## Physical assumptions
Those of `Energy.lean`; no equation of motion is used.

## Main definitions
- `baryonCurrent φ μ`

## Main results
- `baryonCurrent_eq_trace`
- `sum_partialDeriv_baryonCurrent`: `∂_μ B^μ = 0`
- `baryonNumber_slice_eq_integral`, `baryonCurrent_eq_zero_of_eventuallyEq_const`
- `baryonNumber_slice_eq`: `B` is constant in time

## Not covered
That `B` of a smooth field that is constant far away is an integer (the degree of a map of the
three-sphere).

## References
- T. H. R. Skyrme, *A non-linear field theory*, Proc. R. Soc. Lond. A **260**, 127 (1961)
- D. Finkelstein, J. Rubinstein, *Connection between spin, statistics, and kinks*,
  J. Math. Phys. **9**, 1762 (1968)
- E. Witten, *Current algebra, baryons, and quark confinement*, Nucl. Phys. B **223**, 433 (1983)
-/

@[expose] public section

open MeasureTheory Set Filter Metric Matrix Complex PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.ChiralSymmetry
open scoped ContDiff Topology Real

namespace PhysicsMath.ParticlePhysics.Skyrmions

variable {φ : (Fin 4 → ℝ) → Fin 4 → ℝ}

/-- The matrix with the rows `φ`, `∂_a φ`, `∂_b φ`, `∂_c φ`, where `a < b < c` are the indices
other than `μ`. -/
noncomputable def baryonRows (φ : (Fin 4 → ℝ) → Fin 4 → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (φ x) fun i => partialDeriv (μ.succAbove i) φ x)

/-- **The baryon current** `B^μ` of a field on space and time; `x 0` is the time. -/
noncomputable def baryonCurrent (φ : (Fin 4 → ℝ) → Fin 4 → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  -(1 / (2 * π ^ 2)) * (-1) ^ (μ : ℕ) * (baryonRows φ μ x).det

/-- **The current as the trace** of `L_a L_b L_c`, `L = U†∂U`. -/
theorem baryonCurrent_eq_trace {x : Fin 4 → ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hu : ∀ x, φ x ⬝ᵥ φ x = 1) (μ : Fin 4) :
    let L := fun i : Fin 3 =>
      (sigmaMatrix (φ x))ᴴ * sigmaMatrix (partialDeriv (μ.succAbove i) φ x)
    baryonCurrent φ μ x = -(1 / (4 * π ^ 2)) * (-1) ^ (μ : ℕ) * (L 0 * L 1 * L 2).trace.re := by
  intro L
  set J := frameCoefficients (φ x) fun i => partialDeriv (μ.succAbove i) φ x with hJ
  have hL : ∀ i, L i = I • sigmaDot (J i) := by
    intro i
    simp only [L]
    rw [conjTranspose_sigmaMatrix_mul, dotProduct_partialDeriv_eq_zero_of_const hφ hu, ofReal_zero,
      zero_smul, zero_add]
    rfl
  have htr : ∀ J : Matrix (Fin 3) (Fin 3) ℝ,
      (I • sigmaDot (J 0) * (I • sigmaDot (J 1)) * (I • sigmaDot (J 2))).trace.re
        = 2 * J.det := by
    intro J
    rw [det_fin_three]
    simp only [sigmaDot_eq_of, trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [hL, hL, hL, htr, baryonCurrent, baryonRows, hJ, det_frameCoefficients (hu x)]
  ring

/-- The determinant of the matrix with the rows `a`, `b`, `c`, `d`. -/
private def det4 (a b c d : Fin 4 → ℝ) : ℝ := (Matrix.of ![a, b, c, d]).det

private theorem det4_eq (a b c d : Fin 4 → ℝ) :
    det4 a b c d
      = a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1)
          + b 3 * (c 1 * d 2 - c 2 * d 1))
      - a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 0 * d 3 - c 3 * d 0)
          + b 3 * (c 0 * d 2 - c 2 * d 0))
      + a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0)
          + b 3 * (c 0 * d 1 - c 1 * d 0))
      - a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) - b 1 * (c 0 * d 2 - c 2 * d 0)
          + b 2 * (c 0 * d 1 - c 1 * d 0)) := by
  rw [det4, det_succ_row_zero]
  simp [Fin.sum_univ_four, det_fin_three, Fin.succAbove, Fin.ext_iff]
  ring

private theorem sum_det_updateRow (v v' a b c a' b' c' : Fin 4 → ℝ) :
    ∑ i, ((Matrix.of ![v, a, b, c]).updateRow i (Matrix.of ![v', a', b', c'] i)).det
      = det4 v' a b c + det4 v a' b c + det4 v a b' c + det4 v a b c' := by
  have h0 : (Matrix.of ![v, a, b, c]).updateRow 0 v' = Matrix.of ![v', a, b, c] :=
    Matrix.ext fun i j => by fin_cases i <;> rfl
  have h1 : (Matrix.of ![v, a, b, c]).updateRow 1 a' = Matrix.of ![v, a', b, c] :=
    Matrix.ext fun i j => by fin_cases i <;> rfl
  have h2 : (Matrix.of ![v, a, b, c]).updateRow 2 b' = Matrix.of ![v, a, b', c] :=
    Matrix.ext fun i j => by fin_cases i <;> rfl
  have h3 : (Matrix.of ![v, a, b, c]).updateRow 3 c' = Matrix.of ![v, a, b, c'] :=
    Matrix.ext fun i j => by fin_cases i <;> rfl
  have e3 : Matrix.of ![v', a', b', c'] 3 = c' := rfl
  have e2 : Matrix.of ![v', a', b', c'] 2 = b' := rfl
  have e1 : Matrix.of ![v', a', b', c'] 1 = a' := rfl
  have e0 : Matrix.of ![v', a', b', c'] 0 = v' := rfl
  rw [Fin.sum_univ_four, e0, e1, e2, e3, h0, h1, h2, h3]
  simp only [det4]

/-- The identity behind the conservation: `v ≠ 0`, `p μ` vectors orthogonal to `v`, `q μ ν` the
symmetric second derivatives. -/
private theorem sum_det_updateRow_eq_zero {v : Fin 4 → ℝ} {p : Fin 4 → Fin 4 → ℝ}
    {q : Fin 4 → Fin 4 → Fin 4 → ℝ} (hv : v ≠ 0) (hp : ∀ μ, v ⬝ᵥ p μ = 0)
    (hq : ∀ μ ν, q μ ν = q ν μ) :
    ∑ μ : Fin 4, (-1) ^ (μ : ℕ) * ∑ i,
      ((Matrix.of (Fin.cons v fun k => p (μ.succAbove k))).updateRow i
        (Matrix.of (Fin.cons (p μ) fun k => q μ (μ.succAbove k)) i)).det = 0 := by
  -- four tangent vectors are linearly dependent
  have h0 : ∀ a b c d, det4 (p a) (p b) (p c) (p d) = 0 := by
    intro a b c d
    refine exists_mulVec_eq_zero_iff.1 ⟨v, hv, funext fun i => ?_⟩
    change _ ⬝ᵥ v = 0
    rw [dotProduct_comm]
    fin_cases i <;> exact hp _
  have e : ∀ (f : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ a b c : Fin 4), μ.succAbove 0 = a →
      μ.succAbove 1 = b → μ.succAbove 2 = c →
      (Fin.cons x fun k => f (μ.succAbove k) : Fin 4 → Fin 4 → ℝ) = ![x, f a, f b, f c] := by
    intro f x μ a b c ha hb hc
    funext k
    fin_cases k
    · rfl
    · exact congrArg f ha
    · exact congrArg f hb
    · exact congrArg f hc
  rw [Fin.sum_univ_four,
    e p v 0 1 2 3 rfl rfl rfl, e (q 0) (p 0) 0 1 2 3 rfl rfl rfl,
    e p v 1 0 2 3 rfl rfl rfl, e (q 1) (p 1) 1 0 2 3 rfl rfl rfl,
    e p v 2 0 1 3 rfl rfl rfl, e (q 2) (p 2) 2 0 1 3 rfl rfl rfl,
    e p v 3 0 1 2 rfl rfl rfl, e (q 3) (p 3) 3 0 1 2 rfl rfl rfl]
  rw [sum_det_updateRow v (p 0), sum_det_updateRow v (p 1), sum_det_updateRow v (p 2),
    sum_det_updateRow v (p 3)]
  simp only [h0, zero_add, hq 1 0, hq 2 0, hq 2 1, hq 3 0, hq 3 1, hq 3 2]
  simp only [det4_eq, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

private theorem contDiff_baryonRows_apply (hφ : ContDiff ℝ 2 φ) (μ i j : Fin 4) :
    ContDiff ℝ 1 fun x => baryonRows φ μ x i j := by
  refine Fin.cases ?_ (fun k => ?_) i
  · exact contDiff_pi.1 (hφ.of_le one_le_two) j
  · exact contDiff_pi.1 (contDiff_partialDeriv (n := 1) hφ) j

theorem contDiff_baryonCurrent (hφ : ContDiff ℝ 2 φ) (μ : Fin 4) :
    ContDiff ℝ 1 (baryonCurrent φ μ) :=
  contDiff_const.mul (contDiff_det_of_entries (contDiff_baryonRows_apply hφ μ))

/-- **The baryon current is conserved identically**: `∂_μ B^μ = 0` for every `C²` field with
values in the three-sphere. -/
theorem sum_partialDeriv_baryonCurrent (hφ : ContDiff ℝ 2 φ) (hu : ∀ x, φ x ⬝ᵥ φ x = 1)
    (x : Fin 4 → ℝ) : ∑ μ, partialDeriv μ (baryonCurrent φ μ) x = 0 := by
  have hd : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have hp : ∀ ν, Differentiable ℝ (partialDeriv ν φ) := fun ν =>
    (contDiff_partialDeriv (n := 1) hφ).differentiable one_ne_zero
  have hD : ∀ μ, partialDeriv μ (baryonCurrent φ μ) x
      = -(1 / (2 * π ^ 2)) * ((-1) ^ (μ : ℕ) * ∑ i, ((baryonRows φ μ x).updateRow i
        (Matrix.of (Fin.cons (partialDeriv μ φ x)
          fun k => partialDeriv μ (partialDeriv (μ.succAbove k) φ) x) i)).det) := by
    intro μ
    have h0 : x + (0 : ℝ) • (Pi.single μ 1 : Fin 4 → ℝ) = x := by simp
    have hM := hasDerivAt_det_updateRow (t := 0)
      (M := fun s => baryonRows φ μ (x + s • Pi.single μ 1))
      (M' := Matrix.of (Fin.cons (partialDeriv μ φ x)
        fun k => partialDeriv μ (partialDeriv (μ.succAbove k) φ) x)) fun i j => by
        refine Fin.cases ?_ (fun k => ?_) i
        · exact hasDerivAt_pi.1 (hasDerivAt_line_partialDeriv_zero (hd x) μ) j
        · exact hasDerivAt_pi.1 (hasDerivAt_line_partialDeriv_zero (hp _ x) μ) j
    rw [h0] at hM
    have h1 := hasDerivAt_line_partialDeriv_zero
      ((contDiff_baryonCurrent hφ μ).differentiable one_ne_zero x) μ
    rw [h1.unique (hM.const_mul (-(1 / (2 * π ^ 2)) * (-1) ^ (μ : ℕ)))]
    ring
  simp only [hD, ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  refine sum_det_updateRow_eq_zero (v := φ x) (p := fun μ => partialDeriv μ φ x)
    (q := fun μ ν => partialDeriv μ (partialDeriv ν φ) x) (fun h => ?_)
    (dotProduct_partialDeriv_eq_zero_of_const (hd x) hu) fun μ ν => partialDeriv_comm hφ μ ν x
  have := hu x
  rw [h, zero_dotProduct] at this
  exact zero_ne_one this

/-! ### The baryon number is constant in time -/

/-- The baryon number at the time `t` is the integral of `B⁰`. -/
theorem baryonNumber_slice_eq_integral (hφ : Differentiable ℝ φ) (hu : ∀ x, φ x ⬝ᵥ φ x = 1)
    (t : ℝ) : baryonNumber (fun y => φ (Fin.cons t y))
      = ∫ y : Fin 3 → ℝ, baryonCurrent φ 0 (Fin.cons t y) := by
  rw [baryonNumber, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h : ∀ j, partialDeriv j (fun y => φ (Fin.cons t y)) y
      = partialDeriv j.succ φ (Fin.cons t y) := fun j => partialDeriv_comp_cons (hφ _) j
  simp only [baryonCurrent, baryonRows, Fin.val_zero, pow_zero, mul_one, skyrmeCurrent,
    det_frameCoefficients (hu _), h, Fin.succAbove_zero]

/-- Where the field is constant in space near a point, all components of the current vanish. -/
theorem baryonCurrent_eq_zero_of_eventuallyEq_const {t : ℝ} {y : Fin 3 → ℝ} {c : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ (Fin.cons t y))
    (h : (fun w => φ (Fin.cons t w)) =ᶠ[𝓝 y] fun _ => c) (μ : Fin 4) :
    baryonCurrent φ μ (Fin.cons t y) = 0 := by
  have hs : ∀ j : Fin 3, partialDeriv j.succ φ (Fin.cons t y) = 0 := by
    intro j
    rw [← partialDeriv_comp_cons hφ j, partialDeriv, h.fderiv_eq]
    simp
  -- the last of the three indices other than `μ` is a direction of space
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (show μ.succAbove 2 ≠ 0 by fin_cases μ <;> decide)
  refine mul_eq_zero_of_right _ (det_eq_zero_of_row_eq_zero (Fin.succ 2) fun k => ?_)
  simp only [baryonRows, of_apply, Fin.cons_succ, ← hj, hs, Pi.zero_apply]

/-- **The baryon number is constant in time** for a `C²` field with values in the three-sphere
that at each time is constant in space outside of the ball of radius `R`. -/
theorem baryonNumber_slice_eq (hφ : ContDiff ℝ 2 φ) (hu : ∀ x, φ x ⬝ᵥ φ x = 1) {R : ℝ}
    {c : ℝ → Fin 4 → ℝ} (hc : ∀ t, ∀ y : Fin 3 → ℝ, R < ‖y‖ → φ (Fin.cons t y) = c t)
    (t t' : ℝ) :
    baryonNumber (fun y => φ (Fin.cons t y)) = baryonNumber (fun y => φ (Fin.cons t' y)) := by
  have hd : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  rw [baryonNumber_slice_eq_integral hd hu, baryonNumber_slice_eq_integral hd hu]
  refine integral_eq_of_sum_partialDeriv_eq_zero (contDiff_baryonCurrent hφ)
    (sum_partialDeriv_baryonCurrent hφ hu) (isCompact_closedBall (0 : Fin 3 → ℝ) R)
    (fun s y hy μ => ?_) t t'
  have hy' : R < ‖y‖ := by simpa using hy
  refine baryonCurrent_eq_zero_of_eventuallyEq_const (c := c s) (hd _) ?_ μ
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy'] with w hw
  exact hc s w hw

end PhysicsMath.ParticlePhysics.Skyrmions
