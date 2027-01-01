module

public import PhysicsMath.Mathematics.CompactParametricDeriv
public import PhysicsMath.Mathematics.DeterminantRows
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.ParticlePhysics.Skyrmions.Energy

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

Two fields far apart, each equal to `1` where the other one is not: for the product `U₁ U₂` the
energies and the baryon numbers add up.

## Physical assumptions
Those of `Energy.lean`; no equation of motion is used.

## Main definitions
- `baryonCurrent φ μ`
- `pionProduct φ₁ φ₂`: the field `U₁ U₂`

## Main results
- `baryonCurrent_eq_trace`
- `sum_partialDeriv_baryonCurrent`: `∂_μ B^μ = 0`
- `baryonNumber_slice_eq`: `B` is constant in time
- `energy_and_baryonNumber_pionProduct`, `energy_and_baryonNumber_pionProduct_translate`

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

private theorem dotProduct_partialDeriv_of_unit (hφ : Differentiable ℝ φ)
    (hu : ∀ x, φ x ⬝ᵥ φ x = 1) (x : Fin 4 → ℝ) (μ : Fin 4) :
    φ x ⬝ᵥ partialDeriv μ φ x = 0 := by
  have hd := hasDerivAt_line_partialDeriv_zero (hφ x) μ
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (hasDerivAt_pi.1 hd k).fun_mul (hasDerivAt_pi.1 hd k)
  have e : (fun s : ℝ => ∑ k : Fin 4, φ (x + s • Pi.single μ 1) k * φ (x + s • Pi.single μ 1) k)
      = fun _ => 1 := funext fun s => hu _
  rw [e] at h1
  have h2 := h1.unique (hasDerivAt_const 0 1)
  simp only [zero_smul, add_zero, mul_comm (partialDeriv μ φ x _), Finset.sum_add_distrib] at h2
  rw [dotProduct]
  linarith

/-- **The current as the trace** of `L_a L_b L_c`, `L = U†∂U`. -/
theorem baryonCurrent_eq_trace (hφ : Differentiable ℝ φ) (hu : ∀ x, φ x ⬝ᵥ φ x = 1)
    (μ : Fin 4) (x : Fin 4 → ℝ) :
    let L := fun i : Fin 3 =>
      (sigmaMatrix (φ x))ᴴ * sigmaMatrix (partialDeriv (μ.succAbove i) φ x)
    baryonCurrent φ μ x = -(1 / (4 * π ^ 2)) * (-1) ^ (μ : ℕ) * (L 0 * L 1 * L 2).trace.re := by
  intro L
  set J := frameCoefficients (φ x) fun i => partialDeriv (μ.succAbove i) φ x with hJ
  have hL : ∀ i, L i = I • sigmaDot (J i) := by
    intro i
    simp only [L]
    rw [conjTranspose_sigmaMatrix_mul, dotProduct_partialDeriv_of_unit hφ hu, ofReal_zero,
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
    (dotProduct_partialDeriv_of_unit hd hu x) fun μ ν => partialDeriv_comm hφ μ ν x
  have := hu x
  rw [h, zero_dotProduct] at this
  exact zero_ne_one this

/-! ### The baryon number is constant in time -/

private theorem contDiff_cons {n : ℕ∞ω} :
    ContDiff ℝ n fun p : ℝ × (Fin 3 → ℝ) => (Fin.cons p.1 p.2 : Fin 4 → ℝ) := by
  refine contDiff_pi.2 fun μ => ?_
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact contDiff_fst
  · exact (contDiff_pi.1 contDiff_id i).comp contDiff_snd

private theorem isPionField_slice (hφ : ContDiff ℝ 2 φ) (hu : ∀ x, φ x ⬝ᵥ φ x = 1) (t : ℝ) :
    IsPionField fun y => φ (Fin.cons t y) :=
  ⟨(hφ.of_le one_le_two).comp (contDiff_cons.comp (contDiff_prodMk_right t)), fun _ => hu _⟩

/-- The baryon number at the time `t` is the integral of `B⁰`. -/
theorem baryonNumber_slice_eq_integral (hφ : ContDiff ℝ 2 φ) (hu : ∀ x, φ x ⬝ᵥ φ x = 1)
    (t : ℝ) : baryonNumber (fun y => φ (Fin.cons t y))
      = ∫ y : Fin 3 → ℝ, baryonCurrent φ 0 (Fin.cons t y) := by
  rw [baryonNumber, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h : ∀ j, partialDeriv j (fun y => φ (Fin.cons t y)) y
      = partialDeriv j.succ φ (Fin.cons t y) := fun j =>
    partialDeriv_comp_cons (hφ.differentiable two_ne_zero _) j
  simp only [baryonCurrent, baryonRows, Fin.val_zero, pow_zero, mul_one,
    (isPionField_slice hφ hu t).det_current, h, Fin.succAbove_zero]

/-- **The baryon number is constant in time** for a `C²` field with values in the three-sphere
that at each time is constant in space outside of the ball of radius `R`. -/
theorem baryonNumber_slice_eq (hφ : ContDiff ℝ 2 φ) (hu : ∀ x, φ x ⬝ᵥ φ x = 1) {R : ℝ}
    {c : ℝ → Fin 4 → ℝ} (hc : ∀ t, ∀ y : Fin 3 → ℝ, R < ‖y‖ → φ (Fin.cons t y) = c t)
    (t t' : ℝ) :
    baryonNumber (fun y => φ (Fin.cons t y)) = baryonNumber (fun y => φ (Fin.cons t' y)) := by
  set K : Set (Fin 3 → ℝ) := closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hvan : ∀ t, ∀ y ∉ K, ∀ μ, baryonCurrent φ μ (Fin.cons t y) = 0 := by
    intro t y hy μ
    have hy' : R < ‖y‖ := by simpa [K] using hy
    have hs : ∀ j : Fin 3, partialDeriv j.succ φ (Fin.cons t y) = 0 := by
      intro j
      rw [← partialDeriv_comp_cons (hφ.differentiable two_ne_zero _) j]
      have h : (fun w => φ (Fin.cons t w)) =ᶠ[𝓝 y] fun _ => c t := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy'] with w hw
        exact hc t w hw
      rw [partialDeriv, h.fderiv_eq]
      simp
    have hrow : ∃ i : Fin 3, ∃ j : Fin 3, μ.succAbove i = j.succ := by
      fin_cases μ
      · exact ⟨0, 0, rfl⟩
      · exact ⟨1, 1, rfl⟩
      · exact ⟨1, 0, rfl⟩
      · exact ⟨1, 0, rfl⟩
    obtain ⟨i, j, h⟩ := hrow
    refine mul_eq_zero_of_right _ (det_eq_zero_of_row_eq_zero i.succ fun k => ?_)
    change partialDeriv (μ.succAbove i) φ (Fin.cons t y) k = 0
    rw [h, hs]
    rfl
  have hcd : ∀ μ, ContDiff ℝ 1 fun p : ℝ × (Fin 3 → ℝ) =>
      baryonCurrent φ μ (Fin.cons p.1 p.2) :=
    fun μ => ContDiff.comp (g := baryonCurrent φ μ)
      (f := fun p : ℝ × (Fin 3 → ℝ) => (Fin.cons p.1 p.2 : Fin 4 → ℝ))
      (contDiff_baryonCurrent hφ μ) contDiff_cons
  have hsl : ∀ t μ, ContDiff ℝ 1 fun y : Fin 3 → ℝ => baryonCurrent φ μ (Fin.cons t y) :=
    fun t μ => ContDiff.comp (g := fun p : ℝ × (Fin 3 → ℝ) => baryonCurrent φ μ (Fin.cons p.1 p.2))
      (f := fun y : Fin 3 → ℝ => (t, y)) (hcd μ) (contDiff_prodMk_right t)
  have hsupp : ∀ t μ, HasCompactSupport fun y : Fin 3 → ℝ => baryonCurrent φ μ (Fin.cons t y) :=
    fun t μ => HasCompactSupport.intro hK fun y hy => hvan t y hy μ
  have hderiv : ∀ t, HasDerivAt
      (fun s => ∫ y : Fin 3 → ℝ, baryonCurrent φ 0 (Fin.cons s y)) 0 t := by
    intro t
    have h := hasDerivAt_integral_prod (μ := volume) (hcd 0) hK (t := t) one_pos
      fun s _ y hy => hvan s y hy 0
    refine h.congr_deriv ?_
    have e : ∀ y : Fin 3 → ℝ, fderiv ℝ (fun p : ℝ × (Fin 3 → ℝ) =>
          baryonCurrent φ 0 (Fin.cons p.1 p.2)) (t, y) (1, 0)
        = -∑ k : Fin 3, partialDeriv k (fun w => baryonCurrent φ k.succ (Fin.cons t w)) y := by
      intro y
      have hB : ∀ μ, DifferentiableAt ℝ (baryonCurrent φ μ) (Fin.cons t y) := fun μ =>
        (contDiff_baryonCurrent hφ μ).differentiable one_ne_zero _
      have h0 : fderiv ℝ (fun p : ℝ × (Fin 3 → ℝ) =>
            baryonCurrent φ 0 (Fin.cons p.1 p.2)) (t, y) (1, 0)
          = partialDeriv 0 (baryonCurrent φ 0) (Fin.cons t y) := by
        have h1 : HasDerivAt (fun s : ℝ => baryonCurrent φ 0 (Fin.cons s y))
            (fderiv ℝ (fun p : ℝ × (Fin 3 → ℝ) =>
              baryonCurrent φ 0 (Fin.cons p.1 p.2)) (t, y) (1, 0)) t :=
          HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, y))
            (l := fun p : ℝ × (Fin 3 → ℝ) => baryonCurrent φ 0 (Fin.cons p.1 p.2)) t
            (((hcd 0).differentiable one_ne_zero (t, y)).hasFDerivAt)
            ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
        have hline : ∀ s : ℝ, (Fin.cons t y : Fin 4 → ℝ) + (s - t) • Pi.single 0 1
            = Fin.cons s y := by
          intro s
          funext μ
          refine Fin.cases ?_ (fun i => ?_) μ
          · simp
          · simp [Fin.succ_ne_zero]
        have hline0 : (Fin.cons t y : Fin 4 → ℝ) + (t - t) • Pi.single 0 1 = Fin.cons t y :=
          hline t
        have h2 := (hasDerivAt_line_partialDeriv (f := baryonCurrent φ 0) (x := Fin.cons t y)
          (i := 0) (t := t - t) (by rw [hline0]; exact hB 0)).comp_sub_const t t
        rw [hline0] at h2
        simp only [hline] at h2
        exact h1.unique h2
      have h2 := sum_partialDeriv_baryonCurrent hφ hu (Fin.cons t y)
      rw [Fin.sum_univ_succ] at h2
      have h3 : ∀ k : Fin 3, partialDeriv k (fun w => baryonCurrent φ k.succ (Fin.cons t w)) y
          = partialDeriv k.succ (baryonCurrent φ k.succ) (Fin.cons t y) := fun k =>
        partialDeriv_comp_cons (hB _) k
      rw [h0, eq_neg_iff_add_eq_zero]
      simp only [h3]
      exact h2
    have hi : ∀ k : Fin 3, Integrable fun y : Fin 3 → ℝ =>
        partialDeriv k (fun w => baryonCurrent φ k.succ (Fin.cons t w)) y := fun k =>
      (continuous_partialDeriv (hsl t _)).integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv (hsupp t _))
    simp only [e]
    rw [integral_neg, integral_finsetSum _ fun k _ => hi k,
      Finset.sum_eq_zero fun k _ => integral_partialDeriv_eq_zero (hsl t _) (hsupp t _) k,
      neg_zero]
  rw [baryonNumber_slice_eq_integral hφ hu, baryonNumber_slice_eq_integral hφ hu]
  exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t t'

/-! ### Two fields far apart -/

variable {φ₁ φ₂ : (Fin 3 → ℝ) → Fin 4 → ℝ}

/-- The field of the product `U₁ U₂`. -/
noncomputable def pionProduct (φ₁ φ₂ : (Fin 3 → ℝ) → Fin 4 → ℝ) (x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  fieldOfMatrix (sigmaMatrix (φ₁ x) * sigmaMatrix (φ₂ x))

private theorem skyrmeCurrent_congr {ψ χ : (Fin 3 → ℝ) → Fin 4 → ℝ} {x : Fin 3 → ℝ}
    (h : ψ =ᶠ[𝓝 x] χ) : skyrmeCurrent ψ x = skyrmeCurrent χ x := by
  simp only [skyrmeCurrent, partialDeriv, h.fderiv_eq, h.eq_of_nhds]

private theorem skyrmeCurrent_of_eventually_vacuum {ψ : (Fin 3 → ℝ) → Fin 4 → ℝ}
    {x : Fin 3 → ℝ} (h : ψ =ᶠ[𝓝 x] fun _ => Pi.single 0 1) : skyrmeCurrent ψ x = 0 := by
  rw [skyrmeCurrent_congr h]
  ext i a
  simp [skyrmeCurrent, frameCoefficients]

private theorem pionProduct_eventually {x : Fin 3 → ℝ}
    (h : φ₁ =ᶠ[𝓝 x] fun _ => Pi.single 0 1) : pionProduct φ₁ φ₂ =ᶠ[𝓝 x] φ₂ := by
  filter_upwards [h] with y hy
  rw [pionProduct, hy, sigmaMatrix_single_zero, Matrix.one_mul, fieldOfMatrix_sigmaMatrix]

private theorem pionProduct_eventually' {x : Fin 3 → ℝ}
    (h : φ₂ =ᶠ[𝓝 x] fun _ => Pi.single 0 1) : pionProduct φ₁ φ₂ =ᶠ[𝓝 x] φ₁ := by
  filter_upwards [h] with y hy
  rw [pionProduct, hy, sigmaMatrix_single_zero, Matrix.mul_one, fieldOfMatrix_sigmaMatrix]

/-- **Two fields far apart**: if near every point one of `U₁`, `U₂` equals `1`, then `U₁ U₂` is a
pion field whose energy and baryon number are the sums of those of the two. -/
theorem energy_and_baryonNumber_pionProduct (h₁ : IsPionField φ₁) (h₂ : IsPionField φ₂)
    (hsep : ∀ x, (φ₁ =ᶠ[𝓝 x] fun _ => Pi.single 0 1) ∨ φ₂ =ᶠ[𝓝 x] fun _ => Pi.single 0 1)
    (i₁ : Integrable (skyrmeDensity φ₁)) (i₂ : Integrable (skyrmeDensity φ₂)) :
    IsPionField (pionProduct φ₁ φ₂)
      ∧ ∫ x, skyrmeDensity (pionProduct φ₁ φ₂) x
        = (∫ x, skyrmeDensity φ₁ x) + ∫ x, skyrmeDensity φ₂ x
      ∧ baryonNumber (pionProduct φ₁ φ₂) = baryonNumber φ₁ + baryonNumber φ₂ := by
  have hJ : ∀ x, (skyrmeCurrent φ₁ x = 0 ∧ skyrmeCurrent (pionProduct φ₁ φ₂) x
        = skyrmeCurrent φ₂ x)
      ∨ (skyrmeCurrent φ₂ x = 0 ∧ skyrmeCurrent (pionProduct φ₁ φ₂) x = skyrmeCurrent φ₁ x) :=
    fun x => (hsep x).imp
      (fun h => ⟨skyrmeCurrent_of_eventually_vacuum h,
        skyrmeCurrent_congr (pionProduct_eventually h)⟩)
      fun h => ⟨skyrmeCurrent_of_eventually_vacuum h,
        skyrmeCurrent_congr (pionProduct_eventually' h)⟩
  have hadd : ∀ (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ), F 0 = 0 → ∀ x,
      F (skyrmeCurrent (pionProduct φ₁ φ₂) x)
        = F (skyrmeCurrent φ₁ x) + F (skyrmeCurrent φ₂ x) := by
    intro F hF x
    rcases hJ x with ⟨h0, h⟩ | ⟨h0, h⟩
    · rw [h, h0, hF, zero_add]
    · rw [h, h0, hF, add_zero]
  have hdet : ∀ ψ : (Fin 3 → ℝ) → Fin 4 → ℝ, IsPionField ψ → Integrable (skyrmeDensity ψ) →
      Integrable fun x => (skyrmeCurrent ψ x).det := by
    intro ψ hψ hi
    refine (hi.div_const 6).mono'
      (continuous_skyrmeCurrent hψ.contDiff).matrix_det.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have := six_mul_abs_det_le (skyrmeCurrent ψ x)
    rw [Real.norm_eq_abs, skyrmeDensity, quadraticDensity, quarticDensity]
    linarith
  have hP : IsPionField (pionProduct φ₁ φ₂) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_⟩
    · rcases hsep x with h | h
      · exact h₂.contDiff.contDiffAt.congr_of_eventuallyEq (pionProduct_eventually h)
      · exact h₁.contDiff.contDiffAt.congr_of_eventuallyEq (pionProduct_eventually' h)
    · rcases hsep x with h | h
      · rw [(pionProduct_eventually h).eq_of_nhds]
        exact h₂.unit x
      · rw [(pionProduct_eventually' h).eq_of_nhds]
        exact h₁.unit x
  refine ⟨hP, ?_, ?_⟩
  · rw [← integral_add i₁ i₂]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact hadd (fun J => matrixSqSum J + matrixSqSum (cofactorMatrix J))
      (by simp [matrixSqSum, cofactorMatrix]) x
  · rw [baryonNumber, baryonNumber, baryonNumber, ← mul_add,
      ← integral_add (hdet _ h₁ i₁) (hdet _ h₂ i₂)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact hadd Matrix.det (by simp) x

private theorem skyrmeCurrent_comp_sub (ψ : (Fin 3 → ℝ) → Fin 4 → ℝ) (a x : Fin 3 → ℝ) :
    skyrmeCurrent (fun y => ψ (y - a)) x = skyrmeCurrent ψ (x - a) := by
  simp only [skyrmeCurrent, partialDeriv, fderiv_comp_sub]

/-- **Two localized fields moved far apart**: if `U₁` and `U₂` equal `1` outside of the ball of
radius `R` and `|a| > 2R`, then the product of `U₁` and the translate of `U₂` by `a` has the sum of
the energies and of the baryon numbers. -/
theorem energy_and_baryonNumber_pionProduct_translate (h₁ : IsPionField φ₁)
    (h₂ : IsPionField φ₂) {R : ℝ} (v₁ : ∀ x, R < radius x → φ₁ x = Pi.single 0 1)
    (v₂ : ∀ x, R < radius x → φ₂ x = Pi.single 0 1) {a : Fin 3 → ℝ} (ha : 2 * R < radius a)
    (i₁ : Integrable (skyrmeDensity φ₁)) (i₂ : Integrable (skyrmeDensity φ₂)) :
    let ψ := pionProduct φ₁ fun x => φ₂ (x - a)
    IsPionField ψ
      ∧ ∫ x, skyrmeDensity ψ x = (∫ x, skyrmeDensity φ₁ x) + ∫ x, skyrmeDensity φ₂ x
      ∧ baryonNumber ψ = baryonNumber φ₁ + baryonNumber φ₂ := by
  intro ψ
  have h₂' : IsPionField fun x => φ₂ (x - a) :=
    ⟨h₂.contDiff.comp (contDiff_id.sub contDiff_const), fun _ => h₂.unit _⟩
  have hd : skyrmeDensity (fun x => φ₂ (x - a)) = fun x => skyrmeDensity φ₂ (x - a) := by
    funext x
    simp only [skyrmeDensity, quadraticDensity, quarticDensity, skyrmeCurrent_comp_sub]
  have hb : baryonNumber (fun x => φ₂ (x - a)) = baryonNumber φ₂ := by
    simp only [baryonNumber, skyrmeCurrent_comp_sub]
    rw [integral_sub_right_eq_self (fun x => (skyrmeCurrent φ₂ x).det) a]
  have hsep : ∀ x, (φ₁ =ᶠ[𝓝 x] fun _ => Pi.single 0 1)
      ∨ (fun x => φ₂ (x - a)) =ᶠ[𝓝 x] fun _ => Pi.single 0 1 := by
    intro x
    by_cases hx : R < radius x
    · left
      filter_upwards [(isOpen_lt continuous_const continuous_radius).mem_nhds hx] with y hy
      exact v₁ y hy
    · right
      have h : R < radius (x - a) := by
        have := radius_sub_le_radius_sub a x
        rw [radius_sub_comm a x] at this
        linarith [not_lt.1 hx]
      have hc : Continuous fun y : Fin 3 → ℝ => radius (y - a) :=
        continuous_radius.comp (continuous_sub_right a)
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with y hy
      exact v₂ _ hy
  obtain ⟨hP, hE, hB⟩ := energy_and_baryonNumber_pionProduct h₁ h₂' hsep i₁
    (hd ▸ i₂.comp_sub_right a)
  refine ⟨hP, hE.trans ?_, hB.trans (by rw [hb])⟩
  rw [hd, integral_sub_right_eq_self (skyrmeDensity φ₂) a]

end PhysicsMath.ParticlePhysics.Skyrmions
