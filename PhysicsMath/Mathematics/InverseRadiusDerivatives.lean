module

public import PhysicsMath.Mathematics.MaximumPrinciple
public import PhysicsMath.Mathematics.RadialLaplacianPointwise

/-!
# Derivatives of the powers of the inverse distance in three dimensions

With `q = 1/|x|`, away from the origin, the powers `qᵏ` and the fields `(U·x) x_i qᵏ` have simple
derivatives. Pure analysis; no physical assumption is used.

## Main results
- `partialDeriv_invRadius_pow`, `laplacian_invRadius_pow`: `Δ qᵏ = k (k - 1) qᵏ⁺²`
- `partialDeriv_dot_mul_coord_mul_invRadius_pow`,
  `laplacian_dot_mul_coord_mul_invRadius_pow`:
  `Δ ((U·x) x_i qᵏ) = 2 U_i qᵏ + k (k - 5) (U·x) x_i qᵏ⁺²`
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The inverse `1/|x|` of the Euclidean length, `0` at the origin. -/
noncomputable def invRadius {d : ℕ} (x : Fin d → ℝ) : ℝ := (radius x)⁻¹

theorem invRadius_sq_mul_radiusSq {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    invRadius x ^ 2 * radiusSq x = 1 := by
  rw [invRadius, ← radius_sq, ← mul_pow, inv_mul_cancel₀ (radius_pos hx).ne', one_pow]

private theorem sum_sq_mul_invRadius {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * invRadius x ^ 2 = 1 := by
  rw [← invRadius_sq_mul_radiusSq hx, radiusSq, Fin.sum_univ_three, mul_comm]

theorem hasFDerivAt_invRadius_pow {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) (k : ℕ) :
    HasFDerivAt (fun y : Fin d → ℝ => invRadius y ^ k)
      ((-k * invRadius x ^ (k + 2)) •
        ∑ j, x j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) x := by
  have h1 := (hasDerivAt_inv (radius_pos hx).ne').comp_hasFDerivAt x (hasFDerivAt_radius hx)
  have h2 := h1.pow k
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  simp only [_root_.smul_apply, smul_eq_mul, nsmul_eq_mul, Function.comp_apply, invRadius]
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel]
    push_cast
    rw [← inv_pow]
    ring

theorem differentiableAt_invRadius_pow {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) (k : ℕ) :
    DifferentiableAt ℝ (fun y : Fin d → ℝ => invRadius y ^ k) x :=
  (hasFDerivAt_invRadius_pow hx k).differentiableAt

theorem contDiffAt_invRadius {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) {n : ℕ∞} :
    ContDiffAt ℝ n (invRadius (d := d)) x :=
  (contDiff_radiusSq.contDiffAt.sqrt (radiusSq_pos hx).ne').inv (radius_pos hx).ne'

/-- `∂_j qᵏ = -k x_j qᵏ⁺²`. -/
theorem partialDeriv_invRadius_pow {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) (k : ℕ) (j : Fin d) :
    partialDeriv j (fun y => invRadius y ^ k) x = -k * x j * invRadius x ^ (k + 2) := by
  rw [partialDeriv, (hasFDerivAt_invRadius_pow hx k).fderiv]
  simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem eventually_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ≠ 0 :=
  isOpen_ne.mem_nhds hx

/-- **The Laplacian of `qᵏ`** in three dimensions: `Δ qᵏ = k (k - 1) qᵏ⁺²`. -/
theorem laplacian_invRadius_pow {x : Fin 3 → ℝ} (hx : x ≠ 0) (k : ℕ) :
    laplacian (fun y => invRadius y ^ k) x = k * (k - 1) * invRadius x ^ (k + 2) := by
  have h : ∀ j : Fin 3, partialDeriv j (partialDeriv j fun y => invRadius y ^ k) x
      = -k * invRadius x ^ (k + 2) + k * (k + 2) * x j ^ 2 * invRadius x ^ (k + 4) := by
    intro j
    have e : partialDeriv j (fun y : Fin 3 → ℝ => invRadius y ^ k)
        =ᶠ[𝓝 x] fun y => (-k * y j) * invRadius y ^ (k + 2) :=
      (eventually_ne_zero hx).mono fun y hy => partialDeriv_invRadius_pow hy k j
    have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => (-k : ℝ) * y j)
        ((-k : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x :=
      (hasFDerivAt_apply (𝕜 := ℝ) j x).const_mul _
    rw [partialDeriv, e.fderiv_eq,
      (h1.fun_mul (hasFDerivAt_invRadius_pow hx (k + 2))).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast
    ring
  simp only [laplacian, h, Fin.sum_univ_three]
  linear_combination (k * (k + 2) * invRadius x ^ (k + 2) : ℝ) * sum_sq_mul_invRadius hx

private theorem hasFDerivAt_dot_mul_coord (U x : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (fun y : Fin 3 → ℝ => (U ⬝ᵥ y) * y i)
      ((U ⬝ᵥ x) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
        + x i • ∑ j, U j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x := by
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => U ⬝ᵥ y)
      (∑ j, U j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x := by
    unfold dotProduct
    exact HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply (𝕜 := ℝ) j x).const_mul (U j)
  exact h.fun_mul (hasFDerivAt_apply (𝕜 := ℝ) i x)

theorem differentiableAt_dot_mul_coord_mul_invRadius_pow {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (U : Fin 3 → ℝ) (i : Fin 3) (k : ℕ) :
    DifferentiableAt ℝ (fun y => (U ⬝ᵥ y) * y i * invRadius y ^ k) x :=
  (hasFDerivAt_dot_mul_coord U x i).differentiableAt.mul (differentiableAt_invRadius_pow hx k)

/-- `∂_j ((U·x) x_i qᵏ)`. -/
theorem partialDeriv_dot_mul_coord_mul_invRadius_pow {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (U : Fin 3 → ℝ) (i j : Fin 3) (k : ℕ) :
    partialDeriv j (fun y => (U ⬝ᵥ y) * y i * invRadius y ^ k) x
      = U j * x i * invRadius x ^ k + (U ⬝ᵥ x) * (if i = j then 1 else 0) * invRadius x ^ k
        - k * (U ⬝ᵥ x) * x i * x j * invRadius x ^ (k + 2) := by
  rw [partialDeriv,
    ((hasFDerivAt_dot_mul_coord U x i).fun_mul (hasFDerivAt_invRadius_pow hx k)).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> ring

/-- **The Laplacian** of `(U·x) x_i qᵏ` in three dimensions. -/
theorem laplacian_dot_mul_coord_mul_invRadius_pow {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (U : Fin 3 → ℝ) (i : Fin 3) (k : ℕ) :
    laplacian (fun y => (U ⬝ᵥ y) * y i * invRadius y ^ k) x
      = 2 * U i * invRadius x ^ k
        + k * (k - 5) * (U ⬝ᵥ x) * x i * invRadius x ^ (k + 2) := by
  have h : ∀ j : Fin 3,
      partialDeriv j (partialDeriv j fun y => (U ⬝ᵥ y) * y i * invRadius y ^ k) x
        = 2 * U j * (if i = j then 1 else 0) * invRadius x ^ k
          - 2 * k * U j * x j * x i * invRadius x ^ (k + 2)
          - 2 * k * (U ⬝ᵥ x) * (if i = j then 1 else 0) * x j * invRadius x ^ (k + 2)
          - k * (U ⬝ᵥ x) * x i * invRadius x ^ (k + 2)
          + k * (k + 2) * (U ⬝ᵥ x) * x i * x j ^ 2 * invRadius x ^ (k + 4) := by
    intro j
    have e : partialDeriv j (fun y : Fin 3 → ℝ => (U ⬝ᵥ y) * y i * invRadius y ^ k)
        =ᶠ[𝓝 x] fun y => U j * (y i * invRadius y ^ k)
          + (if i = j then 1 else 0) * ((U ⬝ᵥ y) * invRadius y ^ k)
          - k * ((U ⬝ᵥ y) * y i * (y j * invRadius y ^ (k + 2))) :=
      (eventually_ne_zero hx).mono fun y hy => by
        rw [partialDeriv_dot_mul_coord_mul_invRadius_pow hy]
        ring
    have hU : HasFDerivAt (fun y : Fin 3 → ℝ => U ⬝ᵥ y)
        (∑ l, U l • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l) x := by
      unfold dotProduct
      exact HasFDerivAt.fun_sum fun l _ => (hasFDerivAt_apply (𝕜 := ℝ) l x).const_mul (U l)
    have h1 := ((hasFDerivAt_apply (𝕜 := ℝ) i x).fun_mul
      (hasFDerivAt_invRadius_pow hx k)).const_mul (U j)
    have h2 := (hU.fun_mul (hasFDerivAt_invRadius_pow hx k)).const_mul
      (if i = j then (1 : ℝ) else 0)
    have h3 := ((hasFDerivAt_dot_mul_coord U x i).fun_mul
      ((hasFDerivAt_apply (𝕜 := ℝ) j x).fun_mul
        (hasFDerivAt_invRadius_pow hx (k + 2)))).const_mul (k : ℝ)
    rw [partialDeriv, e.fderiv_eq, ((h1.fun_add h2).fun_sub h3).fderiv]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    split_ifs <;> push_cast <;> ring
  have hs := sum_sq_mul_invRadius hx
  simp only [laplacian, h, Fin.sum_univ_three]
  have hdot : U ⬝ᵥ x = U 0 * x 0 + U 1 * x 1 + U 2 * x 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  have key := congrArg
    (fun t => (k * (k + 2) * (U 0 * x 0 + U 1 * x 1 + U 2 * x 2) * x i
      * invRadius x ^ (k + 2) : ℝ) * t) hs
  fin_cases i <;> simp [hdot, Fin.ext_iff] at key ⊢ <;> linear_combination key

end PhysicsMath.Mathematics
