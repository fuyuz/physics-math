module

public import PhysicsMath.Elasticity.Statics.HollowSphere
public import PhysicsMath.Mathematics.SphereMoments

/-!
# A point force in an elastic body (Kelvin)

The displacement
`u_i = ((3 - 4ν) F_i + x_i (x · F)/r²) / (16 π mu (1 - ν) r)` is in equilibrium off the origin, and
the traction on every sphere around the origin adds up to `-F`: the body around the origin is held
against a force `F` that acts there.

## Physical assumptions
- Linear isotropic elasticity (`Linear/Postulates.lean`).

## Main definitions
- `kelvinDisp lam mu F`

## Main results
- `isEquilibriumAt_kelvinDisp`
- `integral_traction_kelvinDisp`: the traction through a sphere of any radius adds to `-F`

## Not covered
Uniqueness of this solution.

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §8
-/

@[expose] public section

open Real MeasureTheory Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.Elasticity.Linear
open scoped Topology

namespace PhysicsMath.Elasticity.Statics

variable {lam mu r : ℝ} {F : Fin 3 → ℝ} {x : Event}

/-- **Kelvin's solution** for a point force `F` at the origin, with Poisson's ratio
`ν = lam/(2(lam + mu))`. -/
noncomputable def kelvinDisp (lam mu : ℝ) (F : Fin 3 → ℝ) : VectorField :=
  fun x i =>
    let ν := lam / (2 * (lam + mu))
    ((3 - 4 * ν) * F i + x i.succ * (∑ k, x k.succ * F k) / radius x ^ 2)
      / (16 * π * mu * (1 - ν) * radius x)

/-- The powers `r⁻ᵐ`. -/
private noncomputable def q (m : ℕ) (x : Event) : ℝ := (radius x)⁻¹ ^ m

/-- The product `x · F`. -/
private def s (F : Fin 3 → ℝ) (x : Event) : ℝ := ∑ k : Fin 3, x k.succ * F k

private theorem differentiableAt_q (hx : 0 < radius x) (m : ℕ) : DifferentiableAt ℝ (q m) x :=
  (((contDiffAt_radius hx (n := 1)).differentiableAt one_ne_zero).inv hx.ne').pow m

private theorem partialDeriv_q (hx : 0 < radius x) (m : ℕ) (j : Fin 3) :
    partialDeriv j.succ (q m) x = -(m * q (m + 2) x * x j.succ) := by
  have h := (((hasDerivAt_inv hx.ne').pow m).comp_hasFDerivAt x (hasFDerivAt_radius hx))
  have e : q m = ((fun t : ℝ => t⁻¹) ^ m) ∘ radius := rfl
  rw [e, partialDeriv, h.fderiv]
  have hs : ∑ k : Fin 3, x k.succ * (Pi.single j.succ 1 : Event) k.succ = x j.succ := by
    simp [Pi.single_apply, Fin.succ_inj]
  simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hs,
    q]
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, pow_add]
    ring

private theorem differentiableAt_coord (k : Fin 4) : DifferentiableAt ℝ (fun y : Event => y k) x :=
  differentiableAt_apply k x

private theorem partialDeriv_coord (i j : Fin 3) :
    partialDeriv j.succ (fun y : Event => y i.succ) x = if i = j then 1 else 0 := by
  rw [partialDeriv, (hasFDerivAt_apply (𝕜 := ℝ) i.succ x).fderiv,
    ContinuousLinearMap.proj_apply, Pi.single_apply]
  simp [Fin.succ_inj]

private theorem differentiableAt_s (F : Fin 3 → ℝ) : DifferentiableAt ℝ (s F) x :=
  DifferentiableAt.fun_sum fun k _ => (differentiableAt_coord k.succ).mul_const _

private theorem partialDeriv_s (F : Fin 3 → ℝ) (j : Fin 3) : partialDeriv j.succ (s F) x = F j := by
  have h : HasFDerivAt (s F) (∑ k : Fin 3, F k
      • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k.succ) x :=
    HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_apply (𝕜 := ℝ) k.succ x).mul_const (F k)
  rw [partialDeriv, h.fderiv]
  simp [Pi.single_apply, Fin.succ_inj]

private theorem partialDeriv_mul_apply {f g : Event → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (κ : Fin 4) :
    partialDeriv κ (fun y => f y * g y) x
      = f x * partialDeriv κ g x + g x * partialDeriv κ f x := by
  simp only [partialDeriv, fderiv_fun_mul hf hg, _root_.add_apply, _root_.smul_apply, smul_eq_mul]

/-- The displacement `C (κ F_i/r + x_i (x · F)/r³)`. -/
private noncomputable def kel (C κ : ℝ) (F : Fin 3 → ℝ) : VectorField :=
  fun x i => C * (κ * F i * q 1 x + x i.succ * (s F x * q 3 x))

private theorem kelvinDisp_eq (hmu : mu ≠ 0) (h : lam + mu ≠ 0)
    (F : Fin 3 → ℝ) :
    kelvinDisp lam mu F = kel ((lam + mu) / (8 * π * mu * (lam + 2 * mu)))
      ((lam + 3 * mu) / (lam + mu)) F := by
  funext x i
  have hν : 3 - 4 * (lam / (2 * (lam + mu))) = (lam + 3 * mu) / (lam + mu) := by
    field_simp
    ring
  have hν' : 1 - lam / (2 * (lam + mu)) = (lam + 2 * mu) / (2 * (lam + mu)) := by
    field_simp
    ring
  have hπ := pi_ne_zero
  simp only [kelvinDisp, kel, q, s, hν, hν']
  rcases eq_or_ne (radius x) 0 with hr | hr
  · simp [hr]
  · field_simp
    ring

private theorem partialDeriv_kel (C κ : ℝ) (F : Fin 3 → ℝ) (hx : 0 < radius x) (i j : Fin 3) :
    partialDeriv j.succ (fun y => kel C κ F y i) x
      = C * (-(κ * F i * (x j.succ * q 3 x)) + (if i = j then 1 else 0) * (s F x * q 3 x)
        + x i.succ * F j * q 3 x - 3 * (x i.succ * x j.succ * (s F x * q 5 x))) := by
  have hq := differentiableAt_q hx
  have hsq : DifferentiableAt ℝ (fun y => s F y * q 3 y) x := (differentiableAt_s F).mul (hq 3)
  have h1 : DifferentiableAt ℝ (fun y => κ * F i * q 1 y) x := (hq 1).const_mul _
  have h2 : DifferentiableAt ℝ (fun y => y i.succ * (s F y * q 3 y)) x :=
    (differentiableAt_coord _).mul hsq
  have h3 : DifferentiableAt ℝ (fun y => κ * F i * q 1 y + y i.succ * (s F y * q 3 y)) x :=
    h1.add h2
  unfold kel
  rw [partialDeriv_const_mul C h3, partialDeriv_add h1 h2, partialDeriv_const_mul _ (hq 1),
    partialDeriv_mul_apply (differentiableAt_coord _) hsq,
    partialDeriv_mul_apply (differentiableAt_s F) (hq 3), partialDeriv_q hx, partialDeriv_q hx,
    partialDeriv_coord, partialDeriv_s]
  push_cast
  ring

private theorem sum_sq_mul_q (hx : 0 < radius x) :
    (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (radius x)⁻¹ ^ 2 = 1 := by
  rw [← radius_sq, ← mul_pow, mul_inv_cancel₀ hx.ne', one_pow]

private theorem spatialDiv_kel (C κ : ℝ) (F : Fin 3 → ℝ) (hx : 0 < radius x) :
    spatialDiv (kel C κ F) x = C * (1 - κ) * (s F x * q 3 x) := by
  have h := sum_sq_mul_q hx
  simp only [spatialDiv, Fin.sum_univ_three, partialDeriv_kel C κ F hx, ↓reduceIte]
  simp only [s, q, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]
  linear_combination -(3 * C * (x 1 * F 0 + x 2 * F 1 + x 3 * F 2) * (radius x)⁻¹ ^ 3) * h

private theorem force_kel (h : lam + mu ≠ 0) (C : ℝ) (F : Fin 3 → ℝ) (hx : 0 < radius x)
    (i : Fin 3) :
    (lam + mu) * partialDeriv i.succ (spatialDiv (kel C ((lam + 3 * mu) / (lam + mu)) F)) x
        + mu * spatialLaplacian (fun y => kel C ((lam + 3 * mu) / (lam + mu)) F y i) x = 0 := by
  set κ := (lam + 3 * mu) / (lam + mu) with hκ
  have hκ' : (lam + mu) * (1 - κ) = -(2 * mu) := by
    rw [hκ]
    field_simp
    ring
  have hq := differentiableAt_q hx
  have hpos : ∀ᶠ y in 𝓝 x, 0 < radius y :=
    (hasFDerivAt_radius hx).continuousAt.eventually (lt_mem_nhds hx)
  have hsq : DifferentiableAt ℝ (fun y => s F y * q 3 y) x := (differentiableAt_s F).mul (hq 3)
  -- the gradient of the divergence
  have hdiv : partialDeriv i.succ (spatialDiv (kel C κ F)) x
      = C * (1 - κ) * (F i * q 3 x - 3 * (x i.succ * (s F x * q 5 x))) := by
    have e : spatialDiv (kel C κ F) =ᶠ[𝓝 x] fun y => C * (1 - κ) * (s F y * q 3 y) :=
      hpos.mono fun y hy => spatialDiv_kel C κ F hy
    have h1 : partialDeriv i.succ (spatialDiv (kel C κ F)) x
        = partialDeriv i.succ (fun y => C * (1 - κ) * (s F y * q 3 y)) x := by
      rw [partialDeriv, partialDeriv, e.fderiv_eq]
    rw [h1, partialDeriv_const_mul _ hsq, partialDeriv_mul_apply (differentiableAt_s F) (hq 3),
      partialDeriv_q hx, partialDeriv_s]
    push_cast
    ring
  -- the Laplacian
  have hsecond : ∀ j : Fin 3, partialDeriv j.succ (partialDeriv j.succ fun y => kel C κ F y i) x
      = C * (-(κ * F i * (q 3 x - 3 * (x j.succ ^ 2 * q 5 x)))
        + (if i = j then 1 else 0) * (F j * q 3 x - 3 * (x j.succ * (s F x * q 5 x)))
        + F j * ((if i = j then 1 else 0) * q 3 x - 3 * (x i.succ * x j.succ * q 5 x))
        - 3 * ((if i = j then 1 else 0) * (x j.succ * (s F x * q 5 x))
          + x i.succ * (s F x * q 5 x) + x i.succ * x j.succ * (F j * q 5 x)
          - 5 * (x i.succ * x j.succ ^ 2 * (s F x * q 7 x)))) := by
    intro j
    have e : partialDeriv j.succ (fun y => kel C κ F y i) =ᶠ[𝓝 x] fun y =>
        C * (-(κ * F i * (y j.succ * q 3 y)) + (if i = j then 1 else 0) * (s F y * q 3 y)
          + y i.succ * F j * q 3 y - 3 * (y i.succ * y j.succ * (s F y * q 5 y))) :=
      hpos.mono fun y hy => partialDeriv_kel C κ F hy i j
    have h1 : DifferentiableAt ℝ (fun y => y j.succ * q 3 y) x :=
      (differentiableAt_coord _).mul (hq 3)
    have h2 : DifferentiableAt ℝ (fun y => y i.succ * F j * q 3 y) x :=
      ((differentiableAt_coord _).mul_const _).mul (hq 3)
    have h3 : DifferentiableAt ℝ (fun y : Event => y i.succ * y j.succ) x :=
      (differentiableAt_coord _).mul (differentiableAt_coord _)
    have h4 : DifferentiableAt ℝ (fun y => s F y * q 5 y) x := (differentiableAt_s F).mul (hq 5)
    have t1 : DifferentiableAt ℝ (fun y => -(κ * F i * (y j.succ * q 3 y))) x :=
      (h1.const_mul _).neg
    have t2 : DifferentiableAt ℝ (fun y => (if i = j then (1 : ℝ) else 0) * (s F y * q 3 y)) x :=
      hsq.const_mul _
    have t12 : DifferentiableAt ℝ (fun y => -(κ * F i * (y j.succ * q 3 y))
        + (if i = j then (1 : ℝ) else 0) * (s F y * q 3 y)) x := t1.add t2
    have t123 : DifferentiableAt ℝ (fun y => -(κ * F i * (y j.succ * q 3 y))
        + (if i = j then (1 : ℝ) else 0) * (s F y * q 3 y) + y i.succ * F j * q 3 y) x :=
      t12.add h2
    have t4 : DifferentiableAt ℝ (fun y => 3 * (y i.succ * y j.succ * (s F y * q 5 y))) x :=
      (h3.mul h4).const_mul _
    have t : DifferentiableAt ℝ (fun y => -(κ * F i * (y j.succ * q 3 y))
        + (if i = j then (1 : ℝ) else 0) * (s F y * q 3 y) + y i.succ * F j * q 3 y
        - 3 * (y i.succ * y j.succ * (s F y * q 5 y))) x := t123.sub t4
    have hneg : partialDeriv j.succ (fun y => -(κ * F i * (y j.succ * q 3 y))) x
        = -partialDeriv j.succ (fun y => κ * F i * (y j.succ * q 3 y)) x := by
      simp only [partialDeriv, fderiv_fun_neg, _root_.neg_apply]
    have h0 : partialDeriv j.succ (partialDeriv j.succ fun y => kel C κ F y i) x
        = partialDeriv j.succ (fun y =>
          C * (-(κ * F i * (y j.succ * q 3 y)) + (if i = j then 1 else 0) * (s F y * q 3 y)
            + y i.succ * F j * q 3 y - 3 * (y i.succ * y j.succ * (s F y * q 5 y)))) x := by
      rw [partialDeriv, partialDeriv, e.fderiv_eq]
    have h5 : partialDeriv j.succ (fun y : Event => y i.succ * F j) x
        = F j * if i = j then 1 else 0 := by
      rw [partialDeriv_mul_apply (differentiableAt_coord _) (differentiableAt_const _),
        partialDeriv_coord]
      simp [partialDeriv]
    rw [h0, partialDeriv_const_mul C t, partialDeriv_sub t123 t4, partialDeriv_add t12 h2,
      partialDeriv_add t1 t2, hneg, partialDeriv_const_mul _ h1, partialDeriv_const_mul _ hsq,
      partialDeriv_const_mul _ (h3.fun_mul h4),
      partialDeriv_mul_apply (differentiableAt_coord _) (hq 3),
      partialDeriv_mul_apply (differentiableAt_s F) (hq 3),
      partialDeriv_mul_apply ((differentiableAt_coord _).mul_const _) (hq 3),
      partialDeriv_mul_apply h3 h4,
      partialDeriv_mul_apply (differentiableAt_coord _) (differentiableAt_coord _),
      partialDeriv_mul_apply (differentiableAt_s F) (hq 5), h5]
    simp only [partialDeriv_q hx, partialDeriv_s, partialDeriv_coord, ↓reduceIte]
    push_cast
    ring
  have hlap : spatialLaplacian (fun y => kel C κ F y i) x
      = 2 * C * (F i * q 3 x - 3 * (x i.succ * (s F x * q 5 x))) := by
    have h := sum_sq_mul_q hx
    rw [spatialLaplacian]
    simp only [hsecond]
    fin_cases i <;>
      simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte, s, q, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]
    · linear_combination (3 * C * κ * F 0 * (radius x)⁻¹ ^ 3
        + 15 * C * x 1 * (x 1 * F 0 + x 2 * F 1 + x 3 * F 2) * (radius x)⁻¹ ^ 5) * h
    · linear_combination (3 * C * κ * F 1 * (radius x)⁻¹ ^ 3
        + 15 * C * x 2 * (x 1 * F 0 + x 2 * F 1 + x 3 * F 2) * (radius x)⁻¹ ^ 5) * h
    · linear_combination (3 * C * κ * F 2 * (radius x)⁻¹ ^ 3
        + 15 * C * x 3 * (x 1 * F 0 + x 2 * F 1 + x 3 * F 2) * (radius x)⁻¹ ^ 5) * h
  rw [hdiv, hlap]
  linear_combination C * (F i * q 3 x - 3 * (x i.succ * (s F x * q 5 x))) * hκ'

/-- **Kelvin's solution is in equilibrium** off the origin. -/
theorem isEquilibriumAt_kelvinDisp (hmu : mu ≠ 0) (h : lam + mu ≠ 0)
    (F : Fin 3 → ℝ) (hx : 0 < radius x) : IsEquilibriumAt lam mu (kelvinDisp lam mu F) x := by
  rw [kelvinDisp_eq hmu h]
  refine ⟨?_, fun i => force_kel h _ F hx i⟩
  have hq : ∀ m, ContDiffAt ℝ 2 (q m) x := fun m =>
    ((contDiffAt_radius hx).inv hx.ne').pow m
  have hc : ∀ k : Fin 4, ContDiffAt ℝ 2 (fun y : Event => y k) x := fun k =>
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) k).contDiffAt
  have hs : ContDiffAt ℝ 2 (s F) x := ContDiffAt.sum fun k _ => (hc k.succ).mul contDiffAt_const
  exact contDiffAt_pi.2 fun i =>
    contDiffAt_const.mul ((contDiffAt_const.mul (hq 1)).add ((hc i.succ).mul (hs.mul (hq 3))))

/-- The traction of `C (κ F_i/r + x_i (x · F)/r³)` on the sphere through `x`. -/
private theorem traction_kel (h : lam + mu ≠ 0) (C : ℝ) (F : Fin 3 → ℝ) (hx : 0 < radius x)
    (i : Fin 3) :
    ∑ j, stress lam mu (kel C ((lam + 3 * mu) / (lam + mu)) F) x i j * (x j.succ / radius x)
      = -(C * mu * q 2 x * (((lam + 3 * mu) / (lam + mu) - 1) * F i
        + 6 * (x i.succ * (s F x * q 2 x)))) := by
  set κ := (lam + 3 * mu) / (lam + mu) with hκ
  have hκ' : (lam + mu) * (1 - κ) = -(2 * mu) := by
    rw [hκ]
    field_simp
    ring
  have htr : (gradient (kel C κ F) x).trace = C * (1 - κ) * (s F x * q 3 x) := by
    rw [trace_gradient, spatialDiv_kel C κ F hx]
  have hg : ∀ a b : Fin 3, gradient (kel C κ F) x a b
      = partialDeriv b.succ (fun y => kel C κ F y a) x := fun _ _ => rfl
  have h1 := sum_sq_mul_q hx
  have hlam : lam * (1 - κ) = -(2 * mu) - mu * (1 - κ) := by linear_combination hκ'
  simp only [stress, isotropicStress, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul, htr, hg, partialDeriv_kel C κ F hx, Matrix.one_apply]
  rw [show lam * (C * (1 - κ) * (s F x * q 3 x)) = C * (s F x * q 3 x) * (lam * (1 - κ)) by ring,
    hlam]
  fin_cases i <;>
    simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ↓reduceIte, s, q, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, div_eq_mul_inv]
  · linear_combination (C * mu * (radius x)⁻¹ ^ 2 * ((1 - κ) * F 0
      - 6 * x 1 * (x 1 * F 0 + x 2 * F 1 + x 3 * F 2) * (radius x)⁻¹ ^ 2)) * h1
  · linear_combination (C * mu * (radius x)⁻¹ ^ 2 * ((1 - κ) * F 1
      - 6 * x 2 * (x 1 * F 0 + x 2 * F 1 + x 3 * F 2) * (radius x)⁻¹ ^ 2)) * h1
  · linear_combination (C * mu * (radius x)⁻¹ ^ 2 * ((1 - κ) * F 2
      - 6 * x 3 * (x 1 * F 0 + x 2 * F 1 + x 3 * F 2) * (radius x)⁻¹ ^ 2)) * h1

/-- **The body around the origin carries the force `F`**: the traction of Kelvin's solution through
the sphere of any radius `r`, from the outside on the inside, adds up to `-F`. -/
theorem integral_traction_kelvinDisp (hmu : mu ≠ 0) (h : lam + mu ≠ 0) (h2 : lam + 2 * mu ≠ 0)
    (F : Fin 3 → ℝ) (hr : 0 < r) (i : Fin 3) :
    ∫ n, (∑ j, stress lam mu (kelvinDisp lam mu F) (Fin.cons 0 (r • n)) i j * n j) * r ^ 2
      ∂sphereMeasure 3 = -F i := by
  set C := (lam + mu) / (8 * π * mu * (lam + 2 * mu)) with hC
  set κ := (lam + 3 * mu) / (lam + mu) with hκ
  have hae : ∀ᵐ n ∂sphereMeasure 3,
      (∑ j, stress lam mu (kelvinDisp lam mu F) (Fin.cons 0 (r • n)) i j * n j) * r ^ 2
        = -(C * mu) * ((κ - 1) * F i) + ∑ k, -(C * mu) * (6 * F k) * (n i * n k) := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    set x : Event := Fin.cons 0 (r • n) with hx
    have hcoord : ∀ k : Fin 3, x k.succ = r * n k := fun k => by simp [hx]
    have hrad : radius x = r := by
      have h1 : ∑ k : Fin 3, n k * n k = 1 := hn
      rw [radius]
      simp only [hcoord, mul_pow, ← Finset.mul_sum, sq (n _), h1, mul_one]
      exact sqrt_sq hr.le
    have ht := traction_kel (mu := mu) (lam := lam) h C F (x := x) (hrad.symm ▸ hr) i
    rw [← hκ, hrad] at ht
    have hr0 := hr.ne'
    have hn' : ∀ j : Fin 3, x j.succ / r = n j := fun j => by
      rw [hcoord, mul_div_cancel_left₀ _ hr0]
    have hs : s F x = r * ∑ k, n k * F k := by
      simp only [s, hcoord, Finset.mul_sum, mul_assoc]
    simp only [hn'] at ht
    rw [kelvinDisp_eq hmu h, ← hC, ← hκ, ht, hcoord, hs]
    simp only [q, hrad, Fin.sum_univ_three]
    field_simp
    ring
  have hi : ∀ k : Fin 3, Integrable
      (fun n : Fin 3 → ℝ => -(C * mu) * (6 * F k) * (n i * n k)) (sphereMeasure 3) := fun k =>
    (integrable_sphereMeasure_mul i k).const_mul _
  rw [integral_congr_ae hae, integral_add (integrable_const _) (integrable_finsetSum _ fun k _ =>
    hi k), integral_const, integral_finsetSum _ fun k _ => hi k, sphereMeasure_three_real_univ,
    smul_eq_mul]
  simp only [integral_const_mul, integral_sphereMeasure_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hπ := pi_ne_zero
  have h3 : lam + mu * 2 ≠ 0 := by rwa [mul_comm]
  rw [hC, hκ]
  field_simp
  ring

end PhysicsMath.Elasticity.Statics
