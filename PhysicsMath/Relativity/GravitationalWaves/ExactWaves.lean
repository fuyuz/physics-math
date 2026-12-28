module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.Mathematics.PseudoRiemannian.Coordinates
public import PhysicsMath.Relativity.General.EinsteinEquation

/-!
# Exact plane-fronted waves

The Brinkmann metrics, in the coordinates `(u, v, x, y)` with `u` and `v` null,

`ds² = 2 du dv + H(u, x, y) du² - dx² - dy²`.

They are metrics on all of `ℝ⁴`. Their Ricci tensor has the single component
`R_uu = (∂_x² H + ∂_y² H) / 2`, so that the full, nonlinear vacuum equation holds exactly if `H` is
harmonic in `(x, y)`. It is linear in `H`: waves in the same direction superpose exactly. For
`H = a(u) (x² - y²) + 2 b(u) x y`, with arbitrary smooth `a` and `b`, the curvature does not vanish
where `(a, b) ≠ (0, 0)`: a gravitational wave of any shape with two polarizations.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`), in the vacuum with `Λ = 0`.

The metric is an input.

## Main definitions
- `BrinkmannProfile`, `brinkmannMetric`, `quadraticProfile a b`

## Main results
- `ricci_brinkmannMetric`
- `satisfiesEinsteinEquation_brinkmannMetric_iff`
- `riemann_brinkmannMetric_add`, `satisfiesEinsteinEquation_brinkmannMetric_add`: superposition
- `satisfiesEinsteinEquation_quadraticProfile`, `riemann_quadraticProfile_ne_zero`

## Not covered
Waves in different directions (they do not superpose), the focusing of geodesics and the
singularities of other coordinates, sources of such waves, and the global structure.

## References
- H. W. Brinkmann, *Einstein spaces which are mapped conformally on each other*,
  Math. Ann. **94** (1925) 119
- C. W. Misner, K. S. Thorne, J. A. Wheeler, *Gravitation*, §35.9
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.GravitationalWaves

/-- The function `H` of a Brinkmann metric: smooth, and independent of the coordinate `v = y¹`. -/
structure BrinkmannProfile where
  /-- `H` as a function of the coordinates `(u, v, x, y)`. -/
  toFun : (Fin 4 → ℝ) → ℝ
  smooth : ContDiff ℝ ∞ toFun
  /-- `∂_v H = 0`. -/
  independent_v : ∀ y, partialDeriv 1 toFun y = 0

/-- The sum of two profiles. -/
instance : Add BrinkmannProfile where
  add H K :=
    { toFun := fun y => H.toFun y + K.toFun y
      smooth := H.smooth.add K.smooth
      independent_v := fun y => by
        rw [partialDeriv_add (H.smooth.differentiable (by simp) y)
          (K.smooth.differentiable (by simp) y), H.independent_v, K.independent_v, add_zero] }

theorem BrinkmannProfile.add_toFun (H K : BrinkmannProfile) :
    (H + K).toFun = fun y => H.toFun y + K.toFun y := rfl

/-- The **Brinkmann metric** `2 du dv + H du² - dx² - dy²`. -/
noncomputable def brinkmannMetric (H : BrinkmannProfile) : ChartMetric 4 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  toFun y := !![H.toFun y, 1, 0, 0; 1, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
  isSymm y _ := Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> simp
  det_ne_zero y _ := by
    have h : !![H.toFun y, 1, 0, 0; 1, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
        * !![0, 1, 0, 0; 1, -H.toFun y, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
    exact (Matrix.isUnit_det_of_right_inverse h).ne_zero
  smooth y _ a b := by
    have h : ContDiffAt ℝ ∞ H.toFun y := H.smooth.contDiffAt
    fin_cases a <;> fin_cases b <;> first | exact h | exact contDiffAt_const

variable {H K : BrinkmannProfile} {y : Fin 4 → ℝ}

private theorem inverse_brinkmann :
    (brinkmannMetric H).inverse y
      = !![0, 1, 0, 0; 1, -H.toFun y, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [brinkmannMetric, Matrix.mul_apply, Fin.sum_univ_four]

private theorem matrixDeriv_brinkmann (c : Fin 4) :
    matrixDeriv c (brinkmannMetric H).toFun y
      = Matrix.single 0 0 (partialDeriv c H.toFun y) := by
  ext a b
  rw [matrixDeriv_apply]
  fin_cases a <;> fin_cases b <;> simp [brinkmannMetric, Matrix.single]

/-- The Christoffel symbols `(Γ_c)^a_b`, for the derivatives `d_c = ∂_c H`. -/
private noncomputable def symbols (d : Fin 4 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 0, 0, 0; d 0 / 2, 0, d 2 / 2, d 3 / 2; d 2 / 2, 0, 0, 0; d 3 / 2, 0, 0, 0],
    0,
    !![0, 0, 0, 0; d 2 / 2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; d 3 / 2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]]

private theorem christoffel_brinkmann (c : Fin 4) :
    (brinkmannMetric H).christoffel y c
      = symbols (fun e => partialDeriv e H.toFun y) c := by
  have h1 := H.independent_v y
  have h : (brinkmannMetric H).christoffelLower y c
      = (brinkmannMetric H).toFun y * symbols (fun e => partialDeriv e H.toFun y) c := by
    ext a b
    simp only [ChartMetric.christoffelLower, Matrix.of_apply, matrixDeriv_brinkmann]
    fin_cases c <;> fin_cases a <;> fin_cases b <;>
      simp [symbols, brinkmannMetric, Matrix.single, Matrix.mul_apply, Fin.sum_univ_four,
        h1] <;> ring
  rw [ChartMetric.christoffel, h, ← Matrix.mul_assoc,
    (brinkmannMetric H).inverse_mul (Set.mem_univ y), Matrix.one_mul]

/-- The second derivatives `∂_c ∂_e H`. -/
private noncomputable def hessian (H : BrinkmannProfile) (y : Fin 4 → ℝ) (c e : Fin 4) : ℝ :=
  partialDeriv c (partialDeriv e H.toFun) y

private theorem partialDeriv_partialDeriv_eq_hessian (c e : Fin 4) :
    partialDeriv c (partialDeriv e H.toFun) y = hessian H y c e := by
  simp only [hessian]

private theorem smooth_partialDeriv (e : Fin 4) :
    ContDiffAt ℝ ∞ (partialDeriv e H.toFun) y :=
  contDiffAt_partialDeriv H.smooth.contDiffAt

private theorem hessian_v (c : Fin 4) : hessian H y 1 c = 0 := by
  rw [hessian, partialDeriv_comm_of_contDiffAt (contDiffAt_infty.1 H.smooth.contDiffAt 2)]
  have h : partialDeriv 1 H.toFun = fun _ => 0 := funext H.independent_v
  rw [h, partialDeriv_const]

private theorem matrixDeriv_symbols (c e : Fin 4) :
    matrixDeriv c (fun z => (brinkmannMetric H).christoffel z e) y
      = symbols (fun f => hessian H y c f) e := by
  have h : (fun z => (brinkmannMetric H).christoffel z e)
      = fun z => symbols (fun f => partialDeriv f H.toFun z) e :=
    funext fun z => christoffel_brinkmann e
  have hd : ∀ f, partialDeriv c (fun z => partialDeriv f H.toFun z / 2) y
      = hessian H y c f / 2 := fun f => by
    have h2 : (fun z => partialDeriv f H.toFun z / 2)
        = fun z => 2⁻¹ * partialDeriv f H.toFun z := by
      funext z
      rw [div_eq_inv_mul]
    rw [h2, partialDeriv_const_mul _ (differentiableAt_of_smooth (smooth_partialDeriv f)),
      hessian, div_eq_inv_mul]
  rw [h]
  ext a b
  rw [matrixDeriv_apply]
  fin_cases e <;> fin_cases a <;> fin_cases b <;> simp [symbols, hd]

/-- The products of the Christoffel symbols commute. -/
private theorem symbols_commute (d : Fin 4 → ℝ) (c e : Fin 4) :
    symbols d c * symbols d e - symbols d e * symbols d c = 0 := by
  ext a b
  fin_cases c <;> fin_cases e <;> fin_cases a <;> fin_cases b <;>
    simp [symbols]

/-- The Riemann tensor of a Brinkmann metric is linear in the second derivatives of `H`. -/
private theorem riemann_brinkmann (c e : Fin 4) :
    (brinkmannMetric H).riemann y c e
      = symbols (fun f => hessian H y c f) e - symbols (fun f => hessian H y e f) c := by
  rw [ChartMetric.riemann, matrixDeriv_symbols, matrixDeriv_symbols, christoffel_brinkmann,
    christoffel_brinkmann, add_sub_assoc, symbols_commute, add_zero]

/-- **The Ricci tensor** of a Brinkmann metric: `R_uu = (∂_x² H + ∂_y² H) / 2`, all other
components vanish. -/
theorem ricci_brinkmannMetric (H : BrinkmannProfile) (y : Fin 4 → ℝ) :
    (brinkmannMetric H).ricci y
      = Matrix.single 0 0 ((partialDeriv 2 (partialDeriv 2 H.toFun) y
          + partialDeriv 3 (partialDeriv 3 H.toFun) y) / 2) := by
  have h1 : ∀ c, hessian H y 1 c = 0 := hessian_v
  ext b e
  simp only [ChartMetric.ricci, Matrix.of_apply, riemann_brinkmann, Matrix.sub_apply,
    Fin.sum_univ_four]
  simp only [partialDeriv_partialDeriv_eq_hessian]
  fin_cases b <;> fin_cases e <;> simp [symbols, Matrix.single, h1]
  ring

/-- **The vacuum equation**: a Brinkmann metric solves it exactly if `H` is harmonic in
`(x, y)`. -/
theorem satisfiesEinsteinEquation_brinkmannMetric_iff (H : BrinkmannProfile) (κ : ℝ) :
    SatisfiesEinsteinEquation (brinkmannMetric H) 0 κ (fun _ => 0)
      ↔ ∀ y, partialDeriv 2 (partialDeriv 2 H.toFun) y
          + partialDeriv 3 (partialDeriv 3 H.toFun) y = 0 := by
  rw [satisfiesEinsteinEquation_vacuum_iff]
  constructor
  · intro h y
    have h0 := congrFun (congrFun (h y (Set.mem_univ y)) 0) 0
    rw [ricci_brinkmannMetric, Matrix.single_apply_same, Matrix.zero_apply] at h0
    exact (div_eq_zero_iff.1 h0).resolve_right two_ne_zero
  · intro h y _
    rw [ricci_brinkmannMetric, h, zero_div, Matrix.single_zero]

private theorem hessian_add (c e : Fin 4) :
    hessian (H + K) y c e = hessian H y c e + hessian K y c e := by
  have h : partialDeriv e (H + K).toFun
      = fun z => partialDeriv e H.toFun z + partialDeriv e K.toFun z := by
    funext z
    rw [BrinkmannProfile.add_toFun]
    exact partialDeriv_add (H.smooth.differentiable (by simp) z)
      (K.smooth.differentiable (by simp) z)
  rw [hessian, h, partialDeriv_add (differentiableAt_of_smooth (smooth_partialDeriv e))
    (differentiableAt_of_smooth (smooth_partialDeriv e)), hessian, hessian]

/-- **Superposition**: the curvature of waves in the same direction adds. -/
theorem riemann_brinkmannMetric_add (H K : BrinkmannProfile) (y : Fin 4 → ℝ) (c e : Fin 4) :
    (brinkmannMetric (H + K)).riemann y c e
      = (brinkmannMetric H).riemann y c e + (brinkmannMetric K).riemann y c e := by
  have h : ∀ d d' : Fin 4 → ℝ, ∀ i, symbols (fun f => d f + d' f) i
      = symbols d i + symbols d' i := fun d d' i => by
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [symbols] <;> ring
  simp only [riemann_brinkmann, hessian_add, h]
  abel

/-- The sum of two vacuum waves in the same direction solves the full vacuum equation. -/
theorem satisfiesEinsteinEquation_brinkmannMetric_add {κ : ℝ}
    (hH : SatisfiesEinsteinEquation (brinkmannMetric H) 0 κ (fun _ => 0))
    (hK : SatisfiesEinsteinEquation (brinkmannMetric K) 0 κ (fun _ => 0)) :
    SatisfiesEinsteinEquation (brinkmannMetric (H + K)) 0 κ (fun _ => 0) := by
  rw [satisfiesEinsteinEquation_brinkmannMetric_iff] at hH hK ⊢
  intro y
  have h1 := hH y
  have h2 := hK y
  simp only [partialDeriv_partialDeriv_eq_hessian, hessian_add] at h1 h2 ⊢
  linear_combination h1 + h2

/-! ### Waves with two polarizations -/

/-- `H = a(u) (x² - y²) + 2 b(u) x y`. -/
noncomputable def quadraticProfile (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    BrinkmannProfile where
  toFun y := a (y 0) * (y 2 ^ 2 - y 3 ^ 2) + 2 * b (y 0) * (y 2 * y 3)
  smooth := by
    have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun y : Fin 4 → ℝ => y i := fun i => contDiff_apply _ _ i
    exact ((ha.comp (h 0)).mul (((h 2).pow 2).sub ((h 3).pow 2))).add
      ((contDiff_const.mul (hb.comp (h 0))).mul ((h 2).mul (h 3)))
  independent_v y := by
    have h : (fun z : Fin 4 → ℝ => a (z 0) * (z 2 ^ 2 - z 3 ^ 2) + 2 * b (z 0) * (z 2 * z 3))
        = fun z => a (z 0) * z 2 ^ 2 - a (z 0) * z 3 ^ 2 + 2 * b (z 0) * z 2 * z 3 := by
      funext z
      ring
    have d : ∀ i : Fin 4, DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z i) y :=
      fun i => by fun_prop
    have da : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => a (z 0)) y :=
      (ha.differentiable (by simp) _).comp y (d 0)
    have db : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => 2 * b (z 0)) y :=
      ((hb.differentiable (by simp) _).comp y (d 0)).const_mul 2
    have ha' := (ha.differentiable (by simp) (y 0)).hasDerivAt
    have hb' := ((hb.differentiable (by simp) (y 0)).hasDerivAt).const_mul 2
    have h2 := hasDerivAt_pow 2 (y 2)
    have h3 := hasDerivAt_pow 2 (y 3)
    have t1 := partialDeriv_coord_mul (i := 0) (j := 2) (y := y) ha' h2 1
    have t2 := partialDeriv_coord_mul (i := 0) (j := 3) (y := y) ha' h3 1
    have t3 := partialDeriv_coord_mul₃ (i := 0) (j := 2) (k := 3) (y := y) hb'
      (hasDerivAt_id (y 2)) (hasDerivAt_id (y 3)) 1
    simp only [id_eq] at t3
    rw [h, partialDeriv_add ((da.fun_mul ((d 2).fun_pow 2)).fun_sub (da.fun_mul ((d 3).fun_pow 2)))
      ((db.fun_mul (d 2)).fun_mul (d 3)),
      partialDeriv_sub (da.fun_mul ((d 2).fun_pow 2)) (da.fun_mul ((d 3).fun_pow 2)), t1, t2, t3]
    simp

variable {a b : ℝ → ℝ} {ha : ContDiff ℝ ∞ a} {hb : ContDiff ℝ ∞ b}

/-- The second derivatives of the quadratic profile in `x` and `y`. -/
private theorem hessian_quadraticProfile (y : Fin 4 → ℝ) :
    hessian (quadraticProfile a b ha hb) y 2 2 = 2 * a (y 0)
      ∧ hessian (quadraticProfile a b ha hb) y 2 3 = 2 * b (y 0)
      ∧ hessian (quadraticProfile a b ha hb) y 3 3 = -(2 * a (y 0)) := by
  set H := quadraticProfile a b ha hb with hH
  have hline : ∀ (z : Fin 4 → ℝ) (i : Fin 4) (F : ℝ → ℝ) (F' : ℝ),
      (∀ s, H.toFun (z + s • Pi.single i 1) = F s) → HasDerivAt F F' 0 →
      partialDeriv i H.toFun z = F' := fun z i F F' hF hd => by
    have h1 : HasDerivAt (fun s : ℝ => z + s • Pi.single i 1) (Pi.single i 1 : Fin 4 → ℝ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Fin 4 → ℝ)).const_add z
    have h2 : HasFDerivAt H.toFun (fderiv ℝ H.toFun z) (z + (0 : ℝ) • Pi.single i 1) := by
      rw [zero_smul, add_zero]
      exact (H.smooth.differentiable (by simp) z).hasFDerivAt
    have h3 := h2.comp_hasDerivAt 0 h1
    rw [show H.toFun ∘ (fun s : ℝ => z + s • Pi.single i 1) = F from funext hF] at h3
    exact h3.unique hd
  have hx : partialDeriv 2 H.toFun = fun z => 2 * a (z 0) * z 2 + 2 * b (z 0) * z 3 := by
    funext z
    refine hline z 2 (fun s => a (z 0) * ((z 2 + s) ^ 2 - z 3 ^ 2)
      + 2 * b (z 0) * ((z 2 + s) * z 3)) _ (fun s => by simp [hH, quadraticProfile]) ?_
    have h := (hasDerivAt_id (0 : ℝ)).const_add (z 2)
    refine ((((h.pow 2).sub_const (z 3 ^ 2)).const_mul (a (z 0))).add
      ((h.mul_const (z 3)).const_mul (2 * b (z 0)))).congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  have hy : partialDeriv 3 H.toFun = fun z => 2 * b (z 0) * z 2 - 2 * a (z 0) * z 3 := by
    funext z
    refine hline z 3 (fun s => a (z 0) * (z 2 ^ 2 - (z 3 + s) ^ 2)
      + 2 * b (z 0) * (z 2 * (z 3 + s))) _ (fun s => by simp [hH, quadraticProfile]) ?_
    have h := (hasDerivAt_id (0 : ℝ)).const_add (z 3)
    refine ((((h.pow 2).const_sub (z 2 ^ 2)).const_mul (a (z 0))).add
      ((h.const_mul (z 2)).const_mul (2 * b (z 0)))).congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  have d : ∀ i : Fin 4, DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z i) y :=
    fun i => by fun_prop
  have da : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => 2 * a (z 0)) y :=
    ((ha.differentiable (by simp) _).comp y (d 0)).const_mul 2
  have db : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => 2 * b (z 0)) y :=
    ((hb.differentiable (by simp) _).comp y (d 0)).const_mul 2
  have ha' := ((ha.differentiable (by simp) (y 0)).hasDerivAt).const_mul 2
  have hb' := ((hb.differentiable (by simp) (y 0)).hasDerivAt).const_mul 2
  have t : ∀ (F : ℝ → ℝ) (F' : ℝ), HasDerivAt F F' (y 0) → ∀ (j c : Fin 4), c ≠ 0 →
      partialDeriv c (fun z => F (z 0) * z j) y = F (y 0) * if c = j then 1 else 0 :=
    fun F F' hF j c hc => by
      have h := partialDeriv_coord_mul (i := 0) (j := j) (y := y) hF (hasDerivAt_id (y j)) c
      simp only [id_eq] at h
      rw [h, ite_eq_right hc, zero_mul, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [hessian, hx, partialDeriv_add (da.fun_mul (d 2)) (db.fun_mul (d 3)),
      t _ _ ha' 2 2 (by decide), t _ _ hb' 3 2 (by decide), ite_eq_left rfl,
      ite_eq_right (by decide), mul_one, mul_zero, add_zero]
  · rw [hessian, hy, partialDeriv_sub (db.fun_mul (d 2)) (da.fun_mul (d 3)),
      t _ _ hb' 2 2 (by decide), t _ _ ha' 3 2 (by decide), ite_eq_left rfl,
      ite_eq_right (by decide), mul_one, mul_zero, sub_zero]
  · rw [hessian, hy, partialDeriv_sub (db.fun_mul (d 2)) (da.fun_mul (d 3)),
      t _ _ hb' 2 3 (by decide), t _ _ ha' 3 3 (by decide), ite_eq_right (by decide),
      ite_eq_left rfl, mul_one, mul_zero, zero_sub]

/-- **An exact gravitational wave of any shape**: `H = a(u) (x² - y²) + 2 b(u) x y` solves the
full vacuum equation. -/
theorem satisfiesEinsteinEquation_quadraticProfile (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (κ : ℝ) :
    SatisfiesEinsteinEquation (brinkmannMetric (quadraticProfile a b ha hb)) 0 κ
      (fun _ => 0) := by
  rw [satisfiesEinsteinEquation_brinkmannMetric_iff]
  intro y
  obtain ⟨h1, -, h3⟩ := hessian_quadraticProfile (a := a) (b := b) (ha := ha) (hb := hb) y
  rw [partialDeriv_partialDeriv_eq_hessian, partialDeriv_partialDeriv_eq_hessian, h1, h3,
    add_neg_cancel]

/-- The components `R^x_{uxu} = a(u)` and `R^y_{uxu} = b(u)` of the curvature. -/
theorem riemann_quadraticProfile (y : Fin 4 → ℝ) :
    (brinkmannMetric (quadraticProfile a b ha hb)).riemann y 2 0 2 0 = a (y 0)
      ∧ (brinkmannMetric (quadraticProfile a b ha hb)).riemann y 2 0 3 0 = b (y 0) := by
  obtain ⟨h1, h2, -⟩ := hessian_quadraticProfile (a := a) (b := b) (ha := ha) (hb := hb) y
  constructor
  · rw [riemann_brinkmann]
    simp [symbols, h1]
  · rw [riemann_brinkmann]
    simp [symbols, h2]

/-- **The wave is not flat** where `(a, b) ≠ (0, 0)`. A vanishing Riemann tensor would do so in all
coordinates (`riemann_pullback`), so no change of coordinates removes the wave. -/
theorem riemann_quadraticProfile_ne_zero {y : Fin 4 → ℝ} (h : a (y 0) ≠ 0 ∨ b (y 0) ≠ 0) :
    (brinkmannMetric (quadraticProfile a b ha hb)).riemann y 2 0 ≠ 0 := fun h0 => by
  obtain ⟨h1, h2⟩ := riemann_quadraticProfile (a := a) (b := b) (ha := ha) (hb := hb) y
  rw [h0, Matrix.zero_apply] at h1 h2
  exact h.elim (fun h => h h1.symm) fun h => h h2.symm

end PhysicsMath.Relativity.GravitationalWaves
