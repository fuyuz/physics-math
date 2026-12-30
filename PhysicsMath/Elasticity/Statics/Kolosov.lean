module

public import PhysicsMath.Elasticity.Statics.PlaneFields

/-!
# Plane strain from two holomorphic functions (Kolosov and Muskhelishvili)

For holomorphic functions `φ` and `ψ` of `z = x + iy` the displacement
`2 mu (u_x + i u_y) = κ φ - z conj φ' - conj ψ`, `κ = (lam + 3 mu)/(lam + mu)`, is an equilibrium
in plane strain. With `Φ = φ'` and `Ψ = conj z φ'' + ψ'` its stresses are
`σ_xx = 2 Re Φ - Re Ψ`, `σ_yy = 2 Re Φ + Re Ψ`, `σ_xy = Im Ψ`, and the traction on a surface with
the normal `n` is `2 Re Φ n - conj (Ψ n)`.

## Physical assumptions
- Linear isotropic elasticity (`Linear/Postulates.lean`), a long body whose displacement is plane.
  The stresses do not contain `lam`; a thin plate in plane stress is described by the same fields
  with `lam` replaced by `2 lam mu/(lam + 2 mu)`.

## Main definitions
- `kolosovDisp lam mu φ ψ`, `kolosovPsi φ ψ`, `planeTraction lam mu u x n`

## Main results
- `isEquilibriumAt_kolosovDisp`
- `stress_kolosovDisp`, `planeTraction_kolosovDisp`, `planeTraction_kolosovDisp_eq_zero_iff`

## Not covered
The converse: that every plane equilibrium has this form.

## References
- N. I. Muskhelishvili, *Some Basic Problems of the Mathematical Theory of Elasticity*
-/

@[expose] public section

open Complex Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.Elasticity.Linear
open scoped ContDiff Topology Matrix ComplexConjugate

namespace PhysicsMath.Elasticity.Statics

variable {φ ψ : ℂ → ℂ} {s : Set ℂ} {lam mu : ℝ} {x : Event} {z n : ℂ}

/-- The complex displacement `κ φ - z conj φ' - conj ψ`, which is `2 mu (u_x + i u_y)`. -/
noncomputable def kolosovFun (κ : ℝ) (φ ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  κ * φ z - z * conj (deriv φ z) - conj (ψ z)

/-- **Kolosov's displacement** of plane strain from the potentials `φ` and `ψ`. -/
noncomputable def kolosovDisp (lam mu : ℝ) (φ ψ : ℂ → ℂ) : VectorField :=
  planeDisp (fun z => (kolosovFun ((lam + 3 * mu) / (lam + mu)) φ ψ z).re / (2 * mu))
    (fun z => (kolosovFun ((lam + 3 * mu) / (lam + mu)) φ ψ z).im / (2 * mu)) (fun _ => 0)

/-- The second stress potential `Ψ = conj z φ'' + ψ'`. -/
noncomputable def kolosovPsi (φ ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj z * deriv (deriv φ) z + deriv ψ z

/-- The traction `σ_·x n_x + σ_·y n_y` of a plane stress state on a surface with the normal
`n = n_x + i n_y`, as a complex number. -/
noncomputable def planeTraction (lam mu : ℝ) (u : VectorField) (x : Event) (n : ℂ) : ℂ :=
  ⟨stress lam mu u x 0 0 * n.re + stress lam mu u x 0 1 * n.im,
    stress lam mu u x 1 0 * n.re + stress lam mu u x 1 1 * n.im⟩

private theorem hasDerivAt_of_mem (hf : DifferentiableOn ℂ φ s) (hs : IsOpen s) (hz : z ∈ s) :
    HasDerivAt φ (deriv φ z) z := (hf.differentiableAt (hs.mem_nhds hz)).hasDerivAt

private theorem differentiableAt_real_conj {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f z) :
    DifferentiableAt ℝ (fun w => conj (f w)) z :=
  conjCLE.differentiableAt.comp z (hf.restrictScalars ℝ)

/-- The first derivatives of the complex displacement. -/
private theorem deriv_kolosovFun (κ : ℝ) (hφ : DifferentiableOn ℂ φ s)
    (hψ : DifferentiableOn ℂ ψ s) (hs : IsOpen s) (hz : z ∈ s) :
    DifferentiableAt ℝ (kolosovFun κ φ ψ) z ∧
      xDeriv (kolosovFun κ φ ψ) z
        = κ * deriv φ z - (conj (deriv φ z) + z * conj (deriv (deriv φ) z))
          - conj (deriv ψ z) ∧
      yDeriv (kolosovFun κ φ ψ) z
        = I * (κ * deriv φ z - conj (deriv φ z) + z * conj (deriv (deriv φ) z)
          + conj (deriv ψ z)) := by
  have h1 := hasDerivAt_of_mem hφ hs hz
  have h2 := hasDerivAt_of_mem (hφ.deriv hs) hs hz
  have h3 := hasDerivAt_of_mem hψ hs hz
  have d1 := (h1.hasFDerivAt.restrictScalars ℝ).const_mul (κ : ℂ)
  have d2 := (hasFDerivAt_id z).mul
    (conjCLE.hasFDerivAt.comp z (h2.hasFDerivAt.restrictScalars ℝ))
  have d3 := conjCLE.hasFDerivAt.comp z (h3.hasFDerivAt.restrictScalars ℝ)
  have h := (d1.sub d2).sub d3
  have hfun : kolosovFun κ φ ψ
      = ((fun w => (κ : ℂ) * φ w) - id * (conjCLE ∘ deriv φ)) - conjCLE ∘ ψ := rfl
  rw [hfun]
  refine ⟨h.differentiableAt, ?_, ?_⟩
  · rw [xDeriv, h.fderiv]
    simp
    ring
  · rw [yDeriv, h.fderiv]
    simp
    ring

/-- The derivatives of the two expressions in the first derivatives. -/
private theorem deriv_deriv_kolosovFun (κ : ℝ) (hφ : DifferentiableOn ℂ φ s)
    (hψ : DifferentiableOn ℂ ψ s) (hs : IsOpen s) (hz : z ∈ s) :
    (DifferentiableAt ℝ (xDeriv (kolosovFun κ φ ψ)) z
      ∧ DifferentiableAt ℝ (yDeriv (kolosovFun κ φ ψ)) z) ∧
    xDeriv (xDeriv (kolosovFun κ φ ψ)) z
      = κ * deriv (deriv φ) z - 2 * conj (deriv (deriv φ) z)
        - z * conj (deriv (deriv (deriv φ)) z) - conj (deriv (deriv ψ) z) ∧
    yDeriv (yDeriv (kolosovFun κ φ ψ)) z
      = -(κ * deriv (deriv φ) z) - 2 * conj (deriv (deriv φ) z)
        + z * conj (deriv (deriv (deriv φ)) z) + conj (deriv (deriv ψ) z) ∧
    xDeriv (yDeriv (kolosovFun κ φ ψ)) z
      = I * (κ * deriv (deriv φ) z + z * conj (deriv (deriv (deriv φ)) z)
        + conj (deriv (deriv ψ) z)) ∧
    yDeriv (xDeriv (kolosovFun κ φ ψ)) z
      = I * (κ * deriv (deriv φ) z + z * conj (deriv (deriv (deriv φ)) z)
        + conj (deriv (deriv ψ) z)) := by
  have h1 := hasDerivAt_of_mem (hφ.deriv hs) hs hz
  have h2 := hasDerivAt_of_mem ((hφ.deriv hs).deriv hs) hs hz
  have h3 := hasDerivAt_of_mem (hψ.deriv hs) hs hz
  have d1 := (h1.hasFDerivAt.restrictScalars ℝ).const_mul (κ : ℂ)
  have c1 := conjCLE.hasFDerivAt.comp z (h1.hasFDerivAt.restrictScalars ℝ)
  have c2 := conjCLE.hasFDerivAt.comp z (h2.hasFDerivAt.restrictScalars ℝ)
  have c3 := conjCLE.hasFDerivAt.comp z (h3.hasFDerivAt.restrictScalars ℝ)
  have m := (hasFDerivAt_id z).mul c2
  have hx := (d1.sub (c1.add m)).sub c3
  have hy := (((d1.sub c1).add m).add c3).const_mul I
  have ex : xDeriv (kolosovFun κ φ ψ) =ᶠ[𝓝 z]
      ((fun w => (κ : ℂ) * deriv φ w) - (conjCLE ∘ deriv φ + id * (conjCLE ∘ deriv (deriv φ))))
        - conjCLE ∘ deriv ψ :=
    eventually_of_mem (hs.mem_nhds hz) fun w hw => (deriv_kolosovFun κ hφ hψ hs hw).2.1
  have ey : yDeriv (kolosovFun κ φ ψ) =ᶠ[𝓝 z] fun w => I * (((((fun w => (κ : ℂ) * deriv φ w)
      - conjCLE ∘ deriv φ) + id * (conjCLE ∘ deriv (deriv φ)))
        + conjCLE ∘ deriv ψ : ℂ → ℂ) w) :=
    eventually_of_mem (hs.mem_nhds hz) fun w hw => (deriv_kolosovFun κ hφ hψ hs hw).2.2
  have fx := hx.congr_of_eventuallyEq ex
  have fy := hy.congr_of_eventuallyEq ey
  refine ⟨⟨fx.differentiableAt, fy.differentiableAt⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [xDeriv, yDeriv] at fx fy ⊢
    first
      | rw [fx.fderiv]
      | rw [fy.fderiv]
    simp
    ring_nf
  -- only the second derivative along `y` is left
  rw [I_sq]
  ring

private theorem contDiffAt_kolosovFun (κ : ℝ) (hφ : DifferentiableOn ℂ φ s)
    (hψ : DifferentiableOn ℂ ψ s) (hs : IsOpen s) (hz : z ∈ s) {m : ℕ∞ω} :
    ContDiffAt ℝ m (kolosovFun κ φ ψ) z := by
  have h1 : ContDiffAt ℝ m φ z := contDiffAt_of_differentiableOn hφ hs hz
  have h2 : ContDiffAt ℝ m (deriv φ) z := contDiffAt_of_differentiableOn (hφ.deriv hs) hs hz
  have h3 : ContDiffAt ℝ m ψ z := contDiffAt_of_differentiableOn hψ hs hz
  exact ((contDiffAt_const.mul h1).sub
    (contDiffAt_id.mul (conjCLE.contDiff.contDiffAt.comp z h2))).sub
    (conjCLE.contDiff.contDiffAt.comp z h3)

/-- The derivatives of a real linear image of the complex displacement. -/
private theorem deriv_clm_kolosovFun (L : ℂ →L[ℝ] ℝ) (κ : ℝ) (hφ : DifferentiableOn ℂ φ s)
    (hψ : DifferentiableOn ℂ ψ s) (hs : IsOpen s) (hz : z ∈ s) :
    xDeriv (fun w => L (kolosovFun κ φ ψ w)) z = L (xDeriv (kolosovFun κ φ ψ) z) ∧
    yDeriv (fun w => L (kolosovFun κ φ ψ w)) z = L (yDeriv (kolosovFun κ φ ψ) z) ∧
    xDeriv (xDeriv fun w => L (kolosovFun κ φ ψ w)) z
      = L (xDeriv (xDeriv (kolosovFun κ φ ψ)) z) ∧
    yDeriv (yDeriv fun w => L (kolosovFun κ φ ψ w)) z
      = L (yDeriv (yDeriv (kolosovFun κ φ ψ)) z) ∧
    xDeriv (yDeriv fun w => L (kolosovFun κ φ ψ w)) z
      = L (xDeriv (yDeriv (kolosovFun κ φ ψ)) z) ∧
    yDeriv (xDeriv fun w => L (kolosovFun κ φ ψ w)) z
      = L (yDeriv (xDeriv (kolosovFun κ φ ψ)) z) := by
  have hd : ∀ w ∈ s, DifferentiableAt ℝ (kolosovFun κ φ ψ) w := fun w hw =>
    (deriv_kolosovFun κ hφ hψ hs hw).1
  have ex : xDeriv (fun w => L (kolosovFun κ φ ψ w))
      =ᶠ[𝓝 z] fun w => L (xDeriv (kolosovFun κ φ ψ) w) :=
    eventually_of_mem (hs.mem_nhds hz) fun w hw => xDeriv_clm_comp L (hd w hw)
  have ey : yDeriv (fun w => L (kolosovFun κ φ ψ w))
      =ᶠ[𝓝 z] fun w => L (yDeriv (kolosovFun κ φ ψ) w) :=
    eventually_of_mem (hs.mem_nhds hz) fun w hw => yDeriv_clm_comp L (hd w hw)
  obtain ⟨⟨h1, h2⟩, -⟩ := deriv_deriv_kolosovFun κ hφ hψ hs hz
  refine ⟨xDeriv_clm_comp L (hd z hz), yDeriv_clm_comp L (hd z hz), ?_, ?_, ?_, ?_⟩
  · rw [xDeriv_congr ex, xDeriv_clm_comp L h1]
  · rw [yDeriv_congr ey, yDeriv_clm_comp L h2]
  · rw [xDeriv_congr ey, xDeriv_clm_comp L h2]
  · rw [yDeriv_congr ex, yDeriv_clm_comp L h1]

private theorem re_div_eq (c : ℝ) : (fun z : ℂ => z.re / c) = ⇑(c⁻¹ • reCLM) := by
  funext w
  simp [div_eq_inv_mul]

private theorem im_div_eq (c : ℝ) : (fun z : ℂ => z.im / c) = ⇑(c⁻¹ • imCLM) := by
  funext w
  simp [div_eq_inv_mul]

/-- **Kolosov's displacement is in equilibrium** wherever the potentials are holomorphic. -/
theorem isEquilibriumAt_kolosovDisp (h : lam + mu ≠ 0)
    (hφ : DifferentiableOn ℂ φ s) (hψ : DifferentiableOn ℂ ψ s) (hs : IsOpen s)
    (hx : complexCoord x ∈ s) : IsEquilibriumAt lam mu (kolosovDisp lam mu φ ψ) x := by
  set κ := (lam + 3 * mu) / (lam + mu) with hκ
  have hκ' : (lam + mu) * (κ - 1) = 2 * mu := by
    rw [hκ]
    field_simp
    ring
  set z := complexCoord x with hz
  have hU : (fun w => (kolosovFun κ φ ψ w).re / (2 * mu))
      = fun w => ((2 * mu)⁻¹ • reCLM) (kolosovFun κ φ ψ w) :=
    funext fun w => congrFun (re_div_eq (2 * mu)) _
  have hV : (fun w => (kolosovFun κ φ ψ w).im / (2 * mu))
      = fun w => ((2 * mu)⁻¹ • imCLM) (kolosovFun κ φ ψ w) :=
    funext fun w => congrFun (im_div_eq (2 * mu)) _
  have hc : ∀ L : ℂ →L[ℝ] ℝ, ContDiffAt ℝ 2 (fun w => L (kolosovFun κ φ ψ w)) z := fun L =>
    L.contDiff.contDiffAt.comp z (contDiffAt_kolosovFun κ hφ hψ hs hx)
  rw [kolosovDisp, ← hκ, hU, hV,
    isEquilibriumAt_planeDisp_iff (hc _) (hc _) contDiffAt_const]
  obtain ⟨-, -, u11, u22, -, u21⟩ :=
    deriv_clm_kolosovFun ((2 * mu)⁻¹ • reCLM) κ hφ hψ hs hx
  obtain ⟨-, -, v11, v22, v12, -⟩ :=
    deriv_clm_kolosovFun ((2 * mu)⁻¹ • imCLM) κ hφ hψ hs hx
  obtain ⟨-, a, b, c, d⟩ := deriv_deriv_kolosovFun κ hφ hψ hs hx
  have h0 : ∀ w : ℂ, xDeriv (fun _ : ℂ => (0 : ℝ)) w = 0 := fun w => by simp [xDeriv]
  have h1 : ∀ w : ℂ, yDeriv (fun _ : ℂ => (0 : ℝ)) w = 0 := fun w => by simp [yDeriv]
  have h2 : xDeriv (fun _ : ℂ => (0 : ℝ)) = fun _ => 0 := funext h0
  have h3 : yDeriv (fun _ : ℂ => (0 : ℝ)) = fun _ => 0 := funext h1
  rw [u11, u22, u21, v11, v22, v12, a, b, c, d, h2, h3, h0, h1]
  simp only [_root_.smul_apply, reCLM_apply, imCLM_apply, smul_eq_mul, add_re, sub_re, neg_re,
    mul_re, add_im, sub_im, neg_im, mul_im, conj_re, conj_im, I_re, I_im, ofReal_re, ofReal_im,
    re_ofNat, im_ofNat]
  refine ⟨?_, ?_, by ring⟩
  · linear_combination (2 * mu)⁻¹ * 2 * (deriv (deriv φ) z).re * hκ'
  · linear_combination -((2 * mu)⁻¹ * 2 * (deriv (deriv φ) z).im) * hκ'

/-- **The stresses**: `σ_xx = 2 Re φ' - Re Ψ`, `σ_yy = 2 Re φ' + Re Ψ`, `σ_xy = Im Ψ`. -/
theorem stress_kolosovDisp (hmu : mu ≠ 0) (h : lam + mu ≠ 0) (hφ : DifferentiableOn ℂ φ s)
    (hψ : DifferentiableOn ℂ ψ s) (hs : IsOpen s) (hx : complexCoord x ∈ s) :
    stress lam mu (kolosovDisp lam mu φ ψ) x 0 0
        = 2 * (deriv φ (complexCoord x)).re - (kolosovPsi φ ψ (complexCoord x)).re ∧
      stress lam mu (kolosovDisp lam mu φ ψ) x 1 1
        = 2 * (deriv φ (complexCoord x)).re + (kolosovPsi φ ψ (complexCoord x)).re ∧
      stress lam mu (kolosovDisp lam mu φ ψ) x 0 1 = (kolosovPsi φ ψ (complexCoord x)).im ∧
      stress lam mu (kolosovDisp lam mu φ ψ) x 1 0 = (kolosovPsi φ ψ (complexCoord x)).im := by
  set κ := (lam + 3 * mu) / (lam + mu) with hκ
  have hκ' : κ = 1 + 2 * mu / (lam + mu) := by
    rw [hκ]
    field_simp
    ring
  have hU : (fun w => (kolosovFun κ φ ψ w).re / (2 * mu))
      = fun w => ((2 * mu)⁻¹ • reCLM) (kolosovFun κ φ ψ w) :=
    funext fun w => congrFun (re_div_eq (2 * mu)) _
  have hV : (fun w => (kolosovFun κ φ ψ w).im / (2 * mu))
      = fun w => ((2 * mu)⁻¹ • imCLM) (kolosovFun κ φ ψ w) :=
    funext fun w => congrFun (im_div_eq (2 * mu)) _
  have hd : ∀ L : ℂ →L[ℝ] ℝ, DifferentiableAt ℝ (fun w => L (kolosovFun κ φ ψ w))
      (complexCoord x) := fun L =>
    L.differentiableAt.comp _ (deriv_kolosovFun κ hφ hψ hs hx).1
  have hg := gradient_planeDisp (x := x) (W := fun _ => 0) (hd ((2 * mu)⁻¹ • reCLM))
    (hd ((2 * mu)⁻¹ • imCLM)) (differentiableAt_const _)
  obtain ⟨u1, u2, -⟩ := deriv_clm_kolosovFun ((2 * mu)⁻¹ • reCLM) κ hφ hψ hs hx
  obtain ⟨v1, v2, -⟩ := deriv_clm_kolosovFun ((2 * mu)⁻¹ • imCLM) κ hφ hψ hs hx
  obtain ⟨-, a, b⟩ := deriv_kolosovFun κ hφ hψ hs hx
  have h0 : xDeriv (fun _ : ℂ => (0 : ℝ)) (complexCoord x) = 0 := by simp [xDeriv]
  have h1 : yDeriv (fun _ : ℂ => (0 : ℝ)) (complexCoord x) = 0 := by simp [yDeriv]
  rw [u1, u2, v1, v2, a, b, h0, h1, ← hU, ← hV] at hg
  have hk : gradient (kolosovDisp lam mu φ ψ) x = _ := hg
  unfold stress
  rw [hk]
  simp only [isotropicStress, kolosovPsi, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply,
    Matrix.trace_fin_three, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one, _root_.smul_apply, reCLM_apply, imCLM_apply,
    smul_eq_mul, add_re, sub_re, mul_re, add_im, sub_im, mul_im, conj_re, conj_im, I_re, I_im,
    ofReal_re, ofReal_im, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero,
    mul_one, hκ']
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **The traction** on a surface with the normal `n`: `2 Re φ' n - conj (Ψ n)`. -/
theorem planeTraction_kolosovDisp (hmu : mu ≠ 0) (h : lam + mu ≠ 0)
    (hφ : DifferentiableOn ℂ φ s) (hψ : DifferentiableOn ℂ ψ s) (hs : IsOpen s)
    (hx : complexCoord x ∈ s) (n : ℂ) :
    planeTraction lam mu (kolosovDisp lam mu φ ψ) x n
      = 2 * (deriv φ (complexCoord x)).re * n - conj (kolosovPsi φ ψ (complexCoord x) * n) := by
  obtain ⟨h00, h11, h01, h10⟩ := stress_kolosovDisp hmu h hφ hψ hs hx
  unfold planeTraction
  rw [h00, h11, h01, h10]
  refine Complex.ext ?_ ?_ <;> simp [mul_re, mul_im] <;> ring

/-- A surface element with the unit normal `n` is **free** iff `Ψ n² = 2 Re φ'`. -/
theorem planeTraction_kolosovDisp_eq_zero_iff (hmu : mu ≠ 0) (h : lam + mu ≠ 0)
    (hφ : DifferentiableOn ℂ φ s) (hψ : DifferentiableOn ℂ ψ s) (hs : IsOpen s)
    (hx : complexCoord x ∈ s) (hn : ‖n‖ = 1) :
    planeTraction lam mu (kolosovDisp lam mu φ ψ) x n = 0
      ↔ kolosovPsi φ ψ (complexCoord x) * n ^ 2 = 2 * (deriv φ (complexCoord x)).re := by
  rw [planeTraction_kolosovDisp hmu h hφ hψ hs hx, sub_eq_zero]
  set Ψ := kolosovPsi φ ψ (complexCoord x)
  set c : ℝ := (deriv φ (complexCoord x)).re
  have hn1 : conj n * n = 1 := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hn]
    simp
  constructor
  · intro e
    have e' := congrArg conj e
    simp only [conj_conj, map_mul, conj_ofReal, map_ofNat] at e'
    linear_combination -n * e' + (2 * c : ℂ) * hn1
  · intro e
    have e' : Ψ * n = 2 * c * conj n := by
      linear_combination conj n * e - (Ψ * n) * hn1
    rw [e']
    simp [map_ofNat]

end PhysicsMath.Elasticity.Statics
