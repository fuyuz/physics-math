module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PhysicsMath.Elasticity.Dislocations.Screw

/-!
# The moving screw dislocation and its relativity

A screw dislocation that moves with the speed `v` below the speed `c_t = √(mu/ρ)` of shear waves
is the static one, contracted along the motion by the factor `1/γ`, `γ = 1/√(1 - v²/c_t²)`: the
equations of motion of antiplane strain are invariant under the Lorentz transformations with the
speed `c_t`. Its energy is `γ` times the energy at rest (Frank), so the energy grows without bound as
`v` approaches `c_t`.

## Physical assumptions
- Linear isotropic elasticity (`Linear/Postulates.lean`).

## Main definitions
- `movingCoord γ v`: the contracted coordinate `γ(x₁ - v t) + i x₂`
- `movingAntiplane γ v W`, `movingScrewEnergy`

## Main results
- `isSolutionAt_movingAntiplane_im`: a Lorentz transformed antiplane equilibrium solves the
  equations of motion
- `isSolutionAt_movingScrew`
- `partialDeriv_movingScrew`: its velocity and displacement gradient
- `movingScrewEnergy_eq`: the energy between two ellipses is `γ` times the energy at rest

## Not covered
The moving edge dislocation, which is not invariant: it involves both wave speeds. Radiation from
an accelerated dislocation.

## References
- F. C. Frank, *On the Equations of Motion of Crystal Dislocations*, Proc. Phys. Soc. A **62**,
  131 (1949)
- J. D. Eshelby, *Uniformly Moving Dislocations*, Proc. Phys. Soc. A **62**, 307 (1949)
-/

@[expose] public section

open Complex Filter MeasureTheory Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.Elasticity.Linear PhysicsMath.Elasticity.Statics
open Real hiding log
open scoped Topology Matrix

namespace PhysicsMath.Elasticity.Dislocations

variable {b lam mu ρ v γ r₀ R t : ℝ} {z z₀ : ℂ} {x : Event}

/-- The **contracted coordinate** `γ(x₁ - v t) + i x₂` of an event `(t, x₁, x₂, x₃)`. -/
noncomputable def movingCoord (γ v : ℝ) : Event →L[ℝ] ℂ :=
  γ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1
      - v • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight (1 : ℂ))
    + (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).smulRight I

theorem movingCoord_apply (γ v : ℝ) (x : Event) :
    movingCoord γ v x = (γ * (x 1 - v * x 0) : ℝ) + (x 2 : ℂ) * I := by
  simp [movingCoord, Complex.real_smul]

private theorem movingCoord_single (γ v : ℝ) (κ : Fin 4) :
    movingCoord γ v (Pi.single κ 1)
      = (![((-(γ * v) : ℝ) : ℂ), (γ : ℂ), I, 0] : Fin 4 → ℂ) κ := by
  rw [movingCoord_apply]
  fin_cases κ <;> simp

/-- The antiplane displacement with the profile `W` moving with the speed `v`, contracted by `γ`. -/
noncomputable def movingAntiplane (γ v : ℝ) (W : ℂ → ℝ) : VectorField :=
  fun x => ![0, 0, W (movingCoord γ v x)]

/-- The second derivatives of `Im f / c` for a holomorphic `f`: it is harmonic, with
`∂x² = Im f'' / c`. -/
private theorem fderiv_fderiv_im_div {f : ℂ → ℂ} {s : Set ℂ} (hf : DifferentiableOn ℂ f s)
    (hs : IsOpen s) {z : ℂ} (hz : z ∈ s) (c : ℝ) :
    let W : ℂ → ℝ := fun w => (f w).im / c
    let a : ℝ := (deriv (deriv f) z).im / c
    (∀ p q : ℝ, fderiv ℝ (fun w => fderiv ℝ W w (p : ℂ)) z (q : ℂ) = p * q * a) ∧
      fderiv ℝ (fun w => fderiv ℝ W w I) z I = -a := by
  intro W' a'
  set W : ℂ → ℝ := fun w => (f w).im / c with hW
  have hd : ∀ w ∈ s, HasDerivAt f (deriv f w) w := fun w hw =>
    (hf.differentiableAt (hs.mem_nhds hw)).hasDerivAt
  have hd' : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
    ((hf.deriv hs).differentiableAt (hs.mem_nhds hz)).hasDerivAt
  set a := (deriv (deriv f) z).im / c with ha
  have hx1 : ∀ p q : ℝ, fderiv ℝ (fun w => fderiv ℝ W w (p : ℂ)) z (q : ℂ) = p * q * a := by
    intro p q
    have e : (fun w => fderiv ℝ W w (p : ℂ)) =ᶠ[𝓝 z] fun w => p * ((deriv f w).im / c) := by
      refine eventually_of_mem (hs.mem_nhds hz) fun w hw => ?_
      have h1 : (p : ℂ) = p • (1 : ℂ) := by rw [Complex.real_smul, mul_one]
      simp only [h1, map_smul, smul_eq_mul]
      rw [← (xDeriv_im_holomorphic (hd w hw) c).1]
      rfl
    have h3 := (xDeriv_im_holomorphic hd' c).1
    have h4 : DifferentiableAt ℝ (fun w => (deriv f w).im / c) z := by
      have him : DifferentiableAt ℝ (fun w => (deriv f w).im) z :=
        imCLM.differentiableAt.comp z (hd'.differentiableAt.restrictScalars ℝ)
      simpa only [div_eq_mul_inv] using him.mul_const c⁻¹
    have h5 : (q : ℂ) = q • (1 : ℂ) := by rw [Complex.real_smul, mul_one]
    rw [e.fderiv_eq, fderiv_const_mul h4, h5, map_smul, _root_.smul_apply, smul_eq_mul,
      smul_eq_mul, show fderiv ℝ (fun w => (deriv f w).im / c) z 1 = a from h3]
    ring
  have hy1 : fderiv ℝ (fun w => fderiv ℝ W w I) z I = -a := by
    have e : (fun w => fderiv ℝ W w I) =ᶠ[𝓝 z] fun w => (I * deriv f w).im / c := by
      refine eventually_of_mem (hs.mem_nhds hz) fun w hw => ?_
      beta_reduce
      rw [show fderiv ℝ W w I = _ from (xDeriv_im_holomorphic (hd w hw) c).2]
      simp
    have h3 : HasDerivAt (fun w => I * deriv f w) (I * deriv (deriv f) z) z :=
      hd'.const_mul I
    rw [e.fderiv_eq]
    refine (xDeriv_im_holomorphic h3 c).2.trans ?_
    simp [ha, neg_div]
  exact ⟨hx1, hy1⟩

/-- **Lorentz invariance of antiplane strain**: if `f` is holomorphic and
`γ² (mu - ρ v²) = mu`, the displacement `Im f / c` taken in the contracted coordinate solves the
equations of motion. -/
theorem isSolutionAt_movingAntiplane_im {f : ℂ → ℂ} {s : Set ℂ} (hf : DifferentiableOn ℂ f s)
    (hs : IsOpen s) (hγ : γ ^ 2 * (mu - ρ * v ^ 2) = mu) (hx : movingCoord γ v x ∈ s)
    (lam c : ℝ) :
    IsSolutionAt ρ lam mu (movingAntiplane γ v fun w => (f w).im / c) x := by
  set L := movingCoord γ v with hL
  set W : ℂ → ℝ := fun w => (f w).im / c with hW
  have hcd : ∀ w ∈ s, ContDiffAt ℝ 2 W w := fun w hw =>
    (imCLM.contDiff.contDiffAt.comp _ (contDiffAt_of_differentiableOn hf hs hw)).div_const _
  have h0 : ∀ i : Fin 3, i ≠ 2 → (fun y => movingAntiplane γ v W y i) = fun _ => 0 := by
    intro i hi
    funext y
    fin_cases i
    · rfl
    · rfl
    · exact absurd rfl hi
  have h2 : (fun y => movingAntiplane γ v W y 2) = fun y => W (L y) := rfl
  have hzero : ∀ (κ : Fin 4) (y : Event), partialDeriv κ (fun _ : Event => (0 : ℝ)) y = 0 := by
    intro κ y
    simp [partialDeriv]
  have hzero' : ∀ κ : Fin 4, partialDeriv κ (fun _ : Event => (0 : ℝ)) = fun _ => 0 :=
    fun κ => funext (hzero κ)
  have hev : ∀ᶠ y in 𝓝 x, L y ∈ s := L.continuous.continuousAt.eventually (hs.mem_nhds hx)
  have hdiv : spatialDiv (movingAntiplane γ v W) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hev] with y hy
    have h3 : partialDeriv 3 (fun y => W (L y)) y = 0 := by
      rw [partialDeriv_comp_planeClm L ((hcd _ hy).differentiableAt two_ne_zero), hL,
        movingCoord_single]
      exact map_zero _
    rw [spatialDiv, Fin.sum_univ_three]
    rw [h0 0 (by decide), h0 1 (by decide), h2, hzero, hzero, zero_add, zero_add]
    exact h3
  have hgrad : ∀ i : Fin 3, partialDeriv i.succ (spatialDiv (movingAntiplane γ v W)) x = 0 := by
    intro i
    rw [partialDeriv, hdiv.fderiv_eq]
    simp
  have hreg : ContDiffAt ℝ 2 (movingAntiplane γ v W) x := by
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact (hcd _ hx).comp x L.contDiff.contDiffAt
  refine ⟨hreg, fun i => ?_⟩
  rw [hgrad, mul_zero, zero_add]
  by_cases hi : i = 2
  swap
  · simp [spatialLaplacian, h0 i hi, hzero', hzero]
  subst hi
  -- the second derivatives of the profile
  set a := (deriv (deriv f) (L x)).im / c with ha
  obtain ⟨hx1, hy1⟩ : (∀ p q : ℝ, fderiv ℝ (fun w => fderiv ℝ W w (p : ℂ)) (L x) (q : ℂ)
        = p * q * a) ∧ fderiv ℝ (fun w => fderiv ℝ W w I) (L x) I = -a :=
    fderiv_fderiv_im_div hf hs hx c
  have hsec : ∀ α β : Fin 4, partialDeriv α (partialDeriv β fun y => W (L y)) x
      = fderiv ℝ (fun w => fderiv ℝ W w
          ((![((-(γ * v) : ℝ) : ℂ), (γ : ℂ), I, 0] : Fin 4 → ℂ) β)) (L x)
          ((![((-(γ * v) : ℝ) : ℂ), (γ : ℂ), I, 0] : Fin 4 → ℂ) α) := by
    intro α β
    rw [partialDeriv_partialDeriv_comp_planeClm L (hcd _ hx), hL, movingCoord_single,
      movingCoord_single]
  have htt : partialDeriv 0 (partialDeriv 0 fun y => W (L y)) x = (γ * v) ^ 2 * a := by
    rw [hsec]
    refine (hx1 (-(γ * v)) (-(γ * v))).trans ?_
    ring
  have h11 : partialDeriv 1 (partialDeriv 1 fun y => W (L y)) x = γ ^ 2 * a := by
    rw [hsec, sq]
    exact hx1 γ γ
  have h22 : partialDeriv 2 (partialDeriv 2 fun y => W (L y)) x = -a := by
    rw [hsec]
    exact hy1
  have h33 : partialDeriv 3 (partialDeriv 3 fun y => W (L y)) x = 0 := by
    rw [hsec]
    exact map_zero _
  simp only [spatialLaplacian, Fin.sum_univ_three, h2, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]
  rw [htt, h11, h22, h33]
  linear_combination -a * hγ

private theorem lorentz_factor (hmu : 0 < mu) (hv : ρ * v ^ 2 < mu) :
    (√(1 - ρ * v ^ 2 / mu))⁻¹ ^ 2 * (mu - ρ * v ^ 2) = mu := by
  have h : 0 < 1 - ρ * v ^ 2 / mu := by
    rw [sub_pos, div_lt_one hmu]
    exact hv
  have h' : mu - ρ * v ^ 2 ≠ 0 := (sub_pos.2 hv).ne'
  rw [inv_pow, sq_sqrt h.le]
  field_simp

/-- **The moving screw dislocation** solves the equations of motion, for every speed below the
speed of shear waves. -/
theorem isSolutionAt_movingScrew (lam : ℝ) (hmu : 0 < mu) (hv : ρ * v ^ 2 < mu) (hz₀ : z₀ ≠ 0)
    (hx : movingCoord (√(1 - ρ * v ^ 2 / mu))⁻¹ v x / z₀ ∈ slitPlane) :
    IsSolutionAt ρ lam mu
      (movingAntiplane (√(1 - ρ * v ^ 2 / mu))⁻¹ v (screwBranch b z₀)) x := by
  have h : screwBranch b z₀ = fun w => (((b / (2 * π) : ℝ) : ℂ) * log (w / z₀)).im / 1 := by
    funext w
    rw [screwBranch, im_ofReal_mul, div_one]
  rw [h]
  exact isSolutionAt_movingAntiplane_im (s := {w | w / z₀ ∈ slitPlane})
    (fun _ hw => (hasDerivAt_screwPotential hz₀ hw).differentiableAt.differentiableWithinAt)
    (isOpen_slitPlane.preimage (continuous_id.div_const z₀)) (lorentz_factor hmu hv) hx lam 1

/-- The **velocity and the displacement gradient** of the moving screw dislocation, in terms of
the static gradient at the contracted point. -/
theorem partialDeriv_movingScrew (hz₀ : z₀ ≠ 0) (hx : movingCoord γ v x / z₀ ∈ slitPlane) :
    partialDeriv 0 (fun y => movingAntiplane γ v (screwBranch b z₀) y 2) x
        = -(γ * v) * (screwGradient b (movingCoord γ v x)).re ∧
      partialDeriv 1 (fun y => movingAntiplane γ v (screwBranch b z₀) y 2) x
        = γ * (screwGradient b (movingCoord γ v x)).re ∧
      partialDeriv 2 (fun y => movingAntiplane γ v (screwBranch b z₀) y 2) x
        = (screwGradient b (movingCoord γ v x)).im := by
  have h := hasFDerivAt_screwBranch (b := b) hz₀ hx
  have h2 : (fun y => movingAntiplane γ v (screwBranch b z₀) y 2)
      = fun y => screwBranch b z₀ (movingCoord γ v y) := rfl
  simp only [h2, partialDeriv_comp_planeClm _ h.differentiableAt, h.fderiv, movingCoord_single]
  simp [mul_comm]

/-- The energy per length and area of the moving screw dislocation, kinetic and elastic, as a
function of the contracted point. -/
noncomputable def movingScrewDensity (ρ mu b γ v : ℝ) (z : ℂ) : ℝ :=
  ρ / 2 * (-(γ * v) * (screwGradient b z).re) ^ 2
    + mu / 2 * ((γ * (screwGradient b z).re) ^ 2 + (screwGradient b z).im ^ 2)

/-- The energy per length of the moving screw dislocation at the time `t`, between the ellipses
`r₀² < γ²(x - v t)² + y² ≤ R²` that move with it. -/
noncomputable def movingScrewEnergy (ρ mu b γ v r₀ R t : ℝ) : ℝ :=
  ∫ p in {p : ℂ | ‖movingCoord γ v ![t, p.re, p.im, 0]‖ ∈ Ioc r₀ R},
    movingScrewDensity ρ mu b γ v (movingCoord γ v ![t, p.re, p.im, 0])

/-- Contracting the coordinate along the motion divides areas by `γ`. -/
private theorem setIntegral_contract (hγ : 0 < γ) (c : ℝ) (g : ℂ → ℝ) {s : Set ℂ}
    (hs : MeasurableSet s) :
    ∫ p in (fun p : ℂ => ((γ * (p.re - c) : ℝ) : ℂ) + (p.im : ℂ) * I) ⁻¹' s,
        g (((γ * (p.re - c) : ℝ) : ℂ) + (p.im : ℂ) * I) = γ⁻¹ * ∫ z in s, g z := by
  set T : ℂ → ℂ := fun p => ((γ * (p.re - c) : ℝ) : ℂ) + (p.im : ℂ) * I with hT
  set A : ℂ →L[ℝ] ℂ := (γ • reCLM).smulRight (1 : ℂ) + imCLM.smulRight I with hA
  have hd : ∀ p, HasFDerivAt T A p := by
    intro p
    have h : T = fun p => A p - ((γ * c : ℝ) : ℂ) := by
      funext p
      simp [hT, hA, Complex.real_smul]
      ring
    rw [h]
    exact A.hasFDerivAt.sub_const _
  have hinj : Function.Injective T := by
    intro p q h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [hT, hγ.ne'] at h1 h2
    exact Complex.ext h1 h2
  have himg : T '' (T ⁻¹' s) = s := by
    refine image_preimage_eq s fun w => ⟨((w.re / γ + c : ℝ) : ℂ) + (w.im : ℂ) * I, ?_⟩
    refine Complex.ext ?_ ?_
    · simp [hT]
      field_simp
    · simp [hT]
  have hdet : A.det = γ := by
    have h : LinearMap.toMatrix basisOneI basisOneI (A : ℂ →ₗ[ℝ] ℂ) = !![γ, 0; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, hA]
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, h,
      Matrix.det_fin_two_of]
    ring
  have hTm : Measurable T := by
    rw [hT]
    fun_prop
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume (f' := fun _ => A)
    (hTm hs) (fun p _ => (hd p).hasFDerivWithinAt) hinj.injOn g
  rw [himg, hdet, abs_of_pos hγ] at h
  rw [h]
  simp only [smul_eq_mul]
  rw [integral_const_mul, inv_mul_cancel_left₀ hγ.ne']

private theorem integrableOn_sq_of_le (h0 : 0 < r₀) {g : ℂ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, |g z| ≤ C / ‖z‖) : IntegrableOn (fun z => g z ^ 2) (annulus r₀ R) := by
  have hfin : volume (annulus r₀ R) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono fun z hz => ?_)
      (measure_closedBall_lt_top (x := (0 : ℂ)) (r := R))
    simpa using hz.2
  have := isFiniteMeasure_restrict.2 hfin.ne
  refine Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable ((|C| / r₀) ^ 2) ?_
  refine (ae_restrict_mem (measurableSet_annulus r₀ R)).mono fun z hz => ?_
  have h1 : |g z| ≤ |C| / r₀ := (hC z).trans <| (div_le_div_of_nonneg_right (le_abs_self C)
    (norm_nonneg z)).trans (div_le_div_of_nonneg_left (abs_nonneg C) h0 hz.1.le)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- The two components of the gradient carry the same energy, each half of it. -/
private theorem integral_screwGradient_sq (h0 : 0 < r₀) (h : r₀ ≤ R) :
    IntegrableOn (fun z => (screwGradient b z).re ^ 2) (annulus r₀ R)
      ∧ IntegrableOn (fun z => (screwGradient b z).im ^ 2) (annulus r₀ R)
      ∧ ∫ z in annulus r₀ R, (screwGradient b z).re ^ 2
        = b ^ 2 / (4 * π) * Real.log (R / r₀)
      ∧ ∫ z in annulus r₀ R, (screwGradient b z).im ^ 2
        = b ^ 2 / (4 * π) * Real.log (R / r₀) := by
  have hm : Measurable (screwGradient b) := by
    unfold screwGradient
    fun_prop
  have hn : ∀ z, ‖screwGradient b z‖ = |b / (2 * π)| / ‖z‖ := fun z => by
    rw [norm_screwGradient, div_eq_mul_inv _ ‖z‖]
  have h1 : IntegrableOn (fun z => (screwGradient b z).re ^ 2) (annulus r₀ R) :=
    integrableOn_sq_of_le h0 (measurable_re.comp hm)
    fun z => (abs_re_le_norm _).trans_eq (hn z)
  have h2 : IntegrableOn (fun z => (screwGradient b z).im ^ 2) (annulus r₀ R) :=
    integrableOn_sq_of_le h0 (measurable_im.comp hm)
    fun z => (abs_im_le_norm _).trans_eq (hn z)
  -- a quarter turn exchanges the two components
  have heq : ∫ z in annulus r₀ R, (screwGradient b z).re ^ 2
      = ∫ z in annulus r₀ R, (screwGradient b z).im ^ 2 := by
    have hrot := (rotation (Circle.exp (π / 2))).measurePreserving.setIntegral_preimage_emb
      (rotation (Circle.exp (π / 2))).toHomeomorph.measurableEmbedding
      (fun z => (screwGradient b z).re ^ 2) (annulus r₀ R)
    have hr : ∀ z, rotation (Circle.exp (π / 2)) z = I * z := by
      intro z
      rw [rotation_apply, Circle.coe_exp, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]
    have hs : rotation (Circle.exp (π / 2)) ⁻¹' annulus r₀ R = annulus r₀ R := by
      ext z
      simp [annulus, hr]
    rw [hs] at hrot
    rw [← hrot]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h3 : normSq (I * z) = normSq z := by rw [normSq_mul, normSq_I, one_mul]
    have h4 : (screwGradient b (I * z)).re = -(screwGradient b z).im := by
      rw [screwGradient_re, screwGradient_im, h3]
      simp
    simp only [hr, h4, neg_sq]
  have hsum : (∫ z in annulus r₀ R, (screwGradient b z).re ^ 2)
      + ∫ z in annulus r₀ R, (screwGradient b z).im ^ 2
      = b ^ 2 / (2 * π) * Real.log (R / r₀) := by
    rw [← integral_add h1 h2]
    have h3 : ∀ z, (screwGradient b z).re ^ 2 + (screwGradient b z).im ^ 2
        = (b / (2 * π)) ^ 2 * (‖z‖ ^ 2)⁻¹ := by
      intro z
      have h4 : ‖screwGradient b z‖ ^ 2
          = (screwGradient b z).re ^ 2 + (screwGradient b z).im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply, sq, sq]
      rw [← h4, hn, div_pow, sq_abs, div_eq_mul_inv]
    simp only [h3]
    rw [integral_const_mul, integral_annulus_inv_sq h0 h]
    field_simp
  refine ⟨h1, h2, ?_, ?_⟩
  · linear_combination (hsum + heq) / 2
  · linear_combination (hsum - heq) / 2

/-- **Frank's formula**: the energy of the moving screw dislocation is `γ` times its energy at
rest, `(mu b² / 4π) log (R / r₀)`. -/
theorem movingScrewEnergy_eq (lam : ℝ) (hγ : 0 < γ) (hγv : γ ^ 2 * (mu - ρ * v ^ 2) = mu)
    (h0 : 0 < r₀) (h : r₀ ≤ R) :
    movingScrewEnergy ρ mu b γ v r₀ R t = γ * screwEnergy lam mu b r₀ R := by
  have hT : ∀ p : ℂ, movingCoord γ v ![t, p.re, p.im, 0]
      = ((γ * (p.re - v * t) : ℝ) : ℂ) + (p.im : ℂ) * I := fun p => by
    simp [movingCoord_apply]
  have h1 : movingScrewEnergy ρ mu b γ v r₀ R t
      = γ⁻¹ * ∫ z in annulus r₀ R, movingScrewDensity ρ mu b γ v z := by
    unfold movingScrewEnergy
    simp only [hT]
    exact setIntegral_contract hγ (v * t) (movingScrewDensity ρ mu b γ v)
      (measurableSet_annulus r₀ R)
  obtain ⟨i1, i2, e1, e2⟩ := integral_screwGradient_sq (b := b) h0 h
  have h2 : ∀ z, movingScrewDensity ρ mu b γ v z
      = (ρ * (γ * v) ^ 2 + mu * γ ^ 2) / 2 * (screwGradient b z).re ^ 2
        + mu / 2 * (screwGradient b z).im ^ 2 := by
    intro z
    unfold movingScrewDensity
    ring
  rw [h1, screwEnergy_eq h0 h]
  simp only [h2]
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    e1, e2]
  have hγ0 := hγ.ne'
  field_simp
  linear_combination -(b ^ 2 * Real.log (R / r₀)) * hγv

end PhysicsMath.Elasticity.Dislocations
