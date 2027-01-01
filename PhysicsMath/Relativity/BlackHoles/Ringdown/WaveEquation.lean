module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.Mathematics.ComplexPartialDeriv
public import PhysicsMath.Mathematics.PotentialWave
public import PhysicsMath.Mathematics.PseudoRiemannian.DAlembertian
public import PhysicsMath.Relativity.BlackHoles.Ringdown.Potentials
public import PhysicsMath.Relativity.General.Examples.Schwarzschild

/-!
# From the black hole to a wave equation on a line

A scalar field `Φ = ψ(x⁰, x) Y(θ, φ)/r` on Schwarzschild's spacetime, with `x = r_*(r)` the
tortoise radius, `x⁰ = ct`, and `Y` an eigenfunction of the Laplace operator of the sphere with the
eigenvalue `-l(l+1)`, has `□Φ = (Y/(r f)) (∂_0²ψ - ∂_x²ψ + V ψ)` with the potential
`V = f (l(l+1)/r² + r_s/r³)` of Regge and Wheeler for `s = 0`. So `□Φ = 0` is a wave equation on a
whole line.

## Physical assumptions
- The scalar wave equation `□Φ = 0` for a test field on Schwarzschild's metric.

## Main definitions
- `sphericalLaplacian`
- `schwarzschildWave rs ψ Y`: the field `ψ(x⁰, r_*(r)) Y(θ, φ)/r`

## Main results
- `dAlembertian_schwarzschildWave`
- `dAlembertian_schwarzschildWave_eq_zero_iff`
- `dAlembertian_schwarzschildWave_of_isPotentialWave`
- `sphericalLaplacian_cos`: `cos θ` belongs to `l = 1`

## Not covered
The completeness of the spherical harmonics, so that every field is a sum of such modes. Fields of
spin one and two.

## References
- T. Regge, J. A. Wheeler, *Stability of a Schwarzschild singularity*, Phys. Rev. 108, 1063 (1957)
-/

@[expose] public section

open scoped Topology Matrix ContDiff
open Filter Set Complex PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

variable {rs : ℝ} {l : ℕ} {y : Fin 4 → ℝ} {ψ Y : ℝ × ℝ → ℂ}

/-- The Laplace operator `(1/sin θ) ∂_θ (sin θ ∂_θ Y) + (1/sin² θ) ∂_φ² Y` of the unit sphere,
for a function of `(θ, φ)`. -/
noncomputable def sphericalLaplacian (Y : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (Real.sin p.1)⁻¹ • fstDeriv (fun q => Real.sin q.1 • fstDeriv Y q) p
    + (Real.sin p.1 ^ 2)⁻¹ • sndDeriv (sndDeriv Y) p

/-- **`cos θ` is an eigenfunction with `l = 1`**. -/
theorem sphericalLaplacian_cos {p : ℝ × ℝ} (hp : Real.sin p.1 ≠ 0) :
    sphericalLaplacian (fun q => (Real.cos q.1 : ℂ)) p = -2 * (Real.cos p.1 : ℂ) := by
  have hc : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => (Real.cos q.1 : ℂ)) q := fun q =>
    ((Real.hasDerivAt_cos q.1).ofReal_comp.differentiableAt).comp q differentiableAt_fst
  have d1 : fstDeriv (fun q : ℝ × ℝ => (Real.cos q.1 : ℂ))
      = fun q => ((-Real.sin q.1 : ℝ) : ℂ) := funext fun q =>
    (hasDerivAt_fstDeriv (hc q)).unique (Real.hasDerivAt_cos q.1).ofReal_comp
  have d2 : sndDeriv (fun q : ℝ × ℝ => (Real.cos q.1 : ℂ)) = fun _ => 0 := funext fun q =>
    (hasDerivAt_sndDeriv (hc q)).unique (hasDerivAt_const q.2 (Real.cos q.1 : ℂ))
  have d3 : sndDeriv (fun _ : ℝ × ℝ => (0 : ℂ)) p = 0 := by
    rw [sndDeriv, fderiv_fun_const]
    simp
  have d4 : fstDeriv (fun q : ℝ × ℝ => Real.sin q.1 • ((-Real.sin q.1 : ℝ) : ℂ)) p
      = ((-(2 * Real.sin p.1 * Real.cos p.1) : ℝ) : ℂ) := by
    have e : (fun q : ℝ × ℝ => Real.sin q.1 • ((-Real.sin q.1 : ℝ) : ℂ))
        = fun q => ((-(Real.sin q.1 ^ 2) : ℝ) : ℂ) := funext fun q => by
      rw [real_smul]
      push_cast
      ring
    have h : HasDerivAt (fun θ => ((-(Real.sin θ ^ 2) : ℝ) : ℂ))
        ((-(2 * Real.sin p.1 * Real.cos p.1) : ℝ) : ℂ) p.1 := by
      refine (((Real.hasDerivAt_sin p.1).fun_pow 2).fun_neg.congr_deriv ?_).ofReal_comp
      push_cast
      ring
    rw [e]
    exact (hasDerivAt_fstDeriv (f := fun q : ℝ × ℝ => ((-(Real.sin q.1 ^ 2) : ℝ) : ℂ))
      (p := (p.1, p.2)) (h.differentiableAt.comp p differentiableAt_fst)).unique h
  rw [sphericalLaplacian, d1, d2, d3, d4, smul_zero, add_zero, real_smul]
  have hs : (Real.sin p.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 hp
  push_cast at hs ⊢
  field_simp

/-- The field `ψ(x⁰, r_*(r)) Y(θ, φ)/r` in the coordinates `(x⁰, r, θ, φ)`. -/
noncomputable def schwarzschildWave (rs : ℝ) (ψ Y : ℝ × ℝ → ℂ) (y : Fin 4 → ℝ) : ℂ :=
  ψ (y 0, tortoise rs (y 1)) * Y (y 2, y 3) / (y 1 : ℂ)

private theorem partialDeriv_eq_of_line {F : (Fin 4 → ℝ) → ℂ} {z : Fin 4 → ℝ} {i : Fin 4}
    {F' : ℂ} (hF : DifferentiableAt ℝ F z)
    (h : HasDerivAt (fun t : ℝ => F (Function.update z i t)) F' (z i)) :
    partialDeriv i F z = F' := by
  have hl : HasDerivAt (fun t : ℝ => Function.update z i t) (Pi.single i 1) (z i) :=
    hasDerivAt_update z i (z i)
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq (z i) hl (by simp)).unique h

private theorem sqrt_abs_det_schwarzschildMetric (hrs : 0 ≤ rs)
    (hy : y ∈ (schwarzschildMetric rs hrs).domain) :
    √|((schwarzschildMetric rs hrs).toFun y).det| = y 1 ^ 2 * Real.sin (y 2) := by
  obtain ⟨-, -, h3, -⟩ := ne_zero_of_mem hrs hy
  have hs := Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2
  have hdet : ((schwarzschildMetric rs hrs).toFun y).det
      = -(y 1 ^ 2 * Real.sin (y 2)) ^ 2 := by
    change (Matrix.diagonal fun a => schwarzschildDiagonal rs a y).det = _
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [schwarzschildDiagonal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
  rw [hdet, abs_neg, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg (sq_nonneg _) hs.le)]

private theorem flux_eq (hrs : 0 ≤ rs) (hy : y ∈ (schwarzschildMetric rs hrs).domain)
    (Φ : (Fin 4 → ℝ) → ℂ) (a : Fin 4) :
    √|((schwarzschildMetric rs hrs).toFun y).det|
        • ∑ b, (schwarzschildMetric rs hrs).inverse y a b • partialDeriv b Φ y
      = (y 1 ^ 2 * Real.sin (y 2) * (schwarzschildDiagonal rs a y)⁻¹) • partialDeriv a Φ y := by
  have hinv : (schwarzschildMetric rs hrs).inverse y
      = Matrix.diagonal fun a => (schwarzschildDiagonal rs a y)⁻¹ :=
    ChartMetric.inverse_ofDiagonal hy
  rw [sqrt_abs_det_schwarzschildMetric hrs hy, hinv, Finset.sum_eq_single a,
    Matrix.diagonal_apply_eq,
    smul_smul]
  · intro b _ hb
    rw [Matrix.diagonal_apply_ne _ hb.symm, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The partial derivatives of a product `c(r) d(θ) u(x⁰, r_*(r)) Z(θ, φ)`. -/
private theorem partialDeriv_separated (hrs : 0 < rs) {c d : ℝ → ℝ} {c' d' : ℝ}
    {u Z : ℝ × ℝ → ℂ} (hu : Differentiable ℝ u) (hZ : Differentiable ℝ Z)
    (hr : rs < y 1) (hc : HasDerivAt c c' (y 1)) (hd : HasDerivAt d d' (y 2)) (i : Fin 4) :
    partialDeriv i (fun z => ((c (z 1) * d (z 2) : ℝ) : ℂ)
        * (u (z 0, tortoise rs (z 1)) * Z (z 2, z 3))) y
      = ![((c (y 1) * d (y 2) : ℝ) : ℂ)
            * (fstDeriv u (y 0, tortoise rs (y 1)) * Z (y 2, y 3)),
          ((d (y 2) : ℝ) : ℂ) * ((c' : ℂ) * u (y 0, tortoise rs (y 1))
              + (c (y 1) : ℂ) * (((1 - rs / y 1)⁻¹ : ℝ) : ℂ)
                * sndDeriv u (y 0, tortoise rs (y 1))) * Z (y 2, y 3),
          ((c (y 1) : ℝ) : ℂ) * u (y 0, tortoise rs (y 1))
            * ((d' : ℂ) * Z (y 2, y 3) + (d (y 2) : ℂ) * fstDeriv Z (y 2, y 3)),
          ((c (y 1) * d (y 2) : ℝ) : ℂ)
            * (u (y 0, tortoise rs (y 1)) * sndDeriv Z (y 2, y 3))] i := by
  have htor := hasDerivAt_tortoise hrs hr
  have hco : ∀ k : Fin 4, DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z k) y := fun k =>
    differentiableAt_apply k y
  have hF : DifferentiableAt ℝ (fun z => ((c (z 1) * d (z 2) : ℝ) : ℂ)
      * (u (z 0, tortoise rs (z 1)) * Z (z 2, z 3))) y := by
    have h1 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => c (z 1) * d (z 2)) y :=
      (hc.differentiableAt.comp y (f := fun z : Fin 4 → ℝ => z 1) (hco 1)).mul
        (hd.differentiableAt.comp y (f := fun z : Fin 4 → ℝ => z 2) (hco 2))
    have h2 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => u (z 0, tortoise rs (z 1))) y :=
      (hu _).comp y ((hco 0).prodMk
        (htor.differentiableAt.comp y (f := fun z : Fin 4 → ℝ => z 1) (hco 1)))
    have h3 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => Z (z 2, z 3)) y :=
      (hZ _).comp y ((hco 2).prodMk (hco 3))
    exact (ofRealCLM.differentiableAt.comp y h1).mul (h2.mul h3)
  refine partialDeriv_eq_of_line hF ?_
  have hu1 : HasDerivAt (fun s => u (y 0, s)) (sndDeriv u (y 0, tortoise rs (y 1)))
      (tortoise rs (y 1)) := hasDerivAt_sndDeriv (p := (y 0, tortoise rs (y 1))) (hu _)
  have hx : HasDerivAt (fun r => u (y 0, tortoise rs r))
      ((1 - rs / y 1)⁻¹ • sndDeriv u (y 0, tortoise rs (y 1))) (y 1) := hu1.scomp (y 1) htor
  fin_cases i <;> simp only [Function.update_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceEq, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  · exact ((hasDerivAt_fstDeriv (p := (y 0, tortoise rs (y 1))) (hu _)).mul_const _).const_mul _
  · refine (((hc.mul_const (d (y 2))).ofReal_comp).fun_mul (hx.mul_const _)).congr_deriv ?_
    rw [real_smul]
    push_cast
    ring
  · refine (((hd.const_mul (c (y 1))).ofReal_comp).fun_mul
      ((hasDerivAt_fstDeriv (p := (y 2, y 3)) (hZ _)).const_mul _)).congr_deriv ?_
    push_cast
    ring
  · exact ((hasDerivAt_sndDeriv (p := (y 2, y 3)) (hZ _)).const_mul _).const_mul _

/-- **The wave operator of a separated field**: `□Φ = (Y/(r f)) (∂_0²ψ - ∂_x²ψ + Vψ)` at
`x = r_*(r)`, with the potential of Regge and Wheeler for spin `0`. -/
theorem dAlembertian_schwarzschildWave (hrs : 0 < rs)
    (hy : y ∈ (schwarzschildMetric rs hrs.le).domain) (hψ : ContDiff ℝ 2 ψ) (hY : ContDiff ℝ 2 Y)
    (hang : sphericalLaplacian Y (y 2, y 3) = -(l * (l + 1)) * Y (y 2, y 3)) :
    dAlembertian (schwarzschildMetric rs hrs.le) (schwarzschildWave rs ψ Y) y
      = Y (y 2, y 3) / ((y 1 * (1 - rs / y 1) : ℝ) : ℂ)
        * (fstDeriv (fstDeriv ψ) (y 0, tortoise rs (y 1))
          - sndDeriv (sndDeriv ψ) (y 0, tortoise rs (y 1))
          + (reggeWheelerPotential rs 0 l (y 1) : ℂ) * ψ (y 0, tortoise rs (y 1))) := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_zero_of_mem hrs.le hy
  have hr : rs < y 1 := hy.1
  have hψ1 : ContDiff ℝ 1 (fstDeriv ψ) := contDiff_fstDeriv (n := 1) hψ
  have hψ2 : ContDiff ℝ 1 (sndDeriv ψ) := contDiff_sndDeriv (n := 1) hψ
  have hY1 : ContDiff ℝ 1 (fstDeriv Y) := contDiff_fstDeriv (n := 1) hY
  have hY2 : ContDiff ℝ 1 (sndDeriv Y) := contDiff_sndDeriv (n := 1) hY
  have dψ := hψ.differentiable two_ne_zero
  have dψ1 := hψ1.differentiable one_ne_zero
  have dψ2 := hψ2.differentiable one_ne_zero
  have dY := hY.differentiable two_ne_zero
  have dY1 := hY1.differentiable one_ne_zero
  have dY2 := hY2.differentiable one_ne_zero
  -- the four components of the flux near `y`
  have near : ∀ᶠ z in 𝓝 y, z ∈ (schwarzschildMetric rs hrs.le).domain :=
    (schwarzschildMetric rs hrs.le).isOpen_domain.mem_nhds hy
  have dPhi : ∀ z ∈ (schwarzschildMetric rs hrs.le).domain, ∀ i : Fin 4,
      partialDeriv i (schwarzschildWave rs ψ Y) z
        = ![(((z 1)⁻¹ : ℝ) : ℂ) * (fstDeriv ψ (z 0, tortoise rs (z 1)) * Y (z 2, z 3)),
          ((-((z 1) ^ 2)⁻¹ : ℝ) : ℂ) * ψ (z 0, tortoise rs (z 1)) * Y (z 2, z 3)
            + (((z 1)⁻¹ * (1 - rs / z 1)⁻¹ : ℝ) : ℂ)
              * sndDeriv ψ (z 0, tortoise rs (z 1)) * Y (z 2, z 3),
          (((z 1)⁻¹ : ℝ) : ℂ) * ψ (z 0, tortoise rs (z 1)) * fstDeriv Y (z 2, z 3),
          (((z 1)⁻¹ : ℝ) : ℂ) * (ψ (z 0, tortoise rs (z 1)) * sndDeriv Y (z 2, z 3))] i := by
    intro z hz i
    have e : schwarzschildWave rs ψ Y = fun z => ((((fun r : ℝ => r⁻¹) (z 1))
        * ((fun _ : ℝ => (1 : ℝ)) (z 2)) : ℝ) : ℂ)
        * (ψ (z 0, tortoise rs (z 1)) * Y (z 2, z 3)) := funext fun w => by
      rw [schwarzschildWave, mul_one, ofReal_inv, div_eq_inv_mul]
    rw [e, partialDeriv_separated hrs dψ dY hz.1
      (hasDerivAt_inv (ne_zero_of_mem hrs.le hz).1) (hasDerivAt_const (z 2) (1 : ℝ))]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, ofReal_one,
      ofReal_zero, zero_mul, zero_add, one_mul]
    push_cast
    ring
  -- the divergence of the flux, component by component
  have comp : ∀ (a : Fin 4) (c d : ℝ → ℝ) (c' d' : ℝ) (u Z : ℝ × ℝ → ℂ),
      Differentiable ℝ u → Differentiable ℝ Z → HasDerivAt c c' (y 1) → HasDerivAt d d' (y 2) →
      (∀ z ∈ (schwarzschildMetric rs hrs.le).domain,
        (z 1 ^ 2 * Real.sin (z 2) * (schwarzschildDiagonal rs a z)⁻¹)
            • partialDeriv a (schwarzschildWave rs ψ Y) z
          = ((c (z 1) * d (z 2) : ℝ) : ℂ) * (u (z 0, tortoise rs (z 1)) * Z (z 2, z 3))) →
      partialDeriv a (fun z => √|((schwarzschildMetric rs hrs.le).toFun z).det|
          • ∑ b, (schwarzschildMetric rs hrs.le).inverse z a b
            • partialDeriv b (schwarzschildWave rs ψ Y) z) y
        = partialDeriv a (fun z => ((c (z 1) * d (z 2) : ℝ) : ℂ)
          * (u (z 0, tortoise rs (z 1)) * Z (z 2, z 3))) y := by
    intro a c d c' d' u Z _ _ _ _ h
    have e : (fun z => √|((schwarzschildMetric rs hrs.le).toFun z).det|
          • ∑ b, (schwarzschildMetric rs hrs.le).inverse z a b
            • partialDeriv b (schwarzschildWave rs ψ Y) z)
        =ᶠ[𝓝 y] fun z => ((c (z 1) * d (z 2) : ℝ) : ℂ)
          * (u (z 0, tortoise rs (z 1)) * Z (z 2, z 3)) := by
      filter_upwards [near] with z hz
      rw [flux_eq hrs.le hz]
      exact h z hz
    rw [partialDeriv, e.fderiv_eq, partialDeriv]
  have sin_ne : ∀ z ∈ (schwarzschildMetric rs hrs.le).domain, (Real.sin (z 2) : ℂ) ≠ 0 :=
    fun z hz => ofReal_ne_zero.2 (ne_zero_of_mem hrs.le hz).2.2.2
  -- `x⁰`
  have hc0 : HasDerivAt (fun r : ℝ => r * (1 - rs / r)⁻¹)
      (1 * (1 - rs / y 1)⁻¹ + y 1 * (-(rs / y 1 ^ 2) / (1 - rs / y 1) ^ 2)) (y 1) := by
    have hf : HasDerivAt (fun r : ℝ => 1 - rs / r) (rs / y 1 ^ 2) (y 1) := by
      refine (((hasDerivAt_inv h1).const_mul rs).const_sub 1).congr_deriv ?_
      field_simp
    exact (hasDerivAt_id' (y 1)).mul (hf.inv h3)
  have hsin := Real.hasDerivAt_sin (y 2)
  have D0 := comp 0 (fun r => r * (1 - rs / r)⁻¹) Real.sin _ _ (fstDeriv ψ) Y dψ1 dY hc0 hsin
    (fun z hz => by
      have hz1 : (z 1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_zero_of_mem hrs.le hz).1
      rw [dPhi z hz]
      simp only [schwarzschildDiagonal, Matrix.cons_val_zero, real_smul]
      push_cast
      field_simp)
  have hco : ∀ k : Fin 4, DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z k) y := fun k =>
    differentiableAt_apply k y
  have hf : HasDerivAt (fun r : ℝ => 1 - rs / r) (rs / y 1 ^ 2) (y 1) := by
    refine (((hasDerivAt_inv h1).const_mul rs).const_sub 1).congr_deriv ?_
    field_simp
  have sep : ∀ (c : ℝ → ℝ) (u : ℝ × ℝ → ℂ), Differentiable ℝ u → DifferentiableAt ℝ c (y 1) →
      DifferentiableAt ℝ (fun z : Fin 4 → ℝ => ((c (z 1) * Real.sin (z 2) : ℝ) : ℂ)
        * (u (z 0, tortoise rs (z 1)) * Y (z 2, z 3))) y := by
    intro c u hu hc
    have h5 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => c (z 1) * Real.sin (z 2)) y :=
      (hc.comp y (f := fun z : Fin 4 → ℝ => z 1) (hco 1)).mul
        (hsin.differentiableAt.comp y (f := fun z : Fin 4 → ℝ => z 2) (hco 2))
    have h6 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => u (z 0, tortoise rs (z 1))) y :=
      (hu _).comp y ((hco 0).prodMk ((hasDerivAt_tortoise hrs hr).differentiableAt.comp y
        (f := fun z : Fin 4 → ℝ => z 1) (hco 1)))
    have h7 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => Y (z 2, z 3)) y :=
      (dY _).comp y ((hco 2).prodMk (hco 3))
    exact (ofRealCLM.differentiableAt.comp y h5).mul (h6.mul h7)
  have D1 : partialDeriv 1 (fun z => √|((schwarzschildMetric rs hrs.le).toFun z).det|
          • ∑ b, (schwarzschildMetric rs hrs.le).inverse z 1 b
            • partialDeriv b (schwarzschildWave rs ψ Y) z) y
      = partialDeriv 1 (fun z => (((1 - rs / z 1) * Real.sin (z 2) : ℝ) : ℂ)
            * (ψ (z 0, tortoise rs (z 1)) * Y (z 2, z 3))) y
        - partialDeriv 1 (fun z => ((z 1 * Real.sin (z 2) : ℝ) : ℂ)
            * (sndDeriv ψ (z 0, tortoise rs (z 1)) * Y (z 2, z 3))) y := by
    have e : (fun z => √|((schwarzschildMetric rs hrs.le).toFun z).det|
          • ∑ b, (schwarzschildMetric rs hrs.le).inverse z 1 b
            • partialDeriv b (schwarzschildWave rs ψ Y) z)
        =ᶠ[𝓝 y] fun z => (((1 - rs / z 1) * Real.sin (z 2) : ℝ) : ℂ)
              * (ψ (z 0, tortoise rs (z 1)) * Y (z 2, z 3))
            - ((z 1 * Real.sin (z 2) : ℝ) : ℂ)
              * (sndDeriv ψ (z 0, tortoise rs (z 1)) * Y (z 2, z 3)) := by
      filter_upwards [near] with z hz
      obtain ⟨hz1, hz2, hz3, -⟩ := ne_zero_of_mem hrs.le hz
      have hzc : (z 1 : ℂ) ≠ 0 := ofReal_ne_zero.2 hz1
      have hzs : (z 1 : ℂ) - rs ≠ 0 := by exact_mod_cast hz2
      rw [flux_eq hrs.le hz, dPhi z hz]
      simp only [schwarzschildDiagonal, Matrix.cons_val_one, Matrix.cons_val_zero, real_smul]
      push_cast
      field_simp
      ring
    rw [partialDeriv, e.fderiv_eq]
    exact partialDeriv_sub
      (sep (fun r => 1 - rs / r) ψ dψ hf.differentiableAt)
      (sep (fun r => r) (sndDeriv ψ) dψ2 differentiableAt_fun_id)
  have D2 := comp 2 (fun r => -r⁻¹) Real.sin _ _ ψ (fstDeriv Y) dψ dY1
    (hasDerivAt_inv h1).fun_neg hsin
    (fun z hz => by
      have hz1 : (z 1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_zero_of_mem hrs.le hz).1
      have := sin_ne z hz
      rw [dPhi z hz]
      simp only [schwarzschildDiagonal, Matrix.cons_val, real_smul]
      push_cast at this ⊢
      field_simp)
  have D3 := comp 3 (fun r => -r⁻¹) (fun θ => (Real.sin θ)⁻¹) _ _ ψ (sndDeriv Y) dψ dY2
    (hasDerivAt_inv h1).fun_neg (hsin.fun_inv h4) (fun z hz => by
      have hz1 : (z 1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_zero_of_mem hrs.le hz).1
      have := sin_ne z hz
      rw [dPhi z hz]
      simp only [schwarzschildDiagonal, Matrix.cons_val, real_smul]
      push_cast at this ⊢
      field_simp)
  -- the angular equation, multiplied out
  have hA : (Real.cos (y 2) : ℂ) * fstDeriv Y (y 2, y 3)
        + (Real.sin (y 2) : ℂ) * fstDeriv (fstDeriv Y) (y 2, y 3)
        + ((Real.sin (y 2))⁻¹ : ℝ) * sndDeriv (sndDeriv Y) (y 2, y 3)
      = -(l * (l + 1)) * (Real.sin (y 2) : ℂ) * Y (y 2, y 3) := by
    have e : fstDeriv (fun q => Real.sin q.1 • fstDeriv Y q) (y 2, y 3)
        = (Real.cos (y 2) : ℂ) * fstDeriv Y (y 2, y 3)
          + (Real.sin (y 2) : ℂ) * fstDeriv (fstDeriv Y) (y 2, y 3) := by
      have hd : DifferentiableAt ℝ (fun q => Real.sin q.1 • fstDeriv Y q) (y 2, y 3) :=
        (hsin.differentiableAt.comp (y 2, y 3) differentiableAt_fst).smul (dY1 _)
      have := hsin.smul (hasDerivAt_fstDeriv (p := (y 2, y 3)) (dY1 _))
      refine (hasDerivAt_fstDeriv hd).unique (this.congr_deriv ?_)
      rw [real_smul, real_smul, add_comm]
    have h := hang
    rw [sphericalLaplacian, e, real_smul, real_smul] at h
    have hs := sin_ne y hy
    push_cast at h hs ⊢
    field_simp at h ⊢
    linear_combination h
  unfold dAlembertian
  rw [sqrt_abs_det_schwarzschildMetric hrs.le hy, Fin.sum_univ_four, D0, D1, D2, D3,
    partialDeriv_separated hrs dψ1 dY hr hc0 hsin,
    partialDeriv_separated hrs dψ dY hr hf hsin,
    partialDeriv_separated hrs dψ2 dY hr (hasDerivAt_id' (y 1)) hsin,
    partialDeriv_separated hrs dψ dY1 hr (hasDerivAt_inv h1).fun_neg hsin,
    partialDeriv_separated hrs dψ dY2 hr (hasDerivAt_inv h1).fun_neg (hsin.fun_inv h4), real_smul]
  have h1c : (y 1 : ℂ) ≠ 0 := ofReal_ne_zero.2 h1
  have h2c : (y 1 : ℂ) - rs ≠ 0 := by exact_mod_cast h2
  have h4c := sin_ne y hy
  have hC : sndDeriv (sndDeriv Y) (y 2, y 3)
      = (Real.sin (y 2) : ℂ) * (-(l * (l + 1)) * (Real.sin (y 2) : ℂ) * Y (y 2, y 3)
        - (Real.cos (y 2) : ℂ) * fstDeriv Y (y 2, y 3)
        - (Real.sin (y 2) : ℂ) * fstDeriv (fstDeriv Y) (y 2, y 3)) := by
    rw [ofReal_inv] at hA
    linear_combination (norm := (field_simp; ring)) (Real.sin (y 2) : ℂ) * hA
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, reggeWheelerPotential]
  rw [hC]
  push_cast at h4c ⊢
  field_simp
  ring

/-- **The wave equation becomes a wave equation on a line**: where `Y ≠ 0`, `□Φ = 0` exactly if
`∂_0²ψ - ∂_x²ψ + Vψ = 0` at the corresponding point of the line. -/
theorem dAlembertian_schwarzschildWave_eq_zero_iff (hrs : 0 < rs)
    (hy : y ∈ (schwarzschildMetric rs hrs.le).domain) (hψ : ContDiff ℝ 2 ψ) (hY : ContDiff ℝ 2 Y)
    (hang : sphericalLaplacian Y (y 2, y 3) = -(l * (l + 1)) * Y (y 2, y 3))
    (hY0 : Y (y 2, y 3) ≠ 0) :
    dAlembertian (schwarzschildMetric rs hrs.le) (schwarzschildWave rs ψ Y) y = 0
      ↔ fstDeriv (fstDeriv ψ) (y 0, tortoise rs (y 1))
          - sndDeriv (sndDeriv ψ) (y 0, tortoise rs (y 1))
          + (ringPotential rs 0 l (tortoise rs (y 1)) : ℂ) * ψ (y 0, tortoise rs (y 1)) = 0 := by
  obtain ⟨h1, -, h3, -⟩ := ne_zero_of_mem hrs.le hy
  rw [dAlembertian_schwarzschildWave hrs hy hψ hY hang, ringPotential_tortoise hrs hy.1,
    mul_eq_zero, or_iff_right]
  exact div_ne_zero hY0 (ofReal_ne_zero.2 (mul_ne_zero h1 h3))

/-- Every solution of the wave equation on the line with the potential of Regge and Wheeler gives a
solution of `□Φ = 0` outside the black hole. -/
theorem dAlembertian_schwarzschildWave_of_isPotentialWave (hrs : 0 < rs)
    (hy : y ∈ (schwarzschildMetric rs hrs.le).domain)
    (hψ : IsPotentialWave (ringPotential rs 0 l) ψ) (hY : ContDiff ℝ 2 Y)
    (hang : sphericalLaplacian Y (y 2, y 3) = -(l * (l + 1)) * Y (y 2, y 3)) :
    dAlembertian (schwarzschildMetric rs hrs.le) (schwarzschildWave rs ψ Y) y = 0 := by
  rw [dAlembertian_schwarzschildWave hrs hy hψ.contDiff hY hang,
    ← ringPotential_tortoise hrs hy.1, ← real_smul (x := ringPotential _ _ _ _),
    hψ.equation (y 0, tortoise rs (y 1)), mul_zero]

end PhysicsMath.Relativity.BlackHoles
