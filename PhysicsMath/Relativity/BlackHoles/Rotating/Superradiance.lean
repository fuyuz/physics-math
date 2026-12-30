module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.Mathematics.ComplexPartialDeriv
public import PhysicsMath.Mathematics.PseudoRiemannian.DAlembertian
public import PhysicsMath.Mathematics.WaveAsymptotics
public import PhysicsMath.Relativity.BlackHoles.Rotating.BoyerLindquist
public import PhysicsMath.Relativity.BlackHoles.Rotating.Connection

/-!
# Superradiance

A scalar field `□Φ = 0` in Kerr's metric separates: `Φ = e^{i(mφ - ωv)} R(r) S(u)`, where `S`
solves the equation of the spheroidal harmonics `(s S')' = ((a ω s - m)²/s - λ) S`, `s = 1 - u²`,
and `R` the radial equation `Δ R'' + (2r - 2M) R' - 2 i K R' - (2 i ω r + λ) R = 0` with
`K = (r² + a²) ω - a m`. With the tortoise radius `x`, `dx/dr = (r² + a²)/Δ`, and the time and
angle of Boyer and Lindquist, `ψ = √(r² + a²) e^{i(m G - ω F)} R` solves `ψ'' + V ψ = 0` with a
real `V` that tends to `(ω - m Ω_H)²` at the horizon and to `ω²` far away. So a wave of amplitude
`1` that comes in with the reflected amplitude `Refl` and passes the horizon with `T` has
`1 - |Refl|² = ((ω - m Ω_H)/ω) |T|²`: **for `0 < ω < m Ω_H` it comes back stronger**.

## Physical assumptions
- The scalar wave equation `□Φ = 0` for a test field. Waves at the horizon go in: `ψ ~ e^{-ikx}`
  with `k = ω - m Ω_H` is the wave that is regular in the coordinates `v`, `r` (input). `m` is an
  integer for a single-valued field; the statements hold for every real `m`.

## Main definitions
- `kerrScalarMode`, `kerrRadialWave`, `kerrRadialWaveDeriv`, `kerrWavePotential`

## Main results
- `dAlembertian_kerrScalarMode`, `dAlembertian_kerrScalarMode_eq_zero_iff`
- `exists_kerrRadius`: the radius as a function of the tortoise radius
- `isSecondOrderSolution_kerrRadialWave`
- `tendsto_kerrWavePotential_horizon`, `tendsto_kerrWavePotential_atTop`
- `kerr_superradiance`, `one_lt_norm_of_kerr_superradiance`

## Not covered
The existence of the spheroidal harmonics and of solutions of the radial equation with the given
asymptotic forms; fields of spin one and two.

## References
- J. M. Bardeen, W. H. Press, S. A. Teukolsky, *Rotating Black Holes: Locally Nonrotating Frames,
  Energy Extraction, and Scalar Synchrotron Radiation*, Astrophys. J. 178, 347 (1972),
  doi 10.1086/151796
-/

@[expose] public section

open scoped Topology Matrix
open Filter Set Complex PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.BlackHoles

variable {M a m ω lam r : ℝ}

/-! ### Separation of the wave equation -/

private noncomputable def phase (m ω : ℝ) (y : Fin 4 → ℝ) : ℂ :=
  exp (((m * y 3 - ω * y 0 : ℝ) : ℂ) * I)

/-- The field `e^{i(mφ - ωv)} R(r) S(u)` in the coordinates `(v, r, u, φ)`. -/
noncomputable def kerrScalarMode (m ω : ℝ) (R S : ℝ → ℂ) (y : Fin 4 → ℝ) : ℂ :=
  exp (((m * y 3 - ω * y 0 : ℝ) : ℂ) * I) * (R (y 1) * S (y 2))

private theorem partialDeriv_eq_of_line {F : (Fin 4 → ℝ) → ℂ} {z : Fin 4 → ℝ} {i : Fin 4}
    {F' : ℂ} (hF : DifferentiableAt ℝ F z)
    (h : HasDerivAt (fun t : ℝ => F (z + t • Pi.single i 1)) F' 0) : partialDeriv i F z = F' := by
  have hl : HasDerivAt (fun t : ℝ => z + t • (Pi.single i 1 : Fin 4 → ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Fin 4 → ℝ)).const_add z
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique h

private theorem hasDerivAt_exp_line (c d : ℂ) :
    HasDerivAt (fun t : ℝ => exp (c + d * t)) (d * exp c) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul d).const_add c).cexp
  simp only [id_eq, ofReal_one, mul_one, ofReal_zero, mul_zero, add_zero] at h
  exact h.congr_deriv (mul_comm _ _)

/-- The partial derivatives of `e^{i(mφ - ωv)} H(r, u)`. -/
private theorem partialDeriv_phase_mul (H : ℝ → ℝ → ℂ) {z : Fin 4 → ℝ} {H₁ H₂ : ℂ}
    (hH : DifferentiableAt ℝ (fun p : ℝ × ℝ => H p.1 p.2) (z 1, z 2))
    (h1 : HasDerivAt (fun r => H r (z 2)) H₁ (z 1))
    (h2 : HasDerivAt (fun u => H (z 1) u) H₂ (z 2)) (i : Fin 4) :
    partialDeriv i (fun y => phase m ω y * H (y 1) (y 2)) z
      = phase m ω z * ![-(I * ω) * H (z 1) (z 2), H₁, H₂, I * m * H (z 1) (z 2)] i := by
  have hd : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => phase m ω y * H (y 1) (y 2)) z := by
    refine DifferentiableAt.mul ?_ (hH.comp z (f := fun y : Fin 4 → ℝ => (y 1, y 2))
      (by fun_prop))
    have : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => ((m * y 3 - ω * y 0 : ℝ) : ℂ)) z :=
      ofRealCLM.differentiableAt.comp z (f := fun y : Fin 4 → ℝ => m * y 3 - ω * y 0)
        (by fun_prop)
    exact (this.mul_const I).cexp
  refine partialDeriv_eq_of_line hd ?_
  have shift : ∀ x : ℝ, HasDerivAt (fun t : ℝ => x + t) 1 0 := fun x =>
    (hasDerivAt_id' (0 : ℝ)).const_add x
  fin_cases i <;> simp only [phase, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, Fin.isValue, ↓reduceIte, mul_one,
    mul_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · have e : ∀ t : ℝ, ((m * z 3 - ω * (z 0 + t) : ℝ) : ℂ) * I
        = ((m * z 3 - ω * z 0 : ℝ) : ℂ) * I + -(I * ω) * t := fun t => by
      push_cast
      ring
    simp only [e]
    exact ((hasDerivAt_exp_line _ _).mul_const _).congr_deriv (by ring)
  · have h := HasDerivAt.scomp (0 : ℝ) (g₁ := fun r => H r (z 2)) (h := fun t : ℝ => z 1 + t)
      (by simpa using h1) (shift (z 1))
    rw [one_smul] at h
    exact h.const_mul _
  · have h := HasDerivAt.scomp (0 : ℝ) (g₁ := fun u => H (z 1) u) (h := fun t : ℝ => z 2 + t)
      (by simpa using h2) (shift (z 2))
    rw [one_smul] at h
    exact h.const_mul _
  · have e : ∀ t : ℝ, ((m * (z 3 + t) - ω * z 0 : ℝ) : ℂ) * I
        = ((m * z 3 - ω * z 0 : ℝ) : ℂ) * I + I * m * t := fun t => by
      push_cast
      ring
    simp only [e]
    exact ((hasDerivAt_exp_line _ _).mul_const _).congr_deriv (by ring)

/-- **The wave operator of a separated field**, `□Φ = e^{i(mφ - ωv)} (S · (radial operator)
+ R · (angular operator))/Σ`. -/
theorem dAlembertian_kerrScalarMode {R R' S S' : ℝ → ℂ} {R'' S'' : ℂ} {y : Fin 4 → ℝ}
    (hy : y ∈ (kerrMetric M a).domain)
    (hR : ∀ᶠ r in 𝓝 (y 1), HasDerivAt R (R' r) r) (hR' : HasDerivAt R' R'' (y 1))
    (hS : ∀ᶠ u in 𝓝 (y 2), HasDerivAt S (S' u) u) (hS' : HasDerivAt S' S'' (y 2)) :
    dAlembertian (kerrMetric M a) (kerrScalarMode m ω R S) y
      = exp (((m * y 3 - ω * y 0 : ℝ) : ℂ) * I) / (kerrSigma a (y 1) (y 2) : ℂ)
        * (S (y 2) * (-(kerrDelta M a (y 1) * R'') - (2 * y 1 - 2 * M) * R' (y 1)
              + 2 * I * ((y 1 ^ 2 + a ^ 2) * ω - a * m) * R' (y 1)
              + 2 * I * ω * y 1 * R (y 1))
          + R (y 1) * (-((1 - y 2 ^ 2 : ℝ) * S'' - 2 * y 2 * S' (y 2))
              + ((a * ω * (1 - y 2 ^ 2) - m) ^ 2 / (1 - y 2 ^ 2) : ℝ) * S (y 2))) := by
  set H : Fin 4 → ℝ → ℝ → ℂ := ![
    fun r u => R r * S u * (I * ω * a ^ 2 * (1 - u ^ 2 : ℝ) - I * m * a)
      - (r ^ 2 + a ^ 2 : ℝ) * R' r * S u,
    fun r u => R r * S u * (I * ω * (r ^ 2 + a ^ 2 : ℝ) - I * m * a)
      - (kerrDelta M a r : ℂ) * R' r * S u,
    fun r u => -((1 - u ^ 2 : ℝ) * R r * S' u),
    fun r u => R r * S u * (I * ω * a - I * m / (1 - u ^ 2 : ℝ)) - a * R' r * S u] with hH
  have hΦ : kerrScalarMode m ω R S = fun z => phase m ω z * (fun r u => R r * S u) (z 1) (z 2) :=
    rfl
  have hR0 := hR.self_of_nhds
  have hS0 := hS.self_of_nhds
  have diffR : ∀ {z : ℝ × ℝ} {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' z.1
      → DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1) z := fun hf =>
    hf.differentiableAt.comp _ differentiableAt_fst
  have diffS : ∀ {z : ℝ × ℝ} {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' z.2
      → DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.2) z := fun hf =>
    hf.differentiableAt.comp _ differentiableAt_snd
  -- the flux `√|g| g^{ab} ∂_b Φ` near `y`
  have hflux : ∀ i : Fin 4, (fun z => √|((kerrMetric M a).toFun z).det|
        • ∑ b, (kerrMetric M a).inverse z i b • partialDeriv b (kerrScalarMode m ω R S) z)
      =ᶠ[𝓝 y] fun z => phase m ω z * H i (z 1) (z 2) := fun i => by
    have h1 : ∀ᶠ z : Fin 4 → ℝ in 𝓝 y, HasDerivAt R (R' (z 1)) (z 1) :=
      (continuous_apply 1).continuousAt.eventually hR
    have h2 : ∀ᶠ z : Fin 4 → ℝ in 𝓝 y, HasDerivAt S (S' (z 2)) (z 2) :=
      (continuous_apply 2).continuousAt.eventually hS
    filter_upwards [(kerrMetric M a).isOpen_domain.mem_nhds hy, h1, h2] with z hz hRz hSz
    have hSig : 0 < kerrSigma a (z 1) (z 2) := hz.1
    have hs0 : 0 < 1 - z 2 ^ 2 := sub_pos.2 hz.2
    have hdet : √|((kerrMetric M a).toFun z).det| = kerrSigma a (z 1) (z 2) := by
      change √|(kerrMatrix M a (z 1) (z 2)).det| = _
      rw [det_kerrMatrix hSig.ne' hs0.ne', abs_neg, abs_of_nonneg (sq_nonneg _),
        Real.sqrt_sq hSig.le]
    have hd : ∀ b, partialDeriv b (kerrScalarMode m ω R S) z
        = phase m ω z * ![-(I * ω) * (R (z 1) * S (z 2)), R' (z 1) * S (z 2),
          R (z 1) * S' (z 2), I * m * (R (z 1) * S (z 2))] b := fun b => by
      rw [hΦ]
      exact partialDeriv_phase_mul (fun r u => R r * S u) ((diffR (z := (z 1, z 2)) hRz).mul
        (diffS (z := (z 1, z 2)) hSz)) (hRz.mul_const _) (hSz.const_mul _) b
    have hsC : (1 - (z 2 : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hs0.ne'
    have hSigC : (kerrSigma a (z 1) (z 2) : ℂ) ≠ 0 := by exact_mod_cast hSig.ne'
    rw [hdet, kerrMetric_inverse hz]
    simp only [hd, Fin.sum_univ_four, real_smul]
    fin_cases i <;>
      simp only [hH, kerrInverse, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      push_cast <;> field_simp <;> ring
  -- the divergence of the flux
  have hR1 := hR'
  have hdiff : ∀ i : Fin 4, DifferentiableAt ℝ (fun p : ℝ × ℝ => H i p.1 p.2) (y 1, y 2) := by
    intro i
    have d1 := diffR (z := (y 1, y 2)) hR0
    have d2 := diffR (z := (y 1, y 2)) hR'
    have d3 := diffS (z := (y 1, y 2)) hS0
    have d4 := diffS (z := (y 1, y 2)) hS'
    have c1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((1 - p.2 ^ 2 : ℝ) : ℂ)) (y 1, y 2) := by
      have h := ofRealCLM.differentiableAt.comp (y 1, y 2) (f := fun p : ℝ × ℝ => 1 - p.2 ^ 2)
        (by fun_prop)
      simp only [Function.comp_def, ofRealCLM_apply] at h
      exact h
    have c2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((p.1 ^ 2 + a ^ 2 : ℝ) : ℂ)) (y 1, y 2) := by
      have h := ofRealCLM.differentiableAt.comp (y 1, y 2) (f := fun p : ℝ × ℝ => p.1 ^ 2 + a ^ 2)
        (by fun_prop)
      simp only [Function.comp_def, ofRealCLM_apply] at h
      exact h
    have c3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => (kerrDelta M a p.1 : ℂ)) (y 1, y 2) := by
      have h := ofRealCLM.differentiableAt.comp (y 1, y 2) (f := fun p : ℝ × ℝ => kerrDelta M a p.1)
        (by unfold kerrDelta; fun_prop)
      simp only [Function.comp_def, ofRealCLM_apply] at h
      exact h
    have hs0 : ((1 - y 2 ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hy.2).ne'
    fin_cases i <;> simp only [hH, div_eq_mul_inv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact ((d1.mul d3).mul ((c1.const_mul _).sub_const _)).sub ((c2.mul d2).mul d3)
    · exact ((d1.mul d3).mul ((c2.const_mul _).sub_const _)).sub ((c3.mul d2).mul d3)
    · exact ((c1.mul d1).mul d4).neg
    · exact ((d1.mul d3).mul ((differentiableAt_const _).sub
        ((differentiableAt_const _).mul (c1.fun_inv hs0)))).sub (((differentiableAt_const _).mul d2).mul d3)
  have hr1 : ∀ i : Fin 4, DifferentiableAt ℝ (fun r => H i r (y 2)) (y 1) := fun i =>
    (hdiff i).comp (y 1) (f := fun r => (r, y 2)) (by fun_prop)
  have hu1 : ∀ i : Fin 4, DifferentiableAt ℝ (fun u => H i (y 1) u) (y 2) := fun i =>
    (hdiff i).comp (y 2) (f := fun u => (y 1, u)) (by fun_prop)
  have hdiv : ∀ i : Fin 4, partialDeriv i (fun z => √|((kerrMetric M a).toFun z).det|
        • ∑ b, (kerrMetric M a).inverse z i b • partialDeriv b (kerrScalarMode m ω R S) z) y
      = phase m ω y * ![-(I * ω) * H i (y 1) (y 2), deriv (fun r => H i r (y 2)) (y 1),
          deriv (fun u => H i (y 1) u) (y 2), I * m * H i (y 1) (y 2)] i := fun i => by
    rw [partialDeriv, (hflux i).fderiv_eq]
    exact partialDeriv_phase_mul (H i) (hdiff i) (hr1 i).hasDerivAt (hu1 i).hasDerivAt i
  -- the two derivatives that are needed
  have hsq : HasDerivAt (fun r : ℝ => ((r ^ 2 + a ^ 2 : ℝ) : ℂ)) (2 * y 1) (y 1) := by
    simpa using ((hasDerivAt_pow 2 (y 1)).add_const (a ^ 2)).ofReal_comp
  have hΔ : HasDerivAt (fun r : ℝ => (kerrDelta M a r : ℂ)) (2 * y 1 - 2 * M) (y 1) := by
    have h : HasDerivAt (kerrDelta M a) (2 * y 1 - 2 * M) (y 1) := by
      unfold kerrDelta
      simpa using (((hasDerivAt_pow 2 (y 1)).fun_sub
        ((hasDerivAt_id' (y 1)).const_mul (2 * M))).add_const (a ^ 2))
    simpa using h.ofReal_comp
  have hs : HasDerivAt (fun u : ℝ => ((1 - u ^ 2 : ℝ) : ℂ)) (-(2 * y 2)) (y 2) := by
    simpa using ((hasDerivAt_pow 2 (y 2)).const_sub 1).ofReal_comp
  have h1 := (((hR0.mul_const (S (y 2))).mul ((hsq.const_mul (I * ω)).sub_const (I * m * a))).fun_sub
    ((hΔ.mul hR').mul_const (S (y 2)))).deriv
  have h2 := (((hs.mul_const (R (y 1))).mul hS').fun_neg).deriv
  have e1 : deriv (fun r => H 1 r (y 2)) (y 1)
      = R' (y 1) * S (y 2) * (I * ω * (y 1 ^ 2 + a ^ 2 : ℝ) - I * m * a)
        + R (y 1) * S (y 2) * (I * ω * (2 * y 1))
        - ((2 * y 1 - 2 * M) * R' (y 1) + kerrDelta M a (y 1) * R'') * S (y 2) := h1
  have e2 : deriv (fun u => H 2 (y 1) u) (y 2)
      = -(-(2 * y 2) * R (y 1) * S' (y 2) + (1 - y 2 ^ 2 : ℝ) * R (y 1) * S'') := h2
  have hdet : √|((kerrMetric M a).toFun y).det| = kerrSigma a (y 1) (y 2) := by
    change √|(kerrMatrix M a (y 1) (y 2)).det| = _
    rw [det_kerrMatrix hy.1.ne' (sub_pos.2 hy.2).ne', abs_neg, abs_of_nonneg (sq_nonneg _),
      Real.sqrt_sq hy.1.le]
  have hsC : (1 - (y 2 : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (sub_pos.2 hy.2).ne'
  have hSigC : (kerrSigma a (y 1) (y 2) : ℂ) ≠ 0 := by exact_mod_cast hy.1.ne'
  unfold dAlembertian
  rw [hdet, Fin.sum_univ_four, hdiv, hdiv, hdiv, hdiv, real_smul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [e1, e2]
  simp only [hH, Matrix.cons_val_zero, Matrix.cons_val, phase]
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- **Separation of the wave equation**: with a spheroidal harmonic `S`, the field solves `□Φ = 0`
at a point with `S ≠ 0` exactly if `R` solves the radial equation there. -/
theorem dAlembertian_kerrScalarMode_eq_zero_iff {R R' S S' : ℝ → ℂ} {R'' S'' : ℂ}
    {y : Fin 4 → ℝ} (hy : y ∈ (kerrMetric M a).domain)
    (hR : ∀ᶠ r in 𝓝 (y 1), HasDerivAt R (R' r) r) (hR' : HasDerivAt R' R'' (y 1))
    (hS : ∀ᶠ u in 𝓝 (y 2), HasDerivAt S (S' u) u) (hS' : HasDerivAt S' S'' (y 2))
    (hang : (1 - y 2 ^ 2 : ℝ) * S'' - 2 * y 2 * S' (y 2)
      = (((a * ω * (1 - y 2 ^ 2) - m) ^ 2 / (1 - y 2 ^ 2) - lam : ℝ) : ℂ) * S (y 2))
    (hS0 : S (y 2) ≠ 0) :
    dAlembertian (kerrMetric M a) (kerrScalarMode m ω R S) y = 0
      ↔ kerrDelta M a (y 1) * R'' + (2 * y 1 - 2 * M) * R' (y 1)
          - 2 * I * ((y 1 ^ 2 + a ^ 2) * ω - a * m) * R' (y 1)
          - (2 * I * ω * y 1 + lam) * R (y 1) = 0 := by
  rw [dAlembertian_kerrScalarMode hy hR hR' hS hS', hang]
  have h1 : exp (((m * y 3 - ω * y 0 : ℝ) : ℂ) * I) / (kerrSigma a (y 1) (y 2) : ℂ) ≠ 0 :=
    div_ne_zero (exp_ne_zero _) (by exact_mod_cast hy.1.ne')
  rw [mul_eq_zero, or_iff_right h1]
  set E := kerrDelta M a (y 1) * R'' + (2 * y 1 - 2 * M) * R' (y 1)
    - 2 * I * ((y 1 ^ 2 + a ^ 2) * ω - a * m) * R' (y 1)
    - (2 * I * ω * y 1 + lam) * R (y 1) with hE
  rw [show S (y 2) * (-(kerrDelta M a (y 1) * R'') - (2 * y 1 - 2 * M) * R' (y 1)
        + 2 * I * ((y 1 ^ 2 + a ^ 2) * ω - a * m) * R' (y 1) + 2 * I * ω * y 1 * R (y 1))
      + R (y 1) * (-((((a * ω * (1 - y 2 ^ 2) - m) ^ 2 / (1 - y 2 ^ 2) - lam : ℝ) : ℂ) * S (y 2))
        + (((a * ω * (1 - y 2 ^ 2) - m) ^ 2 / (1 - y 2 ^ 2) : ℝ) : ℂ) * S (y 2))
      = -(S (y 2) * E) by rw [hE]; push_cast; ring, neg_eq_zero, mul_eq_zero, or_iff_right hS0]

/-! ### The radial equation in the tortoise radius -/

/-- **The radius as a function of the tortoise radius** `x`: `dr/dx = Δ/(r² + a²)`; it runs from
the horizon to infinity. -/
theorem exists_kerrRadius (hM : 0 < M) (h : a ^ 2 < M ^ 2) :
    ∃ ρ : ℝ → ℝ, (∀ x, kerrRPlus M a < ρ x
        ∧ HasDerivAt ρ (kerrDelta M a (ρ x) / (ρ x ^ 2 + a ^ 2)) x)
      ∧ Tendsto ρ atBot (𝓝 (kerrRPlus M a)) ∧ Tendsto ρ atTop atTop := by
  set rp := kerrRPlus M a with hrp
  set rm := kerrRMinus M a with hrm
  have hsq : 0 < √(M ^ 2 - a ^ 2) := Real.sqrt_pos.2 (sub_pos.2 h)
  have hpm : rm < rp := by
    simp only [hrp, hrm, kerrRPlus, kerrRMinus]
    linarith
  have hrm0 : 0 ≤ rm := by
    have : √(M ^ 2 - a ^ 2) ≤ M :=
      (Real.sqrt_le_left hM.le).2 (sub_le_self _ (sq_nonneg a))
    simp only [hrm, kerrRMinus]
    linarith
  have hrp0 : 0 < rp := hrm0.trans_lt hpm
  have hc : 0 < 2 * M / (rp - rm) := div_pos (by linarith) (sub_pos.2 hpm)
  have hΔ : ∀ r, rp < r → 0 < kerrDelta M a r / (r ^ 2 + a ^ 2) := fun r hr =>
    div_pos (kerrDelta_pos_of_outside h hr)
      (add_pos_of_pos_of_nonneg (pow_pos (hrp0.trans hr) 2) (sq_nonneg a))
  have hF : ∀ r, rp < r → HasDerivAt (kerrTortoise M a) ((r ^ 2 + a ^ 2) / kerrDelta M a r) r :=
    fun r hr => hasDerivAt_kerrTortoise h hr
  have hcont : ContinuousOn (kerrTortoise M a) (Ioi rp) := fun r hr =>
    (hF r hr).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (kerrTortoise M a) (Ioi rp) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi _) hcont
      (f' := fun r => (r ^ 2 + a ^ 2) / kerrDelta M a r)
      (fun r hr => (hF r (by rwa [interior_Ioi] at hr)).hasDerivWithinAt) fun r hr => ?_
    rw [interior_Ioi] at hr
    rw [← inv_div]
    exact inv_pos.2 (hΔ r hr)
  -- the limits of the primitive
  have hbot : Tendsto (kerrTortoise M a) (𝓝[>] rp) atBot := by
    have h1 : Tendsto (fun r => Real.log (r - rp)) (𝓝[>] rp) atBot := by
      refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun r => r - rp) (𝓝 rp) (𝓝 (rp - rp)) :=
          tendsto_id.sub_const rp
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun r hr => sub_pos.2 (mem_Ioi.1 hr)
    have h2 : Tendsto (fun r => r - 2 * M / (rp - rm) * (rm * Real.log (r - rm))) (𝓝[>] rp)
        (𝓝 (rp - 2 * M / (rp - rm) * (rm * Real.log (rp - rm)))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      exact continuousAt_id.sub (continuousAt_const.mul (continuousAt_const.mul
        ((continuousAt_id.sub continuousAt_const).log (sub_pos.2 hpm).ne')))
    have h3 := h2.add_atBot ((h1.const_mul_atBot hrp0).const_mul_atBot hc)
    refine h3.congr fun r => ?_
    rw [kerrTortoise, ← hrp, ← hrm]
    ring
  have htop : Tendsto (kerrTortoise M a) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right atTop (-(2 * M * rm)) tendsto_id)
    filter_upwards [eventually_ge_atTop (rp + 1)] with r hr
    have h1 : 0 ≤ Real.log (r - rp) := Real.log_nonneg (by linarith)
    have h2 : Real.log (r - rp) ≤ Real.log (r - rm) :=
      Real.log_le_log (by linarith) (by linarith)
    -- `log (r - r₋) - log (r - r₊) ≤ (r₊ - r₋)/(r - r₊)`
    have h4 : Real.log (r - rm) - Real.log (r - rp) ≤ rp - rm := by
      have hpos : 0 < r - rp := by linarith
      rw [← Real.log_div (by linarith) hpos.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hpos)).trans ?_
      rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ r - rp by linarith) (sub_pos.2 hpm).le]
    have h5 : 2 * M / (rp - rm) * (rm * (rp - rm)) = 2 * M * rm := by
      field_simp [(sub_pos.2 hpm).ne']
    have h6 : -(2 * M * rm) ≤ 2 * M / (rp - rm) * (rp * Real.log (r - rp)
        - rm * Real.log (r - rm)) := by
      rw [← h5, ← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      nlinarith [mul_le_mul_of_nonneg_left h4 hrm0, mul_nonneg (sub_pos.2 hpm).le h1]
    rw [kerrTortoise, ← hrp, ← hrm, id]
    linarith
  have hsurj : ∀ x : ℝ, ∃ r, rp < r ∧ kerrTortoise M a r = x := fun x => by
    obtain ⟨r₁, h1, h1'⟩ := ((hbot.eventually (eventually_lt_atBot x)).and
      eventually_mem_nhdsWithin).exists
    obtain ⟨r₂, h2, h2'⟩ := ((htop.eventually (eventually_gt_atTop x)).and
      (eventually_gt_atTop r₁)).exists
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc h2'.le
      (hcont.mono fun t ht => lt_of_lt_of_le h1' ht.1) ⟨h1.le, h2.le⟩
    exact ⟨r, lt_of_lt_of_le h1' hr.1, e⟩
  let F : Ioi rp → ℝ := fun r => kerrTortoise M a r
  have hFmono : StrictMono F := fun r s hrs => hmono r.2 s.2 hrs
  have hFsurj : Function.Surjective F := fun x => by
    obtain ⟨r, hr, e⟩ := hsurj x
    exact ⟨⟨r, hr⟩, e⟩
  set e := hFmono.orderIsoOfSurjective F hFsurj with he
  set ρ : ℝ → ℝ := fun x => (e.symm x : ℝ) with hρ
  have hρ1 : ∀ x, rp < ρ x := fun x => (e.symm x).2
  have hρF : ∀ x, kerrTortoise M a (ρ x) = x := fun x => e.apply_symm_apply x
  have hρc : Continuous ρ := continuous_subtypeVal.comp e.symm.continuous
  have hρm : StrictMono ρ := fun x y hxy => e.symm.strictMono hxy
  have hρinv : ∀ r, rp < r → ρ (kerrTortoise M a r) = r := fun r hr =>
    congrArg Subtype.val (e.symm_apply_apply ⟨r, hr⟩)
  refine ⟨ρ, fun x => ⟨hρ1 x, ?_⟩, ?_, ?_⟩
  · have := HasDerivAt.of_local_left_inverse (hρc.continuousAt (x := x)) (hF _ (hρ1 x))
      (by rw [← inv_div]; exact inv_ne_zero (hΔ _ (hρ1 x)).ne')
      (Eventually.of_forall hρF)
    rwa [inv_div] at this
  · refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun x => hb.trans (hρ1 x),
      fun b hb => ?_⟩
    filter_upwards [eventually_lt_atBot (kerrTortoise M a b)] with x hx
    exact (hρm hx).trans_eq (hρinv b hb)
  · refine tendsto_atTop_atTop_of_monotone hρm.monotone fun b => ?_
    have hb : rp < max b (rp + 1) := lt_of_lt_of_le (lt_add_one rp) (le_max_right _ _)
    exact ⟨kerrTortoise M a (max b (rp + 1)), (le_max_left _ _).trans_eq (hρinv _ hb).symm⟩

/-- `ψ = √(r² + a²) e^{i(m G - ω F)} R`: the radial function with the time and the angle of
Boyer and Lindquist. -/
noncomputable def kerrRadialWave (M a m ω : ℝ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  exp (((m * kerrTwist M a r - ω * kerrTortoise M a r : ℝ) : ℂ) * I)
    * (√(r ^ 2 + a ^ 2) : ℝ) * R r

/-- The derivative `dψ/dx` of `kerrRadialWave` with respect to the tortoise radius. -/
noncomputable def kerrRadialWaveDeriv (M a m ω : ℝ) (R R' : ℝ → ℂ) (r : ℝ) : ℂ :=
  exp (((m * kerrTwist M a r - ω * kerrTortoise M a r : ℝ) : ℂ) * I) / (√(r ^ 2 + a ^ 2) : ℝ)
    * (kerrDelta M a r * R' r
      + (kerrDelta M a r * r / (r ^ 2 + a ^ 2) - I * ((r ^ 2 + a ^ 2) * ω - a * m)) * R r)

/-- The potential `V = (K² - λΔ)/(r² + a²)² - G² - dG/dx` with `G = rΔ/(r² + a²)²`. -/
noncomputable def kerrWavePotential (M a m ω lam r : ℝ) : ℝ :=
  (ω - a * m / (r ^ 2 + a ^ 2)) ^ 2 - lam * kerrDelta M a r / (r ^ 2 + a ^ 2) ^ 2
    - (r * kerrDelta M a r / (r ^ 2 + a ^ 2) ^ 2) ^ 2
    - kerrDelta M a r / (r ^ 2 + a ^ 2)
      * (((kerrDelta M a r + r * (2 * r - 2 * M)) * (r ^ 2 + a ^ 2)
          - 4 * r ^ 2 * kerrDelta M a r) / (r ^ 2 + a ^ 2) ^ 3)

/-- **The radial equation in the tortoise radius is `ψ'' + V ψ = 0`.** -/
theorem isSecondOrderSolution_kerrRadialWave (hM : 0 < M) (h : a ^ 2 < M ^ 2) {ρ : ℝ → ℝ}
    (hρ : ∀ x, kerrRPlus M a < ρ x
      ∧ HasDerivAt ρ (kerrDelta M a (ρ x) / (ρ x ^ 2 + a ^ 2)) x)
    {R R' R'' : ℝ → ℂ} (hR : ∀ r, kerrRPlus M a < r → HasDerivAt R (R' r) r)
    (hR' : ∀ r, kerrRPlus M a < r → HasDerivAt R' (R'' r) r)
    (heq : ∀ r, kerrRPlus M a < r → kerrDelta M a r * R'' r + (2 * r - 2 * M) * R' r
        - 2 * I * ((r ^ 2 + a ^ 2) * ω - a * m) * R' r - (2 * I * ω * r + lam) * R r = 0) :
    IsSecondOrderSolution (fun x => -kerrWavePotential M a m ω lam (ρ x))
      (fun x => kerrRadialWave M a m ω R (ρ x))
      (fun x => kerrRadialWaveDeriv M a m ω R R' (ρ x)) := by
  have hpos : ∀ x, 0 < ρ x := fun x =>
    (kerrRPlus_pos hM).trans (hρ x).1
  have key : ∀ x, HasDerivAt (fun x => kerrRadialWave M a m ω R (ρ x))
        (kerrRadialWaveDeriv M a m ω R R' (ρ x)) x
      ∧ HasDerivAt (fun x => kerrRadialWaveDeriv M a m ω R R' (ρ x))
        ((-kerrWavePotential M a m ω lam (ρ x)) • kerrRadialWave M a m ω R (ρ x)) x := by
    intro x
    obtain ⟨hout, hd⟩ := hρ x
    have heqr := heq _ hout
    have hRr := hR _ hout
    have hRr' := hR' _ hout
    set r := ρ x with hr
    have hr0 : 0 < r := hpos x
    have hΔ : 0 < kerrDelta M a r := kerrDelta_pos_of_outside h hout
    have hq : 0 < r ^ 2 + a ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hr0 2) (sq_nonneg a)
    set n := √(r ^ 2 + a ^ 2) with hn
    have hn0 : n ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    have hn2 : n ^ 2 = r ^ 2 + a ^ 2 := Real.sq_sqrt hq.le
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (a ^ 2)
    have hN : HasDerivAt (fun r : ℝ => (√(r ^ 2 + a ^ 2) : ℂ)) ((r / n : ℝ) : ℂ) r := by
      refine ((hsq.sqrt hq.ne').congr_deriv ?_).ofReal_comp
      rw [← hn]
      field_simp
    have hθ : HasDerivAt (fun r => m * kerrTwist M a r - ω * kerrTortoise M a r)
        (m * (a / kerrDelta M a r) - ω * ((r ^ 2 + a ^ 2) / kerrDelta M a r)) r :=
      ((hasDerivAt_kerrTwist h hout).const_mul m).sub ((hasDerivAt_kerrTortoise h hout).const_mul ω)
    have hE := (hθ.ofReal_comp.mul_const I).cexp
    have hDr : HasDerivAt (kerrDelta M a) (2 * r - 2 * M) r := by
      unfold kerrDelta
      simpa using (((hasDerivAt_pow 2 r).fun_sub
        ((hasDerivAt_id' r).const_mul (2 * M))).add_const (a ^ 2))
    have hG : HasDerivAt (fun r => kerrDelta M a r * r / (r ^ 2 + a ^ 2))
        ((((2 * r - 2 * M) * r + kerrDelta M a r) * (r ^ 2 + a ^ 2)
          - kerrDelta M a r * r * (2 * r)) / (r ^ 2 + a ^ 2) ^ 2) r :=
      ((hDr.fun_mul (hasDerivAt_id' r)).congr_deriv (by ring)).fun_div hsq hq.ne'
    have hK : HasDerivAt (fun r : ℝ => I * ((r ^ 2 + a ^ 2) * ω - a * m)) (I * (2 * r * ω)) r := by
      have := ((hsq.mul_const ω).sub_const (a * m)).ofReal_comp
      simpa using this.const_mul I
    have hB := (hDr.ofReal_comp.mul hRr').add ((hG.ofReal_comp.sub hK).mul hRr)
    have hψ := (hE.mul hN).mul hRr
    have hψ' := (hE.div hN (by rw [← hn]; exact_mod_cast hn0)).mul hB
    have hΔC : (kerrDelta M a r : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
    have hqC : ((r : ℂ) ^ 2 + a ^ 2) ≠ 0 := by exact_mod_cast hq.ne'
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hn2C : (n : ℂ) ^ 2 = (r : ℂ) ^ 2 + a ^ 2 := by exact_mod_cast hn2
    constructor
    · have h1 := HasDerivAt.scomp x (g₁ := kerrRadialWave M a m ω R) (h := ρ) hψ hd
      refine h1.congr_deriv ?_
      simp only [real_smul, kerrRadialWaveDeriv, Pi.mul_apply, ← hn]
      push_cast
      field_simp
      rw [hn2C]
      ring
    · have hψ'' := hψ'.congr_of_eventuallyEq (f₁ := kerrRadialWaveDeriv M a m ω R R')
        (Eventually.of_forall fun s => by
          simp only [kerrRadialWaveDeriv, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
          push_cast
          ring)
      have h2 := HasDerivAt.scomp x (g₁ := kerrRadialWaveDeriv M a m ω R R') (h := ρ)
        hψ'' hd
      refine h2.congr_deriv ?_
      have hR2 : R'' r = (2 * I * ((r ^ 2 + a ^ 2) * ω - a * m) * R' r
          + (2 * I * ω * r + lam) * R r - (2 * r - 2 * M) * R' r) / kerrDelta M a r := by
        rw [eq_div_iff hΔC]
        linear_combination heqr
      simp only [real_smul, kerrRadialWave, kerrWavePotential, Pi.mul_apply, Pi.add_apply,
        Pi.sub_apply, Pi.div_apply, ← hn]
      rw [hR2]
      push_cast
      -- only the terms with `I²` need `I² = -1`
      linear_combination (norm := skip)
        exp (((m : ℂ) * kerrTwist M a r - ω * kerrTortoise M a r) * I) * n
          * (((r : ℂ) ^ 2 + a ^ 2) * ω - a * m) ^ 2 * R r / ((r : ℂ) ^ 2 + a ^ 2) ^ 2 * I_sq
      field_simp
      rw [show (n : ℂ) ^ 4 = ((r : ℂ) ^ 2 + a ^ 2) ^ 2 by rw [← hn2C]; ring, hn2C]
      ring
  refine ⟨fun x => (key x).1, continuous_iff_continuousAt.2 fun x => (key x).2.continuousAt, ∅,
    countable_empty, fun x _ => (key x).2⟩

/-- At the horizon `V → (ω - m Ω_H)²`. -/
theorem tendsto_kerrWavePotential_horizon (hM : 0 < M) (h : a ^ 2 < M ^ 2) :
    Tendsto (kerrWavePotential M a m ω lam) (𝓝 (kerrRPlus M a))
      (𝓝 ((ω - m * kerrOmegaH a (kerrRPlus M a)) ^ 2)) := by
  have hr := kerrRPlus_pos (a := a) hM
  have hq : kerrRPlus M a ^ 2 + a ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pow_pos hr 2) (sq_nonneg a)).ne'
  have hD : kerrDelta M a (kerrRPlus M a) = 0 := kerrDelta_kerrRPlus h.le
  have hc : ContinuousAt (kerrWavePotential M a m ω lam) (kerrRPlus M a) := by
    unfold kerrWavePotential kerrDelta
    fun_prop (disch := first | exact hq | exact pow_ne_zero _ hq)
  have e : kerrWavePotential M a m ω lam (kerrRPlus M a)
      = (ω - m * kerrOmegaH a (kerrRPlus M a)) ^ 2 := by
    rw [kerrWavePotential, hD, kerrOmegaH]
    ring
  exact e ▸ hc.tendsto

/-- Far away `V → ω²`. -/
theorem tendsto_kerrWavePotential_atTop :
    Tendsto (kerrWavePotential M a m ω lam) atTop (𝓝 (ω ^ 2)) := by
  set w : ℝ → ℝ := fun r => (r ^ 2 + a ^ 2)⁻¹ with hw
  have hw0 : Tendsto w atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).atTop_add tendsto_const_nhds).inv_tendsto_atTop
  have hrw : Tendsto (fun r => r * w r) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact mul_nonneg hr (inv_nonneg.2 (by positivity))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [hw, ← div_eq_mul_inv, div_le_iff₀ (add_pos_of_pos_of_nonneg (pow_pos hr 2)
        (sq_nonneg a)), inv_mul_eq_div, le_div_iff₀ hr, ← sq]
      exact le_add_of_nonneg_right (sq_nonneg a)
  set d : ℝ → ℝ := fun r => 1 - 2 * M * (r * w r) with hd
  have hd1 : Tendsto d atTop (𝓝 1) := by
    simpa using (hrw.const_mul (2 * M)).const_sub 1
  have hlim := ((((hw0.const_mul (a * m)).const_sub ω).pow 2).sub
      ((hd1.mul hw0).const_mul lam)).sub ((hd1.mul hrw).pow 2)
  have hlim' := hlim.sub (hd1.mul (((hd1.mul hw0).add ((hrw.pow 2).const_mul 2)).sub
      ((hrw.mul hw0).const_mul (2 * M)) |>.sub (((hrw.pow 2).mul hd1).const_mul 4)))
  have e : ω ^ 2 = (ω - a * m * 0) ^ 2 - lam * (1 * 0) - (1 * 0) ^ 2
      - 1 * (1 * 0 + 2 * 0 ^ 2 - 2 * M * (0 * 0) - 4 * (0 ^ 2 * 1)) := by ring
  rw [e]
  refine hlim'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hq : r ^ 2 + a ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pow_pos hr 2) (sq_nonneg a)).ne'
  have hdr : d r = kerrDelta M a r / (r ^ 2 + a ^ 2) := by
    simp only [hd, hw, kerrDelta]
    field_simp
    ring
  rw [hdr, kerrWavePotential]
  simp only [hw]
  field_simp
  ring

/-- **Superradiance**: if the wave comes in with amplitude `1`, is reflected with `Refl` and goes
into the horizon with `T`, then `ω (1 - |Refl|²) = (ω - m Ω_H) |T|²`. -/
theorem kerr_superradiance (hM : 0 < M) (h : a ^ 2 < M ^ 2) {ρ : ℝ → ℝ}
    (hρ : ∀ x, kerrRPlus M a < ρ x
      ∧ HasDerivAt ρ (kerrDelta M a (ρ x) / (ρ x ^ 2 + a ^ 2)) x)
    {R R' R'' : ℝ → ℂ} (hR : ∀ r, kerrRPlus M a < r → HasDerivAt R (R' r) r)
    (hR' : ∀ r, kerrRPlus M a < r → HasDerivAt R' (R'' r) r)
    (heq : ∀ r, kerrRPlus M a < r → kerrDelta M a r * R'' r + (2 * r - 2 * M) * R' r
        - 2 * I * ((r ^ 2 + a ^ 2) * ω - a * m) * R' r - (2 * I * ω * r + lam) * R r = 0)
    {Refl T : ℂ}
    (hψr : Tendsto (fun x : ℝ => kerrRadialWave M a m ω R (ρ x)
      - (exp (-(I * ω * x)) + Refl * exp (I * ω * x))) atTop (𝓝 0))
    (hφr : Tendsto (fun x : ℝ => kerrRadialWaveDeriv M a m ω R R' (ρ x)
      - I * ω * (Refl * exp (I * ω * x) - exp (-(I * ω * x)))) atTop (𝓝 0))
    (hψl : Tendsto (fun x : ℝ => kerrRadialWave M a m ω R (ρ x)
      - T * exp (-(I * (ω - m * kerrOmegaH a (kerrRPlus M a) : ℝ) * x))) atBot (𝓝 0))
    (hφl : Tendsto (fun x : ℝ => kerrRadialWaveDeriv M a m ω R R' (ρ x)
      + I * (ω - m * kerrOmegaH a (kerrRPlus M a) : ℝ)
        * (T * exp (-(I * (ω - m * kerrOmegaH a (kerrRPlus M a) : ℝ) * x)))) atBot (𝓝 0)) :
    ω * (1 - ‖Refl‖ ^ 2) = (ω - m * kerrOmegaH a (kerrRPlus M a)) * ‖T‖ ^ 2 :=
  (isSecondOrderSolution_kerrRadialWave hM h hρ hR hR' heq).flux_eq hψr hφr hψl hφl

/-- **For `0 < ω < m Ω_H` the wave comes back stronger**, if anything goes into the horizon. -/
theorem one_lt_norm_of_kerr_superradiance {Refl T : ℂ} {k : ℝ}
    (hflux : ω * (1 - ‖Refl‖ ^ 2) = k * ‖T‖ ^ 2) (hω : 0 < ω) (hk : k < 0) (hT : T ≠ 0) :
    1 < ‖Refl‖ := by
  have h1 : k * ‖T‖ ^ 2 < 0 := mul_neg_of_neg_of_pos hk (pow_pos (norm_pos_iff.2 hT) 2)
  rw [← hflux] at h1
  have h2 := neg_of_mul_neg_right h1 hω.le
  exact (one_lt_sq_iff₀ (norm_nonneg _)).1 (by linarith)

end PhysicsMath.Relativity.BlackHoles
