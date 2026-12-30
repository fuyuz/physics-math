module

public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.Mathematics.ComplexPartialDeriv
public import PhysicsMath.Mathematics.PseudoRiemannian.DAlembertian
public import PhysicsMath.Relativity.BlackHoles.Rotating.Connection

/-!
# Separation of the scalar wave equation in Kerr's metric

For `Φ = e^{i(mφ - ωv)} R(r) S(u)` the wave operator splits into a radial and an angular operator.
If `S` solves the equation of the spheroidal harmonics
`(s S')' = ((a ω s - m)²/s - λ) S`, `s = 1 - u²`, then `□Φ = 0` is the radial equation
`Δ R'' + (2r - 2M) R' - 2 i K R' - (2 i ω r + λ) R = 0`, `K = (r² + a²) ω - a m`.

## Physical assumptions
- The scalar wave equation `□Φ = 0` for a test field. `m` is an integer for a single-valued field;
  the statements hold for every real `m`.

## Main definitions
- `kerrScalarMode`

## Main results
- `dAlembertian_kerrScalarMode`
- `dAlembertian_kerrScalarMode_eq_zero_iff`

## Not covered
The existence of the spheroidal harmonics.

## References
- B. Carter, *Global Structure of the Kerr Family of Gravitational Fields*, Phys. Rev. 174, 1559
  (1968), doi 10.1103/PhysRev.174.1559
-/

@[expose] public section

open scoped Topology Matrix
open Filter Set Complex PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.BlackHoles

variable {M a m ω lam : ℝ}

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
        ((differentiableAt_const _).mul (c1.fun_inv hs0)))).sub
          (((differentiableAt_const _).mul d2).mul d3)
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
  have h1 := (((hR0.mul_const (S (y 2))).mul
      ((hsq.const_mul (I * ω)).sub_const (I * m * a))).fun_sub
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

end PhysicsMath.Relativity.BlackHoles
