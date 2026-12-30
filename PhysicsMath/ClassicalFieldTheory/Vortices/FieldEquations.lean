module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import PhysicsMath.ClassicalFieldTheory.Vortices.Radial
public import PhysicsMath.Mathematics.PathSpeed

/-!
# Vortices: the field equations and the first-order equations

The energy of `Fields.lean` is stationary if the field equations hold:
`D_1D_1φ + D_2D_2φ + (β/2)(1 - |φ|²)φ = 0`, `∂_2 B = J_1` and `∂_1 B = -J_2`. At the critical
coupling `β = 1` every solution of the first-order equations of Bogomolny
`D_1φ + i s D_2φ = 0`, `B = s (1 - |φ|²)/2`, with the sign `s = ±1`, solves them. A radial ansatz
with `f' = N (1 - a) f/r` and `N a'/r = (1 - f²)/2` solves the first-order equations in the plane.

## Physical assumptions
The energy of the fields is an input that describes the system (`Fields.lean`); the field
equations are its Euler–Lagrange equations, which are stated, not derived from a variational
principle.

## Main definitions
- `SolvesVortexEquations β A φ U`, `SolvesBogomolny s A φ U`

## Main results
- `SolvesBogomolny.solvesVortexEquations`
- `solvesBogomolny_radial`

## Not covered
The converse (solutions of the field equations with finite energy satisfy the first-order
equations) and existence (Taubes).

## References
- E. B. Bogomolny, *The stability of classical solutions*, Sov. J. Nucl. Phys. **24**, 449 (1976)
- H. J. de Vega, F. A. Schaposnik, *Classical vortex solution of the Abelian Higgs model*,
  Phys. Rev. D **14**, 1100 (1976), doi 10.1103/PhysRevD.14.1100
-/

@[expose] public section

open Complex Set Filter PhysicsMath.Mathematics
open scoped Topology ContDiff ComplexConjugate

namespace PhysicsMath.ClassicalFieldTheory.Vortices

variable {φ : (Fin 2 → ℝ) → ℂ} {A : (Fin 2 → ℝ) → Fin 2 → ℝ} {U : Set (Fin 2 → ℝ)}
  {x : Fin 2 → ℝ} {β s : ℝ}

/-- The **field equations** on the set `U`, for fields that are twice continuously differentiable
there. -/
structure SolvesVortexEquations (β : ℝ) (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℂ)
    (U : Set (Fin 2 → ℝ)) : Prop where
  contDiffOn_field : ContDiffOn ℝ 2 φ U
  contDiffOn_potential : ∀ k, ContDiffOn ℝ 2 (fun y => A y k) U
  field : ∀ x ∈ U, covDeriv A (covDeriv A φ 0) 0 x + covDeriv A (covDeriv A φ 1) 1 x
    + β / 2 * (1 - normSq (φ x)) * φ x = 0
  ampere_one : ∀ x ∈ U, partialDeriv 1 (magneticField A) x = current A φ 0 x
  ampere_two : ∀ x ∈ U, partialDeriv 0 (magneticField A) x = -current A φ 1 x

/-- The **first-order equations** `D_1φ + i s D_2φ = 0`, `B = s (1 - |φ|²)/2` on the set `U`. -/
structure SolvesBogomolny (s : ℝ) (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℂ)
    (U : Set (Fin 2 → ℝ)) : Prop where
  contDiffOn_field : ContDiffOn ℝ 2 φ U
  contDiffOn_potential : ∀ k, ContDiffOn ℝ 2 (fun y => A y k) U
  covariant : ∀ x ∈ U, covDeriv A φ 0 x + I * s * covDeriv A φ 1 x = 0
  magnetic : ∀ x ∈ U, magneticField A x = s * (1 - normSq (φ x)) / 2

private theorem partialDeriv_eq_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => f (x + t • Pi.single i 1)) (partialDeriv i f x) 0 := by
  have h0 : x + (0 : ℝ) • (Pi.single i 1 : Fin 2 → ℝ) = x := by simp
  have h := hasDerivAt_line_partialDeriv (f := f) (x := x) (i := i) (t := 0) (by rwa [h0])
  rwa [h0] at h

private theorem partialDeriv_normSq (hφ : DifferentiableAt ℝ φ x) (i : Fin 2) :
    partialDeriv i (fun y => normSq (φ y)) x = 2 * (conj (φ x) * partialDeriv i φ x).re := by
  have h := partialDeriv_eq_line hφ i
  have h1 := h.norm_sq
  have hd : DifferentiableAt ℝ (fun y => normSq (φ y)) x := by
    simp only [normSq_eq_norm_sq]
    exact hφ.norm_sq ℝ
  refine (partialDeriv_eq_line hd i).unique ?_
  simp only [normSq_eq_norm_sq]
  refine h1.congr_deriv ?_
  simp only [zero_smul, add_zero, Complex.inner, mul_re, conj_re, conj_im]
  ring

/-- `Re(φ̄ D_iφ) = ∂_i |φ|²/2`. -/
private theorem re_conj_mul_covDeriv (hφ : DifferentiableAt ℝ φ x) (i : Fin 2) :
    (conj (φ x) * covDeriv A φ i x).re = partialDeriv i (fun y => normSq (φ y)) x / 2 := by
  rw [partialDeriv_normSq hφ, covDeriv]
  simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, conj_re, conj_im, ofReal_re, ofReal_im]
  ring

private theorem differentiableAt_covDeriv (hφ : ContDiffAt ℝ 2 φ x)
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) x) (j : Fin 2) :
    DifferentiableAt ℝ (covDeriv A φ j) x :=
  (differentiableAt_partialDeriv_of_contDiffAt hφ j).sub
    (((differentiableAt_const I).mul (ofRealCLM.differentiableAt.comp x (hA j))).mul
      (hφ.differentiableAt two_ne_zero))

/-- `D_i D_j φ` in terms of partial derivatives. -/
private theorem covDeriv_covDeriv (hφ : ContDiffAt ℝ 2 φ x)
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) x) (i j : Fin 2) :
    covDeriv A (covDeriv A φ j) i x
      = partialDeriv i (partialDeriv j φ) x
        - I * (partialDeriv i (fun y => A y j) x * φ x + A x j * partialDeriv i φ x)
        - I * A x i * covDeriv A φ j x := by
  have hd : DifferentiableAt ℝ φ x := hφ.differentiableAt two_ne_zero
  have hdj := differentiableAt_partialDeriv_of_contDiffAt hφ j
  have hAj := (partialDeriv_eq_line (hA j) i).ofReal_comp
  have h := (partialDeriv_eq_line hdj i).sub ((hAj.const_mul I).mul (partialDeriv_eq_line hd i))
  have e : partialDeriv i (covDeriv A φ j) x
      = partialDeriv i (partialDeriv j φ) x
        - I * (partialDeriv i (fun y => A y j) x * φ x + A x j * partialDeriv i φ x) := by
    refine (partialDeriv_eq_line (differentiableAt_covDeriv hφ hA j) i).unique
      ((h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl))
    simp only [zero_smul, add_zero]
    ring
  rw [covDeriv, e]

/-- **The commutator** `[D_1, D_2] φ = -i B φ`. -/
theorem covDeriv_commutator (hφ : ContDiffAt ℝ 2 φ x)
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) x) :
    covDeriv A (covDeriv A φ 1) 0 x - covDeriv A (covDeriv A φ 0) 1 x
      = -I * magneticField A x * φ x := by
  rw [covDeriv_covDeriv hφ hA, covDeriv_covDeriv hφ hA, partialDeriv_comm_of_contDiffAt hφ 0 1,
    magneticField, covDeriv, covDeriv]
  push_cast
  ring

private theorem covDeriv_const_mul {ψ : (Fin 2 → ℝ) → ℂ} (c : ℂ) (hψ : DifferentiableAt ℝ ψ x)
    (i : Fin 2) : covDeriv A (fun y => c * ψ y) i x = c * covDeriv A ψ i x := by
  have h : partialDeriv i (fun y => c * ψ y) x = c * partialDeriv i ψ x := by
    refine (partialDeriv_eq_line (hψ.const_mul c) i).unique ?_
    exact (partialDeriv_eq_line hψ i).const_mul c
  rw [covDeriv, covDeriv, h]
  ring

private theorem covDeriv_congr {ψ χ : (Fin 2 → ℝ) → ℂ} (h : ψ =ᶠ[𝓝 x] χ) (i : Fin 2) :
    covDeriv A ψ i x = covDeriv A χ i x := by
  rw [covDeriv, covDeriv, partialDeriv, partialDeriv, h.fderiv_eq, h.eq_of_nhds]

/-- **Solutions of the first-order equations solve the field equations** at the critical coupling
`β = 1`, on every open set. -/
theorem SolvesBogomolny.solvesVortexEquations (h : SolvesBogomolny s A φ U) (hs : s ^ 2 = 1)
    (hU : IsOpen U) : SolvesVortexEquations 1 A φ U := by
  have hsC : (s : ℂ) * s = 1 := by
    rw [← sq]
    exact_mod_cast hs
  have hφ : ∀ x ∈ U, ContDiffAt ℝ 2 φ x := fun x hx =>
    h.contDiffOn_field.contDiffAt (hU.mem_nhds hx)
  have hA : ∀ x ∈ U, ∀ k, DifferentiableAt ℝ (fun y => A y k) x := fun x hx k =>
    ((h.contDiffOn_potential k).contDiffAt (hU.mem_nhds hx)).differentiableAt two_ne_zero
  -- the two forms of the first equation
  have h2 : ∀ x ∈ U, covDeriv A φ 1 x = I * s * covDeriv A φ 0 x := by
    intro x hx
    linear_combination -(I * s) * h.covariant x hx + (s : ℂ) * s * covDeriv A φ 1 x * I_sq
      - covDeriv A φ 1 x * hsC
  have h1 : ∀ x ∈ U, covDeriv A φ 0 x = -(I * s) * covDeriv A φ 1 x := by
    intro x hx
    linear_combination h.covariant x hx
  have hB : ∀ x ∈ U, ∀ i, partialDeriv i (magneticField A) x
      = -(s * partialDeriv i (fun y => normSq (φ y)) x / 2) := by
    intro x hx i
    have e : magneticField A =ᶠ[𝓝 x] fun y => s * (1 - normSq (φ y)) / 2 :=
      Filter.eventually_of_mem (hU.mem_nhds hx) h.magnetic
    have hd : DifferentiableAt ℝ (fun y => normSq (φ y)) x := by
      simp only [normSq_eq_norm_sq]
      exact ((hφ x hx).differentiableAt two_ne_zero).norm_sq ℝ
    have hl := (((partialDeriv_eq_line hd i).const_sub 1).const_mul s).div_const 2
    have hd' : DifferentiableAt ℝ (fun y => s * (1 - normSq (φ y)) / 2) x :=
      by
        simp only [div_eq_mul_inv]
        exact ((hd.const_sub 1).const_mul s).mul_const _
    have h3 : partialDeriv i (fun y => s * (1 - normSq (φ y)) / 2) x
        = s * -partialDeriv i (fun y => normSq (φ y)) x / 2 :=
      (partialDeriv_eq_line hd' i).unique hl
    rw [partialDeriv, e.fderiv_eq, ← partialDeriv, h3]
    ring
  refine ⟨h.contDiffOn_field, h.contDiffOn_potential, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · have hd := fun j => differentiableAt_covDeriv (hφ x hx) (hA x hx) j
    have e2 : covDeriv A (covDeriv A φ 1) 1 x = I * s * covDeriv A (covDeriv A φ 0) 1 x := by
      rw [← covDeriv_const_mul _ (hd 0)]
      exact covDeriv_congr (Filter.eventually_of_mem (hU.mem_nhds hx) h2) 1
    have e1 : covDeriv A (covDeriv A φ 0) 0 x = -(I * s) * covDeriv A (covDeriv A φ 1) 0 x := by
      rw [← covDeriv_const_mul _ (hd 1)]
      exact covDeriv_congr (Filter.eventually_of_mem (hU.mem_nhds hx) h1) 0
    have hc := covDeriv_commutator (hφ x hx) (hA x hx)
    rw [h.magnetic x hx] at hc
    rw [e1, e2]
    push_cast at hc ⊢
    linear_combination -(I * s) * hc + (s : ℂ) * s * (1 - normSq (φ x)) / 2 * φ x * I_sq
      - (1 - normSq (φ x)) / 2 * φ x * hsC
  · have hr := re_conj_mul_covDeriv (A := A) ((hφ x hx).differentiableAt two_ne_zero) 1
    rw [hB x hx, current, h1 x hx]
    have e : (conj (φ x) * (-(I * s) * covDeriv A φ 1 x)).im
        = -(s * (conj (φ x) * covDeriv A φ 1 x).re) := by
      simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re, conj_im, ofReal_re,
        ofReal_im]
      ring
    rw [e, hr]
    ring
  · have hr := re_conj_mul_covDeriv (A := A) ((hφ x hx).differentiableAt two_ne_zero) 0
    rw [hB x hx, current, h2 x hx]
    have e : (conj (φ x) * (I * s * covDeriv A φ 0 x)).im
        = s * (conj (φ x) * covDeriv A φ 0 x).re := by
      simp only [mul_re, mul_im, I_re, I_im, conj_re, conj_im, ofReal_re, ofReal_im]
      ring
    rw [e, hr]
    ring

/-- The **vacuum** `φ = 1`, `A = 0` solves the first-order equations. -/
theorem solvesBogomolny_vacuum (s : ℝ) : SolvesBogomolny s 0 (fun _ => 1) univ := by
  have h1 : ∀ (j : Fin 2) (x : Fin 2 → ℝ), covDeriv 0 (fun _ => 1) j x = 0 := fun j x => by
    simp [covDeriv, partialDeriv_const]
  refine ⟨contDiffOn_const, fun _ => contDiffOn_const, fun x _ => by simp [h1], fun x _ => ?_⟩
  simp [magneticField, partialDeriv_const]

/-- **A radial solution of the first-order equations** `f' = N (1 - a) f/r`,
`N a'/r = (1 - f²)/2` gives a solution of the first-order equations in the plane without the
origin. -/
theorem solvesBogomolny_radial (N : ℕ) {f a : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (ha : ContDiffOn ℝ 2 a (Ioi 0)) (h1 : ∀ r > 0, deriv f r = N * (1 - a r) * f r / r)
    (h2 : ∀ r > 0, N * deriv a r / r = (1 - f r ^ 2) / 2) :
    SolvesBogomolny 1 (vortexPotential N a) (vortexField N f) {x | x ≠ 0} := by
  have hr : ∀ x : Fin 2 → ℝ, x ≠ 0 → ContDiffAt ℝ 2 radius x := fun x hx =>
    contDiffAt_radius hx
  have hcomp : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 2 g (Ioi 0) → ∀ x : Fin 2 → ℝ, x ≠ 0 →
      ContDiffAt ℝ 2 (fun y => g (radius y)) x := fun hg x hx =>
    (hg.contDiffAt (Ioi_mem_nhds (radius_pos hx))).comp x (hr x hx)
  have hcoord : ∀ i : Fin 2, ContDiff ℝ 2 fun y : Fin 2 → ℝ => y i := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).contDiff
  have hcoordC : ∀ i : Fin 2, ContDiff ℝ 2 fun y : Fin 2 → ℝ => (y i : ℂ) := fun i =>
    ofRealCLM.contDiff.comp (hcoord i)
  have hdiff : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 2 g (Ioi 0) → ∀ x : Fin 2 → ℝ, x ≠ 0 →
      DifferentiableAt ℝ g (radius x) := fun hg x hx =>
    (hg.contDiffAt (Ioi_mem_nhds (radius_pos hx))).differentiableAt two_ne_zero
  refine ⟨fun x hx => ?_, fun k x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hr0 : (radius x : ℂ) ≠ 0 := ofReal_ne_zero.2 (radius_pos hx).ne'
    have hrc : ContDiffAt ℝ 2 (fun y => (radius y : ℂ)) x :=
      ofRealCLM.contDiff.contDiffAt.comp x (hr x hx)
    have h1 : ContDiffAt ℝ 2 (fun y => (f (radius y) : ℂ)) x :=
      ofRealCLM.contDiff.contDiffAt.comp x (hcomp hf x hx)
    have h2 : ContDiffAt ℝ 2 (fun y : Fin 2 → ℝ => (y 0 : ℂ) + I * y 1) x :=
      (hcoordC 0).contDiffAt.add (contDiffAt_const.mul (hcoordC 1).contDiffAt)
    have h3 : ContDiffAt ℝ 2 (fun y => ((y 0 : ℂ) + I * y 1) / radius y) x := by
      simp only [div_eq_mul_inv]
      exact h2.mul (hrc.inv hr0)
    exact (h1.mul (h3.pow N)).contDiffWithinAt
  · have hr0 : radius x ^ 2 ≠ 0 := pow_ne_zero 2 (radius_pos hx).ne'
    have hv : ContDiffAt ℝ 2 (fun y : Fin 2 → ℝ => ![-y 1, y 0] k) x := by
      fin_cases k
      · exact (hcoord 1).neg.contDiffAt
      · exact (hcoord 0).contDiffAt
    exact ((contDiffAt_const.mul ((hcomp ha x hx).div ((hr x hx).pow 2) hr0)).mul
      hv).contDiffWithinAt
  · have hr0 := radius_pos hx
    have hC : (radius x : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
    have hp : (x 0 : ℂ) + I * x 1 = radius x * phase x := by
      rw [phase, mul_div_cancel₀ _ hC]
    rw [covDeriv_vortexField hx (hdiff hf x hx), covDeriv_vortexField hx (hdiff hf x hx),
      h1 _ hr0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    field_simp
    linear_combination (N * (1 - (a (radius x) : ℂ)) * f (radius x) * phase x ^ N * x 0) * I_sq
  · rw [magneticField_vortexPotential hx (hdiff ha x hx), h2 _ (radius_pos hx), vortexField]
    have hC : normSq (((x 0 : ℂ) + I * x 1) / radius x) = 1 := by
      have hr0 := (radius_pos hx).ne'
      have h : normSq ((x 0 : ℂ) + I * x 1) = radius x ^ 2 := by
        rw [mul_comm, normSq_add_mul_I, radius_sq, radiusSq, Fin.sum_univ_two]
      rw [map_div₀, h, normSq_ofReal, sq, div_self (mul_ne_zero hr0 hr0)]
    rw [map_mul, map_pow, hC, one_pow, mul_one, normSq_ofReal, ← sq, one_mul]

end PhysicsMath.ClassicalFieldTheory.Vortices
