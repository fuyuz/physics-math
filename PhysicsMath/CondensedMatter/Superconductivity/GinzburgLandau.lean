module

public import PhysicsMath.CondensedMatter.Superconductivity.FirstVariation

/-!
# The Ginzburg–Landau equations

A state makes the free energy stationary if and only if it satisfies

* `αψ + β|ψ|²ψ + (-iħ∇ - qA)²ψ/(2m) = 0`,
* `∇×(∇×A) = j`, with `j = (q/m) Re(ψ̄ (-iħ∇ - qA)ψ)`.

The first equation alone implies that the supercurrent is conserved, `∇·j = 0`.

## Physical assumptions
- Stationarity of the free energy (`Postulates.lean`), for the equivalence. The identity for
  `∇·j` holds for all `ψ` and `A`.

Not covered: boundary conditions at the surface of a sample (the variations used here give the
equations on all of space), and time dependence.

## Main results
- `isStationary_iff`: stationary ⟺ the two Ginzburg–Landau equations
- `divergence_supercurrent`: `∇·j = -(2q/ħ) Im(ψ̄ G)`, where `G` is the left side of the first
  equation
- `IsStationary.divergence_supercurrent_eq_zero`: `∇·j = 0`

## References
- M. Tinkham, *Introduction to Superconductivity*, ch. 4
- E. M. Lifshitz, L. P. Pitaevskii, *Statistical Physics*, Part 2, ch. V
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff ComplexConjugate

namespace PhysicsMath.CondensedMatter.Superconductivity

variable {M : Material} {ψ : Space → ℂ} {A : Space → Space}

theorem continuous_glOperator (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A) :
    Continuous (glOperator M ψ A) := by
  have hψc : Continuous ψ := hψ.continuous
  have hP : ∀ i, ContDiff ℝ 1 (kineticMomentum M A ψ i) := fun i =>
    contDiff_kineticMomentum hA (by norm_num [hψ]) i
  have hPPc : ∀ i, Continuous (kineticMomentum M A (kineticMomentum M A ψ i) i) := fun i =>
    (contDiff_kineticMomentum (n := 0) (hA.of_le zero_le_one) (by simpa using hP i)
      i).continuous
  unfold glOperator
  fun_prop

/-- **The Ginzburg–Landau equations**: a `C²` state makes the free energy stationary if and only
if `αψ + β|ψ|²ψ + (-iħ∇ - qA)²ψ/(2m) = 0` and `∇×(∇×A) = j`. -/
theorem isStationary_iff (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 2 A) :
    IsStationary M ψ A ↔
      (∀ x, glOperator M ψ A x = 0) ∧ ∀ x, curl (curl A) x = supercurrent M ψ A x := by
  have hA1 : ContDiff ℝ 1 A := hA.of_le one_le_two
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  constructor
  · intro h
    have key : ∀ (η : Space → ℂ) (a : Space → Space), ContDiff ℝ ∞ η → HasCompactSupport η →
        ContDiff ℝ ∞ a → HasCompactSupport a →
        ∫ x, (2 * reInner (η x) (glOperator M ψ A x)
          + ∑ i, a x i * (curl (curl A) x i - supercurrent M ψ A x i)) = 0 :=
      fun η a hη hηs ha has => (hasDerivAt_freeEnergy_variation hψ hA (hη.of_le h1) hηs
        (ha.of_le h1) has).unique (h.stationary η a hη hηs ha has)
    have hG : Continuous (glOperator M ψ A) := continuous_glOperator hψ hA1
    have order : ∀ z : ℂ, ∀ x, reInner z (glOperator M ψ A x) = 0 := by
      intro z
      refine eq_zero_of_integral_mul_eq_zero (by unfold reInner; fun_prop) fun φ hφ hφs => ?_
      have := key (fun x => φ x • z) (fun _ => 0) (hφ.smul contDiff_const)
        (hφs.smul_right (f' := fun _ => z)) contDiff_const HasCompactSupport.zero
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at this
      have hf : (fun x => 2 * reInner (φ x • z) (glOperator M ψ A x))
          = fun x => 2 * (φ x * reInner z (glOperator M ψ A x)) := by
        funext x
        simp only [reInner_eq, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        ring
      rw [hf, integral_const_mul] at this
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    refine ⟨fun x => ?_, fun x => funext fun k => ?_⟩
    · have hre := order 1 x
      have him := order Complex.I x
      simp only [reInner_eq, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_mul,
        zero_mul, add_zero, zero_add] at hre him
      exact Complex.ext hre him
    · have hj : Continuous fun x => supercurrent M ψ A x k :=
        (contDiff_pi.1 (contDiff_supercurrent (M := M) hA1 (by norm_num [hψ])) k).continuous
      have hc : Continuous fun x => curl (curl A) x k :=
        (continuous_apply k).comp (continuous_curl (contDiff_curl (n := 1) (by norm_num [hA])))
      refine sub_eq_zero.1 (eq_zero_of_integral_mul_eq_zero (hc.sub hj) (fun φ hφ hφs => ?_) x)
      have hs : HasCompactSupport fun y => (Pi.single k (φ y) : Space) :=
        hφs.comp_left (g := fun t : ℝ => (Pi.single k t : Space)) (Pi.single_zero k)
      have := key (fun _ => 0) (fun y => Pi.single k (φ y)) contDiff_const HasCompactSupport.zero
        ((contDiff_single (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) ∞ k).comp hφ) hs
      simpa [reInner, Pi.single_apply, ite_mul] using this
  · rintro ⟨hG, hC⟩
    refine ⟨hψ, hA, fun η a hη hηs ha has => ?_⟩
    refine (hasDerivAt_freeEnergy_variation hψ hA (hη.of_le h1) hηs (ha.of_le h1)
      has).congr_deriv ?_
    simp [hG, hC, reInner]

theorem IsStationary.glOperator_eq_zero (h : IsStationary M ψ A) (x : Space) :
    glOperator M ψ A x = 0 :=
  ((isStationary_iff h.contDiff_order h.contDiff_potential).1 h).1 x

/-- The second Ginzburg–Landau equation, `∇×B = j`. -/
theorem IsStationary.curl_curl_eq (h : IsStationary M ψ A) (x : Space) :
    curl (curl A) x = supercurrent M ψ A x :=
  ((isStationary_iff h.contDiff_order h.contDiff_potential).1 h).2 x

/-- `∇·j = -(2q/ħ) Im(ψ̄ G)`, where `G = αψ + β|ψ|²ψ + Π²ψ/(2m)`. -/
theorem divergence_supercurrent (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A) (x : Space) :
    divergence (supercurrent M ψ A) x
      = -(2 * M.q / M.ħ) * (conj (ψ x) * glOperator M ψ A x).im := by
  have hP : ∀ i, ContDiff ℝ 1 (kineticMomentum M A ψ i) := fun i =>
    contDiff_kineticMomentum hA (by norm_num [hψ]) i
  have hψd : DifferentiableAt ℝ ψ x := hψ.differentiable two_ne_zero x
  have hħ : (M.ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 M.ħ_pos.ne'
  have hsolve : ∀ (χ : Space → ℂ) (i : Fin 3), partialDeriv i χ x
      = Complex.I / M.ħ * (kineticMomentum M A χ i x + (M.q * A x i : ℝ) * χ x) := by
    intro χ i
    rw [kineticMomentum, sub_add_cancel]
    field_simp
    rw [Complex.I_sq]
    ring
  have hd : ∀ i, partialDeriv i (fun y => supercurrent M ψ A y i) x
      = -(M.q / (M.m * M.ħ))
        * (conj (ψ x) * kineticMomentum M A (kineticMomentum M A ψ i) i x).im := by
    intro i
    have hPd : DifferentiableAt ℝ (kineticMomentum M A ψ i) x :=
      (hP i).differentiable one_ne_zero x
    have hc : HasFDerivAt (fun y => conj (ψ y))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ ψ x)) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hψd.hasFDerivAt
    have h : HasFDerivAt (fun y => supercurrent M ψ A y i)
        ((M.q / M.m) • Complex.reCLM.comp
          (conj (ψ x) • fderiv ℝ (kineticMomentum M A ψ i) x
            + kineticMomentum M A ψ i x
              • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ ψ x))) x := by
      have := (Complex.reCLM.hasFDerivAt.comp x (hc.mul hPd.hasFDerivAt)).const_mul (M.q / M.m)
      simpa only [supercurrent, Function.comp_def, Pi.mul_apply, Complex.reCLM_apply] using this
    have hv : partialDeriv i (fun y => supercurrent M ψ A y i) x
        = M.q / M.m * (conj (ψ x) * partialDeriv i (kineticMomentum M A ψ i) x
          + kineticMomentum M A ψ i x * conj (partialDeriv i ψ x)).re := by
      simp [partialDeriv, h.fderiv]
      ring
    rw [hv, hsolve ψ i, hsolve (kineticMomentum M A ψ i) i]
    have hI : ∀ (z w P Q : ℂ) (v : ℝ),
        (conj z * (Complex.I / M.ħ * (Q + (v : ℂ) * P))
          + P * conj (Complex.I / M.ħ * (w + (v : ℂ) * z))).re
          = -(1 / M.ħ) * ((conj z * Q).im - (P * conj w).im) := by
      intro z w P Q v
      simp only [map_mul, map_add, map_div₀, Complex.conj_I, Complex.conj_ofReal,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_ofReal_re,
        Complex.div_ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    have h0 : (kineticMomentum M A ψ i x * conj (kineticMomentum M A ψ i x)).im = 0 := by
      rw [Complex.mul_conj, Complex.ofReal_im]
    rw [hI, h0, sub_zero]
    ring
  have hsum : (conj (ψ x) * glOperator M ψ A x).im
      = (∑ i, (conj (ψ x) * kineticMomentum M A (kineticMomentum M A ψ i) i x).im)
        / (2 * M.m) := by
    have h0 : (conj (ψ x) * ψ x).im = 0 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
    have h : conj (ψ x) * glOperator M ψ A x
        = ((M.α + M.β * ‖ψ x‖ ^ 2 : ℝ) : ℂ) * (conj (ψ x) * ψ x)
          + (∑ i, conj (ψ x) * kineticMomentum M A (kineticMomentum M A ψ i) i x)
            / (2 * M.m : ℝ) := by
      rw [glOperator, ← Finset.mul_sum]
      push_cast
      ring
    rw [h, Complex.add_im, Complex.im_ofReal_mul, h0, mul_zero, zero_add, Complex.div_ofReal_im,
      Complex.im_sum]
  simp only [divergence, hd, ← Finset.mul_sum]
  rw [hsum]
  have hm := M.m_pos.ne'
  have hħ' := M.ħ_pos.ne'
  field_simp

/-- **The supercurrent is conserved**, `∇·j = 0`, if `ψ` satisfies the first Ginzburg–Landau
equation. -/
theorem divergence_supercurrent_eq_zero (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A) {x : Space}
    (h : glOperator M ψ A x = 0) : divergence (supercurrent M ψ A) x = 0 := by
  rw [divergence_supercurrent hψ hA, h, mul_zero, Complex.zero_im, mul_zero]

/-- The supercurrent of a stationary state is conserved. -/
theorem IsStationary.divergence_supercurrent_eq_zero (h : IsStationary M ψ A) (x : Space) :
    divergence (supercurrent M ψ A) x = 0 :=
  Superconductivity.divergence_supercurrent_eq_zero h.contDiff_order
    (h.contDiff_potential.of_le one_le_two) (h.glOperator_eq_zero x)

end PhysicsMath.CondensedMatter.Superconductivity
