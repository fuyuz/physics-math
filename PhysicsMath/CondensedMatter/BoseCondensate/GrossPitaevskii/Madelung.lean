module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.CondensedMatter.BoseCondensate.GrossPitaevskii.Basic
public import PhysicsMath.FluidDynamics.Ideal.Euler

/-!
# A condensate is an ideal fluid without vorticity

Write the wave function as `ψ = √n e^{iS/ħ}`, with the density `n > 0` and the phase `S`. The
equation of Gross and Pitaevskii holds exactly if the particles are conserved,
`∂_t n + ∇·(n ∇S/m) = 0`, and the phase obeys
`∂_t S + |∇S|²/(2m) + V + g n + Q = 0` with the **quantum potential**
`Q = -(ħ²/2m) Δ√n/√n` (Madelung). Then the mass density `m n`, the velocity `∇S/m` and the pressure
`g n²/2` solve Euler's equation with the force per mass `-∇(V + Q)/m`, and the velocity has no curl.

## Physical assumptions
- The equation of Gross and Pitaevskii (`SolvesGrossPitaevskii`).

## Main results
- `solvesGrossPitaevskii_madelung_iff`
- `current_madelung`: the velocity `j/n` is `∇S/m`
- `SolvesGrossPitaevskii.solvesContinuity`, `SolvesGrossPitaevskii.solvesEuler`
- `spatialCurl_madelungVelocity`: no vorticity

## Not covered
Zeros of `ψ`, where the phase is not defined and vortices sit (see `Vortices.lean`).

## References
- E. Madelung, *Quantentheorie in hydrodynamischer Form*, Z. Phys. **40**, 322 (1927)
- E. P. Gross, *Structure of a quantized vortex in boson systems*, Nuovo Cimento **20**, 454 (1961)
-/

@[expose] public section

open scoped ComplexConjugate ContDiff
open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics PhysicsMath.FluidDynamics.Ideal

namespace PhysicsMath.CondensedMatter.BoseCondensate

variable {d : ℕ} {ħ m g : ℝ} {V n S : (Fin (d + 1) → ℝ) → ℝ}

/-- The wave function `√n e^{iS/ħ}` with the density `n` and the phase `S`. -/
noncomputable def madelung (ħ : ℝ) (n S : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) : ℂ :=
  (√(n x) : ℂ) * Complex.exp ((S x / ħ : ℝ) * Complex.I)

/-- The **quantum potential** `Q = -(ħ²/2m) Δ√n/√n`. -/
noncomputable def quantumPotential (ħ m : ℝ) (n : (Fin (d + 1) → ℝ) → ℝ)
    (x : Fin (d + 1) → ℝ) : ℝ :=
  -(ħ ^ 2 / (2 * m)) * spatialLaplacian (fun y => √(n y)) x / √(n x)

/-- The velocity `∇S/m` of the condensate. -/
noncomputable def madelungVelocity (m : ℝ) (S : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) :
    Fin d → ℝ :=
  fun i => partialDeriv i.succ S x / m

/-- The left-hand side of the conservation of particles, `∂_t n + ∇·(n ∇S/m)`. -/
noncomputable def madelungContinuity (m : ℝ) (n S : (Fin (d + 1) → ℝ) → ℝ)
    (x : Fin (d + 1) → ℝ) : ℝ :=
  partialDeriv 0 n x + spatialDiv (fun y i => n y * madelungVelocity m S y i) x

/-- The left-hand side of the equation of the phase,
`∂_t S + |∇S|²/(2m) + V + g n + Q`. -/
noncomputable def madelungPhase (ħ m g : ℝ) (V n S : (Fin (d + 1) → ℝ) → ℝ)
    (x : Fin (d + 1) → ℝ) : ℝ :=
  partialDeriv 0 S x + (∑ i : Fin d, partialDeriv i.succ S x ^ 2) / (2 * m) + V x + g * n x
    + quantumPotential ħ m n x

theorem norm_madelung_sq (hn : ∀ x, 0 < n x) (x : Fin (d + 1) → ℝ) :
    ‖madelung ħ n S x‖ ^ 2 = n x := by
  rw [madelung, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hn x).le]

/-- The derivative of `A e^{iθ}`. -/
theorem partialDeriv_mul_exp_I {k : ℕ} {A : (Fin k → ℝ) → ℂ} {θ : (Fin k → ℝ) → ℝ}
    {x : Fin k → ℝ} (hA : DifferentiableAt ℝ A x) (hθ : DifferentiableAt ℝ θ x) (i : Fin k) :
    partialDeriv i (fun y => A y * Complex.exp ((θ y : ℂ) * Complex.I)) x
      = (partialDeriv i A x + Complex.I * ((partialDeriv i θ x : ℝ) : ℂ) * A x)
        * Complex.exp ((θ x : ℂ) * Complex.I) := by
  have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp x hθ.hasFDerivAt).mul_const Complex.I).cexp
  have h2 := hA.hasFDerivAt.mul h1
  rw [partialDeriv, show (fun y => A y * Complex.exp ((θ y : ℂ) * Complex.I))
    = A * fun y => Complex.exp ((Complex.ofRealCLM ∘ θ) y * Complex.I) from rfl, h2.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, Function.comp_apply, smul_eq_mul, partialDeriv]
  ring

theorem partialDeriv_ofReal {k : ℕ} {f : (Fin k → ℝ) → ℝ} {x : Fin k → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin k) :
    partialDeriv i (fun y => (f y : ℂ)) x = ((partialDeriv i f x : ℝ) : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDeriv, show (fun y => (f y : ℂ)) = Complex.ofRealCLM ∘ f from rfl, h.fderiv]
  rfl

/-- **The equation of Gross and Pitaevskii in the variables of Madelung**: the residual of the
equation is `e^{iS/ħ} (-√n (phase equation) + (iħ/(2√n)) (continuity equation))`. -/
theorem residual_madelung (hħ : ħ ≠ 0) (hm : m ≠ 0) (hn : ContDiff ℝ 2 n) (hpos : ∀ x, 0 < n x)
    (hS : ContDiff ℝ 2 S) (x : Fin (d + 1) → ℝ) :
    Complex.I * ħ * partialDeriv 0 (madelung ħ n S) x
      - (-(ħ ^ 2 / (2 * m) : ℝ) * spatialLaplacian (madelung ħ n S) x
        + (V x + g * ‖madelung ħ n S x‖ ^ 2 : ℝ) * madelung ħ n S x)
      = Complex.exp ((S x / ħ : ℝ) * Complex.I)
        * ((-(√(n x) * madelungPhase ħ m g V n S x) : ℝ)
          + Complex.I * (ħ / (2 * √(n x)) * madelungContinuity m n S x : ℝ)) := by
  set R : (Fin (d + 1) → ℝ) → ℝ := fun y => √(n y) with hR
  set θ : (Fin (d + 1) → ℝ) → ℝ := fun y => S y / ħ with hθ
  have hR2 : ContDiff ℝ 2 R := hn.sqrt fun y => (hpos y).ne'
  have hθ2 : ContDiff ℝ 2 θ := hS.div_const ħ
  have hR0 : ∀ y, R y ≠ 0 := fun y => (Real.sqrt_pos.2 (hpos y)).ne'
  have hnR : n = fun y => R y * R y := funext fun y => (Real.mul_self_sqrt (hpos y).le).symm
  have dR : Differentiable ℝ R := hR2.differentiable two_ne_zero
  have dθ : Differentiable ℝ θ := hθ2.differentiable two_ne_zero
  have dS : Differentiable ℝ S := hS.differentiable two_ne_zero
  have d2 : ∀ {f : (Fin (d + 1) → ℝ) → ℝ}, ContDiff ℝ 2 f → ∀ i,
      Differentiable ℝ (partialDeriv i f) := fun hf i =>
    (contDiff_partialDeriv (n := 1) hf).differentiable one_ne_zero
  have pθ : ∀ i y, partialDeriv i θ y = partialDeriv i S y / ħ := by
    intro i y
    have : θ = fun z => ħ⁻¹ * S z := funext fun z => div_eq_inv_mul _ _
    rw [this, partialDeriv_const_mul _ (dS y), inv_mul_eq_div]
  -- the first derivatives
  have hψ : madelung ħ n S = fun y => (R y : ℂ) * Complex.exp ((θ y : ℂ) * Complex.I) := rfl
  have dRc : Differentiable ℝ fun y => (R y : ℂ) := Complex.ofRealCLM.differentiable.comp dR
  have h1 : ∀ i, partialDeriv i (madelung ħ n S) = fun y =>
      (((partialDeriv i R y : ℝ) : ℂ) + Complex.I * ((partialDeriv i θ y : ℝ) : ℂ) * (R y : ℂ))
        * Complex.exp ((θ y : ℂ) * Complex.I) := by
    intro i
    funext y
    rw [hψ, partialDeriv_mul_exp_I (dRc y) (dθ y), partialDeriv_ofReal (dR y)]
  -- the second derivatives
  have h2 : ∀ i, partialDeriv i (partialDeriv i (madelung ħ n S)) x
      = ((partialDeriv i (partialDeriv i R) x - R x * partialDeriv i θ x ^ 2 : ℝ)
          + Complex.I * (2 * partialDeriv i R x * partialDeriv i θ x
            + R x * partialDeriv i (partialDeriv i θ) x : ℝ))
        * Complex.exp ((θ x : ℂ) * Complex.I) := by
    intro i
    have a : DifferentiableAt ℝ (fun y => ((partialDeriv i R y : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.differentiable.comp (d2 hR2 i) x
    have b : DifferentiableAt ℝ (fun y => ((partialDeriv i θ y : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.differentiable.comp (d2 hθ2 i) x
    have c : DifferentiableAt ℝ (fun y => Complex.I * ((partialDeriv i θ y : ℝ) : ℂ)) x :=
      b.const_mul _
    have e : DifferentiableAt ℝ
        (fun y => Complex.I * ((partialDeriv i θ y : ℝ) : ℂ) * (R y : ℂ)) x := c.mul (dRc x)
    have hmul : partialDeriv i (fun y => Complex.I * ((partialDeriv i θ y : ℝ) : ℂ) * (R y : ℂ)) x
        = Complex.I * ((partialDeriv i (partialDeriv i θ) x : ℝ) : ℂ) * (R x : ℂ)
          + Complex.I * ((partialDeriv i θ x : ℝ) : ℂ) * ((partialDeriv i R x : ℝ) : ℂ) := by
      have hb := Complex.ofRealCLM.hasFDerivAt.comp x (d2 hθ2 i x).hasFDerivAt
      have hr := Complex.ofRealCLM.hasFDerivAt.comp x (dR x).hasFDerivAt
      have h := (hb.const_mul Complex.I).mul hr
      rw [partialDeriv, show (fun y => Complex.I * ((partialDeriv i θ y : ℝ) : ℂ) * (R y : ℂ))
        = (fun y => Complex.I * (Complex.ofRealCLM ∘ partialDeriv i θ) y)
          * (Complex.ofRealCLM ∘ R) from rfl, h.fderiv]
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, Function.comp_apply, smul_eq_mul, partialDeriv]
      ring
    rw [h1, partialDeriv_mul_exp_I (a.fun_add e) (dθ x), partialDeriv_add a e,
      partialDeriv_ofReal (d2 hR2 i x), hmul]
    push_cast
    linear_combination ((partialDeriv i θ x : ℝ) : ℂ) ^ 2 * (R x : ℂ)
      * Complex.exp ((θ x : ℂ) * Complex.I) * Complex.I_sq
  have hlap : spatialLaplacian (madelung ħ n S) x
      = ((spatialLaplacian R x - R x * ∑ i : Fin d, partialDeriv i.succ θ x ^ 2 : ℝ)
          + Complex.I * (2 * (∑ i : Fin d, partialDeriv i.succ R x * partialDeriv i.succ θ x)
            + R x * spatialLaplacian θ x : ℝ))
        * Complex.exp ((θ x : ℂ) * Complex.I) := by
    simp only [spatialLaplacian, h2, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Complex.ofReal_sum, Finset.sum_sub_distrib]
    simp only [Finset.mul_sum, mul_assoc]
  -- the continuity equation and the phase equation
  have pn : ∀ i y, partialDeriv i n y = 2 * R y * partialDeriv i R y := by
    intro i y
    conv_lhs => rw [hnR]
    rw [partialDeriv, fderiv_fun_mul (dR y) (dR y)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, partialDeriv]
    ring
  have hC : madelungContinuity m n S x
      = 2 * R x * partialDeriv 0 R x
        + (ħ / m) * (2 * R x * (∑ i : Fin d, partialDeriv i.succ R x * partialDeriv i.succ θ x)
          + R x * R x * spatialLaplacian θ x) := by
    have hθθ : ∀ i : Fin d, partialDeriv i.succ (partialDeriv i.succ θ) x
        = partialDeriv i.succ (partialDeriv i.succ S) x / ħ := by
      intro i
      have e : partialDeriv i.succ θ = fun y => ħ⁻¹ * partialDeriv i.succ S y :=
        funext fun y => by rw [pθ, inv_mul_eq_div]
      rw [e, partialDeriv_const_mul _ (d2 hS _ x), inv_mul_eq_div]
    have hterm : ∀ i : Fin d,
        partialDeriv i.succ (fun y => n y * madelungVelocity m S y i) x
          = (ħ / m) * (2 * R x * (partialDeriv i.succ R x * partialDeriv i.succ θ x)
            + R x * R x * partialDeriv i.succ (partialDeriv i.succ θ) x) := by
      intro i
      have dn : DifferentiableAt ℝ n x := hn.differentiable two_ne_zero x
      have e : (fun y => n y * madelungVelocity m S y i)
          = fun y => m⁻¹ * (n y * partialDeriv i.succ S y) := funext fun y => by
        rw [madelungVelocity]; ring
      rw [e, partialDeriv_const_mul _ (dn.fun_mul (d2 hS _ x)), partialDeriv,
        fderiv_fun_mul dn (d2 hS _ x)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      change m⁻¹ * (n x * partialDeriv i.succ (partialDeriv i.succ S) x
        + partialDeriv i.succ S x * partialDeriv i.succ n x) = _
      rw [pn, pθ, hθθ, congrFun hnR x]
      field_simp
      ring
    rw [madelungContinuity, spatialDiv, pn]
    simp only [hterm, spatialLaplacian, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum : ∑ i : Fin d, partialDeriv i.succ S x ^ 2
      = ħ ^ 2 * ∑ i : Fin d, partialDeriv i.succ θ x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pθ]
    field_simp
  have hPh : madelungPhase ħ m g V n S x
      = ħ * partialDeriv 0 θ x + ħ ^ 2 * (∑ i : Fin d, partialDeriv i.succ θ x ^ 2) / (2 * m)
        + V x + g * n x - ħ ^ 2 / (2 * m) * spatialLaplacian R x / R x := by
    have h0 : ħ * partialDeriv 0 θ x = partialDeriv 0 S x := by
      rw [pθ]
      field_simp
    rw [madelungPhase, quantumPotential, hsum, h0]
    change _ + -(ħ ^ 2 / (2 * m)) * spatialLaplacian R x / R x = _
    ring
  rw [norm_madelung_sq hpos, hlap, h1 0, hC, hPh,
    show √(n x) = R x from rfl,
    show Complex.exp ((S x / ħ : ℝ) * Complex.I) = Complex.exp ((θ x : ℂ) * Complex.I) from rfl,
    show madelung ħ n S x = (R x : ℂ) * Complex.exp ((θ x : ℂ) * Complex.I) from rfl]
  have hRx : (R x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hR0 x)
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem contDiff_madelung (hn : ContDiff ℝ 2 n) (hpos : ∀ x, 0 < n x) (hS : ContDiff ℝ 2 S) :
    ContDiff ℝ 2 (madelung ħ n S) := by
  have hR : ContDiff ℝ 2 fun y => √(n y) := hn.sqrt fun y => (hpos y).ne'
  have hc : ContDiff ℝ 2 fun y => ((√(n y) : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hR
  have hθ : ContDiff ℝ 2 fun y => ((S y / ħ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hS.div_const ħ)
  exact hc.mul (hθ.mul contDiff_const).cexp

/-- **Madelung**: `√n e^{iS/ħ}` solves the equation of Gross and Pitaevskii exactly if the particles
are conserved and the phase obeys `∂_t S + |∇S|²/(2m) + V + g n + Q = 0`. -/
theorem solvesGrossPitaevskii_madelung_iff (hħ : 0 < ħ) (hm : 0 < m) (hn : ContDiff ℝ 2 n)
    (hpos : ∀ x, 0 < n x) (hS : ContDiff ℝ 2 S) :
    SolvesGrossPitaevskii ħ m g V (madelung ħ n S)
      ↔ (∀ x, madelungContinuity m n S x = 0) ∧ ∀ x, madelungPhase ħ m g V n S x = 0 := by
  have key : ∀ x, Complex.I * ħ * partialDeriv 0 (madelung ħ n S) x
      = -(ħ ^ 2 / (2 * m) : ℝ) * spatialLaplacian (madelung ħ n S) x
        + (V x + g * ‖madelung ħ n S x‖ ^ 2 : ℝ) * madelung ħ n S x
      ↔ madelungContinuity m n S x = 0 ∧ madelungPhase ħ m g V n S x = 0 := by
    intro x
    have hR : √(n x) ≠ 0 := (Real.sqrt_pos.2 (hpos x)).ne'
    rw [← sub_eq_zero, residual_madelung hħ.ne' hm.ne' hn hpos hS, mul_eq_zero,
      or_iff_right (Complex.exp_ne_zero _), Complex.ext_iff]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
      add_zero, Complex.zero_re, Complex.add_im, Complex.I_mul_im, zero_add, Complex.zero_im,
      neg_eq_zero, mul_eq_zero, hR, false_or, div_eq_zero_iff, hħ.ne', two_ne_zero, or_self]
    exact and_comm
  constructor
  · intro h
    exact ⟨fun x => ((key x).1 (h.eq x)).1, fun x => ((key x).1 (h.eq x)).2⟩
  · intro h
    exact ⟨hħ, hm, contDiff_madelung hn hpos hS, fun x => (key x).2 ⟨h.1 x, h.2 x⟩⟩

/-- The velocity of the particles, `j/n`, is `∇S/m`. -/
theorem current_madelung (hħ : ħ ≠ 0) (hn : ContDiff ℝ 1 n) (hpos : ∀ x, 0 < n x)
    (hS : ContDiff ℝ 1 S) (x : Fin (d + 1) → ℝ) (i : Fin d) :
    current ħ m (madelung ħ n S) x i = n x * madelungVelocity m S x i := by
  have dR : DifferentiableAt ℝ (fun y => √(n y)) x :=
    (hn.differentiable one_ne_zero x).sqrt (hpos x).ne'
  have dθ : DifferentiableAt ℝ (fun y => S y / ħ) x :=
    ((hS.div_const ħ).differentiable one_ne_zero x)
  have dRc : DifferentiableAt ℝ (fun y => (√(n y) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x dR
  have pθ : partialDeriv i.succ (fun y => S y / ħ) x = partialDeriv i.succ S x / ħ := by
    have e : (fun y => S y / ħ) = fun y => ħ⁻¹ * S y := funext fun y => div_eq_inv_mul _ _
    rw [e, partialDeriv_const_mul _ (hS.differentiable one_ne_zero x), inv_mul_eq_div]
  set e := Complex.exp ((S x / ħ : ℝ) * Complex.I) with he
  have h1 : partialDeriv i.succ (madelung ħ n S) x
      = (((partialDeriv i.succ (fun y => √(n y)) x : ℝ) : ℂ)
        + Complex.I * (partialDeriv i.succ S x / ħ : ℝ) * (√(n x) : ℂ)) * e := by
    rw [show madelung ħ n S
      = fun y => (√(n y) : ℂ) * Complex.exp ((S y / ħ : ℝ) * Complex.I) from rfl,
      partialDeriv_mul_exp_I dRc dθ, partialDeriv_ofReal dR, pθ]
  have h2 : conj e * e = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, he,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  have h3 : conj (madelung ħ n S x) * partialDeriv i.succ (madelung ħ n S) x
      = ((√(n x) * partialDeriv i.succ (fun y => √(n y)) x : ℝ) : ℂ)
        + Complex.I * ((n x * (partialDeriv i.succ S x / ħ) : ℝ) : ℂ) := by
    have hsq : (√(n x) : ℂ) * (√(n x) : ℂ) = (n x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpos x).le]
    rw [h1, show madelung ħ n S x = (√(n x) : ℂ) * e from rfl, map_mul, Complex.conj_ofReal]
    simp only [Complex.ofReal_mul (n x), Complex.ofReal_mul (√(n x)), ← hsq]
    linear_combination (√(n x) : ℂ) * (((partialDeriv i.succ (fun y => √(n y)) x : ℝ) : ℂ)
      + Complex.I * (partialDeriv i.succ S x / ħ : ℝ) * (√(n x) : ℂ)) * h2
  rw [current, h3, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re,
    madelungVelocity, zero_add]
  field_simp

/-! ### The fluid -/

theorem contDiff_madelungVelocity (hS : ContDiff ℝ 2 S) :
    ContDiff ℝ 1 (madelungVelocity m S) :=
  contDiff_pi.2 fun _ => (contDiff_partialDeriv (n := 1) hS).div_const m

/-- **The velocity of a condensate has no curl**, in three dimensions. -/
theorem spatialCurl_madelungVelocity {S : Event → ℝ} (hS : ContDiff ℝ 2 S) (x : Event) :
    spatialCurl (madelungVelocity m S) x = 0 := by
  have h : ∀ i j : Fin 3,
      partialDeriv i.succ (fun y => madelungVelocity m S y j) x
        = m⁻¹ * partialDeriv i.succ (partialDeriv j.succ S) x := by
    intro i j
    have e : (fun y => madelungVelocity m S y j) = fun y => m⁻¹ * partialDeriv j.succ S y :=
      funext fun y => div_eq_inv_mul _ _
    rw [e, partialDeriv_const_mul _
      ((contDiff_partialDeriv (n := 1) hS).differentiable one_ne_zero x)]
  have h21 := h 1 2
  have h12 := h 2 1
  have h02 := h 2 0
  have h20 := h 0 2
  have h10 := h 0 1
  have h01 := h 1 0
  simp only [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
    show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl] at h21 h12 h02 h20 h10 h01
  funext i
  fin_cases i
  · simp [spatialCurl, h21, h12, partialDeriv_comm hS 2 3]
  · simp [spatialCurl, h02, h20, partialDeriv_comm hS 3 1]
  · simp [spatialCurl, h10, h01, partialDeriv_comm hS 1 2]

section Fluid

variable {V n S : Event → ℝ}

/-- **The particles of a condensate form a fluid**: the mass density `m n` and the velocity `∇S/m`
obey the continuity equation. -/
theorem SolvesGrossPitaevskii.solvesContinuity (hn : ContDiff ℝ 2 n) (hpos : ∀ x, 0 < n x)
    (hS : ContDiff ℝ 2 S) (h : SolvesGrossPitaevskii ħ m g V (madelung ħ n S)) :
    SolvesContinuity (fun x => m * n x) (madelungVelocity m S) := by
  have hc := ((solvesGrossPitaevskii_madelung_iff h.hbar_pos h.mass_pos hn hpos hS).1 h).1
  have hv := contDiff_madelungVelocity (m := m) hS
  refine ⟨contDiff_const.mul (hn.of_le one_le_two), hv, fun x => ?_⟩
  have dn : DifferentiableAt ℝ n x := hn.differentiable two_ne_zero x
  have dnv : ∀ i, DifferentiableAt ℝ (fun y => n y * madelungVelocity m S y i) x := fun i =>
    dn.fun_mul ((contDiff_pi.1 hv i).differentiable one_ne_zero x)
  have e : spatialDiv (fun y j => m * n y * madelungVelocity m S y j) x
      = m * spatialDiv (fun y j => n y * madelungVelocity m S y j) x := by
    rw [spatialDiv, spatialDiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← partialDeriv_const_mul _ (dnv i)]
    simp only [mul_assoc]
  rw [e, partialDeriv_const_mul _ dn, ← mul_add]
  exact mul_eq_zero_of_right _ (hc x)

/-- **A condensate is an ideal fluid**: the mass density `m n`, the velocity `∇S/m` and the pressure
`g n²/2` solve Euler's equation with the force per mass `-∇(V + Q)/m`. -/
theorem SolvesGrossPitaevskii.solvesEuler (hn : ContDiff ℝ 3 n) (hpos : ∀ x, 0 < n x)
    (hS : ContDiff ℝ 2 S) (hV : Differentiable ℝ V)
    (h : SolvesGrossPitaevskii ħ m g V (madelung ħ n S)) :
    SolvesEuler (fun x => m * n x) (madelungVelocity m S) (fun x => g * n x ^ 2 / 2)
      (fun x i => -partialDeriv i.succ (fun y => V y + quantumPotential ħ m n y) x / m) := by
  have hn2 : ContDiff ℝ 2 n := hn.of_le (by exact_mod_cast Nat.le_succ 2)
  have hph := ((solvesGrossPitaevskii_madelung_iff h.hbar_pos h.mass_pos hn2 hpos hS).1 h).2
  have hm := h.mass_pos.ne'
  have hv := contDiff_madelungVelocity (m := m) hS
  refine ⟨hv, (contDiff_const.mul ((hn2.of_le one_le_two).pow 2)).div_const 2, fun x i => ?_⟩
  -- differentiability of the terms of the phase equation
  have hR : ContDiff ℝ 3 fun y => √(n y) := hn.sqrt fun y => (hpos y).ne'
  have hlap : ContDiff ℝ 1 (spatialLaplacian fun y => √(n y)) :=
    ContDiff.sum fun j _ => contDiff_partialDeriv (n := 1) (contDiff_partialDeriv (n := 2) hR)
  have dQ : Differentiable ℝ (quantumPotential ħ m n) :=
    ((contDiff_const.mul hlap).div (hR.of_le (by exact_mod_cast Nat.le_add_left 1 2))
      fun y => (Real.sqrt_pos.2 (hpos y)).ne').differentiable one_ne_zero
  have dS0 : Differentiable ℝ (partialDeriv 0 S) :=
    (contDiff_partialDeriv (n := 1) hS).differentiable one_ne_zero
  have dS1 : ∀ j : Fin 3, Differentiable ℝ (partialDeriv j.succ S) := fun j =>
    (contDiff_partialDeriv (n := 1) hS).differentiable one_ne_zero
  have dn : Differentiable ℝ n := hn2.differentiable two_ne_zero
  -- the gradient of the phase equation
  have dK : DifferentiableAt ℝ
      (fun y => (∑ j : Fin 3, partialDeriv j.succ S y ^ 2) / (2 * m)) x :=
    (DifferentiableAt.fun_sum fun j _ => (dS1 j x).pow 2).mul_const _
  have hgrad : partialDeriv i.succ (partialDeriv 0 S) x
      + (∑ j : Fin 3, partialDeriv j.succ S x * partialDeriv i.succ (partialDeriv j.succ S) x) / m
      + g * partialDeriv i.succ n x
      + partialDeriv i.succ (fun y => V y + quantumPotential ħ m n y) x = 0 := by
    have h0 : partialDeriv i.succ (madelungPhase ħ m g V n S) x = 0 := by
      rw [funext hph, partialDeriv_const]
    have e : madelungPhase ħ m g V n S = fun y =>
        partialDeriv 0 S y + (∑ j : Fin 3, partialDeriv j.succ S y ^ 2) / (2 * m)
          + g * n y + (V y + quantumPotential ħ m n y) := by
      funext y
      rw [madelungPhase]
      ring
    have hsum : partialDeriv i.succ
        (fun y => (∑ j : Fin 3, partialDeriv j.succ S y ^ 2) / (2 * m)) x
        = (∑ j : Fin 3, partialDeriv j.succ S x * partialDeriv i.succ (partialDeriv j.succ S) x)
          / m := by
      have e1 : (fun y => (∑ j : Fin 3, partialDeriv j.succ S y ^ 2) / (2 * m))
          = fun y => (2 * m)⁻¹ * ∑ j : Fin 3, partialDeriv j.succ S y * partialDeriv j.succ S y :=
        funext fun y => by
          rw [div_eq_inv_mul]
          simp only [sq]
      have dP : ∀ j : Fin 3, DifferentiableAt ℝ
          (fun y => partialDeriv j.succ S y * partialDeriv j.succ S y) x := fun j =>
        (dS1 j x).fun_mul (dS1 j x)
      have hp : ∀ j : Fin 3, partialDeriv i.succ
          (fun y => partialDeriv j.succ S y * partialDeriv j.succ S y) x
          = 2 * (partialDeriv j.succ S x * partialDeriv i.succ (partialDeriv j.succ S) x) := by
        intro j
        rw [partialDeriv, fderiv_fun_mul (dS1 j x) (dS1 j x)]
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, partialDeriv]
        ring
      rw [e1, partialDeriv_const_mul _ (DifferentiableAt.fun_sum fun j _ => dP j),
        partialDeriv_sum fun j _ => dP j]
      simp only [hp, ← Finset.mul_sum]
      field_simp
    have d1 := (dS0 x).fun_add dK
    have d2 := d1.fun_add ((dn x).const_mul g)
    rw [e, partialDeriv_add d2 ((hV x).fun_add (dQ x)),
      partialDeriv_add d1 ((dn x).const_mul g), partialDeriv_add (dS0 x) dK,
      partialDeriv_const_mul _ (dn x), hsum] at h0
    exact h0
  -- the material derivative of the velocity
  have hvel : ∀ μ : Fin 4, partialDeriv μ (fun y => madelungVelocity m S y i) x
      = partialDeriv μ (partialDeriv i.succ S) x / m := by
    intro μ
    have e : (fun y => madelungVelocity m S y i) = fun y => m⁻¹ * partialDeriv i.succ S y :=
      funext fun y => div_eq_inv_mul _ _
    rw [e, partialDeriv_const_mul _ (dS1 i x), inv_mul_eq_div]
  have hmat : materialDeriv (madelungVelocity m S) (fun y => madelungVelocity m S y i) x
      = (partialDeriv i.succ (partialDeriv 0 S) x
        + (∑ j : Fin 3, partialDeriv j.succ S x * partialDeriv i.succ (partialDeriv j.succ S) x)
          / m) / m := by
    rw [materialDeriv, hvel, partialDeriv_comm hS 0 i.succ, add_div, Finset.sum_div,
      Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hvel, partialDeriv_comm hS j.succ i.succ, madelungVelocity]
    ring
  have hpr : partialDeriv i.succ (fun y => g * n y ^ 2 / 2) x
      = g * n x * partialDeriv i.succ n x := by
    have e : (fun y => g * n y ^ 2 / 2) = fun y => g / 2 * (n y * n y) := funext fun y => by ring
    rw [e, partialDeriv_const_mul _ ((dn x).fun_mul (dn x)), partialDeriv,
      fderiv_fun_mul (dn x) (dn x)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, partialDeriv]
    ring
  have hpot : partialDeriv i.succ (fun y => V y + quantumPotential ħ m n y) x
      = -(partialDeriv i.succ (partialDeriv 0 S) x
        + (∑ j : Fin 3, partialDeriv j.succ S x * partialDeriv i.succ (partialDeriv j.succ S) x) / m
        + g * partialDeriv i.succ n x) := by
    linear_combination hgrad
  rw [hmat, hpr, hpot]
  field_simp
  ring

end Fluid

end PhysicsMath.CondensedMatter.BoseCondensate
