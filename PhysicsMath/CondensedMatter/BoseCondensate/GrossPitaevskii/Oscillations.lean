module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.CondensedMatter.BoseCondensate.GrossPitaevskii.Basic
public import PhysicsMath.CondensedMatter.Superfluidity.Spectrum

/-!
# Small oscillations of a uniform condensate

Without a potential, `√n₀ e^{-ign₀t/ħ}` solves the equation of Gross and Pitaevskii. For
`ψ = (√n₀ + u) e^{-ign₀t/ħ}` the equation is, up to terms of second order in `u`,
`iħ ∂_t u = -(ħ²/2m) Δu + g n₀ (u + ū)`. A plane wave `A e^{iθ} + B̄ e^{-iθ}`, `θ = k·x - ωt`,
solves it for some `(A, B) ≠ 0` exactly if `(ħω)² = ε (ε + 2 g n₀)`, `ε = ħ²k²/(2m)`:
**Bogoliubov's spectrum**, here from the classical field. With an attraction there are solutions of
the linear equation that grow exponentially: the uniform condensate is unstable.

## Physical assumptions
- The equation of Gross and Pitaevskii with `V = 0`.

## Main definitions
- `uniformCondensate ħ g n₀`
- `gpResidual`, `bogoliubovResidual`, `SolvesBogoliubov`
- `planeWave A B k ω`

## Main results
- `solvesGrossPitaevskii_uniformCondensate`
- `gpResidual_perturbation`: the linear equation with its remainder of second order
- `exists_solvesBogoliubov_planeWave_iff`, `..._iff_bogoliubovEnergy`: the dispersion relation
- `exists_growing_solvesBogoliubov`: the instability for `g < 0`

## Not covered
The stability of the nonlinear equation; that the excitations of the quantum gas have this spectrum
(see `Superfluidity/Bogoliubov.lean` for the Hamiltonian of Bogoliubov, which is an input there).

## References
- E. P. Gross, *Structure of a quantized vortex in boson systems*, Nuovo Cimento **20**, 454 (1961)
- N. N. Bogoliubov, *On the theory of superfluidity*, J. Phys. (USSR) **11**, 23 (1947)
-/

@[expose] public section

open scoped ComplexConjugate Real
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.Superfluidity

namespace PhysicsMath.CondensedMatter.BoseCondensate

variable {d : ℕ} {ħ m g n₀ : ℝ} {u : (Fin (d + 1) → ℝ) → ℂ}

/-- The left-hand side minus the right-hand side of the equation of Gross and Pitaevskii without
potential. -/
noncomputable def gpResidual (ħ m g : ℝ) (ψ : (Fin (d + 1) → ℝ) → ℂ) (x : Fin (d + 1) → ℝ) : ℂ :=
  Complex.I * ħ * partialDeriv 0 ψ x + (ħ ^ 2 / (2 * m) : ℝ) * spatialLaplacian ψ x
    - (g * ‖ψ x‖ ^ 2 : ℝ) * ψ x

/-- The same for the equation linearized around the uniform condensate of density `n₀`,
`iħ ∂_t u + (ħ²/2m) Δu - g n₀ (u + ū)`. -/
noncomputable def bogoliubovResidual (ħ m g n₀ : ℝ) (u : (Fin (d + 1) → ℝ) → ℂ)
    (x : Fin (d + 1) → ℝ) : ℂ :=
  Complex.I * ħ * partialDeriv 0 u x + (ħ ^ 2 / (2 * m) : ℝ) * spatialLaplacian u x
    - (g * n₀ : ℝ) * (u x + conj (u x))

/-- The **linearized equation** `iħ ∂_t u = -(ħ²/2m) Δu + g n₀ (u + ū)`. -/
structure SolvesBogoliubov (ħ m g n₀ : ℝ) (u : (Fin (d + 1) → ℝ) → ℂ) : Prop where
  /-- The perturbation is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 u
  /-- The equation at every event. -/
  eq : ∀ x, bogoliubovResidual ħ m g n₀ u x = 0

/-- The wave function `(√n₀ + u) e^{-ign₀t/ħ}` of a perturbed uniform condensate. -/
noncomputable def perturbedCondensate (ħ g n₀ : ℝ) (u : (Fin (d + 1) → ℝ) → ℂ)
    (x : Fin (d + 1) → ℝ) : ℂ :=
  ((√n₀ : ℂ) + u x) * Complex.exp ((-(g * n₀ / ħ * x 0) : ℝ) * Complex.I)

/-- The **uniform condensate** `√n₀ e^{-ign₀t/ħ}`. -/
noncomputable def uniformCondensate (ħ g n₀ : ℝ) : (Fin (d + 1) → ℝ) → ℂ :=
  perturbedCondensate ħ g n₀ 0

/-- **The linearization with its remainder**: for `ψ = (√n₀ + u) e^{-ign₀t/ħ}` the residual of the
equation is the phase factor times the residual of the linear equation minus terms of second and
third order in `u`. -/
theorem gpResidual_perturbation (hħ : ħ ≠ 0) (hn : 0 ≤ n₀) (hu : ContDiff ℝ 2 u)
    (x : Fin (d + 1) → ℝ) :
    gpResidual ħ m g (perturbedCondensate ħ g n₀ u) x
      = Complex.exp ((-(g * n₀ / ħ * x 0) : ℝ) * Complex.I)
        * (bogoliubovResidual ħ m g n₀ u x
          - g * (√n₀ * (2 * (‖u x‖ ^ 2 : ℝ) + u x ^ 2) + (‖u x‖ ^ 2 : ℝ) * u x)) := by
  set Φ : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
    (-(g * n₀ / ħ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0 with hΦ
  have hΦx : ∀ y : Fin (d + 1) → ℝ, -(g * n₀ / ħ * y 0) = Φ y := fun y => by
    simp [hΦ]
  have hψ : perturbedCondensate ħ g n₀ u
      = fun y => ((√n₀ : ℂ) + u y) * Complex.exp ((Φ y : ℂ) * Complex.I) := by
    funext y
    rw [perturbedCondensate, hΦx]
  have du : Differentiable ℝ u := hu.differentiable two_ne_zero
  have dA : Differentiable ℝ fun y => (√n₀ : ℂ) + u y := du.const_add _
  have dpu : ∀ i, Differentiable ℝ (partialDeriv i u) := fun i =>
    (contDiff_partialDeriv (n := 1) hu).differentiable one_ne_zero
  have hA : ∀ i y, partialDeriv i (fun z => (√n₀ : ℂ) + u z) y = partialDeriv i u y := by
    intro i y
    rw [partialDeriv_add (differentiableAt_const _) (du y), partialDeriv_const, zero_add]
  have h1 : ∀ i, partialDeriv i (perturbedCondensate ħ g n₀ u) = fun y =>
      (partialDeriv i u y + Complex.I * (Φ (Pi.single i 1) : ℂ) * ((√n₀ : ℂ) + u y))
        * Complex.exp ((Φ y : ℂ) * Complex.I) := by
    intro i
    funext y
    rw [hψ, partialDeriv_mul_exp_I (dA y) Φ.differentiableAt, hA, partialDeriv_clm]
  have hΦs : ∀ i : Fin d, Φ (Pi.single i.succ 1) = 0 := fun i => by
    simp [hΦ]
  have hΦ0 : Φ (Pi.single 0 1) = -(g * n₀ / ħ) := by simp [hΦ]
  have hlap : spatialLaplacian (perturbedCondensate ħ g n₀ u) x
      = spatialLaplacian u x * Complex.exp ((Φ x : ℂ) * Complex.I) := by
    rw [spatialLaplacian, spatialLaplacian, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : partialDeriv i.succ (perturbedCondensate ħ g n₀ u)
        = fun y => partialDeriv i.succ u y * Complex.exp ((Φ y : ℂ) * Complex.I) := by
      rw [h1]
      simp only [hΦs, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    rw [e, partialDeriv_mul_exp_I (dpu _ x) Φ.differentiableAt, partialDeriv_clm, hΦs]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  have hnorm : ‖perturbedCondensate ħ g n₀ u x‖ ^ 2 = ‖(√n₀ : ℂ) + u x‖ ^ 2 := by
    rw [hψ]
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hs : (√n₀ : ℂ) ^ 2 = n₀ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hn]
  have hsq : ((‖(√n₀ : ℂ) + u x‖ ^ 2 : ℝ) : ℂ)
      = ((√n₀ : ℂ) + u x) * ((√n₀ : ℂ) + conj (u x)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_add, Complex.conj_ofReal]
  have husq : ((‖u x‖ ^ 2 : ℝ) : ℂ) = u x * conj (u x) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  rw [gpResidual, bogoliubovResidual, h1 0, hlap, Complex.ofReal_mul g (‖_‖ ^ 2), hnorm, hsq,
    husq, hΦx x, show perturbedCondensate ħ g n₀ u x
      = ((√n₀ : ℂ) + u x) * Complex.exp ((Φ x : ℂ) * Complex.I) from congrFun hψ x]
  simp only [hΦ0]
  set e := Complex.exp ((Φ x : ℂ) * Complex.I)
  have hI : Complex.I ^ 2 * ħ * ((-(g * n₀ / ħ) : ℝ) : ℂ) = g * n₀ := by
    rw [Complex.I_sq]
    push_cast
    field_simp
  push_cast at hI ⊢
  linear_combination ((√n₀ : ℂ) + u x) * e * hI - e * g * ((√n₀ : ℂ) + conj (u x) + 2 * u x) * hs

/-- **The uniform condensate solves the equation** of Gross and Pitaevskii. -/
theorem solvesGrossPitaevskii_uniformCondensate (hħ : 0 < ħ) (hm : 0 < m) (hn : 0 ≤ n₀) :
    SolvesGrossPitaevskii (d := d) ħ m g 0 (uniformCondensate ħ g n₀) := by
  have hcd : ContDiff ℝ 2 (uniformCondensate (d := d) ħ g n₀) := by
    have h : ContDiff ℝ 2 fun y : Fin (d + 1) → ℝ => -(g * n₀ / ħ * y 0) :=
      (contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).contDiff).neg
    have e : uniformCondensate (d := d) ħ g n₀ = fun y : Fin (d + 1) → ℝ =>
        (√n₀ : ℂ) * Complex.exp ((-(g * n₀ / ħ * y 0) : ℝ) * Complex.I) := funext fun y => by
      rw [uniformCondensate, perturbedCondensate, Pi.zero_apply, add_zero]
    have hc : ContDiff ℝ 2 fun y : Fin (d + 1) → ℝ => ((-(g * n₀ / ħ * y 0) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp h
    rw [e]
    exact contDiff_const.mul (hc.mul contDiff_const).cexp
  refine ⟨hħ, hm, hcd, fun x => ?_⟩
  have h := gpResidual_perturbation (d := d) (m := m) (g := g) hħ.ne' hn (u := 0)
    contDiff_const x
  have h0 : bogoliubovResidual ħ m g n₀ (0 : (Fin (d + 1) → ℝ) → ℂ) x = 0 := by
    have hp : ∀ i : Fin (d + 1), partialDeriv i (0 : (Fin (d + 1) → ℝ) → ℂ) = 0 := fun i =>
      funext fun y => partialDeriv_const i 0 y
    simp only [bogoliubovResidual, spatialLaplacian, hp]
    simp
  rw [h0] at h
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Complex.ofReal_zero, mul_zero, add_zero, sub_zero] at h
  rw [gpResidual] at h
  rw [uniformCondensate, Pi.zero_apply]
  push_cast at h ⊢
  linear_combination h

/-! ### Plane waves -/

/-- The plane wave `A e^{i(k·x - ωt)} + B̄ e^{-i(k·x - ωt)}`. -/
noncomputable def planeWave (A B : ℂ) (k : Fin d → ℝ) (ω : ℝ) (x : Fin (d + 1) → ℝ) : ℂ :=
  A * Complex.exp ((∑ i, k i * x i.succ - ω * x 0 : ℝ) * Complex.I)
    + conj B * Complex.exp ((-(∑ i, k i * x i.succ - ω * x 0) : ℝ) * Complex.I)

/-- The energy `ε = ħ²k²/(2m)` of a free particle with the wave vector `k`. -/
noncomputable def waveEnergy (ħ m : ℝ) (k : Fin d → ℝ) : ℝ := ħ ^ 2 * (∑ i, k i ^ 2) / (2 * m)

/-- The residual of the linear equation for a plane wave. -/
theorem bogoliubovResidual_planeWave (A B : ℂ) (k : Fin d → ℝ) (ω : ℝ) (x : Fin (d + 1) → ℝ) :
    bogoliubovResidual ħ m g n₀ (planeWave A B k ω) x
      = -(((waveEnergy ħ m k + g * n₀ - ħ * ω : ℝ) * A + (g * n₀ : ℝ) * B)
            * Complex.exp ((∑ i, k i * x i.succ - ω * x 0 : ℝ) * Complex.I)
          + conj ((g * n₀ : ℝ) * A + (waveEnergy ħ m k + g * n₀ + ħ * ω : ℝ) * B)
            * Complex.exp ((-(∑ i, k i * x i.succ - ω * x 0) : ℝ) * Complex.I)) := by
  set Φ : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
    (∑ i, k i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i.succ)
      - ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0 with hΦ
  have hΦx : ∀ y : Fin (d + 1) → ℝ, ∑ i, k i * y i.succ - ω * y 0 = Φ y := fun y => by
    simp [hΦ, _root_.sum_apply]
  have hΦs : ∀ i : Fin d, Φ (Pi.single i.succ 1) = k i := fun i => by
    simp [hΦ, _root_.sum_apply, Pi.single_apply, eq_comm (a := (0 : Fin (d + 1))),
      Fin.succ_ne_zero]
  have hΦ0 : Φ (Pi.single 0 1) = -ω := by
    simp [hΦ, _root_.sum_apply]
  -- derivatives of a sum of two waves
  have hD : ∀ (a b : ℂ) (i : Fin (d + 1)),
      partialDeriv i (fun y => a * Complex.exp ((Φ y : ℂ) * Complex.I)
          + b * Complex.exp (((-Φ) y : ℂ) * Complex.I))
        = fun y => (Complex.I * (Φ (Pi.single i 1) : ℂ) * a) * Complex.exp ((Φ y : ℂ) * Complex.I)
          + (-(Complex.I * (Φ (Pi.single i 1) : ℂ)) * b)
            * Complex.exp (((-Φ) y : ℂ) * Complex.I) := by
    intro a b i
    funext y
    have dw : ∀ (c : ℂ) (L : (Fin (d + 1) → ℝ) →L[ℝ] ℝ),
        DifferentiableAt ℝ (fun z => c * Complex.exp ((L z : ℂ) * Complex.I)) y := fun c L =>
      (((Complex.ofRealCLM.differentiableAt.comp y L.differentiableAt).mul_const
        Complex.I).cexp).const_mul c
    have hw : ∀ (c : ℂ) (L : (Fin (d + 1) → ℝ) →L[ℝ] ℝ),
        partialDeriv i (fun z => c * Complex.exp ((L z : ℂ) * Complex.I)) y
          = Complex.I * (L (Pi.single i 1) : ℂ) * c * Complex.exp ((L y : ℂ) * Complex.I) := by
      intro c L
      rw [partialDeriv_mul_exp_I (differentiableAt_const _) L.differentiableAt,
        partialDeriv_const, partialDeriv_clm, zero_add]
    rw [partialDeriv_add (dw a Φ) (dw b (-Φ)), hw, hw, _root_.neg_apply (f := Φ),
      Complex.ofReal_neg, mul_neg]
  have hu : planeWave A B k ω = fun y => A * Complex.exp ((Φ y : ℂ) * Complex.I)
      + conj B * Complex.exp (((-Φ) y : ℂ) * Complex.I) := by
    funext y
    rw [planeWave, hΦx]
    rfl
  have hlap : spatialLaplacian (planeWave A B k ω) x
      = -((∑ i, k i ^ 2 : ℝ) : ℂ) * (A * Complex.exp ((Φ x : ℂ) * Complex.I)
        + conj B * Complex.exp (((-Φ) x : ℂ) * Complex.I)) := by
    rw [spatialLaplacian, Complex.ofReal_sum, neg_mul, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu, hD, hD]
    simp only [hΦs, Complex.ofReal_pow]
    linear_combination (k i : ℂ) ^ 2 * (A * Complex.exp ((Φ x : ℂ) * Complex.I)
      + conj B * Complex.exp (((-Φ) x : ℂ) * Complex.I)) * Complex.I_sq
  have hc : conj (planeWave A B k ω x) = conj A * Complex.exp (((-Φ) x : ℂ) * Complex.I)
      + B * Complex.exp ((Φ x : ℂ) * Complex.I) := by
    rw [hu]
    simp only [map_add, map_mul, Complex.conj_conj, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I, _root_.neg_apply, Complex.ofReal_neg, map_neg, mul_neg, neg_mul, neg_neg]
  have ht : partialDeriv 0 (planeWave A B k ω) x
      = -(Complex.I * ω) * (A * Complex.exp ((Φ x : ℂ) * Complex.I)
        - conj B * Complex.exp (((-Φ) x : ℂ) * Complex.I)) := by
    rw [hu, hD, hΦ0]
    push_cast
    ring
  have hε : (ħ ^ 2 / (2 * m)) * (∑ i, k i ^ 2) = waveEnergy ħ m k := by
    rw [waveEnergy]
    ring
  rw [bogoliubovResidual, ht, hlap, hc, hΦx x, show (-Φ x : ℝ) = (-Φ) x from rfl,
    congrFun hu x]
  set e := Complex.exp ((Φ x : ℂ) * Complex.I)
  set e' := Complex.exp (((-Φ) x : ℂ) * Complex.I)
  have hε' : (((ħ ^ 2 / (2 * m) : ℝ)) : ℂ) * ((∑ i, k i ^ 2 : ℝ) : ℂ) = (waveEnergy ħ m k : ℂ) := by
    rw [← Complex.ofReal_mul, hε]
  simp only [map_add, map_mul, Complex.conj_ofReal]
  push_cast at hε' ⊢
  linear_combination -(A * e + conj B * e') * hε'
    - (ħ : ℂ) * ω * (A * e - conj B * e') * Complex.I_sq

theorem contDiff_planeWave (A B : ℂ) (k : Fin d → ℝ) (ω : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (planeWave A B k ω) := by
  have h : ContDiff ℝ n fun x : Fin (d + 1) → ℝ => ∑ i, k i * x i.succ - ω * x 0 :=
    (ContDiff.sum fun i _ => contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i.succ).contDiff).sub
      (contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).contDiff)
  have h1 : ContDiff ℝ n fun x : Fin (d + 1) → ℝ =>
      ((∑ i, k i * x i.succ - ω * x 0 : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp h
  have h2 : ContDiff ℝ n fun x : Fin (d + 1) → ℝ =>
      ((-(∑ i, k i * x i.succ - ω * x 0) : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp h.neg
  exact (contDiff_const.mul (h1.mul contDiff_const).cexp).add
    (contDiff_const.mul (h2.mul contDiff_const).cexp)

/-- A plane wave with `ω ≠ 0` solves the linear equation exactly if its amplitudes obey two linear
equations. -/
theorem solvesBogoliubov_planeWave_iff {A B : ℂ} {k : Fin d → ℝ} {ω : ℝ} (hω : ω ≠ 0) :
    SolvesBogoliubov ħ m g n₀ (planeWave A B k ω)
      ↔ (waveEnergy ħ m k + g * n₀ - ħ * ω : ℝ) * A + (g * n₀ : ℝ) * B = 0
        ∧ (g * n₀ : ℝ) * A + (waveEnergy ħ m k + g * n₀ + ħ * ω : ℝ) * B = 0 := by
  set P : ℂ := (waveEnergy ħ m k + g * n₀ - ħ * ω : ℝ) * A + (g * n₀ : ℝ) * B with hP
  set Q : ℂ := (g * n₀ : ℝ) * A + (waveEnergy ħ m k + g * n₀ + ħ * ω : ℝ) * B with hQ
  constructor
  · intro h
    have key : ∀ t : ℝ, P * Complex.exp ((-(ω * t) : ℝ) * Complex.I)
        + conj Q * Complex.exp ((ω * t : ℝ) * Complex.I) = 0 := by
      intro t
      have h1 := h.eq (Fin.cons t 0)
      rw [bogoliubovResidual_planeWave, ← hP, ← hQ, neg_eq_zero] at h1
      simpa using h1
    have h0 := key 0
    have h1 := key (π / (2 * ω))
    have e : ω * (π / (2 * ω)) = π / 2 := by field_simp
    have e1 : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
      push_cast
      exact Complex.exp_pi_div_two_mul_I
    have e2 : Complex.exp ((-(π / 2) : ℝ) * Complex.I) = -Complex.I := by
      rw [show ((-(π / 2) : ℝ) : ℂ) = -(π : ℂ) / 2 by push_cast; ring]
      exact Complex.exp_neg_pi_div_two_mul_I
    rw [e, e1, e2] at h1
    simp only [mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      at h0
    have h2 : conj Q = P := by
      have h3 : (conj Q - P) * Complex.I = 0 := by linear_combination h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right Complex.I_ne_zero)
    have hP0 : P = 0 := by
      rw [h2, ← two_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left two_ne_zero
    refine ⟨hP0, ?_⟩
    rw [← Complex.conj_conj Q, h2, hP0, map_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨contDiff_planeWave A B k ω, fun x => ?_⟩
    rw [bogoliubovResidual_planeWave, ← hP, ← hQ, h1, h2]
    simp

/-- The two equations for the amplitudes have a nonzero solution exactly if
`(ħω)² = ε (ε + 2G)`. -/
theorem exists_amplitudes_iff (ε G E : ℝ) :
    (∃ A B : ℂ, (A, B) ≠ 0 ∧ (ε + G - E : ℝ) * A + (G : ℂ) * B = 0
        ∧ (G : ℂ) * A + (ε + G + E : ℝ) * B = 0)
      ↔ E ^ 2 = ε * (ε + 2 * G) := by
  constructor
  · rintro ⟨A, B, h0, h1, h2⟩
    set D : ℂ := ((ε * (ε + 2 * G) - E ^ 2 : ℝ) : ℂ) with hD
    have hA : D * A = 0 := by
      rw [hD]
      push_cast at h1 h2 ⊢
      linear_combination ((ε : ℂ) + G + E) * h1 - (G : ℂ) * h2
    have hB : D * B = 0 := by
      rw [hD]
      push_cast at h1 h2 ⊢
      linear_combination ((ε : ℂ) + G - E) * h2 - (G : ℂ) * h1
    have hD0 : D = 0 := by
      by_contra h
      exact h0 (Prod.ext ((mul_eq_zero.1 hA).resolve_left h) ((mul_eq_zero.1 hB).resolve_left h))
    rw [hD, Complex.ofReal_eq_zero, sub_eq_zero] at hD0
    exact hD0.symm
  · intro h
    by_cases hG : G = 0
    · subst hG
      rw [mul_zero, add_zero, ← sq] at h
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
      · exact ⟨1, 0, by simp, by simp [h], by simp⟩
      · exact ⟨0, 1, by simp, by simp, by simp [h]⟩
    · refine ⟨G, -(ε + G - E : ℝ), ?_, by push_cast; ring, ?_⟩
      · intro h0
        exact hG (Complex.ofReal_eq_zero.1 (congrArg Prod.fst h0))
      · have h' : (E : ℂ) ^ 2 = ε * (ε + 2 * G) := by exact_mod_cast h
        push_cast
        linear_combination h'

/-- **Bogoliubov's spectrum** from the classical field: a plane wave with `ω ≠ 0` and nonzero
amplitudes solves the linear equation exactly if `(ħω)² = ε (ε + 2 g n₀)`. -/
theorem exists_solvesBogoliubov_planeWave_iff {k : Fin d → ℝ} {ω : ℝ} (hω : ω ≠ 0) :
    (∃ A B : ℂ, (A, B) ≠ 0 ∧ SolvesBogoliubov ħ m g n₀ (planeWave A B k ω))
      ↔ (ħ * ω) ^ 2 = waveEnergy ħ m k * (waveEnergy ħ m k + 2 * (g * n₀)) := by
  simp only [solvesBogoliubov_planeWave_iff hω]
  exact exists_amplitudes_iff _ _ _

/-- For a repulsion the dispersion relation is `ħ|ω| = E(ħ|k|)` with Bogoliubov's energy `E`. -/
theorem exists_solvesBogoliubov_planeWave_iff_bogoliubovEnergy (hħ : 0 < ħ) (hm : 0 < m)
    (hG : 0 ≤ g * n₀) {k : Fin d → ℝ} {ω : ℝ} (hω : ω ≠ 0) :
    (∃ A B : ℂ, (A, B) ≠ 0 ∧ SolvesBogoliubov ħ m g n₀ (planeWave A B k ω))
      ↔ ħ * |ω| = bogoliubovEnergy m (g * n₀) (ħ * √(∑ i, k i ^ 2)) := by
  have hk : 0 ≤ ∑ i, k i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hε : freeParticleEnergy m (ħ * √(∑ i, k i ^ 2)) = waveEnergy ħ m k := by
    rw [freeParticleEnergy, waveEnergy, mul_pow, Real.sq_sqrt hk]
  have hε0 : 0 ≤ waveEnergy ħ m k := by
    rw [waveEnergy]
    positivity
  have h0 : 0 ≤ waveEnergy ħ m k * (waveEnergy ħ m k + 2 * (g * n₀)) := by
    have : 0 ≤ waveEnergy ħ m k + 2 * (g * n₀) := by positivity
    positivity
  have h1 : (ħ * ω) ^ 2 = (ħ * |ω|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  rw [exists_solvesBogoliubov_planeWave_iff hω, bogoliubovEnergy, excitationEnergy, hε, h1]
  constructor
  · intro h
    rw [← h, Real.sqrt_sq (by positivity)]
  · intro h
    rw [h, Real.sq_sqrt h0]

/-! ### The instability of an attracting condensate -/

/-- **With an attraction the uniform condensate is unstable**: if `ε + 2 g n₀ < 0` for a wave vector
`k` with `ε > 0`, the linear equation has a solution that grows exponentially in time. -/
theorem exists_growing_solvesBogoliubov (hħ : 0 < ħ) {k : Fin d → ℝ}
    (hε : 0 < waveEnergy ħ m k) (hG : waveEnergy ħ m k + 2 * (g * n₀) < 0) :
    ∃ (u : (Fin (d + 1) → ℝ) → ℂ) (γ : ℝ), 0 < γ ∧ SolvesBogoliubov ħ m g n₀ u ∧ u 0 ≠ 0
      ∧ ∀ t, ‖u (Fin.cons t 0)‖ = Real.exp (γ * t) * ‖u 0‖ := by
  set ε := waveEnergy ħ m k with hεd
  set γ := √(-(ε * (ε + 2 * (g * n₀)))) / ħ with hγ
  have hrad : 0 < -(ε * (ε + 2 * (g * n₀))) := by
    have := mul_neg_of_pos_of_neg hε hG
    linarith
  have hγ0 : 0 < γ := div_pos (Real.sqrt_pos.2 hrad) hħ
  have hγ2 : (ħ * γ) ^ 2 = -(ε * (ε + 2 * (g * n₀))) := by
    rw [hγ, mul_div_cancel₀ _ hħ.ne', Real.sq_sqrt hrad.le]
  set c : ℂ := (ε : ℂ) + Complex.I * (ħ * γ : ℝ) with hc
  set X : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ i, k i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i.succ with hX
  set T : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
    γ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0 with hT
  set f : (Fin (d + 1) → ℝ) → ℝ := fun x => Real.exp (T x) * Real.cos (X x) with hf
  set u : (Fin (d + 1) → ℝ) → ℂ := fun x => c * (f x : ℂ) with hu
  have hfc : ContDiff ℝ 2 f := T.contDiff.exp.mul X.contDiff.cos
  have huc : ContDiff ℝ 2 u := contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hfc)
  have hXs : ∀ i : Fin d, X (Pi.single i.succ 1) = k i := fun i => by
    simp [hX, _root_.sum_apply, Pi.single_apply]
  have hX0 : X (Pi.single 0 1) = 0 := by
    simp [hX, _root_.sum_apply]
  have hTs : ∀ i : Fin d, T (Pi.single i.succ 1) = 0 := fun i => by
    simp [hT]
  have hT0 : T (Pi.single 0 1) = γ := by simp [hT]
  -- derivatives of `exp(T) (a cos X + b sin X)`
  have hD : ∀ (a b : ℝ) (i : Fin (d + 1)),
      partialDeriv i (fun x => Real.exp (T x) * (a * Real.cos (X x) + b * Real.sin (X x)))
        = fun x => Real.exp (T x)
          * ((a * T (Pi.single i 1) + b * X (Pi.single i 1)) * Real.cos (X x)
            + (b * T (Pi.single i 1) - a * X (Pi.single i 1)) * Real.sin (X x)) := by
    intro a b i
    funext x
    have h := (T.hasFDerivAt (x := x)).exp.mul
      (((X.hasFDerivAt (x := x)).cos.const_mul a).add ((X.hasFDerivAt (x := x)).sin.const_mul b))
    rw [partialDeriv, show (fun x => Real.exp (T x) * (a * Real.cos (X x) + b * Real.sin (X x)))
      = (fun x => Real.exp (T x)) * ((fun x => a * Real.cos (X x)) + fun x => b * Real.sin (X x))
      from rfl, h.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  have hf' : f = fun x => Real.exp (T x) * (1 * Real.cos (X x) + 0 * Real.sin (X x)) := by
    funext x
    simp [hf]
  have hpu : ∀ (i : Fin (d + 1)) (h : (Fin (d + 1) → ℝ) → ℝ), Differentiable ℝ h →
      partialDeriv i (fun x => c * (h x : ℂ))
        = fun x => c * ((partialDeriv i h x : ℝ) : ℂ) := by
    intro i h dh
    funext x
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x (dh x).hasFDerivAt).const_mul c
    rw [partialDeriv, show (fun x => c * (h x : ℂ)) = fun x => c * (Complex.ofRealCLM ∘ h) x
      from rfl, h1.fderiv]
    rfl
  have dD : ∀ a b : ℝ, Differentiable ℝ
      fun x => Real.exp (T x) * (a * Real.cos (X x) + b * Real.sin (X x)) := fun a b =>
    T.differentiable.exp.mul
      ((X.differentiable.cos.const_mul a).add (X.differentiable.sin.const_mul b))
  have h0u : ∀ x, partialDeriv 0 u x = c * ((γ * f x : ℝ) : ℂ) := by
    intro x
    have h : partialDeriv 0 f x = γ * f x := by
      rw [hf', hD]
      simp only [hT0, hX0]
      ring
    rw [hu, hpu 0 f (hfc.differentiable two_ne_zero)]
    simp only [h]
  have hlap : ∀ x, spatialLaplacian u x = c * ((-(∑ i, k i ^ 2) * f x : ℝ) : ℂ) := by
    intro x
    have h : ∀ i : Fin d, partialDeriv i.succ (partialDeriv i.succ u) x
        = c * ((-(k i ^ 2) * f x : ℝ) : ℂ) := by
      intro i
      have h1 : partialDeriv i.succ u = fun y =>
          c * ((Real.exp (T y) * (0 * Real.cos (X y) + (-(k i)) * Real.sin (X y)) : ℝ) : ℂ) := by
        rw [hu, hpu _ f (hfc.differentiable two_ne_zero), hf', hD]
        funext y
        simp only [hTs, hXs]
        ring_nf
      rw [h1, hpu _ _ (dD _ _), hD]
      simp only [hTs, hXs, hf]
      push_cast
      ring
    simp only [spatialLaplacian, h, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.sum_mul,
      Finset.sum_neg_distrib]
  have h00 : u 0 = c := by simp [hu, hf]
  have hc0 : c ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hc] at this
    linarith
  refine ⟨u, γ, hγ0, ⟨huc, fun x => ?_⟩, h00 ▸ hc0, fun t => ?_⟩
  · have hεk : ħ ^ 2 / (2 * m) * (∑ i, k i ^ 2) = ε := by
      rw [hεd, waveEnergy]
      ring
    have hεk' : ((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * ((∑ i, k i ^ 2 : ℝ) : ℂ) = ε := by
      rw [← Complex.ofReal_mul, hεk]
    have hγ2' : ((ħ : ℂ) * γ) ^ 2 = -(ε * (ε + 2 * (g * n₀))) := by exact_mod_cast hγ2
    have hcc : conj c = (ε : ℂ) - Complex.I * (ħ * γ : ℝ) := by
      rw [hc, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hux : u x = c * (f x : ℂ) := rfl
    rw [bogoliubovResidual, h0u, hlap, hux, map_mul, Complex.conj_ofReal, hcc, hc]
    rw [Complex.ofReal_mul (-(∑ i, k i ^ 2)), Complex.ofReal_neg, Complex.ofReal_mul γ,
      Complex.ofReal_mul ħ γ, Complex.ofReal_mul g n₀]
    linear_combination (-((ε : ℂ) + Complex.I * (ħ * γ)) * (f x : ℂ)) * hεk'
      + (f x : ℂ) * (ħ : ℂ) ^ 2 * γ ^ 2 * Complex.I_sq - (f x : ℂ) * hγ2'
  · have h1 : X (Fin.cons t 0) = 0 := by simp [hX, _root_.sum_apply]
    have h2 : T (Fin.cons t 0) = γ * t := by simp [hT]
    have h3 : u (Fin.cons t 0) = c * (Real.exp (γ * t) : ℂ) := by
      simp only [hu, hf, h1, h2, Real.cos_zero, mul_one]
    rw [h3, h00, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]

end PhysicsMath.CondensedMatter.BoseCondensate
