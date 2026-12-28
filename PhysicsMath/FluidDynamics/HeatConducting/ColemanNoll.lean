module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.ContinuumMechanics.Foundations.IsotropicResponse
public import PhysicsMath.FluidDynamics.HeatConducting.Processes

/-!
# What the second law implies for a fluid (Coleman and Noll)

The second law is not a restriction on the solutions of the equations of a fluid but on the fluid:
it holds in every process if and only if the constitutive functions satisfy the Gibbs relation and
the viscosities and the thermal conductivity are not negative.

For the "only if" direction the processes `v = G x`, `ρ = ρ₀ exp (-(tr G) t)`,
`T = T₀ exp (a t + g · x)` are used. They solve the continuity equation, and at the origin at `t =
0` the values `T₀, ρ₀ > 0`, `a`, `g` and `G` are arbitrary. The body force and the heat supply that
they need are supplied: that `b` and `r` can be chosen freely is an essential physical assumption of
this argument.

## Physical assumptions
- Those of `Postulates.lean`, and the second law in every process.

## Main definitions
- `Fluid.freeEnergy`: `ψ = e - T s`
- `Fluid.IsAdmissible`: `s = -∂ψ/∂T`, `p = ρ² ∂ψ/∂ρ`, `mu ≥ 0`, `3 lam + 2 mu ≥ 0`, `k ≥ 0`

## Main results
- `Fluid.satisfiesSecondLaw_iff`: **the Coleman–Noll theorem**
- `Fluid.IsAdmissible.gibbs`: `T ds = de - (p / ρ²) dρ`

## Not covered
- Boundaries, shock waves, radiation as a field, and materials with memory or with other state
  variables.

## References
- B. D. Coleman, W. Noll, *The thermodynamics of elastic materials with heat conduction and
  viscosity*, Arch. Rational Mech. Anal. **13** (1963) 167
- M. E. Gurtin, E. Fried, L. Anand, *The Mechanics and Thermodynamics of Continua*, Ch. 46
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.ContinuumMechanics.Thermodynamics PhysicsMath.FluidDynamics.Viscous
open scoped Matrix

namespace PhysicsMath.FluidDynamics.HeatConducting

namespace Fluid

variable (F : Fluid)

/-- The **free energy** `ψ = e - T s` per mass. -/
def freeEnergy (T ρ : ℝ) : ℝ := F.energy T ρ - T * F.entropy T ρ

/-- What the second law requires of a fluid, at every temperature and density. -/
structure IsAdmissible : Prop where
  /-- The entropy is `s = -∂ψ/∂T`. -/
  entropy_eq : ∀ T ρ : ℝ, 0 < T → 0 < ρ →
    F.entropy T ρ = -deriv (fun τ => F.freeEnergy τ ρ) T
  /-- The pressure is `p = ρ² ∂ψ/∂ρ`. -/
  pressure_eq : ∀ T ρ : ℝ, 0 < T → 0 < ρ →
    F.pressure T ρ = ρ ^ 2 * deriv (F.freeEnergy T) ρ
  /-- The shear viscosity is not negative. -/
  mu_nonneg : ∀ T ρ : ℝ, 0 < T → 0 < ρ → 0 ≤ F.mu T ρ
  /-- The bulk viscosity is not negative. -/
  bulk_nonneg : ∀ T ρ : ℝ, 0 < T → 0 < ρ → 0 ≤ 3 * F.lam T ρ + 2 * F.mu T ρ
  /-- The thermal conductivity is not negative: heat flows from hot to cold. -/
  conductivity_nonneg : ∀ T ρ : ℝ, 0 < T → 0 < ρ → 0 ≤ F.conductivity T ρ

variable {F}

/-- The partial derivatives of the free energy. -/
theorem deriv_freeEnergy (hF : F.IsSmooth) {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) :
    deriv (fun τ => F.freeEnergy τ ρ) T
        = deriv (fun τ => F.energy τ ρ) T - F.entropy T ρ
          - T * deriv (fun τ => F.entropy τ ρ) T
      ∧ deriv (F.freeEnergy T) ρ = deriv (F.energy T) ρ - T * deriv (F.entropy T) ρ := by
  have hd : ∀ f : ℝ → ℝ → ℝ, ContDiffOn ℝ 1 (Function.uncurry f) states →
      DifferentiableAt ℝ (fun τ => f τ ρ) T ∧ DifferentiableAt ℝ (f T) ρ := by
    intro f hf
    have h : DifferentiableAt ℝ (Function.uncurry f) (T, ρ) :=
      (hf.contDiffAt (isOpen_states.mem_nhds (Set.mk_mem_prod hT hρ))).differentiableAt one_ne_zero
    exact ⟨h.comp (f := fun τ => (τ, ρ)) T (differentiableAt_id.prodMk (differentiableAt_const ρ)),
      h.comp (f := fun τ => (T, τ)) ρ ((differentiableAt_const T).prodMk differentiableAt_id)⟩
  have he := hd _ hF.energy
  have hs := hd _ hF.entropy
  constructor
  · have h := (he.1.hasDerivAt.sub ((hasDerivAt_id T).mul hs.1.hasDerivAt)).deriv
    refine h.trans ?_
    simp only [id]
    ring
  · exact (he.2.hasDerivAt.sub (hs.2.hasDerivAt.const_mul T)).deriv

/-- **Gibbs relation** `T ds = de - (p / ρ²) dρ`, in components: `T ∂s/∂T = ∂e/∂T` and
`T ∂s/∂ρ = ∂e/∂ρ - p / ρ²`. It is the same as `s = -∂ψ/∂T` and `p = ρ² ∂ψ/∂ρ`. -/
theorem gibbs_iff (hF : F.IsSmooth) {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) :
    (F.entropy T ρ = -deriv (fun τ => F.freeEnergy τ ρ) T
        ∧ F.pressure T ρ = ρ ^ 2 * deriv (F.freeEnergy T) ρ)
      ↔ T * deriv (fun τ => F.entropy τ ρ) T = deriv (fun τ => F.energy τ ρ) T
        ∧ T * deriv (F.entropy T) ρ = deriv (F.energy T) ρ - F.pressure T ρ / ρ ^ 2 := by
  obtain ⟨h1, h2⟩ := deriv_freeEnergy hF hT hρ
  rw [h1, h2]
  refine and_congr ⟨fun h => by linarith, fun h => by linarith⟩ ?_
  have hρ2 : ρ ^ 2 ≠ 0 := (pow_pos hρ 2).ne'
  constructor
  · intro h
    rw [h]
    field_simp
    ring
  · intro h
    rw [h]
    field_simp
    ring

/-- An admissible fluid satisfies the Gibbs relation `T ds = de - (p / ρ²) dρ`. -/
theorem IsAdmissible.gibbs (hF : F.IsSmooth) (h : F.IsAdmissible) {T ρ : ℝ} (hT : 0 < T)
    (hρ : 0 < ρ) :
    T * deriv (fun τ => F.entropy τ ρ) T = deriv (fun τ => F.energy τ ρ) T
      ∧ T * deriv (F.entropy T) ρ = deriv (F.energy T) ρ - F.pressure T ρ / ρ ^ 2 :=
  (gibbs_iff hF hT hρ).1 ⟨h.entropy_eq T ρ hT hρ, h.pressure_eq T ρ hT hρ⟩

/-- In a process of an admissible fluid, `T` times the entropy production is
`D + k |∇T|² / T`. -/
theorem IsAdmissible.temperature_mul_entropyProduction (hF : F.IsSmooth) (h : F.IsAdmissible)
    {ρ T r : ScalarField} {v b : VectorField} (hp : F.IsProcess ρ v T b r) (x : Event) :
    T x * entropyProduction ρ (F.entropyField ρ T) v (F.heatFlux ρ T) T r x
      = dissipation (F.lam (T x) (ρ x)) (F.mu (T x) (ρ x)) (gradient v x)
        + F.conductivity (T x) (ρ x) * (∑ j, spatialGradient T x j ^ 2) / T x := by
  have hT := hp.temperature_pos x
  have hρ := hp.density_pos x
  obtain ⟨g1, g2⟩ := h.gibbs hF hT hρ
  have hρ0 := hρ.ne'
  have h1 : T x * deriv (fun τ => F.entropy τ (ρ x)) (T x)
      - deriv (fun τ => F.energy τ (ρ x)) (T x) = 0 := by rw [g1, sub_self]
  have h2 : ρ x ^ 2 * (deriv (F.energy (T x)) (ρ x) - T x * deriv (F.entropy (T x)) (ρ x))
      - F.pressure (T x) (ρ x) = 0 := by
    rw [g2]
    field_simp
    ring
  rw [hp.entropyProduction_eq hF, h1, h2]
  ring

/-! ### The processes of the "only if" direction -/

/-- The density `ρ₀ exp (-θ t)` of a uniform expansion with the rate `θ`. -/
noncomputable def testDensity (ρ₀ θ : ℝ) : ScalarField := fun x => ρ₀ * Real.exp (-θ * x 0)

/-- The temperature `T₀ exp (a t + g · x)`. -/
noncomputable def testTemperature (T₀ a : ℝ) (g : Fin 3 → ℝ) : ScalarField := fun x =>
  T₀ * Real.exp (a * x 0 + ∑ j, g j * x j.succ)

theorem contDiff_testDensity (ρ₀ θ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (testDensity ρ₀ θ) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_pi.1 (contDiff_id (E := Event)) 0)).exp

theorem contDiff_testTemperature (T₀ a : ℝ) (g : Fin 3 → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (testTemperature T₀ a g) :=
  contDiff_const.mul ((contDiff_const.mul (contDiff_pi.1 (contDiff_id (E := Event)) 0)).add
    (ContDiff.sum fun j _ =>
      contDiff_const.mul (contDiff_pi.1 (contDiff_id (E := Event)) j.succ))).exp

theorem partialDeriv_testDensity (ρ₀ θ : ℝ) (x : Event) (κ : Fin 4) :
    partialDeriv κ (testDensity ρ₀ θ) x
      = -θ * testDensity ρ₀ θ x * (Pi.single κ 1 : Event) 0 := by
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x).const_mul (-θ)).exp).const_mul ρ₀
  unfold partialDeriv testDensity
  erw [h.fderiv]
  simp
  ring

theorem partialDeriv_testTemperature (T₀ a : ℝ) (g : Fin 3 → ℝ) (x : Event) (κ : Fin 4) :
    partialDeriv κ (testTemperature T₀ a g) x
      = testTemperature T₀ a g x
        * (a * (Pi.single κ 1 : Event) 0 + ∑ j, g j * (Pi.single κ 1 : Event) j.succ) := by
  have h := ((((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x).const_mul a).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      (hasFDerivAt_apply (𝕜 := ℝ) (Fin.succ (j : Fin 3)) x).const_mul (g j))).exp).const_mul T₀
  unfold partialDeriv testTemperature
  erw [h.fderiv]
  simp [Fin.sum_univ_three]
  ring

theorem solvesContinuity_test (ρ₀ : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    SolvesContinuity (testDensity ρ₀ G.trace) (linearField G) := by
  refine ⟨contDiff_testDensity _ _, contDiff_linearField G, fun x => ?_⟩
  have dρ : DifferentiableAt ℝ (testDensity ρ₀ G.trace) x :=
    (contDiff_testDensity _ _ (n := 1)).differentiable one_ne_zero x
  have dv : ∀ j, DifferentiableAt ℝ (fun y => linearField G y j) x := fun j =>
    (contDiff_pi.1 (contDiff_linearField G (n := 1)) j).differentiable one_ne_zero x
  have hsp : ∀ j : Fin 3, partialDeriv j.succ (testDensity ρ₀ G.trace) x = 0 := fun j => by
    rw [partialDeriv_testDensity, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, mul_zero]
  have htr : ∑ j : Fin 3, partialDeriv j.succ (fun y => linearField G y j) x = G.trace := by
    have h := trace_gradient (linearField G) x
    rw [gradient_linearField] at h
    exact h.symm
  have h : spatialDiv (fun y j => testDensity ρ₀ G.trace y * linearField G y j) x
      = testDensity ρ₀ G.trace x * G.trace := by
    simp only [spatialDiv, partialDeriv_mul dρ (dv _), hsp, zero_mul, zero_add,
      ← Finset.mul_sum, htr]
  rw [h, partialDeriv_testDensity, Pi.single_eq_same]
  ring

/-- The inequality that the second law imposes on the test processes, at the origin. -/
theorem SatisfiesSecondLaw.test_inequality (hF : F.IsSmooth) (h : F.SatisfiesSecondLaw)
    {T₀ ρ₀ : ℝ} (hT : 0 < T₀) (hρ : 0 < ρ₀) (a : ℝ) (g : Fin 3 → ℝ)
    (G : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ ρ₀ * (T₀ * deriv (fun τ => F.entropy τ ρ₀) T₀ - deriv (fun τ => F.energy τ ρ₀) T₀)
          * (T₀ * a)
        + (ρ₀ ^ 2 * (deriv (F.energy T₀) ρ₀ - T₀ * deriv (F.entropy T₀) ρ₀)
            - F.pressure T₀ ρ₀) * G.trace
        + dissipation (F.lam T₀ ρ₀) (F.mu T₀ ρ₀) G
        + F.conductivity T₀ ρ₀ * T₀ * ∑ j, g j ^ 2 := by
  have hρpos : ∀ x, 0 < testDensity ρ₀ G.trace x := fun x => mul_pos hρ (Real.exp_pos _)
  have hTpos : ∀ x, 0 < testTemperature T₀ a g x := fun x => mul_pos hT (Real.exp_pos _)
  have hp := F.isProcess hF (solvesContinuity_test ρ₀ G) (contDiff_linearField G)
    (contDiff_testTemperature T₀ a g) hρpos hTpos
  have hineq := (hp.isSecondLaw_iff hF).1 (h _ _ _ _ _ hp) 0
  have hmul := mul_nonneg (hTpos 0).le hineq
  rw [hp.entropyProduction_eq hF] at hmul
  have hρ0 : testDensity ρ₀ G.trace 0 = ρ₀ := by simp [testDensity]
  have hT0 : testTemperature T₀ a g 0 = T₀ := by simp [testTemperature]
  have hgrad : ∀ j, spatialGradient (testTemperature T₀ a g) 0 j = T₀ * g j := fun j => by
    rw [spatialGradient, partialDeriv_testTemperature, hT0,
      Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm]
    simp [Pi.single_apply]
  have hmat : materialDeriv (linearField G) (testTemperature T₀ a g) 0 = T₀ * a := by
    have hv : ∀ j, linearField G 0 j = 0 := fun j => by simp [linearField]
    simp [materialDeriv, hv, partialDeriv_testTemperature, hT0]
  have hdiv : spatialDiv (linearField G) 0 = G.trace := by
    rw [← trace_gradient, gradient_linearField]
  rw [hρ0, hT0, hmat, hdiv, gradient_linearField] at hmul
  simp only [hgrad] at hmul
  have hk : F.conductivity T₀ ρ₀ * (∑ j, (T₀ * g j) ^ 2) / T₀
      = F.conductivity T₀ ρ₀ * T₀ * ∑ j, g j ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum]
    field_simp
  rwa [hk] at hmul

/-- A polynomial `c x + d x²` that is nowhere negative has no linear part. -/
theorem linear_eq_zero_of_forall_nonneg {c d : ℝ} (h : ∀ x : ℝ, 0 ≤ c * x + d * x ^ 2) :
    c = 0 := by
  have hd := discrim_le_zero (a := d) (b := c) (c := 0) fun x => by
    have := h x
    nlinarith
  simp only [discrim, mul_zero, sub_zero] at hd
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg c))

/-- **The Coleman–Noll theorem.** For a heat-conducting viscous fluid with continuously
differentiable constitutive functions, the second law holds in every process if and only if
`s = -∂ψ/∂T`, `p = ρ² ∂ψ/∂ρ`, `mu ≥ 0`, `3 lam + 2 mu ≥ 0` and `k ≥ 0` at all temperatures and
densities. -/
theorem satisfiesSecondLaw_iff (hF : F.IsSmooth) : F.SatisfiesSecondLaw ↔ F.IsAdmissible := by
  constructor
  · intro h
    have key : ∀ T ρ : ℝ, 0 < T → 0 < ρ →
        (T * deriv (fun τ => F.entropy τ ρ) T = deriv (fun τ => F.energy τ ρ) T
          ∧ T * deriv (F.entropy T) ρ = deriv (F.energy T) ρ - F.pressure T ρ / ρ ^ 2)
        ∧ (0 ≤ F.mu T ρ ∧ 0 ≤ 3 * F.lam T ρ + 2 * F.mu T ρ) ∧ 0 ≤ F.conductivity T ρ := by
      intro T ρ hT hρ
      have ineq := h.test_inequality hF hT hρ
      set α := T * deriv (fun τ => F.entropy τ ρ) T - deriv (fun τ => F.energy τ ρ) T with hα
      set β := ρ ^ 2 * (deriv (F.energy T) ρ - T * deriv (F.entropy T) ρ) - F.pressure T ρ
        with hβ
      have hD0 : dissipation (F.lam T ρ) (F.mu T ρ) 0 = 0 := by simp [dissipation]
      -- only the temperature changes in time: the Gibbs relation for `T`
      have hα0 : α = 0 := by
        have h1 : ρ * α * T = 0 := by
          refine linear_eq_zero_of_forall_nonneg (d := 0) fun a => ?_
          have := ineq a 0 0
          simp [hD0] at this
          linarith
        simpa [hρ.ne', hT.ne'] using h1
      -- uniform temperature that does not change: the velocity gradient
      have hG : ∀ G, 0 ≤ β * G.trace + dissipation (F.lam T ρ) (F.mu T ρ) G := fun G => by
        simpa [hα0] using ineq 0 0 G
      have hsmul : ∀ (c : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ),
          dissipation (F.lam T ρ) (F.mu T ρ) (c • G)
            = c ^ 2 * dissipation (F.lam T ρ) (F.mu T ρ) G := by
        intro c G
        simp only [dissipation_eq, Matrix.trace_smul, Matrix.smul_apply, smul_eq_mul,
          Fin.sum_univ_three]
        ring
      have hβ0 : β = 0 := by
        have h1 : β * 3 = 0 := by
          refine linear_eq_zero_of_forall_nonneg
            (d := dissipation (F.lam T ρ) (F.mu T ρ) 1) fun c => ?_
          have := hG (c • 1)
          rw [hsmul, Matrix.trace_smul, Matrix.trace_one] at this
          simp at this
          linarith
        linarith
      have hD : ∀ G, 0 ≤ dissipation (F.lam T ρ) (F.mu T ρ) G := fun G => by
        simpa [hβ0] using hG G
      -- only the temperature gradient: the conductivity
      have hk : 0 ≤ F.conductivity T ρ := by
        have := ineq 0 ![1, 0, 0] 0
        simp [hD0, Fin.sum_univ_three] at this
        exact nonneg_of_mul_nonneg_left this hT
      refine ⟨⟨?_, ?_⟩, (dissipation_nonneg_iff _ _).1 hD, hk⟩
      · rw [hα] at hα0
        linarith
      · have hρ2 : ρ ^ 2 ≠ 0 := (pow_pos hρ 2).ne'
        rw [hβ] at hβ0
        field_simp
        linear_combination -hβ0
    exact
      { entropy_eq := fun T ρ hT hρ => ((gibbs_iff hF hT hρ).2 (key T ρ hT hρ).1).1
        pressure_eq := fun T ρ hT hρ => ((gibbs_iff hF hT hρ).2 (key T ρ hT hρ).1).2
        mu_nonneg := fun T ρ hT hρ => (key T ρ hT hρ).2.1.1
        bulk_nonneg := fun T ρ hT hρ => (key T ρ hT hρ).2.1.2
        conductivity_nonneg := fun T ρ hT hρ => (key T ρ hT hρ).2.2 }
  · intro h ρ v T b r hp
    refine (hp.isSecondLaw_iff hF).2 fun x => ?_
    have hT := hp.temperature_pos x
    have hρ := hp.density_pos x
    refine nonneg_of_mul_nonneg_right ?_ hT
    rw [h.temperature_mul_entropyProduction hF hp]
    refine add_nonneg ((dissipation_nonneg_iff _ _).2
      ⟨h.mu_nonneg _ _ hT hρ, h.bulk_nonneg _ _ hT hρ⟩ _) (div_nonneg
      (mul_nonneg (h.conductivity_nonneg _ _ hT hρ) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      hT.le)

end Fluid

end PhysicsMath.FluidDynamics.HeatConducting
