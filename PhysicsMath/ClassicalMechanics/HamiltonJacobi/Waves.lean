module

public import PhysicsMath.Mathematics.ComplexPartialDeriv
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.SpacetimeOperators

/-!
# The classical limit of a wave

For `ψ = A e^{iS/ħ}` with a real phase `S` the residual of Schrödinger's equation is

`(iħ∂_t - H)ψ = [-(∂_t S + |∇S|²/2m + V) A + iħ(∂_t A + ∇A·∇S/m + A ΔS/2m)
  + (ħ²/2m) ΔA] e^{iS/ħ}`.

If `S` solves the equation of Hamilton and Jacobi and `A` the transport equation, only the term
of order `ħ²` is left. For an abstract symmetric operator `Mathematics/SchroedingerEstimate.lean`
bounds the distance from an exact solution by the integral of the residual divided by `ħ`, so a
residual of order `ħ²` gives an error of order `ħ`. The plane wave with an amplitude carried along
is an example. Coordinates are `(t, x₁, …, x_d)`.

## Physical assumptions
- Schrödinger's equation `iħ∂_t ψ = -(ħ²/2m)Δψ + Vψ`.
- The potential is an input that describes the system.

## Main definitions
- `semiclassicalWave ħ S A`
- `transport m S A`: `∂_t A + ∇A·∇S/m + A ΔS/2m`

## Main results
- `residual_semiclassicalWave`: the identity
- `residual_of_hamiltonJacobi`: only `(ħ²/2m) ΔA` is left
- `continuity_of_transport`: for real `A` the transport equation is `∂_t A² + ∇·(A²∇S/m) = 0`
- `planeWave_hamiltonJacobi`, `planeWave_transport`: the example of free motion

## Not covered
The application of the abstract estimate to these waves in `L²`, and caustics.

## References
- G. Wentzel, *Eine Verallgemeinerung der Quantenbedingungen für die Zwecke der Wellenmechanik*,
  Z. Phys. **38**, 518 (1926)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §17
-/

@[expose] public section

open PhysicsMath.Mathematics Complex

namespace PhysicsMath.ClassicalMechanics

variable {d : ℕ} {ħ m : ℝ} {V S : (Fin (d + 1) → ℝ) → ℝ} {A : (Fin (d + 1) → ℝ) → ℂ}

/-- The wave `A e^{iS/ħ}`. -/
noncomputable def semiclassicalWave (ħ : ℝ) (S : (Fin (d + 1) → ℝ) → ℝ)
    (A : (Fin (d + 1) → ℝ) → ℂ) (x : Fin (d + 1) → ℝ) : ℂ :=
  A x * exp ((S x / ħ : ℝ) * I)

/-- The left-hand side of the equation of Hamilton and Jacobi, `∂_t S + |∇S|²/2m + V`. -/
noncomputable def phaseResidual (m : ℝ) (V S : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) :
    ℝ :=
  partialDeriv 0 S x + (∑ i : Fin d, partialDeriv i.succ S x ^ 2) / (2 * m) + V x

/-- The left-hand side of the **transport equation**, `∂_t A + ∇A·∇S/m + A ΔS/2m`. -/
noncomputable def transport (m : ℝ) (S : (Fin (d + 1) → ℝ) → ℝ)
    (A : (Fin (d + 1) → ℝ) → ℂ) (x : Fin (d + 1) → ℝ) : ℂ :=
  partialDeriv 0 A x
    + (∑ i : Fin d, partialDeriv i.succ A x * ((partialDeriv i.succ S x : ℝ) : ℂ)) / m
    + A x * ((spatialLaplacian S x : ℝ) : ℂ) / (2 * m)

/-- **The residual of Schrödinger's equation** for `A e^{iS/ħ}`, ordered by powers of `ħ`. -/
theorem residual_semiclassicalWave (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : ContDiff ℝ 2 S)
    (hA : ContDiff ℝ 2 A) (x : Fin (d + 1) → ℝ) :
    I * ħ * partialDeriv 0 (semiclassicalWave ħ S A) x
      - (-(ħ ^ 2 / (2 * m) : ℝ) * spatialLaplacian (semiclassicalWave ħ S A) x
        + V x * semiclassicalWave ħ S A x)
      = (-(phaseResidual m V S x) * A x + I * ħ * transport m S A x
          + (ħ ^ 2 / (2 * m) : ℝ) * spatialLaplacian A x) * exp ((S x / ħ : ℝ) * I) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : (Fin (d + 1) → ℝ) → ℝ, θ = fun y => S y / ħ := ⟨_, rfl⟩
  have hθ2 : ContDiff ℝ 2 θ := hθ ▸ hS.div_const ħ
  have dθ : Differentiable ℝ θ := hθ2.differentiable two_ne_zero
  have dS : Differentiable ℝ S := hS.differentiable two_ne_zero
  have dA : Differentiable ℝ A := hA.differentiable two_ne_zero
  have dpA : ∀ i, Differentiable ℝ (partialDeriv i A) := fun i =>
    (contDiff_partialDeriv (n := 1) hA).differentiable one_ne_zero
  have dpθ : ∀ i, Differentiable ℝ (partialDeriv i θ) := fun i =>
    (contDiff_partialDeriv (n := 1) hθ2).differentiable one_ne_zero
  have dpS : ∀ i, Differentiable ℝ (partialDeriv i S) := fun i =>
    (contDiff_partialDeriv (n := 1) hS).differentiable one_ne_zero
  have pθ : ∀ i y, partialDeriv i θ y = partialDeriv i S y / ħ := fun i y => by
    rw [hθ, partialDeriv_div_const (dS y)]
  have pθθ : ∀ i, partialDeriv i (partialDeriv i θ) x
      = partialDeriv i (partialDeriv i S) x / ħ := fun i => by
    rw [show partialDeriv i θ = fun y => partialDeriv i S y / ħ from funext (pθ i),
      partialDeriv_div_const (dpS i x)]
  have hψ : semiclassicalWave ħ S A = fun y => A y * exp ((θ y : ℂ) * I) := by
    funext y
    rw [semiclassicalWave, hθ]
  have h1 : ∀ i, partialDeriv i (semiclassicalWave ħ S A) = fun y =>
      (partialDeriv i A y + I * ((partialDeriv i θ y : ℝ) : ℂ) * A y) * exp ((θ y : ℂ) * I) :=
    fun i => by
      funext y
      rw [hψ, partialDeriv_mul_exp_I (dA y) (dθ y)]
  have h2 : ∀ i, partialDeriv i (partialDeriv i (semiclassicalWave ħ S A)) x
      = (partialDeriv i (partialDeriv i A) x
          + I * (2 * (partialDeriv i A x * ((partialDeriv i θ x : ℝ) : ℂ))
            + A x * ((partialDeriv i (partialDeriv i θ) x : ℝ) : ℂ))
          - A x * ((partialDeriv i θ x : ℝ) : ℂ) ^ 2) * exp ((θ x : ℂ) * I) := fun i => by
    have b : DifferentiableAt ℝ (fun y => ((partialDeriv i θ y : ℝ) : ℂ)) x :=
      ofRealCLM.differentiable.comp (dpθ i) x
    have c : DifferentiableAt ℝ (fun y => I * ((partialDeriv i θ y : ℝ) : ℂ)) x := b.const_mul _
    have e : DifferentiableAt ℝ (fun y => I * ((partialDeriv i θ y : ℝ) : ℂ) * A y) x :=
      c.mul (dA x)
    rw [h1, partialDeriv_mul_exp_I ((dpA i x).fun_add e) (dθ x), partialDeriv_add (dpA i x) e,
      partialDeriv_mul c (dA x), partialDeriv_mul (differentiableAt_const _) b,
      partialDeriv_const, zero_mul, zero_add, partialDeriv_ofReal (dpθ i x)]
    linear_combination ((partialDeriv i θ x : ℝ) : ℂ) ^ 2 * A x * exp ((θ x : ℂ) * I) * I_sq
  have lap : spatialLaplacian (semiclassicalWave ħ S A) x
      = (spatialLaplacian A x
          + I * (2 * ((∑ i : Fin d,
              partialDeriv i.succ A x * ((partialDeriv i.succ S x : ℝ) : ℂ)) / ħ)
            + A x * (((spatialLaplacian S x : ℝ) : ℂ) / ħ))
          - A x * ((∑ i : Fin d, ((partialDeriv i.succ S x : ℝ) : ℂ) ^ 2) / (ħ : ℂ) ^ 2))
        * exp ((θ x : ℂ) * I) := by
    simp only [spatialLaplacian, h2, pθθ, pθ, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_div, ofReal_sum, ofReal_div, div_pow,
      mul_div_assoc]
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  rw [lap, h1 0, hψ]
  beta_reduce
  rw [pθ, phaseResidual, transport]
  have e : exp ((S x / ħ : ℝ) * I) = exp ((θ x : ℂ) * I) := by rw [hθ]
  rw [e]
  simp only [ofReal_add, ofReal_div, ofReal_sum, ofReal_pow, ofReal_mul, ofReal_ofNat]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- If `S` solves the equation of Hamilton and Jacobi and `A` the transport equation, the
residual is of order `ħ²`. -/
theorem residual_of_hamiltonJacobi (hħ : ħ ≠ 0) (hm : m ≠ 0) (hS : ContDiff ℝ 2 S)
    (hA : ContDiff ℝ 2 A) {x : Fin (d + 1) → ℝ} (hj : phaseResidual m V S x = 0)
    (tr : transport m S A x = 0) :
    I * ħ * partialDeriv 0 (semiclassicalWave ħ S A) x
      - (-(ħ ^ 2 / (2 * m) : ℝ) * spatialLaplacian (semiclassicalWave ħ S A) x
        + V x * semiclassicalWave ħ S A x)
      = (ħ ^ 2 / (2 * m) : ℝ) * spatialLaplacian A x * exp ((S x / ħ : ℝ) * I) := by
  rw [residual_semiclassicalWave hħ hm hS hA, hj, tr, ofReal_zero, neg_zero, zero_mul, mul_zero,
    zero_add, zero_add]

/-- For a real amplitude the transport equation says that the density `A²` is carried along with
the velocity `∇S/m`. -/
theorem continuity_of_transport (hS : ContDiff ℝ 2 S) {a : (Fin (d + 1) → ℝ) → ℝ}
    (ha : ContDiff ℝ 1 a) (x : Fin (d + 1) → ℝ) :
    ((partialDeriv 0 (fun y => a y ^ 2) x
        + spatialDiv (fun y i => a y ^ 2 * partialDeriv i.succ S y / m) x : ℝ) : ℂ)
      = 2 * a x * transport m S (fun y => (a y : ℂ)) x := by
  have da : Differentiable ℝ a := ha.differentiable one_ne_zero
  have dS : ∀ i, Differentiable ℝ (partialDeriv i S) := fun i =>
    (contDiff_partialDeriv (n := 1) hS).differentiable one_ne_zero
  have sq : ∀ i, partialDeriv i (fun y => a y ^ 2) x = 2 * a x * partialDeriv i a x := fun i => by
    simp only [pow_two]
    rw [partialDeriv_mul (da x) (da x)]
    ring
  have flux : ∀ i : Fin d, partialDeriv i.succ (fun y => a y ^ 2 * partialDeriv i.succ S y / m) x
      = (2 * a x * (partialDeriv i.succ a x * partialDeriv i.succ S x)
        + a x ^ 2 * partialDeriv i.succ (partialDeriv i.succ S) x) / m := fun i => by
    have d2 : DifferentiableAt ℝ (fun y => a y ^ 2) x := (da x).fun_pow 2
    rw [partialDeriv_div_const (d2.fun_mul (dS _ x)), partialDeriv_mul d2 (dS _ x), sq]
    ring
  have re : transport m S (fun y => (a y : ℂ)) x = ((partialDeriv 0 a x
      + (∑ i : Fin d, partialDeriv i.succ a x * partialDeriv i.succ S x) / m
      + a x * spatialLaplacian S x / (2 * m) : ℝ) : ℂ) := by
    simp only [transport, partialDeriv_ofReal (da x)]
    push_cast
    ring
  have val : partialDeriv 0 (fun y => a y ^ 2) x
        + spatialDiv (fun y i => a y ^ 2 * partialDeriv i.succ S y / m) x
      = 2 * a x * (partialDeriv 0 a x
        + (∑ i : Fin d, partialDeriv i.succ a x * partialDeriv i.succ S x) / m
        + a x * spatialLaplacian S x / (2 * m)) := by
    simp only [spatialDiv, spatialLaplacian, flux, sq, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  rw [re, val]
  push_cast
  ring

/-! ### The example of free motion -/

/-- The phase `p·x - |p|² t/2m` of a plane wave. -/
noncomputable def planePhase (m : ℝ) (p : Fin d → ℝ) (x : Fin (d + 1) → ℝ) : ℝ :=
  (∑ i, p i * x i.succ) - (∑ i, p i ^ 2) / (2 * m) * x 0

private noncomputable def planePhaseCLM (m : ℝ) (p : Fin d → ℝ) :
    (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
  (∑ i, p i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i.succ)
    - ((∑ i, p i ^ 2) / (2 * m)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0

private theorem planePhase_eq (m : ℝ) (p : Fin d → ℝ) : planePhase m p = planePhaseCLM m p := by
  funext x
  simp [planePhase, planePhaseCLM]

theorem contDiff_planePhase (m : ℝ) (p : Fin d → ℝ) : ContDiff ℝ 2 (planePhase m p) := by
  rw [planePhase_eq]
  exact (planePhaseCLM m p).contDiff

private theorem partialDeriv_planePhase_succ (m : ℝ) (p : Fin d → ℝ) (i : Fin d)
    (x : Fin (d + 1) → ℝ) : partialDeriv i.succ (planePhase m p) x = p i := by
  rw [planePhase_eq, partialDeriv_clm]
  simp [planePhaseCLM, Pi.single_apply, (Fin.succ_ne_zero i).symm, Fin.succ_inj]

private theorem partialDeriv_planePhase_zero (m : ℝ) (p : Fin d → ℝ) (x : Fin (d + 1) → ℝ) :
    partialDeriv 0 (planePhase m p) x = -((∑ i, p i ^ 2) / (2 * m)) := by
  rw [planePhase_eq, partialDeriv_clm]
  simp [planePhaseCLM, Fin.succ_ne_zero]

/-- The plane phase solves the free equation of Hamilton and Jacobi. -/
theorem planeWave_hamiltonJacobi (m : ℝ) (p : Fin d → ℝ) (x : Fin (d + 1) → ℝ) :
    phaseResidual m (fun _ => 0) (planePhase m p) x = 0 := by
  rw [phaseResidual, partialDeriv_planePhase_zero]
  simp only [partialDeriv_planePhase_succ]
  ring

/-- An amplitude carried with the velocity `p/m`, `A(x, t) = g(x - p t/m)`, solves the
transport equation. -/
theorem planeWave_transport (m : ℝ) (p : Fin d → ℝ) {g : (Fin d → ℝ) → ℂ}
    (hg : Differentiable ℝ g) (x : Fin (d + 1) → ℝ) :
    transport m (planePhase m p) (fun y => g fun i => y i.succ - p i / m * y 0) x = 0 := by
  obtain ⟨L, hL⟩ : ∃ L : (Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ), L = ContinuousLinearMap.pi
      fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i.succ
        - (p i / m) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0 := ⟨_, rfl⟩
  have eA : (fun y => g fun i => y i.succ - p i / m * y 0) = g ∘ L := by
    funext y
    rw [Function.comp_apply, hL]
    congr 1
  have pA : ∀ j, partialDeriv j (g ∘ L) x = fderiv ℝ g (L x) (L (Pi.single j 1)) := fun j => by
    rw [partialDeriv, ((hg _).hasFDerivAt.comp x L.hasFDerivAt).fderiv]
    rfl
  have e0 : L (Pi.single 0 1) = -∑ i, (p i / m) • Pi.single i (1 : ℝ) := by
    funext k
    simp [hL, Finset.sum_apply, Pi.single_apply, Fin.succ_ne_zero]
  have es : ∀ i : Fin d, L (Pi.single i.succ 1) = Pi.single i 1 := fun i => by
    funext k
    simp [hL, Pi.single_apply, (Fin.succ_ne_zero i).symm]
  have lapS : spatialLaplacian (planePhase m p) x = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show partialDeriv i.succ (planePhase m p) = fun _ => p i from
      funext (partialDeriv_planePhase_succ m p i), partialDeriv_const]
  rw [transport, eA, lapS, ofReal_zero, mul_zero, zero_div, add_zero, pA, e0]
  simp only [pA, es, partialDeriv_planePhase_succ, map_neg, map_sum, map_smul, real_smul,
    ofReal_div, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [neg_add_eq_zero]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end PhysicsMath.ClassicalMechanics
