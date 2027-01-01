module

public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.Mathematics.OperatorExponential
public import PhysicsMath.Mathematics.OperatorSemigroup
public import PhysicsMath.QuantumMechanics.Channels.Kraus
public import PhysicsMath.QuantumMechanics.OpenSystems.Postulates

/-!
# The generator

An evolution without memory is `f t ρ = exp (t 𝓛) ρ` for exactly one linear map `𝓛` on the
operators, the generator. So `dρ/dt = 𝓛 ρ`. The differential equation is a theorem; only the
composition of the maps `f t` and their continuity at `0` are assumed.

## Main definitions
- `expMap L t`: the linear map `exp (t L)` on the operators
- `IsGenerator f L`: `f t ρ = exp (t L) ρ`

## Main results
- `IsMemorylessEvolution.existsUnique_generator`
- `IsGenerator.hasDerivWithinAt`: **the master equation** `dρ/dt = 𝓛 ρ`

## References
- G. Lindblad, *On the generators of quantum dynamical semigroups*, Commun. Math. Phys. 48, 119
  (1976)
-/

@[expose] public section

open NormedSpace Filter Set
open scoped Topology NNReal

namespace PhysicsMath.QuantumMechanics.OpenSystems

open MixedStates MixedStates.DensityOperator Channels Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {f : ℝ≥0 → DensityOperator H → DensityOperator H} {L L' : SuperOp H H}

/-- A linear map on the operators, as a continuous one. -/
noncomputable abbrev toCLM (Φ : SuperOp H H) : Op H →L[ℂ] Op H :=
  LinearMap.toContinuousLinearMap Φ

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- A real factor, viewed as a complex one. -/
theorem ofReal_smul_clm (t : ℝ) (A : Op H →L[ℂ] Op H) : (t : ℂ) • A = t • A :=
  ContinuousLinearMap.ext fun X => by simp only [smul_apply, Complex.coe_smul]

/-- The linear map `exp (t L)` on the operators. -/
noncomputable def expMap (L : SuperOp H H) (t : ℝ) : SuperOp H H :=
  (exp ((t : ℂ) • toCLM L) : Op H →L[ℂ] Op H).toLinearMap

theorem expMap_apply (L : SuperOp H H) (t : ℝ) (X : Op H) :
    expMap L t X = exp ((t : ℂ) • toCLM L) X := rfl

@[simp]
theorem expMap_zero (L : SuperOp H H) (X : Op H) : expMap L 0 X = X := by
  rw [expMap_apply, Complex.ofReal_zero, zero_smul ℂ (toCLM L), exp_zero, one_apply_eq_self]

/-- `exp ((s + t) L) = exp (s L) exp (t L)`. -/
theorem expMap_add (L : SuperOp H H) (s t : ℝ) (X : Op H) :
    expMap L (s + t) X = expMap L s (expMap L t X) := by
  let +nondep : NormedAlgebra ℚ (Op H →L[ℂ] Op H) := .restrictScalars ℚ ℂ _
  simp only [expMap_apply]
  have h : Commute ((s : ℂ) • toCLM L) ((t : ℂ) • toCLM L) :=
    ContinuousLinearMap.ext fun Y => by
      simp only [mul_apply_eq_comp, smul_apply, map_smul]
      rw [smul_comm]
  rw [Complex.ofReal_add, add_smul (s : ℂ) (t : ℂ) (toCLM L), exp_add_of_commute h,
    mul_apply_eq_comp]

/-- `d/dt exp (t L) X = L (exp (t L) X)`. -/
theorem hasDerivAt_expMap (L : SuperOp H H) (X : Op H) (t : ℝ) :
    HasDerivAt (fun s => expMap L s X) (L (expMap L t X)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (toCLM L) (t : ℂ)).clm_apply
    (hasDerivAt_const (t : ℂ) X)
  refine ((h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    Complex.ofRealCLM.hasDerivAt).congr_deriv ?_
  simp [expMap_apply, ofReal_smul_clm]

/-- A vector annihilated by the generator does not move. -/
theorem expMap_apply_of_eq_zero {X : Op H} (h : L X = 0) (t : ℝ) : expMap L t X = X := by
  have h1 : ((t : ℂ) • toCLM L) X = (0 : ℂ) • X := by
    rw [smul_apply, LinearMap.coe_toContinuousLinearMap', h, smul_zero, zero_smul]
  rw [expMap_apply, exp_apply_of_apply_eq_smul h1, Complex.exp_zero, one_smul]

/-- `L` generates the evolution `f`: `f t ρ = exp (t L) ρ`. -/
def IsGenerator (f : ℝ≥0 → DensityOperator H → DensityOperator H) (L : SuperOp H H) : Prop :=
  ∀ (t : ℝ≥0) (ρ : DensityOperator H), (f t ρ).op = expMap L t ρ.op

/-- **The master equation** `dρ/dt = L ρ`, at all times `t ≥ 0`. -/
theorem IsGenerator.hasDerivWithinAt (h : IsGenerator f L) (ρ : DensityOperator H) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => (f s.toNNReal ρ).op) (L (f t.toNNReal ρ).op) (Ici 0) t := by
  have h1 : ∀ s ∈ Ici (0 : ℝ), (f s.toNNReal ρ).op = expMap L s ρ.op := fun s hs => by
    rw [h, Real.coe_toNNReal s hs]
  rw [h1 t ht]
  exact (hasDerivAt_expMap L ρ.op t).hasDerivWithinAt.congr h1 (h1 t ht)

/-- An evolution has at most one generator. -/
theorem IsGenerator.unique (h : IsGenerator f L) (h' : IsGenerator f L') : L = L' := by
  refine ext_densityOperator fun ρ => ?_
  have h1 := h.hasDerivWithinAt ρ le_rfl
  have h2 := h'.hasDerivWithinAt ρ le_rfl
  have h3 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2
  have h4 : (f (0 : ℝ).toNNReal ρ).op = ρ.op := by
    rw [h, Real.toNNReal_zero, NNReal.coe_zero, expMap_zero]
  rwa [h4] at h3

/-- **An evolution without memory has a generator**: there is exactly one linear map `𝓛` on the
operators with `f t ρ = exp (t 𝓛) ρ`. -/
theorem IsMemorylessEvolution.existsUnique_generator (hf : IsMemorylessEvolution f) :
    ∃! L : SuperOp H H, IsGenerator f L := by
  suffices h : ∃ L : SuperOp H H, IsGenerator f L by
    obtain ⟨L, hL⟩ := h
    exact ⟨L, hL, fun L' hL' => hL'.unique hL⟩
  -- the linear maps of the operations `f t`
  have hlin : ∀ t, ∃ Φ : SuperOp H H, ∀ ρ : DensityOperator H, Φ ρ.op = (f t ρ).op := fun t =>
    (exists_unique_linearMap (hf.physical t).respectsMixtures).exists
  choose Φ hΦ using hlin
  set S : ℝ≥0 → Op H →L[ℂ] Op H := fun t => toCLM (Φ t) with hS
  have hadd : ∀ s t, S (s + t) = S s * S t := fun s t => by
    have h : Φ (s + t) = Φ s ∘ₗ Φ t := ext_densityOperator fun ρ => by
      rw [LinearMap.comp_apply, hΦ, hΦ, hΦ, hf.semigroup]
    refine ContinuousLinearMap.ext fun X => ?_
    exact LinearMap.congr_fun h X
  have hcont : Tendsto S (𝓝 0) (𝓝 1) := by
    refine tendsto_clm_of_apply fun X => ?_
    let M : Submodule ℂ (Op H) :=
      { carrier := {X | Tendsto (fun t => S t X) (𝓝 0) (𝓝 X)}
        add_mem' := fun ha hb => by simpa only [mem_ofPred_eq, map_add] using ha.add hb
        zero_mem' := by simp only [mem_ofPred_eq, map_zero, tendsto_const_nhds]
        smul_mem' := fun c _ ha => by
          simpa only [mem_ofPred_eq, map_smul] using ha.const_smul c }
    have hM : Submodule.span ℂ (range (DensityOperator.op : DensityOperator H → Op H)) ≤ M := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨ρ, rfl⟩
      exact (hf.continuous_zero ρ).congr fun t => (hΦ t ρ).symm
    rw [span_densityOperator] at hM
    exact hM (Submodule.mem_top (x := X))
  obtain ⟨A, hA⟩ := exists_eq_exp_of_semigroup (𝔸 := Op H →L[ℂ] Op H) hadd hcont
  refine ⟨A.toLinearMap, fun t ρ => ?_⟩
  have h : toCLM A.toLinearMap = A := ContinuousLinearMap.ext fun _ => rfl
  rw [← hΦ t ρ, expMap_apply, h, ofReal_smul_clm, ← hA]
  rfl

end PhysicsMath.QuantumMechanics.OpenSystems
