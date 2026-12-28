module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import PhysicsMath.QuantumFieldTheory.DiracField.Solutions
public import PhysicsMath.QuantumFieldTheory.FermionicFock.ParticleAntiparticle

/-!
# The free Dirac field

The quantized Dirac field of mass `M > 0` in three space dimensions, with `ħ = c = 1`. The
solutions of the Dirac equation `i ∂ₜψ = (-i α·∇ + β M) ψ` of positive and of negative energy
(`Solutions.lean`) give particles and antiparticles. The field smeared with a spinor-valued test function `f` is
`ψ(t, f) = Ψ(e^{iht} f̂)`, with the field `Ψ` of particles and antiparticles. It is
conjugate-linear in `f`: formally `ψ(t, f) = ∫ f(x)† ψ(t, x) dx`.

## Physical assumptions
- Dirac matrices: Hermitian `α₁, α₂, α₃, β` with the relations `IsDiracFamily`.
- The single-particle space, the splitting into particles and antiparticles and the form of the
  field are the definition of the free Dirac field. They are not derived from a Lagrangian by a
  quantization rule; that the field obeys the Dirac equation and the canonical anticommutation
  relations is proved (`Dynamics.lean`).

## Main definitions
- `diracField κ α β M t f`: the field `ψ(t, f)`
- `translation κ h hM a`: the translations of spacetime on the states

## Main results
- `anticomm_diracField_star`: `{ψ(t, f), ψ(s, g)†} = ⟪e^{iht} f̂, e^{ihs} ĝ⟫`
- `translation_diracField`: **covariance**
- `isNonnegativeFrequency_translation_time`: **positive energy**
- `eq_smul_vacuum_of_translation_invariant`: **uniqueness of the vacuum**

## Not covered
Interactions and the electromagnetic field; Lorentz boosts and rotations; massless fermions.
The antiunitary `κ`, which only fixes how antiparticle states are written, is arbitrary; complex
conjugation `conjL2` is an example.

## References
- P. A. M. Dirac, *The quantum theory of the electron*, Proc. R. Soc. Lond. A **117**, 610 (1928)
- P. A. M. Dirac, *A theory of electrons and protons*, Proc. R. Soc. Lond. A **126**, 360 (1930)
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Matrix SchwartzMap FourierTransform TopologicalSpace
open PhysicsMath.Mathematics PhysicsMath.ParticlePhysics.DiracEquation
open PhysicsMath.QuantumFieldTheory.FermionicFock PhysicsMath.QuantumFieldTheory.FreeField
open scoped InnerProductSpace ComplexConjugate Real Topology ContDiff Distributions

namespace PhysicsMath.QuantumFieldTheory.DiracField

variable {m : Type} [Fintype m] [DecidableEq m]

variable {α : Fin 3 → Matrix m m ℂ} {β : Matrix m m ℂ} {M : ℝ}

/-! ### Test functions and the field -/

/-- Spinor-valued test functions: smooth functions on space with compact support. -/
abbrev SpinorTest (m : Type) [Fintype m] := 𝓓((⊤ : Opens (Space 3)), Spinor m)

/-- A spinor test function as a Schwartz function. -/
def spinorSchwartz (f : SpinorTest m) : 𝓢(Space 3, Spinor m) :=
  f.hasCompactSupport.toSchwartzMap f.contDiff

omit [DecidableEq m] in
@[simp]
theorem spinorSchwartz_apply (f : SpinorTest m) (x : Space 3) : spinorSchwartz f x = f x := rfl

/-- The Fourier transform `f̂` of a test function, as an element of `L²`. -/
def testState (f : SpinorTest m) : Solutions m := (𝓕 (spinorSchwartz f)).toLp 2

omit [DecidableEq m] in
theorem testState_ae (f : SpinorTest m) :
    testState f =ᵐ[volume] fun ξ => 𝓕 (spinorSchwartz f) ξ :=
  (𝓕 (spinorSchwartz f)).coeFn_toLp two_ne_zero

variable (κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m)

/-- The states of the Dirac field: the Fock space of electrons and positrons. -/
abbrev States (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) (M : ℝ) :=
  FermionFock (ParticleSpace κ (positiveSubspace α β M))

/-- The **Dirac field** `ψ(t, f) = Ψ(e^{iht} f̂)` at the time `t`, smeared with the spinor test
function `f`. -/
def diracField (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) (M t : ℝ) (f : SpinorTest m) :
    States κ α β M →L[ℂ] States κ α β M :=
  field κ (positiveSubspace α β M) (mulFamily (evolution α β M t) (testState f))

/-- The vacuum: no electron and no positron. -/
abbrev vacuum (κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m) (α : Fin 3 → Matrix m m ℂ)
    (β : Matrix m m ℂ) (M : ℝ) : States κ α β M := fockVacuum _

/-- `{ψ(t, f), ψ(s, g)} = 0`. -/
theorem anticomm_diracField (t s : ℝ) (f g : SpinorTest m) :
    diracField κ α β M t f * diracField κ α β M s g
      + diracField κ α β M s g * diracField κ α β M t f = 0 :=
  (isCAR_field _ _).anticomm _ _

/-- `{ψ(t, f), ψ(s, g)†} = ⟪e^{iht} f̂, e^{ihs} ĝ⟫`. -/
theorem anticomm_diracField_star (t s : ℝ) (f g : SpinorTest m) :
    diracField κ α β M t f * star (diracField κ α β M s g)
      + star (diracField κ α β M s g) * diracField κ α β M t f
      = ⟪mulFamily (evolution α β M t) (testState f),
          mulFamily (evolution α β M s) (testState g)⟫_ℂ • 1 :=
  (isCAR_field _ _).anticomm_star _ _

/-! ### Translations of spacetime -/

variable (κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m)

/-- The **translation** by `a = (τ, y)` of spacetime on the states. -/
def translation (h : IsHermitianDirac α β) (hM : 0 < M) (a : ℝ × Space 3) :
    States κ α β M ≃ₗᵢ[ℂ] States κ α β M :=
  secondQuant (singleEquiv κ (shiftEquiv h hM a) (shiftEquiv_commute h hM a))

theorem translation_add (h : IsHermitianDirac α β) (hM : 0 < M) (a b : ℝ × Space 3) :
    translation κ h hM (a + b) = translation κ h hM a * translation κ h hM b := by
  have e := shiftEquiv_add h hM a b
  have hab : ∀ u, (shiftEquiv h hM a * shiftEquiv h hM b)
      ((positiveSubspace α β M).starProjection u) = (positiveSubspace α β M).starProjection
        ((shiftEquiv h hM a * shiftEquiv h hM b) u) := by
    rw [← e]
    exact shiftEquiv_commute h hM (a + b)
  change secondQuant _ = secondQuant _ * secondQuant _
  rw [← map_mul, ← singleEquiv_mul κ _ _ _ _ hab]
  simp only [e]

theorem continuous_translation (h : IsHermitianDirac α β) (hM : 0 < M)
    (ψ : States κ α β M) : Continuous fun a => translation κ h hM a ψ :=
  continuous_secondQuant (continuous_singleEquiv κ _ (shiftEquiv_commute h hM)
    (continuous_shiftEquiv h hM)) ψ

/-- The vacuum is invariant under translations. -/
@[simp]
theorem translation_vacuum (h : IsHermitianDirac α β) (hM : 0 < M) (a : ℝ × Space 3) :
    translation κ h hM a (vacuum κ α β M) = vacuum κ α β M :=
  secondQuant_fockVacuum _

/-- The translated test function `f(· - y)`. -/
def shiftSpinorTest (y : Space 3) (f : SpinorTest m) : SpinorTest m :=
  ⟨fun x => f (x - y), f.contDiff.comp (contDiff_id.sub contDiff_const),
    f.hasCompactSupport.comp_homeomorph (Homeomorph.subRight y), subset_univ _⟩

omit [DecidableEq m] in
theorem fourier_shiftSpinorTest (y : Space 3) (f : SpinorTest m) (ξ : Space 3) :
    𝓕 (spinorSchwartz (shiftSpinorTest y f)) ξ
      = Complex.exp ((spacePhase y ξ : ℂ) * Complex.I) • 𝓕 (spinorSchwartz f) ξ := by
  simp only [fourier_coe, Real.fourier_eq]
  rw [← integral_add_right_eq_self
    (fun x => 𝐞 (-⟪x, ξ⟫_ℝ) • spinorSchwartz (shiftSpinorTest y f) x) y, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 : spinorSchwartz (shiftSpinorTest y f) (x + y) = spinorSchwartz f x := by
    change f (x + y - y) = f x
    rw [add_sub_cancel_right]
  simp only [h1, Circle.smul_def, smul_smul, Real.fourierChar_apply]
  congr 1
  rw [← Complex.exp_add, spacePhase, inner_add_left, real_inner_comm ξ y]
  congr 1
  push_cast
  ring

/-- `T(τ, y) e^{iht} f̂ = e^{ih(t+τ)} (f(· - y))^`. -/
theorem shiftEquiv_evolution_testState (h : IsHermitianDirac α β) (hM : 0 < M) (a : ℝ × Space 3)
    (t : ℝ) (f : SpinorTest m) :
    shiftEquiv h hM a (mulFamily (evolution α β M t) (testState f))
      = mulFamily (evolution α β M (t + a.1)) (testState (shiftSpinorTest a.2 f)) := by
  rw [shiftEquiv_apply, ← mul_apply_eq_comp, ← mulFamily_mul
    (isBddContinuous_shiftFamily h hM a) (isBddContinuous_evolution h hM t)]
  refine Lp.ext ?_
  filter_upwards [mulFamily_ae ((isBddContinuous_shiftFamily h hM a).mul
      (isBddContinuous_evolution h hM t)) (testState f),
    mulFamily_ae (isBddContinuous_evolution h hM (t + a.1)) (testState (shiftSpinorTest a.2 f)),
    testState_ae f, testState_ae (shiftSpinorTest a.2 f)] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, fourier_shiftSpinorTest, map_smul, shiftFamily_eq_smul, smul_mul_assoc,
    _root_.smul_apply, ← evolution_add h hM, add_comm a.1]

/-- **Covariance**: `U(a) ψ(t, f) U(a)⁻¹ = ψ(t + τ, f(· - y))`. -/
theorem translation_diracField (h : IsHermitianDirac α β) (hM : 0 < M) (a : ℝ × Space 3)
    (t : ℝ) (f : SpinorTest m) (ψ : States κ α β M) :
    translation κ h hM a (diracField κ α β M t f ψ)
      = diracField κ α β M (t + a.1) (shiftSpinorTest a.2 f) (translation κ h hM a ψ) := by
  change secondQuant _ (field κ _ _ ψ) = field κ _ _ (secondQuant _ ψ)
  rw [secondQuant_field, shiftEquiv_evolution_testState]

/-! ### Positive energy and the vacuum -/

/-- If `e^{ihσ(t)} A = e^{iωt} A` and `A u = u`, the frequencies of `⟪u, e^{ihσ(t)} u⟫` are
nonnegative. -/
private theorem isNonnegativeFrequency_of_mulFamily (h : IsHermitianDirac α β) (hM : 0 < M)
    {A : Space 3 → Spinor m →L[ℂ] Spinor m} (hA : IsBddContinuous A) (σ : ℝ → ℝ)
    (hσ : ∀ t ξ, evolution α β M (σ t) ξ * A ξ = freqPhase M t ξ • A ξ) {u : Solutions m}
    (hu : mulFamily A u = u) :
    IsNonnegativeFrequency fun t => ⟪u, mulFamily (evolution α β M (σ t)) u⟫_ℂ := by
  have e : ∀ t, mulFamily (evolution α β M (σ t)) u = mulFamily (phaseFamily (freq M) t) u := by
    intro t
    have hp := isBddContinuous_phaseFamily (E := Spinor m) (continuous_freq (d := 3) M) t
    have hAe : (fun ξ => evolution α β M (σ t) ξ * A ξ)
        = fun ξ => phaseFamily (freq M) t ξ * A ξ := by
      funext ξ
      rw [hσ, phaseFamily, smul_one_mul, freqPhase, mul_comm (freq M ξ)]
    conv_lhs => rw [← hu]
    conv_rhs => rw [← hu]
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← mulFamily_mul (isBddContinuous_evolution h hM (σ t)) hA, ← mulFamily_mul hp hA, hAe]
  simp only [e]
  exact isNonnegativeFrequency_inner_mulFamily_phaseFamily (continuous_freq M)
    (fun ξ => (freq_pos hM ξ).le) u

/-- **Positive energy**: for every state `ψ` the function `t ↦ ⟪ψ, U(t, 0) ψ⟫` is the Fourier
transform of a finite measure on `[0, ∞)`. There are electrons and positrons of positive energy
only; no states of negative energy are filled. -/
theorem isNonnegativeFrequency_translation_time (h : IsHermitianDirac α β) (hM : 0 < M)
    (ψ : States κ α β M) :
    IsNonnegativeFrequency fun t => ⟪ψ, translation κ h hM (t, 0) ψ⟫_ℂ := by
  have hP := isBddContinuous_energyProj h hM
  have hbdd : IsBddContinuous fun ξ => 1 - energyProj α β M ξ := by
    obtain ⟨C, hC⟩ := hP.bounded
    exact ⟨continuous_const.sub hP.continuous, 1 + C, fun ξ => (norm_sub_le _ _).trans
      (add_le_add ContinuousLinearMap.norm_id_le (hC ξ))⟩
  refine isNonnegativeFrequency_secondQuant_singleGroup κ (evolutionGroup h hM)
    (fun t => shiftEquiv_commute h hM (t, 0)) (fun f hf => ?_) (fun g hg => ?_) ψ
  · have e : ∀ t, (evolutionGroup h hM).U t f = mulFamily (evolution α β M t) f := fun t =>
      shiftEquiv_time h hM t f
    simp only [e]
    exact isNonnegativeFrequency_of_mulFamily h hM hP id
      (fun t ξ => evolution_mul_energyProj h hM t ξ) (mem_positiveSubspace.1 hf)
  · have e : ∀ t, (evolutionGroup h hM).U (-t) g = mulFamily (evolution α β M (-t)) g := fun t =>
      shiftEquiv_time h hM (-t) g
    simp only [e]
    -- `g` is orthogonal to the solutions of positive energy, so `(1 - P) g = g`
    have hgP : mulFamily (fun ξ => 1 - energyProj α β M ξ) g = g := by
      have h0 : mulFamily (energyProj α β M) g = 0 := by
        rw [← starProjection_positiveSubspace h hM]
        exact Submodule.starProjection_apply_eq_zero_iff _ |>.2 hg
      have h1 : mulFamily (ν := volume) (fun ξ => 1 - energyProj α β M ξ)
          + mulFamily (energyProj α β M) = 1 := by
        rw [← mulFamily_add hbdd hP]
        simp only [sub_add_cancel, mulFamily_one]
      have h2 := DFunLike.congr_fun h1 g
      rwa [_root_.add_apply, h0, add_zero, one_apply_eq_self] at h2
    refine isNonnegativeFrequency_of_mulFamily h hM hbdd (fun t => -t) (fun t ξ => ?_) hgP
    have hQ : (1 - energyProj α β M ξ) * (1 - energyProj α β M ξ) = 1 - energyProj α β M ξ := by
      rw [mul_sub, mul_one, sub_mul, one_mul, energyProj_mul_self h hM, sub_self, sub_zero]
    have h0 : energyProj α β M ξ * (1 - energyProj α β M ξ) = 0 := by
      rw [mul_sub, mul_one, energyProj_mul_self h hM, sub_self]
    simp only [evolution, add_mul, smul_mul_assoc, h0, hQ, neg_neg]
    module

/-- **The vacuum is the only invariant state**: a state that is invariant under all translations
of space is a multiple of the vacuum. -/
theorem eq_smul_vacuum_of_translation_invariant (h : IsHermitianDirac α β) (hM : 0 < M)
    {ψ : States κ α β M} (hψ : ∀ y : Space 3, translation κ h hM (0, y) ψ = ψ) :
    ψ = ⟪vacuum κ α β M, ψ⟫_ℂ • vacuum κ α β M :=
  eq_smul_fockVacuum_of_invariant (l := cocompact (Space 3))
    (U := fun y => singleEquiv κ (shiftEquiv h hM (0, y)) (shiftEquiv_commute h hM (0, y)))
    (tendsto_inner_singleEquiv κ (fun y => shiftEquiv h hM (0, y))
      (fun y => shiftEquiv_commute h hM (0, y)) (tendsto_inner_shiftEquiv_space h hM)) hψ

end PhysicsMath.QuantumFieldTheory.DiracField
