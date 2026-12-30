module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import PhysicsMath.Mathematics.FluxSolutionSmooth
public import PhysicsMath.Relativity.Cosmology.Fluctuations.Freezing
public import PhysicsMath.Relativity.Cosmology.Perturbations.ScalarWaves

/-!
# The curvature perturbation

For a plane wave in a universe with a rolling scalar field (`ScalarWaves.lean`) the combination
`ℛ = Φ + (ℋ/φ₀') δφ` obeys `ℛ' = -k² ℋ Φ / (½ κ φ₀'²)` and

`(z² ℛ')' + k² z² ℛ = 0`,  `z = a φ₀'/ℋ`,

and `v = z ℛ = a (δφ + φ₀' Φ/ℋ)` obeys `v'' + (k² - z''/z) v = 0` (Mukhanov; Sasaki). So `ℛ`
obeys the equation of a massless field in a universe with the scale factor `|z|`, and all theorems
about such fields apply. Conversely every solution `ℛ` comes from a solution of Einstein's
equation to first order. A wave much longer than the horizon keeps its amplitude.

## Physical assumptions
- Einstein's equation, through the equations of `ScalarWaves.lean`.

## Inputs
As in `ScalarPerturbation.lean`; further a rolling field, `φ₀' ≠ 0`, in an expanding or
contracting universe, `ℋ ≠ 0`. The results are exact for the equations of first order.

## Main definitions
- `IsRollingBackground`
- `curvaturePerturbation`: `ℛ`
- `curvatureScaleFactor`: `|z|`

## Main results
- `IsScalarWaveSolution.hasDerivAt_curvature`, `IsScalarWaveSolution.isFluxSolution_curvature`
- `IsScalarWaveSolution.mukhanov_sasaki`
- `exists_scalarWaveSolution_of_curvature`
- `IsScalarWaveSolution.exists_tendsto_curvature`, `exists_tendsto_curvature_mode_ne_zero`

## Not covered
The field where `φ₀' = 0`, as at the end of inflation; the wave with `k = 0` in the converse.

## References
- J. M. Bardeen, P. J. Steinhardt, M. S. Turner, *Spontaneous creation of almost scale-free density
  perturbations in an inflationary universe*, Phys. Rev. D 28, 679 (1983)
- M. Sasaki, *Large Scale Quantum Fluctuations in the Inflationary Universe*, Prog. Theor. Phys.
  76, 1036 (1986)
- V. F. Mukhanov, H. A. Feldman, R. H. Brandenberger, *Theory of cosmological perturbations*,
  Phys. Rep. 215, 203 (1992)
-/

@[expose] public section

open scoped ContDiff Topology
open Filter Set PhysicsMath.Mathematics

namespace PhysicsMath.Relativity.Cosmology

/-- A scalar field background in which the field rolls, `φ₀' ≠ 0`, and the universe expands or
contracts, `ℋ ≠ 0`. -/
structure IsRollingBackground (a : ScaleFactor) (κ : ℝ) (V φ₀ : ℝ → ℝ) : Prop
    extends IsScalarBackground a κ V φ₀ where
  /-- Gravity couples to the field. -/
  coupling_ne : κ ≠ 0
  /-- The field rolls. -/
  rolling : ∀ η ∈ a.times, deriv φ₀ η ≠ 0
  /-- The scale factor is not at a turning point. -/
  hubble_ne : ∀ η ∈ a.times, hubbleRate a η ≠ 0

/-- The **curvature perturbation** `ℛ = Φ + (ℋ/φ₀') δφ` of the amplitudes of a wave. -/
noncomputable def curvaturePerturbation (a : ScaleFactor) (φ₀ A D : ℝ → ℝ) (η : ℝ) : ℝ :=
  A η + hubbleRate a η / deriv φ₀ η * D η

variable {a : ScaleFactor} {κ k η : ℝ} {V φ₀ A D R π : ℝ → ℝ}

theorem contDiffOn_hubbleRate (a : ScaleFactor) : ContDiffOn ℝ ∞ (hubbleRate a) a.times :=
  a.contDiffOn_deriv.div a.smooth fun _ h => a.ne_zero h

/-- `z = a φ₀'/ℋ` is smooth. -/
theorem contDiffOn_mukhanovRatio (hb : IsRollingBackground a κ V φ₀) :
    ContDiffOn ℝ ∞ (fun η => a.toFun η * deriv φ₀ η / hubbleRate a η) a.times :=
  (a.smooth.mul (hb.smooth.deriv_of_isOpen (m := ∞) a.isOpen_times le_rfl)).div
    (contDiffOn_hubbleRate a) hb.hubble_ne

/-- The scale factor `|z| = |a φ₀'/ℋ|` of the curvature perturbation. -/
noncomputable def curvatureScaleFactor (hb : IsRollingBackground a κ V φ₀) : ScaleFactor where
  times := a.times
  isOpen_times := a.isOpen_times
  toFun η := |a.toFun η * deriv φ₀ η / hubbleRate a η|
  smooth := (contDiffOn_mukhanovRatio hb).abs fun η hη =>
    div_ne_zero (mul_ne_zero (a.ne_zero hη) (hb.rolling η hη)) (hb.hubble_ne η hη)
  pos η hη := abs_pos.2 <|
    div_ne_zero (mul_ne_zero (a.ne_zero hη) (hb.rolling η hη)) (hb.hubble_ne η hη)

theorem curvatureScaleFactor_sq (hb : IsRollingBackground a κ V φ₀) (η : ℝ) :
    (curvatureScaleFactor hb).toFun η ^ 2
      = (a.toFun η * deriv φ₀ η / hubbleRate a η) ^ 2 :=
  sq_abs _

private theorem hasDerivAt_of_smooth {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g a.times)
    (hη : η ∈ a.times) : HasDerivAt g (deriv g η) η :=
  ((hg.contDiffAt (a.isOpen_times.mem_nhds hη)).differentiableAt (by simp)).hasDerivAt

/-- **The rate of change of the curvature perturbation**: `ℛ' = -k² ℋ A / (½ κ φ₀'²)`. -/
theorem IsScalarWaveSolution.hasDerivAt_curvature (h : IsScalarWaveSolution a κ V φ₀ k A D)
    (hb : IsRollingBackground a κ V φ₀) (hη : η ∈ a.times) :
    HasDerivAt (curvaturePerturbation a φ₀ A D)
      (-(k ^ 2 * hubbleRate a η * A η) / (κ / 2 * deriv φ₀ η ^ 2)) η := by
  have hf := hb.rolling η hη
  have hκ := hb.coupling_ne
  have hA := hasDerivAt_of_smooth h.smooth_potential hη
  have hD := hasDerivAt_of_smooth h.smooth_field hη
  have hφ' := hasDerivAt_of_smooth
    (hb.smooth.deriv_of_isOpen (m := ∞) a.isOpen_times le_rfl) hη
  have hH := hasDerivAt_of_smooth (contDiffOn_hubbleRate a) hη
  refine (hA.add ((hH.div hφ' hf).mul hD)).congr_deriv ?_
  have ef : deriv (deriv φ₀) η = -(2 * hubbleRate a η * deriv φ₀ η)
      - a.toFun η ^ 2 * deriv V (φ₀ η) := by
    linear_combination hb.toIsScalarBackground.field_equation hκ hη hf
  have eH : deriv (hubbleRate a) η = hubbleRate a η ^ 2 - κ / 2 * deriv φ₀ η ^ 2 := by
    linear_combination -hb.second η hη
  have eA : deriv A η = κ / 2 * deriv φ₀ η * D η - hubbleRate a η * A η := by
    linear_combination h.momentum η hη
  have eD : deriv D η = (-(k ^ 2 * A η)
      - 3 * hubbleRate a η * (κ / 2 * deriv φ₀ η * D η) + κ / 2 * (deriv φ₀ η ^ 2 * A η)
      - κ / 2 * (a.toFun η ^ 2 * deriv V (φ₀ η) * D η)) / (κ / 2 * deriv φ₀ η) := by
    have he := h.energy η hη
    rw [h.momentum η hη] at he
    rw [eq_div_iff (mul_ne_zero (div_ne_zero hκ two_ne_zero) hf)]
    linear_combination -he
  simp only [Pi.div_apply]
  rw [ef, eH, eA, eD]
  field_simp
  ring

/-- **The equation of the curvature perturbation** `(z² ℛ')' + k² z² ℛ = 0`, with the flux
`z² ℛ' = -k² a² A / (½ κ ℋ)`. -/
theorem IsScalarWaveSolution.isFluxSolution_curvature (h : IsScalarWaveSolution a κ V φ₀ k A D)
    (hb : IsRollingBackground a κ V φ₀) :
    IsFluxSolutionOn (fun η => (curvatureScaleFactor hb).toFun η ^ 2) (k ^ 2) a.times
      (curvaturePerturbation a φ₀ A D)
      fun η => -(k ^ 2 * a.toFun η ^ 2 * A η) / (κ / 2 * hubbleRate a η) := by
  have hκ := hb.coupling_ne
  refine ⟨fun η hη => ?_, fun η hη => ?_⟩
  all_goals
    have hf := hb.rolling η hη
    have hH0 := hb.hubble_ne η hη
    have ha := a.ne_zero hη
  · refine (h.hasDerivAt_curvature hb hη).congr_deriv ?_
    simp only [curvatureScaleFactor_sq, smul_eq_mul]
    field_simp
  · have hA := hasDerivAt_of_smooth h.smooth_potential hη
    have hH := hasDerivAt_of_smooth (contDiffOn_hubbleRate a) hη
    refine (((((a.hasDerivAt hη).pow 2).const_mul (k ^ 2)).mul hA).neg.div
      (hH.const_mul (κ / 2)) (mul_ne_zero (div_ne_zero hκ two_ne_zero) hH0)).congr_deriv ?_
    have eH : deriv (hubbleRate a) η = hubbleRate a η ^ 2 - κ / 2 * deriv φ₀ η ^ 2 := by
      linear_combination -hb.second η hη
    have eA : deriv A η = κ / 2 * deriv φ₀ η * D η - hubbleRate a η * A η := by
      linear_combination h.momentum η hη
    have ea : deriv a.toFun η = hubbleRate a η * a.toFun η := (div_mul_cancel₀ _ ha).symm
    simp only [curvatureScaleFactor_sq, curvaturePerturbation, smul_eq_mul, Pi.neg_apply,
      Pi.mul_apply, Pi.pow_apply]
    rw [eH, eA, ea]
    push_cast
    field_simp
    ring

/-- A solution of `(b² φ')' + k² b² φ = 0` gives the solution `v = b φ` of the mode equation
`v'' + (k² - b''/b) v = 0`. The converse of `isFluxSolution_of_mode`. -/
theorem isOscillatorSolution_of_flux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ScaleFactor} {I : Set ℝ} {φ π : ℝ → E}
    (h : IsFluxSolutionOn (fun η => b.toFun η ^ 2) (k ^ 2) I φ π) (hI : I ⊆ b.times) :
    IsOscillatorSolutionOn (modeCoefficient b 0 k) I (fun η => b.toFun η • φ η)
      fun η => deriv b.toFun η • φ η + (b.toFun η)⁻¹ • π η := by
  refine ⟨fun η hη => ?_, fun η hη => ?_⟩
  all_goals have h0 := b.ne_zero (hI hη)
  · refine ((b.hasDerivAt (hI hη)).smul (h.hasDerivAt η hη)).congr_deriv ?_
    rw [smul_smul, add_comm]
    congr 2
    field_simp
  · refine (((b.hasDerivAt_deriv (hI hη)).smul (h.hasDerivAt η hη)).add
      (((b.hasDerivAt (hI hη)).inv h0).smul (h.hasDerivAt_flux η hη))).congr_deriv ?_
    simp only [modeCoefficient, Pi.zero_apply, mul_zero, add_zero, Pi.inv_apply,
      smul_smul]
    match_scalars <;> field_simp <;> ring

/-- **The equation of Mukhanov and Sasaki**: `v = a (δφ + φ₀' A/ℋ) = z ℛ` solves
`v'' + (k² - z''/z) v = 0`. -/
theorem IsScalarWaveSolution.mukhanov_sasaki (h : IsScalarWaveSolution a κ V φ₀ k A D)
    (hb : IsRollingBackground a κ V φ₀) :
    let v := fun η => a.toFun η * (D η + deriv φ₀ η * A η / hubbleRate a η)
    IsOscillatorSolutionOn (modeCoefficient (curvatureScaleFactor hb) 0 k) a.times v (deriv v) := by
  intro v
  set b := curvatureScaleFactor hb
  set g := fun η => a.toFun η * deriv φ₀ η / hubbleRate a η with hg
  have hsol := isOscillatorSolution_of_flux (b := b) (h.isFluxSolution_curvature hb)
    (Subset.refl _)
  -- near every time, `v` is `± |z| ℛ` with a fixed sign
  have loc : ∀ η ∈ a.times, ∃ c : ℝ,
      v =ᶠ[𝓝 η] fun s => c * (b.toFun s • curvaturePerturbation a φ₀ A D s) := by
    intro η hη
    have hg0 : ∀ s ∈ a.times, g s ≠ 0 := fun s hs =>
      div_ne_zero (mul_ne_zero (a.ne_zero hs) (hb.rolling s hs)) (hb.hubble_ne s hs)
    have hv : ∀ s ∈ a.times, v s = g s * curvaturePerturbation a φ₀ A D s := fun s hs => by
      have := hb.rolling s hs
      have := hb.hubble_ne s hs
      simp only [v, hg, curvaturePerturbation]
      field_simp
      ring
    have hc : ContinuousAt g η :=
      ((contDiffOn_mukhanovRatio hb).contDiffAt (a.isOpen_times.mem_nhds hη)).continuousAt
    have hnhds := a.isOpen_times.mem_nhds hη
    rcases lt_or_gt_of_ne (hg0 η hη) with hlt | hgt
    · refine ⟨-1, ?_⟩
      filter_upwards [hnhds, hc.eventually_lt_const hlt] with s hs hs0
      change v s = -1 * (|g s| * curvaturePerturbation a φ₀ A D s)
      rw [hv s hs, abs_of_neg hs0]
      ring
    · refine ⟨1, ?_⟩
      filter_upwards [hnhds, hc.eventually_const_lt hgt] with s hs hs0
      change v s = 1 * (|g s| * curvaturePerturbation a φ₀ A D s)
      rw [hv s hs, abs_of_pos hs0, one_mul]
  have hd : ∀ η ∈ a.times, ∀ c : ℝ,
      (v =ᶠ[𝓝 η] fun s => c * (b.toFun s • curvaturePerturbation a φ₀ A D s)) →
      HasDerivAt v (deriv v η) η ∧
        HasDerivAt (deriv v) (-(modeCoefficient b 0 k η) • v η) η := by
    intro η hη c hc
    have h1 : ∀ᶠ s in 𝓝 η, HasDerivAt v (c * (deriv b.toFun s • curvaturePerturbation a φ₀ A D s
        + (b.toFun s)⁻¹ • (-(k ^ 2 * a.toFun s ^ 2 * A s) / (κ / 2 * hubbleRate a s)))) s := by
      filter_upwards [hc.eventuallyEq_nhds, a.isOpen_times.mem_nhds hη] with s hs hs'
      exact ((hsol.hasDerivAt s hs').const_mul c).congr_of_eventuallyEq hs
    have e : deriv v =ᶠ[𝓝 η] fun s => c * (deriv b.toFun s • curvaturePerturbation a φ₀ A D s
        + (b.toFun s)⁻¹ • (-(k ^ 2 * a.toFun s ^ 2 * A s) / (κ / 2 * hubbleRate a s))) :=
      h1.mono fun s hs => hs.deriv
    refine ⟨h1.self_of_nhds.differentiableAt.hasDerivAt,
      (((hsol.hasDerivAt_deriv η hη).const_mul c).congr_of_eventuallyEq e).congr_deriv ?_⟩
    rw [hc.self_of_nhds]
    simp only [smul_eq_mul]
    ring
  exact ⟨fun η hη => (hd η hη _ (loc η hη).choose_spec).1,
    fun η hη => (hd η hη _ (loc η hη).choose_spec).2⟩

/-- **Every solution of the equation of `ℛ` is a perturbation**: for `k ≠ 0` it gives amplitudes
`A = -½ κ φ₀'² ℛ'/(k² ℋ)` and `D = (φ₀'/ℋ) (ℛ - A)` that solve Einstein's equation to first order
and have the curvature perturbation `ℛ`. -/
theorem exists_scalarWaveSolution_of_curvature (hb : IsRollingBackground a κ V φ₀) (hk : k ≠ 0)
    (h : IsFluxSolutionOn (fun η => (curvatureScaleFactor hb).toFun η ^ 2) (k ^ 2) a.times R π) :
    ∃ A D, IsScalarWaveSolution a κ V φ₀ k A D ∧
      EqOn (curvaturePerturbation a φ₀ A D) R a.times ∧
      ∀ η ∈ a.times, A η = -(κ / 2 * deriv φ₀ η ^ 2 * deriv R η) / (k ^ 2 * hubbleRate a η) := by
  have hκ := hb.coupling_ne
  have hf' := hb.smooth.deriv_of_isOpen (m := ∞) a.isOpen_times le_rfl
  have hHs := contDiffOn_hubbleRate a
  obtain ⟨hR, hπ⟩ := h.contDiffOn a.isOpen_times ((curvatureScaleFactor hb).smooth.pow 2)
    fun η hη => pow_ne_zero 2 ((curvatureScaleFactor hb).ne_zero hη)
  set A := fun η => -(κ / 2 * π η * hubbleRate a η) / (a.toFun η ^ 2 * k ^ 2) with hAdef
  set D := fun η => deriv φ₀ η / hubbleRate a η * (R η - A η) with hDdef
  have hA : ContDiffOn ℝ ∞ A a.times :=
    ((contDiffOn_const.mul hπ).mul hHs).neg.div ((a.smooth.pow 2).mul contDiffOn_const)
      fun η hη => mul_ne_zero (pow_ne_zero 2 (a.ne_zero hη)) (pow_ne_zero 2 hk)
  have hD : ContDiffOn ℝ ∞ D a.times := (hf'.div hHs hb.hubble_ne).mul (hR.sub hA)
  -- the momentum equation
  have eH : ∀ η ∈ a.times, deriv (hubbleRate a) η
      = hubbleRate a η ^ 2 - κ / 2 * deriv φ₀ η ^ 2 := fun η hη => by
    linear_combination -hb.second η hη
  have hmom : ∀ η ∈ a.times,
      deriv A η + hubbleRate a η * A η = κ / 2 * deriv φ₀ η * D η := by
    intro η hη
    have hH0 := hb.hubble_ne η hη
    have ha := a.ne_zero hη
    have hdπ := h.hasDerivAt_flux η hη
    have hdA : HasDerivAt A (κ / 2 * deriv φ₀ η ^ 2 / hubbleRate a η * (R η - A η)
        - hubbleRate a η * A η) η := by
      refine (((hdπ.const_mul (κ / 2)).mul (hasDerivAt_of_smooth hHs hη)).neg.div
        (((a.hasDerivAt hη).pow 2).mul_const (k ^ 2))
        (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hk))).congr_deriv ?_
      have ea : deriv a.toFun η = hubbleRate a η * a.toFun η := (div_mul_cancel₀ _ ha).symm
      simp only [hAdef, curvatureScaleFactor_sq, smul_eq_mul, Pi.neg_apply, Pi.mul_apply,
        Pi.pow_apply]
      rw [eH η hη, ea]
      push_cast
      field_simp
      ring
    rw [hdA.deriv]
    simp only [hDdef]
    field_simp
    ring
  -- the derivative of `R`
  have hdR : ∀ η ∈ a.times,
      deriv R η = -(k ^ 2 * hubbleRate a η * A η) / (κ / 2 * deriv φ₀ η ^ 2) := by
    intro η hη
    have := hb.hubble_ne η hη
    have := hb.rolling η hη
    have := a.ne_zero hη
    rw [(h.hasDerivAt η hη).deriv]
    simp only [curvatureScaleFactor_sq, hAdef, smul_eq_mul]
    field_simp
  refine ⟨A, D, ?_, fun η hη => ?_, fun η hη => ?_⟩
  · refine IsScalarWaveSolution.of_momentum_energy hb.toIsScalarBackground hκ hb.rolling hA hD
      hmom fun η hη => ?_
    have hH0 := hb.hubble_ne η hη
    have hf0 := hb.rolling η hη
    have hdD := (((hasDerivAt_of_smooth hf' hη).div (hasDerivAt_of_smooth hHs hη) hH0).mul
      ((hasDerivAt_of_smooth hR hη).sub (hasDerivAt_of_smooth hA hη))).deriv
    have ef : deriv (deriv φ₀) η = -(2 * hubbleRate a η * deriv φ₀ η)
        - a.toFun η ^ 2 * deriv V (φ₀ η) := by
      linear_combination hb.toIsScalarBackground.field_equation hκ hη hf0
    have eA : deriv A η = κ / 2 * deriv φ₀ η * D η - hubbleRate a η * A η := by
      linear_combination hmom η hη
    have eR : R η = A η + hubbleRate a η / deriv φ₀ η * D η := by
      simp only [hDdef]
      field_simp
      ring
    change deriv D η = _ at hdD
    simp only [Pi.div_apply, Pi.sub_apply] at hdD
    rw [hdD, ef, eH η hη, eA, hdR η hη, eR]
    field_simp
    ring
  · have := hb.hubble_ne η hη
    have := hb.rolling η hη
    simp only [curvaturePerturbation, hDdef]
    field_simp
    ring
  · have := hb.hubble_ne η hη
    have := hb.rolling η hη
    rw [hdR η hη]
    field_simp

/-- **A long wave freezes**: if `|z|²` satisfies the integrability condition of
`IsFrozenCoefficient`, then `ℛ` has a limit for `η → 0⁻`. -/
theorem IsScalarWaveSolution.exists_tendsto_curvature (h : IsScalarWaveSolution a κ V φ₀ k A D)
    (hb : IsRollingBackground a κ V φ₀) {x₁ : ℝ}
    (hz : IsFrozenCoefficient (fun η => (curvatureScaleFactor hb).toFun η ^ 2) x₁)
    (hsub : Ico x₁ 0 ⊆ a.times) :
    ∃ L, Tendsto (curvaturePerturbation a φ₀ A D) (𝓝[<] 0) (𝓝 L) :=
  ((h.isFluxSolution_curvature hb).mono hsub).exists_tendsto hz

/-- **The limit of the curvature perturbation of a normalized mode is not zero**: `v = z ℛ`. -/
theorem exists_tendsto_curvature_mode_ne_zero (hb : IsRollingBackground a κ V φ₀) {x₁ : ℝ}
    (hz : IsFrozenCoefficient (fun η => (curvatureScaleFactor hb).toFun η ^ 2) x₁)
    (hsub : Ico x₁ 0 ⊆ a.times) {u v : ℝ → ℂ}
    (h : IsOscillatorSolutionOn (modeCoefficient (curvatureScaleFactor hb) 0 k) (Ico x₁ 0) u v)
    (hW : modeWronskian u v x₁ = Complex.I) :
    ∃ L ≠ 0, Tendsto (fun η => u η / (curvatureScaleFactor hb).toFun η) (𝓝[<] 0) (𝓝 L) :=
  exists_tendsto_mode_ne_zero hz hsub h hW

end PhysicsMath.Relativity.Cosmology
