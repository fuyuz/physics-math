module

public import PhysicsMath.Relativity.Cosmology.Fluctuations.DeSitterModes
public import PhysicsMath.Relativity.Cosmology.Fluctuations.Freezing
public import PhysicsMath.Relativity.Cosmology.Fluctuations.WaveMetric
public import PhysicsMath.Relativity.Cosmology.Friedmann
public import PhysicsMath.Relativity.GravitationalWaves.Polarizations

/-!
# Gravitational waves in an expanding universe

The wave `g_ε = a(η)² diag(1, -e^(εh), -e^(-εh), -1)` with the matter of the background, a perfect
fluid at rest in the coordinates with the unchanged energy density `ρ(η)` and pressure `p(η)`.
If `g_0` solves Einstein's equation, then to first order in `ε` the equation says

`ḧ + 2 ℋ ḣ - ∂_z² h = 0`:

a gravitational wave is a scalar field without mass (Lifshitz; Grishchuk). With the action
`(1/4κ) ∫ a² (ḣ² - h'²)` the field `φ = h/√(2κ)` is normalized like the field of
`FieldEquation.lean`, and in de Sitter spacetime the spectrum of `h_ij h_ij`, summed over both
polarizations, is `2 κ H²/π²`: it measures the energy density of inflation.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`).

## Inputs
The form of the metric and the matter. The action `(1/4κ) ∫ a² (ḣ² - h'²)` of the waves, which
fixes the normalization of the quantum fluctuations; that it is the second order of the action of
gravity is not proved here. The quantization of its modes as in `ModeOscillator.lean` and the
vacuum of the short waves.

## Approximations
The field equation is the first order in the amplitude; the Einstein tensor
(`WaveMetric.lean`) is exact. The spectrum is that of the linear theory, without the reaction of
the waves on the expansion.

## Main definitions
- `waveFluid`, `waveResidual`: `G - Λ g - κ T`
- `tensorSpectrum`

## Main results
- `hasDerivAt_waveResidual`: the first order of `G - Λ g - κ T` is `diag(0, W/2, -W/2, 0)` with
  `W = ḧ + 2 ℋ ḣ - h''`
- `firstOrder_einsteinEquation_waveMetric_iff`
- `fieldLagrangian_wave`, `fieldOperator_wave`
- `tensorSpectrum_deSitter`, `tensorSpectrum_deSitter_energyDensity`

## Not covered
The field equation of the polarization `×`, which is that of `+` turned by `45°`; other wave
vectors than along `z`; the coupling of the waves to anisotropic stresses of the matter.

## References
- E. Lifshitz, *On the gravitational stability of the expanding universe*, J. Phys. (USSR) 10, 116
  (1946)
- A. A. Starobinsky, *Dynamics of phase transition in the new inflationary universe scenario and
  generation of perturbations*, Phys. Lett. B 117, 175 (1982)
- V. A. Rubakov, M. V. Sazhin, A. V. Veryaskin, *Graviton creation in the inflationary universe
  and the grand unification scale*, Phys. Lett. B 115, 189 (1982)
- L. F. Abbott, M. B. Wise, *Constraints on generalized inflationary cosmologies*, Nucl. Phys. B
  244, 541 (1984)
-/

@[expose] public section

open scoped ContDiff Topology Matrix Real
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General PhysicsMath.Relativity.GravitationalWaves

namespace PhysicsMath.Relativity.Cosmology

variable (a : ScaleFactor) (h : ℝ → ℝ → ℝ)

/-- The **wave operator** `ḧ + 2 ℋ ḣ - ∂_z² h` of an expanding universe. -/
noncomputable def waveEquationLHS (η z : ℝ) : ℝ :=
  timeDeriv (timeDeriv h) η z + 2 * hubbleRate a η * timeDeriv h η z
    - spaceDeriv (spaceDeriv h) η z

/-- The matter of the background: a perfect fluid at rest in the coordinates, with the energy
density `ρ(η)`, the pressure `p(η)` and the velocity `u = (1/a, 0, 0, 0)`. -/
noncomputable def waveFluid (g : ChartMetric 4) (ρ pr : ℝ → ℝ) (y : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  perfectFluid g (ρ (y 0)) (pr (y 0)) (Pi.single 0 (a.toFun (y 0))⁻¹) y

variable {a h}

/-- The wave of amplitude `ε h` is smooth. -/
theorem contDiffOn_smul_wave
    (hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => h p.1 p.2) (a.times ×ˢ univ)) (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ε * h p.1 p.2) (a.times ×ˢ univ) :=
  contDiffOn_const.mul hh

/-- **The residual of Einstein's equation** `G - Λ g - κ T` for the wave of amplitude `ε h`. -/
noncomputable def waveResidual
    (hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => h p.1 p.2) (a.times ×ˢ univ)) (Λ κ : ℝ)
    (ρ pr : ℝ → ℝ) (ε : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let g := waveMetric a (fun η z => ε * h η z) (contDiffOn_smul_wave hh ε)
  g.einstein y - Λ • g.toFun y - κ • waveFluid a g ρ pr y

variable {Λ κ : ℝ} {ρ pr : ℝ → ℝ} {y : Fin 4 → ℝ}
  {hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => h p.1 p.2) (a.times ×ˢ univ)}

private theorem waveFluid_eq (hy : y ∈ conformalDomain a) (ε : ℝ) :
    waveFluid a (waveMetric a (fun η z => ε * h η z) (contDiffOn_smul_wave hh ε)) ρ pr y
      = Matrix.diagonal fun i => if i = 0 then ρ (y 0) * a.toFun (y 0) ^ 2
        else -pr (y 0) * waveDiagonal a (fun η z => ε * h η z) i y := by
  have h0 := a.ne_zero hy
  set g := waveMetric a (fun η z => ε * h η z) (contDiffOn_smul_wave hh ε)
  have hg : g.toFun y = Matrix.diagonal fun i => waveDiagonal a (fun η z => ε * h η z) i y := rfl
  have h00 : waveDiagonal a (fun η z => ε * h η z) 0 y = a.toFun (y 0) ^ 2 := by
    simp [waveDiagonal, conformalDiagonal, plusSign]
  have hu : g.toFun y *ᵥ Pi.single 0 (a.toFun (y 0))⁻¹ = Pi.single 0 (a.toFun (y 0)) := by
    rw [hg]
    ext i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i = 0
    · subst hi
      rw [Pi.single_eq_same, Pi.single_eq_same, h00]
      field_simp
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, mul_zero]
  rw [waveFluid, perfectFluid, hu, hg]
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · subst hi
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.single_eq_same,
        Matrix.diagonal_apply_eq, h00, smul_eq_mul, ↓reduceIte]
      ring
    · simp [Matrix.vecMulVec_apply, hi]
  · have h1 : (Pi.single 0 (a.toFun (y 0)) : Fin 4 → ℝ) i
        * (Pi.single 0 (a.toFun (y 0)) : Fin 4 → ℝ) j = 0 := by
      by_cases hi : i = 0
      · subst hi
        rw [Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
      · rw [Pi.single_eq_of_ne hi, zero_mul]
    simp [Matrix.vecMulVec_apply, hij, h1]

private theorem timeDeriv_smul (ε : ℝ) (f : ℝ → ℝ → ℝ) :
    timeDeriv (fun η z => ε * f η z) = fun η z => ε * timeDeriv f η z := by
  funext η z
  exact deriv_const_mul_field _

private theorem spaceDeriv_smul (ε : ℝ) (f : ℝ → ℝ → ℝ) :
    spaceDeriv (fun η z => ε * f η z) = fun η z => ε * spaceDeriv f η z := by
  funext η z
  exact deriv_const_mul_field _

/-- **The first order of Einstein's equation.** If the universe without the wave solves the
equation, then the derivative of `G - Λ g - κ T` in the amplitude is `diag(0, W/2, -W/2, 0)` with
`W = ḧ + 2 ℋ ḣ - ∂_z² h`. -/
theorem hasDerivAt_waveResidual
    (hb : SatisfiesEinsteinEquation
      (waveMetric a (fun η z => 0 * h η z) (contDiffOn_smul_wave hh 0)) Λ κ
      (waveFluid a (waveMetric a (fun η z => 0 * h η z) (contDiffOn_smul_wave hh 0)) ρ pr))
    (hy : y ∈ conformalDomain a) (b d : Fin 4) :
    HasDerivAt (fun ε => waveResidual hh Λ κ ρ pr ε y b d)
      (Matrix.diagonal ![0, waveEquationLHS a h (y 0) (y 3) / 2,
        -(waveEquationLHS a h (y 0) (y 3) / 2), 0] b d) 0 := by
  set p := hubbleRate a (y 0) with hp
  set q := -(2 * deriv (hubbleRate a) (y 0) + p ^ 2) with hq
  set A := a.toFun (y 0) with hA
  set ht := timeDeriv h (y 0) (y 3) with hht
  set hz := spaceDeriv h (y 0) (y 3) with hhz
  set w := waveEquationLHS a h (y 0) (y 3) with hw
  set E := fun ε : ℝ => Real.exp (ε * h (y 0) (y 3)) with hE
  -- the residual in closed form
  have key : ∀ ε, waveResidual hh Λ κ ρ pr ε y
      = !![3 * p ^ 2 - Λ * A ^ 2 - κ * ρ (y 0) * A ^ 2 - ε ^ 2 * (ht ^ 2 + hz ^ 2) / 4, 0, 0,
            -(ε ^ 2 * (ht * hz)) / 2;
          0, E ε * (q + Λ * A ^ 2 - κ * pr (y 0) * A ^ 2 + ε * w / 2
            + ε ^ 2 * (hz ^ 2 - ht ^ 2) / 4), 0, 0;
          0, 0, (E ε)⁻¹ * (q + Λ * A ^ 2 - κ * pr (y 0) * A ^ 2 - ε * w / 2
            + ε ^ 2 * (hz ^ 2 - ht ^ 2) / 4), 0;
          -(ε ^ 2 * (ht * hz)) / 2, 0, 0,
            q + Λ * A ^ 2 - κ * pr (y 0) * A ^ 2 - ε ^ 2 * (ht ^ 2 + hz ^ 2) / 4] := by
    intro ε
    have hg : (waveMetric a (fun η z => ε * h η z) (contDiffOn_smul_wave hh ε)).toFun y
        = Matrix.diagonal fun i => waveDiagonal a (fun η z => ε * h η z) i y := rfl
    dsimp only [waveResidual]
    rw [einstein_waveMetric hy, waveFluid_eq (hh := hh) hy, hg, timeDeriv_smul,
      spaceDeriv_smul, timeDeriv_smul, spaceDeriv_smul]
    have hw' : w = timeDeriv (timeDeriv h) (y 0) (y 3) + 2 * p * ht
        - spaceDeriv (spaceDeriv h) (y 0) (y 3) := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [waveDiagonal, conformalDiagonal, plusSign, Real.exp_neg, E, ← hp, ← hA, ← hht,
        ← hhz, hq, hw'] <;> ring
  -- the background equations
  have hbg := hb y hy
  have h0 : waveResidual hh Λ κ ρ pr 0 y = 0 := by
    dsimp only [waveResidual]
    rw [hbg, sub_self]
  rw [key] at h0
  have b0 := congrFun (congrFun h0 0) 0
  have b3 := congrFun (congrFun h0 3) 3
  simp at b0 b3
  have e0 : 3 * p ^ 2 - Λ * A ^ 2 - κ * ρ (y 0) * A ^ 2 = 0 := by linear_combination b0
  have e3 : q + Λ * A ^ 2 - κ * pr (y 0) * A ^ 2 = 0 := by linear_combination b3
  have hfun : (fun ε => waveResidual hh Λ κ ρ pr ε y b d) = fun ε =>
      !![-(ε ^ 2 * (ht ^ 2 + hz ^ 2) / 4), 0, 0, -(ε ^ 2 * (ht * hz)) / 2;
        0, E ε * (ε * w / 2 + ε ^ 2 * (hz ^ 2 - ht ^ 2) / 4), 0, 0;
        0, 0, (E ε)⁻¹ * (-(ε * w / 2) + ε ^ 2 * (hz ^ 2 - ht ^ 2) / 4), 0;
        -(ε ^ 2 * (ht * hz)) / 2, 0, 0, -(ε ^ 2 * (ht ^ 2 + hz ^ 2) / 4)] b d := by
    funext ε
    simp only [key, e0, e3, zero_sub, zero_add]
  rw [hfun]
  have hsq : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => ε ^ 2 * c) 0 0 := fun c => by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
  have hlin : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => ε * w / 2 + ε ^ 2 * c / 4) (w / 2) 0 :=
    fun c => by
      refine ((((hasDerivAt_id (0 : ℝ)).mul_const w).div_const 2).add
        ((hsq c).div_const 4)).congr_deriv ?_
      ring
  have hlin' : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => -(ε * w / 2) + ε ^ 2 * c / 4) (-(w / 2)) 0 :=
    fun c => by
      refine ((((hasDerivAt_id (0 : ℝ)).mul_const w).div_const 2).neg.add
        ((hsq c).div_const 4)).congr_deriv ?_
      ring
  have hEd : HasDerivAt E (h (y 0) (y 3)) 0 := by
    simpa [hE] using ((hasDerivAt_id (0 : ℝ)).mul_const (h (y 0) (y 3))).exp
  have hE0 : E 0 = 1 := by simp [hE]
  have d11 : HasDerivAt (fun ε => E ε * (ε * w / 2 + ε ^ 2 * (hz ^ 2 - ht ^ 2) / 4)) (w / 2)
      0 := by
    refine (hEd.mul (hlin _)).congr_deriv ?_
    rw [hE0]
    ring
  have d22 : HasDerivAt (fun ε => (E ε)⁻¹ * (-(ε * w / 2) + ε ^ 2 * (hz ^ 2 - ht ^ 2) / 4))
      (-(w / 2)) 0 := by
    refine ((hEd.fun_inv (Real.exp_ne_zero _)).mul (hlin' _)).congr_deriv ?_
    rw [hE0]
    ring
  fin_cases b <;> fin_cases d <;> simp <;> first
    | exact hasDerivAt_const _ _
    | exact d11
    | exact d22
    | simpa using ((hsq (ht ^ 2 + hz ^ 2)).div_const 4).fun_neg
    | simpa using ((hsq (ht * hz)).fun_neg).div_const 2

/-- **Einstein's equation to first order in the amplitude** holds exactly if
`ḧ + 2 ℋ ḣ - ∂_z² h = 0`. -/
theorem firstOrder_einsteinEquation_waveMetric_iff
    (hb : SatisfiesEinsteinEquation
      (waveMetric a (fun η z => 0 * h η z) (contDiffOn_smul_wave hh 0)) Λ κ
      (waveFluid a (waveMetric a (fun η z => 0 * h η z) (contDiffOn_smul_wave hh 0)) ρ pr)) :
    (∀ y ∈ conformalDomain a, ∀ b d,
        HasDerivAt (fun ε => waveResidual hh Λ κ ρ pr ε y b d) 0 0)
      ↔ ∀ η ∈ a.times, ∀ z, waveEquationLHS a h η z = 0 := by
  constructor
  · intro H η hη z
    have hy : (![η, 0, 0, z] : Fin 4 → ℝ) ∈ conformalDomain a := hη
    have := (hasDerivAt_waveResidual hb hy 1 1).unique (H _ hy 1 1)
    simpa using this
  · intro H y hy b d
    refine (hasDerivAt_waveResidual hb hy b d).congr_deriv ?_
    rw [H _ hy]
    fin_cases b <;> fin_cases d <;> simp

/-- **The background equations are satisfiable**: de Sitter spacetime with `Λ = 3 H²` and no
matter. -/
theorem satisfiesEinsteinEquation_waveMetric_deSitter {H κ : ℝ} (hH : 0 < H) :
    SatisfiesEinsteinEquation (waveMetric (deSitterScaleFactor H hH) (fun _ _ => 0)
      contDiffOn_const) (3 * H ^ 2) κ (fun _ => 0) := by
  have h0 : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℝ))
      ((deSitterScaleFactor H hH).times ×ˢ univ) := contDiffOn_const
  intro y hy
  have hη : y 0 < 0 := hy
  have ht : timeDeriv (fun _ _ => 0) = fun _ _ => 0 := by
    funext s t
    rw [timeDeriv, deriv_const]
  have hz : spaceDeriv (fun _ _ => 0) = fun _ _ => 0 := by
    funext s t
    rw [spaceDeriv, deriv_const]
  -- `ℋ = -1/η`
  have hp : ∀ s < 0, hubbleRate (deSitterScaleFactor H hH) s = -s⁻¹ := by
    intro s hs
    have d : HasDerivAt (fun η => -(H * η)⁻¹) (H⁻¹ * (s ^ 2)⁻¹) s := by
      have e : (fun η : ℝ => -(H * η)⁻¹) = fun η => -H⁻¹ * η⁻¹ := funext fun η => by
        rw [mul_inv, neg_mul]
      rw [e]
      refine ((hasDerivAt_inv hs.ne).const_mul (-H⁻¹)).congr_deriv ?_
      ring
    change deriv (fun η => -(H * η)⁻¹) s / -(H * s)⁻¹ = -s⁻¹
    rw [d.deriv]
    have := hs.ne
    have := hH.ne'
    field_simp
  have hp' : deriv (hubbleRate (deSitterScaleFactor H hH)) (y 0) = (y 0 ^ 2)⁻¹ := by
    have he : hubbleRate (deSitterScaleFactor H hH) =ᶠ[𝓝 (y 0)] fun s => -s⁻¹ :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hη) fun s hs => hp s hs
    rw [he.deriv_eq, deriv.fun_neg, deriv_inv, neg_neg]
  have hg : (waveMetric (deSitterScaleFactor H hH) (fun _ _ => 0) h0).toFun y
      = Matrix.diagonal fun i => waveDiagonal (deSitterScaleFactor H hH) (fun _ _ => 0) i y := rfl
  have hA : (deSitterScaleFactor H hH).toFun (y 0) = -(H * y 0)⁻¹ := rfl
  rw [einstein_waveMetric hy, hg, hp _ hη, hp', smul_zero]
  have := hη.ne
  have := hH.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [waveDiagonal, conformalDiagonal, plusSign, hA, ht, hz] <;> field_simp <;> ring

/-- **The action of a gravitational wave** `(1/4κ) a² (ḣ² - h'²)` is that of the massless scalar
field `φ = h/√(2κ)`. -/
theorem fieldLagrangian_wave
    (hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => h p.1 p.2) (a.times ×ˢ univ)) (hκ : 0 < κ)
    (hy : y ∈ conformalDomain a) :
    fieldLagrangian a 0 (fun z => h (z 0) (z 3) / √(2 * κ)) y
      = a.toFun (y 0) ^ 2 * (timeDeriv h (y 0) (y 3) ^ 2 - spaceDeriv h (y 0) (y 3) ^ 2)
        / (4 * κ) := by
  obtain ⟨⟨hd, ht, hz⟩, -, -⟩ := planeFunction_derivatives (z := y 3) hh hy
  have hs : √(2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  have hs0 : √(2 * κ) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  have hp : ∀ i, partialDeriv i (fun z : Fin 4 → ℝ => h (z 0) (z 3) / √(2 * κ)) y
      = ![timeDeriv h (y 0) (y 3) / √(2 * κ), 0, 0,
        spaceDeriv h (y 0) (y 3) / √(2 * κ)] i := fun i =>
    partialDeriv_planeFunction (f := fun s t => h s t / √(2 * κ))
      (by simp only [div_eq_mul_inv]; exact hd.mul_const _) (ht.div_const _) (hz.div_const _) i
  rw [volumeDensity_mul_scalarLagrangian hy]
  simp only [hp, Fin.sum_univ_three, Pi.zero_apply]
  change a.toFun (y 0) ^ 2 * ((timeDeriv h (y 0) (y 3) / √(2 * κ)) ^ 2
      - ((0 : ℝ) ^ 2 + 0 ^ 2 + (spaceDeriv h (y 0) (y 3) / √(2 * κ)) ^ 2)) / 2
    - a.toFun (y 0) ^ 4 * 0 * (h (y 0) (y 3) / √(2 * κ)) ^ 2 / 2 = _
  rw [div_pow, div_pow, hs]
  have := hκ.ne'
  field_simp
  ring

/-- **The field equation of the action** of the wave is the first order of Einstein's equation:
`E (h/√(2κ)) = a² (ḧ + 2 ℋ ḣ - h'')/√(2κ)`. -/
theorem fieldOperator_wave
    (hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => h p.1 p.2) (a.times ×ˢ univ))
    (hy : y ∈ conformalDomain a) :
    fieldOperator a 0 (fun z => h (z 0) (z 3) / √(2 * κ)) y
      = a.toFun (y 0) ^ 2 * waveEquationLHS a h (y 0) (y 3) / √(2 * κ) := by
  set φ : (Fin 4 → ℝ) → ℝ := fun z => h (z 0) (z 3) / √(2 * κ) with hφdef
  have hopen := isOpen_conformalDomain a
  have hφ : ContDiffOn ℝ ∞ φ (conformalDomain a) :=
    (contDiffOn_planeFunction hh).div_const _
  have hp : ∀ z ∈ conformalDomain a, ∀ i, partialDeriv i φ z
      = ![timeDeriv h (z 0) (z 3) / √(2 * κ), 0, 0,
        spaceDeriv h (z 0) (z 3) / √(2 * κ)] i := by
    intro z hz i
    obtain ⟨⟨hd, ht, hz'⟩, -, -⟩ := planeFunction_derivatives (z := z 3) hh hz
    exact partialDeriv_planeFunction (f := fun s t => h s t / √(2 * κ))
      (by simp only [div_eq_mul_inv]; exact hd.mul_const _) (ht.div_const _) (hz'.div_const _) i
  obtain ⟨-, ⟨d1, t1, z1⟩, ⟨d2, t2, z2⟩⟩ := planeFunction_derivatives (z := y 3) hh hy
  have h00 : partialDeriv 0 (partialDeriv 0 φ) y
      = timeDeriv (timeDeriv h) (y 0) (y 3) / √(2 * κ) := by
    have e : partialDeriv 0 φ =ᶠ[𝓝 y] fun z => timeDeriv h (z 0) (z 3) / √(2 * κ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun z hz => by
        rw [hp z hz]
        rfl
    rw [partialDeriv_congr e]
    exact partialDeriv_planeFunction (f := fun s t => timeDeriv h s t / √(2 * κ))
      (by simp only [div_eq_mul_inv]; exact d1.mul_const _) (t1.div_const _) (z1.div_const _) 0
  have h11 : ∀ i : Fin 4, i = 1 ∨ i = 2 → partialDeriv i (partialDeriv i φ) y = 0 := by
    intro i hi
    have e : partialDeriv i φ =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun z hz => by
        rw [hp z hz]
        rcases hi with rfl | rfl <;> rfl
    rw [partialDeriv_congr e, partialDeriv_const]
  have h33 : partialDeriv 3 (partialDeriv 3 φ) y
      = spaceDeriv (spaceDeriv h) (y 0) (y 3) / √(2 * κ) := by
    have e : partialDeriv 3 φ =ᶠ[𝓝 y] fun z => spaceDeriv h (z 0) (z 3) / √(2 * κ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun z hz => by
        rw [hp z hz]
        rfl
    rw [partialDeriv_congr e]
    exact partialDeriv_planeFunction (f := fun s t => spaceDeriv h s t / √(2 * κ))
      (by simp only [div_eq_mul_inv]; exact d2.mul_const _) (t2.div_const _) (z2.div_const _) 3
  have hL : spatialLaplacian (n := 3) φ y
      = spaceDeriv (spaceDeriv h) (y 0) (y 3) / √(2 * κ) := by
    rw [spatialLaplacian, Fin.sum_univ_three]
    change partialDeriv 1 (partialDeriv 1 φ) y + partialDeriv 2 (partialDeriv 2 φ) y
      + partialDeriv 3 (partialDeriv 3 φ) y = _
    rw [h11 1 (Or.inl rfl), h11 2 (Or.inr rfl), h33, zero_add, zero_add]
  rw [fieldOperator_eq hφ hy, h00, hL, hp y hy, waveEquationLHS, Pi.zero_apply, mul_zero,
    zero_mul, add_zero]
  simp only [Matrix.cons_val_zero]
  ring

/-- The polarization tensors `e₊` and `e_×`. -/
def waveTensor : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := ![plusPolarization, crossPolarization]

/-- **The spectrum of `h_ij h_ij`** for two polarizations `h = Σ h_P e_P`, each of which is
`h_P = √(2κ) φ_P` with a massless field `φ_P` in the mode `u`. -/
noncomputable def tensorSpectrum (κ : ℝ) (a : ScaleFactor) (u : ℝ → ℂ) (k η : ℝ) : ℝ :=
  ∑ P : Fin 2, (∑ i, ∑ j, waveTensor P i j ^ 2)
    * fluctuationSpectrum a (fun s => √(2 * κ) * u s) k η

theorem tensorSpectrum_eq {κ : ℝ} (hκ : 0 ≤ κ) (a : ScaleFactor) (u : ℝ → ℂ) (k η : ℝ) :
    tensorSpectrum κ a u k η = 8 * κ * fluctuationSpectrum a u k η := by
  have h1 : ∀ P : Fin 2, ∑ i, ∑ j, waveTensor P i j ^ 2 = 2 := by
    intro P
    fin_cases P <;> simp [waveTensor, plusPolarization, crossPolarization, Fin.sum_univ_four] <;>
      norm_num
  have h2 : fluctuationSpectrum a (fun s => √(2 * κ) * u s) k η
      = 2 * κ * fluctuationSpectrum a u k η := by
    rw [fluctuationSpectrum, fluctuationSpectrum, mul_div_assoc, Complex.normSq_mul,
      Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]
    ring
  simp only [tensorSpectrum, h1, h2, Fin.sum_univ_two]
  ring

/-- **The spectrum of gravitational waves from de Sitter spacetime** tends to `2 κ H²/π²`, the
same for all wave numbers (Starobinsky; Rubakov, Sazhin, Veryaskin). -/
theorem tensorSpectrum_deSitter {H k κ : ℝ} (hH : 0 < H) (hk : 0 < k) (hκ : 0 ≤ κ) :
    Tendsto (tensorSpectrum κ (deSitterScaleFactor H hH) (bunchDavies k) k) (𝓝[<] 0)
      (𝓝 (2 * κ * H ^ 2 / π ^ 2)) := by
  have h := (tendsto_fluctuationSpectrum_deSitter hH hk).const_mul (8 * κ)
  have e : 8 * κ * (H / (2 * π)) ^ 2 = 2 * κ * H ^ 2 / π ^ 2 := by ring
  rw [e] at h
  exact h.congr fun η => (tensorSpectrum_eq hκ _ _ _ _).symm

/-- **The waves measure the energy density of inflation**: with `3 H² = κ ρ` the spectrum tends to
`2 κ² ρ/(3 π²)`. -/
theorem tensorSpectrum_deSitter_energyDensity {H k κ ρ : ℝ} (hH : 0 < H) (hk : 0 < k)
    (hκ : 0 ≤ κ) (hρ : 3 * H ^ 2 = κ * ρ) :
    Tendsto (tensorSpectrum κ (deSitterScaleFactor H hH) (bunchDavies k) k) (𝓝[<] 0)
      (𝓝 (2 * κ ^ 2 * ρ / (3 * π ^ 2))) := by
  have e : 2 * κ ^ 2 * ρ / (3 * π ^ 2) = 2 * κ * H ^ 2 / π ^ 2 := by
    have : 2 * κ ^ 2 * ρ = 2 * κ * (κ * ρ) := by ring
    rw [this, ← hρ]
    ring
  rw [e]
  exact tensorSpectrum_deSitter hH hk hκ

/-- **The mode of a wave**: if `u'' + (k² - a''/a) u = 0` then `f = u/a` solves
`(a² f')' + k² a² f = 0`, so `h = √(2κ) f cos (k z)` obeys the wave equation. -/
theorem waveEquationLHS_mode {k κ : ℝ} {u : ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u a.times)
    (hmode : ∀ η ∈ a.times, deriv (deriv u) η + modeCoefficient a 0 k η * u η = 0)
    {η : ℝ} (hη : η ∈ a.times) (z : ℝ) :
    waveEquationLHS a (fun η z => √(2 * κ) * (u η / a.toFun η) * Real.cos (k * z)) η z = 0 := by
  set f : ℝ → ℝ := fun s => u s / a.toFun s with hf
  have hfs : ContDiffOn ℝ ∞ f a.times := hu.div a.smooth fun s hs => a.ne_zero hs
  have hud : ∀ s ∈ a.times, DifferentiableAt ℝ u s := fun s hs =>
    (hu.contDiffAt (a.isOpen_times.mem_nhds hs)).differentiableAt (by simp)
  have hfd : ∀ s ∈ a.times, HasDerivAt f (deriv f s) s := fun s hs =>
    ((hfs.contDiffAt (a.isOpen_times.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hfdd : HasDerivAt (deriv f) (deriv (deriv f) η) η :=
    (((hfs.deriv_of_isOpen (m := ∞) a.isOpen_times (by simp)).contDiffAt
      (a.isOpen_times.mem_nhds hη)).differentiableAt (by simp)).hasDerivAt
  -- the equation of `f`
  have hflux : ∀ s ∈ a.times, a.toFun s ^ 2 * deriv f s
      = a.toFun s * deriv u s - deriv a.toFun s * u s := by
    intro s hs
    have h0 := a.ne_zero hs
    rw [((hud s hs).hasDerivAt.fun_div (a.hasDerivAt hs) h0).deriv]
    field_simp
  have hud2 : HasDerivAt (deriv u) (deriv (deriv u) η) η :=
    (((hu.deriv_of_isOpen (m := ∞) a.isOpen_times (by simp)).contDiffAt
      (a.isOpen_times.mem_nhds hη)).differentiableAt (by simp)).hasDerivAt
  have h1 : HasDerivAt (fun s => a.toFun s ^ 2 * deriv f s)
      (a.toFun η * deriv (deriv u) η - deriv (deriv a.toFun) η * u η) η := by
    have h2 := ((a.hasDerivAt hη).fun_mul hud2).fun_sub
      ((a.hasDerivAt_deriv hη).fun_mul (hud η hη).hasDerivAt)
    refine (h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (a.isOpen_times.mem_nhds hη)
      hflux)).congr_deriv ?_
    ring
  have h3 := h1.unique (((a.hasDerivAt hη).fun_pow 2).fun_mul hfdd)
  have h0 := a.ne_zero hη
  have eq : deriv (deriv f) η + 2 * hubbleRate a η * deriv f η + k ^ 2 * f η = 0 := by
    have hm := hmode η hη
    rw [modeCoefficient, Pi.zero_apply, mul_zero, add_zero] at hm
    have key : a.toFun η ^ 2
        * (deriv (deriv f) η + 2 * hubbleRate a η * deriv f η + k ^ 2 * f η) = 0 := by
      have e : deriv (deriv u) η
          = -(k ^ 2 - deriv (deriv a.toFun) η / a.toFun η) * u η := by linear_combination hm
      rw [e] at h3
      rw [hubbleRate, hf]
      simp only [hf] at h3
      push_cast at h3
      field_simp at h3 ⊢
      linear_combination -h3
    exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero 2 h0)
  -- the derivatives of the wave
  set c := √(2 * κ) with hc
  have t1 : ∀ s ∈ a.times, ∀ x, timeDeriv (fun η z => c * f η * Real.cos (k * z)) s x
      = c * deriv f s * Real.cos (k * x) := fun s hs x =>
    (((hfd s hs).const_mul c).mul_const _).deriv
  have t2 : timeDeriv (timeDeriv fun η z => c * f η * Real.cos (k * z)) η z
      = c * deriv (deriv f) η * Real.cos (k * z) := by
    have he : (fun s => timeDeriv (fun η z => c * f η * Real.cos (k * z)) s z)
        =ᶠ[𝓝 η] fun s => c * deriv f s * Real.cos (k * z) :=
      Filter.eventuallyEq_of_mem (a.isOpen_times.mem_nhds hη) fun s hs => t1 s hs z
    exact he.deriv_eq.trans ((hfdd.const_mul c).mul_const _).deriv
  have hk : ∀ x, HasDerivAt (fun z => k * z) k x := fun x => by
    simpa using (hasDerivAt_id x).const_mul k
  have z1 : spaceDeriv (fun η z => c * f η * Real.cos (k * z))
      = fun s x => c * f s * (-Real.sin (k * x) * k) := by
    funext s x
    exact ((hk x).cos.const_mul _).deriv
  have z2 : spaceDeriv (spaceDeriv fun η z => c * f η * Real.cos (k * z)) η z
      = c * f η * (-(Real.cos (k * z) * k) * k) := by
    rw [z1]
    exact ((((hk z).sin.neg).mul_const k).const_mul _).deriv
  change waveEquationLHS a (fun η z => c * f η * Real.cos (k * z)) η z = 0
  rw [waveEquationLHS, t2, t1 η hη z, z2]
  linear_combination (c * Real.cos (k * z)) * eq

end PhysicsMath.Relativity.Cosmology
