module

public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.BerryCurvature
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.Examples.RotatingField

/-!
# The magnetic monopole at a crossing of two levels

A spin 1/2 in a magnetic field with the direction `(θ, φ)`, the Hamiltonian of
`RotatingField.lean` with the azimuth `φ = 2πs`. The flux of the Berry curvature of the upper level
through the cap `θ ≤ θ₀` is Berry's phase `-π (1 - cos θ₀)` of the loop that bounds it, and through
the whole sphere of directions it is `-2π`, for the lower level `+2π`: the curvature is the field
of a magnetic monopole of charge `∓ 1/2` at the point `B = 0` of the parameter space, where the two
levels cross.

## Physical assumptions
None beyond the description of the system.

## Main results
- `integral_flatCurvature_upper`, `integral_flatCurvature_lower`: the flux through a cap
- `integral_flatCurvature_upper_sphere`, `integral_flatCurvature_lower_sphere`: **the monopole**

## References
- M. V. Berry, *Quantal phase factors accompanying adiabatic changes*, Proc. R. Soc. Lond. A
  **392**, 45 (1984)
-/

@[expose] public section

open Set InnerProductSpace intervalIntegral
open scoped InnerProductSpace Real

namespace PhysicsMath.QuantumMechanics.AdiabaticTheorem.RotatingField

open PhysicsMath.QuantumMechanics.Foundations.SpinHalf

/-- The eigenvector of the upper level at the field direction with the polar angle `q.1` and the
azimuth `q.2`. -/
noncomputable def upperSphere (q : ℝ × ℝ) : Spinor := upper q.1 (q.2 / (2 * π))

/-- The eigenvector of the lower level at the field direction `(θ, φ) = q`. -/
noncomputable def lowerSphere (q : ℝ × ℝ) : Spinor := lower q.1 (q.2 / (2 * π))

private theorem contDiff_sphere (a b : ℝ → ℝ) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 2 fun q : ℝ × ℝ => (a q.1 : ℂ) • (!₂[1, 0] : Spinor)
      + ((b q.1 : ℂ) * azimuth (q.2 / (2 * π))) • !₂[0, 1] := by
  have hc : ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → ContDiff ℝ 2 fun q : ℝ × ℝ => (f q.1 : ℂ) :=
    fun f hf => Complex.ofRealCLM.contDiff.comp (hf.comp contDiff_fst)
  exact ((hc a ha).smul contDiff_const).add (((hc b hb).mul
    (contDiff_azimuth.comp (contDiff_snd.div_const _))).smul contDiff_const)

theorem contDiff_upperSphere : ContDiff ℝ 2 upperSphere :=
  contDiff_sphere (fun θ => Real.cos (θ / 2)) (fun θ => Real.sin (θ / 2))
    (Real.contDiff_cos.comp (contDiff_id.div_const 2))
    (Real.contDiff_sin.comp (contDiff_id.div_const 2))

theorem contDiff_lowerSphere : ContDiff ℝ 2 lowerSphere := by
  have e : lowerSphere = fun q : ℝ × ℝ => ((-Real.sin (q.1 / 2) : ℝ) : ℂ) • (!₂[1, 0] : Spinor)
      + ((Real.cos (q.1 / 2) : ℂ) * azimuth (q.2 / (2 * π))) • !₂[0, 1] := funext fun q => by
    rw [Complex.ofReal_neg]
    rfl
  rw [e]
  exact contDiff_sphere (fun θ => -Real.sin (θ / 2)) (fun θ => Real.cos (θ / 2))
    (Real.contDiff_sin.comp (contDiff_id.div_const 2)).neg
    (Real.contDiff_cos.comp (contDiff_id.div_const 2))

/-- Along a meridian the eigenvectors have real components, and there is no phase. -/
private theorem berryPhase_meridian {n : ℝ → Spinor} {a b a' b' : ℝ → ℝ} (z : ℂ)
    (hz : (starRingEnd ℂ) z * z = 1) (hn : ∀ s, n s = !₂[(a s : ℂ), b s * z])
    (ha : ∀ s, HasDerivAt a (a' s) s) (hb : ∀ s, HasDerivAt b (b' s) s) (t : ℝ) :
    berryPhase n t = 0 := by
  have h : ∀ s, (⟪n s, deriv n s⟫_ℂ).im = 0 := by
    intro s
    have e : n = fun s => (a s : ℂ) • (!₂[1, 0] : Spinor) + ((b s : ℂ) * z) • !₂[0, 1] := by
      funext s
      rw [hn]
      ext i
      fin_cases i <;> simp
    have hd : HasDerivAt n ((a' s : ℂ) • (!₂[1, 0] : Spinor) + ((b' s : ℂ) * z) • !₂[0, 1]) s := by
      rw [e]
      exact ((ha s).ofReal_comp.smul_const _).add
        (((hb s).ofReal_comp.mul_const z).smul_const _)
    have e' : deriv n s = !₂[(a' s : ℂ), b' s * z] := by
      rw [hd.deriv]
      ext i
      fin_cases i <;> simp
    have e'' : ⟪n s, deriv n s⟫_ℂ = ((a s * a' s + b s * b' s : ℝ) : ℂ) := by
      rw [e', hn, inner_spinor]
      simp only [map_mul, Complex.conj_ofReal]
      push_cast
      linear_combination (b s : ℂ) * (b' s : ℂ) * hz
    rw [e'', Complex.ofReal_im]
  simp only [berryPhase, h, intervalIntegral.integral_zero, neg_zero]

private theorem hasDerivAt_cos_half (s : ℝ) :
    HasDerivAt (fun s => Real.cos ((0 + s) / 2)) (-Real.sin ((0 + s) / 2) * (1 / 2)) s :=
  (((hasDerivAt_id s).const_add 0).div_const 2).cos

private theorem hasDerivAt_sin_half (s : ℝ) :
    HasDerivAt (fun s => Real.sin ((0 + s) / 2)) (Real.cos ((0 + s) / 2) * (1 / 2)) s :=
  (((hasDerivAt_id s).const_add 0).div_const 2).sin

/-- Once around the parallel `θ = const` in the azimuth is Berry's phase of `RotatingField`. -/
private theorem berryPhase_parallel {n : ℝ → Spinor} (hn : ContDiff ℝ 1 n) :
    berryPhase (fun s => n ((0 + s) / (2 * π))) (2 * π - 0) = berryPhase n 1 := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have h := berryPhase_comp (f := fun s => (0 + s) / (2 * π)) hn
    ((contDiff_const.add contDiff_id).div_const _) (by simp) (2 * π - 0)
  simp only [Function.comp_def] at h
  rw [h, sub_zero, zero_add, div_self h2π]

/-- **The flux through a cap**, upper level: it is Berry's phase of the loop `θ = θ₀`. -/
theorem integral_flatCurvature_upper (θ₀ : ℝ) :
    ∫ θ in (0 : ℝ)..θ₀, ∫ φ in (0 : ℝ)..2 * π, flatCurvature upperSphere (θ, φ)
      = -(π * (1 - Real.cos θ₀)) := by
  rw [← boundaryBerryPhase_eq_integral isOpen_univ contDiff_upperSphere.contDiffOn
    (subset_univ _)]
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hm : ∀ φ : ℝ, berryPhase (fun s => upperSphere (0 + s, φ)) (θ₀ - 0) = 0 := fun φ =>
    berryPhase_meridian (a := fun s => Real.cos ((0 + s) / 2))
      (b := fun s => Real.sin ((0 + s) / 2)) (azimuth (φ / (2 * π))) (conj_azimuth_mul _)
      (fun s => upper_eq _ _) hasDerivAt_cos_half hasDerivAt_sin_half _
  have hr : berryPhase (fun s => upperSphere (θ₀, 0 + s)) (2 * π - 0)
      = -(π * (1 - Real.cos θ₀)) :=
    (berryPhase_parallel (n := upper θ₀) (contDiff_upper θ₀)).trans (berryPhase_upper θ₀)
  have hl : berryPhase (fun s => upperSphere (0, 0 + s)) (2 * π - 0) = 0 := by
    have e : (fun s => upperSphere (0, 0 + s)) = fun _ => !₂[1, 0] := funext fun s => by
      rw [upperSphere, upper_eq]
      simp
    rw [e]
    simp [berryPhase]
  rw [boundaryBerryPhase]
  linarith [hm 0, hm (2 * π)]

/-- **The flux through a cap**, lower level. -/
theorem integral_flatCurvature_lower (θ₀ : ℝ) :
    ∫ θ in (0 : ℝ)..θ₀, ∫ φ in (0 : ℝ)..2 * π, flatCurvature lowerSphere (θ, φ)
      = π * (1 - Real.cos θ₀) := by
  rw [← boundaryBerryPhase_eq_integral isOpen_univ contDiff_lowerSphere.contDiffOn
    (subset_univ _)]
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hm : ∀ φ : ℝ, berryPhase (fun s => lowerSphere (0 + s, φ)) (θ₀ - 0) = 0 := fun φ =>
    berryPhase_meridian (a := fun s => -Real.sin ((0 + s) / 2))
      (b := fun s => Real.cos ((0 + s) / 2)) (azimuth (φ / (2 * π))) (conj_azimuth_mul _)
      (fun s => by rw [lowerSphere, lower_eq, Complex.ofReal_neg])
      (fun s => (hasDerivAt_sin_half s).neg) hasDerivAt_cos_half _
  have hr : ∀ θ, berryPhase (fun s => lowerSphere (θ, 0 + s)) (2 * π - 0)
      = -(π * (1 + Real.cos θ)) := fun θ =>
    (berryPhase_parallel (n := lower θ) (contDiff_lower θ)).trans (berryPhase_lower θ)
  have h0 := hr 0
  rw [Real.cos_zero] at h0
  rw [boundaryBerryPhase]
  linarith [hm 0, hm (2 * π), hr θ₀]

/-- **The monopole**: the flux of the curvature of the upper level through the whole sphere of
field directions is `-2π`. -/
theorem integral_flatCurvature_upper_sphere :
    ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π, flatCurvature upperSphere (θ, φ) = -(2 * π) := by
  rw [integral_flatCurvature_upper, Real.cos_pi]
  ring

/-- The flux of the curvature of the lower level through the whole sphere is `+2π`. -/
theorem integral_flatCurvature_lower_sphere :
    ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π, flatCurvature lowerSphere (θ, φ) = 2 * π := by
  rw [integral_flatCurvature_lower, Real.cos_pi]
  ring

end PhysicsMath.QuantumMechanics.AdiabaticTheorem.RotatingField
