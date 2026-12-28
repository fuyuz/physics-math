module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Optics.Interfaces.Postulates

/-!
# Plane waves in a medium

The fields `E = e exp(i(k·r - ωt))`, `B = b exp(i(k·r - ωt))` with constant complex amplitudes
`e, b`, a complex wave vector `k` and a real frequency `ω` satisfy Maxwell's equations in the
medium exactly if `k·e = k·b = 0`, `k × e = ω b` and `k × b = -ωεμ e`. Complex wave vectors
describe evanescent waves. The products `k·e` and `k × e` contain no complex conjugation.

## Physical assumptions
- Maxwell's equations in a linear medium, `MaxwellAt` of `Postulates.lean`.

## Main results
- `maxwellAt_planeWave_iff`: the conditions on the amplitudes
- `IsWave.dispersion`: `k·k = εμω²`
- `isWave_of_transverse`: every transverse amplitude with `k·k = εμω²` gives a wave
- `phase_translate`: for a real wave vector the phase moves with speed `1/n`, where
  `n = √(εμ)` is the index of refraction

## References
- J. D. Jackson, *Classical Electrodynamics*, §7.1
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped Matrix

namespace PhysicsMath.Optics.Interfaces

/-- The index of refraction `n = √(εμ)`. -/
noncomputable def Medium.index (M : Medium) : ℝ :=
  √(M.ε * M.μ)

theorem Medium.index_pos (M : Medium) : 0 < M.index :=
  Real.sqrt_pos.2 (mul_pos M.ε_pos M.μ_pos)

theorem Medium.index_sq (M : Medium) : M.index ^ 2 = M.ε * M.μ :=
  Real.sq_sqrt (mul_pos M.ε_pos M.μ_pos).le

/-- The exponent `i(k·r - ωt)` as a linear function of the event. -/
noncomputable def phaseExponent (k : Fin 3 → ℂ) (ω : ℝ) : FourVector →L[ℝ] ℂ :=
  I • ((∑ i : Fin 3, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
        i.succ).smulRight (k i))
    - (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight (ω : ℂ))

theorem phaseExponent_apply (k : Fin 3 → ℂ) (ω : ℝ) (x : FourVector) :
    phaseExponent k ω x = I * (k 0 * x 1 + k 1 * x 2 + k 2 * x 3 - ω * x 0) := by
  simp [phaseExponent, Fin.sum_univ_three]
  ring

/-- The phase factor `exp(i(k·r - ωt))`. -/
noncomputable def phase (k : Fin 3 → ℂ) (ω : ℝ) (x : FourVector) : ℂ :=
  exp (phaseExponent k ω x)

theorem phase_ne_zero (k : Fin 3 → ℂ) (ω : ℝ) (x : FourVector) : phase k ω x ≠ 0 :=
  exp_ne_zero _

/-- The field `a exp(i(k·r - ωt))` of a plane wave with amplitude `a`. -/
noncomputable def planeWave (k : Fin 3 → ℂ) (ω : ℝ) (a : Fin 3 → ℂ) : VectorField ℂ :=
  fun x i => a i * phase k ω x

theorem contDiff_planeWave (k : Fin 3 → ℂ) (ω : ℝ) (a : Fin 3 → ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (planeWave k ω a) :=
  contDiff_pi.2 fun _ => contDiff_const.mul (phaseExponent k ω).contDiff.cexp

theorem hasFDerivAt_planeWave (k : Fin 3 → ℂ) (ω : ℝ) (a : Fin 3 → ℂ) (x : FourVector)
    (i : Fin 3) :
    HasFDerivAt (fun y => planeWave k ω a y i)
      (a i • (phase k ω x • phaseExponent k ω)) x :=
  ((phaseExponent k ω).hasFDerivAt.cexp).const_mul (a i)

theorem partialDeriv_planeWave (k : Fin 3 → ℂ) (ω : ℝ) (a : Fin 3 → ℂ) (x : FourVector)
    (i : Fin 3) (μ : Fin 4) :
    partialDeriv μ (fun y => planeWave k ω a y i) x
      = a i * phase k ω x * phaseExponent k ω (Pi.single μ 1) := by
  rw [partialDeriv, (hasFDerivAt_planeWave k ω a x i).fderiv]
  simp [mul_assoc]

theorem phaseExponent_single_zero (k : Fin 3 → ℂ) (ω : ℝ) :
    phaseExponent k ω (Pi.single 0 1) = -(I * ω) := by
  simp [phaseExponent_apply]

theorem phaseExponent_single_succ (k : Fin 3 → ℂ) (ω : ℝ) (i : Fin 3) :
    phaseExponent k ω (Pi.single i.succ 1) = I * k i := by
  rw [phaseExponent_apply]
  fin_cases i <;> simp

theorem divergence_planeWave (k : Fin 3 → ℂ) (ω : ℝ) (a : Fin 3 → ℂ) (x : FourVector) :
    spatialDiv (planeWave k ω a) x = I * phase k ω x * (k ⬝ᵥ a) := by
  simp only [spatialDiv, partialDeriv_planeWave, phaseExponent_single_succ, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem curl_planeWave (k : Fin 3 → ℂ) (ω : ℝ) (a : Fin 3 → ℂ) (x : FourVector) (i : Fin 3) :
    spatialCurl (planeWave k ω a) x i = I * phase k ω x * (k ⨯₃ a) i := by
  have h1 : phaseExponent k ω (Pi.single 1 1) = I * k 0 := phaseExponent_single_succ k ω 0
  have h2 : phaseExponent k ω (Pi.single 2 1) = I * k 1 := phaseExponent_single_succ k ω 1
  have h3 : phaseExponent k ω (Pi.single 3 1) = I * k 2 := phaseExponent_single_succ k ω 2
  fin_cases i <;> simp [spatialCurl, partialDeriv_planeWave, h1, h2, h3, cross_apply] <;> ring

/-- The conditions on the amplitudes `e` of `E` and `b` of `B` of a plane wave with wave vector
`k` and frequency `ω` in the medium `M`. -/
structure IsWave (M : Medium) (k : Fin 3 → ℂ) (ω : ℝ) (e b : Fin 3 → ℂ) : Prop where
  /-- `E` is transverse. -/
  transverse_E : k ⬝ᵥ e = 0
  /-- `k × b = -ωεμ e`. -/
  cross_B : k ⨯₃ b = -(((ω : ℂ) * M.ε * M.μ) • e)
  /-- `B` is transverse. -/
  transverse_B : k ⬝ᵥ b = 0
  /-- `k × e = ω b`. -/
  cross_E : k ⨯₃ e = (ω : ℂ) • b

/-- A plane wave solves Maxwell's equations in the medium exactly if its amplitudes satisfy
`IsWave`. -/
theorem maxwellAt_planeWave_iff (M : Medium) (k : Fin 3 → ℂ) (ω : ℝ) (e b : Fin 3 → ℂ)
    (x : FourVector) :
    MaxwellAt M (planeWave k ω e) (planeWave k ω b) x ↔ IsWave M k ω e b := by
  have hI : I * phase k ω x ≠ 0 := mul_ne_zero I_ne_zero (phase_ne_zero k ω x)
  have hε : M.ε ≠ 0 := M.ε_pos.ne'
  have hμ : (M.μ : ℂ) ≠ 0 := ofReal_ne_zero.2 M.μ_pos.ne'
  have hg : M.ε • spatialDiv (planeWave k ω e) x = 0 ↔ k ⬝ᵥ e = 0 := by
    rw [smul_eq_zero_iff_right hε, divergence_planeWave, mul_eq_zero, or_iff_right hI]
  have hm : spatialDiv (planeWave k ω b) x = 0 ↔ k ⬝ᵥ b = 0 := by
    rw [divergence_planeWave, mul_eq_zero, or_iff_right hI]
  have ha : ∀ i, (M.μ⁻¹ • spatialCurl (planeWave k ω b) x i
        = M.ε • partialDeriv 0 (fun y => planeWave k ω e y i) x)
      ↔ (k ⨯₃ b) i = -(((ω : ℂ) * M.ε * M.μ) • e) i := by
    intro i
    have h1 : M.μ⁻¹ • spatialCurl (planeWave k ω b) x i
        - M.ε • partialDeriv 0 (fun y => planeWave k ω e y i) x
        = I * phase k ω x * (M.μ : ℂ)⁻¹ * ((k ⨯₃ b) i - -(((ω : ℂ) * M.ε * M.μ) • e) i) := by
      rw [curl_planeWave, partialDeriv_planeWave, phaseExponent_single_zero]
      simp only [real_smul, ofReal_inv, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [← sub_eq_zero, h1, mul_eq_zero, or_iff_right (mul_ne_zero hI (inv_ne_zero hμ)),
      sub_eq_zero]
  have hf : ∀ i,
      (spatialCurl (planeWave k ω e) x i = -partialDeriv 0 (fun y => planeWave k ω b y i) x)
      ↔ (k ⨯₃ e) i = ((ω : ℂ) • b) i := by
    intro i
    have h1 : spatialCurl (planeWave k ω e) x i - -partialDeriv 0 (fun y => planeWave k ω b y i) x
        = I * phase k ω x * ((k ⨯₃ e) i - ((ω : ℂ) • b) i) := by
      rw [curl_planeWave, partialDeriv_planeWave, phaseExponent_single_zero]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [← sub_eq_zero, h1, mul_eq_zero, or_iff_right hI, sub_eq_zero]
  constructor
  · intro h
    exact ⟨hg.1 h.gauss, funext fun i => (ha i).1 (h.ampere i), hm.1 h.gauss_magnetism,
      funext fun i => (hf i).1 (h.faraday i)⟩
  · intro h
    exact ⟨hg.2 h.transverse_E, fun i => (ha i).2 (congrFun h.cross_B i), hm.2 h.transverse_B,
      fun i => (hf i).2 (congrFun h.cross_E i)⟩

theorem cross_cross_self (k e : Fin 3 → ℂ) : k ⨯₃ (k ⨯₃ e) = (k ⬝ᵥ e) • k - (k ⬝ᵥ k) • e := by
  funext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Dispersion relation** `k·k = εμω²`: a nonzero wave of nonzero frequency has `|k| = n|ω|`. -/
theorem IsWave.dispersion {M : Medium} {k : Fin 3 → ℂ} {ω : ℝ} {e b : Fin 3 → ℂ}
    (h : IsWave M k ω e b) (he : e ≠ 0) : k ⬝ᵥ k = M.ε * M.μ * ω ^ 2 := by
  have h1 := cross_cross_self k e
  rw [h.cross_E, map_smul, h.cross_B, h.transverse_E, zero_smul, zero_sub] at h1
  have h2 : ((M.ε : ℂ) * M.μ * ω ^ 2) • e = (k ⬝ᵥ k) • e := by
    rw [smul_neg, smul_smul, neg_inj] at h1
    rw [← h1]
    congr 1
    ring
  exact (smul_left_injective ℂ he h2).symm

/-- A transverse amplitude `e` and a wave vector with `k·k = εμω²` give a plane wave with
`b = k × e/ω`. -/
theorem isWave_of_transverse (M : Medium) {k : Fin 3 → ℂ} {ω : ℝ} {e : Fin 3 → ℂ}
    (hω : ω ≠ 0) (hk : k ⬝ᵥ k = M.ε * M.μ * ω ^ 2) (he : k ⬝ᵥ e = 0) :
    IsWave M k ω e ((ω : ℂ)⁻¹ • (k ⨯₃ e)) := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [map_smul, cross_cross_self, he, zero_smul, zero_sub, smul_neg, smul_smul, hk]
    congr 2
    field_simp
  · rw [dotProduct_smul, dot_self_cross, smul_zero]
  · rw [smul_inv_smul₀ hω']

/-- **The speed of light in a medium is `1/n`**: for a real unit vector `u`, the phase of a wave
with `k = nω u` is unchanged if one moves the distance `τ/n` along `u` in the time `τ`. -/
theorem phase_translate (M : Medium) (ω : ℝ) (u : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (x : FourVector) (τ : ℝ) :
    phase (fun i => ((M.index * ω * u i : ℝ) : ℂ)) ω
        (x + τ • Fin.cons 1 fun i => u i / M.index)
      = phase (fun i => ((M.index * ω * u i : ℝ) : ℂ)) ω x := by
  have hn : (M.index : ℂ) ≠ 0 := ofReal_ne_zero.2 M.index_pos.ne'
  have h0 : phaseExponent (fun i => ((M.index * ω * u i : ℝ) : ℂ)) ω
      (Fin.cons 1 fun i => u i / M.index) = 0 := by
    have hu' : (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2 = 1 := by
      rw [Fin.sum_univ_three] at hu
      exact_mod_cast hu
    have h1 : (Fin.cons 1 (fun i => u i / M.index) : FourVector) 1 = u 0 / M.index := rfl
    have h2 : (Fin.cons 1 (fun i => u i / M.index) : FourVector) 2 = u 1 / M.index := rfl
    have h3 : (Fin.cons 1 (fun i => u i / M.index) : FourVector) 3 = u 2 / M.index := rfl
    have hk : ∀ v : ℝ, ((M.index * ω * v : ℝ) : ℂ) * ((v / M.index : ℝ) : ℂ)
        = (ω : ℂ) * (v : ℂ) ^ 2 := by
      intro v
      push_cast
      field_simp
    have h4 : (ω : ℂ) * (u 0 : ℂ) ^ 2 + ω * (u 1 : ℂ) ^ 2 + ω * (u 2 : ℂ) ^ 2
        - ω * ((1 : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination (ω : ℂ) * hu'
    rw [phaseExponent_apply, h1, h2, h3, Fin.cons_zero, hk, hk, hk, h4, mul_zero]
  simp only [phase, map_add, map_smul, h0, smul_zero, add_zero]

end PhysicsMath.Optics.Interfaces
