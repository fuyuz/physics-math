module

public import Mathlib.Analysis.Complex.Basic
public import PhysicsMath.Optics.Interfaces.PlaneWave
public import PhysicsMath.Optics.Interfaces.Vacuum

/-!
# Waves in a tube: the equations for the amplitudes

A tube along `z` has the cross section `Ω ⊂ ℝ²`. A wave in it has the fields
`E = e(x, y) e^{i(kz - ωt)}`, `B = b(x, y) e^{i(kz - ωt)}` with a real frequency `ω` and a wave
number `k`, which may be complex (below cutoff it is imaginary). The physical fields are the real
parts. Maxwell's equations become equations for the amplitudes on the cross section.

## Physical assumptions
Maxwell's equations in vacuum, `MaxwellAt vacuum`, which hold for the fields of every solution
of the vacuum field equations (`maxwellAt_vacuum`). The equations are linear with real
coefficients and are used for complex fields.

## Main definitions
- `guideWave k ω a`: the field `a(x, y) e^{i(kz - ωt)}`
- `IsGuideAmplitude k ω e b p`: the equations for the amplitudes at a point of the cross section

## Main results
- `maxwellAt_guideWave_iff`, `maxwellAt_guideWave_iff_medium`
-/

@[expose] public section

open Complex Filter PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces
open scoped Topology

namespace PhysicsMath.Electromagnetism.GuidedWaves

/-- A point `(x, y)` of the cross section. -/
abbrev Cross := Fin 2 → ℝ

/-- The point `(x, y)` below the event `(t, x, y, z)`. -/
noncomputable def crossSection : FourVector →L[ℝ] Cross :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
    (![1, 2] i)

@[simp]
theorem crossSection_zero (x : FourVector) : crossSection x 0 = x 1 := rfl

@[simp]
theorem crossSection_one (x : FourVector) : crossSection x 1 = x 2 := rfl

/-- The field `a(x, y) e^{i(kz - ωt)}`. -/
noncomputable def guideWave (k : ℂ) (ω : ℝ) (a : Cross → Fin 3 → ℂ) : VectorField ℂ :=
  fun x i => a (crossSection x) i * phase ![0, 0, k] ω x

theorem differentiableAt_guideWave {k : ℂ} {ω : ℝ} {a : Cross → Fin 3 → ℂ} {x : FourVector}
    (ha : ∀ i, DifferentiableAt ℝ (fun q => a q i) (crossSection x)) :
    DifferentiableAt ℝ (guideWave k ω a) x :=
  differentiableAt_pi.2 fun i => ((ha i).comp x crossSection.differentiableAt).mul
    (phaseExponent _ ω).differentiableAt.cexp

private theorem partialDeriv_guideWave_aux {k : ℂ} {ω : ℝ} {a : Cross → Fin 3 → ℂ}
    {x : FourVector} {i : Fin 3} (ha : DifferentiableAt ℝ (fun q => a q i) (crossSection x))
    (μ : Fin 4) :
    partialDeriv μ (fun y => guideWave k ω a y i) x
      = (fderiv ℝ (fun q => a q i) (crossSection x) (crossSection (Pi.single μ 1))
          + a (crossSection x) i * phaseExponent ![0, 0, k] ω (Pi.single μ 1))
        * phase ![0, 0, k] ω x := by
  have h1 := ha.hasFDerivAt.comp x crossSection.hasFDerivAt
  have h2 := (phaseExponent ![0, 0, k] ω).hasFDerivAt.cexp (x := x)
  have h3 := h1.mul h2
  rw [partialDeriv, show (fun y => guideWave k ω a y i)
    = ((fun q => a q i) ∘ crossSection) * fun y => exp (phaseExponent ![0, 0, k] ω y) from rfl,
    h3.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, smul_eq_mul, phase]
  ring

section Derivatives

variable {k : ℂ} {ω : ℝ} {a : Cross → Fin 3 → ℂ} {x : FourVector} {i : Fin 3}
  (ha : DifferentiableAt ℝ (fun q => a q i) (crossSection x))
include ha

theorem partialDeriv_zero_guideWave :
    partialDeriv 0 (fun y => guideWave k ω a y i) x
      = -(I * ω) * a (crossSection x) i * phase ![0, 0, k] ω x := by
  have h : crossSection (Pi.single 0 1) = 0 := by ext j; fin_cases j <;> simp
  rw [partialDeriv_guideWave_aux ha, h, map_zero, phaseExponent_single_zero]
  ring

theorem partialDeriv_one_guideWave :
    partialDeriv 1 (fun y => guideWave k ω a y i) x
      = partialDeriv 0 (fun q => a q i) (crossSection x) * phase ![0, 0, k] ω x := by
  have h : crossSection (Pi.single 1 1) = Pi.single 0 1 := by ext j; fin_cases j <;> simp
  have h' : phaseExponent ![0, 0, k] ω (Pi.single 1 1) = 0 := by
    simp [phaseExponent_apply]
  rw [partialDeriv_guideWave_aux ha, h, h', mul_zero, add_zero, partialDeriv]

theorem partialDeriv_two_guideWave :
    partialDeriv 2 (fun y => guideWave k ω a y i) x
      = partialDeriv 1 (fun q => a q i) (crossSection x) * phase ![0, 0, k] ω x := by
  have h : crossSection (Pi.single 2 1) = Pi.single 1 1 := by ext j; fin_cases j <;> simp
  have h' : phaseExponent ![0, 0, k] ω (Pi.single 2 1) = 0 := by
    simp [phaseExponent_apply]
  rw [partialDeriv_guideWave_aux ha, h, h', mul_zero, add_zero, partialDeriv]

theorem partialDeriv_three_guideWave :
    partialDeriv 3 (fun y => guideWave k ω a y i) x
      = I * k * a (crossSection x) i * phase ![0, 0, k] ω x := by
  have h : crossSection (Pi.single 3 1) = 0 := by ext j; fin_cases j <;> simp
  have h' : phaseExponent ![0, 0, k] ω (Pi.single 3 1) = I * k := by
    simp [phaseExponent_apply]
  rw [partialDeriv_guideWave_aux ha, h, map_zero, h']
  ring

end Derivatives

/-- Maxwell's equations for the amplitudes `e`, `b` of a wave in a tube, at the point `p` of the
cross section. -/
structure IsGuideAmplitude (k : ℂ) (ω : ℝ) (e b : Cross → Fin 3 → ℂ) (p : Cross) : Prop where
  /-- `∇ · E = 0`. -/
  gauss : partialDeriv 0 (fun q => e q 0) p + partialDeriv 1 (fun q => e q 1) p + I * k * e p 2 = 0
  /-- `(∇ × B)_x = ∂_t E_x`. -/
  ampere_x : partialDeriv 1 (fun q => b q 2) p - I * k * b p 1 = -(I * ω) * e p 0
  /-- `(∇ × B)_y = ∂_t E_y`. -/
  ampere_y : I * k * b p 0 - partialDeriv 0 (fun q => b q 2) p = -(I * ω) * e p 1
  /-- `(∇ × B)_z = ∂_t E_z`. -/
  ampere_z : partialDeriv 0 (fun q => b q 1) p - partialDeriv 1 (fun q => b q 0) p
    = -(I * ω) * e p 2
  /-- `∇ · B = 0`. -/
  gauss_magnetism :
    partialDeriv 0 (fun q => b q 0) p + partialDeriv 1 (fun q => b q 1) p + I * k * b p 2 = 0
  /-- `(∇ × E)_x = -∂_t B_x`. -/
  faraday_x : partialDeriv 1 (fun q => e q 2) p - I * k * e p 1 = I * ω * b p 0
  /-- `(∇ × E)_y = -∂_t B_y`. -/
  faraday_y : I * k * e p 0 - partialDeriv 0 (fun q => e q 2) p = I * ω * b p 1
  /-- `(∇ × E)_z = -∂_t B_z`. -/
  faraday_z : partialDeriv 0 (fun q => e q 1) p - partialDeriv 1 (fun q => e q 0) p
    = I * ω * b p 2

section Operators

variable {k : ℂ} {ω : ℝ} {a : Cross → Fin 3 → ℂ} {x : FourVector}
  (ha : ∀ i, DifferentiableAt ℝ (fun q => a q i) (crossSection x))
include ha

/-- The divergence of a wave in a tube in terms of its amplitude. -/
theorem spatialDiv_guideWave :
    spatialDiv (guideWave k ω a) x
      = (partialDeriv 0 (fun q => a q 0) (crossSection x)
        + partialDeriv 1 (fun q => a q 1) (crossSection x) + I * k * a (crossSection x) 2)
        * phase ![0, 0, k] ω x := by
  rw [spatialDiv, Fin.sum_univ_three,
    show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
    show (2 : Fin 3).succ = 3 from rfl, partialDeriv_one_guideWave (ha 0),
    partialDeriv_two_guideWave (ha 1), partialDeriv_three_guideWave (ha 2)]
  ring

/-- The curl of a wave in a tube in terms of its amplitude. -/
theorem spatialCurl_guideWave :
    spatialCurl (guideWave k ω a) x
      = ![(partialDeriv 1 (fun q => a q 2) (crossSection x) - I * k * a (crossSection x) 1)
            * phase ![0, 0, k] ω x,
        (I * k * a (crossSection x) 0 - partialDeriv 0 (fun q => a q 2) (crossSection x))
            * phase ![0, 0, k] ω x,
        (partialDeriv 0 (fun q => a q 1) (crossSection x)
            - partialDeriv 1 (fun q => a q 0) (crossSection x)) * phase ![0, 0, k] ω x] := by
  funext i
  fin_cases i <;>
    simp [spatialCurl, partialDeriv_one_guideWave (ha _), partialDeriv_two_guideWave (ha _),
      partialDeriv_three_guideWave (ha _)] <;> ring

end Operators

/-- **A wave in a tube filled with the medium `M`** solves Maxwell's equations exactly if `e` and
`b/n` satisfy the equations of the vacuum at the frequency `nω`, with the index `n = √(εμ)`. -/
theorem maxwellAt_guideWave_iff_medium (M : Medium) {k : ℂ} {ω : ℝ} {e b : Cross → Fin 3 → ℂ}
    {x : FourVector} (he : ∀ i, DifferentiableAt ℝ (fun q => e q i) (crossSection x))
    (hb : ∀ i, DifferentiableAt ℝ (fun q => b q i) (crossSection x)) :
    MaxwellAt M (guideWave k ω e) (guideWave k ω b) x
      ↔ IsGuideAmplitude k (M.index * ω) e (fun q i => (M.index : ℂ)⁻¹ * b q i)
          (crossSection x) := by
  have hP : phase ![0, 0, k] ω x ≠ 0 := phase_ne_zero _ _ _
  have hn : (M.index : ℂ) ≠ 0 := ofReal_ne_zero.2 M.index_pos.ne'
  have hn2 : (M.index : ℂ) ^ 2 = M.ε * M.μ := by exact_mod_cast M.index_sq
  have hε : (M.ε : ℂ) ≠ 0 := ofReal_ne_zero.2 M.ε_pos.ne'
  have hμ : (M.μ : ℂ) ≠ 0 := ofReal_ne_zero.2 M.μ_pos.ne'
  have hd : ∀ (i : Fin 2) (j : Fin 3),
      partialDeriv i (fun q => (M.index : ℂ)⁻¹ * b q j) (crossSection x)
        = (M.index : ℂ)⁻¹ * partialDeriv i (fun q => b q j) (crossSection x) := fun i j => by
    simp [partialDeriv, fderiv_const_mul (hb j)]
  -- Ampère's law, component by component
  have amp : ∀ u v : ℂ, (M.μ⁻¹ • (u * phase ![0, 0, k] ω x)
        = M.ε • (-(I * ω) * v * phase ![0, 0, k] ω x))
      ↔ (M.index : ℂ)⁻¹ * u = -(I * ((M.index * ω : ℝ) : ℂ)) * v := fun u v => by
    rw [Complex.real_smul, Complex.real_smul, ofReal_inv, ← mul_assoc,
      show (M.ε : ℂ) * (-(I * ω) * v * phase ![0, 0, k] ω x)
        = M.ε * (-(I * ω) * v) * phase ![0, 0, k] ω x by ring,
      mul_left_inj' hP, inv_mul_eq_iff_eq_mul₀ hμ, inv_mul_eq_iff_eq_mul₀ hn, ofReal_mul]
    refine Eq.congr_right ?_
    linear_combination (I * ω * v) * hn2
  have far : ∀ (u : ℂ) (j : Fin 3), (u * phase ![0, 0, k] ω x
        = -(-(I * ω) * b (crossSection x) j * phase ![0, 0, k] ω x))
      ↔ u = I * ((M.index * ω : ℝ) : ℂ) * ((M.index : ℂ)⁻¹ * b (crossSection x) j) :=
    fun u j => by
      rw [show -(-(I * ω) * b (crossSection x) j * phase ![0, 0, k] ω x)
        = I * ω * b (crossSection x) j * phase ![0, 0, k] ω x by ring, mul_left_inj' hP]
      refine Eq.congr_right ?_
      rw [ofReal_mul]
      field_simp
  have gB : spatialDiv (guideWave k ω b) x = 0
      ↔ (M.index : ℂ)⁻¹ * partialDeriv 0 (fun q => b q 0) (crossSection x)
        + (M.index : ℂ)⁻¹ * partialDeriv 1 (fun q => b q 1) (crossSection x)
        + I * k * ((M.index : ℂ)⁻¹ * b (crossSection x) 2) = 0 := by
    rw [spatialDiv_guideWave hb, mul_eq_zero, or_iff_left hP, mul_left_comm (I * k), ← mul_add,
      ← mul_add, mul_eq_zero, or_iff_right (inv_ne_zero hn)]
  have gE : M.ε • spatialDiv (guideWave k ω e) x = 0
      ↔ partialDeriv 0 (fun q => e q 0) (crossSection x)
        + partialDeriv 1 (fun q => e q 1) (crossSection x) + I * k * e (crossSection x) 2 = 0 := by
    rw [smul_eq_zero, or_iff_right M.ε_pos.ne', spatialDiv_guideWave he, mul_eq_zero,
      or_iff_left hP]
  have dE : ∀ i, partialDeriv 0 (fun y => guideWave k ω e y i) x
      = -(I * ω) * e (crossSection x) i * phase ![0, 0, k] ω x :=
    fun i => partialDeriv_zero_guideWave (he i)
  have dB : ∀ i, partialDeriv 0 (fun y => guideWave k ω b y i) x
      = -(I * ω) * b (crossSection x) i * phase ![0, 0, k] ω x :=
    fun i => partialDeriv_zero_guideWave (hb i)
  have scale : ∀ u v w : ℂ, (M.index : ℂ)⁻¹ * u - I * k * ((M.index : ℂ)⁻¹ * v) = w
      ↔ (M.index : ℂ)⁻¹ * (u - I * k * v) = w := fun u v w => by
    rw [mul_sub, mul_left_comm (I * k)]
  have scale' : ∀ u v w : ℂ, I * k * ((M.index : ℂ)⁻¹ * v) - (M.index : ℂ)⁻¹ * u = w
      ↔ (M.index : ℂ)⁻¹ * (I * k * v - u) = w := fun u v w => by
    rw [mul_sub, mul_left_comm (I * k)]
  have scale'' : ∀ u v w : ℂ, (M.index : ℂ)⁻¹ * u - (M.index : ℂ)⁻¹ * v = w
      ↔ (M.index : ℂ)⁻¹ * (u - v) = w := fun u v w => by rw [mul_sub]
  constructor
  · intro h
    have g := gE.1 h.gauss
    have a := h.ampere
    have m := gB.1 h.gauss_magnetism
    have f := h.faraday
    simp only [spatialCurl_guideWave hb, dE, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val, amp] at a
    simp only [spatialCurl_guideWave he, dB, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val, far] at f
    refine ⟨g, ?_, ?_, ?_, ?_, f.1, f.2.1, f.2.2⟩ <;> simp only [hd]
    exacts [(scale _ _ _).2 a.1, (scale' _ _ _).2 a.2.1, (scale'' _ _ _).2 a.2.2, m]
  · rintro ⟨g, a1, a2, a3, m, f1, f2, f3⟩
    simp only [hd] at a1 a2 a3 m
    refine ⟨gE.2 g, fun i => ?_, gB.2 m, fun i => ?_⟩
    · rw [spatialCurl_guideWave hb, dE]
      fin_cases i
      exacts [(amp _ _).2 ((scale _ _ _).1 a1), (amp _ _).2 ((scale' _ _ _).1 a2),
        (amp _ _).2 ((scale'' _ _ _).1 a3)]
    · rw [spatialCurl_guideWave he, dB]
      fin_cases i
      exacts [(far _ _).2 f1, (far _ _).2 f2, (far _ _).2 f3]

/-- **A wave in a tube solves Maxwell's equations exactly if its amplitudes satisfy
`IsGuideAmplitude`.** -/
theorem maxwellAt_guideWave_iff {k : ℂ} {ω : ℝ} {e b : Cross → Fin 3 → ℂ} {x : FourVector}
    (he : ∀ i, DifferentiableAt ℝ (fun q => e q i) (crossSection x))
    (hb : ∀ i, DifferentiableAt ℝ (fun q => b q i) (crossSection x)) :
    MaxwellAt vacuum (guideWave k ω e) (guideWave k ω b) x
      ↔ IsGuideAmplitude k ω e b (crossSection x) := by
  have hn : vacuum.index = 1 := by simp [Medium.index, vacuum]
  simpa only [hn, one_mul, ofReal_one, inv_one] using maxwellAt_guideWave_iff_medium vacuum he hb

/-- **Duality**: `(E, B) → (B, -E)` maps solutions to solutions. -/
theorem IsGuideAmplitude.dual {k : ℂ} {ω : ℝ} {e b : Cross → Fin 3 → ℂ} {p : Cross}
    (h : IsGuideAmplitude k ω e b p) :
    IsGuideAmplitude k ω b (fun q i => -e q i) p := by
  obtain ⟨g, ax, ay, az, m, fx, fy, fz⟩ := h
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [partialDeriv_neg])
  · linear_combination -fx
  · linear_combination -fy
  · linear_combination -fz
  · linear_combination -g
  · linear_combination ax
  · linear_combination ay
  · linear_combination az

end PhysicsMath.Electromagnetism.GuidedWaves
