module

public import Mathlib.Analysis.Complex.Basic
public import PhysicsMath.Optics.Interfaces.PlaneWave
public import PhysicsMath.Optics.Interfaces.Vacuum
public import PhysicsMath.Mathematics.MaximumPrinciple

/-!
# Waves in a tube: the longitudinal components determine the field

A tube along `z` has the cross section `Ω ⊂ ℝ²`. A wave in it has the fields
`E = e(x, y) e^{i(kz - ωt)}`, `B = b(x, y) e^{i(kz - ωt)}` with a real frequency `ω` and a wave
number `k`, which may be complex (below cutoff it is imaginary). The physical fields are the real
parts. With `γ² = ω² - k²`, `f = e_z`, `g = b_z` and `γ² ≠ 0`, Maxwell's equations in vacuum give

`e_⊥ = (i/γ²)(k ∇f - ω ẑ × ∇g)`, `b_⊥ = (i/γ²)(k ∇g + ω ẑ × ∇f)`,

and `f` and `g` solve the Helmholtz equation `(Δ + γ²) u = 0` of the cross section. Conversely,
every pair of solutions of this equation gives a solution of Maxwell's equations. At a perfectly
conducting wall with the normal `n` the conditions are `f = 0` and `∂_n g = 0`.

## Physical assumptions
- Maxwell's equations in vacuum, `MaxwellAt vacuum`, which hold for the fields of every solution
  of the vacuum field equations (`maxwellAt_vacuum`). The equations are linear with real
  coefficients and are used for complex fields.
- **Perfectly conducting walls**: `n × E = 0` and `n · B = 0`. This describes the system.

## Main definitions
- `guideWave k ω a`: the field `a(x, y) e^{i(kz - ωt)}`
- `IsGuideAmplitude k ω e b p`: the equations for the amplitudes at a point of the cross section
- `modeE k ω f g`, `modeB k ω f g`: the fields with the longitudinal components `f`, `g`
- `AtWall n e b`: the conditions at a conducting wall

## Main results
- `maxwellAt_guideWave_iff`, `maxwellAt_guideWave_iff_medium`
- `IsGuideAmplitude.eq_modeE`, `IsGuideAmplitude.eq_modeB`: the longitudinal components determine
  the field
- `IsGuideAmplitude.helmholtz_E`, `IsGuideAmplitude.helmholtz_B`
- `isGuideAmplitude_mode`: the converse
- `atWall_iff`: the conditions at the walls

Not covered: walls of finite conductivity and the losses in them; a medium inside the tube.

## References
- J. D. Jackson, *Classical Electrodynamics*, §8.2, §8.3
- Lord Rayleigh, *On the passage of electric waves through tubes, or the vibrations of dielectric
  cylinders*, Phil. Mag. **43** (1897) 125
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

/-- `γ² = ω² - k²`. -/
def gammaSq (k : ℂ) (ω : ℝ) : ℂ :=
  (ω : ℂ) ^ 2 - k ^ 2

/-- The electric field with the longitudinal components `f` of `E` and `g` of `B`:
`e_⊥ = (i/γ²)(k ∇f - ω ẑ × ∇g)`, `e_z = f`. -/
noncomputable def modeE (k : ℂ) (ω : ℝ) (f g : Cross → ℂ) : Cross → Fin 3 → ℂ :=
  fun p => ![I / gammaSq k ω * (k * partialDeriv 0 f p + ω * partialDeriv 1 g p),
    I / gammaSq k ω * (k * partialDeriv 1 f p - ω * partialDeriv 0 g p), f p]

/-- The magnetic field with the longitudinal components `f` of `E` and `g` of `B`:
`b_⊥ = (i/γ²)(k ∇g + ω ẑ × ∇f)`, `b_z = g`. -/
noncomputable def modeB (k : ℂ) (ω : ℝ) (f g : Cross → ℂ) : Cross → Fin 3 → ℂ :=
  modeE k ω g fun q => -f q

theorem modeB_apply (k : ℂ) (ω : ℝ) (f g : Cross → ℂ) (p : Cross) :
    modeB k ω f g p
      = ![I / gammaSq k ω * (k * partialDeriv 0 g p - ω * partialDeriv 1 f p),
        I / gammaSq k ω * (k * partialDeriv 1 g p + ω * partialDeriv 0 f p), g p] := by
  simp only [modeB, modeE, partialDeriv_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]

/-- The `x` and `y` components of `E` follow from the longitudinal components. -/
private theorem IsGuideAmplitude.transverse {k : ℂ} {ω : ℝ} {e b : Cross → Fin 3 → ℂ}
    {p : Cross} (h : IsGuideAmplitude k ω e b p) (hγ : gammaSq k ω ≠ 0) :
    e p = modeE k ω (fun q => e q 2) (fun q => b q 2) p := by
  funext i
  fin_cases i
  · change e p 0 = I / gammaSq k ω
      * (k * partialDeriv 0 (fun q => e q 2) p + ω * partialDeriv 1 (fun q => b q 2) p)
    rw [div_mul_eq_mul_div, eq_div_iff hγ, gammaSq]
    linear_combination (-I * ω) * h.ampere_x + (I * k) * h.faraday_y
      + (e p 0 * ((ω : ℂ) ^ 2 - k ^ 2)) * I_sq
  · change e p 1 = I / gammaSq k ω
      * (k * partialDeriv 1 (fun q => e q 2) p - ω * partialDeriv 0 (fun q => b q 2) p)
    rw [div_mul_eq_mul_div, eq_div_iff hγ, gammaSq]
    linear_combination (-I * ω) * h.ampere_y - (I * k) * h.faraday_x
      + (e p 1 * ((ω : ℂ) ^ 2 - k ^ 2)) * I_sq
  · rfl

/-- **The longitudinal components determine the electric field.** -/
theorem IsGuideAmplitude.eq_modeE {k : ℂ} {ω : ℝ} {e b : Cross → Fin 3 → ℂ} {p : Cross}
    (h : IsGuideAmplitude k ω e b p) (hγ : gammaSq k ω ≠ 0) :
    e p = modeE k ω (fun q => e q 2) (fun q => b q 2) p :=
  h.transverse hγ

/-- **The longitudinal components determine the magnetic field.** -/
theorem IsGuideAmplitude.eq_modeB {k : ℂ} {ω : ℝ} {e b : Cross → Fin 3 → ℂ} {p : Cross}
    (h : IsGuideAmplitude k ω e b p) (hγ : gammaSq k ω ≠ 0) :
    b p = modeB k ω (fun q => e q 2) (fun q => b q 2) p :=
  h.dual.transverse hγ

/-- The Laplacian `Δu = ∂_x² u + ∂_y² u` of the cross section. -/
noncomputable def crossLaplacian (u : Cross → ℂ) (p : Cross) : ℂ :=
  partialDeriv 0 (partialDeriv 0 u) p + partialDeriv 1 (partialDeriv 1 u) p

/-- The derivative of one component of `∇u` and `∇v`, combined with constants. -/
private theorem partialDeriv_combination {u v : Cross → ℂ} {p : Cross}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) (c α β : ℂ) (i j l : Fin 2) :
    partialDeriv i (fun q => c * (α * partialDeriv j u q + β * partialDeriv l v q)) p
      = c * (α * partialDeriv i (partialDeriv j u) p
        + β * partialDeriv i (partialDeriv l v) p) := by
  have h1 := differentiableAt_partialDeriv_of_contDiffAt hu j
  have h2 := differentiableAt_partialDeriv_of_contDiffAt hv l
  have h := ((h1.hasFDerivAt.const_mul α).add (h2.hasFDerivAt.const_mul β)).const_mul c
  exact congrArg (fun L => L (Pi.single i 1)) h.fderiv

theorem differentiableAt_modeE {k : ℂ} {ω : ℝ} {f g : Cross → ℂ} {p : Cross}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (i : Fin 3) :
    DifferentiableAt ℝ (fun q => modeE k ω f g q i) p := by
  have d := fun j => differentiableAt_partialDeriv_of_contDiffAt hf j
  have d' := fun j => differentiableAt_partialDeriv_of_contDiffAt hg j
  fin_cases i
  · exact (((d 0).const_mul k).add ((d' 1).const_mul (ω : ℂ))).const_mul _
  · exact (((d 1).const_mul k).sub ((d' 0).const_mul (ω : ℂ))).const_mul _
  · exact hf.differentiableAt two_ne_zero

theorem differentiableAt_modeB {k : ℂ} {ω : ℝ} {f g : Cross → ℂ} {p : Cross}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (i : Fin 3) :
    DifferentiableAt ℝ (fun q => modeB k ω f g q i) p :=
  differentiableAt_modeE hg hf.neg i

/-- The derivatives of the transverse components of `modeE`. -/
private theorem partialDeriv_modeE {k : ℂ} {ω : ℝ} {f g : Cross → ℂ} {p : Cross}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (i : Fin 2) :
    partialDeriv i (fun q => modeE k ω f g q 0) p
        = I / gammaSq k ω * (k * partialDeriv i (partialDeriv 0 f) p
          + ω * partialDeriv i (partialDeriv 1 g) p) ∧
      partialDeriv i (fun q => modeE k ω f g q 1) p
        = I / gammaSq k ω * (k * partialDeriv i (partialDeriv 1 f) p
          + -ω * partialDeriv i (partialDeriv 0 g) p) := by
  refine ⟨partialDeriv_combination hf hg _ _ _ i 0 1, ?_⟩
  rw [← partialDeriv_combination hf hg _ _ _ i 1 0]
  simp only [modeE, Matrix.cons_val_one, Matrix.cons_val_zero, neg_mul, ← sub_eq_add_neg]

/-- **Every pair of solutions of the Helmholtz equation gives a wave in the tube.** -/
theorem isGuideAmplitude_mode {k : ℂ} {ω : ℝ} {f g : Cross → ℂ} {p : Cross}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (hγ : gammaSq k ω ≠ 0)
    (hΔf : crossLaplacian f p + gammaSq k ω * f p = 0)
    (hΔg : crossLaplacian g p + gammaSq k ω * g p = 0) :
    IsGuideAmplitude k ω (modeE k ω f g) (modeB k ω f g) p := by
  have hn : ContDiffAt ℝ 2 (fun q => -f q) p := hf.neg
  have nn : ∀ i j : Fin 2, partialDeriv i (partialDeriv j fun q => -f q) p
      = -partialDeriv i (partialDeriv j f) p := by
    intro i j
    have e : (partialDeriv j fun q => -f q) = fun q => -partialDeriv j f q :=
      funext fun _ => partialDeriv_neg
    rw [e, partialDeriv_neg]
  have e := fun i => partialDeriv_modeE (k := k) (ω := ω) hf hg i
  have b := fun i => partialDeriv_modeE (k := k) (ω := ω) hg hn i
  have cf := partialDeriv_comm_of_contDiffAt hf 0 1
  have cg := partialDeriv_comm_of_contDiffAt hg 0 1
  rw [crossLaplacian] at hΔf hΔg
  have hE : ∀ i : Fin 3, partialDeriv 0 (fun q => modeE k ω f g q 2) p
      = partialDeriv 0 f p ∧ partialDeriv 1 (fun q => modeE k ω f g q 2) p = partialDeriv 1 f p :=
    fun _ => ⟨rfl, rfl⟩
  have hB : partialDeriv 0 (fun q => modeB k ω f g q 2) p = partialDeriv 0 g p
      ∧ partialDeriv 1 (fun q => modeB k ω f g q 2) p = partialDeriv 1 g p := ⟨rfl, rfl⟩
  have hb0 : ∀ i, partialDeriv i (fun q => modeB k ω f g q 0) p
      = I / gammaSq k ω * (k * partialDeriv i (partialDeriv 0 g) p
        - ω * partialDeriv i (partialDeriv 1 f) p) := by
    intro i
    rw [modeB, (b i).1, nn]
    ring
  have hb1 : ∀ i, partialDeriv i (fun q => modeB k ω f g q 1) p
      = I / gammaSq k ω * (k * partialDeriv i (partialDeriv 1 g) p
        + ω * partialDeriv i (partialDeriv 0 f) p) := by
    intro i
    rw [modeB, (b i).2, nn]
    ring
  have vb := modeB_apply k ω f g p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(e 0).1, (e 1).2, cg]
    change _ + I * k * f p = 0
    linear_combination (I / gammaSq k ω * k) * hΔf
      - (I * k * f p) * (div_self hγ : gammaSq k ω / gammaSq k ω = 1)
  · rw [hB.2, vb]
    simp only [modeE, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    rw [gammaSq]
    linear_combination (norm := ring_nf)
      (-(partialDeriv 1 g p)) * ((ω : ℂ) ^ 2 - k ^ 2) * I_sq
    simp only [I_sq]
    ring
  · rw [hB.1, vb]
    simp only [modeE, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    rw [gammaSq]
    simp only [I_sq]
    ring
  · rw [hb1, hb0, ← cg]
    change _ = -(I * ω) * f p
    linear_combination (I / gammaSq k ω * ω) * hΔf
      - (I * ω * f p) * (div_self hγ : gammaSq k ω / gammaSq k ω = 1)
  · rw [hb0, hb1, ← cf]
    change _ + I * k * g p = 0
    linear_combination (I / gammaSq k ω * k) * hΔg
      - (I * k * g p) * (div_self hγ : gammaSq k ω / gammaSq k ω = 1)
  · rw [(hE 0).2, vb]
    simp only [modeE, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    rw [gammaSq]
    simp only [I_sq]
    ring
  · rw [(hE 0).1, vb]
    simp only [modeE, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    rw [gammaSq]
    simp only [I_sq]
    ring
  · rw [(e 0).2, (e 1).1, cf]
    change _ = I * ω * g p
    linear_combination (-(I / gammaSq k ω * ω)) * hΔg
      + (I * ω * g p) * (div_self hγ : gammaSq k ω / gammaSq k ω = 1)

/-- **The longitudinal component `E_z` solves the Helmholtz equation** `(Δ + γ²) E_z = 0`. -/
theorem IsGuideAmplitude.helmholtz_E {k : ℂ} {ω : ℝ} {e b : Cross → Fin 3 → ℂ}
    {U : Set Cross} {p : Cross} (hU : IsOpen U) (h : ∀ q ∈ U, IsGuideAmplitude k ω e b q)
    (hp : p ∈ U) (hf : ContDiffAt ℝ 2 (fun q => e q 2) p)
    (hg : ContDiffAt ℝ 2 (fun q => b q 2) p) (hγ : gammaSq k ω ≠ 0) :
    crossLaplacian (fun q => e q 2) p + gammaSq k ω * e p 2 = 0 := by
  set f := fun q => e q 2 with hfd
  set g := fun q => b q 2 with hgd
  have hn : ContDiffAt ℝ 2 (fun q => -f q) p := hf.neg
  have ee : ∀ i : Fin 3, (fun q => e q i) =ᶠ[𝓝 p] fun q => modeE k ω f g q i := fun i => by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact congrFun ((h q hq).eq_modeE hγ) i
  have eb : ∀ i : Fin 3, (fun q => b q i) =ᶠ[𝓝 p] fun q => modeB k ω f g q i := fun i => by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact congrFun ((h q hq).eq_modeB hγ) i
  have nn : ∀ i j : Fin 2, partialDeriv i (partialDeriv j fun q => -f q) p
      = -partialDeriv i (partialDeriv j f) p := by
    intro i j
    have e' : (partialDeriv j fun q => -f q) = fun q => -partialDeriv j f q :=
      funext fun _ => partialDeriv_neg
    rw [e', partialDeriv_neg]
  have c := partialDeriv_comm_of_contDiffAt hg 0 1
  have div := (h p hp).gauss
  rw [partialDeriv_congr_of_eventuallyEq (ee 0), partialDeriv_congr_of_eventuallyEq (ee 1),
    (partialDeriv_modeE hf hg 0).1, (partialDeriv_modeE hf hg 1).2, c,
    show e p 2 = f p from rfl] at div
  have amp := (h p hp).ampere_z
  rw [partialDeriv_congr_of_eventuallyEq (eb 1), partialDeriv_congr_of_eventuallyEq (eb 0),
    modeB, (partialDeriv_modeE hg hn 0).2, (partialDeriv_modeE hg hn 1).1, nn, nn, ← c,
    show e p 2 = f p from rfl] at amp
  have one := (div_self hγ : gammaSq k ω / gammaSq k ω = 1)
  have hk : k * (crossLaplacian f p + gammaSq k ω * f p) = 0 := by
    have : I / gammaSq k ω * (k * (crossLaplacian f p + gammaSq k ω * f p)) = 0 := by
      rw [crossLaplacian]
      linear_combination div + (I * k * f p) * one
    simpa [I_ne_zero, hγ] using this
  have hω : (ω : ℂ) * (crossLaplacian f p + gammaSq k ω * f p) = 0 := by
    have : I / gammaSq k ω * (ω * (crossLaplacian f p + gammaSq k ω * f p)) = 0 := by
      rw [crossLaplacian]
      linear_combination amp + (I * ω * f p) * one
    simpa [I_ne_zero, hγ] using this
  by_contra hne
  have h1 := (mul_eq_zero.1 hk).resolve_right hne
  have h2 := (mul_eq_zero.1 hω).resolve_right hne
  exact hγ (by rw [gammaSq, h1, h2]; ring)

/-- **The longitudinal component `B_z` solves the Helmholtz equation** `(Δ + γ²) B_z = 0`. -/
theorem IsGuideAmplitude.helmholtz_B {k : ℂ} {ω : ℝ} {e b : Cross → Fin 3 → ℂ}
    {U : Set Cross} {p : Cross} (hU : IsOpen U) (h : ∀ q ∈ U, IsGuideAmplitude k ω e b q)
    (hp : p ∈ U) (hf : ContDiffAt ℝ 2 (fun q => e q 2) p)
    (hg : ContDiffAt ℝ 2 (fun q => b q 2) p) (hγ : gammaSq k ω ≠ 0) :
    crossLaplacian (fun q => b q 2) p + gammaSq k ω * b p 2 = 0 :=
  IsGuideAmplitude.helmholtz_E (e := b) (b := fun q i => -e q i) hU (fun q hq => (h q hq).dual)
    hp hg hf.neg hγ

/-- **A perfectly conducting wall** with the normal `n = (n_x, n_y, 0)`: `n × E = 0` and
`n · B = 0`. -/
structure AtWall (n : Cross) (e b : Fin 3 → ℂ) : Prop where
  /-- The longitudinal electric field vanishes. -/
  longitudinal : e 2 = 0
  /-- The tangential electric field in the cross section vanishes. -/
  tangential : (n 0 : ℂ) * e 1 - n 1 * e 0 = 0
  /-- The normal magnetic field vanishes. -/
  normal : (n 0 : ℂ) * b 0 + n 1 * b 1 = 0

/-- The derivative `n · ∇u` in the direction `n` of the cross section. -/
noncomputable def normalDeriv (n : Cross) (u : Cross → ℂ) (p : Cross) : ℂ :=
  n 0 * partialDeriv 0 u p + n 1 * partialDeriv 1 u p

/-- **The conditions at a conducting wall** are `E_z = 0` and `∂_n B_z = 0`, at a point of a wall
on which `E_z` vanishes, so that its derivative along the wall vanishes. -/
theorem atWall_iff {k : ℂ} {ω : ℝ} {f g : Cross → ℂ} {p n : Cross} (hγ : gammaSq k ω ≠ 0)
    (ht : normalDeriv ![-n 1, n 0] f p = 0) :
    AtWall n (modeE k ω f g p) (modeB k ω f g p) ↔ f p = 0 ∧ normalDeriv n g p = 0 := by
  have hc : I / gammaSq k ω ≠ 0 := div_ne_zero I_ne_zero hγ
  simp only [normalDeriv, Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_neg] at ht ⊢
  have h1 : (n 0 : ℂ) * modeE k ω f g p 1 - n 1 * modeE k ω f g p 0
      = I / gammaSq k ω * -(ω * ((n 0 : ℂ) * partialDeriv 0 g p + n 1 * partialDeriv 1 g p)) := by
    simp only [modeE, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination (I / gammaSq k ω * k) * ht
  have h2 : (n 0 : ℂ) * modeB k ω f g p 0 + n 1 * modeB k ω f g p 1
      = I / gammaSq k ω * (k * ((n 0 : ℂ) * partialDeriv 0 g p + n 1 * partialDeriv 1 g p)) := by
    simp only [modeB_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination (-(I / gammaSq k ω * ω)) * ht
  constructor
  · rintro ⟨hl, htan, hn⟩
    refine ⟨hl, ?_⟩
    rw [h1, mul_eq_zero, or_iff_right hc, neg_eq_zero, mul_eq_zero] at htan
    rw [h2, mul_eq_zero, or_iff_right hc, mul_eq_zero] at hn
    by_contra hne
    have hω := htan.resolve_right hne
    have hk := hn.resolve_right hne
    exact hγ (by rw [gammaSq, hω, hk]; ring)
  · rintro ⟨hl, hd⟩
    refine ⟨hl, ?_, ?_⟩
    · rw [h1, hd]
      ring
    · rw [h2, hd]
      ring

end PhysicsMath.Electromagnetism.GuidedWaves
