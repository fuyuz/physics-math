module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.FluidDynamics.Sound.Walls.Interface
public import PhysicsMath.Mathematics.TanRoots

/-!
# Walls: the mass law, and two walls with a gap

A thin wall with the mass `σ` per area moves as a whole, with the velocity of the gas on both
sides, and Newton's law gives `p_left - p_right = -iωσu`. One wall passes the part
`1/(1 + (ωσ/2Z)²)` of the intensity: for a heavy wall four times less if the mass or the frequency
is doubled. Two such walls at the distance `d` pass `1/(1 + m²((m/2) sin kd - cos kd)²)`,
`m = ωσ/Z`. Everything passes if `tan kd = 2/m`, the resonance of the two masses on the gas between
them.

## Physical assumptions
- The linear equations of sound (`Acoustics.lean`) in the gas on both sides and between.
- The walls are thin, limp and free: no stiffness, no friction, no bending waves, normal
  incidence (approximations).
- No wave comes from the far side.

## Main definitions
- `IsWall σ ω ...`, `IsSingleWall`, `IsDoubleWall`

## Main results
- `exists_isSingleWall`, `exists_isDoubleWall`
- `IsSingleWall.transmission`: the mass law
- `IsDoubleWall.transmission`, `IsDoubleWall.transmits_all_iff`
- `tendsto_first_resonance`: `ω²σd/(2ρc²) → 1` for a light gas between heavy walls
- `double_beats_single_iff`: for `0 < kd < π` two walls are better than one of the double mass
  exactly if `μ < kd tan(kd/2)`, `μ = 2ρd/σ`
-/

@[expose] public section

open Set Filter Real PhysicsMath.Mathematics
open Complex (I exp)
open scoped Topology

namespace PhysicsMath.FluidDynamics.Sound

/-- The conditions at a **thin wall** with the mass `σ` per area between the amplitudes on its
left and right side at the place of the wall: one velocity, and Newton's law
`-iωσu = p_left - p_right`. -/
structure IsWall (σ ω : ℝ) (pl ul pr ur : ℂ) : Prop where
  velocity : ul = ur
  newton : -(I * ω * σ * ul) = pl - pr

/-- One wall at `z = 0` in a gas, hit by a wave with the amplitude `a` from the left. -/
structure IsSingleWall (ρ c σ ω : ℝ) (a : ℂ) (p₁ u₁ p₂ u₂ : ℝ → ℂ) : Prop where
  left : IsSoundPhasor ρ c ω p₁ u₁
  right : IsSoundPhasor ρ c ω p₂ u₂
  wall : IsWall σ ω (p₁ 0) (u₁ 0) (p₂ 0) (u₂ 0)
  incident : (p₁ 0 + (ρ * c : ℝ) * u₁ 0) / 2 = a
  outgoing : p₂ 0 - (ρ * c : ℝ) * u₂ 0 = 0

/-- Two walls at `z = 0` and `z = d`. -/
structure IsDoubleWall (ρ c σ ω d : ℝ) (a : ℂ) (p₁ u₁ p₂ u₂ p₃ u₃ : ℝ → ℂ) : Prop where
  left : IsSoundPhasor ρ c ω p₁ u₁
  gap : IsSoundPhasor ρ c ω p₂ u₂
  right : IsSoundPhasor ρ c ω p₃ u₃
  first : IsWall σ ω (p₁ 0) (u₁ 0) (p₂ 0) (u₂ 0)
  second : IsWall σ ω (p₂ d) (u₂ d) (p₃ d) (u₃ d)
  incident : (p₁ 0 + (ρ * c : ℝ) * u₁ 0) / 2 = a
  outgoing : p₃ d - (ρ * c : ℝ) * u₃ d = 0

variable {ρ c σ ω d : ℝ} {a : ℂ} {p₁ u₁ p₂ u₂ p₃ u₃ : ℝ → ℂ}

/-- **The mass law**: a wall passes the part `1/(1 + (ωσ/2Z)²)` of the intensity, `Z = ρc`. -/
theorem IsSingleWall.transmission (h : IsSingleWall ρ c σ ω a p₁ u₁ p₂ u₂) (hρ : 0 < ρ)
    (hc : 0 < c) :
    ‖p₂ 0‖ ^ 2 = ‖a‖ ^ 2 / (1 + (ω * σ / (2 * (ρ * c))) ^ 2) := by
  set Z := ρ * c with hZ
  have hZ0 : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_pos hρ hc).ne'
  set m := ω * σ / (2 * Z) with hm
  have e : a = p₂ 0 * (1 - m * I) := by
    have h1 := h.incident
    have h2 := h.wall.newton
    have h3 := h.wall.velocity
    have h4 := h.outgoing
    rw [← hZ] at h1 h4
    have hu : u₂ 0 = p₂ 0 / Z := by
      rw [eq_div_iff hZ0, mul_comm]
      exact (sub_eq_zero.1 h4).symm
    have hmZ : ((ω : ℂ) * σ) = 2 * m * Z := by
      rw [hm]
      push_cast
      field_simp
    rw [h3, hu] at h1 h2
    have h5 : p₁ 0 = p₂ 0 - I * (2 * m * Z) * (p₂ 0 / Z) := by
      rw [← hmZ]
      linear_combination -h2
    rw [← h1, h5]
    field_simp
    ring
  have hn : ‖(1 : ℂ) - m * I‖ ^ 2 = 1 + m ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h1 : (1 + m ^ 2) ≠ 0 := by positivity
  rw [e, norm_mul, mul_pow, hn, mul_div_cancel_right₀ _ h1]

/-- The incident amplitude in terms of the transmitted one for two walls:
`a = p₃ (C - mS - i(mC + S - m²S/2))` with `C = cos kd`, `S = sin kd`, `m = ωσ/Z`. -/
theorem IsDoubleWall.incident_eq (h : IsDoubleWall ρ c σ ω d a p₁ u₁ p₂ u₂ p₃ u₃) (hρ : 0 < ρ)
    (hc : 0 < c) :
    let C := Real.cos (ω / c * d)
    let S := Real.sin (ω / c * d)
    let m := ω * σ / (ρ * c)
    a = p₃ d * (((C - m * S : ℝ) : ℂ) - ((m * C + S - m ^ 2 * S / 2 : ℝ) : ℂ) * I) := by
  intro C S m
  set Z := ρ * c with hZ
  set k := ω / c with hk
  have hZ0 : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_pos hρ hc).ne'
  have hmZ : ((ω : ℂ) * σ) = m * Z := by
    have : m * Z = ω * σ := div_mul_cancel₀ _ (mul_pos hρ hc).ne'
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, this]
  -- the second wall
  have hu3 : u₃ d = p₃ d / Z := by
    rw [eq_div_iff hZ0, mul_comm]
    have h4 := h.outgoing
    rw [← hZ] at h4
    exact (sub_eq_zero.1 h4).symm
  have hu2d : Z * u₂ d = p₃ d := by
    rw [h.second.velocity, hu3, mul_div_cancel₀ _ hZ0]
  have hp2d : p₂ d = p₃ d * (1 - m * I) := by
    have h2 := h.second.newton
    rw [h.second.velocity, hu3] at h2
    have h5 : p₂ d = p₃ d - I * (m * Z) * (p₃ d / Z) := by
      rw [← hmZ]
      linear_combination -h2
    rw [h5]
    field_simp
  -- through the gap
  obtain ⟨hpd, hud⟩ := h.gap.eq_waves hρ hc d
  rw [← hZ, ← hk] at hpd hud
  set A := (p₂ 0 + Z * u₂ 0) / 2 with hA
  set B := (p₂ 0 - Z * u₂ 0) / 2 with hB
  have hC : C = Real.cos (k * d) := rfl
  have hS : S = Real.sin (k * d) := rfl
  have he : exp (I * k * d) = C + S * I := by
    rw [hC, hS]
    rw [mul_assoc, mul_comm I, ← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have he' : exp (-(I * k * d)) = C - S * I := by
    rw [show -(I * k * d) = ((-(k * d) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hC, hS,
      Complex.ofReal_neg]
    ring
  rw [he, he', hp2d] at hpd
  rw [he, he', hu2d] at hud
  have hCS : (C : ℂ) ^ 2 + (S : ℂ) ^ 2 = 1 := by
    have := Real.cos_sq_add_sin_sq (k * d)
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    exact_mod_cast this
  have hA' : A * 2 = p₃ d * (2 - m * I) * (C - S * I) := by
    have hsum : p₃ d * (2 - m * I) = 2 * A * (C + S * I) := by
      linear_combination hpd + hud
    linear_combination (-(C - S * I : ℂ)) * hsum - 2 * A * hCS
      + 2 * A * (S : ℂ) ^ 2 * Complex.I_sq
  have hB' : B * 2 = -(p₃ d * (m * I) * (C + S * I)) := by
    have hdif : -(p₃ d * (m * I)) = 2 * B * (C - S * I) := by
      linear_combination hpd - hud
    linear_combination (-(C + S * I : ℂ)) * hdif - 2 * B * hCS
      + 2 * B * (S : ℂ) ^ 2 * Complex.I_sq
  have hp20 : p₂ 0 = A + B := by
    rw [hA, hB]
    ring
  have hu20 : Z * u₂ 0 = A - B := by
    rw [hA, hB]
    ring
  clear_value A B
  -- the first wall
  have h2 := h.first.newton
  rw [h.first.velocity] at h2
  have h1 := h.incident
  rw [← hZ, h.first.velocity] at h1
  have h5 : p₁ 0 = p₂ 0 - m * I * (Z * u₂ 0) := by
    linear_combination -h2 - I * u₂ 0 * hmZ
  rw [← h1, h5, hu20, hp20]
  push_cast
  linear_combination ((2 - m * I) / 4 : ℂ) * hA' + (m * I / 4 : ℂ) * hB'
    + (p₃ d * ((m : ℂ) * S - (m : ℂ) ^ 2 * S * I / 2)) * Complex.I_sq

/-- The problem of the single wall has a solution for every incident amplitude. -/
theorem exists_isSingleWall (hρ : 0 < ρ) (hc : 0 < c) (σ ω : ℝ) (a : ℂ) :
    ∃ p₁ u₁ p₂ u₂, IsSingleWall ρ c σ ω a p₁ u₁ p₂ u₂ := by
  have hZ : ((ρ * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_pos hρ hc).ne'
  set m : ℝ := ω * σ / (2 * (ρ * c)) with hm
  have hmZ : (ω : ℂ) * σ = 2 * m * (ρ * c : ℝ) := by
    have h : ω * σ = 2 * m * (ρ * c) := by
      rw [hm]
      have := (mul_pos hρ hc).ne'
      field_simp
    exact_mod_cast h
  have h1 : (1 : ℂ) - m * I ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  set P : ℂ := a / (1 - m * I) with hP
  have haP : a = P * (1 - m * I) := (div_mul_cancel₀ _ h1).symm
  refine ⟨_, _, _, _, isSoundPhasor_waves hρ.ne' hc.ne' a (a - P),
    isSoundPhasor_waves hρ.ne' hc.ne' P 0, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one,
    add_zero, sub_zero]
  · rw [show a - (a - P) = P by ring]
  · rw [show a - (a - P) = P by ring]
    have e : I * ω * σ * (P / (ρ * c : ℝ)) = 2 * m * I * P := by
      rw [mul_assoc I, hmZ]
      field_simp
    rw [e]
    linear_combination (-2 : ℂ) * haP
  · rw [mul_div_cancel₀ _ hZ]
    ring
  · rw [mul_div_cancel₀ _ hZ, sub_self]

/-- The problem of the two walls has a solution for every incident amplitude. -/
theorem exists_isDoubleWall (hρ : 0 < ρ) (hc : 0 < c) (σ ω d : ℝ) (a : ℂ) :
    ∃ p₁ u₁ p₂ u₂ p₃ u₃, IsDoubleWall ρ c σ ω d a p₁ u₁ p₂ u₂ p₃ u₃ := by
  have hZ : ((ρ * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_pos hρ hc).ne'
  set m : ℝ := ω * σ / (ρ * c) with hm
  have hmZ : (ω : ℂ) * σ = m * (ρ * c : ℝ) := by
    have h : ω * σ = m * (ρ * c) := (div_mul_cancel₀ _ (mul_pos hρ hc).ne').symm
    exact_mod_cast h
  -- the solution with a given transmitted wave `P`
  have build : ∀ P : ℂ, ∃ a p₁ u₁ p₂ u₂ p₃ u₃,
      IsDoubleWall ρ c σ ω d a p₁ u₁ p₂ u₂ p₃ u₃ ∧ p₃ d = P := by
    intro P
    set E : ℂ := exp (I * (ω / c : ℝ) * d) with hE
    have hE' : exp (-(I * (ω / c : ℝ) * d)) = E⁻¹ := Complex.exp_neg _
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    set α : ℂ := P * (2 - m * I) / 2 / E with hα
    set β : ℂ := -(P * (m * I) / 2) * E with hβ
    set p0 : ℂ := α + β with hp0
    set v0 : ℂ := (α - β) / (ρ * c : ℝ) with hv0
    set pl : ℂ := p0 - I * ω * σ * v0 with hpl
    set A : ℂ := (pl + (ρ * c : ℝ) * v0) / 2 with hA
    set B : ℂ := (pl - (ρ * c : ℝ) * v0) / 2 with hB
    refine ⟨A, _, _, _, _, _, _, ⟨isSoundPhasor_waves hρ.ne' hc.ne' A B,
      isSoundPhasor_waves hρ.ne' hc.ne' α β, isSoundPhasor_waves hρ.ne' hc.ne' (P / E) 0,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    all_goals simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one,
      zero_mul, add_zero, sub_zero, ← hE, hE']
    · rw [show A - B = (ρ * c : ℝ) * v0 by rw [hA, hB]; ring, mul_div_cancel_left₀ _ hZ]
    · rw [show A - B = (ρ * c : ℝ) * v0 by rw [hA, hB]; ring, mul_div_cancel_left₀ _ hZ,
        show A + B = pl by rw [hA, hB]; ring, ← hp0, hpl]
      ring
    · congr 1
      rw [hα, hβ]
      field_simp
      ring
    · have e1 : α * E - β * E⁻¹ = P := by
        rw [hα, hβ]
        field_simp
        ring
      have e2 : α * E + β * E⁻¹ = P * (1 - m * I) := by
        rw [hα, hβ]
        field_simp
        ring
      rw [e1, e2, div_mul_cancel₀ _ hE0, mul_assoc I, mul_assoc I, hmZ]
      field_simp
      ring
    · rw [show A - B = (ρ * c : ℝ) * v0 by rw [hA, hB]; ring, mul_div_cancel_left₀ _ hZ,
        show A + B = pl by rw [hA, hB]; ring, hA]
    · rw [mul_div_cancel₀ _ hZ, sub_self]
    · exact div_mul_cancel₀ _ hE0
  -- the incident wave is proportional to the transmitted one
  set C := Real.cos (ω / c * d)
  set S := Real.sin (ω / c * d)
  set D : ℂ := ((C - m * S : ℝ) : ℂ) - ((m * C + S - m ^ 2 * S / 2 : ℝ) : ℂ) * I with hD
  have hD0 : D ≠ 0 := fun h => by
    have h1 : C - m * S = 0 := by simpa [hD, -Complex.ofReal_sub] using congrArg Complex.re h
    have h2 : m ^ 2 * S / 2 - (m * C + S) = 0 := by
      simpa [hD, -Complex.ofReal_sub, -Complex.ofReal_add] using congrArg Complex.im h
    have hCS : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hC : C = m * S := by linarith
    rw [hC] at h2 hCS
    have h3 : S * (1 + m ^ 2 / 2) = 0 := by linear_combination -h2
    have hS : S = 0 := (mul_eq_zero.1 h3).resolve_right (by positivity)
    rw [hS] at hCS
    norm_num at hCS
  obtain ⟨a', p₁, u₁, p₂, u₂, p₃, u₃, h, hP⟩ := build (a / D)
  have e := h.incident_eq hρ hc
  dsimp only at e
  rw [hP, ← hm, ← hD, div_mul_cancel₀ _ hD0] at e
  exact ⟨p₁, u₁, p₂, u₂, p₃, u₃, e ▸ h⟩

/-- **Two walls**: the part `1/(1 + m²((m/2) sin kd - cos kd)²)` of the intensity passes,
`m = ωσ/Z`, `k = ω/c`. -/
theorem IsDoubleWall.transmission (h : IsDoubleWall ρ c σ ω d a p₁ u₁ p₂ u₂ p₃ u₃) (hρ : 0 < ρ)
    (hc : 0 < c) :
    let m := ω * σ / (ρ * c)
    ‖p₃ d‖ ^ 2
      = ‖a‖ ^ 2 / (1 + m ^ 2 * (m / 2 * Real.sin (ω / c * d) - Real.cos (ω / c * d)) ^ 2) := by
  intro m
  have e := h.incident_eq hρ hc
  dsimp only at e
  set C := Real.cos (ω / c * d)
  set S := Real.sin (ω / c * d)
  have hCS : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hn : ‖((C - m * S : ℝ) : ℂ) - ((m * C + S - m ^ 2 * S / 2 : ℝ) : ℂ) * I‖ ^ 2
      = 1 + m ^ 2 * (m / 2 * S - C) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero, zero_sub]
    linear_combination hCS
  have h1 : (1 + m ^ 2 * (m / 2 * S - C) ^ 2) ≠ 0 := by positivity
  rw [e, norm_mul, mul_pow, hn, mul_div_cancel_right₀ _ h1]

/-- **Everything passes** (for `a ≠ 0`, `m ≠ 0`) exactly if `cos kd = (m/2) sin kd`, that is
`tan kd = 2/m`. -/
theorem IsDoubleWall.transmits_all_iff (h : IsDoubleWall ρ c σ ω d a p₁ u₁ p₂ u₂ p₃ u₃)
    (hρ : 0 < ρ) (hc : 0 < c) (ha : a ≠ 0) (hm : ω * σ ≠ 0) :
    ‖p₃ d‖ = ‖a‖ ↔
      Real.cos (ω / c * d) = ω * σ / (ρ * c) / 2 * Real.sin (ω / c * d) := by
  have e := h.transmission hρ hc
  dsimp only at e
  set m := ω * σ / (ρ * c) with hmm
  set X := m / 2 * Real.sin (ω / c * d) - Real.cos (ω / c * d) with hX
  have hm0 : m ≠ 0 := div_ne_zero hm (mul_pos hρ hc).ne'
  have hd : (1 + m ^ 2 * X ^ 2) ≠ 0 := by positivity
  have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), e, div_eq_iff hd]
  constructor
  · intro h1
    have h2 : m ^ 2 * X ^ 2 = 0 := by
      have h3 : ‖a‖ ^ 2 * (m ^ 2 * X ^ 2) = 0 := by linear_combination -h1
      exact (mul_eq_zero.1 h3).resolve_left ha2
    have h4 : X = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd (sq_eq_zero_iff.1 h) hm0
      · exact sq_eq_zero_iff.1 h
    exact (sub_eq_zero.1 h4).symm
  · intro h1
    have h4 : X = 0 := sub_eq_zero.2 h1.symm
    rw [h4]
    ring

/-! ### The resonance of the two walls -/

/-- **The first resonance.** With `x = kd` and `μ = 2ρd/σ` the condition `tan kd = 2/m` reads
`x tan x = μ`. It has exactly one solution in `(0, π/2)`. -/
theorem existsUnique_resonance {μ : ℝ} (hμ : 0 < μ) :
    ∃! x, x ∈ Ioo 0 (π / 2) ∧ x * tan x = μ := by
  have hmono : StrictMonoOn (fun x => x * tan x) (Ico 0 (π / 2)) := fun x hx y hy hxy => by
    have hsub : Ico 0 (π / 2) ⊆ Ioo (-(π / 2)) (π / 2) := fun z hz =>
      ⟨lt_of_lt_of_le (neg_neg_of_pos (half_pos pi_pos)) hz.1, hz.2⟩
    have htan := strictMonoOn_tan (hsub hx) (hsub hy) hxy
    have h0 : 0 ≤ tan x := tan_nonneg_of_nonneg_of_le_pi_div_two hx.1 hx.2.le
    exact mul_lt_mul'' hxy htan hx.1 h0
  -- a point where `x tan x` exceeds `μ`
  set b := arctan (μ + 1) with hb
  have hb1 : π / 4 ≤ b := by
    rw [hb, ← arctan_one]
    exact arctan_strictMono.monotone (by linarith)
  have hb2 : b < π / 2 := arctan_lt_pi_div_two _
  set x₁ := max 1 b with hx₁
  have hx₁2 : x₁ < π / 2 := max_lt (by linarith [pi_gt_three]) hb2
  have hx₁0 : 0 < x₁ := one_pos.trans_le (le_max_left _ _)
  have hbig : μ < x₁ * tan x₁ := by
    have h1 : μ + 1 ≤ tan x₁ := by
      rw [← tan_arctan (μ + 1), ← hb]
      refine strictMonoOn_tan.monotoneOn ⟨?_, hb2⟩ ⟨?_, hx₁2⟩ (le_max_right _ _)
      · linarith [pi_pos]
      · linarith [pi_pos]
    have h2 : tan x₁ ≤ x₁ * tan x₁ := le_mul_of_one_le_left (by linarith) (le_max_left _ _)
    linarith
  have hcont : ContinuousOn (fun x => x * tan x) (Icc 0 x₁) := by
    refine continuousOn_id.mul (continuousOn_tan_Ioo.mono fun z hz => ?_)
    exact ⟨lt_of_lt_of_le (neg_neg_of_pos (half_pos pi_pos)) hz.1, hz.2.trans_lt hx₁2⟩
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Ioo hx₁0.le hcont
    (show μ ∈ Ioo (0 * tan 0) (x₁ * tan x₁) from ⟨by simpa using hμ, hbig⟩)
  have hxm : x ∈ Ioo 0 (π / 2) := ⟨hx.1, hx.2.trans hx₁2⟩
  refine ⟨x, ⟨hxm, hxe⟩, fun y hy => ?_⟩
  exact hmono.injOn (Ioo_subset_Ico_self hy.1) (Ioo_subset_Ico_self hxm) (hy.2.trans hxe.symm)

/-- **A light gas between heavy walls** (`μ = 2ρd/σ → 0`): the lowest root obeys `x²/μ → 1`, that
is `ω²σd/(2ρc²) → 1`: two masses on a spring. -/
theorem tendsto_first_resonance {x : ℝ → ℝ}
    (hx : ∀ μ, 0 < μ → x μ ∈ Ioo 0 (π / 2) ∧ x μ * tan (x μ) = μ) :
    Tendsto (fun μ => x μ ^ 2 / μ) (𝓝[>] 0) (𝓝 1) := by
  have hev : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0 < μ := self_mem_nhdsWithin
  have h0 : Tendsto x (𝓝[>] 0) (𝓝 0) := by
    have hs : Tendsto (fun μ : ℝ => √μ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (hev.mono fun μ hμ => (hx μ hμ).1.1.le) (hev.mono fun μ hμ => ?_) hs
    obtain ⟨h1, h2⟩ := hx μ hμ
    refine le_sqrt_of_sq_le ?_
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (le_tan h1.1.le h1.2) h1.1.le).trans_eq h2
  have h0' : Tendsto x (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, hev.mono fun μ hμ => (hx μ hμ).1.1.ne'⟩
  have ht : Tendsto (fun y => tan y / y) (𝓝[≠] 0) (𝓝 1) := by
    have h := (hasDerivAt_tan (x := 0) (by simp)).tendsto_slope_zero
    simp only [zero_add, tan_zero, sub_zero, cos_zero, one_pow, div_one, smul_eq_mul] at h
    exact h.congr fun y => by rw [inv_mul_eq_div]
  have h := (ht.comp h0').inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' (hev.mono fun μ hμ => ?_)
  obtain ⟨h1, h2⟩ := hx μ hμ
  have htan : 0 < tan (x μ) := tan_pos_of_pos_of_lt_pi_div_two h1.1 h1.2
  have h3 := h1.1.ne'
  have h4 := htan.ne'
  simp only [Function.comp_apply]
  rw [inv_div, div_eq_div_iff h4 hμ.ne']
  linear_combination (-(x μ)) * h2

/-- **When two walls beat one of the double mass.** One wall with the mass `2σ` passes
`1/(1 + m²)`, two walls `1/(1 + m²((m/2) sin x - cos x)²)`, with `m = 2x/μ`. For `0 < x < π` the
two walls pass less exactly if `μ < x tan(x/2)`. -/
theorem double_beats_single_iff {x μ : ℝ} (hx : x ∈ Ioo 0 π) (hμ : 0 < μ) :
    1 < |2 * x / μ / 2 * sin x - cos x| ↔ μ < x * tan (x / 2) := by
  have hs : 0 < sin x := sin_pos_of_mem_Ioo hx
  have hc : 0 < cos (x / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
  have htan : tan (x / 2) * (1 + cos x) = sin x := by
    have h1 : sin x = 2 * sin (x / 2) * cos (x / 2) := by
      rw [← sin_two_mul]
      ring_nf
    have h2 : 1 + cos x = 2 * cos (x / 2) ^ 2 := by
      rw [cos_sq, show 2 * (x / 2) = x by ring]
      ring
    rw [h1, h2, tan_eq_sin_div_cos]
    have := hc.ne'
    field_simp
  have hcos : -1 < cos x := by
    have h := strictAntiOn_cos ⟨hx.1.le, hx.2.le⟩ (right_mem_Icc.2 pi_pos.le) hx.2
    rwa [cos_pi] at h
  have h1 : 0 < 1 + cos x := by linarith
  have hlow : -1 ≤ 2 * x / μ / 2 * sin x - cos x := by
    have h2 : 0 ≤ 2 * x / μ / 2 * sin x := by
      have := hx.1
      positivity
    linarith [cos_le_one x]
  have e : 2 * x / μ / 2 * sin x = x * sin x / μ := by ring
  have e2 : x * tan (x / 2) = x * sin x / (1 + cos x) := by
    rw [eq_div_iff h1.ne', mul_assoc, htan]
  rw [lt_abs, or_iff_left (not_lt.2 (by linarith)), e, e2, lt_sub_iff_add_lt, lt_div_iff₀ hμ,
    lt_div_iff₀ h1, mul_comm μ]

end PhysicsMath.FluidDynamics.Sound
