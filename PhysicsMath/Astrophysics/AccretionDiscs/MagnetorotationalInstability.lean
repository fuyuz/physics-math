module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import PhysicsMath.Astrophysics.AccretionDiscs.ShearingSheet

/-!
# The magnetorotational instability

A disc whose angular velocity decreases outwards is stable without a magnetic field
(`Rayleigh.lean`), and unstable with a weak vertical one (Balbus and Hawley). A plane wave
`e^(ikz - iωt)` of the local equations obeys
`ω⁴ - ω² (κ² + 2ω_A²) + ω_A² (ω_A² - 2qΩ²) = 0`, `ω_A = k B₀/√ρ`, `κ² = 2(2-q) Ω²`.

## Physical assumptions
The local equations of `ShearingSheet.lean`.

## Main definitions
- `mriPolynomial Ω q a ω`, with `a = ω_A²`
- `IsHillOscillator Ω q a ξ η vξ vη`: a particle near a circular orbit, tied to it by a spring

## Main results
- `exists_planeWave_iff`: **the dispersion relation**
- `exists_unstable_iff`: **unstable iff `0 < ω_A² < 2qΩ²`** (for `q ≤ 2`)
- `abs_im_le_of_mriPolynomial`, `mriPolynomial_fastest`: **the fastest waves grow at the rate
  `qΩ/2`**, at `ω_A² = (q - q²/4) Ω²` (a wave has this value if `0 < q < 4`), whatever the strength
  of the field
- `solvesLocalDisc_channel_iff`: waves `cos kz`, `sin kz` solve the equations iff the amplitudes
  obey the equations of a mass on a spring in orbit
- `exists_unstable_flow`: solutions of the full nonlinear equations that begin with a disturbance as
  small as one likes and grow without bound
- `exists_unstable_flow_of_field`: this happens for every field `B₀ ≠ 0`, however weak
- `IsHillOscillator.of_spring`: **two masses joined by a spring** in orbit obey these equations

## Not covered
Waves that are not vertical, resistivity (which does stabilize very weak fields), stratification,
the growth of disturbances of the growing flow, and the turbulence that follows.

## References
- S. Chandrasekhar, *The stability of non-dissipative Couette flow in hydromagnetics*, Proc. Natl.
  Acad. Sci. **46**, 253 (1960)
- S. A. Balbus, J. F. Hawley, *A powerful local shear instability in weakly magnetized disks. I*,
  Astrophys. J. **376**, 214 (1991)
- S. A. Balbus, J. F. Hawley, *Instability, turbulence, and enhanced transport in accretion disks*,
  Rev. Mod. Phys. **70**, 1 (1998)
- J. Goodman, G. Xu, *Parasitic instabilities in magnetized, differentially rotating disks*,
  Astrophys. J. **432**, 213 (1994)
-/

@[expose] public section

open Filter Function Matrix Complex
open PhysicsMath.PlasmaPhysics
open scoped Topology

namespace PhysicsMath.Astrophysics.AccretionDiscs

variable {Ω q ρ B₀ k a : ℝ}

/-- The polynomial of the **dispersion relation**,
`ω⁴ - ω² (κ² + 2a) + a (a - 2qΩ²)` with `κ² = 2(2-q) Ω²` and `a = ω_A²`. -/
def mriPolynomial (Ω q a : ℝ) (ω : ℂ) : ℂ :=
  ω ^ 4 - ω ^ 2 * (2 * (2 - q) * Ω ^ 2 + 2 * a) + a * (a - 2 * q * Ω ^ 2)

/-! ### Plane waves -/

/-- The wave `A e^(i(kz - ωt))`. -/
noncomputable def discWave (k : ℝ) (ω A : ℂ) : ℝ → ℝ → ℂ :=
  fun t z => A * exp (I * (k * z - ω * t))

/-- The equations for the amplitudes `(u_x, u_y, b_x, b_y)` of a plane wave. -/
noncomputable def mriMatrix (Ω q ρ B₀ k : ℝ) (ω : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-I * ω, -2 * Ω, -(I * k * B₀ / ρ), 0;
    (2 - q) * Ω, -I * ω, 0, -(I * k * B₀ / ρ);
    -(I * k * B₀), 0, -I * ω, 0;
    0, -(I * k * B₀), q * Ω, -I * ω]

private theorem hasDerivAt_discWave_time (k : ℝ) (ω A : ℂ) (t z : ℝ) :
    HasDerivAt (fun s => discWave k ω A s z) (-I * ω * discWave k ω A t z) t := by
  have h := ((((hasDerivAt_id' t).ofReal_comp.const_mul ω).const_sub
    ((k : ℂ) * z)).const_mul I).cexp.const_mul A
  refine h.congr_deriv ?_
  simp only [discWave, ofReal_one]
  ring

private theorem hasDerivAt_discWave_space (k : ℝ) (ω A : ℂ) (t z : ℝ) :
    HasDerivAt (discWave k ω A t) (I * k * discWave k ω A t z) z := by
  have h := ((((hasDerivAt_id' z).ofReal_comp.const_mul (k : ℂ)).sub_const
    (ω * t)).const_mul I).cexp.const_mul A
  refine h.congr_deriv ?_
  simp only [discWave, ofReal_one]
  ring

private theorem contDiff_discWave (k : ℝ) (ω A : ℂ) :
    ContDiff ℝ 1 (uncurry (discWave k ω A)) := by
  have ht : ContDiff ℝ 1 fun p : ℝ × ℝ => (p.1 : ℂ) := ofRealCLM.contDiff.comp contDiff_fst
  have hz : ContDiff ℝ 1 fun p : ℝ × ℝ => (p.2 : ℂ) := ofRealCLM.contDiff.comp contDiff_snd
  exact contDiff_const.mul
    (contDiff_const.mul ((contDiff_const.mul hz).sub (contDiff_const.mul ht))).cexp

/-- A plane wave solves the local equations iff its amplitudes solve the linear system of
`mriMatrix`. -/
theorem solvesLocalDisc_discWave_iff (ω : ℂ) (A : Fin 4 → ℂ) :
    SolvesLocalDisc Ω q ρ B₀ (discWave k ω (A 0)) (discWave k ω (A 1)) (discWave k ω (A 2))
        (discWave k ω (A 3)) ↔ mriMatrix Ω q ρ B₀ k ω *ᵥ A = 0 := by
  have hm : ∀ t z : ℝ, ∀ i : Fin 4,
      (mriMatrix Ω q ρ B₀ k ω *ᵥ A) i * exp (I * (k * z - ω * t))
      = (![deriv (fun s => discWave k ω (A 0) s z) t - 2 * Ω * discWave k ω (A 1) t z
            - B₀ / ρ * deriv (discWave k ω (A 2) t) z,
          deriv (fun s => discWave k ω (A 1) s z) t + (2 - q) * Ω * discWave k ω (A 0) t z
            - B₀ / ρ * deriv (discWave k ω (A 3) t) z,
          deriv (fun s => discWave k ω (A 2) s z) t - B₀ * deriv (discWave k ω (A 0) t) z,
          deriv (fun s => discWave k ω (A 3) s z) t - (B₀ * deriv (discWave k ω (A 1) t) z
            - q * Ω * discWave k ω (A 2) t z)] : Fin 4 → ℂ) i := by
    intro t z i
    simp only [(hasDerivAt_discWave_time _ _ _ _ _).deriv,
      (hasDerivAt_discWave_space _ _ _ _ _).deriv]
    fin_cases i <;>
      simp [mriMatrix, mulVec, dotProduct, Fin.sum_univ_four, discWave] <;> ring
  constructor
  · intro h
    funext i
    have e := hm 0 0 i
    simp only [ofReal_zero, mul_zero, sub_zero, exp_zero, mul_one] at e
    have h1 := h.momentum_x 0 0
    have h2 := h.momentum_y 0 0
    have h3 := h.induction_x 0 0
    have h4 := h.induction_y 0 0
    simp only [RCLike.ofReal_eq_complex_ofReal] at h1 h2 h3 h4
    rw [e, Pi.zero_apply]
    fin_cases i
    exacts [sub_eq_zero.2 h1, sub_eq_zero.2 h2, sub_eq_zero.2 h3, sub_eq_zero.2 h4]
  · intro h
    have z0 : ∀ t z : ℝ, ∀ i : Fin 4, _ := fun t z i =>
      (hm t z i).symm.trans (by rw [h, Pi.zero_apply, zero_mul])
    refine ⟨contDiff_discWave _ _ _, contDiff_discWave _ _ _, contDiff_discWave _ _ _,
      contDiff_discWave _ _ _, fun t z => ?_, fun t z => ?_, fun t z => ?_, fun t z => ?_⟩ <;>
      simp only [RCLike.ofReal_eq_complex_ofReal]
    · exact sub_eq_zero.1 (z0 t z 0)
    · exact sub_eq_zero.1 (z0 t z 1)
    · exact sub_eq_zero.1 (z0 t z 2)
    · exact sub_eq_zero.1 (z0 t z 3)

theorem det_mriMatrix (hρ : ρ ≠ 0) (ω : ℂ) :
    (mriMatrix Ω q ρ B₀ k ω).det = mriPolynomial Ω q (k ^ 2 * B₀ ^ 2 / ρ) ω := by
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ
  simp [mriMatrix, mriPolynomial, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  field_simp
  ring_nf
  simp only [I_sq, show I ^ 4 = 1 from I_pow_four]
  ring

/-- **The dispersion relation**: there is a plane wave `e^(ikz - iωt)` with a nonzero amplitude iff
`ω` is a root of `mriPolynomial` with `ω_A² = k² B₀²/ρ`. -/
theorem exists_planeWave_iff (hρ : ρ ≠ 0) (ω : ℂ) :
    (∃ A : Fin 4 → ℂ, A ≠ 0 ∧ SolvesLocalDisc Ω q ρ B₀ (discWave k ω (A 0))
        (discWave k ω (A 1)) (discWave k ω (A 2)) (discWave k ω (A 3))) ↔
      mriPolynomial Ω q (k ^ 2 * B₀ ^ 2 / ρ) ω = 0 := by
  rw [← det_mriMatrix hρ, ← exists_mulVec_eq_zero_iff]
  simp only [solvesLocalDisc_discWave_iff]

/-! ### Where the roots are -/

/-- For `a = ω_A² ≥ 0` the square of every root is real. -/
theorem exists_sq_eq_of_mriPolynomial (ha : 0 ≤ a) {ω : ℂ} (h : mriPolynomial Ω q a ω = 0) :
    ∃ w : ℝ, ω ^ 2 = w ∧
      w ^ 2 - w * (2 * (2 - q) * Ω ^ 2 + 2 * a) + a * (a - 2 * q * Ω ^ 2) = 0 := by
  set s := 2 * (2 - q) * Ω ^ 2 + 2 * a with hs
  set D := (2 * (2 - q) * Ω ^ 2) ^ 2 + 16 * a * Ω ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hsq := Real.sq_sqrt hD0
  have hr : ∀ w : ℝ, w = (s + √D) / 2 ∨ w = (s - √D) / 2 →
      w ^ 2 - w * s + a * (a - 2 * q * Ω ^ 2) = 0 := by
    rintro w (rfl | rfl) <;> simp only [hs, hD] at hsq ⊢ <;> linear_combination (1 / 4 : ℝ) * hsq
  have hc : (ω ^ 2 - ((s + √D) / 2 : ℝ)) * (ω ^ 2 - ((s - √D) / 2 : ℝ)) = 0 := by
    have hsqc : ((√D : ℝ) : ℂ) ^ 2 = D := by rw [← ofReal_pow, hsq]
    rw [← h]
    simp only [mriPolynomial, hs, hD] at hsqc ⊢
    push_cast at hsqc ⊢
    linear_combination (-1 / 4 : ℂ) * hsqc
  rcases mul_eq_zero.1 hc with e | e
  · exact ⟨_, sub_eq_zero.1 e, hr _ (Or.inl rfl)⟩
  · exact ⟨_, sub_eq_zero.1 e, hr _ (Or.inr rfl)⟩

/-- A root with a real square is real, or purely imaginary. -/
private theorem im_of_sq_eq {ω : ℂ} {w : ℝ} (h : ω ^ 2 = w) :
    (0 ≤ w ∧ ω.im = 0) ∨ (w < 0 ∧ ω.im ^ 2 = -w) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im] at h1 h2
  rcases mul_eq_zero.1 (show ω.re * ω.im = 0 by linarith) with h0 | h0
  · rcases eq_or_ne ω.im 0 with hi | hi
    · refine Or.inl ⟨?_, hi⟩
      rw [h0, hi] at h1
      linarith
    · have := sq_pos_of_ne_zero hi
      rw [h0] at h1
      exact Or.inr ⟨by nlinarith, by nlinarith⟩
  · rw [h0] at h1
    exact Or.inl ⟨by nlinarith [sq_nonneg ω.re], h0⟩

/-- **No wave grows faster than `|qΩ|/2`**, whatever the wave number and the field. -/
theorem abs_im_le_of_mriPolynomial (ha : 0 ≤ a) {ω : ℂ} (h : mriPolynomial Ω q a ω = 0) :
    |ω.im| ≤ |q * Ω| / 2 := by
  obtain ⟨w, hw, hp⟩ := exists_sq_eq_of_mriPolynomial ha h
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, sq_abs]
  rcases im_of_sq_eq hw with ⟨-, h0⟩ | ⟨-, h0⟩
  · rw [h0, zero_pow two_ne_zero]
    positivity
  rcases eq_or_ne Ω 0 with rfl | hΩ
  · have : (w - a) ^ 2 = 0 := by linear_combination hp
    have := pow_eq_zero_iff two_ne_zero |>.1 this
    nlinarith
  have key : Ω ^ 2 * (4 * -w - q ^ 2 * Ω ^ 2) ≤ 0 := by
    nlinarith [sq_nonneg (a + -w - q * Ω ^ 2)]
  have := nonpos_of_mul_nonpos_right key (sq_pos_of_ne_zero hΩ)
  rw [h0]
  nlinarith

/-- **The fastest wave**: `ω = iqΩ/2` at `ω_A² = (q - q²/4) Ω²`. -/
theorem mriPolynomial_fastest (Ω q : ℝ) :
    mriPolynomial Ω q ((q - q ^ 2 / 4) * Ω ^ 2) (I * (q * Ω / 2 : ℝ)) = 0 := by
  have h2 : (I * (q * Ω / 2 : ℝ)) ^ 2 = -((q * Ω / 2 : ℝ) : ℂ) ^ 2 := by
    rw [mul_pow, I_sq, neg_one_mul]
  rw [mriPolynomial, show (I * (q * Ω / 2 : ℝ)) ^ 4 = ((I * (q * Ω / 2 : ℝ)) ^ 2) ^ 2 by ring,
    h2]
  push_cast
  ring

/-- **Stability**: for `q ≤ 2` and `ω_A²` outside `(0, 2qΩ²)` every root is real. In particular a
disc whose angular velocity increases outwards (`q < 0`) is stable. -/
theorem im_eq_zero_of_mriPolynomial (ha : 0 ≤ a) (hq : q ≤ 2)
    (hn : ¬(0 < a ∧ a < 2 * q * Ω ^ 2)) {ω : ℂ} (h : mriPolynomial Ω q a ω = 0) : ω.im = 0 := by
  obtain ⟨w, hw, hp⟩ := exists_sq_eq_of_mriPolynomial ha h
  rcases im_of_sq_eq hw with ⟨-, h0⟩ | ⟨hw0, -⟩
  · exact h0
  have hprod : 0 ≤ a * (a - 2 * q * Ω ^ 2) := by
    rcases ha.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · exact mul_nonneg ha (sub_nonneg.2 (not_lt.1 fun h' => hn ⟨h0, h'⟩))
  have hs : 0 ≤ 2 * (2 - q) * Ω ^ 2 + 2 * a := by
    have : 0 ≤ 2 - q := sub_nonneg.2 hq
    positivity
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hw0.le hs]

/-- For `0 < ω_A² < 2qΩ²` there is a purely growing root `ω = iγ`. -/
theorem exists_growthRate (ha : 0 < a) (ha' : a < 2 * q * Ω ^ 2) :
    ∃ γ : ℝ, 0 < γ ∧
      (γ ^ 2 + a - 2 * q * Ω ^ 2) * (γ ^ 2 + a) + 4 * Ω ^ 2 * γ ^ 2 = 0 ∧
      mriPolynomial Ω q a (I * γ) = 0 := by
  set s := 2 * (2 - q) * Ω ^ 2 + 2 * a with hs
  set D := (2 * (2 - q) * Ω ^ 2) ^ 2 + 16 * a * Ω ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hsq := Real.sq_sqrt hD0
  have hlt : s < √D := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have : 0 < a * (2 * q * Ω ^ 2 - a) := mul_pos ha (sub_pos.2 ha')
    simp only [hs, hD]
    nlinarith
  have hγ : √((√D - s) / 2) ^ 2 = (√D - s) / 2 := Real.sq_sqrt (by linarith)
  set γ := √((√D - s) / 2) with hγ'
  have heq : (γ ^ 2 + a - 2 * q * Ω ^ 2) * (γ ^ 2 + a) + 4 * Ω ^ 2 * γ ^ 2 = 0 := by
    rw [hγ]
    simp only [hs, hD] at hsq ⊢
    linear_combination (1 / 4 : ℝ) * hsq
  refine ⟨γ, Real.sqrt_pos.2 (by linarith), heq, ?_⟩
  have hc : ((γ : ℂ) ^ 2 + a - 2 * q * Ω ^ 2) * ((γ : ℂ) ^ 2 + a)
      + 4 * (Ω : ℂ) ^ 2 * (γ : ℂ) ^ 2 = 0 := by exact_mod_cast heq
  rw [mriPolynomial, show (I * γ) ^ 4 = ((I * γ) ^ 2) ^ 2 by ring, mul_pow, I_sq]
  linear_combination hc

/-- **The criterion of instability** (`q ≤ 2`): there is a growing wave iff `0 < ω_A² < 2qΩ²`. -/
theorem exists_unstable_iff (ha : 0 ≤ a) (hq : q ≤ 2) :
    (∃ ω : ℂ, mriPolynomial Ω q a ω = 0 ∧ 0 < ω.im) ↔ 0 < a ∧ a < 2 * q * Ω ^ 2 := by
  constructor
  · rintro ⟨ω, h, him⟩
    by_contra hn
    exact him.ne' (im_eq_zero_of_mriPolynomial ha hq hn h)
  · rintro ⟨h1, h2⟩
    obtain ⟨γ, hγ, -, h⟩ := exists_growthRate h1 h2
    exact ⟨I * γ, h, by simpa using hγ⟩

/-! ### The spring -/

/-- A particle near a circular orbit, with the radial and azimuthal displacements `ξ`, `η`, tied to
the orbit by a spring with `a` = spring constant per mass (Hill's equations):
`ξ'' - 2Ω η' = (2qΩ² - a) ξ`, `η'' + 2Ω ξ' = -a η`. -/
structure IsHillOscillator (Ω q a : ℝ) (ξ η vξ vη : ℝ → ℝ) : Prop where
  velocity_x : ∀ t, HasDerivAt ξ (vξ t) t
  velocity_y : ∀ t, HasDerivAt η (vη t) t
  acceleration_x : ∀ t, HasDerivAt vξ (2 * Ω * vη t + (2 * q * Ω ^ 2 - a) * ξ t) t
  acceleration_y : ∀ t, HasDerivAt vη (-(2 * Ω * vξ t) - a * η t) t

/-- **Two masses joined by a spring** in orbit: if each obeys Hill's equations with the force
`K (other - own)` per mass, half of their separation is tied to the orbit by a spring with the
constant `2K`. -/
theorem IsHillOscillator.of_spring {K : ℝ} {x₁ y₁ u₁ w₁ x₂ y₂ u₂ w₂ : ℝ → ℝ}
    (hx₁ : ∀ t, HasDerivAt x₁ (u₁ t) t) (hy₁ : ∀ t, HasDerivAt y₁ (w₁ t) t)
    (hx₂ : ∀ t, HasDerivAt x₂ (u₂ t) t) (hy₂ : ∀ t, HasDerivAt y₂ (w₂ t) t)
    (hu₁ : ∀ t, HasDerivAt u₁ (2 * Ω * w₁ t + 2 * q * Ω ^ 2 * x₁ t + K * (x₂ t - x₁ t)) t)
    (hw₁ : ∀ t, HasDerivAt w₁ (-(2 * Ω * u₁ t) + K * (y₂ t - y₁ t)) t)
    (hu₂ : ∀ t, HasDerivAt u₂ (2 * Ω * w₂ t + 2 * q * Ω ^ 2 * x₂ t + K * (x₁ t - x₂ t)) t)
    (hw₂ : ∀ t, HasDerivAt w₂ (-(2 * Ω * u₂ t) + K * (y₁ t - y₂ t)) t) :
    IsHillOscillator Ω q (2 * K) (fun t => (x₁ t - x₂ t) / 2) (fun t => (y₁ t - y₂ t) / 2)
      (fun t => (u₁ t - u₂ t) / 2) (fun t => (w₁ t - w₂ t) / 2) :=
  ⟨fun t => ((hx₁ t).sub (hx₂ t)).div_const 2, fun t => ((hy₁ t).sub (hy₂ t)).div_const 2,
    fun t => (((hu₁ t).sub (hu₂ t)).div_const 2).congr_deriv (by ring),
    fun t => (((hw₁ t).sub (hw₂ t)).div_const 2).congr_deriv (by ring)⟩

/-- `u_x = vξ cos kz`. -/
noncomputable def channelUx (k : ℝ) (vξ : ℝ → ℝ) : ℝ → ℝ → ℝ := fun t z => vξ t * Real.cos (k * z)

/-- `u_y = (vη + qΩ ξ) cos kz`. -/
noncomputable def channelUy (Ω q k : ℝ) (ξ vη : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t z => (vη t + q * Ω * ξ t) * Real.cos (k * z)

/-- `b_x = B₀ ∂_z (ξ cos kz)`, and the same for `b_y` with `η`. -/
noncomputable def channelB (B₀ k : ℝ) (ξ : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t z => -(B₀ * k * ξ t) * Real.sin (k * z)

private theorem hasDerivAt_cos_mul (k z : ℝ) :
    HasDerivAt (fun z => Real.cos (k * z)) (-Real.sin (k * z) * k) z :=
  (((hasDerivAt_id' z).const_mul k).cos).congr_deriv (by ring)

private theorem hasDerivAt_sin_mul (k z : ℝ) :
    HasDerivAt (fun z => Real.sin (k * z)) (Real.cos (k * z) * k) z :=
  (((hasDerivAt_id' z).const_mul k).sin).congr_deriv (by ring)

private theorem contDiff_one_of_hasDerivAt {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t)
    (hc : Continuous f') : ContDiff ℝ 1 f :=
  contDiff_one_iff_deriv.2 ⟨fun t => (h t).differentiableAt,
    by rwa [show deriv f = f' from funext fun t => (h t).deriv]⟩

/-- A product of a function of the time and one of the height is as smooth as both. -/
private theorem contDiff_uncurry_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (uncurry fun t z => f t * g z) :=
  (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)

private theorem contDiff_channel {ξ vξ vη : ℝ → ℝ} (cξ : ContDiff ℝ 1 ξ)
    (cvξ : ContDiff ℝ 1 vξ) (cvη : ContDiff ℝ 1 vη) (Ω q B₀ k : ℝ) :
    ContDiff ℝ 1 (uncurry (channelUx k vξ)) ∧ ContDiff ℝ 1 (uncurry (channelUy Ω q k ξ vη)) ∧
      ContDiff ℝ 1 (uncurry (channelB B₀ k ξ)) :=
  ⟨contDiff_uncurry_mul cvξ (contDiff_const.mul contDiff_id).cos,
    contDiff_uncurry_mul (cvη.add (contDiff_const.mul cξ)) (contDiff_const.mul contDiff_id).cos,
    contDiff_uncurry_mul (contDiff_const.mul cξ).neg (contDiff_const.mul contDiff_id).sin⟩

private theorem deriv_channelB_time {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t)
    (B₀ k z : ℝ) :
    deriv (fun s => channelB B₀ k f s z) t = -(B₀ * k * f') * Real.sin (k * z) :=
  ((h.const_mul _).neg.mul_const _).deriv

private theorem deriv_channelB_space (f : ℝ → ℝ) (B₀ k t z : ℝ) :
    deriv (channelB B₀ k f t) z = -(B₀ * k * f t) * (Real.cos (k * z) * k) :=
  ((hasDerivAt_sin_mul k z).const_mul _).deriv

/-- **The equations of the spring are the local equations**: for a displacement
`(ξ, η) cos kz` of the field lines the four equations say that `ξ` and `η` obey Hill's equations
with `a = ω_A² = k² B₀²/ρ`. -/
theorem solvesLocalDisc_channel_iff {ξ η vξ vη aξ aη : ℝ → ℝ}
    (hξ : ∀ t, HasDerivAt ξ (vξ t) t) (hη : ∀ t, HasDerivAt η (vη t) t)
    (hvξ : ∀ t, HasDerivAt vξ (aξ t) t) (hvη : ∀ t, HasDerivAt vη (aη t) t)
    (haξ : Continuous aξ) (haη : Continuous aη) :
    SolvesLocalDisc Ω q ρ B₀ (channelUx k vξ) (channelUy Ω q k ξ vη) (channelB B₀ k ξ)
        (channelB B₀ k η) ↔
      ∀ t, aξ t = 2 * Ω * vη t + (2 * q * Ω ^ 2 - k ^ 2 * B₀ ^ 2 / ρ) * ξ t ∧
        aη t = -(2 * Ω * vξ t) - k ^ 2 * B₀ ^ 2 / ρ * η t := by
  have cvξ := contDiff_one_of_hasDerivAt hvξ haξ
  have cvη := contDiff_one_of_hasDerivAt hvη haη
  have cξ := contDiff_one_of_hasDerivAt hξ cvξ.continuous
  have cη := contDiff_one_of_hasDerivAt hη cvη.continuous
  obtain ⟨h1, h2, h3⟩ := contDiff_channel cξ cvξ cvη Ω q B₀ k
  have h4 := (contDiff_channel cη cvξ cvη Ω q B₀ k).2.2
  -- the derivatives of the velocity
  have tx : ∀ t z, deriv (fun s => channelUx k vξ s z) t = aξ t * Real.cos (k * z) :=
    fun t z => ((hvξ t).mul_const _).deriv
  have ty : ∀ t z, deriv (fun s => channelUy Ω q k ξ vη s z) t
      = (aη t + q * Ω * vξ t) * Real.cos (k * z) :=
    fun t z => (((hvη t).add ((hξ t).const_mul _)).mul_const _).deriv
  have zx : ∀ t z, deriv (channelUx k vξ t) z = vξ t * (-Real.sin (k * z) * k) :=
    fun t z => ((hasDerivAt_cos_mul k z).const_mul _).deriv
  have zy : ∀ t z, deriv (channelUy Ω q k ξ vη t) z
      = (vη t + q * Ω * ξ t) * (-Real.sin (k * z) * k) :=
    fun t z => ((hasDerivAt_cos_mul k z).const_mul _).deriv
  constructor
  · intro h t
    have e1 := h.momentum_x t 0
    have e2 := h.momentum_y t 0
    rw [tx, deriv_channelB_space] at e1
    rw [ty, deriv_channelB_space] at e2
    simp only [channelUx, channelUy, mul_zero, Real.cos_zero, mul_one,
      RCLike.ofReal_real_eq_id, id_eq] at e1 e2
    exact ⟨by linear_combination e1, by linear_combination e2⟩
  · intro h
    refine ⟨h1, h2, h3, h4, fun t z => ?_, fun t z => ?_, fun t z => ?_, fun t z => ?_⟩ <;>
      simp only [tx, ty, deriv_channelB_time (hξ t), deriv_channelB_time (hη t), zx, zy,
        deriv_channelB_space, RCLike.ofReal_real_eq_id, id_eq]
    · rw [(h t).1]
      simp only [channelUy]
      ring
    · rw [(h t).2]
      simp only [channelUx]
      ring
    · ring
    · simp only [channelB]
      ring

/-- **The growing channel mode**, of any amplitude `c`: `ξ ∝ e^(γt)` with `γ` a root of the
dispersion relation. -/
private theorem solvesLocalDisc_growingChannel {γ : ℝ}
    (heq : (γ ^ 2 + k ^ 2 * B₀ ^ 2 / ρ - 2 * q * Ω ^ 2) * (γ ^ 2 + k ^ 2 * B₀ ^ 2 / ρ)
      + 4 * Ω ^ 2 * γ ^ 2 = 0) (c : ℝ) :
    let X := γ ^ 2 + k ^ 2 * B₀ ^ 2 / ρ
    SolvesLocalDisc Ω q ρ B₀ (channelUx k fun t => c * X * γ * Real.exp (γ * t))
      (channelUy Ω q k (fun t => c * X * Real.exp (γ * t))
        fun t => c * -(2 * Ω * γ) * γ * Real.exp (γ * t))
      (channelB B₀ k fun t => c * X * Real.exp (γ * t))
      (channelB B₀ k fun t => c * -(2 * Ω * γ) * Real.exp (γ * t)) := by
  intro X
  have he : ∀ c t, HasDerivAt (fun t => c * Real.exp (γ * t)) (c * γ * Real.exp (γ * t)) t :=
    fun c t => ((((hasDerivAt_id' t).const_mul γ).exp).const_mul c).congr_deriv (by ring)
  have hcont : ∀ c : ℝ, Continuous fun t => c * Real.exp (γ * t) := fun c => by fun_prop
  refine (solvesLocalDisc_channel_iff (he (c * X)) (he (c * -(2 * Ω * γ))) (he (c * X * γ))
    (he (c * -(2 * Ω * γ) * γ)) (hcont _) (hcont _)).2 fun t => ⟨?_, ?_⟩
  · simp only [X]
    linear_combination c * Real.exp (γ * t) * heq
  · simp only [X]
    ring

/-- **The disc is unstable**: for `0 < k² B₀²/ρ < 2qΩ²` the full nonlinear equations have solutions
that grow without bound, although they begin with a disturbance of the flow and of the field that is
as small as one likes. -/
theorem exists_unstable_flow (P : ℝ) {δ : ℝ} (hδ : 0 < δ) (ha : 0 < k ^ 2 * B₀ ^ 2 / ρ)
    (ha' : k ^ 2 * B₀ ^ 2 / ρ < 2 * q * Ω ^ 2) :
    ∃ ux uy bx bφ : ℝ → ℝ → ℝ,
      SolvesShearingSheetMHD ρ Ω q (shearVelocity Ω q ux uy) (shearField B₀ bx bφ)
        (shearPressure P bx bφ) ∧
      (∀ z, |ux 0 z| ≤ δ ∧ |uy 0 z| ≤ δ ∧ |bx 0 z| ≤ δ ∧ |bφ 0 z| ≤ δ) ∧
      Tendsto (fun t => ux t 0) atTop atTop := by
  have hρ : ρ ≠ 0 := fun h => by simp [h] at ha
  set a := k ^ 2 * B₀ ^ 2 / ρ with had
  obtain ⟨γ, hγ, heq, -⟩ := exists_growthRate ha ha'
  set X := γ ^ 2 + a with hX
  have hX0 : 0 < X := by positivity
  -- the amplitude `c` makes the disturbance small at the beginning
  set y₁ := X * γ with hy₁
  set y₂ := -(2 * Ω * γ) * γ + q * Ω * X with hy₂
  set y₃ := B₀ * k * X with hy₃
  set y₄ := B₀ * k * (2 * Ω * γ) with hy₄
  have p₁ := abs_nonneg y₁
  have p₂ := abs_nonneg y₂
  have p₃ := abs_nonneg y₃
  have p₄ := abs_nonneg y₄
  set N := 1 + |y₁| + |y₂| + |y₃| + |y₄| with hN
  have hN0 : 0 < N := by positivity
  obtain ⟨c, hc, hcN⟩ : ∃ c : ℝ, 0 < c ∧ c * N = δ :=
    ⟨δ / N, div_pos hδ hN0, div_mul_cancel₀ _ hN0.ne'⟩
  have hsmall : ∀ y w : ℝ, |y| ≤ N → |w| ≤ 1 → |c * y * w| ≤ δ := fun y w hy hw => by
    rw [abs_mul, abs_mul, abs_of_pos hc, ← hcN]
    exact (mul_le_of_le_one_right (by positivity) hw).trans (mul_le_mul_of_nonneg_left hy hc.le)
  have hsol := solvesLocalDisc_growingChannel (Ω := Ω) (q := q) (ρ := ρ) (B₀ := B₀) (k := k)
    (by simpa only [hX, had] using heq) c
  simp only [← had, ← hX] at hsol
  refine ⟨_, _, _, _, (solvesShearingSheetMHD_iff hρ hsol.contDiff_ux hsol.contDiff_uy
    hsol.contDiff_bx hsol.contDiff_bφ).2 hsol, fun z => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine (congrArg abs (?_ : _ = c * y₁ * Real.cos (k * z))).trans_le
      (hsmall _ _ (by linarith) (Real.abs_cos_le_one _))
    simp only [channelUx, mul_zero, Real.exp_zero, hy₁]
    ring
  · refine (congrArg abs (?_ : _ = c * y₂ * Real.cos (k * z))).trans_le
      (hsmall _ _ (by linarith) (Real.abs_cos_le_one _))
    simp only [channelUy, mul_zero, Real.exp_zero, hy₂]
    ring
  · refine (congrArg abs (?_ : _ = c * y₃ * -Real.sin (k * z))).trans_le
      (hsmall _ _ (by linarith) ((abs_neg _).trans_le (Real.abs_sin_le_one _)))
    simp only [channelB, mul_zero, Real.exp_zero, hy₃]
    ring
  · refine (congrArg abs (?_ : _ = c * y₄ * Real.sin (k * z))).trans_le
      (hsmall _ _ (by linarith) (Real.abs_sin_le_one _))
    simp only [channelB, mul_zero, Real.exp_zero, hy₄]
    ring
  · have h : Tendsto (fun t => c * X * γ * Real.exp (γ * t)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hγ)).const_mul_atTop
        (mul_pos (mul_pos hc hX0) hγ)
    simpa [channelUx] using h

/-- **A field however weak is enough**: for every `B₀ ≠ 0`, every `q > 0` and `Ω ≠ 0` some wave
length gives growing solutions, although without a field every wave is stable for `q ≤ 2`
(`im_eq_zero_of_mriPolynomial` with `a = 0`). -/
theorem exists_unstable_flow_of_field (P : ℝ) {δ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hB : B₀ ≠ 0)
    (hq : 0 < q) (hΩ : Ω ≠ 0) :
    ∃ ux uy bx bφ : ℝ → ℝ → ℝ,
      SolvesShearingSheetMHD ρ Ω q (shearVelocity Ω q ux uy) (shearField B₀ bx bφ)
        (shearPressure P bx bφ) ∧
      (∀ z, |ux 0 z| ≤ δ ∧ |uy 0 z| ≤ δ ∧ |bx 0 z| ≤ δ ∧ |bφ 0 z| ≤ δ) ∧
      Tendsto (fun t => ux t 0) atTop atTop := by
  have hw : 0 < q * Ω ^ 2 := mul_pos hq (sq_pos_of_ne_zero hΩ)
  have e : (√(ρ * (q * Ω ^ 2)) / B₀) ^ 2 * B₀ ^ 2 / ρ = q * Ω ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mul_pos hρ hw).le]
    field_simp
  exact exists_unstable_flow (k := √(ρ * (q * Ω ^ 2)) / B₀) P hδ (e.symm ▸ hw)
    (by rw [e]; linarith)

end PhysicsMath.Astrophysics.AccretionDiscs
