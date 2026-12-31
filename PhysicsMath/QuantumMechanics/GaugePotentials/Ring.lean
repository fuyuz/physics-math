module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.Round

/-!
# A particle on a ring around a magnetic flux

A particle with charge `q` on a circle of radius `R` that encircles the magnetic flux `Φ`, although
there is no magnetic field on the circle itself (Aharonov and Bohm; Byers and Yang). The functions
`e^{inφ}` are a complete set of eigenfunctions with the energies `(ħ²/(2mR²)) (n − α)²`,
`α = qΦ/(2πħ)`. The spectrum has the period one in `α`, the lowest energy is zero exactly for
whole flux quanta, it is doubly degenerate exactly at half quanta, and the levels carry a current
`−dE/dΦ`. The vector potential can be removed by a phase on every arc, and on the whole ring only
if `α` is an integer.

## Physical input
The description of the system: the Hamiltonian is `(1/(2mR²)) (−iħ ∂_φ − qΦ/(2π))²`, the
minimal coupling `(p − qA)²/(2m)` with `A = Φ/(2πR)` along the ring, on wave functions with the
period `2π`. It is an input, not a postulate.

## Main definitions
- `covariantMomentum ħ α`, `ringOp m R ħ α`, `ringLevel m R ħ α n`, `ringWave n`
- `IsRingState m R ħ α E f`: `f ≠ 0` is periodic, twice differentiable and `H f = E f`

## Main results
- `isRingState_ringWave`, `eq_zero_of_fourierCoeffOn_eq_zero`: **a complete set of eigenfunctions**
- `exists_isRingState_iff`: **the spectrum**, `range_ringLevel_add_one`: it has the period one
- `isLeast_ringLevel`, `ringLevel_min_eq_zero_iff`, `exists_two_ground_states_iff`
- `hasDerivAt_ringLevel_flux`: **the persistent current** is `−dE/dΦ`
- `ringOp_phase_mul`, `exists_gauge_phase_iff`: **the potential can be removed on every arc**, on
  the ring exactly for integer `α`

## Not covered
The self-adjoint operator on `L²` of the ring, several particles, and a potential along the ring.

## References
- Y. Aharonov, D. Bohm, *Significance of Electromagnetic Potentials in the Quantum Theory*, Phys.
  Rev. 115, 485 (1959), doi 10.1103/PhysRev.115.485
- N. Byers, C. N. Yang, *Theoretical Considerations Concerning Quantized Magnetic Flux in
  Superconducting Cylinders*, Phys. Rev. Lett. 7, 46 (1961), doi 10.1103/PhysRevLett.7.46
- M. Büttiker, Y. Imry, R. Landauer, *Josephson behavior in small normal one-dimensional rings*,
  Phys. Lett. A 96, 365 (1983), doi 10.1016/0375-9601(83)90011-7
-/

@[expose] public section

open MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace PhysicsMath.QuantumMechanics.GaugePotentials

variable {m R ħ α E : ℝ} {f g : ℝ → ℂ}

/-- The kinetic momentum times the radius, `−iħ ∂_φ − ħα`, where `ħα = qΦ/(2π)`. -/
noncomputable def covariantMomentum (ħ α : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun φ => -(Complex.I * ħ) * deriv f φ - ((ħ * α : ℝ) : ℂ) * f φ

/-- The Hamiltonian `(1/(2mR²)) (−iħ ∂_φ − ħα)²` of the particle on the ring. -/
noncomputable def ringOp (m R ħ α : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun φ => ((2 * m * R ^ 2)⁻¹ : ℝ) * covariantMomentum ħ α (covariantMomentum ħ α f) φ

/-- The energy `ħ² (n − α)²/(2mR²)`. -/
noncomputable def ringLevel (m R ħ α : ℝ) (n : ℤ) : ℝ := (2 * m * R ^ 2)⁻¹ * ħ ^ 2 * (n - α) ^ 2

/-- The wave `e^{inφ}`. -/
noncomputable def ringWave (n : ℤ) (φ : ℝ) : ℂ := Complex.exp ((n * φ : ℝ) * Complex.I)

/-- A **stationary state on the ring** with the energy `E`: a periodic, twice continuously
differentiable wave function, not zero, with `H f = E f`. -/
structure IsRingState (m R ħ α E : ℝ) (f : ℝ → ℂ) : Prop where
  /-- The wave function is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 f
  /-- It is single valued on the ring. -/
  periodic : Function.Periodic f (2 * π)
  /-- It is not zero. -/
  ne_zero : f ≠ 0
  /-- It solves the stationary Schrödinger equation. -/
  eq : ∀ φ, ringOp m R ħ α f φ = E * f φ

theorem norm_ringWave (n : ℤ) (φ : ℝ) : ‖ringWave n φ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem hasDerivAt_ringWave (n : ℤ) (φ : ℝ) :
    HasDerivAt (ringWave n) (n * Complex.I * ringWave n φ) φ := by
  have h := ((((hasDerivAt_id φ).const_mul (n : ℝ)).ofReal_comp).mul_const Complex.I).cexp
  simp only [id_eq, mul_one] at h
  refine h.congr_deriv ?_
  rw [ringWave, Complex.ofReal_intCast, mul_comm]

theorem contDiff_ringWave (n : ℤ) : ContDiff ℝ 2 (ringWave n) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

theorem periodic_ringWave (n : ℤ) : Function.Periodic (ringWave n) (2 * π) := by
  intro φ
  rw [ringWave, ringWave, ← mul_one (Complex.exp (((n * φ : ℝ) : ℂ) * Complex.I)),
    ← Complex.exp_int_mul_two_pi_mul_I n, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `e^{inφ}` are the Fourier monomials of the circle of length `2π` of Mathlib, which form a
Hilbert basis of its `L²` space. -/
theorem ringWave_eq_fourier (n : ℤ) (φ : ℝ) :
    ringWave n φ = AddCircle.fourier n (φ : AddCircle (2 * π)) := by
  rw [AddCircle.fourier_coe_apply, ringWave]
  congr 1
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

private theorem covariantMomentum_ringWave (ħ α : ℝ) (n : ℤ) (c : ℂ) :
    covariantMomentum ħ α (fun φ => c * ringWave n φ)
      = fun φ => (((ħ * (n - α) : ℝ) : ℂ) * c) * ringWave n φ := by
  funext φ
  rw [covariantMomentum, ((hasDerivAt_ringWave n φ).const_mul c).deriv]
  push_cast
  linear_combination (-(ħ * n * c * ringWave n φ : ℂ)) * Complex.I_sq

/-- `H e^{inφ} = (ħ²(n − α)²/(2mR²)) e^{inφ}`. -/
theorem ringOp_ringWave (m R ħ α : ℝ) (n : ℤ) (φ : ℝ) :
    ringOp m R ħ α (ringWave n) φ = ringLevel m R ħ α n * ringWave n φ := by
  have e : ringWave n = fun φ => 1 * ringWave n φ := by simp only [one_mul]
  rw [ringOp]
  conv_lhs => rw [e, covariantMomentum_ringWave, covariantMomentum_ringWave]
  rw [ringLevel]
  push_cast
  ring

/-- **The waves `e^{inφ}` are stationary states.** -/
theorem isRingState_ringWave (m R ħ α : ℝ) (n : ℤ) :
    IsRingState m R ħ α (ringLevel m R ħ α n) (ringWave n) where
  contDiff := contDiff_ringWave n
  periodic := periodic_ringWave n
  ne_zero h := by
    have := norm_ringWave n 0
    rw [h] at this
    simp at this
  eq := ringOp_ringWave m R ħ α n

/-- **Completeness**: a continuous periodic function all of whose Fourier coefficients vanish is
zero. -/
theorem eq_zero_of_fourierCoeffOn_eq_zero (hf : Continuous f) (hp : Function.Periodic f (2 * π))
    (h : ∀ n, AddCircle.fourierCoeffOn Real.two_pi_pos f n = 0) : f = 0 := by
  have hm : MemLp f 2 (volume.restrict (Ioc 0 (2 * π))) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      (hf.norm.pow 2).integrableOn_Ioc
  have hs := AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos hm
  simp only [h, norm_zero, sub_zero] at hs
  have h0 : (2 * π)⁻¹ • ∫ x in (0 : ℝ)..2 * π, ‖f x‖ ^ 2 = 0 :=
    hs.unique (by simp)
  have hint : ∫ x in (0 : ℝ)..2 * π, ‖f x‖ ^ 2 = 0 :=
    (smul_eq_zero.mp h0).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  have hzero : ∀ x ∈ Icc 0 (2 * π), f x = 0 := by
    intro x hx
    by_contra hne
    have := intervalIntegral.integral_pos (a := 0) (b := 2 * π) (f := fun x => ‖f x‖ ^ 2)
      Real.two_pi_pos (by fun_prop) (fun _ _ => sq_nonneg _)
      ⟨x, hx, pow_pos (norm_pos_iff.mpr hne) 2⟩
    exact this.ne' hint
  funext x
  obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos x
  rw [e, Pi.zero_apply]
  exact hzero y (Ico_subset_Icc_self hy)

/-- The Fourier coefficients of the derivative of a periodic function. -/
private theorem fourierCoeffOn_deriv (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * π))
    (n : ℤ) : AddCircle.fourierCoeffOn Real.two_pi_pos (deriv f) n
      = n * Complex.I * AddCircle.fourierCoeffOn Real.two_pi_pos f n := by
  have hper : f (2 * π) = f 0 := by simpa using hp 0
  by_cases hn : n = 0
  · subst hn
    have h : ∫ x in (0 : ℝ)..2 * π, deriv f x = 0 := by
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun x _ => (hf.differentiable one_ne_zero).differentiableAt)
        ((hf.continuous_deriv le_rfl).intervalIntegrable _ _), hper, sub_self]
    rw [AddCircle.fourierCoeffOn_eq_integral]
    simp [h]
  · have h := AddCircle.fourierCoeffOn_of_hasDerivAt (f := f) (f' := deriv f) (n := n)
      Real.two_pi_pos hn
      (fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt)
      ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)
    rw [hper, sub_self, mul_zero, zero_sub] at h
    have h1 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [h]
    push_cast
    field_simp
    ring

private theorem fourierCoeffOn_covariantMomentum (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * π)) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (covariantMomentum ħ α f) n
      = ((ħ * (n - α) : ℝ) : ℂ) * AddCircle.fourierCoeffOn Real.two_pi_pos f n := by
  have hi : ∀ (g : ℝ → ℂ), Continuous g → IntervalIntegrable
      (fun x => AddCircle.fourier (-n) (x : AddCircle (2 * π - 0)) • g x) volume 0 (2 * π) := by
    intro g hg
    refine Continuous.intervalIntegrable ?_ _ _
    exact ((map_continuous (AddCircle.fourier (-n))).comp (AddCircle.continuous_mk' _)).smul hg
  have key : AddCircle.fourierCoeffOn Real.two_pi_pos (covariantMomentum ħ α f) n
      = -(Complex.I * ħ) * AddCircle.fourierCoeffOn Real.two_pi_pos (deriv f) n
        - ((ħ * α : ℝ) : ℂ) * AddCircle.fourierCoeffOn Real.two_pi_pos f n := by
    have e : ∀ x : ℝ, AddCircle.fourier (-n) (x : AddCircle (2 * π - 0)) • covariantMomentum ħ α f x
        = -(Complex.I * ħ) * (AddCircle.fourier (-n) (x : AddCircle (2 * π - 0)) • deriv f x)
          - ((ħ * α : ℝ) : ℂ) * (AddCircle.fourier (-n) (x : AddCircle (2 * π - 0)) • f x) := by
      intro x
      simp only [covariantMomentum, smul_eq_mul]
      ring
    simp only [AddCircle.fourierCoeffOn_eq_integral, e]
    rw [intervalIntegral.integral_sub ((hi _ (hf.continuous_deriv le_rfl)).const_mul _)
      ((hi _ hf.continuous).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [Complex.real_smul]
    ring
  rw [key, fourierCoeffOn_deriv hf hp]
  push_cast
  linear_combination (-(ħ * n * AddCircle.fourierCoeffOn Real.two_pi_pos f n : ℂ)) * Complex.I_sq

private theorem contDiff_covariantMomentum (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (covariantMomentum ħ α f) :=
  (contDiff_const.mul ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2).sub
    (contDiff_const.mul (hf.of_le one_le_two))

private theorem periodic_covariantMomentum (hp : Function.Periodic f (2 * π)) :
    Function.Periodic (covariantMomentum ħ α f) (2 * π) := by
  intro x
  have h : deriv f (x + 2 * π) = deriv f x := by
    rw [← deriv_comp_add_const f (2 * π) x, funext hp]
  rw [covariantMomentum, covariantMomentum, h, hp x]

/-- **The spectrum**: the energies of the stationary states on the ring are exactly the numbers
`ħ²(n − α)²/(2mR²)` with integer `n`. -/
theorem exists_isRingState_iff :
    (∃ f, IsRingState m R ħ α E f) ↔ ∃ n : ℤ, E = ringLevel m R ħ α n := by
  constructor
  · rintro ⟨f, hf⟩
    by_contra hc
    push Not at hc
    refine hf.ne_zero (eq_zero_of_fourierCoeffOn_eq_zero hf.contDiff.continuous hf.periodic
      fun n => ?_)
    have h1 : ContDiff ℝ 1 f := hf.contDiff.of_le one_le_two
    have hH : ringOp m R ħ α f = fun x => ((E : ℝ) : ℂ) * f x := funext hf.eq
    have e : AddCircle.fourierCoeffOn Real.two_pi_pos (ringOp m R ħ α f) n
        = (ringLevel m R ħ α n : ℂ) * AddCircle.fourierCoeffOn Real.two_pi_pos f n := by
      have e1 : ringOp m R ħ α f = (((2 * m * R ^ 2)⁻¹ : ℝ) : ℂ)
          • covariantMomentum ħ α (covariantMomentum ħ α f) := rfl
      rw [e1, AddCircle.fourierCoeffOn_const_smul, fourierCoeffOn_covariantMomentum
          (contDiff_covariantMomentum hf.contDiff) (periodic_covariantMomentum hf.periodic),
        fourierCoeffOn_covariantMomentum h1 hf.periodic, ringLevel, smul_eq_mul]
      push_cast
      ring
    have e2 : (fun x => ((E : ℝ) : ℂ) * f x) = (E : ℂ) • f := rfl
    rw [hH, e2, AddCircle.fourierCoeffOn_const_smul, smul_eq_mul] at e
    refine (mul_eq_zero.mp (show ((E : ℂ) - ringLevel m R ħ α n)
      * AddCircle.fourierCoeffOn Real.two_pi_pos f n = 0 by
        rw [sub_mul, e, sub_self])).resolve_left ?_
    rw [sub_eq_zero]
    exact fun h => hc n (Complex.ofReal_injective h)
  · rintro ⟨n, rfl⟩
    exact ⟨_, isRingState_ringWave m R ħ α n⟩

/-- **The spectrum has the period one in `α`**, that is, the period `2πħ/q` in the flux. -/
theorem range_ringLevel_add_one (m R ħ α : ℝ) :
    range (ringLevel m R ħ (α + 1)) = range (ringLevel m R ħ α) := by
  have h : ringLevel m R ħ (α + 1) = ringLevel m R ħ α ∘ Equiv.addRight (-1 : ℤ) := by
    funext n
    simp only [ringLevel, Function.comp_apply, Equiv.coe_addRight]
    push_cast
    ring
  rw [h, (Equiv.addRight (-1 : ℤ)).surjective.range_comp]

private theorem ringLevel_le_iff (hm : 0 < m) (hR : 0 < R) (hħ : 0 < ħ) (n k : ℤ) :
    ringLevel m R ħ α n ≤ ringLevel m R ħ α k ↔ |(n : ℝ) - α| ≤ |(k : ℝ) - α| := by
  have h : 0 < (2 * m * R ^ 2)⁻¹ * ħ ^ 2 := by positivity
  rw [ringLevel, ringLevel, mul_le_mul_iff_right₀ h, sq_le_sq]

/-- **The lowest energy** is `ħ²/(2mR²)` times the square of the distance from `α` to the
integers. -/
theorem isLeast_ringLevel (hm : 0 < m) (hR : 0 < R) (hħ : 0 < ħ) :
    IsLeast (range (ringLevel m R ħ α)) (ringLevel m R ħ α (round α)) := by
  refine ⟨mem_range_self _, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [ringLevel_le_iff hm hR hħ, abs_sub_comm, abs_sub_comm (k : ℝ)]
  exact round_le α k

/-- The lowest energy vanishes exactly if `α` is an integer. -/
theorem ringLevel_min_eq_zero_iff (hm : 0 < m) (hR : 0 < R) (hħ : 0 < ħ) :
    ringLevel m R ħ α (round α) = 0 ↔ ∃ k : ℤ, α = k := by
  have h : (2 * m * R ^ 2)⁻¹ * ħ ^ 2 ≠ 0 := by positivity
  rw [ringLevel, mul_eq_zero_iff_left h, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · exact fun e => ⟨_, e.symm⟩
  · rintro ⟨k, rfl⟩
    rw [round_intCast]

/-- The lowest energy vanishes exactly for whole flux quanta `Φ = 2πħk/q`. -/
theorem ringLevel_min_flux_eq_zero_iff (hm : 0 < m) (hR : 0 < R) (hħ : 0 < ħ) {q : ℝ}
    (hq : q ≠ 0) (Φ : ℝ) :
    ringLevel m R ħ (q * Φ / (2 * π * ħ)) (round (q * Φ / (2 * π * ħ))) = 0
      ↔ ∃ k : ℤ, Φ = 2 * π * ħ * k / q := by
  rw [ringLevel_min_eq_zero_iff hm hR hħ]
  refine exists_congr fun k => ?_
  have h : 2 * π * ħ ≠ 0 := by positivity
  rw [div_eq_iff h, eq_div_iff hq, mul_comm q, mul_comm (k : ℝ)]

/-- **Two ground states exactly at half a flux quantum**: there are two different waves with the
lowest energy if and only if `α` is a half-integer. -/
theorem exists_two_ground_states_iff (hm : 0 < m) (hR : 0 < R) (hħ : 0 < ħ) :
    (∃ n k : ℤ, n ≠ k ∧ ringLevel m R ħ α n = ringLevel m R ħ α (round α)
      ∧ ringLevel m R ħ α k = ringLevel m R ħ α (round α)) ↔ ∃ j : ℤ, α = j + 1 / 2 := by
  have heq : ∀ n k : ℤ, ringLevel m R ħ α n = ringLevel m R ħ α k
      ↔ |(n : ℝ) - α| = |(k : ℝ) - α| := by
    intro n k
    simp only [le_antisymm_iff, ringLevel_le_iff hm hR hħ]
  simp only [heq]
  constructor
  · rintro ⟨n, k, hnk, hn, hk⟩
    have h2 : |α - round α| ≤ 1 / 2 := abs_sub_round α
    rw [abs_sub_comm] at h2
    rcases abs_eq_abs.mp (hn.trans hk.symm) with h | h
    · exact absurd (by exact_mod_cast (show (n : ℝ) = k by linarith)) hnk
    have h1 : (1 : ℝ) ≤ |(n : ℝ) - k| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hnk)
    have e : (n : ℝ) - k = 2 * ((n : ℝ) - α) := by linarith
    rw [e, abs_mul, abs_two] at h1
    have h3 : |(n : ℝ) - α| = 1 / 2 := le_antisymm (hn ▸ h2) (by linarith)
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp h3 with h4 | h4
    · refine ⟨n - 1, ?_⟩
      push_cast
      linarith
    · exact ⟨n, by linarith⟩
  · rintro ⟨j, rfl⟩
    have h1 : |(j : ℝ) - (j + 1 / 2)| = 1 / 2 := by
      rw [sub_add_cancel_left, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : |((j + 1 : ℤ) : ℝ) - (j + 1 / 2)| = 1 / 2 := by
      have e : ((j + 1 : ℤ) : ℝ) - (j + 1 / 2) = 1 / 2 := by
        push_cast
        ring
      rw [e, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h3 : |(round ((j : ℝ) + 1 / 2) : ℝ) - (j + 1 / 2)| = 1 / 2 := by
      refine le_antisymm ?_ ?_
      · rw [abs_sub_comm]
        exact abs_sub_round _
      · have e : ((round ((j : ℝ) + 1 / 2) : ℝ) - (j + 1 / 2))
            = ((round ((j : ℝ) + 1 / 2) - j : ℤ) : ℝ) - 1 / 2 := by
          push_cast
          ring
        rw [e]
        rcases le_or_gt (round ((j : ℝ) + 1 / 2) - j) 0 with h | h
        · have : ((round ((j : ℝ) + 1 / 2) - j : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have : (1 : ℝ) ≤ ((round ((j : ℝ) + 1 / 2) - j : ℤ) : ℝ) := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]
          linarith
    exact ⟨j, j + 1, by omega, h1.trans h3.symm, h2.trans h3.symm⟩

/-- The expectation value of the velocity `(−iħ ∂_φ − ħα)/(mR)` in the normalized state
`e^{inφ}/√(2π)` is `ħ(n − α)/(mR)`. -/
theorem integral_velocity_ringWave (m R ħ α : ℝ) (n : ℤ) :
    ∫ φ in (0 : ℝ)..2 * π, conj (((Real.sqrt (2 * π))⁻¹ : ℝ) * ringWave n φ)
        * (covariantMomentum ħ α (fun φ => ((Real.sqrt (2 * π))⁻¹ : ℝ) * ringWave n φ) φ
          / (m * R))
      = (ħ * (n - α) / (m * R) : ℝ) := by
  have hs : (((Real.sqrt (2 * π))⁻¹ : ℝ) : ℂ) ^ 2 = (((2 * π)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt Real.two_pi_pos.le]
  have h : ∀ φ : ℝ, conj (((Real.sqrt (2 * π))⁻¹ : ℝ) * ringWave n φ)
      * (covariantMomentum ħ α (fun φ => ((Real.sqrt (2 * π))⁻¹ : ℝ) * ringWave n φ) φ
          / (m * R))
      = (((2 * π)⁻¹ * (ħ * (n - α) / (m * R)) : ℝ) : ℂ) := by
    intro φ
    have h1 : conj (ringWave n φ) * ringWave n φ = 1 := by
      rw [Complex.conj_mul', norm_ringWave, Complex.ofReal_one, one_pow]
    have hs' : ((Real.sqrt (2 * π) : ℂ))⁻¹ ^ 2 = (2 * (π : ℂ))⁻¹ := by exact_mod_cast hs
    rw [covariantMomentum_ringWave, map_mul, Complex.conj_ofReal]
    push_cast
    rw [← hs']
    linear_combination ((Real.sqrt (2 * π) : ℂ)⁻¹ ^ 2 * (ħ * (n - α) / (m * R))) * h1
  simp only [h, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  rw [← Complex.ofReal_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-- **The persistent current**: `−dE_n/dΦ` is the charge times the velocity `ħ(n − α)/(mR)` of the
level (`integral_velocity_ringWave`) over the length `2πR` of the ring. -/
theorem hasDerivAt_ringLevel_flux (q Φ : ℝ) (n : ℤ) :
    HasDerivAt (fun Φ => ringLevel m R ħ (q * Φ / (2 * π * ħ)) n)
      (-(q * (ħ * (n - q * Φ / (2 * π * ħ)) / (m * R)) / (2 * π * R))) Φ := by
  rcases eq_or_ne ħ 0 with rfl | hħ
  · simpa [ringLevel] using hasDerivAt_const Φ (0 : ℝ)
  have h := ((((((hasDerivAt_id Φ).const_mul q).div_const (2 * π * ħ)).const_sub (n : ℝ)).pow
    2).const_mul ((2 * m * R ^ 2)⁻¹ * ħ ^ 2))
  simp only [id_eq, mul_one] at h
  refine h.congr_deriv ?_
  have := Real.pi_ne_zero
  norm_num
  field_simp

/-- On every arc the potential is removed by a phase: `H_α (e^{iαφ} g) = e^{iαφ} H_0 g`. -/
theorem ringOp_phase_mul (m R ħ α : ℝ) {s : Set ℝ} (hs : IsOpen s) (hg : ContDiffOn ℝ 2 g s)
    {φ : ℝ} (hφ : φ ∈ s) :
    ringOp m R ħ α (fun x => Complex.exp ((α * x : ℝ) * Complex.I) * g x) φ
      = Complex.exp ((α * φ : ℝ) * Complex.I) * ringOp m R ħ 0 g φ := by
  set u : ℝ → ℂ := fun x => Complex.exp ((α * x : ℝ) * Complex.I) with hu
  have hud : ∀ x, HasDerivAt u (α * Complex.I * u x) x := by
    intro x
    have h := ((((hasDerivAt_id x).const_mul α).ofReal_comp).mul_const Complex.I).cexp
    simp only [id_eq, mul_one] at h
    exact h.congr_deriv (mul_comm _ _)
  have key : ∀ (f : ℝ → ℂ) (x : ℝ), DifferentiableAt ℝ f x →
      covariantMomentum ħ α (fun y => u y * f y) x = u x * covariantMomentum ħ 0 f x := by
    intro f x hf
    have h : HasDerivAt (fun y => u y * f y) (α * Complex.I * u x * f x + u x * deriv f x) x :=
      (hud x).mul hf.hasDerivAt
    rw [covariantMomentum, covariantMomentum, h.deriv]
    push_cast
    linear_combination (-(ħ * α * u x * f x : ℂ)) * Complex.I_sq
  have h1 : ∀ x ∈ s, DifferentiableAt ℝ g x := fun x hx =>
    (hg.contDiffAt (hs.mem_nhds hx)).differentiableAt two_ne_zero
  have h2 : DifferentiableAt ℝ (covariantMomentum ħ 0 g) φ := by
    have hd : DifferentiableAt ℝ (deriv g) φ :=
      ((hg.deriv_of_isOpen (m := 1) hs (by norm_num)).contDiffAt
        (hs.mem_nhds hφ)).differentiableAt one_ne_zero
    exact (hd.const_mul _).sub ((h1 φ hφ).const_mul _)
  have e : covariantMomentum ħ α (fun x => u x * g x)
      =ᶠ[𝓝 φ] fun x => u x * covariantMomentum ħ 0 g x :=
    Filter.eventually_of_mem (hs.mem_nhds hφ) fun x hx => key g x (h1 x hx)
  have e2 : covariantMomentum ħ α (covariantMomentum ħ α fun x => u x * g x) φ
      = covariantMomentum ħ α (fun x => u x * covariantMomentum ħ 0 g x) φ :=
    congrArg₂ (fun a b : ℂ => -(Complex.I * ħ) * a - ((ħ * α : ℝ) : ℂ) * b) e.deriv_eq
      e.eq_of_nhds
  rw [ringOp, ringOp, e2, key _ φ h2]
  ring

/-- **The Aharonov–Bohm effect**: there is a single-valued phase factor on the whole ring that
removes the potential, `H_α (u g) = u H_0 g` for all wave functions `g`, exactly if `α` is an
integer. -/
theorem exists_gauge_phase_iff (hm : m ≠ 0) (hR : R ≠ 0) (hħ : ħ ≠ 0) :
    (∃ u : ℝ → ℂ, ContDiff ℝ 2 u ∧ Function.Periodic u (2 * π) ∧ (∀ φ, u φ ≠ 0)
      ∧ ∀ g : ℝ → ℂ, ContDiff ℝ 2 g → Function.Periodic g (2 * π) →
        ∀ φ, ringOp m R ħ α (fun x => u x * g x) φ = u φ * ringOp m R ħ 0 g φ)
      ↔ ∃ k : ℤ, α = k := by
  constructor
  · rintro ⟨u, hu, hp, hu0, h⟩
    have h1 : IsRingState m R ħ α 0 u := by
      refine ⟨hu, hp, fun h0 => hu0 0 (congrFun h0 0), fun φ => ?_⟩
      have := h (fun _ => 1) contDiff_const (fun _ => rfl) φ
      simp only [mul_one] at this
      have e : ringOp m R ħ 0 (fun _ => (1 : ℂ)) φ = 0 := by
        have e1 : covariantMomentum ħ 0 (fun _ => (1 : ℂ)) = fun _ => 0 := by
          funext x
          simp [covariantMomentum]
        simp [ringOp, e1, covariantMomentum]
      rw [this, e]
      simp
    obtain ⟨n, hn⟩ := exists_isRingState_iff.mp ⟨u, h1⟩
    have h2 : (2 * m * R ^ 2)⁻¹ * ħ ^ 2 ≠ 0 := by
      have := pow_ne_zero 2 hR
      have := pow_ne_zero 2 hħ
      positivity
    rw [ringLevel, eq_comm, mul_eq_zero_iff_left h2, sq_eq_zero_iff, sub_eq_zero] at hn
    exact ⟨n, hn.symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨ringWave k, contDiff_ringWave k, periodic_ringWave k, fun φ => Complex.exp_ne_zero _,
      fun g hg _ φ => ?_⟩
    exact ringOp_phase_mul m R ħ k isOpen_univ hg.contDiffOn (mem_univ φ)

end PhysicsMath.QuantumMechanics.GaugePotentials
