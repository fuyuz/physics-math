module

public import PhysicsMath.Mathematics.IsotropicRayleigh
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.ModeWave

/-!
# An oscillating mode as an isotropic polygon

Let `v` be an oscillating mode of a single cycle with the exponent `λ = -λ_R ± i λ_I`. The complex
numbers `v i / π i`, where `π` is the stationary distribution, are the corners of a closed polygon
in the plane. After a rotation and a change of the scales of the two axes, the stationary
distribution is an isotropic distribution of mass on the corners `w i`: its mean is zero, and its
variance is `1/2` in every direction. In these coordinates the decay rate is a sum of squares,

  **`λ_R = ∑ i, c i |w (i+1) - w i|²`**, with `c i = (π i a i + π (i+1) b i) / 2`.

This holds for every oscillating mode, however fast it decays and however often it turns. The
frequency and the current do not appear: in the two quadratic forms `∑ π |u|²` and `∑ π u²` of
`u = v / π` the antisymmetric part of the generator cancels. The bound of `UnconditionalBound.lean`
follows from it.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates.

## Main definitions
- `SingleCycle.meanFlux`: the mean `c i` of the two probability fluxes on a bond

## Main results
- `SingleCycle.weak_form`: the equation of a mode, multiplied by a function and added up
- `SingleCycle.not_forall_im_mul_eq_zero`: an oscillating mode does not lie on a line
- `SingleCycle.exists_orthogonal_coordinates`: two orthogonal coordinates of a mode, each with the
  Rayleigh quotient `λ_R`
- `SingleCycle.exists_isotropic_polygon`: **the isotropic polygon of a mode**
-/

@[expose] public section

open Complex Finset
open scoped ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- The mean of the two stationary probability fluxes on the bond between `i` and `i + 1`: half of
the number of jumps per time over this bond. -/
noncomputable def meanFlux (i : ZMod N) : ℝ :=
  (S.stationary i * S.a i + S.stationary (i + 1) * S.b i) / 2

theorem meanFlux_pos (i : ZMod N) : 0 < S.meanFlux i :=
  half_pos (add_pos (mul_pos (S.stationary_pos i) (S.a_pos i))
    (mul_pos (S.stationary_pos _) (S.b_pos i)))

/-- **The equation of a mode, multiplied by a function `φ` and added up**, for `u = v / π`:
`λ ∑ π u φ = -∑ c Δu Δφ - (J/2) ∑ Δu (φ i + φ (i+1))`. -/
theorem weak_form (h : IsRelaxationMode S.rates lam v) {u : ZMod N → ℂ}
    (hu : ∀ i, u i = v i / S.stationary i) (φ : ZMod N → ℂ) :
    lam * ∑ i, S.stationary i * (u i * φ i)
      = -∑ i, S.meanFlux i * ((u (i + 1) - u i) * (φ (i + 1) - φ i))
        - S.current / 2 * ∑ i, (u (i + 1) - u i) * (φ i + φ (i + 1)) := by
  have h1 : ∀ i, lam * (S.stationary (i + 1) * (u (i + 1) * φ (i + 1)))
      = (S.stationary i * S.a i : ℝ) * (u i - u (i + 1)) * φ (i + 1)
        + (S.stationary (i + 1 + 1) * S.b (i + 1) : ℝ) * (u (i + 1 + 1) - u (i + 1))
          * φ (i + 1) := fun i => by
    have h2 := S.density_eq h i
    rw [← hu, ← hu, ← hu] at h2
    linear_combination (-φ (i + 1)) * h2
  rw [← sum_cyclic_succ fun i => (S.stationary i : ℂ) * (u i * φ i), mul_sum,
    sum_congr rfl fun i _ => h1 i, sum_add_distrib,
    sum_cyclic_succ fun i => ((S.stationary (i + 1) * S.b i : ℝ) : ℂ) * (u (i + 1) - u i) * φ i,
    ← sum_add_distrib, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h3 : (S.current : ℂ) = S.stationary i * S.a i - S.stationary (i + 1) * S.b i := by
    exact_mod_cast (S.stationary_mul_sub i).symm
  rw [h3, meanFlux]
  push_cast
  ring

/-- `λ ∑ π u² = -∑ c (Δu)²`: the current does not contribute. -/
private theorem sum_sq_eq (h : IsRelaxationMode S.rates lam v) {u : ZMod N → ℂ}
    (hu : ∀ i, u i = v i / S.stationary i) : lam * ∑ i, S.stationary i * u i ^ 2
      = -∑ i, S.meanFlux i * (u (i + 1) - u i) ^ 2 := by
  have h1 := S.weak_form h hu u
  have h2 : ∑ i, (u (i + 1) - u i) * (u i + u (i + 1)) = 0 := by
    have h3 : ∀ i, (u (i + 1) - u i) * (u i + u (i + 1)) = u (i + 1) ^ 2 - u i ^ 2 := fun i => by
      ring
    rw [sum_congr rfl fun i _ => h3 i, sum_sub_distrib, sum_cyclic_succ fun i => u i ^ 2, sub_self]
  rw [h2, mul_zero, sub_zero] at h1
  simpa only [← pow_two] using h1

/-- `λ_R ∑ π |u|² = ∑ c |Δu|²`: the current does not contribute. -/
private theorem sum_normSq_eq (h : IsRelaxationMode S.rates lam v) {u : ZMod N → ℂ}
    (hu : ∀ i, u i = v i / S.stationary i) : lam.re * ∑ i, S.stationary i * normSq (u i)
      = -∑ i, S.meanFlux i * normSq (u (i + 1) - u i) := by
  have h1 := congrArg re (S.weak_form h hu fun i => conj (u i))
  have h2 : (∑ i, (u (i + 1) - u i) * (conj (u i) + conj (u (i + 1)))).re = 0 := by
    have h3 : ∀ i, ((u (i + 1) - u i) * (conj (u i) + conj (u (i + 1)))).re
        = normSq (u (i + 1)) - normSq (u i) := fun i => by
      simp only [mul_re, sub_re, sub_im, add_re, add_im, conj_re, conj_im, normSq_apply]
      ring
    rw [re_sum, sum_congr rfl fun i _ => h3 i, sum_sub_distrib,
      sum_cyclic_succ fun i => normSq (u i), sub_self]
  have h4 : ∑ i, (S.stationary i : ℂ) * (u i * conj (u i))
      = (∑ i, S.stationary i * normSq (u i) : ℝ) := by
    push_cast
    exact sum_congr rfl fun i _ => by rw [mul_conj]
  have h5 : ∑ i, (S.meanFlux i : ℂ) * ((u (i + 1) - u i) * (conj (u (i + 1)) - conj (u i)))
      = (∑ i, S.meanFlux i * normSq (u (i + 1) - u i) : ℝ) := by
    push_cast
    exact sum_congr rfl fun i _ => by rw [← map_sub, mul_conj]
  have h6 : ((S.current : ℂ) / 2) = ((S.current / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h4, h5, h6, re_mul_ofReal, sub_re, neg_re, ofReal_re, re_ofReal_mul, h2, mul_zero,
    sub_zero] at h1
  exact h1

/-- **An oscillating mode does not lie on a line** through the origin: `ω v / π` with `ω ≠ 0` is not
real at all sites. -/
theorem not_forall_im_mul_eq_zero (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    {u : ZMod N → ℂ} (hu : ∀ i, u i = v i / S.stationary i) {ω : ℂ} (hω0 : ω ≠ 0) :
    ¬∀ i, (ω * u i).im = 0 := fun h5 => h.ne_zero (funext fun i => by
  have hp0 : (S.stationary i : ℂ) ≠ 0 := ofReal_ne_zero.2 (S.stationary_pos i).ne'
  have h6 := S.density_eq h (i - 1)
  rw [← hu, ← hu, ← hu, sub_add_cancel] at h6
  have h7 := congrArg im (congrArg (ω * ·) h6)
  have h8 : ω * (((S.stationary (i - 1) * S.a (i - 1) : ℝ) : ℂ) * (u (i - 1) - u i)
      + ((S.stationary (i + 1) * S.b i : ℝ) : ℂ) * (u (i + 1) - u i))
      = ((S.stationary (i - 1) * S.a (i - 1) : ℝ) : ℂ) * (ω * u (i - 1) - ω * u i)
        + ((S.stationary (i + 1) * S.b i : ℝ) : ℂ) * (ω * u (i + 1) - ω * u i) := by ring
  have h9 : ω * (lam * S.stationary i * u i) = S.stationary i * (lam * (ω * u i)) := by ring
  simp only [h8, h9, add_im, im_ofReal_mul, sub_im, mul_im lam, h5, sub_zero, mul_zero, add_zero,
    zero_add] at h7
  have h10 : (ω * u i).re = 0 := ((mul_eq_zero.1
    ((mul_eq_zero.1 h7.symm).resolve_left (S.stationary_pos i).ne')).resolve_left him)
  have h11 := (mul_eq_zero.1 (Complex.ext h10 (h5 i) : ω * u i = 0)).resolve_left hω0
  rw [hu] at h11
  exact (div_eq_zero_iff.1 h11).resolve_right hp0)

/-- **The two coordinates of an oscillating mode**: in the plane of `v / π` there are two orthogonal
axes such that the coordinates `X` and `Y` have the mean zero, are orthogonal to each other with
respect to the stationary distribution, and have the same Rayleigh quotient, the decay rate. -/
theorem exists_orthogonal_coordinates (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    ∃ X Y : ZMod N → ℝ, (∑ i, S.stationary i * X i = 0 ∧ ∑ i, S.stationary i * Y i = 0)
      ∧ ∑ i, S.stationary i * (X i * Y i) = 0
      ∧ (0 < ∑ i, S.stationary i * X i ^ 2 ∧ 0 < ∑ i, S.stationary i * Y i ^ 2)
      ∧ ∑ i, S.meanFlux i * (X (i + 1) - X i) ^ 2 = -lam.re * ∑ i, S.stationary i * X i ^ 2
      ∧ ∑ i, S.meanFlux i * (Y (i + 1) - Y i) ^ 2 = -lam.re * ∑ i, S.stationary i * Y i ^ 2 := by
  have hp0 : ∀ i, (S.stationary i : ℂ) ≠ 0 := fun i => ofReal_ne_zero.2 (S.stationary_pos i).ne'
  obtain ⟨u, hu⟩ : ∃ u : ZMod N → ℂ, ∀ i, u i = v i / S.stationary i := ⟨_, fun _ => rfl⟩
  -- a rotation makes `∑ π u²` real and nonnegative
  obtain ⟨ω, hω, hωS⟩ := exists_rotation_sq_mul (∑ i, S.stationary i * u i ^ 2)
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (hω ▸ one_ne_zero)
  have hωn : normSq ω = 1 := by rw [normSq_eq_norm_sq, hω, one_pow]
  set R := ‖∑ i, (S.stationary i : ℂ) * u i ^ 2‖ with hR
  have h0 : ∑ i, (S.stationary i : ℂ) * (ω * u i) = 0 := by
    have h1 : ∀ i, (S.stationary i : ℂ) * (ω * u i) = ω * v i := fun i => by
      have := hp0 i
      rw [hu]
      field_simp
    rw [sum_congr rfl fun i _ => h1 i, ← mul_sum, h.sum_eq_zero fun h2 => him (by simp [h2]),
      mul_zero]
  have h1 : ∑ i, (S.stationary i : ℂ) * (ω * u i) ^ 2 = R := by
    rw [← hωS, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h2 : lam * R = -∑ i, (S.meanFlux i : ℂ) * (ω * u (i + 1) - ω * u i) ^ 2 := by
    rw [← hωS, mul_left_comm, S.sum_sq_eq h hu, mul_neg, mul_sum]
    exact congrArg Neg.neg (sum_congr rfl fun i _ => by ring)
  have h3 : lam.re * ∑ i, S.stationary i * normSq (ω * u i)
      = -∑ i, S.meanFlux i * normSq (ω * u (i + 1) - ω * u i) := by
    simp only [← mul_sub, normSq_mul, hωn, one_mul]
    exact S.sum_normSq_eq h hu
  -- the moments in terms of the coordinates
  have e0 := congrArg re h0
  have e0' := congrArg im h0
  have e1 := congrArg re h1
  have e1' := congrArg im h1
  have e2 := congrArg re h2
  rw [re_mul_ofReal, neg_re, re_sum_mul_sq] at e2
  rw [re_sum_mul, zero_re] at e0
  rw [im_sum_mul, zero_im] at e0'
  rw [re_sum_mul_sq, ofReal_re] at e1
  rw [im_sum_mul_sq, ofReal_im] at e1'
  rw [sum_mul_normSq_eq, sum_mul_normSq_eq] at h3
  simp only [sub_re, sub_im] at e2 h3
  have hR0 : 0 ≤ R := norm_nonneg _
  have hY : 0 < ∑ i, S.stationary i * (ω * u i).im ^ 2 := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ =>
      mul_nonneg (S.stationary_pos i).le (sq_nonneg _)) fun h4 => ?_
    refine S.not_forall_im_mul_eq_zero h him hu hω0 fun i => ?_
    have h5 := (sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (S.stationary_pos i).le (sq_nonneg (ω * u i).im)).1 h4.symm i (mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h5).resolve_left
      (S.stationary_pos i).ne')
  exact ⟨fun i => (ω * u i).re, fun i => (ω * u i).im, ⟨e0, e0'⟩,
    (mul_eq_zero.1 e1').resolve_left two_ne_zero, ⟨by linarith, hY⟩,
    by rw [← e1] at e2; linarith, by rw [← e1] at e2; linarith⟩

/-- **The isotropic polygon of an oscillating mode**: there are points `w i` of the plane on which
the stationary distribution is isotropic, and the decay rate is `∑ c i |w (i+1) - w i|²`. -/
theorem exists_isotropic_polygon (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    ∃ w : ZMod N → ℂ, IsIsotropicWeight w S.stationary
      ∧ ∑ i, S.meanFlux i * normSq (w (i + 1) - w i) = -lam.re := by
  obtain ⟨X, Y, ⟨hX, hY⟩, hXY, ⟨hA, hB⟩, h1, h2⟩ := S.exists_orthogonal_coordinates h him
  refine ⟨_, isIsotropicWeight_normalize (fun i => (S.stationary_pos i).le)
    S.isDistribution_stationary.sum_eq_one hX hY hXY rfl rfl hA hB, ?_⟩
  rw [sum_mul_normSq_normalize hA hB, h1, h2, mul_div_cancel_right₀ _ hA.ne',
    mul_div_cancel_right₀ _ hB.ne', add_self_div_two]

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
