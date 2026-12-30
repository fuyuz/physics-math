module

public import Mathlib.NumberTheory.Real.Irrational
public import PhysicsMath.Optics.QuantumOptics.CoherentStates
public import PhysicsMath.Optics.QuantumOptics.JaynesCummings

/-!
# Rabi oscillations in the model of Jaynes and Cummings

From `|e, n⟩` the atom is found excited with the probability
`1 - (4g²(n+1)/Ωₙ²) sin²(Ωₙt/2)`. It oscillates even for `n = 0`, when the mode is empty. For a
general state of the field and an atom that starts excited, the probabilities of the photon numbers
weigh these oscillations; at resonance `P_e(t) = ∑ |cₙ|² cos²(g √(n+1) t)`. Since the frequencies
`√(n+1)` are not commensurable, the atom never returns to certainty once the field has weight both
on `n = 0` and `n = 1`, as coherent light has (at resonance, for `g ≠ 0`).

## Physical input
The model of `JaynesCummings.lean` and the Schrödinger equation
(`Unbounded/DiagonalEvolution.lean`). The probability to find the atom excited is the sum of the
Born probabilities of the states `|e, n⟩`. No new postulate.

## Main definitions
- `jcPropagator J b t`
- `excitedProbability b ψ`
- `coherentExcited b α`: excited atom and coherent field

## Main results
- `isUnboundedSchrodingerEvolution_jcPropagator`
- `jcPropagator_excited`: `U(t) |e,n⟩` stays in the block
- `excitedProbability_jcPropagator_excited`: Rabi's formula
- `vacuum_rabi_oscillation`: `cos² gt` at resonance, in the empty mode
- `hasSum_excitedProbability_resonant`, `hasSum_excitedProbability_coherent`
- `excitedProbability_lt_of_weight_zero_one`: no complete revival at any time `t ≠ 0`

## Not covered
The collapse of the oscillation on the time scale `1/g` and its revivals near `t = 2πk|α|/g`
follow from the sum of `hasSum_excitedProbability_coherent`, but they are asymptotic statements
for large `|α|` and are not proved here. Losses of the mode and spontaneous emission into other
modes.

## References
- E. T. Jaynes, F. W. Cummings, *Comparison of quantum and semiclassical radiation theories with
  application to the beam maser*, Proc. IEEE 51, 89 (1963)
- J. H. Eberly, N. B. Narozhny, J. J. Sanchez-Mondragon, *Periodic spontaneous collapse and
  revival in a simple quantum model*, Phys. Rev. Lett. 44, 1323 (1980)
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Optics.QuantumOptics

open QuantumMechanics.Unbounded

variable (J : JaynesCummings)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis (AtomLevel × ℕ) ℂ H)

/-- The time evolution `U(t) = e^{-iHt/ħ}` of the model. -/
noncomputable def jcPropagator (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  propagator (dressedBasis J b) (dressedEnergy J) J.hbar t

/-- For `ψ₀` in the domain, `t ↦ U(t) ψ₀` solves the Schrödinger equation of the model. -/
theorem isUnboundedSchrodingerEvolution_jcPropagator {ψ₀ : H}
    (h : ψ₀ ∈ (jcHamiltonian J b).1.domain) :
    IsUnboundedSchrodingerEvolution J.hbar (jcHamiltonian J b)
      (fun t => jcPropagator J b t ψ₀) :=
  isUnboundedSchrodingerEvolution_propagator _ _ _ J.hbar_pos h

/-- The amplitude `⟨e,n| U(t) |e,n⟩`. -/
noncomputable def excitedAmplitude (n : ℕ) (t : ℝ) : ℂ :=
  (Real.cos (mixingAngle J n) : ℂ) ^ 2 * phase (dressedEnergy J) J.hbar t (some (n, true))
    + (Real.sin (mixingAngle J n) : ℂ) ^ 2
      * phase (dressedEnergy J) J.hbar t (some (n, false))

/-- The amplitude `⟨g,n+1| U(t) |e,n⟩` for the emission of a photon. -/
noncomputable def emissionAmplitude (n : ℕ) (t : ℝ) : ℂ :=
  (Real.cos (mixingAngle J n) : ℂ) * Real.sin (mixingAngle J n)
    * (phase (dressedEnergy J) J.hbar t (some (n, true))
      - phase (dressedEnergy J) J.hbar t (some (n, false)))

/-- **The evolution stays in the block**: `U(t) |e,n⟩` is a combination of `|e,n⟩` and
`|g,n+1⟩`. -/
theorem jcPropagator_excited (n : ℕ) (t : ℝ) :
    jcPropagator J b t (b (.excited, n))
      = excitedAmplitude J n t • b (.excited, n)
        + emissionAmplitude J n t • b (.ground, n + 1) := by
  have h : ∀ i, jcPropagator J b t (dressedState J b i)
      = phase (dressedEnergy J) J.hbar t i • dressedState J b i := by
    intro i
    rw [← dressedBasis_apply J b]
    exact propagator_basis _ _ _ t i
  rw [basis_excited_eq J b n, map_sub, map_smul, map_smul, h, h]
  rw [← basis_excited_eq J b n]
  simp only [dressedState, excitedAmplitude, emissionAmplitude]
  module

private theorem phase_block (n : ℕ) (t : ℝ) :
    phase (dressedEnergy J) J.hbar t (some (n, true))
        = Complex.exp (Complex.I * (-(J.freq * (n + 1 / 2) * t) : ℝ))
          * Complex.exp (((-(rabiFrequency J n * t / 2) : ℝ) : ℂ) * Complex.I)
      ∧ phase (dressedEnergy J) J.hbar t (some (n, false))
        = Complex.exp (Complex.I * (-(J.freq * (n + 1 / 2) * t) : ℝ))
          * Complex.exp (((rabiFrequency J n * t / 2 : ℝ) : ℂ) * Complex.I) := by
  have hh : (J.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr J.hbar_pos.ne'
  constructor <;>
  · rw [phase, ← Complex.exp_add]
    congr 1
    simp only [dressedEnergy]
    push_cast
    field_simp
    ring

/-- `|⟨g,n+1|U(t)|e,n⟩|² = (4g²(n+1)/Ωₙ²) sin²(Ωₙt/2)`. -/
theorem norm_sq_emissionAmplitude (n : ℕ) (t : ℝ) :
    ‖emissionAmplitude J n t‖ ^ 2
      = 4 * J.coupling ^ 2 * (n + 1) / rabiFrequency J n ^ 2
        * Real.sin (rabiFrequency J n * t / 2) ^ 2 := by
  have hs : ∀ x : ℝ, Complex.exp (((-x : ℝ) : ℂ) * Complex.I) - Complex.exp ((x : ℂ) * Complex.I)
      = -2 * Complex.I * Real.sin x := by
    intro x
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_sin]
    ring
  have h : ‖emissionAmplitude J n t‖
      = |Real.sin (2 * mixingAngle J n)| * |Real.sin (rabiFrequency J n * t / 2)| := by
    rw [emissionAmplitude, (phase_block J n t).1, (phase_block J n t).2, ← mul_sub, hs,
      Real.sin_two_mul]
    simp only [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_exp_I_mul_ofReal, Real.norm_eq_abs, abs_mul, abs_two]
    ring
  have hsin : Real.sin (2 * mixingAngle J n) ^ 2
      = 4 * J.coupling ^ 2 * (n + 1) / rabiFrequency J n ^ 2 := by
    have h2 := rabiFrequency_mul_sin J n
    rcases eq_or_ne (rabiFrequency J n) 0 with h0 | h0
    · have h3 : mixingAngle J n = 0 := by
        have hΩ := Real.sqrt_eq_zero'.mp h0
        have hd : detuning J = 0 := by
          have : detuning J ^ 2 = 0 := by
            nlinarith [mul_nonneg (mul_nonneg zero_le_four (sq_nonneg J.coupling))
              (by positivity : (0 : ℝ) ≤ n + 1), sq_nonneg (detuning J)]
          exact (pow_eq_zero_iff two_ne_zero).mp this
        have hg : J.coupling * Real.sqrt (n + 1) = 0 := by
          rw [← h2, h0, zero_div, zero_mul]
        rw [mixingAngle, hd, hg, zero_div,
          show (⟨0, 0⟩ : ℂ) = 0 from Complex.ext Complex.zero_re.symm Complex.zero_im.symm,
          Complex.arg_zero, zero_div]
      rw [h3, h0, mul_zero, Real.sin_zero, zero_pow two_ne_zero, div_zero]
    · have h4 : Real.sqrt (n + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
      rw [eq_div_iff (pow_ne_zero 2 h0)]
      linear_combination (2 * rabiFrequency J n * Real.sin (2 * mixingAngle J n)
        + 4 * J.coupling * Real.sqrt (n + 1)) * h2 + 4 * J.coupling ^ 2 * h4
  rw [h, mul_pow, sq_abs, sq_abs, hsin]

/-- The two probabilities of the block add up to one. -/
theorem norm_sq_excitedAmplitude (n : ℕ) (t : ℝ) :
    ‖excitedAmplitude J n t‖ ^ 2
      = 1 - 4 * J.coupling ^ 2 * (n + 1) / rabiFrequency J n ^ 2
        * Real.sin (rabiFrequency J n * t / 2) ^ 2 := by
  have h := (jcPropagator J (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ
    (lp (fun _ : AtomLevel × ℕ => ℂ) 2))) t).norm_map
  set c : HilbertBasis (AtomLevel × ℕ) ℂ (lp (fun _ : AtomLevel × ℕ => ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have h1 := h (c (.excited, n))
  rw [jcPropagator_excited, c.orthonormal.norm_eq_one] at h1
  have h2 : ‖excitedAmplitude J n t • c (.excited, n)
        + emissionAmplitude J n t • c (.ground, n + 1)‖ ^ 2
      = ‖excitedAmplitude J n t‖ ^ 2 + ‖emissionAmplitude J n t‖ ^ 2 := by
    rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right,
      c.orthonormal.inner_eq_zero (by simp), norm_smul, norm_smul,
      c.orthonormal.norm_eq_one, c.orthonormal.norm_eq_one]
    simp
  rw [h1, one_pow, norm_sq_emissionAmplitude] at h2
  linarith

/-- The probability to find the atom excited: the sum of the probabilities of the `|e, n⟩`. -/
noncomputable def excitedProbability (ψ : H) : ℝ :=
  ∑' n : ℕ, ‖⟪b (.excited, n), ψ⟫_ℂ‖ ^ 2

omit [CompleteSpace H] in
private theorem inner_bare (p q : AtomLevel × ℕ) : ⟪b p, b q⟫_ℂ = if p = q then 1 else 0 :=
  orthonormal_iff_ite.mp b.orthonormal p q

/-- **Rabi's formula**: from `|e, n⟩` the atom is excited with the probability
`1 - (4g²(n+1)/Ωₙ²) sin²(Ωₙt/2)`. -/
theorem excitedProbability_jcPropagator_excited (n : ℕ) (t : ℝ) :
    excitedProbability b (jcPropagator J b t (b (.excited, n)))
      = 1 - 4 * J.coupling ^ 2 * (n + 1) / rabiFrequency J n ^ 2
        * Real.sin (rabiFrequency J n * t / 2) ^ 2 := by
  rw [excitedProbability, tsum_eq_single n, jcPropagator_excited, inner_add_right,
    inner_smul_right, inner_smul_right, inner_bare, inner_bare, ite_eq_left rfl,
    ite_eq_right (by simp), mul_one, mul_zero, add_zero, norm_sq_excitedAmplitude]
  intro m hm
  rw [jcPropagator_excited, inner_add_right, inner_smul_right, inner_smul_right, inner_bare,
    inner_bare, ite_eq_right (by simpa using hm), ite_eq_right (by simp), mul_zero, mul_zero,
    add_zero, norm_zero, zero_pow two_ne_zero]

/-- At resonance, `ω₀ = ω`, the probability of `|e, n⟩` to stay is `cos²(g √(n+1) t)`. -/
theorem norm_sq_excitedAmplitude_resonant (hres : J.atomFreq = J.freq) (n : ℕ) (t : ℝ) :
    ‖excitedAmplitude J n t‖ ^ 2 = Real.cos (J.coupling * Real.sqrt (n + 1) * t) ^ 2 := by
  have h4 : Real.sqrt (n + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have hΩ : rabiFrequency J n = |2 * (J.coupling * Real.sqrt (n + 1))| := by
    rw [rabiFrequency, detuning, hres, sub_self, ← Real.sqrt_sq_eq_abs]
    congr 1
    linear_combination (-4 * J.coupling ^ 2) * h4
  rw [norm_sq_excitedAmplitude]
  rcases eq_or_ne J.coupling 0 with hg | hg
  · simp [hg]
  have hne : J.coupling * Real.sqrt (n + 1) ≠ 0 :=
    mul_ne_zero hg (Real.sqrt_ne_zero'.mpr (by positivity))
  have h1 : 4 * J.coupling ^ 2 * (n + 1) / rabiFrequency J n ^ 2 = 1 := by
    rw [hΩ, sq_abs, div_eq_one_iff_eq (pow_ne_zero 2 (mul_ne_zero two_ne_zero hne))]
    linear_combination (-4 * J.coupling ^ 2) * h4
  have h2 : Real.sin (rabiFrequency J n * t / 2) ^ 2
      = Real.sin (J.coupling * Real.sqrt (n + 1) * t) ^ 2 := by
    rw [hΩ]
    rcases abs_choice (2 * (J.coupling * Real.sqrt (n + 1))) with h | h <;> rw [h]
    · congr 2
      ring
    · rw [← neg_sq (Real.sin (J.coupling * Real.sqrt (n + 1) * t)), ← Real.sin_neg]
      congr 2
      ring
  rw [h1, h2, one_mul, ← Real.cos_sq']

/-- **Rabi oscillations in the empty mode**: at resonance, an excited atom in the vacuum is found
excited with the probability `cos² gt`. -/
theorem vacuum_rabi_oscillation (hres : J.atomFreq = J.freq) (t : ℝ) :
    excitedProbability b (jcPropagator J b t (b (.excited, 0)))
      = Real.cos (J.coupling * t) ^ 2 := by
  rw [excitedProbability_jcPropagator_excited, ← norm_sq_excitedAmplitude,
    norm_sq_excitedAmplitude_resonant J hres, Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]

private theorem conj_excitedAmplitude_neg (n : ℕ) (t : ℝ) :
    conj (excitedAmplitude J n (-t)) = excitedAmplitude J n t := by
  have h : ∀ i, conj (phase (dressedEnergy J) J.hbar (-t) i)
      = phase (dressedEnergy J) J.hbar t i := by
    intro i
    rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      mul_neg, neg_mul, Complex.ofReal_neg]
    congr 1
    push_cast
    ring
  rw [excitedAmplitude, excitedAmplitude, map_add, map_mul, map_mul, map_pow, map_pow,
    Complex.conj_ofReal, Complex.conj_ofReal, h, h]

/-- For an atom that starts excited, each amplitude `⟨e,n|ψ⟩` evolves on its own. -/
theorem inner_excited_jcPropagator {ψ : H} (hψ : ∀ n, ⟪b (.ground, n), ψ⟫_ℂ = 0) (n : ℕ)
    (t : ℝ) :
    ⟪b (.excited, n), jcPropagator J b t ψ⟫_ℂ
      = excitedAmplitude J n t * ⟪b (.excited, n), ψ⟫_ℂ := by
  have hinv : jcPropagator J b (-t) (jcPropagator J b t ψ) = ψ := by
    rw [jcPropagator, jcPropagator, ← propagator_add, neg_add_cancel, propagator_zero]
  rw [← (jcPropagator J b (-t)).inner_map_map, hinv, jcPropagator_excited, inner_add_left,
    inner_smul_left, inner_smul_left, hψ, mul_zero, add_zero, conj_excitedAmplitude_neg]

/-- **A general state of the field** at resonance, with the atom excited at `t = 0`:
`P_e(t) = ∑ |cₙ|² cos²(g √(n+1) t)`. -/
theorem hasSum_excitedProbability_resonant (hres : J.atomFreq = J.freq) {ψ : H}
    (hψ : ∀ n, ⟪b (.ground, n), ψ⟫_ℂ = 0) (t : ℝ) :
    HasSum (fun n : ℕ => ‖⟪b (.excited, n), ψ⟫_ℂ‖ ^ 2
        * Real.cos (J.coupling * Real.sqrt (n + 1) * t) ^ 2)
      (excitedProbability b (jcPropagator J b t ψ)) := by
  have h : ∀ n : ℕ, ‖⟪b (.excited, n), jcPropagator J b t ψ⟫_ℂ‖ ^ 2
      = ‖⟪b (.excited, n), ψ⟫_ℂ‖ ^ 2 * Real.cos (J.coupling * Real.sqrt (n + 1) * t) ^ 2 := by
    intro n
    rw [inner_excited_jcPropagator J b hψ, norm_mul, mul_pow,
      norm_sq_excitedAmplitude_resonant J hres, mul_comm]
  have hs : Summable fun n : ℕ => ‖⟪b (.excited, n), jcPropagator J b t ψ⟫_ℂ‖ ^ 2 :=
    (b.hasSum_norm_inner_sq (jcPropagator J b t ψ)).summable.comp_injective
      (Prod.mk_right_injective AtomLevel.excited)
  exact hs.hasSum.congr_fun fun n => (h n).symm

/-- `⟨e,n|ψ⟩ = e^{-|α|²/2} αⁿ/√n!`, `⟨g,n|ψ⟩ = 0`: the atom excited and the field in the
coherent state `α`. -/
noncomputable def coherentExcited (α : ℂ) : H :=
  b.repr.symm ⟨fun p => if p.1 = .excited then
      Complex.exp (-(‖α‖ ^ 2 / 2 : ℝ)) * (α ^ p.2 / Real.sqrt p.2.factorial) else 0, by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine (Function.Injective.summable_iff (Prod.mk_right_injective AtomLevel.excited)
      fun p hp => ?_).mp ?_
    · rcases p with ⟨_ | _, n⟩
      · simp
      · exact absurd ⟨n, rfl⟩ hp
    refine ((Mathematics.hasSum_pow_div_factorial (‖α‖ ^ 2)).mul_left
      (Real.exp (-‖α‖ ^ 2))).summable.congr fun n => ?_
    have h : Real.exp (-(‖α‖ ^ 2 / 2)) ^ 2 = Real.exp (-‖α‖ ^ 2) := by
      rw [sq (Real.exp _), ← Real.exp_add]
      congr 1
      ring
    rw [Function.comp_apply, ite_eq_left rfl, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      div_pow, Real.sq_sqrt (Nat.cast_nonneg _), h, ← pow_mul, ← pow_mul, mul_comm n 2]⟩

omit [CompleteSpace H] in
/-- The amplitudes of `coherentExcited`. -/
theorem inner_coherentExcited (α : ℂ) (p : AtomLevel × ℕ) :
    ⟪b p, coherentExcited b α⟫_ℂ = if p.1 = .excited then
      Complex.exp (-(‖α‖ ^ 2 / 2 : ℝ)) * (α ^ p.2 / Real.sqrt p.2.factorial) else 0 := by
  rw [← b.repr_apply_apply, coherentExcited, LinearIsometryEquiv.apply_symm_apply]
  rfl

omit [CompleteSpace H] in
private theorem norm_sq_inner_coherentExcited (α : ℂ) (n : ℕ) :
    ‖⟪b (.excited, n), coherentExcited b α⟫_ℂ‖ ^ 2
      = Real.exp (-‖α‖ ^ 2) * (‖α‖ ^ 2) ^ n / n.factorial := by
  have h : Real.exp (-(‖α‖ ^ 2 / 2)) ^ 2 = Real.exp (-‖α‖ ^ 2) := by
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  rw [inner_coherentExcited, ite_eq_left rfl, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg _), h, ← pow_mul, ← pow_mul, mul_comm n 2,
    mul_div_assoc]

/-- **Coherent light and an excited atom** at resonance: the oscillations of the number states,
weighted with the Poisson distribution of mean `|α|²`. -/
theorem hasSum_excitedProbability_coherent (hres : J.atomFreq = J.freq) (α : ℂ) (t : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-‖α‖ ^ 2) * (‖α‖ ^ 2) ^ n / n.factorial
        * Real.cos (J.coupling * Real.sqrt (n + 1) * t) ^ 2)
      (excitedProbability b (jcPropagator J b t (coherentExcited b α))) := by
  have hg : ∀ n, ⟪b (.ground, n), coherentExcited b α⟫_ℂ = 0 := fun n => by
    rw [inner_coherentExcited, ite_eq_right (by simp)]
  simpa only [norm_sq_inner_coherentExcited] using
    hasSum_excitedProbability_resonant J b hres hg t

private theorem not_both_cos_sq_eq_one {x : ℝ} (hx : x ≠ 0) (h1 : Real.cos x ^ 2 = 1)
    (h2 : Real.cos (x * Real.sqrt 2) ^ 2 = 1) : False := by
  have hs : ∀ y : ℝ, Real.cos y ^ 2 = 1 → ∃ k : ℤ, (k : ℝ) * Real.pi = y := by
    intro y hy
    refine Real.sin_eq_zero_iff.mp ((pow_eq_zero_iff two_ne_zero).mp ?_)
    rw [Real.sin_sq, hy, sub_self]
  obtain ⟨k, hk⟩ := hs _ h1
  obtain ⟨j, hj⟩ := hs _ h2
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h
    exact hx (by rw [← hk, h, zero_mul])
  refine irrational_sqrt_two ⟨(j : ℚ) / k, ?_⟩
  have h : (j : ℝ) = k * Real.sqrt 2 :=
    mul_right_cancel₀ Real.pi_ne_zero (by rw [hj, ← hk]; ring)
  push_cast
  rw [h, mul_div_cancel_left₀ _ hk0]

/-- **No complete revival**: if the field has weight on `n = 0` and on `n = 1`, then at resonance
the probability to find the atom excited is smaller than at the start for every `t ≠ 0`. In a
number state it returns to one periodically. -/
theorem excitedProbability_lt_of_weight_zero_one (hres : J.atomFreq = J.freq)
    (hg : J.coupling ≠ 0) {ψ : H} (hψ : ∀ n, ⟪b (.ground, n), ψ⟫_ℂ = 0)
    (h0 : ⟪b (.excited, 0), ψ⟫_ℂ ≠ 0) (h1 : ⟪b (.excited, 1), ψ⟫_ℂ ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    excitedProbability b (jcPropagator J b t ψ) < excitedProbability b ψ := by
  have hP := hasSum_excitedProbability_resonant J b hres hψ t
  have h00 := hasSum_excitedProbability_resonant J b hres hψ 0
  simp only [mul_zero, Real.cos_zero, one_pow, mul_one] at h00
  rw [show excitedProbability b (jcPropagator J b 0 ψ) = excitedProbability b ψ by
    rw [jcPropagator, propagator_zero]] at h00
  have hle : ∀ n : ℕ, ‖⟪b (.excited, n), ψ⟫_ℂ‖ ^ 2
        * Real.cos (J.coupling * Real.sqrt (n + 1) * t) ^ 2
      ≤ ‖⟪b (.excited, n), ψ⟫_ℂ‖ ^ 2 :=
    fun n => mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)
  have hlt : ∀ n : ℕ, ⟪b (.excited, n), ψ⟫_ℂ ≠ 0 →
      Real.cos (J.coupling * Real.sqrt (n + 1) * t) ^ 2 ≠ 1 →
      excitedProbability b (jcPropagator J b t ψ) < excitedProbability b ψ := by
    intro n hn hc
    refine hasSum_lt (i := n) hle ?_ hP h00
    exact mul_lt_of_lt_one_right (pow_pos (norm_pos_iff.mpr hn) 2)
      (lt_of_le_of_ne (Real.cos_sq_le_one _) hc)
  by_cases hc : Real.cos (J.coupling * t) ^ 2 = 1
  · refine hlt 1 h1 fun h => not_both_cos_sq_eq_one (mul_ne_zero hg ht) hc ?_
    rw [Nat.cast_one, one_add_one_eq_two] at h
    rwa [mul_right_comm]
  · refine hlt 0 h0 ?_
    rwa [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]

end PhysicsMath.Optics.QuantumOptics
