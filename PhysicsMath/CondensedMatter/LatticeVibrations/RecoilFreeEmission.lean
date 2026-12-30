module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Probability.Distributions.Poisson.Basic
public import PhysicsMath.CondensedMatter.LatticeVibrations.Crystal
public import PhysicsMath.Mathematics.DiagonalPhase
public import PhysicsMath.Mathematics.PoissonMoments
public import PhysicsMath.Optics.QuantumOptics.CoherentStates
public import PhysicsMath.QuantumFieldTheory.FockSpace.Weyl

/-!
# Emission without recoil: Lamb, Mössbauer and Lipkin

A nucleus bound in a crystal emits or absorbs radiation and receives the momentum `ħk`. The
momentum change is sudden, so it acts on the vibrations as the unitary operator `e^{ik·x}`, which
on the mode `j` of the frequency `ω_j`, in which the atom has the share `e_j` (`∑ e_j² = 1`), is the
Weyl operator of the amplitude `f_j = i k e_j √(ħ/(2Mω_j))`. Before the emission the crystal is in
its ground state.

The energy that the vibrations receive is then distributed like that of independent numbers of
quanta with Poisson distributions of mean `|f_j|²`. Its mean is the recoil energy
`E_R = ħ²k²/(2M)` of a free atom (Lamb, Lipkin), but with the probability `e^{-∑ |f_j|²}` nothing
is excited at all: the whole crystal takes up the momentum, and the line is emitted without recoil
(Mössbauer). For Debye's density of modes this fraction is `e^{-3E_R/(2ħω_D)}`. For a chain of atoms
`∑ |f_j|²` grows like `log N`: in one dimension no line without recoil remains.

## Physical input
The crystal is harmonic (an approximation), the recoil is that of a sudden change of momentum (an
approximation, valid if the emission is faster than the vibrations), and the initial state is the
ground state (zero temperature). The last statement about the chain uses the frequencies of the
harmonic ring of `Crystal.lean`, with the zero mode left out (it is a free motion of the whole
crystal) and `e_j² = 1/N`. Debye's density of modes is an approximation. No new postulate.

## Main definitions
- `recoilAmplitude M ħ k e ω`: the amplitudes `f_j`
- `recoilEnergy M ħ k`: `E_R = ħ²k²/(2M)`
- `chainRecoilExponent`: `∑_{j ≠ 0} |f_j|²` for a ring of `N` atoms

## Main results
- `multiplication_groundState_eq_coherentState`: `e^{ik·x}` takes the ground state of a mode to a
  coherent state
- `inner_weyl_secondQuant`: `⟨W(f)Ω, Γ(U) W(f)Ω⟩ = e^{⟨f, Uf⟩ - ‖f‖²}`
- `norm_sq_inner_vacuum_weyl`: **the probability that nothing is excited** is `e^{-‖f‖²}`
- `inner_recoil_evolution_eq_integral`: the energy distribution is that of Poisson distributed
  quanta
- `integral_recoil_energy`: **the mean energy is the recoil energy of a free atom**
- `one_sub_le_exp_neg_norm_sq_recoilAmplitude`: the fraction without recoil is at least
  `1 - E_R/(ħ min ω)`
- `integral_debye`: Debye's exponent `3E_R/(2ħω_D)`
- `tendsto_chainRecoilExponent`: no line without recoil in one dimension

## Not covered
Positive temperature (the Debye–Waller factor at `T > 0`), anharmonicity, the lifetime broadening
of the line, the frequencies of a crystal in three dimensions.

## References
- W. E. Lamb, *Capture of Neutrons by Atoms in a Crystal*, Phys. Rev. 55, 190 (1939)
- R. L. Mössbauer, *Kernresonanzfluoreszenz von Gammastrahlung in Ir191*, Z. Phys. 151, 124 (1958)
- H. J. Lipkin, *Some simple features of the Mössbauer effect*, Ann. Phys. 9, 332 (1960)
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory SchwartzMap
open PhysicsMath.Mathematics PhysicsMath.QuantumFieldTheory.FockSpace
  PhysicsMath.QuantumMechanics.HarmonicOscillator PhysicsMath.Optics.QuantumOptics
open scoped InnerProductSpace ComplexConjugate NNReal Real

namespace PhysicsMath.CondensedMatter.LatticeVibrations

/-! ### One mode: the recoil as a displacement -/

/-- **The recoil on one mode**: multiplying the ground state of an oscillator by `e^{ik x}` gives
the coherent state with `α = i k ℓ/√2`, whose amplitude squared is `E_R/(ħω)`. -/
theorem multiplication_groundState_eq_coherentState (o : Oscillator) (k x : ℝ) :
    Complex.exp (k * x * Complex.I) * groundState o x
      = coherentState o (Complex.I * (k * o.length / Real.sqrt 2 : ℝ)) x := by
  have hl := ofReal_length_ne_zero o
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 zero_lt_two)
  have h0 : (Complex.I * (k * o.length / Real.sqrt 2 : ℝ) : ℂ).re = 0 := by
    rw [Complex.I_mul_re, Complex.ofReal_im, neg_zero]
  rw [coherentState_apply, groundState_apply, h0, gaussianNorm, Complex.ofReal_zero, mul_zero,
    neg_zero, Complex.exp_zero, mul_one, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-! ### Fock space -/

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- `⟨W(f)Ω, Γ(U) W(f)Ω⟩ = e^{⟨f, Uf⟩ - ‖f‖²}`: the amplitude of the state after the recoil and a
later time evolution `U`. -/
theorem inner_weyl_secondQuant (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (f : 𝓗) :
    ⟪weyl f (vacuum 𝓗), secondQuant U (weyl f (vacuum 𝓗))⟫_ℂ
      = Complex.exp (⟪f, U f⟫_ℂ - (‖f‖ : ℂ) ^ 2) := by
  have h : weyl f (vacuum 𝓗) = Complex.exp (-((‖f‖ : ℂ) ^ 2 / 2)) • expVec f := by
    rw [vacuum, weyl_expVec, weylFactor, inner_zero_right, sub_zero, add_zero]
  rw [h, map_smul, secondQuant_expVec, inner_smul_left, inner_smul_right, inner_expVec,
    ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [map_neg, map_div₀, map_pow, Complex.conj_ofReal, map_ofNat]
  ring

/-- **The probability that nothing is excited** by the recoil is `e^{-‖f‖²}`. -/
theorem norm_sq_inner_vacuum_weyl (f : 𝓗) :
    ‖⟪vacuum 𝓗, weyl f (vacuum 𝓗)⟫_ℂ‖ ^ 2 = Real.exp (-‖f‖ ^ 2) := by
  have h : (-((‖f‖ : ℂ) ^ 2 / 2)) = ((-(‖f‖ ^ 2 / 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [inner_vacuum_weyl_vacuum, h, Complex.norm_exp_ofReal, sq (Real.exp _), ← Real.exp_add]
  congr 1
  ring

/-! ### Finitely many modes -/

variable {κ : Type*} [Fintype κ]

/-- The **recoil energy** `ħ²k²/(2M)` of a free atom of mass `M`. -/
noncomputable def recoilEnergy (M hbar k : ℝ) : ℝ := hbar ^ 2 * k ^ 2 / (2 * M)

/-- The amplitudes `f_j = i k e_j √(ħ/(2Mω_j))` of the recoil on the modes. -/
noncomputable def recoilAmplitude (M hbar k : ℝ) (e ω : κ → ℝ) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 fun j => Complex.I * (k * e j * √(hbar / (2 * M * ω j)) : ℝ)

variable {M hbar : ℝ} (k : ℝ) {e ω : κ → ℝ}

omit [Fintype κ] in
/-- `ħω_j |f_j|² = e_j² E_R`. -/
theorem norm_sq_recoilAmplitude_apply (hM : 0 < M) (hh : 0 < hbar) (hω : ∀ j, 0 < ω j) (j : κ) :
    hbar * ω j * ‖recoilAmplitude M hbar k e ω j‖ ^ 2 = e j ^ 2 * recoilEnergy M hbar k := by
  have h := hω j
  have h0 : 0 ≤ hbar / (2 * M * ω j) := by positivity
  change hbar * ω j * ‖Complex.I * ((k * e j * √(hbar / (2 * M * ω j)) : ℝ) : ℂ)‖ ^ 2 = _
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt h0, recoilEnergy]
  field_simp

/-- `‖f‖² = ∑ e_j² E_R/(ħω_j)`. -/
theorem norm_sq_recoilAmplitude (hM : 0 < M) (hh : 0 < hbar) (hω : ∀ j, 0 < ω j) :
    ‖recoilAmplitude M hbar k e ω‖ ^ 2
      = ∑ j, e j ^ 2 * recoilEnergy M hbar k / (hbar * ω j) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← norm_sq_recoilAmplitude_apply (e := e) k hM hh hω j,
    mul_div_cancel_left₀ _ (mul_pos hh (hω j)).ne']

/-- The distribution of the numbers of quanta after the recoil: independent Poisson distributions
of mean `|f_j|²`. -/
noncomputable def quantaMeasure (f : EuclideanSpace ℂ κ) : Measure (κ → ℕ) :=
  Measure.pi fun j => poissonMeasure (‖f j‖₊ ^ 2)

instance (f : EuclideanSpace ℂ κ) : IsProbabilityMeasure (quantaMeasure f) := by
  rw [quantaMeasure]
  infer_instance

private theorem integral_exp_poisson (r : ℝ≥0) (t : ℝ) :
    ∫ n : ℕ, Complex.exp (t * n * Complex.I) ∂poissonMeasure r
      = Complex.exp (r * (Complex.exp (t * Complex.I) - 1)) := by
  rw [← charFun_map_cast_poissonMeasure, charFun_apply_real, integral_map
    (by fun_prop) (by fun_prop)]
  simp

/-- **The energy distribution after the recoil**: the characteristic function of the energy of the
state `W(f)Ω`, evolved for the time `t` with the free vibrations, is that of the energy
`ħ∑ ω_j n_j` with independent Poisson distributed numbers of quanta (times in units of `1/ħ`). -/
theorem inner_recoil_evolution_eq_integral (f : EuclideanSpace ℂ κ) (ω : κ → ℝ) (t : ℝ) :
    ⟪weyl f (vacuum _), secondQuant (diagonalPhase fun j => -(ω j * t)) (weyl f (vacuum _))⟫_ℂ
      = ∫ n, Complex.exp (-(t * ∑ j, ω j * n j : ℝ) * Complex.I) ∂quantaMeasure f := by
  have h : ∀ n : κ → ℕ, Complex.exp (-(t * ∑ j, ω j * n j : ℝ) * Complex.I)
      = ∏ j, Complex.exp (((-(ω j * t) : ℝ) : ℂ) * (n j : ℂ) * Complex.I) := by
    intro n
    rw [← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_mul]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine congrArg (· * Complex.I) (Finset.sum_congr rfl fun j _ => ?_)
    ring
  have hm : ∀ j, (∫ n : ℕ, Complex.exp (((-(ω j * t) : ℝ) : ℂ) * (n : ℂ) * Complex.I)
      ∂poissonMeasure (‖f j‖₊ ^ 2))
      = Complex.exp ((‖f j‖ : ℂ) ^ 2 * (Complex.exp ((-(ω j * t) : ℝ) * Complex.I) - 1)) := by
    intro j
    rw [integral_exp_poisson]
    push_cast
    rfl
  simp only [h]
  rw [quantaMeasure, integral_fintype_prod_eq_prod
      (fun j (n : ℕ) => Complex.exp (((-(ω j * t) : ℝ) : ℂ) * (n : ℂ) * Complex.I)),
    Finset.prod_congr rfl fun j _ => hm j, ← Complex.exp_sum, inner_weyl_secondQuant,
    inner_diagonalPhase]
  congr 1
  have h2 : ((‖f‖ : ℂ)) ^ 2 = ∑ j, (‖f j‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
    push_cast
    rfl
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.conj_mul']
  ring

private theorem integral_cast_poisson (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r)
      ∧ ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r = r := by
  have h := (hasSum_mul_pow_div_factorial (r : ℝ)).mul_left (Real.exp (-r))
  have h' : HasSum (fun n : ℕ => Real.exp (-r) * (r : ℝ) ^ n / n.factorial * (n : ℝ)) r := by
    have e1 : Real.exp (-(r : ℝ)) * ((r : ℝ) * Real.exp r) = r := by
      have h1 : Real.exp (-(r : ℝ)) * Real.exp r = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination (r : ℝ) * h1
    rw [e1] at h
    refine h.congr_fun fun n => ?_
    ring
  have hi : Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine h'.summable.congr fun n => ?_
    rw [Real.norm_natCast]
  exact ⟨hi, (hasSum_integral_poissonMeasure hi).unique h'⟩

/-- **The mean energy is the recoil energy of a free atom**, `ħ²k²/(2M)`, although with a positive
probability no energy at all is transferred. -/
theorem integral_recoil_energy (hM : 0 < M) (hh : 0 < hbar) (hω : ∀ j, 0 < ω j)
    (he : ∑ j, e j ^ 2 = 1) :
    ∫ n, hbar * ∑ j, ω j * n j ∂quantaMeasure (recoilAmplitude M hbar k e ω)
      = recoilEnergy M hbar k := by
  set f := recoilAmplitude M hbar k e ω with hf
  have hi : ∀ j, Integrable (fun n : κ → ℕ => (n j : ℝ)) (quantaMeasure f) := fun j =>
    (integrable_comp_eval (μ := fun j => poissonMeasure (‖f j‖₊ ^ 2)) (i := j)
      (integral_cast_poisson _).1 :)
  have hv : ∀ j, ∫ n, (n j : ℝ) ∂quantaMeasure f = ‖f j‖ ^ 2 := fun j => by
    rw [quantaMeasure, integral_comp_eval (μ := fun j => poissonMeasure (‖f j‖₊ ^ 2)) (i := j)
      (f := fun n : ℕ => (n : ℝ)) (integral_cast_poisson _).1.aestronglyMeasurable,
      (integral_cast_poisson _).2]
    simp
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (hi j).const_mul _]
  simp only [integral_const_mul, hv, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => hf ▸ norm_sq_recoilAmplitude_apply (e := e) k hM hh hω j,
    ← Finset.sum_mul, he, one_mul]

/-- **The fraction without recoil** is at least `1 - E_R/(ħ ω₀)` if all frequencies are at least
`ω₀`. -/
theorem one_sub_le_exp_neg_norm_sq_recoilAmplitude (hM : 0 < M) (hh : 0 < hbar) {ω₀ : ℝ}
    (h0 : 0 < ω₀) (hω : ∀ j, ω₀ ≤ ω j) (he : ∑ j, e j ^ 2 = 1) :
    1 - recoilEnergy M hbar k / (hbar * ω₀)
      ≤ Real.exp (-‖recoilAmplitude M hbar k e ω‖ ^ 2) := by
  have hR : 0 ≤ recoilEnergy M hbar k := by
    rw [recoilEnergy]
    positivity
  have h : ‖recoilAmplitude M hbar k e ω‖ ^ 2 ≤ recoilEnergy M hbar k / (hbar * ω₀) := by
    rw [norm_sq_recoilAmplitude k hM hh fun j => h0.trans_le (hω j)]
    calc ∑ j, e j ^ 2 * recoilEnergy M hbar k / (hbar * ω j)
        ≤ ∑ j, e j ^ 2 * recoilEnergy M hbar k / (hbar * ω₀) :=
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hR)
            (mul_pos hh h0) (mul_le_mul_of_nonneg_left (hω j) hh.le)
      _ = _ := by rw [← Finset.sum_div, ← Finset.sum_mul, he, one_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith

/-! ### Debye's density of modes -/

/-- **Debye's exponent**: with the density of modes `3ω²/ω_D³` on `[0, ω_D]` the sum
`∑ e_j² E_R/(ħω_j)` becomes `3E_R/(2ħω_D)`, so the fraction without recoil is
`e^{-3E_R/(2ħω_D)}`. -/
theorem integral_debye {ωD : ℝ} (hD : 0 < ωD) (E hbar : ℝ) :
    ∫ ω in (0 : ℝ)..ωD, 3 * ω ^ 2 / ωD ^ 3 * (E / (hbar * ω)) = 3 * E / (2 * hbar * ωD) := by
  have h : ∀ ω : ℝ, 3 * ω ^ 2 / ωD ^ 3 * (E / (hbar * ω)) = (3 * E / (hbar * ωD ^ 3)) * ω := by
    intro ω
    rcases eq_or_ne ω 0 with h | h
    · simp [h]
    field_simp
  simp only [h]
  rw [intervalIntegral.integral_const_mul, integral_id]
  have := hD.ne'
  field_simp
  ring

/-! ### A chain: no line without recoil in one dimension -/

/-- The exponent `∑_{q ≠ 0} |f_q|²` of the fraction without recoil for an atom in a ring of `N`
atoms, with the frequencies `ω_q = 2√(K/M) |sin(πq/N)|` and the shares `e_q² = 1/N`. -/
noncomputable def chainRecoilExponent (M hbar k K : ℝ) (N : ℕ) [NeZero N] : ℝ :=
  ∑ q ∈ Finset.univ.erase (0 : Site 1 N),
    recoilEnergy M hbar k / (N * (hbar * dispersion √(K / M) (latticePoint q)))

/-- The frequencies in `chainRecoilExponent` are those of the normal modes of the harmonic ring of
`Crystal.lean`. -/
theorem sq_dispersion_eq_eigenvalue {N : ℕ} [NeZero N] (hM : 0 < M) {K : ℝ} (hK : 0 ≤ K)
    (q : Site 1 N) :
    dispersion √(K / M) (latticePoint q) ^ 2 = (crystalModes 1 N hM K).eigenvalue q :=
  (eigenvalue_crystalModes_eq hM K hK q).symm

private theorem harmonic_le_sum (hM : 0 < M) (hh : 0 < hbar) {K : ℝ} (hK : 0 < K) (n : ℕ) :
    recoilEnergy M hbar k / (hbar * (2 * √(K / M) * π)) * harmonic n
      ≤ chainRecoilExponent M hbar k K (n + 1) := by
  have hc : 0 < √(K / M) := Real.sqrt_pos.2 (div_pos hK hM)
  have hR : 0 ≤ recoilEnergy M hbar k := by
    rw [recoilEnergy]
    positivity
  have hsum : chainRecoilExponent M hbar k K (n + 1)
      = ∑ j : Fin n, recoilEnergy M hbar k / ((n + 1 : ℕ) * (hbar
        * (2 * √(K / M) * |Real.sin (π * (((j : ℕ) + 1 : ℕ) / (n + 1 : ℕ)))|))) := by
    have e : ∀ F : ZMod (n + 1) → ℝ, ∑ q ∈ Finset.univ.erase (0 : Site 1 (n + 1)), F (q 0)
        = ∑ j : Fin n, F (Fin.succ j) := by
      intro F
      have h1 : ∑ q : Site 1 (n + 1), F (q 0) = ∑ z : ZMod (n + 1), F z :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod (n + 1))) _ _ fun q => rfl
      have h2 : ∑ z : ZMod (n + 1), F z = F 0 + ∑ j : Fin n, F (Fin.succ j) :=
        Fin.sum_univ_succ (n := n) F
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), h1, h2, Pi.zero_apply,
        add_sub_cancel_left]
    rw [chainRecoilExponent]
    simp only [dispersion_one, latticePoint]
    exact e fun z => recoilEnergy M hbar k / ((n + 1 : ℕ)
      * (hbar * (2 * √(K / M) * |Real.sin (π * ((z.val : ℝ) / (n + 1 : ℕ)))|)))
  rw [hsum, harmonic, Rat.cast_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun i => recoilEnergy M hbar k / (hbar * (2 * √(K / M) * π)) * (((i + 1 : ℕ) : ℚ)⁻¹ : ℚ))]
  refine Finset.sum_le_sum fun j _ => ?_
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hj : (0 : ℝ) < ((j : ℕ) + 1 : ℕ) := by positivity
  have hjn : (((j : ℕ) + 1 : ℕ) : ℝ) < (n + 1 : ℕ) := by
    exact_mod_cast Nat.succ_lt_succ j.isLt
  have hs : 0 < Real.sin (π * (((j : ℕ) + 1 : ℕ) / (n + 1 : ℕ))) := by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (div_pos hj hN)) ?_
    exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hN).2 hjn)
  have hle := Real.sin_le (mul_nonneg Real.pi_pos.le (div_nonneg hj.le hN.le))
  have hd : ((n + 1 : ℕ) : ℝ) * (hbar * (2 * √(K / M)
        * |Real.sin (π * (((j : ℕ) + 1 : ℕ) / (n + 1 : ℕ)))|))
      ≤ hbar * (2 * √(K / M) * π) * ((j : ℕ) + 1 : ℕ) := by
    rw [abs_of_pos hs]
    have h1 := mul_le_mul_of_nonneg_left hle
      (show (0 : ℝ) ≤ (n + 1 : ℕ) * (hbar * (2 * √(K / M))) by positivity)
    refine le_of_eq_of_le (by ring) (h1.trans_eq ?_)
    field_simp
  rw [Rat.cast_inv, Rat.cast_natCast, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left hR (by rw [abs_of_pos hs]; positivity) hd

/-- **In one dimension there is no line without recoil**: the exponent grows without bound (like
`log N`) as the chain becomes long, so the fraction `e^{-‖f‖²}` tends to zero. -/
theorem tendsto_chainRecoilExponent (hM : 0 < M) (hh : 0 < hbar) (hk : k ≠ 0) {K : ℝ}
    (hK : 0 < K) :
    Tendsto (fun n : ℕ => chainRecoilExponent M hbar k K (n + 1)) atTop atTop := by
  have hc : 0 < √(K / M) := Real.sqrt_pos.2 (div_pos hK hM)
  have hR : 0 < recoilEnergy M hbar k := by
    rw [recoilEnergy]
    have := pow_pos hh 2
    positivity
  have h : Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => log_add_one_le_harmonic n) ?_
    exact Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact tendsto_atTop_mono (harmonic_le_sum k hM hh hK)
    (h.const_mul_atTop (div_pos hR (by positivity)))

end PhysicsMath.CondensedMatter.LatticeVibrations
