module

public import PhysicsMath.Optics.QuantumOptics.CoherentMotion
public import PhysicsMath.Optics.QuantumOptics.StatePhotonStatistics
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Moments

/-!
# Squeezed light

The Gaussian of width `s ℓ` has `Δx = s ℓ/√2` and `Δp = ħ/(√2 s ℓ)`: for `s < 1` one quadrature
fluctuates less than in the vacuum, at the price of the other one. It is the ground state of an
oscillator with the length `s ℓ`. With `s = e^r` it has on average `sinh² r` photons, and only
even numbers of photons. Equality in Heisenberg's relation holds, among normalized Schwartz
functions, exactly for the displaced Gaussians with a real width.

Light with a reduced quadrature, fed into the unused port of an interferometer, was proposed by
Caves to measure phases below the shot noise; that application is not proved here.

## Physical input
The oscillator of `QuantumMechanics/HarmonicOscillator/Basic.lean`. No new postulate.

## Main definitions
- `squeezedOscillator o s hs`: the oscillator of the same frequency with the length `s ℓ`
- `squeezedVacuum o s hs`

## Main results
- `variance_position_squeezedVacuum`, `variance_momentum_squeezedVacuum`
- `loweringOp_squeezedVacuum`: `a ψ = tanh r · a† ψ`
- `inner_eigenbasis_squeezedVacuum_odd`: only even numbers of photons
- `meanPhotonNumber_squeezedVacuum`: `⟨n⟩ = sinh² r`
- `uncertainty_eq_iff_exists_loweringOp_eq_smul`, `uncertainty_eq_iff_exists_coherentState`:
  the states of minimal uncertainty

## Not covered
The squeeze operator as a unitary operator, squeezing of other quadratures than `x` and `p`
(complex widths), and the time evolution of squeezed states.

## References
- D. Stoler, *Equivalence classes of minimum uncertainty packets*, Phys. Rev. D 1, 3217 (1970)
- C. M. Caves, *Quantum-mechanical noise in an interferometer*, Phys. Rev. D 23, 1693 (1981)
-/

@[expose] public section

open SchwartzMap
open scoped InnerProductSpace ComplexConjugate SchwartzMap

namespace PhysicsMath.Optics.QuantumOptics

open QuantumMechanics.HarmonicOscillator QuantumMechanics.Unbounded

variable (o : Oscillator) (s : ℝ) (hs : 0 < s)

/-- The oscillator of the same frequency whose length is `s ℓ`; its mass is `m/s²`. -/
noncomputable def squeezedOscillator : Oscillator :=
  { o with mass := o.mass / s ^ 2, mass_pos := div_pos o.mass_pos (pow_pos hs 2) }

/-- The length of `squeezedOscillator` is `s ℓ`. -/
theorem length_squeezedOscillator : (squeezedOscillator o s hs).length = s * o.length := by
  have hm := o.mass_pos.ne'
  have hw := o.freq_pos.ne'
  have h : (squeezedOscillator o s hs).length ^ 2 = (s * o.length) ^ 2 := by
    rw [Oscillator.length_sq, mul_pow, o.length_sq]
    change o.hbar / (o.mass / s ^ 2 * o.freq) = _
    field_simp
  exact (sq_eq_sq₀ (squeezedOscillator o s hs).length_pos.le
    (mul_pos hs o.length_pos).le).mp h

/-- The **squeezed vacuum**: the Gaussian of width `s ℓ`. -/
noncomputable def squeezedVacuum : 𝓢(ℝ, ℂ) := groundState (squeezedOscillator o s hs)

/-- The squeezed vacuum is normalized. -/
theorem norm_toL2_squeezedVacuum : ‖toL2 (squeezedVacuum o s hs)‖ = 1 :=
  norm_toL2_groundState _

private theorem loweringOp_squeezedOscillator_vacuum :
    loweringOp (squeezedOscillator o s hs) (squeezedVacuum o s hs)
      = (0 : ℂ) • squeezedVacuum o s hs := by
  rw [squeezedVacuum, loweringOp_groundState, zero_smul]

/-- **The position fluctuates with** `Δx² = s²ℓ²/2`. -/
theorem variance_position_squeezedVacuum :
    variance (schwartzPMap positionOp)
        ⟨toL2 (squeezedVacuum o s hs), toL2_mem_schwartzPMap _ _⟩
      = (s * o.length) ^ 2 / 2 := by
  rw [← length_squeezedOscillator o s hs]
  exact variance_position_of_loweringOp_eq_smul
    (loweringOp_squeezedOscillator_vacuum o s hs) (norm_toL2_squeezedVacuum o s hs)

/-- **The momentum fluctuates with** `Δp² = ħ²/(2s²ℓ²)`. -/
theorem variance_momentum_squeezedVacuum :
    variance (schwartzPMap (momentumOp o))
        ⟨toL2 (squeezedVacuum o s hs), toL2_mem_schwartzPMap _ _⟩
      = o.hbar ^ 2 / (2 * (s * o.length) ^ 2) := by
  rw [← length_squeezedOscillator o s hs]
  exact variance_momentum_of_loweringOp_eq_smul
    (loweringOp_squeezedOscillator_vacuum o s hs) (norm_toL2_squeezedVacuum o s hs)

private theorem hasDerivAt_squeezedVacuum (x : ℝ) :
    HasDerivAt (squeezedVacuum o s hs)
      (-(x / (s * o.length) ^ 2) * squeezedVacuum o s hs x) x := by
  have h := (loweringOp_eq_smul_iff _ _ _).mp (loweringOp_squeezedOscillator_vacuum o s hs) x
  refine h.congr_deriv ?_
  rw [length_squeezedOscillator]
  have hl := ofReal_length_ne_zero o
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  push_cast
  field_simp
  ring

private theorem ladder_squeezedVacuum :
    loweringOp o (squeezedVacuum o s hs)
        = ((1 - (s ^ 2)⁻¹ : ℝ) / (Real.sqrt 2 * o.length) : ℂ)
          • positionOp (squeezedVacuum o s hs)
      ∧ raisingOp o (squeezedVacuum o s hs)
        = ((1 + (s ^ 2)⁻¹ : ℝ) / (Real.sqrt 2 * o.length) : ℂ)
          • positionOp (squeezedVacuum o s hs) := by
  have hl := ofReal_length_ne_zero o
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hr : ((Real.sqrt 2 : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hd : ∀ x : ℝ, derivOp (squeezedVacuum o s hs) x
      = -(x / (s * o.length) ^ 2) * squeezedVacuum o s hs x := fun x => by
    rw [derivOp_apply, (hasDerivAt_squeezedVacuum o s hs x).deriv]
  constructor <;>
  · ext x
    simp only [loweringOp, raisingOp, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, smul_apply, add_apply, sub_apply, positionOp_apply, hd, smul_eq_mul]
    push_cast
    field_simp
    ring

/-- **The squeezed vacuum satisfies** `a ψ = tanh r · a† ψ`, where `tanh r = (s² - 1)/(s² + 1)`
for `s = e^r`. -/
theorem loweringOp_squeezedVacuum :
    loweringOp o (squeezedVacuum o s hs)
      = (((s ^ 2 - 1) / (s ^ 2 + 1) : ℝ) : ℂ) • raisingOp o (squeezedVacuum o s hs) := by
  rw [(ladder_squeezedVacuum o s hs).1, (ladder_squeezedVacuum o s hs).2, smul_smul]
  congr 1
  have h : (s ^ 2 : ℝ) + 1 ≠ 0 := by positivity
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have h' : (s : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast h
  push_cast
  field_simp

/-- **Only even numbers of photons**: `⟨2k+1|ψ⟩ = 0`. -/
theorem inner_eigenbasis_squeezedVacuum_odd (k : ℕ) :
    ⟪eigenbasis o (2 * k + 1), toL2 (squeezedVacuum o s hs)⟫_ℂ = 0 := by
  set c : ℕ → ℂ := fun n => ⟪toL2 (eigenfunction o n), toL2 (squeezedVacuum o s hs)⟫_ℂ with hc
  have hrec : ∀ n : ℕ, (Real.sqrt (n + 1) : ℂ) * c (n + 1)
      = (((s ^ 2 - 1) / (s ^ 2 + 1) : ℝ) : ℂ)
        * ⟪toL2 (loweringOp o (eigenfunction o n)), toL2 (squeezedVacuum o s hs)⟫_ℂ := by
    intro n
    rw [hc, ← inner_eigenfunction_loweringOp, loweringOp_squeezedVacuum o s hs, map_smul,
      inner_smul_right, inner_loweringOp]
  have hsq : ∀ n : ℕ, (Real.sqrt (n + 1) : ℂ) ≠ 0 := fun n =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hodd : ∀ k : ℕ, c (2 * k + 1) = 0 := by
    intro k
    induction k with
    | zero =>
      have h := hrec 0
      rw [loweringOp_eigenfunction_zero, map_zero, inner_zero_left, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (hsq 0)
    | succ k ih =>
      have h := hrec (2 * k + 2)
      rw [loweringOp_eigenfunction_succ, map_smul, inner_smul_left, ← mul_assoc] at h
      change _ = _ * c (2 * k + 1) at h
      rw [ih, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (hsq _)
  rw [eigenbasis_apply]
  exact hodd k

/-- **The mean photon number of the squeezed vacuum** is `sinh² r`. -/
theorem meanPhotonNumber_squeezedVacuum (r : ℝ) :
    meanPhotonNumber (statePhotonStatistics o (squeezedVacuum o (Real.exp r) (Real.exp_pos r))
        (norm_toL2_squeezedVacuum o _ _)) = Real.sinh r ^ 2 := by
  have hm := o.mass_pos.ne'
  have hw := o.freq_pos.ne'
  have hh := o.hbar_pos.ne'
  have hx : ‖toL2 (positionOp (squeezedVacuum o (Real.exp r) (Real.exp_pos r)))‖ ^ 2
      = (Real.exp r * o.length) ^ 2 / 2 := by
    refine (norm_sq_positionOp_eigenfunction
      (squeezedOscillator o (Real.exp r) (Real.exp_pos r)) 0).trans ?_
    rw [← Oscillator.length_sq, length_squeezedOscillator, Nat.cast_zero]
    ring
  rw [meanPhotonNumber_statePhotonStatistics, (ladder_squeezedVacuum o _ _).1, map_smul,
    norm_smul, mul_pow, hx, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg o.length_pos.le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, div_pow, sq_abs, mul_pow,
    Real.sq_sqrt zero_le_two, Real.sinh_eq, Real.exp_neg]
  have hl := o.length_pos.ne'
  have he := (Real.exp_pos r).ne'
  field_simp

/-! ### The states of minimal uncertainty -/

/-- A normalized Schwartz function with `Δx Δp = ħ/2` satisfies the eigenvalue equation of the
lowering operator of a squeezed oscillator. -/
private theorem exists_loweringOp_eq_smul_of_uncertainty_eq {f : 𝓢(ℝ, ℂ)} (hf : ‖toL2 f‖ = 1)
    (h : variance (schwartzPMap positionOp) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
        * variance (schwartzPMap (momentumOp o)) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
      = (o.hbar / 2) ^ 2) :
    ∃ (s : ℝ) (hs : 0 < s) (α : ℂ), loweringOp (squeezedOscillator o s hs) f = α • f := by
  set x₀ := expectation (schwartzPMap positionOp) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
  set p₀ := expectation (schwartzPMap (momentumOp o)) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
  set u := toL2 (positionOp f) - (x₀ : ℂ) • toL2 f with hu
  set v := toL2 (momentumOp o f) - (p₀ : ℂ) • toL2 f with hv
  rw [variance, variance, schwartzPMap_apply, schwartzPMap_apply] at h
  change ‖u‖ ^ 2 * ‖v‖ ^ 2 = (o.hbar / 2) ^ 2 at h
  have hcomm : ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ = Complex.I * o.hbar := by
    have h0 : ⟪toL2 (positionOp f), toL2 (momentumOp o f)⟫_ℂ
        - ⟪toL2 (momentumOp o f), toL2 (positionOp f)⟫_ℂ = Complex.I * o.hbar := by
      rw [inner_positionOp, inner_momentumOp, ← inner_sub_right, ← map_sub,
        canonical_commutator, map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hf]
      simp
    rw [← h0, hu, hv]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_positionOp, inner_momentumOp]
    ring
  have him : (⟪u, v⟫_ℂ).im = o.hbar / 2 := by
    have h1 := congrArg Complex.im hcomm
    rw [← inner_conj_symm v u, Complex.sub_im, Complex.conj_im, Complex.I_mul_im,
      Complex.ofReal_re] at h1
    linarith
  have hre : (⟪u, v⟫_ℂ).re = 0 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) u v) 2
    rw [mul_pow, h, Complex.sq_norm, Complex.normSq_apply, him] at h1
    have h2 : (⟪u, v⟫_ℂ).re * (⟪u, v⟫_ℂ).re = 0 :=
      le_antisymm (by linarith) (mul_self_nonneg _)
    exact mul_self_eq_zero.mp h2
  have hinner : ⟪v, u⟫_ℂ = -(Complex.I * (o.hbar / 2 : ℝ)) := by
    rw [← inner_conj_symm]
    refine Complex.ext ?_ ?_
    · rw [Complex.conj_re, hre, Complex.neg_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
        neg_zero]
    · rw [Complex.conj_im, him, Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re]
  have hu0 : 0 < ‖u‖ ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) fun h0 => ?_
    rw [← h0, zero_mul] at h
    exact (pow_pos (half_pos o.hbar_pos) 2).ne h
  set lam := o.hbar / (2 * ‖u‖ ^ 2) with hlam
  have hzero : ‖v - (Complex.I * lam) • u‖ ^ 2 = 0 := by
    have h1 : (⟪v, (Complex.I * lam) • u⟫_ℂ).re = lam * (o.hbar / 2) := by
      have : Complex.I * lam * -(Complex.I * (o.hbar / 2 : ℝ))
          = ((lam * (o.hbar / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul]
        linear_combination (-(lam : ℂ) * (o.hbar / 2 : ℝ)) * Complex.I_sq
      rw [inner_smul_right, hinner, this, Complex.ofReal_re]
    have h2 : ‖v‖ ^ 2 = (o.hbar / 2) ^ 2 / ‖u‖ ^ 2 := by
      rw [eq_div_iff hu0.ne', mul_comm, h]
    rw [@norm_sub_sq ℂ, RCLike.re_eq_complex_re, h1, h2, norm_smul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, hlam]
    field_simp
    ring
  have heq : momentumOp o f - (p₀ : ℂ) • f
      = (Complex.I * lam) • (positionOp f - (x₀ : ℂ) • f) := by
    apply toL2_injective
    rw [map_sub, map_smul, map_smul, map_sub, map_smul, ← hu, ← hv]
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hzero))
  have hσ : 0 < Real.sqrt 2 * ‖u‖ := by
    refine mul_pos (Real.sqrt_pos.mpr zero_lt_two) (lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_)
    rw [← h0, zero_pow two_ne_zero] at hu0
    exact lt_irrefl _ hu0
  set σ := Real.sqrt 2 * ‖u‖ with hσdef
  have hσ2 : σ ^ 2 = o.hbar / lam := by
    have hh := o.hbar_pos.ne'
    rw [hσdef, mul_pow, Real.sq_sqrt zero_le_two, hlam]
    field_simp
  have hs : 0 < σ / o.length := div_pos hσ o.length_pos
  refine ⟨σ / o.length, hs, (σ / Real.sqrt 2 : ℝ)
    * ((x₀ / σ ^ 2 : ℝ) + Complex.I * (p₀ / o.hbar : ℝ)), ?_⟩
  rw [loweringOp_eq_smul_iff]
  intro x
  refine (f.differentiableAt).hasDerivAt.congr_deriv ?_
  have hx := DFunLike.congr_fun heq x
  simp only [momentumOp, LinearMap.smul_apply, sub_apply, smul_apply, positionOp_apply,
    derivOp_apply, smul_eq_mul] at hx
  have hlen : (squeezedOscillator o (σ / o.length) hs).length = σ := by
    rw [length_squeezedOscillator, div_mul_cancel₀ _ o.length_pos.ne']
  have hlam0 : 0 < lam := div_pos o.hbar_pos (mul_pos two_pos hu0)
  have hlamσ : (lam : ℂ) = o.hbar / σ ^ 2 := by
    have : lam = o.hbar / σ ^ 2 := by
      rw [hσ2, div_div_cancel₀ o.hbar_pos.ne']
    exact_mod_cast this
  have hhC : (o.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.hbar_pos.ne'
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hr : ((Real.sqrt 2 : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hb : Real.sqrt 2 * ((σ / Real.sqrt 2 : ℝ)
        * ((x₀ / σ ^ 2 : ℝ) + Complex.I * (p₀ / o.hbar : ℝ)))
        / (squeezedOscillator o (σ / o.length) hs).length
      - 2 * (1 / (2 * (squeezedOscillator o (σ / o.length) hs).length ^ 2) : ℝ) * x
      = (x₀ : ℂ) / σ ^ 2 + Complex.I * p₀ / o.hbar - x / σ ^ 2 := by
    rw [hlen]
    push_cast
    field_simp
  rw [hb]
  rw [hlamσ] at hx
  refine mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hhC))
    (pow_ne_zero 2 hσC)) ?_
  have hx' : (-(Complex.I * o.hbar) * deriv f x - p₀ * f x) * σ ^ 2
      = Complex.I * o.hbar * (x * f x - x₀ * f x) := by
    rw [hx]
    field_simp
  have hR : -(Complex.I * o.hbar) * σ ^ 2
        * (((x₀ : ℂ) / σ ^ 2 + Complex.I * p₀ / o.hbar - x / σ ^ 2) * f x)
      = (-(Complex.I * o.hbar) * x₀ - Complex.I ^ 2 * p₀ * σ ^ 2
          + Complex.I * o.hbar * x) * f x := by
    field_simp
    ring
  rw [hR]
  linear_combination hx' + (p₀ : ℂ) * σ ^ 2 * f x * Complex.I_sq

/-- **Equality in Heisenberg's relation** holds for a normalized Schwartz function exactly if it
is an eigenvector of the lowering operator of an oscillator with some length `s ℓ`. -/
theorem uncertainty_eq_iff_exists_loweringOp_eq_smul {f : 𝓢(ℝ, ℂ)} (hf : ‖toL2 f‖ = 1) :
    variance (schwartzPMap positionOp) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
        * variance (schwartzPMap (momentumOp o)) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
      = (o.hbar / 2) ^ 2
    ↔ ∃ (s : ℝ) (hs : 0 < s) (α : ℂ), loweringOp (squeezedOscillator o s hs) f = α • f := by
  refine ⟨exists_loweringOp_eq_smul_of_uncertainty_eq o hf, ?_⟩
  rintro ⟨s, hs, α, h⟩
  have h' := uncertainty_of_loweringOp_eq_smul h hf
  exact h'

/-- **The states of minimal uncertainty are the displaced Gaussians with a real width**: the
coherent states of the squeezed oscillators, up to a phase. -/
theorem uncertainty_eq_iff_exists_coherentState {f : 𝓢(ℝ, ℂ)} (hf : ‖toL2 f‖ = 1) :
    variance (schwartzPMap positionOp) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
        * variance (schwartzPMap (momentumOp o)) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
      = (o.hbar / 2) ^ 2
    ↔ ∃ (s : ℝ) (hs : 0 < s) (α c : ℂ), ‖c‖ = 1
        ∧ f = c • coherentState (squeezedOscillator o s hs) α := by
  rw [uncertainty_eq_iff_exists_loweringOp_eq_smul o hf]
  constructor
  · rintro ⟨s, hs, α, h⟩
    obtain ⟨c, hc⟩ := exists_eq_smul_coherentState _ h
    refine ⟨s, hs, α, c, ?_, hc⟩
    rw [hc, map_smul, norm_smul, norm_toL2_coherentState, mul_one] at hf
    exact hf
  · rintro ⟨s, hs, α, c, -, h⟩
    refine ⟨s, hs, α, ?_⟩
    rw [h, map_smul, loweringOp_coherentState, smul_comm]

end PhysicsMath.Optics.QuantumOptics
