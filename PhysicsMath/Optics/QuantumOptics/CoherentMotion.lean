module

public import PhysicsMath.Optics.QuantumOptics.CoherentStates
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Motion

/-!
# Fluctuations and time evolution of coherent states

A normalized eigenvector of `a` has `Δx² = ħ/(2mω)` and `Δp² = mωħ/2`, as the ground state. Under
the time evolution of the oscillator a coherent state stays a coherent state, up to a phase, with
the amplitude `e^{-iωt} α`: the packet keeps its shape, its centre follows the classical orbit and
`Δx Δp = ħ/2` at all times.

## Physical input
The oscillator of `QuantumMechanics/HarmonicOscillator/Basic.lean` and the Schrödinger equation
(`Unbounded/Postulates.lean`, through `isUnboundedSchrodingerEvolution_hamiltonian`). No new
postulate.

## Main results
- `variance_position_of_loweringOp_eq_smul`, `variance_momentum_of_loweringOp_eq_smul`
- `propagator_coherentState`: `U(t) |α⟩ = e^{-iωt/2} |e^{-iωt} α⟩`
- `isUnboundedSchrodingerEvolution_coherentState`: this solves the Schrödinger equation
- `uncertainty_propagator_coherentState`: `Δx Δp = ħ/2` at all times
- `position_mean_propagator_coherentState`, `momentum_mean_propagator_coherentState`: the centre
  moves on the classical orbit

## References
- E. Schrödinger, *Der stetige Übergang von der Mikro- zur Makromechanik*,
  Naturwissenschaften 14, 664 (1926)
- R. J. Glauber, *Coherent and incoherent states of the radiation field*,
  Phys. Rev. 131, 2766 (1963)
-/

@[expose] public section

open MeasureTheory SchwartzMap
open scoped InnerProductSpace ComplexConjugate SchwartzMap

namespace PhysicsMath.Optics.QuantumOptics

open QuantumMechanics.HarmonicOscillator QuantumMechanics.Unbounded

variable (o : Oscillator)

section Eigenvector

variable {o} {α : ℂ} {f : 𝓢(ℝ, ℂ)}

/-- The mean position `√2 ℓ Re α` of a normalized eigenvector of `a`. -/
theorem expectation_position_of_loweringOp_eq_smul (hf : loweringOp o f = α • f)
    (hn : ‖toL2 f‖ = 1) :
    expectation (schwartzPMap positionOp) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
      = Real.sqrt 2 * o.length * α.re := by
  rw [expectation, schwartzPMap_apply, re_inner_positionOp o, hf, map_smul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hn]
  simp

/-- The mean momentum `√2 (ħ/ℓ) Im α` of a normalized eigenvector of `a`. -/
theorem expectation_momentum_of_loweringOp_eq_smul (hf : loweringOp o f = α • f)
    (hn : ‖toL2 f‖ = 1) :
    expectation (schwartzPMap (momentumOp o)) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
      = Real.sqrt 2 * (o.hbar / o.length) * α.im := by
  rw [expectation, schwartzPMap_apply, re_inner_momentumOp, hf, map_smul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hn]
  simp

/-- `‖(a† - ᾱ) f‖ = 1`: the only fluctuation of an eigenvector of `a` comes from `[a, a†] = 1`. -/
theorem norm_sq_raisingOp_sub_of_loweringOp_eq_smul (hf : loweringOp o f = α • f)
    (hn : ‖toL2 f‖ = 1) :
    ‖toL2 (raisingOp o f) - conj α • toL2 f‖ ^ 2 = 1 := by
  have hff : ⟪toL2 f, toL2 f⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hn]
    simp
  have h1 : ⟪toL2 (raisingOp o f), toL2 f⟫_ℂ = α := by
    rw [inner_raisingOp, hf, map_smul, inner_smul_right, hff, mul_one]
  have h2 : ‖toL2 (raisingOp o f)‖ ^ 2 = ‖α‖ ^ 2 + 1 := by
    have hc := lowering_raising o f
    rw [sub_eq_iff_eq_add, hf, map_smul] at hc
    have h3 : ⟪toL2 f, toL2 (raisingOp o f)⟫_ℂ = conj α := by
      rw [← inner_conj_symm, h1]
    have h : ⟪toL2 (raisingOp o f), toL2 (raisingOp o f)⟫_ℂ = ((‖α‖ ^ 2 + 1 : ℝ) : ℂ) := by
      rw [inner_raisingOp, hc, map_add, map_smul, inner_add_right, inner_smul_right, h3, hff,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [inner_self_eq_norm_sq_to_K] at h
    rw [← Complex.coe_algebraMap, ← map_pow] at h
    exact (algebraMap ℝ ℂ).injective h
  have h3 : (⟪toL2 (raisingOp o f), conj α • toL2 f⟫_ℂ).re = ‖α‖ ^ 2 := by
    rw [inner_smul_right, h1, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [@norm_sub_sq ℂ, RCLike.re_eq_complex_re, h2, h3, norm_smul, RCLike.norm_conj, hn]
  ring

/-- **The fluctuation of the position** `Δx² = ℓ²/2 = ħ/(2mω)` in a normalized eigenvector of `a`,
the same as in the ground state. -/
theorem variance_position_of_loweringOp_eq_smul (hf : loweringOp o f = α • f)
    (hn : ‖toL2 f‖ = 1) :
    variance (schwartzPMap positionOp) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
      = o.length ^ 2 / 2 := by
  have h : toL2 (positionOp f) - ((Real.sqrt 2 * o.length * α.re : ℝ) : ℂ) • toL2 f
      = ((o.length : ℂ) / Real.sqrt 2) • (toL2 (raisingOp o f) - conj α • toL2 f) := by
    have hs : ((Real.sqrt 2 : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
    have hs2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
    have hre : (α.re : ℂ) = (α + conj α) / 2 := Complex.re_eq_add_conj α
    rw [positionOp_eq_ladder o, hf, map_smul, map_add, map_smul, Complex.ofReal_mul,
      Complex.ofReal_mul, hre]
    match_scalars
    · field_simp
      rw [hs2]
      ring
    · norm_num
  rw [variance, expectation_position_of_loweringOp_eq_smul hf hn, schwartzPMap_apply, h,
    norm_smul, mul_pow, norm_sq_raisingOp_sub_of_loweringOp_eq_smul hf hn, norm_div,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg o.length_pos.le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt zero_le_two, mul_one]

/-- **The fluctuation of the momentum** `Δp² = ħ²/(2ℓ²) = mωħ/2` in a normalized eigenvector of
`a`, the same as in the ground state. -/
theorem variance_momentum_of_loweringOp_eq_smul (hf : loweringOp o f = α • f)
    (hn : ‖toL2 f‖ = 1) :
    variance (schwartzPMap (momentumOp o)) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
      = o.hbar ^ 2 / (2 * o.length ^ 2) := by
  have h : toL2 (momentumOp o f)
        - ((Real.sqrt 2 * (o.hbar / o.length) * α.im : ℝ) : ℂ) • toL2 f
      = (Complex.I * o.hbar / (Real.sqrt 2 * o.length))
        • (toL2 (raisingOp o f) - conj α • toL2 f) := by
    have hs : ((Real.sqrt 2 : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
    have hs2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
    have hl := ofReal_length_ne_zero o
    have him : (α.im : ℂ) = Complex.I * (conj α - α) / 2 := by
      rw [Complex.im_eq_sub_conj]
      field_simp
      rw [Complex.I_sq]
      ring
    rw [momentumOp_eq_ladder, hf, map_smul, map_sub, map_smul, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_div, him]
    have hinv : ((Real.sqrt 2 : ℂ))⁻¹ = (Real.sqrt 2 : ℂ) / 2 :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_div_assoc, ← sq, hs2, div_self two_ne_zero])
    match_scalars
    all_goals simp only [div_eq_mul_inv, mul_inv, hinv]
    ring
  rw [variance, expectation_momentum_of_loweringOp_eq_smul hf hn, schwartzPMap_apply, h,
    norm_smul, mul_pow, norm_sq_raisingOp_sub_of_loweringOp_eq_smul hf hn, norm_div, norm_mul,
    norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg o.length_pos.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg o.hbar_pos.le, div_pow, one_mul, mul_pow, Real.sq_sqrt zero_le_two,
    mul_one]

/-- **A normalized eigenvector of `a` attains Heisenberg's bound** `Δx Δp = ħ/2`. -/
theorem uncertainty_of_loweringOp_eq_smul (hf : loweringOp o f = α • f) (hn : ‖toL2 f‖ = 1) :
    variance (schwartzPMap positionOp) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
        * variance (schwartzPMap (momentumOp o)) ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩
      = (o.hbar / 2) ^ 2 := by
  have hl := o.length_pos.ne'
  rw [variance_position_of_loweringOp_eq_smul hf hn,
    variance_momentum_of_loweringOp_eq_smul hf hn]
  field_simp

end Eigenvector

/-- The amplitude `e^{-iωt} α` at time `t`: it turns on a circle, as `x + i p/(mω)` of the
classical oscillator. -/
noncomputable def amplitudeAt (α : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * o.freq * t)) * α

/-- The number of photons `|α|²` does not change in time. -/
theorem norm_amplitudeAt (α : ℂ) (t : ℝ) : ‖amplitudeAt o α t‖ = ‖α‖ := by
  have h : -(Complex.I * o.freq * t) = ((-(o.freq * t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [amplitudeAt, norm_mul, h, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Time evolution of a coherent state**: `U(t) |α⟩ = e^{-iωt/2} |e^{-iωt} α⟩`. -/
theorem propagator_coherentState (α : ℂ) (t : ℝ) :
    propagator (eigenbasis o) (energy o) o.hbar t (toL2 (coherentState o α))
      = Complex.exp (-(Complex.I * o.freq * t / 2))
        • toL2 (coherentState o (amplitudeAt o α t)) := by
  have hphase : ∀ n : ℕ, phase (energy o) o.hbar t n
      = Complex.exp (-(Complex.I * o.freq * t / 2))
        * Complex.exp (-(Complex.I * o.freq * t)) ^ n := by
    intro n
    have hh : (o.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.hbar_pos.ne'
    rw [phase, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    simp only [energy]
    push_cast
    field_simp
    ring
  apply (eigenbasis o).repr.injective
  ext n
  rw [repr_propagator, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    inner_eigenbasis_coherentState, inner_eigenbasis_coherentState, norm_amplitudeAt,
    amplitudeAt, mul_pow, hphase]
  ring

/-- A coherent state is in the domain of the Hamiltonian, and `t ↦ U(t) |α⟩` solves the
Schrödinger equation. -/
theorem isUnboundedSchrodingerEvolution_coherentState (α : ℂ) :
    IsUnboundedSchrodingerEvolution o.hbar (hamiltonian o)
      (fun t => propagator (eigenbasis o) (energy o) o.hbar t (toL2 (coherentState o α))) :=
  isUnboundedSchrodingerEvolution_hamiltonian o (toL2_mem_domain o _)

/-- The Schwartz function that represents the state at time `t` is `e^{-iωt/2} |e^{-iωt} α⟩`,
again an eigenvector of `a`. -/
private theorem state_at (α : ℂ) (t : ℝ) {g : 𝓢(ℝ, ℂ)}
    (hg : toL2 g = propagator (eigenbasis o) (energy o) o.hbar t (toL2 (coherentState o α))) :
    loweringOp o g = amplitudeAt o α t • g ∧ ‖toL2 g‖ = 1 := by
  have h : g = Complex.exp (-(Complex.I * o.freq * t / 2))
      • coherentState o (amplitudeAt o α t) := by
    apply toL2_injective
    rw [hg, map_smul, propagator_coherentState]
  refine ⟨?_, by rw [hg, LinearIsometryEquiv.norm_map, norm_toL2_coherentState]⟩
  rw [h, map_smul, loweringOp_coherentState, smul_comm]

/-- **Minimal uncertainty at all times**: `Δx Δp = ħ/2` for the state `U(t) |α⟩`, represented by
the Schwartz function `g`. -/
theorem uncertainty_propagator_coherentState (α : ℂ) (t : ℝ) {g : 𝓢(ℝ, ℂ)}
    (hg : toL2 g = propagator (eigenbasis o) (energy o) o.hbar t (toL2 (coherentState o α))) :
    variance (schwartzPMap positionOp) ⟨toL2 g, toL2_mem_schwartzPMap _ g⟩
        * variance (schwartzPMap (momentumOp o)) ⟨toL2 g, toL2_mem_schwartzPMap _ g⟩
      = (o.hbar / 2) ^ 2 :=
  uncertainty_of_loweringOp_eq_smul (state_at o α t hg).1 (state_at o α t hg).2

private theorem amplitudeAt_re_im (α : ℂ) (t : ℝ) :
    (amplitudeAt o α t).re = α.re * Real.cos (o.freq * t) + α.im * Real.sin (o.freq * t)
      ∧ (amplitudeAt o α t).im
        = α.im * Real.cos (o.freq * t) - α.re * Real.sin (o.freq * t) := by
  have h : -(Complex.I * o.freq * t) = ((-(o.freq * t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [amplitudeAt, h, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  exact ⟨by ring, by ring⟩

/-- **The centre of the packet follows the classical orbit**:
`⟨x⟩(t) = x₀ cos ωt + (p₀/mω) sin ωt`, with `x₀ = √2 ℓ Re α` and `p₀ = √2 (ħ/ℓ) Im α`. -/
theorem position_mean_propagator_coherentState (α : ℂ) (t : ℝ) {g : 𝓢(ℝ, ℂ)}
    (hg : toL2 g = propagator (eigenbasis o) (energy o) o.hbar t (toL2 (coherentState o α))) :
    expectation (schwartzPMap positionOp) ⟨toL2 g, toL2_mem_schwartzPMap _ g⟩
      = Real.sqrt 2 * o.length * α.re * Real.cos (o.freq * t)
        + Real.sqrt 2 * (o.hbar / o.length) * α.im / (o.mass * o.freq)
          * Real.sin (o.freq * t) := by
  have hm := o.mass_pos.ne'
  have hw := o.freq_pos.ne'
  have hl := o.length_pos.ne'
  have hh : o.hbar = o.length ^ 2 * (o.mass * o.freq) := by
    rw [o.length_sq]
    field_simp
  rw [expectation_position_of_loweringOp_eq_smul (state_at o α t hg).1 (state_at o α t hg).2,
    (amplitudeAt_re_im o α t).1, hh]
  field_simp

/-- `⟨p⟩(t) = p₀ cos ωt - mω x₀ sin ωt`. -/
theorem momentum_mean_propagator_coherentState (α : ℂ) (t : ℝ) {g : 𝓢(ℝ, ℂ)}
    (hg : toL2 g = propagator (eigenbasis o) (energy o) o.hbar t (toL2 (coherentState o α))) :
    expectation (schwartzPMap (momentumOp o)) ⟨toL2 g, toL2_mem_schwartzPMap _ g⟩
      = Real.sqrt 2 * (o.hbar / o.length) * α.im * Real.cos (o.freq * t)
        - o.mass * o.freq * (Real.sqrt 2 * o.length * α.re) * Real.sin (o.freq * t) := by
  have hm := o.mass_pos.ne'
  have hw := o.freq_pos.ne'
  have hl := o.length_pos.ne'
  have hh : o.hbar = o.length ^ 2 * (o.mass * o.freq) := by
    rw [o.length_sq]
    field_simp
  rw [expectation_momentum_of_loweringOp_eq_smul (state_at o α t hg).1 (state_at o α t hg).2,
    (amplitudeAt_re_im o α t).2, hh]
  field_simp

end PhysicsMath.Optics.QuantumOptics
