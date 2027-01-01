module

public import PhysicsMath.Optics.Interfaces.Energy

/-!
# Waves in media with a permittivity and permeability of any sign

A medium with `D = εE` and `B = μH`, where `ε` and `μ` are real numbers of any sign. Real wave
vectors exist exactly for `εμ > 0`. If both are negative, the energy of a plane wave runs opposite
to its wave vector (Veselago).

## Physical assumptions
The macroscopic Maxwell equations with `D = εE` and `B = μH` as in `Optics/Interfaces/`, but with
**real constants `ε, μ ≠ 0` of any sign**: the response of the material at the frequency of the
wave, which is an input. Materials with `ε, μ < 0` are dispersive and absorb; both are left out.
For negative constants the equations hold for one frequency only, so only fields of one frequency
have a meaning here. How rings and wires produce such constants is in `Optics/Metamaterials/`.

Not covered: dispersion, absorption, the energy density.

## Main definitions
- `MaxwellSigned`, `IsSignedWave`, `meanFlux`

## Main results
- `maxwellSigned_iff_maxwellAt`: for positive constants these are the equations of
  `Optics/Interfaces/`
- `maxwellSigned_planeWave_iff`, `IsSignedWave.dispersion`
- `exists_real_wave_iff`: real wave vectors exist exactly for `εμ > 0`
- `meanFlux_eq_smul`: the mean flux of energy is `|E|² k/(2μω)`

## References
- V. G. Veselago, *The electrodynamics of substances with simultaneously negative values of ε
  and μ*, Sov. Phys. Usp. **10**, 509 (1968)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces
open scoped Matrix ComplexConjugate

namespace PhysicsMath.Optics.NegativeRefraction

/-- Maxwell's equations without free charges and currents with `D = εE` and `H = B/μ`, at the
event `x`, for real constants `ε, μ` of any sign. -/
structure MaxwellSigned (ε μ : ℝ) (E B : VectorField ℂ) (x : FourVector) : Prop where
  /-- Gauss's law `∇ · D = 0`. -/
  gauss : ε • spatialDiv E x = 0
  /-- Ampère–Maxwell law `∇ × H = ∂_t D`. -/
  ampere : ∀ i, μ⁻¹ • spatialCurl B x i = ε • partialDeriv 0 (fun y => E y i) x
  /-- No magnetic charges, `∇ · B = 0`. -/
  gauss_magnetism : spatialDiv B x = 0
  /-- Faraday's law `∇ × E = -∂_t B`. -/
  faraday : ∀ i, spatialCurl E x i = -partialDeriv 0 (fun y => B y i) x

/-- For positive constants these are Maxwell's equations of `Optics/Interfaces/`. -/
theorem maxwellSigned_iff_maxwellAt (M : Medium) (E B : VectorField ℂ) (x : FourVector) :
    MaxwellSigned M.ε M.μ E B x ↔ MaxwellAt M E B x :=
  ⟨fun h => ⟨h.gauss, h.ampere, h.gauss_magnetism, h.faraday⟩,
    fun h => ⟨h.gauss, h.ampere, h.gauss_magnetism, h.faraday⟩⟩

/-- The conditions on the amplitudes of a plane wave. -/
structure IsSignedWave (ε μ : ℝ) (k : Fin 3 → ℂ) (ω : ℝ) (e b : Fin 3 → ℂ) : Prop where
  /-- `E` is transverse. -/
  transverse_E : k ⬝ᵥ e = 0
  /-- `k × b = -ωεμ e`. -/
  cross_B : k ⨯₃ b = -(((ω : ℂ) * ε * μ) • e)
  /-- `B` is transverse. -/
  transverse_B : k ⬝ᵥ b = 0
  /-- `k × e = ω b`. -/
  cross_E : k ⨯₃ e = (ω : ℂ) • b

/-- A plane wave solves Maxwell's equations exactly if its amplitudes satisfy `IsSignedWave`. -/
theorem maxwellSigned_planeWave_iff {ε μ : ℝ} (hε : ε ≠ 0) (hμ : μ ≠ 0) (k : Fin 3 → ℂ) (ω : ℝ)
    (e b : Fin 3 → ℂ) (x : FourVector) :
    MaxwellSigned ε μ (planeWave k ω e) (planeWave k ω b) x ↔ IsSignedWave ε μ k ω e b := by
  have hI : I * phase k ω x ≠ 0 := mul_ne_zero I_ne_zero (phase_ne_zero k ω x)
  have hμ' : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ
  have hg : ε • spatialDiv (planeWave k ω e) x = 0 ↔ k ⬝ᵥ e = 0 := by
    rw [smul_eq_zero_iff_right hε, divergence_planeWave, mul_eq_zero, or_iff_right hI]
  have hm : spatialDiv (planeWave k ω b) x = 0 ↔ k ⬝ᵥ b = 0 := by
    rw [divergence_planeWave, mul_eq_zero, or_iff_right hI]
  have ha : ∀ i, (μ⁻¹ • spatialCurl (planeWave k ω b) x i
        = ε • partialDeriv 0 (fun y => planeWave k ω e y i) x)
      ↔ (k ⨯₃ b) i = -(((ω : ℂ) * ε * μ) • e) i := by
    intro i
    have h1 : μ⁻¹ • spatialCurl (planeWave k ω b) x i
        - ε • partialDeriv 0 (fun y => planeWave k ω e y i) x
        = I * phase k ω x * (μ : ℂ)⁻¹ * ((k ⨯₃ b) i - -(((ω : ℂ) * ε * μ) • e) i) := by
      rw [curl_planeWave, partialDeriv_planeWave, phaseExponent_single_zero]
      simp only [real_smul, ofReal_inv, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [← sub_eq_zero, h1, mul_eq_zero, or_iff_right (mul_ne_zero hI (inv_ne_zero hμ')),
      sub_eq_zero]
  have hf : ∀ i,
      (spatialCurl (planeWave k ω e) x i = -partialDeriv 0 (fun y => planeWave k ω b y i) x)
      ↔ (k ⨯₃ e) i = ((ω : ℂ) • b) i := by
    intro i
    have h1 : spatialCurl (planeWave k ω e) x i - -partialDeriv 0 (fun y => planeWave k ω b y i) x
        = I * phase k ω x * ((k ⨯₃ e) i - ((ω : ℂ) • b) i) := by
      rw [curl_planeWave, partialDeriv_planeWave, phaseExponent_single_zero]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [← sub_eq_zero, h1, mul_eq_zero, or_iff_right hI, sub_eq_zero]
  constructor
  · intro h
    exact ⟨hg.1 h.gauss, funext fun i => (ha i).1 (h.ampere i), hm.1 h.gauss_magnetism,
      funext fun i => (hf i).1 (h.faraday i)⟩
  · intro h
    exact ⟨hg.2 h.transverse_E, fun i => (ha i).2 (congrFun h.cross_B i), hm.2 h.transverse_B,
      fun i => (hf i).2 (congrFun h.cross_E i)⟩

/-- **Dispersion relation** `k·k = εμω²`. -/
theorem IsSignedWave.dispersion {ε μ ω : ℝ} {k e b : Fin 3 → ℂ} (h : IsSignedWave ε μ k ω e b)
    (he : e ≠ 0) : k ⬝ᵥ k = ε * μ * ω ^ 2 := by
  have h1 := cross_cross_self k e
  rw [h.cross_E, map_smul, h.cross_B, h.transverse_E, zero_smul, zero_sub] at h1
  have h2 : ((ε : ℂ) * μ * ω ^ 2) • e = (k ⬝ᵥ k) • e := by
    rw [smul_neg, smul_smul, neg_inj] at h1
    rw [← h1]
    congr 1
    ring
  exact (smul_left_injective ℂ he h2).symm

/-- A transverse amplitude and a wave vector with `k·k = εμω²` give a wave with `b = k × e/ω`. -/
theorem isSignedWave_of_transverse {ε μ ω : ℝ} {k e : Fin 3 → ℂ} (hω : ω ≠ 0)
    (hk : k ⬝ᵥ k = ε * μ * ω ^ 2) (he : k ⬝ᵥ e = 0) :
    IsSignedWave ε μ k ω e ((ω : ℂ)⁻¹ • (k ⨯₃ e)) := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [map_smul, cross_cross_self, he, zero_smul, zero_sub, smul_neg, smul_smul, hk]
    congr 2
    field_simp
  · rw [dotProduct_smul, dot_self_cross, smul_zero]
  · rw [smul_inv_smul₀ hω']

/-- **Real wave vectors exist exactly for `εμ > 0`.** -/
theorem exists_real_wave_iff {ε μ ω : ℝ} (hε : ε ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) :
    (∃ (k : Fin 3 → ℝ) (e b : Fin 3 → ℂ), e ≠ 0 ∧ IsSignedWave ε μ (fun i => k i) ω e b)
      ↔ 0 < ε * μ := by
  constructor
  · rintro ⟨k, e, b, he, h⟩
    have hd := h.dispersion he
    have hk : k ⬝ᵥ k = ε * μ * ω ^ 2 := by
      apply ofReal_injective
      push_cast
      rw [← hd]
      simp [dotProduct]
    have h0 : 0 ≤ ε * μ * ω ^ 2 := hk ▸ Finset.sum_nonneg fun i _ => mul_self_nonneg (k i)
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left h0 (by positivity)) (mul_ne_zero hε hμ).symm
  · intro h
    have h2 : (√(ε * μ) : ℂ) ^ 2 = ε * μ := by
      rw [← ofReal_pow, Real.sq_sqrt h.le, ofReal_mul]
    refine ⟨![0, 0, √(ε * μ) * ω], ![1, 0, 0], _, ?_,
      isSignedWave_of_transverse (e := ![1, 0, 0]) hω ?_ ?_⟩
    · intro h0
      exact one_ne_zero (congrFun h0 0)
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      push_cast
      linear_combination (ω : ℂ) ^ 2 * h2
    · simp [dotProduct, Fin.sum_univ_three]

/-- The mean flux of energy `Re(E × H̄)/2` of a wave with the amplitudes `e`, `b`, with
`H = B/μ`. Its `z` component is `normalFlux`. -/
noncomputable def meanFlux (μ : ℝ) (e b : Fin 3 → ℂ) : Fin 3 → ℝ :=
  fun i => ((e ⨯₃ fun j => conj (b j / μ)) i).re / 2

theorem meanFlux_two (μ : ℝ) (e b : Fin 3 → ℂ) : meanFlux μ e b 2 = normalFlux μ e b := by
  simp [meanFlux, normalFlux, cross_apply]

/-- **The mean flux of energy** of a wave with a real wave vector is `|E|² k/(2μω)`. -/
theorem meanFlux_eq_smul {ε μ ω : ℝ} {k : Fin 3 → ℝ} {e b : Fin 3 → ℂ}
    (h : IsSignedWave ε μ (fun i => k i) ω e b) (hω : ω ≠ 0) :
    meanFlux μ e b = ((∑ i, normSq (e i)) / (2 * μ * ω)) • k := by
  set κ : Fin 3 → ℂ := fun i => (k i : ℂ) with hκ
  set ec : Fin 3 → ℂ := fun i => conj (e i) with hec
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hb : (fun j => conj (b j / μ)) = ((ω : ℂ)⁻¹ * (μ : ℂ)⁻¹) • (κ ⨯₃ ec) := by
    have hb : b = (ω : ℂ)⁻¹ • (κ ⨯₃ e) := by
      rw [h.cross_E, inv_smul_smul₀ hω']
    funext j
    rw [hb]
    fin_cases j <;> simp [hκ, hec, cross_apply, div_eq_mul_inv] <;> ring
  have ht : ec ⬝ᵥ κ = 0 := by
    have h0 := congrArg conj h.transverse_E
    rw [dotProduct_comm]
    simpa [dotProduct, hκ, hec, map_sum, map_mul, conj_ofReal] using h0
  have hee : e ⬝ᵥ ec = ((∑ i, normSq (e i) : ℝ) : ℂ) := by
    simp [dotProduct, hec, mul_conj]
  have hc : e ⨯₃ (κ ⨯₃ ec) = (e ⬝ᵥ ec) • κ - (e ⬝ᵥ κ) • ec := by
    funext i
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  have he : e ⬝ᵥ κ = 0 := by
    rw [dotProduct_comm]
    exact h.transverse_E
  funext i
  rw [meanFlux, hb, map_smul, hc, he, zero_smul, sub_zero, hee]
  simp only [Pi.smul_apply, smul_eq_mul, hκ, ← ofReal_inv, ← ofReal_mul, ofReal_re]
  field_simp

/-- **Veselago**: for `μ < 0` (and hence, for a wave with a real wave vector, `ε < 0`) the energy
runs opposite to the wave vector. -/
theorem meanFlux_opposite {ε μ ω : ℝ} {k : Fin 3 → ℝ} {e b : Fin 3 → ℂ}
    (h : IsSignedWave ε μ (fun i => k i) ω e b) (hμ : μ < 0) (hω : 0 < ω) (he : e ≠ 0) :
    ∃ c : ℝ, c < 0 ∧ meanFlux μ e b = c • k := by
  refine ⟨(∑ i, normSq (e i)) / (2 * μ * ω), div_neg_of_pos_of_neg ?_ ?_,
    meanFlux_eq_smul h hω.ne'⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    exact Finset.sum_pos' (fun j _ => normSq_nonneg _) ⟨i, Finset.mem_univ i, normSq_pos.2 hi⟩
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hμ) hω

end PhysicsMath.Optics.NegativeRefraction
