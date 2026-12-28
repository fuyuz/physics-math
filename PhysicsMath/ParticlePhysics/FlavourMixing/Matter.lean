module

public import PhysicsMath.ParticlePhysics.FlavourMixing.JarlskogDeterminant
public import PhysicsMath.ParticlePhysics.FlavourMixing.Oscillation

/-!
# Neutrinos in matter

In matter the electron neutrino has an additional potential energy `A = √2 G_F n_e`, and in the
basis of flavours the Hamiltonian is `H = U diag(E) Uᴴ + diag(a)` with `a = (A, 0, …)`. For matter
of constant density, `H = U' diag(E') U'ᴴ`, and the oscillation probability has the same form as in
vacuum with the mixing matrix `U'` and the energies `E'`. With two flavours the mixing angle in
matter is maximal at the resonance `A = Δ cos 2θ`, however small `θ` is, and neutrinos and
antineutrinos, which see the potential `-A`, oscillate differently. With three flavours the
product `J ΔE` is the same in matter and in vacuum.

## Physical assumptions
The postulates of quantum mechanics (`IsSchrodingerEvolution`, `IsBornDistribution`). The
Hamiltonian, with the potential in matter, is an input that describes the system; the potential is
not derived from the weak interaction. The density of the matter is constant.

## Main definitions
- `matterHamiltonian`, `matterSplitting`, `matterAngle`, `matterAmplitude`

## Main results
- `born_eq_probability_matter`: the oscillation probability in matter
- `probability_eq_of_hamiltonian`, `probability_add_potential`: it depends on the Hamiltonian only,
  and not on a potential that is the same for all flavours
- `probability_matter_two`: `P = (Δ sin 2θ / Δ_m)² sin² (Δ_m t / (2ħ))`
- `matterAmplitude_eq_one_iff`, `abs_le_matterSplitting`, `tendsto_matterAmplitude`: the resonance
- `matterAmplitude_neg_eq_iff`: neutrinos and antineutrinos differ in matter
- `jarlskog_mul_eq_of_matter`: `J_m ∏ ΔE_m = J ∏ ΔE` (Naumov; Harrison and Scott)

## Not covered
Densities that vary along the path: see `SolarNeutrinos.lean`.

## References
- L. Wolfenstein, *Neutrino oscillations in matter*, Phys. Rev. D 17, 2369 (1978)
- S. P. Mikheyev, A. Yu. Smirnov, *Resonant amplification of ν oscillations in matter and
  solar-neutrino spectroscopy*, Nuovo Cimento C 9, 17 (1986)
- V. A. Naumov, *Three-neutrino oscillations in matter, CP-violation and topological phases*,
  Int. J. Mod. Phys. D 1, 379 (1992)
- P. F. Harrison, W. G. Scott, *CP and T violation in neutrino oscillations and invariance of
  Jarlskog's determinant to matter effects*, Phys. Lett. B 476, 349 (2000)
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Foundations Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace PhysicsMath.ParticlePhysics.FlavourMixing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U U' U₁ U₂ : Matrix ι ι ℂ}

/-- The Hamiltonian `U diag(E) Uᴴ + diag(a)` in the basis of flavours, with the vacuum mixing
matrix `U`, the vacuum energies `E` and the potential energies `a` of the flavours in matter. -/
noncomputable def matterHamiltonian (U : Matrix ι ι ℂ) (E a : ι → ℝ) : Matrix ι ι ℂ :=
  U * diagonal (fun i => (E i : ℂ)) * Uᴴ + diagonal fun α => (a α : ℂ)

theorem isHermitian_matterHamiltonian (U : Matrix ι ι ℂ) (E a : ι → ℝ) :
    (matterHamiltonian U E a).IsHermitian := by
  have h : ∀ v : ι → ℝ, (diagonal fun i => (v i : ℂ)).IsHermitian := fun v =>
    isHermitian_diagonal_iff.2 fun i => conj_ofReal _
  exact (isHermitian_mul_mul_conjTranspose U (h E)).add (h a)

/-- In matter the Hamiltonian has again a mixing matrix and energies. -/
theorem exists_matterHamiltonian_eq (U : Matrix ι ι ℂ) (E a : ι → ℝ) :
    ∃ U' ∈ unitaryGroup ι ℂ, ∃ E' : ι → ℝ,
      matterHamiltonian U E a = U' * diagonal (fun i => (E' i : ℂ)) * U'ᴴ := by
  have h := isHermitian_matterHamiltonian U E a
  refine ⟨_, h.eigenvectorUnitary.2, h.eigenvalues, ?_⟩
  conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

/-! ### The probability depends on the Hamiltonian only -/

/-- The amplitude is an entry of the matrix `U diag(e^{-iφ}) Uᴴ`. -/
theorem amplitude_eq_apply (U : Matrix ι ι ℂ) (φ : ι → ℝ) (α β : ι) :
    amplitude U φ α β = (U * diagonal (fun i => exp (-(I * φ i))) * Uᴴ) β α := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, conjTranspose_apply, star_def]
  ring

/-- **The probability is determined by the Hamiltonian**, not by the way it is diagonalized. -/
theorem probability_eq_of_hamiltonian (h₁ : U₁ ∈ unitaryGroup ι ℂ) (h₂ : U₂ ∈ unitaryGroup ι ℂ)
    {E₁ E₂ : ι → ℝ}
    (h : U₁ * diagonal (fun i => (E₁ i : ℂ)) * U₁ᴴ
      = U₂ * diagonal (fun i => (E₂ i : ℂ)) * U₂ᴴ) (t ħ : ℝ) (α β : ι) :
    probability U₁ (fun i => E₁ i * t / ħ) α β = probability U₂ (fun i => E₂ i * t / ħ) α β := by
  have e := conj_diagonal_congr h₁ h₂ h fun z => exp (-(I * (z * t / ħ)))
  have hc : ∀ E : ι → ℝ, (fun i => exp (-(I * ((E i * t / ħ : ℝ) : ℂ))))
      = fun i => exp (-(I * ((E i : ℂ) * t / ħ))) := fun E => funext fun i => by
    rw [ofReal_div, ofReal_mul]
  rw [probability, probability, amplitude_eq_apply, amplitude_eq_apply, hc, hc, e]

/-- **A potential that is the same for all flavours changes no probability.** -/
theorem probability_add_potential (h₁ : U₁ ∈ unitaryGroup ι ℂ) (h₂ : U₂ ∈ unitaryGroup ι ℂ)
    {E₁ E₂ : ι → ℝ} {c : ℝ}
    (h : U₁ * diagonal (fun i => (E₁ i : ℂ)) * U₁ᴴ + (c : ℂ) • 1
      = U₂ * diagonal (fun i => (E₂ i : ℂ)) * U₂ᴴ) (t ħ : ℝ) (α β : ι) :
    probability U₂ (fun i => E₂ i * t / ħ) α β = probability U₁ (fun i => E₁ i * t / ħ) α β := by
  have hU : U₁ * U₁ᴴ = 1 := mem_unitaryGroup_iff.1 h₁
  have e : U₁ * diagonal (fun i => ((E₁ i + c : ℝ) : ℂ)) * U₁ᴴ
      = U₂ * diagonal (fun i => (E₂ i : ℂ)) * U₂ᴴ := by
    have hd : (diagonal fun i => ((E₁ i + c : ℝ) : ℂ))
        = diagonal (fun i => (E₁ i : ℂ)) + (c : ℂ) • 1 := by
      rw [smul_one_eq_diagonal, diagonal_add]
      exact congrArg diagonal (funext fun i => ofReal_add _ _)
    rw [← h, hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hU]
  rw [← probability_eq_of_hamiltonian h₁ h₂ e t ħ α β]
  have hamp : amplitude U₁ (fun i => (E₁ i + c) * t / ħ) α β
      = exp ((-(c * t / ħ) : ℝ) * I) * amplitude U₁ (fun i => E₁ i * t / ħ) α β := by
    rw [amplitude, amplitude, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : exp (-(I * (((E₁ i + c) * t / ħ : ℝ) : ℂ)))
        = exp ((-(c * t / ħ) : ℝ) * I) * exp (-(I * ((E₁ i * t / ħ : ℝ) : ℂ))) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    rw [he]
    ring
  rw [probability, probability, hamp, normSq_mul, normSq_eq_norm_sq, norm_exp_ofReal_mul_I,
    one_pow, one_mul]

/-! ### The Schrödinger equation -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

/-- **Neutrino oscillations in matter of constant density**: for a Hamiltonian with the matrix
`U' diag(E') U'ᴴ` between the flavour states `f α`, a neutrino produced with the flavour `α` is
detected with the flavour `β` with the probability given by `U'` and `E'`. -/
theorem born_eq_probability_matter {ħ : ℝ} {Ham : Observable H} {ψ : ℝ → H}
    {f : OrthonormalBasis ι ℂ H} {E' : ι → ℝ} (h : IsSchrodingerEvolution ħ Ham ψ)
    (hU : U' ∈ unitaryGroup ι ℂ)
    (hHam : ∀ α β, ⟪f α, (Ham : H →L[ℂ] H) (f β)⟫_ℂ
      = (U' * diagonal (fun i => (E' i : ℂ)) * U'ᴴ) α β)
    {α : ι} (h0 : ψ 0 = f α) {t : ℝ} {χ : State H} (hχ : χ.vec = ψ t) {p : ι → ℝ}
    (hp : IsBornDistribution (ProjectiveMeasurement.ofBasis f) χ p) (β : ι) :
    p β = probability U' (fun i => E' i * t / ħ) α β := by
  have hU' : U'ᴴ ∈ unitaryGroup ι ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  -- The states of definite energy in matter.
  set n := flavourBasis f hU' with hn
  have hnapp : ∀ i, n i = ∑ γ, U' γ i • f γ := fun i => by
    rw [hn, flavourBasis_apply, flavourState]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [conjTranspose_apply, star_def, conj_conj]
  have hflav : ∀ γ, flavourState n U' γ = f γ := fun γ => by
    simp only [flavourState, hnapp, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have hsum : ∀ κ, ∑ i, conj (U' γ i) * U' κ i = if κ = γ then 1 else 0 := fun κ => by
      rw [← sum_row_mul_conj hU κ γ]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [hsum, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hbasis : flavourBasis n hU = f := by
    apply DFunLike.ext
    intro γ
    rw [flavourBasis_apply, hflav]
  have hHf : ∀ κ, (Ham : H →L[ℂ] H) (f κ)
      = ∑ γ, (U' * diagonal (fun i => (E' i : ℂ)) * U'ᴴ) γ κ • f γ := fun κ => by
    conv_lhs => rw [← f.sum_repr' ((Ham : H →L[ℂ] H) (f κ))]
    simp only [hHam]
  have hE : ∀ i, (Ham : H →L[ℂ] H) (n i) = (E' i : ℂ) • n i := fun i => by
    have hUU : U'ᴴ * U' = 1 := mem_unitaryGroup_iff'.1 hU
    have hM : U' * diagonal (fun i => (E' i : ℂ)) * U'ᴴ * U'
        = U' * diagonal (fun i => (E' i : ℂ)) := by
      rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [hnapp, map_sum, Finset.smul_sum]
    simp only [map_smul, hHf, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have e := congrFun (congrFun hM γ) i
    rw [Matrix.mul_apply, mul_diagonal] at e
    rw [mul_comm (E' i : ℂ), ← e]
    exact Finset.sum_congr rfl fun κ _ => mul_comm _ _
  refine born_eq_probability (m := n) h hE hU (by rw [h0, hflav]) hχ ?_ β
  rwa [hbasis]

/-! ### Two flavours -/

/-- The splitting `Δ_m = √((Δ cos 2θ - A)² + (Δ sin 2θ)²)` of the energies of two flavours in
matter, for the vacuum splitting `Δ = (m₂² - m₁²)/(2p)`, the vacuum angle `θ` and the potential
`A`. -/
noncomputable def matterSplitting (Δ θ A : ℝ) : ℝ :=
  √((Δ * Real.cos (2 * θ) - A) ^ 2 + (Δ * Real.sin (2 * θ)) ^ 2)

/-- The mixing angle in matter. -/
noncomputable def matterAngle (Δ θ A : ℝ) : ℝ :=
  arg ((Δ * Real.cos (2 * θ) - A : ℝ) + (Δ * Real.sin (2 * θ) : ℝ) * I) / 2

/-- The amplitude `sin² 2θ_m` of the oscillations in matter. -/
noncomputable def matterAmplitude (Δ θ A : ℝ) : ℝ :=
  (Δ * Real.sin (2 * θ)) ^ 2
    / ((Δ * Real.cos (2 * θ) - A) ^ 2 + (Δ * Real.sin (2 * θ)) ^ 2)

private theorem norm_matter (Δ θ A : ℝ) :
    ‖((Δ * Real.cos (2 * θ) - A : ℝ) : ℂ) + (Δ * Real.sin (2 * θ) : ℝ) * I‖
      = matterSplitting Δ θ A := by
  rw [norm_add_mul_I, matterSplitting]

/-- **The mixing angle and the energies in matter** for two flavours. -/
theorem matterHamiltonian_two (Δ θ A : ℝ) :
    matterHamiltonian (rotation θ) ![0, Δ] ![A, 0]
      = rotation (matterAngle Δ θ A)
        * diagonal (fun i => ((![(A + Δ - matterSplitting Δ θ A) / 2,
            (A + Δ + matterSplitting Δ θ A) / 2] i : ℝ) : ℂ))
        * (rotation (matterAngle Δ θ A))ᴴ := by
  set z : ℂ := ((Δ * Real.cos (2 * θ) - A : ℝ) : ℂ) + (Δ * Real.sin (2 * θ) : ℝ) * I with hz
  set θm := matterAngle Δ θ A with hθm
  set W := matterSplitting Δ θ A with hW
  have h2 : 2 * θm = arg z := by
    rw [hθm, matterAngle, ← hz]
    ring
  have hcos : W * Real.cos (2 * θm) = Δ * Real.cos (2 * θ) - A := by
    rw [h2, hW, ← norm_matter, ← hz, norm_mul_cos_arg, hz]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  have hsin : W * Real.sin (2 * θm) = Δ * Real.sin (2 * θ) := by
    rw [h2, hW, ← norm_matter, ← hz, norm_mul_sin_arg, hz]
    simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
  have p := Real.sin_sq_add_cos_sq θm
  have p' := Real.sin_sq_add_cos_sq θ
  rw [Real.cos_two_mul] at hcos
  rw [Real.sin_two_mul] at hsin
  rw [Real.cos_two_mul] at hcos
  rw [Real.sin_two_mul] at hsin
  have h00 : (A + Δ - W) / 2 * Real.cos θm ^ 2 + (A + Δ + W) / 2 * Real.sin θm ^ 2
      = Δ * Real.sin θ ^ 2 + A := by
    linear_combination (-(1 : ℝ) / 2) * hcos + (A + Δ) / 2 * p + W / 2 * p - Δ * p'
  have h01 : ((A + Δ + W) / 2 - (A + Δ - W) / 2) * (Real.sin θm * Real.cos θm)
      = Δ * (Real.sin θ * Real.cos θ) := by
    linear_combination (1 : ℝ) / 2 * hsin
  have h11 : (A + Δ - W) / 2 * Real.sin θm ^ 2 + (A + Δ + W) / 2 * Real.cos θm ^ 2
      = Δ * Real.cos θ ^ 2 := by
    linear_combination (1 : ℝ) / 2 * hcos + (A + Δ) / 2 * p - W / 2 * p
  have c00 := congrArg ofReal h00
  have c01 := congrArg ofReal h01
  have c11 := congrArg ofReal h11
  simp only [ofReal_add, ofReal_mul, ofReal_pow] at c00 c01 c11
  rw [matterHamiltonian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotation, Matrix.add_apply, Matrix.mul_apply (M := _ * diagonal _), mul_diagonal,
      conjTranspose_apply, Fin.sum_univ_two, diagonal_apply, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one, star_def, map_neg, conj_ofReal,
      ofReal_zero, mul_zero, zero_mul, add_zero, zero_add, Fin.reduceEq, ite_true, ite_false]
  · linear_combination -c00
  · rw [ofReal_sub] at c01
    linear_combination -c01
  · rw [ofReal_sub] at c01
    linear_combination -c01
  · linear_combination -c11

/-- **Two-flavour oscillations in matter**: for every diagonalization of the Hamiltonian
`P(0 → 1) = (Δ sin 2θ / Δ_m)² sin² (Δ_m t / (2ħ))`. -/
theorem probability_matter_two {U' : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U' ∈ unitaryGroup (Fin 2) ℂ) {E' : Fin 2 → ℝ} {Δ θ A : ℝ}
    (h : matterHamiltonian (rotation θ) ![0, Δ] ![A, 0]
      = U' * diagonal (fun i => (E' i : ℂ)) * U'ᴴ) (t ħ : ℝ) :
    probability U' (fun i => E' i * t / ħ) 0 1
      = matterAmplitude Δ θ A * Real.sin (matterSplitting Δ θ A * t / (2 * ħ)) ^ 2 := by
  rw [probability_eq_of_hamiltonian hU (rotation_mem_unitaryGroup (matterAngle Δ θ A))
    (h.symm.trans (matterHamiltonian_two Δ θ A)) t ħ, probability_rotation]
  have hs : Real.sin (2 * matterAngle Δ θ A) ^ 2 = matterAmplitude Δ θ A := by
    have e : 2 * matterAngle Δ θ A
        = arg (((Δ * Real.cos (2 * θ) - A : ℝ) : ℂ) + (Δ * Real.sin (2 * θ) : ℝ) * I) := by
      rw [matterAngle]
      ring
    rw [e, sin_arg, div_pow, norm_matter, matterSplitting, Real.sq_sqrt (by positivity),
      matterAmplitude]
    simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
  rw [hs]
  congr 3
  simp only [cons_val_one, cons_val_zero, cons_val_fin_one]
  ring

/-! ### The resonance -/

variable {Δ θ A : ℝ}

/-- **The resonance** of Mikheyev, Smirnov and Wolfenstein: the amplitude is one exactly for
`A = Δ cos 2θ`, however small the vacuum angle is. -/
theorem matterAmplitude_eq_one_iff :
    matterAmplitude Δ θ A = 1 ↔ A = Δ * Real.cos (2 * θ) ∧ Δ * Real.sin (2 * θ) ≠ 0 := by
  rw [matterAmplitude]
  constructor
  · intro h
    have hd : (Δ * Real.cos (2 * θ) - A) ^ 2 + (Δ * Real.sin (2 * θ)) ^ 2 ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h
      exact zero_ne_one h
    rw [div_eq_one_iff_eq hd, right_eq_add, sq_eq_zero_iff, sub_eq_zero] at h
    refine ⟨h.symm, fun hs => hd ?_⟩
    rw [hs, h, sub_self, zero_pow two_ne_zero, add_zero]
  · rintro ⟨rfl, hs⟩
    rw [sub_self, zero_pow two_ne_zero, zero_add, div_self (pow_ne_zero 2 hs)]

/-- The splitting in matter is smallest at the resonance, where it is `|Δ sin 2θ|`. -/
theorem abs_le_matterSplitting (Δ θ A : ℝ) :
    |Δ * Real.sin (2 * θ)| ≤ matterSplitting Δ θ A ∧
      (matterSplitting Δ θ A = |Δ * Real.sin (2 * θ)| ↔ A = Δ * Real.cos (2 * θ)) := by
  refine ⟨Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)), ?_⟩
  rw [matterSplitting, Real.sqrt_eq_iff_eq_sq (by positivity) (abs_nonneg _), sq_abs,
    add_eq_right, sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- Far from the resonance, in dense matter, the oscillations are suppressed. -/
theorem tendsto_matterAmplitude (Δ θ : ℝ) :
    Tendsto (matterAmplitude Δ θ) atTop (𝓝 0) ∧ Tendsto (matterAmplitude Δ θ) atBot (𝓝 0) := by
  have h : Tendsto (fun A => (Δ * Real.cos (2 * θ) - A) ^ 2 + (Δ * Real.sin (2 * θ)) ^ 2)
      (cocompact ℝ) atTop := by
    refine tendsto_atTop_add_const_right _ _ ?_
    have h1 : Tendsto (fun A => ‖A - Δ * Real.cos (2 * θ)‖) (cocompact ℝ) atTop := by
      refine (tendsto_norm_cocompact_atTop.comp (Homeomorph.addRight
        (-(Δ * Real.cos (2 * θ)))).isClosedEmbedding.tendsto_cocompact).congr fun A => ?_
      rw [Function.comp_apply, Homeomorph.coe_addRight, sub_eq_add_neg]
    refine ((tendsto_pow_atTop two_ne_zero).comp h1).congr fun A => ?_
    rw [Function.comp_apply, Real.norm_eq_abs, sq_abs]
    ring
  have h' : Tendsto (matterAmplitude Δ θ) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  exact ⟨h'.mono_left atTop_le_cocompact, h'.mono_left atBot_le_cocompact⟩

/-- **Matter distinguishes neutrinos from antineutrinos**, which see the potential `-A`: their
amplitudes agree only without mixing, without matter, or for `Δ cos 2θ = 0`. No CP violation in
the mixing matrix is needed. -/
theorem matterAmplitude_neg_eq_iff :
    matterAmplitude Δ θ (-A) = matterAmplitude Δ θ A ↔
      Δ * Real.sin (2 * θ) = 0 ∨ A * (Δ * Real.cos (2 * θ)) = 0 := by
  rw [matterAmplitude, matterAmplitude]
  by_cases hs : Δ * Real.sin (2 * θ) = 0
  · simp only [hs, zero_pow two_ne_zero, zero_div, true_or]
  have hs2 : 0 < (Δ * Real.sin (2 * θ)) ^ 2 := lt_of_le_of_ne (sq_nonneg _)
    (pow_ne_zero 2 hs).symm
  have hd : ∀ B : ℝ, (Δ * Real.cos (2 * θ) - B) ^ 2 + (Δ * Real.sin (2 * θ)) ^ 2 ≠ 0 :=
    fun B => (add_pos_of_nonneg_of_pos (sq_nonneg _) hs2).ne'
  rw [div_eq_div_iff (hd _) (hd _), mul_right_inj' hs2.ne', or_iff_right hs]
  constructor
  · intro h
    linear_combination (-(1 : ℝ) / 4) * h
  · intro h
    linear_combination (-4 : ℝ) * h

/-- **At most one of neutrinos and antineutrinos has a resonance**, and which one it is gives the
sign of `Δ cos 2θ`. -/
theorem pos_of_matterAmplitude_eq_one (hA : 0 < A) :
    (matterAmplitude Δ θ A = 1 → 0 < Δ * Real.cos (2 * θ)) ∧
      (matterAmplitude Δ θ (-A) = 1 → Δ * Real.cos (2 * θ) < 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (matterAmplitude_eq_one_iff.1 h).1 ▸ hA
  · rw [← (matterAmplitude_eq_one_iff.1 h).1]
    exact neg_neg_of_pos hA

/-- The mixing matrix of two flavours is real: antineutrinos have the same one, with the potential
`-A`. -/
theorem antiMixing_rotation (θ : ℝ) : antiMixing (rotation θ) = rotation θ := by
  ext i j
  rw [antiMixing_apply]
  fin_cases i <;> fin_cases j <;> simp [rotation, -ofReal_cos, -ofReal_sin]

/-! ### Three flavours -/

variable {V V' : Matrix (Fin 3) (Fin 3) ℂ} {E E' a : Fin 3 → ℝ}

/-- **The invariant of three flavours in matter**: `J_m ∏ ΔE_m = J ∏ ΔE` for every potential that
is diagonal in the flavours (Naumov; Harrison and Scott). -/
theorem jarlskog_mul_eq_of_matter (hV : V ∈ unitaryGroup (Fin 3) ℂ)
    (hV' : V' ∈ unitaryGroup (Fin 3) ℂ)
    (h : matterHamiltonian V E a = V' * diagonal (fun i => (E' i : ℂ)) * V'ᴴ) :
    jarlskog V' 0 1 0 1 * ((E' 0 - E' 1) * (E' 1 - E' 2) * (E' 2 - E' 0))
      = jarlskog V 0 1 0 1 * ((E 0 - E 1) * (E 1 - E 2) * (E 2 - E 0)) := by
  have h' := im_mul_mul_eq_jarlskog hV' E'
  have h₀ := im_mul_mul_eq_jarlskog hV E
  simp only [← h] at h'
  rw [← h', ← h₀]
  have off : ∀ i j, i ≠ j → matterHamiltonian V E a i j
      = (V * diagonal (fun i => (E i : ℂ)) * Vᴴ) i j := fun i j hij => by
    rw [matterHamiltonian, Matrix.add_apply, diagonal_apply_ne _ hij, add_zero]
  rw [off 0 1 (by decide), off 1 2 (by decide), off 2 0 (by decide)]

/-- With different energies in matter, **CP violation in matter needs CP violation in vacuum**. -/
theorem jarlskog_eq_zero_of_matter (hV : V ∈ unitaryGroup (Fin 3) ℂ)
    (hV' : V' ∈ unitaryGroup (Fin 3) ℂ)
    (h : matterHamiltonian V E a = V' * diagonal (fun i => (E' i : ℂ)) * V'ᴴ)
    (hE : Function.Injective E') (hJ : jarlskog V 0 1 0 1 = 0) : jarlskog V' 0 1 0 1 = 0 := by
  have e := jarlskog_mul_eq_of_matter hV hV' h
  rw [hJ, zero_mul] at e
  have ne : ∀ i j : Fin 3, i ≠ j → E' i - E' j ≠ 0 := fun i j hij =>
    sub_ne_zero.2 (hE.ne hij)
  exact (mul_eq_zero.1 e).resolve_right (mul_ne_zero (mul_ne_zero (ne 0 1 (by decide))
    (ne 1 2 (by decide))) (ne 2 0 (by decide)))

/-- Matter does not remove CP violation: with `J ≠ 0` and different energies in vacuum, `J_m ≠ 0`
and the energies in matter are different. -/
theorem jarlskog_ne_zero_of_matter (hV : V ∈ unitaryGroup (Fin 3) ℂ)
    (hV' : V' ∈ unitaryGroup (Fin 3) ℂ)
    (h : matterHamiltonian V E a = V' * diagonal (fun i => (E' i : ℂ)) * V'ᴴ)
    (hE : Function.Injective E) (hJ : jarlskog V 0 1 0 1 ≠ 0) :
    jarlskog V' 0 1 0 1 ≠ 0 ∧ Function.Injective E' := by
  have e := jarlskog_mul_eq_of_matter hV hV' h
  have ne : ∀ i j : Fin 3, i ≠ j → E i - E j ≠ 0 := fun i j hij =>
    sub_ne_zero.2 (hE.ne hij)
  have h0 := e.trans_ne (mul_ne_zero hJ (mul_ne_zero (mul_ne_zero (ne 0 1 (by decide))
    (ne 1 2 (by decide))) (ne 2 0 (by decide))))
  refine ⟨left_ne_zero_of_mul h0, ?_⟩
  have h1 := right_ne_zero_of_mul h0
  have h01 : E' 0 ≠ E' 1 := sub_ne_zero.1 (left_ne_zero_of_mul (left_ne_zero_of_mul h1))
  have h12 : E' 1 ≠ E' 2 := sub_ne_zero.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h1))
  have h20 : E' 2 ≠ E' 0 := sub_ne_zero.1 (right_ne_zero_of_mul h1)
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd hij h01
    | exact absurd hij.symm h01
    | exact absurd hij h12
    | exact absurd hij.symm h12
    | exact absurd hij h20
    | exact absurd hij.symm h20

end PhysicsMath.ParticlePhysics.FlavourMixing
