module

public import Mathlib.Analysis.Distribution.TestFunction
public import PhysicsMath.Mathematics.L2Laplacian
public import PhysicsMath.QuantumFieldTheory.FockSpace.Field

/-!
# The single-particle states of the free scalar field

A free scalar field of mass `m > 0` in `d` space dimensions, with `ħ = c = 1`. The space of
single-particle states is `L²(ℝ^d, dξ)`, where `ξ` is the momentum divided by `2π`, the
variable of Mathlib's Fourier transform `ĝ(ξ) = ∫ e^{-2πi ξ·x} g(x) dx`. A particle with the
wave vector `ξ` has the energy `ω(ξ) = √(m² + 4π²|ξ|²)`.

A real test function `g` (smooth with compact support) and a time `t` give the single-particle
state `K_t g = e^{iωt} ĝ / √(2ω)`. The field at the time `t`, smeared with `g`, is
`φ(t, g) = Φ(K_t g)`, the field operator of Fock space, and `e^{iφ(t, g)} = W(i K_t g)`.

## Physical assumptions
- The single-particle space `L²(ℝ^d)`, the dispersion relation `ω(ξ) = √(m² + 4π²|ξ|²)` of a
  relativistic particle and the form of the field `Φ(e^{iωt} ĝ / √(2ω))` are the definition of
  the free field. They are not derived from a Lagrangian by a quantization rule; that the field
  obeys the Klein–Gordon equation and the canonical commutation relations is proved
  (`Dynamics.lean`, `Locality.lean`).

## Main definitions
- `freq m ξ`: the energy `ω(ξ)`
- `TestFunction d`: real test functions on space
- `oneParticle hm t g`: the state `K_t g`
- `field hm t g`: the observable `φ(t, g)`

## Main results
- `two_im_inner_oneParticle`: `2 Im⟪K_t g, K_s h⟫ = ∫ sin(ω (s - t)) / ω · conj ĝ ĥ dξ`
- `fieldGroup_oneParticle`: `e^{iφ(t, g)} = W(i K_t g)`

## Not covered
Interacting fields (in four spacetime dimensions no example of an interacting quantum field
theory is known); massless fields; fermions (see `DiracField/`)
and gauge fields; Wightman's axioms for the
unbounded fields as operator-valued distributions.

## References
- V. Fock, *Konfigurationsraum und zweite Quantelung*, Z. Phys. **75**, 622 (1932)
- W. Gordon, *Der Comptoneffekt nach der Schrödingerschen Theorie*, Z. Phys. **40**, 117 (1926)
- P. Jordan, W. Pauli, *Zur Quantenelektrodynamik ladungsfreier Felder*, Z. Phys. **47**, 151
  (1928)
-/

@[expose] public noncomputable section

open MeasureTheory SchwartzMap FourierTransform TopologicalSpace PhysicsMath.Mathematics
open PhysicsMath.QuantumFieldTheory.FockSpace PhysicsMath.QuantumMechanics.Unbounded
open scoped InnerProductSpace ComplexConjugate Real ContDiff Distributions ENNReal

namespace PhysicsMath.QuantumFieldTheory.FreeField

variable {d : ℕ} {m : ℝ}

/-- Space: `ℝ^d` with the Euclidean inner product. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Real test functions: smooth functions on space with compact support. -/
abbrev TestFunction (d : ℕ) := 𝓓((⊤ : Opens (Space d)), ℝ)

/-- The space of single-particle states, `L²(ℝ^d, dξ)`. -/
abbrev OneParticle (d : ℕ) := L²(Space d)

/-- The energy `ω(ξ) = √(m² + 4π²|ξ|²)` of a particle of mass `m` with wave vector `ξ`. -/
noncomputable def freq (m : ℝ) (ξ : Space d) : ℝ := √(m ^ 2 + (2 * π * ‖ξ‖) ^ 2)

theorem freq_sq (m : ℝ) (ξ : Space d) : freq m ξ ^ 2 = m ^ 2 + (2 * π * ‖ξ‖) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The energy of a particle is at least its mass. -/
theorem le_freq (m : ℝ) (ξ : Space d) : m ≤ freq m ξ :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem freq_pos (hm : 0 < m) (ξ : Space d) : 0 < freq m ξ := hm.trans_le (le_freq m ξ)

@[simp]
theorem freq_neg (m : ℝ) (ξ : Space d) : freq m (-ξ) = freq m ξ := by
  rw [freq, freq, norm_neg]

theorem continuous_freq (m : ℝ) : Continuous (freq (d := d) m) := by
  unfold freq
  fun_prop

theorem freq_le (m : ℝ) (ξ : Space d) : freq m ξ ≤ |m| + 2 * π * ‖ξ‖ := by
  have h : 0 ≤ 2 * π * ‖ξ‖ := mul_nonneg Real.two_pi_pos.le (norm_nonneg _)
  refine (Real.sqrt_le_left (add_nonneg (abs_nonneg m) h)).2 ?_
  rw [add_sq, sq_abs]
  exact add_le_add_left (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg two_pos.le (abs_nonneg m)) h)) _

/-! ### Test functions -/

/-- A real test function as a complex Schwartz function. -/
noncomputable def toSchwartz (g : TestFunction d) : 𝓢(Space d, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => (g x : ℂ))
    (g.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp g.contDiff)

@[simp]
theorem toSchwartz_apply (g : TestFunction d) (x : Space d) : toSchwartz g x = g x := rfl

/-- The Fourier transform `ĝ` of a test function. -/
noncomputable def testFourier (g : TestFunction d) : 𝓢(Space d, ℂ) := 𝓕 (toSchwartz g)

theorem testFourier_apply (g : TestFunction d) (ξ : Space d) :
    testFourier g ξ = ∫ x, (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) * (g x : ℂ) := by
  rw [testFourier, fourier_coe, Real.fourier_eq]
  simp only [Circle.smul_def, toSchwartz_apply, smul_eq_mul]

/-- `ĝ(-ξ) = conj ĝ(ξ)`, because `g` is real. -/
theorem testFourier_neg (g : TestFunction d) (ξ : Space d) :
    testFourier g (-ξ) = conj (testFourier g ξ) := by
  rw [testFourier_apply, testFourier_apply, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [inner_neg_right, neg_neg, map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]

/-! ### The single-particle states -/

/-- The wave function `e^{iωt} (iω)ⁿ ĝ / √(2ω)` of the `n`-th time derivative of `K_t g`. -/
noncomputable def amplitude (m : ℝ) (n : ℕ) (t : ℝ) (g : TestFunction d) (ξ : Space d) : ℂ :=
  Complex.exp (((freq m ξ * t : ℝ) : ℂ) * Complex.I) * ((freq m ξ : ℂ) * Complex.I) ^ n
    * testFourier g ξ / (√(2 * freq m ξ) : ℂ)

theorem norm_amplitude (hm : 0 < m) (n : ℕ) (t : ℝ) (g : TestFunction d) (ξ : Space d) :
    ‖amplitude m n t g ξ‖ = freq m ξ ^ n * ‖testFourier g ξ‖ / √(2 * freq m ξ) := by
  rw [amplitude, norm_div, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (freq_pos hm ξ).le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem continuous_amplitude (hm : 0 < m) (n : ℕ) (t : ℝ) (g : TestFunction d) :
    Continuous (amplitude m n t g) := by
  have h := continuous_freq (d := d) m
  refine Continuous.div (by fun_prop) (by fun_prop) fun ξ => ?_
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos two_pos (freq_pos hm ξ))).ne'

/-- `ωⁿ ĝ` is square integrable. -/
theorem memLp_freq_pow_mul (m : ℝ) (n : ℕ) (g : TestFunction d) :
    MemLp (fun ξ : Space d => freq m ξ ^ n * ‖testFourier g ξ‖) 2 := by
  have h0 := (testFourier g).memLp 2 two_ne_zero (volume : Measure (Space d))
  have h1 := (testFourier g).integrable_pow_mul (volume : Measure (Space d)) 0
  have hk : ∀ k : ℕ, MemLp (fun ξ : Space d => ‖ξ‖ ^ k * ‖testFourier g ξ‖) 2 := by
    intro k
    have hs : (fun x : Space d => ((‖x‖ ^ 2) ^ k : ℝ)).HasTemperateGrowth := by fun_prop
    refine MemLp.of_le_mul (c := 1)
      (g := fun ξ => (‖ξ‖ ^ 2) ^ k * ‖testFourier g ξ‖ + ‖testFourier g ξ‖)
      ?_ ((continuous_norm.pow k).mul (testFourier g).continuous.norm).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    · refine MemLp.add ?_ h0.norm
      refine ((smulLeftCLM ℂ (fun x : Space d => (‖x‖ ^ 2) ^ k)
        (testFourier g)).memLp 2 two_ne_zero volume).norm.ae_eq (ae_of_all _ fun ξ => ?_)
      rw [smulLeftCLM_apply_apply hs, norm_smul, Real.norm_of_nonneg (by positivity)]
    · rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have h2 : ‖ξ‖ ^ k ≤ (‖ξ‖ ^ 2) ^ k + 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        nlinarith [sq_nonneg (‖ξ‖ ^ k - 1), pow_nonneg (norm_nonneg ξ) k]
      exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (by ring)
  have hsum : MemLp (fun ξ : Space d => ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (2 * π) ^ k * |m| ^ (n - k) * (‖ξ‖ ^ k * ‖testFourier g ξ‖)) 2 :=
    memLp_finsetSum _ fun k _ => (hk k).const_mul _
  refine hsum.mono (((continuous_freq m).pow n).mul
    (testFourier g).continuous.norm).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  have h3 : freq m ξ ^ n * ‖testFourier g ξ‖ ≤ (2 * π * ‖ξ‖ + |m|) ^ n * ‖testFourier g ξ‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((freq_le m ξ).trans_eq (add_comm _ _)) n) (norm_nonneg _)
  have h4 : (2 * π * ‖ξ‖ + |m|) ^ n * ‖testFourier g ξ‖ = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (2 * π) ^ k * |m| ^ (n - k) * (‖ξ‖ ^ k * ‖testFourier g ξ‖) := by
    rw [add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
  have h5 : (0 : ℝ) ≤ freq m ξ ^ n * ‖testFourier g ξ‖ :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (norm_nonneg _)
  rw [Real.norm_of_nonneg h5, Real.norm_of_nonneg (h5.trans (h3.trans_eq h4))]
  exact h3.trans_eq h4

theorem memLp_amplitude (hm : 0 < m) (n : ℕ) (t : ℝ) (g : TestFunction d) :
    MemLp (amplitude m n t g) 2 := by
  refine MemLp.of_le_mul (c := (√(2 * m))⁻¹) (memLp_freq_pow_mul m n g)
    (continuous_amplitude hm n t g).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  have h0 : 0 ≤ freq m ξ ^ n * ‖testFourier g ξ‖ :=
    mul_nonneg (pow_nonneg (freq_pos hm ξ).le _) (norm_nonneg _)
  rw [norm_amplitude hm, Real.norm_of_nonneg h0, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left h0
    (Real.sqrt_pos.2 (mul_pos two_pos hm))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_freq m ξ) two_pos.le))

/-- The `n`-th time derivative of `K_t g`, as a single-particle state. -/
noncomputable def oneParticleDeriv (hm : 0 < m) (n : ℕ) (t : ℝ) (g : TestFunction d) :
    OneParticle d :=
  (memLp_amplitude hm n t g).toLp

/-- The single-particle state `K_t g = e^{iωt} ĝ / √(2ω)`. -/
noncomputable def oneParticle (hm : 0 < m) (t : ℝ) (g : TestFunction d) : OneParticle d :=
  oneParticleDeriv hm 0 t g

theorem oneParticleDeriv_ae (hm : 0 < m) (n : ℕ) (t : ℝ) (g : TestFunction d) :
    oneParticleDeriv hm n t g =ᵐ[volume] amplitude m n t g :=
  MemLp.coeFn_toLp _

theorem oneParticle_ae (hm : 0 < m) (t : ℝ) (g : TestFunction d) :
    oneParticle hm t g =ᵐ[volume] amplitude m 0 t g :=
  oneParticleDeriv_ae hm 0 t g

/-- The **field** `φ(t, g)` at the time `t`, smeared with the test function `g`. -/
noncomputable def field (hm : 0 < m) (t : ℝ) (g : TestFunction d) :
    UnboundedObservable (Fock (OneParticle d)) :=
  fieldObservable (oneParticle hm t g)

/-- `e^{iφ(t, g)} = W(i K_t g)`: the Weyl operator is the unitary group of the field at the
parameter `-1`. -/
theorem fieldGroup_oneParticle (hm : 0 < m) (t : ℝ) (g : TestFunction d) :
    (fieldGroup (oneParticle hm t g)).U (-1) = weyl (Complex.I • oneParticle hm t g) := by
  simp [fieldGroup]

/-! ### The commutator function -/

/-- The product `conj ĝ(ξ) ĥ(ξ)`. -/
noncomputable def pairing (g h : TestFunction d) (ξ : Space d) : ℂ :=
  conj (testFourier g ξ) * testFourier h ξ

theorem integrable_pairing (g h : TestFunction d) : Integrable (pairing g h) := by
  refine (testFourier h).integrable.bdd_mul (c := ‖(testFourier g).toBoundedContinuousFunction‖)
    (Complex.continuous_conj.comp (testFourier g).continuous).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  rw [RCLike.norm_conj]
  exact (testFourier g).toBoundedContinuousFunction.norm_coe_le_norm ξ

/-- Multiplied by an even real function, `conj ĝ ĥ` has a real integral. -/
theorem conj_integral_even_mul_pairing (g h : TestFunction d) {F : Space d → ℝ}
    (hF : ∀ ξ, F (-ξ) = F ξ) :
    conj (∫ ξ, (F ξ : ℂ) * pairing g h ξ) = ∫ ξ, (F ξ : ℂ) * pairing g h ξ := by
  rw [← integral_conj, ← integral_neg_eq_self (fun ξ => (F ξ : ℂ) * pairing g h ξ)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp [pairing, testFourier_neg, hF]

theorem integrable_div_freq_mul_pairing (hm : 0 < m) (g h : TestFunction d) {F : Space d → ℝ}
    (hF : Continuous F) (hb : ∀ ξ, |F ξ| ≤ 1) :
    Integrable fun ξ => ((F ξ / freq m ξ : ℝ) : ℂ) * pairing g h ξ := by
  refine (integrable_pairing g h).bdd_mul (c := m⁻¹) (Complex.continuous_ofReal.comp
    (hF.div (continuous_freq m) fun ξ => (freq_pos hm ξ).ne')).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (freq_pos hm ξ), inv_eq_one_div]
  exact div_le_div₀ zero_le_one (hb ξ) hm (le_freq m ξ)

/-- **The commutator function**:
`2 Im⟪K_t g, K_s h⟫ = ∫ sin(ω (s - t)) / ω · conj ĝ ĥ dξ`. -/
theorem two_im_inner_oneParticle (hm : 0 < m) (t s : ℝ) (g h : TestFunction d) :
    ((2 * (⟪oneParticle hm t g, oneParticle hm s h⟫_ℂ).im : ℝ) : ℂ)
      = ∫ ξ, ((Real.sin (freq m ξ * (s - t)) / freq m ξ : ℝ) : ℂ) * pairing g h ξ := by
  have hc := continuous_freq (d := d) m
  set C := ∫ ξ, ((Real.cos (freq m ξ * (s - t)) / freq m ξ : ℝ) : ℂ) * pairing g h ξ with hC
  set S := ∫ ξ, ((Real.sin (freq m ξ * (s - t)) / freq m ξ : ℝ) : ℂ) * pairing g h ξ with hS
  have hCr : conj C = C :=
    conj_integral_even_mul_pairing g h fun ξ => by rw [freq_neg]
  have hSr : conj S = S :=
    conj_integral_even_mul_pairing g h fun ξ => by rw [freq_neg]
  have hinner : ⟪oneParticle hm t g, oneParticle hm s h⟫_ℂ = (C + S * Complex.I) / 2 := by
    rw [hC, hS, ← integral_mul_const, ← integral_add
      (integrable_div_freq_mul_pairing hm g h (by fun_prop) fun ξ => Real.abs_cos_le_one _)
      ((integrable_div_freq_mul_pairing hm g h (by fun_prop)
        fun ξ => Real.abs_sin_le_one _).mul_const _), ← integral_div, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [oneParticle_ae hm t g, oneParticle_ae hm s h] with ξ h1 h2
    have hr : ((√(2 * freq m ξ) : ℂ)) ^ 2 = 2 * (freq m ξ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg two_pos.le (freq_pos hm ξ).le),
        Complex.ofReal_mul, Complex.ofReal_ofNat]
    have he : conj (Complex.exp (((freq m ξ * t : ℝ) : ℂ) * Complex.I))
        * Complex.exp (((freq m ξ * s : ℝ) : ℂ) * Complex.I)
        = (Real.cos (freq m ξ * (s - t)) : ℂ)
          + (Real.sin (freq m ξ * (s - t)) : ℂ) * Complex.I := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
        Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
      congr 1
      push_cast
      ring
    have key : ⟪oneParticle hm t g ξ, oneParticle hm s h ξ⟫_ℂ
        = (conj (Complex.exp (((freq m ξ * t : ℝ) : ℂ) * Complex.I))
            * Complex.exp (((freq m ξ * s : ℝ) : ℂ) * Complex.I))
          * pairing g h ξ / ((√(2 * freq m ξ) : ℂ)) ^ 2 := by
      rw [h1, h2, RCLike.inner_apply, amplitude, amplitude, pairing]
      simp only [pow_zero, mul_one, map_div₀, map_mul, Complex.conj_ofReal]
      ring
    rw [key, he, hr, Complex.ofReal_div, Complex.ofReal_div]
    ring
  rw [hinner]
  have hCi : C.im = 0 := Complex.conj_eq_iff_im.1 hCr
  have hSi : S.im = 0 := Complex.conj_eq_iff_im.1 hSr
  refine Complex.ext ?_ (by rw [Complex.ofReal_im, hSi])
  rw [Complex.ofReal_re, Complex.div_ofNat_im, Complex.add_im, Complex.mul_I_im, hCi]
  ring

end PhysicsMath.QuantumFieldTheory.FreeField
