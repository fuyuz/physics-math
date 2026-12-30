module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.CondensedMatter.ElectronPhonon.Modes
public import PhysicsMath.Mathematics.CosineFrullani
public import PhysicsMath.Mathematics.DiagonalPhase
public import PhysicsMath.Mathematics.PhaseMultiplication
public import PhysicsMath.Mathematics.Stone
public import PhysicsMath.QuantumFieldTheory.FockSpace.Field
public import PhysicsMath.QuantumFieldTheory.FockSpace.Weyl

/-!
# Loss of coherence of a two-level system

A two-level system whose levels do not change, coupled to vibrations (`ħ = 1`):

`H = ∑ ω_j a†_j a_j + σ_z ∑ (g_j a†_j + ḡ_j a_j)`.

In each of the two levels the vibrations evolve with `H_± = ∑ ω a†a ± ∑ (g a† + ḡ a)`, a shifted
oscillator. With `h_j = g_j/ω_j` the evolution with `H_± + ∑ |g_j|²/ω_j` is
`V_±(t) = W(∓h) Γ(U_t) W(±h)`. The coherence of the two-level system is multiplied by
`⟨V_-(t)Ω, V_+(t)Ω⟩` if the vibrations start in the vacuum, and

`⟨V_-(t)Ω, V_+(t)Ω⟩ = e^{-2‖(U_t - 1) h‖²} = exp(-4 ∑ |h_j|² (1 - cos ω_j t))`.

For a continuum of modes of Ohm's type, `|h(ω)|² = (η/ω) e^{-ω/ω_c}`, the function `h` is not
square integrable but `(U_t - 1) h` is, and the coherence decays like a power of the time,
`(1 + ω_c² t²)^{-2η}`. For square integrable `h` it does not decay to zero: it tends to
`e^{-4‖h‖²}`.

## Physical input
The Hamiltonian above (no transitions between the two levels, a linear coupling) is an input that
describes the system; no new postulate. For `h` that is not square integrable the evolutions are
taken to be `W(±(U_t - 1) h) Γ(U_t)`; where `h` is square integrable these differ from `V_±` by
phases that do not change the coherence (`dressedEquiv_eq_kicked`,
`inner_dressed_neg_vacuum_dressed_vacuum`). The initial state of the vibrations is the vacuum
(temperature zero).

## Main definitions
- `dressedEquiv U h`, `dressedGroup G h`: `W(-h) Γ(U) W(h)`
- `kickedEvolution U d`: `W(d) Γ(U)`
- `modeGroup ω`, `coupledHamiltonianExp ω g ψ`: finitely many modes and `H` on exponential vectors
- `bathPhase t`, `ohmicAmplitude η ω_c`, `ohmicShift`

## Main results
- `hasDerivAt_inner_expVec_dressedGroup`: **`V_+` is the evolution with `H_+ + ∑ |g|²/ω`**
- `inner_dressed_neg_vacuum_dressed_vacuum`: **the coherence is `e^{-2‖(U - 1)h‖²}`**
- `coherence_modes`
- `coherence_ohmic`: **the coherence decays like a power, `(1 + ω_c² t²)^{-2η}`**
- `not_memLp_ohmicAmplitude`
- `tendsto_coherence_of_memLp`: for square integrable `h` the limit is `e^{-4‖h‖²}`

## Not covered
Positive temperature, transitions between the levels (the spin-boson model), self-adjointness of
`H` for infinitely many modes.

## References
- G. M. Palma, K.-A. Suominen, A. K. Ekert, *Quantum computers and dissipation*,
  Proc. R. Soc. Lond. A 452, 567 (1996)
-/

@[expose] public section

open MeasureTheory Filter Set Real PhysicsMath.Mathematics
  PhysicsMath.QuantumFieldTheory.FockSpace PhysicsMath.CondensedMatter.ElectronPhonon
open scoped InnerProductSpace ComplexConjugate Topology ENNReal

namespace PhysicsMath.QuantumMechanics.OpenSystems

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-! ### The evolutions in the two levels -/

/-- `W(-h) Γ(U) W(h)`. -/
noncomputable def dressedEquiv (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (h : 𝓗) : Fock 𝓗 ≃ₗᵢ[ℂ] Fock 𝓗 :=
  ((weyl h).trans (secondQuant U)).trans (weyl (-h))

theorem dressedEquiv_apply (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (h : 𝓗) (ψ : Fock 𝓗) :
    dressedEquiv U h ψ = weyl (-h) (secondQuant U (weyl h ψ)) := by
  simp only [dressedEquiv, LinearIsometryEquiv.trans_apply]

/-- The **evolution in one of the two levels**, `V(t) = W(-h) Γ(U_t) W(h)`, a unitary group. -/
noncomputable def dressedGroup (G : UnitaryGroup 𝓗) (h : 𝓗) : UnitaryGroup (Fock 𝓗) where
  U t := dressedEquiv (G.U t) h
  add_apply s t ψ := by
    have e : G.U (s + t) = G.U s * G.U t :=
      LinearIsometryEquiv.ext fun f => by rw [G.add_apply, LinearIsometryEquiv.coe_mul,
        Function.comp_apply]
    have hw : ∀ χ : Fock 𝓗, weyl h (weyl (-h) χ) = χ := weyl_apply_weyl_neg h
    simp only [dressedEquiv_apply, hw, e, map_mul, LinearIsometryEquiv.coe_mul,
      Function.comp_apply]
  continuous_apply ψ := by
    simp only [dressedEquiv_apply]
    exact (weyl (-h)).continuous.comp (continuous_secondQuant G.continuous_apply _)

/-- `W(d) Γ(U)`: the free evolution followed by a displacement. -/
noncomputable def kickedEvolution (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (d : 𝓗) : Fock 𝓗 ≃ₗᵢ[ℂ] Fock 𝓗 :=
  (secondQuant U).trans (weyl d)

theorem kickedEvolution_apply (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (d : 𝓗) (ψ : Fock 𝓗) :
    kickedEvolution U d ψ = weyl d (secondQuant U ψ) := by
  simp only [kickedEvolution, LinearIsometryEquiv.trans_apply]

/-- `W(-h) Γ(U) W(h)` differs from `W((U - 1)h) Γ(U)` by a phase. -/
theorem dressedEquiv_eq_kicked (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (h : 𝓗) (ψ : Fock 𝓗) :
    dressedEquiv U h ψ
      = Complex.exp (-((⟪-h, U h⟫_ℂ).im * Complex.I)) • kickedEvolution U (U h - h) ψ := by
  rw [dressedEquiv_apply, secondQuant_weyl, weyl_weyl, kickedEvolution_apply, neg_add_eq_sub]

/-- `⟨W(-d)Ω, W(d)Ω⟩ = e^{-2‖d‖²}`. -/
theorem inner_kicked_neg_vacuum_kicked_vacuum (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (d : 𝓗) :
    ⟪kickedEvolution U (-d) (vacuum 𝓗), kickedEvolution U d (vacuum 𝓗)⟫_ℂ
      = (rexp (-(2 * ‖d‖ ^ 2)) : ℂ) := by
  have h : ∀ f : 𝓗, weyl f (vacuum 𝓗) = Complex.exp (-((‖f‖ : ℂ) ^ 2 / 2)) • expVec f := by
    intro f
    rw [vacuum, weyl_expVec, weylFactor, inner_zero_right, sub_zero, add_zero]
  have hc : conj (-((‖d‖ : ℂ) ^ 2 / 2)) = -((‖d‖ : ℂ) ^ 2 / 2) := by
    rw [map_neg, map_div₀, map_pow, Complex.conj_ofReal, map_ofNat]
  have hn : ⟪-d, d⟫_ℂ = -(‖d‖ : ℂ) ^ 2 := by
    rw [inner_neg_left, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [kickedEvolution_apply, kickedEvolution_apply, secondQuant_vacuum, h, h, norm_neg,
    inner_smul_left, inner_smul_right, inner_expVec, ← Complex.exp_conj, ← Complex.exp_add,
    ← Complex.exp_add, hc, hn, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- **The coherence**: `⟨V_-Ω, V_+Ω⟩ = e^{-2‖(U - 1)h‖²}`. -/
theorem inner_dressed_neg_vacuum_dressed_vacuum (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (h : 𝓗) :
    ⟪dressedEquiv U (-h) (vacuum 𝓗), dressedEquiv U h (vacuum 𝓗)⟫_ℂ
      = (rexp (-(2 * ‖U h - h‖ ^ 2)) : ℂ) := by
  have e1 : U (-h) - -h = -(U h - h) := by
    rw [map_neg]
    abel
  have e2 : ⟪- -h, U (-h)⟫_ℂ = ⟪-h, U h⟫_ℂ := by
    rw [neg_neg, map_neg, inner_neg_right, inner_neg_left]
  have hn : ‖Complex.exp (-((⟪-h, U h⟫_ℂ).im * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  rw [dressedEquiv_eq_kicked, dressedEquiv_eq_kicked, e1, e2, inner_smul_left, inner_smul_right,
    inner_kicked_neg_vacuum_kicked_vacuum, ← mul_assoc, RCLike.conj_mul, hn, RCLike.ofReal_one,
    one_pow, one_mul]

/-- `⟨e(φ), W(-h) Γ(U) W(h) e(ψ)⟩ = exp(⟨φ, ψ⟩ + ⟨φ + h, (U - 1)(ψ + h)⟩)`. -/
theorem inner_expVec_dressedEquiv (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (h φ ψ : 𝓗) :
    ⟪expVec φ, dressedEquiv U h (expVec ψ)⟫_ℂ
      = Complex.exp (⟪φ, ψ⟫_ℂ + ⟪φ + h, U (ψ + h) - (ψ + h)⟫_ℂ) := by
  have hc : ⟪h, h⟫_ℂ = (‖h‖ : ℂ) ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [dressedEquiv_apply, weyl_expVec, map_smul, secondQuant_expVec, map_smul, weyl_expVec,
    inner_smul_right, inner_smul_right, inner_expVec, weylFactor, weylFactor, norm_neg,
    ← Complex.exp_add, ← Complex.exp_add, add_comm ψ h]
  congr 1
  simp only [inner_add_left, inner_add_right, inner_sub_right, inner_neg_left, inner_neg_right, hc]
  ring

/-! ### Finitely many modes -/

variable {κ : Type*} [Fintype κ]

/-- The single-particle evolution `f_j ↦ e^{-i ω_j t} f_j` of finitely many modes. -/
noncomputable def modeGroup (ω : κ → ℝ) : UnitaryGroup (EuclideanSpace ℂ κ) where
  U t := diagonalPhase fun j => -(ω j * t)
  add_apply s t f := by
    rw [← diagonalPhase_add]
    congr 2
    funext j
    rw [Pi.add_apply]
    ring
  continuous_apply f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fun_prop

/-- `H = ∑ ω_j a†_j a_j + ∑ (g_j a†_j + ḡ_j a_j)` on an exponential vector:
`a†(ωψ + g) e(ψ) + a(g) e(ψ)`. -/
noncomputable def coupledHamiltonianExp (ω : κ → ℝ) (g ψ : EuclideanSpace ℂ κ) :
    Fock (EuclideanSpace ℂ κ) :=
  creationExp (WithLp.toLp 2 (fun j => (ω j : ℂ) * ψ j) + g) ψ + annihilationExp g ψ

/-- **`V_+` is the evolution with `H + ∑ |g_j|²/ω_j`** (and `V_-`, with `-g`, that of the other
level): the derivative between exponential vectors. -/
theorem hasDerivAt_inner_expVec_dressedGroup {ω : κ → ℝ} (hω : ∀ j, ω j ≠ 0)
    (g φ ψ : EuclideanSpace ℂ κ) :
    HasDerivAt (fun t => ⟪expVec φ,
        (dressedGroup (modeGroup ω) (WithLp.toLp 2 fun j => g j / ω j)).U t (expVec ψ)⟫_ℂ)
      (-Complex.I * ⟪expVec φ, coupledHamiltonianExp ω g ψ
        + (relaxationEnergy ω (fun j => g j) : ℂ) • expVec ψ⟫_ℂ) 0 := by
  set h : EuclideanSpace ℂ κ := WithLp.toLp 2 fun j => g j / ω j with hh
  set c : κ → ℂ := fun j => conj ((φ + h) j) * (ψ + h) j with hc
  have e : (fun t => ⟪expVec φ, (dressedGroup (modeGroup ω) h).U t (expVec ψ)⟫_ℂ)
      = fun t : ℝ => Complex.exp (⟪φ, ψ⟫_ℂ
        + ∑ j, c j * (Complex.exp ((-(ω j * t) : ℝ) * Complex.I) - 1)) := by
    funext t
    change ⟪expVec φ, dressedEquiv (diagonalPhase fun j => -(ω j * t)) h (expVec ψ)⟫_ℂ = _
    rw [inner_expVec_dressedEquiv, inner_sub_right, inner_diagonalPhase, PiLp.inner_apply (φ + h),
      ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.inner_apply]
    simp only [hc]
    ring
  have hd : ∀ j, HasDerivAt
      (fun t : ℝ => c j * (Complex.exp ((-(ω j * t) : ℝ) * Complex.I) - 1))
      (c j * (-(ω j) * Complex.I)) 0 := by
    intro j
    have h1 : HasDerivAt (fun t : ℝ => ((-(ω j * t) : ℝ) : ℂ) * Complex.I)
        (-(ω j) * Complex.I) 0 := by
      have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul (ω j)).neg.ofReal_comp).mul_const Complex.I
      simpa using h2
    refine ((h1.cexp.sub_const 1).const_mul (c j)).congr_deriv ?_
    simp
  have hsum := ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hd j).const_add ⟪φ, ψ⟫_ℂ).cexp
  rw [e]
  refine hsum.congr_deriv ?_
  have h0 : ∑ j, c j * (Complex.exp ((-(ω j * 0) : ℝ) * Complex.I) - 1) = 0 := by
    simp
  have hH : ⟪expVec φ, coupledHamiltonianExp ω g ψ
        + (relaxationEnergy ω (fun j => g j) : ℂ) • expVec ψ⟫_ℂ
      = (∑ j, (ω j : ℂ) * c j) * Complex.exp ⟪φ, ψ⟫_ℂ := by
    rw [coupledHamiltonianExp, annihilationExp, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_right, inner_expVec_creationExp, inner_expVec, ← add_mul, ← add_mul]
    congr 1
    rw [PiLp.inner_apply, PiLp.inner_apply, relaxationEnergy, Complex.ofReal_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (ω j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hω j)
    have hn : ((‖g j‖ ^ 2 / ω j : ℝ) : ℂ) = conj (g j) * g j / ω j := by
      rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.conj_mul']
    rw [hn]
    simp only [RCLike.inner_apply, hc, hh, PiLp.add_apply, map_add, map_div₀,
      Complex.conj_ofReal]
    field_simp
    ring
  rw [h0, add_zero, hH, mul_comm (Complex.exp _), ← mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem norm_sq_exp_neg_mul_I_sub_one (x : ℝ) :
    ‖Complex.exp ((-x : ℝ) * Complex.I) - 1‖ ^ 2 = 2 * (1 - cos x) := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im,
    cos_neg, sin_neg]
  linear_combination sin_sq_add_cos_sq x

/-- **The coherence for finitely many modes**: `exp(-4 ∑ |h_j|² (1 - cos ω_j t))`. -/
theorem coherence_modes (ω : κ → ℝ) (h : EuclideanSpace ℂ κ) (t : ℝ) :
    ⟪(dressedGroup (modeGroup ω) (-h)).U t (vacuum _),
        (dressedGroup (modeGroup ω) h).U t (vacuum _)⟫_ℂ
      = (rexp (-(4 * ∑ j, ‖h j‖ ^ 2 * (1 - cos (ω j * t)))) : ℂ) := by
  have e : ‖(modeGroup ω).U t h - h‖ ^ 2 = 2 * ∑ j, ‖h j‖ ^ 2 * (1 - cos (ω j * t)) := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : ((modeGroup ω).U t h - h) j
        = (Complex.exp ((-(ω j * t) : ℝ) * Complex.I) - 1) * h j := by
      rw [PiLp.sub_apply, sub_mul, one_mul]
      simp only [modeGroup, diagonalPhase_apply]
    rw [e1, norm_mul, mul_pow, norm_sq_exp_neg_mul_I_sub_one]
    ring
  refine (inner_dressed_neg_vacuum_dressed_vacuum ((modeGroup ω).U t) h).trans ?_
  rw [e]
  congr 3
  ring

/-! ### A continuum of modes -/

/-- The phase `e^{-iωt}` of the free evolution of a mode of frequency `ω`. -/
noncomputable def bathPhase (t ω : ℝ) : ℂ := Complex.exp ((-(ω * t) : ℝ) * Complex.I)

theorem measurable_bathPhase (t : ℝ) : Measurable (bathPhase t) := by
  unfold bathPhase
  fun_prop

theorem norm_bathPhase (t ω : ℝ) : ‖bathPhase t ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- An amplitude of **Ohm's type**: `|h(ω)|² = (η/ω) e^{-ω/ω_c}`. -/
noncomputable def ohmicAmplitude (η ωc ω : ℝ) : ℂ := (√(η * rexp (-(ω / ωc)) / ω) : ℝ)

private theorem norm_sq_ohmicAmplitude {η ωc ω : ℝ} (hη : 0 ≤ η) (hω : 0 ≤ ω) :
    ‖ohmicAmplitude η ωc ω‖ ^ 2 = η * rexp (-(ω / ωc)) / ω := by
  rw [ohmicAmplitude, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_sqrt]
  positivity

private theorem measurable_ohmicAmplitude (η ωc : ℝ) : Measurable (ohmicAmplitude η ωc) := by
  unfold ohmicAmplitude
  fun_prop

private theorem norm_sq_ohmicShift_apply {η ωc ω : ℝ} (hη : 0 ≤ η) (t : ℝ) (hω : 0 < ω) :
    ‖(bathPhase t ω - 1) * ohmicAmplitude η ωc ω‖ ^ 2
      = 2 * η * ((1 - cos (ω * t)) * rexp (-(ωc⁻¹ * ω)) / ω) := by
  rw [norm_mul, mul_pow, bathPhase, norm_sq_exp_neg_mul_I_sub_one,
    norm_sq_ohmicAmplitude hη hω.le, inv_mul_eq_div]
  ring

/-- `(U_t - 1) h` is square integrable, although `h` is not. -/
theorem memLp_ohmicShift {η ωc : ℝ} (hη : 0 ≤ η) (hc : 0 < ωc) (t : ℝ) :
    MemLp (fun ω => (bathPhase t ω - 1) * ohmicAmplitude η ωc ω) 2
      (volume.restrict (Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun ω => (bathPhase t ω - 1) * ohmicAmplitude η ωc ω)
      (volume.restrict (Ioi 0)) :=
    (((measurable_bathPhase t).sub_const 1).mul
      (measurable_ohmicAmplitude η ωc)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((integrableOn_one_sub_cos_mul_exp_neg_div (inv_pos.2 hc) t).const_mul (2 * η)).congr ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ fun ω hω => (norm_sq_ohmicShift_apply hη t hω).symm)

/-- The function `(U_t - 1) h` as a single-particle state. -/
noncomputable def ohmicShift {η ωc : ℝ} (hη : 0 ≤ η) (hc : 0 < ωc) (t : ℝ) :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_ohmicShift hη hc t).toLp _

/-- `‖(U_t - 1) h‖² = η log(1 + ω_c² t²)`. -/
theorem norm_sq_ohmicShift {η ωc : ℝ} (hη : 0 ≤ η) (hc : 0 < ωc) (t : ℝ) :
    ‖ohmicShift hη hc t‖ ^ 2 = η * log (1 + ωc ^ 2 * t ^ 2) := by
  have h1 : ‖ohmicShift hη hc t‖ ^ 2
      = ∫ ω in Ioi (0 : ℝ), ‖(bathPhase t ω - 1) * ohmicAmplitude η ωc ω‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_ohmicShift hη hc t).coeFn_toLp] with ω hω
    rw [real_inner_self_eq_norm_sq, ohmicShift, hω]
  rw [h1, setIntegral_congr_fun measurableSet_Ioi fun ω hω => norm_sq_ohmicShift_apply hη t hω,
    integral_const_mul, integral_one_sub_cos_mul_exp_neg_div (inv_pos.2 hc), inv_pow,
    div_inv_eq_mul, mul_comm (t ^ 2)]
  ring

/-- **The coherence decays like a power of the time**: `(1 + ω_c² t²)^{-2η}`. -/
theorem coherence_ohmic {η ωc : ℝ} (hη : 0 ≤ η) (hc : 0 < ωc) (t : ℝ) :
    let U : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ≃ₗᵢ[ℂ] _ :=
      phaseMul (bathPhase t) (measurable_bathPhase t) (norm_bathPhase t)
    ⟪kickedEvolution U (-ohmicShift hη hc t) (vacuum _),
        kickedEvolution U (ohmicShift hη hc t) (vacuum _)⟫_ℂ
      = (((1 + ωc ^ 2 * t ^ 2) ^ (-(2 * η)) : ℝ) : ℂ) := by
  intro U
  have hpos : 0 < 1 + ωc ^ 2 * t ^ 2 := by positivity
  rw [inner_kicked_neg_vacuum_kicked_vacuum, norm_sq_ohmicShift, rpow_def_of_pos hpos]
  congr 2
  ring

/-- The amplitude of Ohm's type is not square integrable. -/
theorem not_memLp_ohmicAmplitude {η ωc : ℝ} (hη : 0 < η) (hc : 0 < ωc) :
    ¬MemLp (ohmicAmplitude η ωc) 2 (volume.restrict (Ioi 0)) := by
  intro h
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable] at h
  have h1 : IntegrableOn (fun ω : ℝ => ω⁻¹) (Ioc 0 1) := by
    refine ((h.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).const_mul
      (η * rexp (-(1 / ωc)))⁻¹).mono' measurable_inv.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun ω hω => ?_))
    have hω0 : 0 < ω := hω.1
    have he : rexp (-(1 / ωc)) ≤ rexp (-(ω / ωc)) :=
      exp_le_exp.2 (neg_le_neg ((div_le_div_iff_of_pos_right hc).2 hω.2))
    rw [norm_sq_ohmicAmplitude hη.le hω0.le, Real.norm_of_nonneg (inv_nonneg.2 hω0.le),
      inv_mul_eq_div, le_div_iff₀ (mul_pos hη (exp_pos _)), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hη.le) hω0.le
  have h2 : IntervalIntegrable (fun ω : ℝ => ω⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h1
  rcases intervalIntegrable_inv_iff.1 h2 with h3 | h3
  · exact zero_ne_one h3
  · exact h3 left_mem_uIcc

/-- **For square integrable `h` the coherence does not vanish**: it tends to `e^{-4‖h‖²}`. -/
theorem tendsto_coherence_of_memLp (h : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    Tendsto (fun t =>
        let U : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ≃ₗᵢ[ℂ] _ :=
          phaseMul (bathPhase t) (measurable_bathPhase t) (norm_bathPhase t)
        ⟪dressedEquiv U (-h) (vacuum _), dressedEquiv U h (vacuum _)⟫_ℂ)
      atTop (𝓝 (rexp (-(4 * ‖h‖ ^ 2)) : ℂ)) := by
  set f : ℝ → ℂ := indicator (Ioi 0) fun ω => ((‖h ω‖ ^ 2 : ℝ) : ℂ) with hf
  have hw : Tendsto (fun t : ℝ => t / (2 * π)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const two_pi_pos).mono_right atTop_le_cocompact
  have hRL := (Real.tendsto_integral_exp_smul_cocompact f).comp hw
  have hinner : ∀ t, ⟪h, phaseMul (bathPhase t) (measurable_bathPhase t) (norm_bathPhase t) h⟫_ℂ
      = ∫ v : ℝ, Real.fourierChar (-(v * (t / (2 * π)))) • f v := by
    intro t
    rw [inner_phaseMul, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have e : 2 * π * -(v * (t / (2 * π))) = -(v * t) := by
      have := pi_ne_zero
      field_simp
    simp only [hf, Circle.smul_def, Real.fourierChar_apply, e, smul_eq_mul]
    rcases em (v ∈ Ioi (0 : ℝ)) with hv | hv
    · rw [indicator_of_mem hv, indicator_of_mem hv, bathPhase]
    · rw [indicator_of_notMem hv, indicator_of_notMem hv, mul_zero]
  have hre : Tendsto (fun t => (⟪h, phaseMul (bathPhase t) (measurable_bathPhase t)
      (norm_bathPhase t) h⟫_ℂ).re) atTop (𝓝 0) := by
    have h1 := (Complex.continuous_re.tendsto 0).comp hRL
    rw [Complex.zero_re] at h1
    refine h1.congr fun t => ?_
    rw [Function.comp_apply, Function.comp_apply, hinner]
  have hlim : Tendsto (fun t => rexp (-(2 * (2 * ‖h‖ ^ 2 - 2 * (⟪h, phaseMul (bathPhase t)
      (measurable_bathPhase t) (norm_bathPhase t) h⟫_ℂ).re)))) atTop
      (𝓝 (rexp (-(4 * ‖h‖ ^ 2)))) := by
    have h1 := (((hre.const_mul 2).const_sub (2 * ‖h‖ ^ 2)).const_mul 2).neg.rexp
    have e : -(2 * (2 * ‖h‖ ^ 2 - 2 * 0)) = -(4 * ‖h‖ ^ 2) := by ring
    rwa [e] at h1
  refine ((Complex.continuous_ofReal.tendsto _).comp hlim).congr fun t => ?_
  have hn : ∀ U : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))),
      ‖U h - h‖ ^ 2 = 2 * ‖h‖ ^ 2 - 2 * (⟪h, U h⟫_ℂ).re := by
    intro U
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), U.norm_map, RCLike.re_to_complex]
    ring
  rw [Function.comp_apply, inner_dressed_neg_vacuum_dressed_vacuum, hn]

end PhysicsMath.QuantumMechanics.OpenSystems
