module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The masses of the light mesons and quarks

The nonlinear model of three light quarks, `ℒ = (f²/4) tr ∂U†∂U + (f²B/2) tr (M (U + U†))` with
`U = exp(iΦ/f)` and the quark masses `M = diag(m_u, m_d, m_s)`. The potential
`-(f²B/2) tr (M (U + U†))` has its minimum at `U = 1` and nowhere else; to second order in `Φ` the
squares of the meson masses are linear in the quark masses, `m² = B (m_a + m_b)` (Gell-Mann,
Oakes, Renner). Hence the relation of Gell-Mann and Okubo, `4 m_K² = 3 m_η² + m_π²`, and with
Dashen's electromagnetic shift Weinberg's ratios of the quark masses. The energy of the vacuum is
linear in the quark masses, which gives the condensate `⟨q̄q⟩ = -f²B`.

The constant `f` is the pion decay constant in the normalization of about `92 MeV`.

## Physical assumptions
The Lagrangian is an input. **Tree level** is an approximation: masses are read off the quadratic
part, and the condensate is the derivative of the classical energy. For Weinberg's ratios,
**Dashen's theorem** (the electromagnetic interaction shifts `m²` of `π⁺` and `K⁺` by the same
amount and leaves the neutral mesons alone) is an input, and the mixing of `π⁰` and `η` in the
mass of `π⁰`, of second order in `m_u - m_d`, is neglected.

## Main definitions
- `quarkMassMatrix m`, `mesonPotential f B m U`, `mesonMatrix π₀ η πp Kp K0`
- `mesonMassSq B m a b`, `etaMassSq B m`, `piEtaMixing B m`
- `vacuumEnergy f B m`, `quarkCondensate f B m q`

## Main results
- `re_trace_mul_le`, `re_trace_mul_eq_iff`, `mesonPotential_min`: the minimum is at `U = 1`
- `mesonPotential_exp_expansion`: `V = V(1) + (B/2) tr (M Φ²) + O(Φ⁴)`
- `hasDerivAt_exp_entry`, `kinetic_leading`, `trace_mesonMatrix_sq`: the kinetic term
- `trace_mass_mesonMatrix`: **the masses** of the eight mesons
- `gellMann_okubo`, `weinberg_ratios`, `weinberg_ratios_measured`
- `vacuumEnergy_isLeast`, `quarkCondensate_eq`, `gellMann_oakes_renner`

## Not covered
Loops and chiral perturbation theory at higher order; the anomaly, so that the ninth meson is not
described; `π⁰ → γγ`.

## References
- M. Gell-Mann, R. J. Oakes, B. Renner, *Behavior of Current Divergences under SU3×SU3*,
  Phys. Rev. 175, 2195 (1968)
- R. Dashen, *Chiral SU(3)⊗SU(3) as a Symmetry of the Strong Interactions*,
  Phys. Rev. 183, 1245 (1969)
- S. Navas et al. (Particle Data Group), *Review of particle physics*, Phys. Rev. D 110, 030001
  (2024): the measured masses of the mesons
- S. Weinberg, *The Problem of Mass*, Trans. N. Y. Acad. Sci. 38, 185 (1977)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ChiralSymmetry

open Matrix Complex Filter Asymptotics NormedSpace
open scoped Topology ComplexConjugate

variable {f B : ℝ} {m : Fin 3 → ℝ}

/-- `M = diag(m_u, m_d, m_s)`. -/
noncomputable def quarkMassMatrix (m : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal fun a => (m a : ℂ)

/-- **The potential** `-(f²B/2) tr (M (U + U†))`. -/
noncomputable def mesonPotential (f B : ℝ) (m : Fin 3 → ℝ) (U : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  -(f ^ 2 * B / 2) * (quarkMassMatrix m * (U + Uᴴ)).trace.re

private theorem re_trace_mass_mul (X : Matrix (Fin 3) (Fin 3) ℂ) :
    (quarkMassMatrix m * X).trace.re = ∑ a, m a * (X a a).re := by
  simp only [quarkMassMatrix, trace, diag_apply, diagonal_mul, re_sum, re_ofReal_mul]

/-- The potential is `-f²B Re tr (M U)`. -/
theorem mesonPotential_eq (U : Matrix (Fin 3) (Fin 3) ℂ) :
    mesonPotential f B m U = -(f ^ 2 * B) * (quarkMassMatrix m * U).trace.re := by
  have h : (quarkMassMatrix m * Uᴴ).trace.re = (quarkMassMatrix m * U).trace.re := by
    rw [re_trace_mass_mul, re_trace_mass_mul]
    simp only [conjTranspose_apply, Complex.star_def, conj_re]
  rw [mesonPotential, Matrix.mul_add, trace_add, add_re, h]
  ring

/-! ### The minimum -/

private theorem sum_normSq_row {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (a : Fin 3) : ∑ b, normSq (U a b) = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.1 hU) a) a
  rw [Matrix.mul_apply, one_apply_eq] at h
  have h' := congrArg Complex.re h
  rw [re_sum, one_re] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_apply, Complex.star_def, mul_conj, ofReal_re]

private theorem re_entry_le_one {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (a : Fin 3) : (U a a).re ≤ 1 := by
  have h : normSq (U a a) ≤ 1 := by
    rw [← sum_normSq_row hU a]
    exact Finset.single_le_sum (f := fun b => normSq (U a b)) (fun _ _ => normSq_nonneg _)
      (Finset.mem_univ a)
  rw [normSq_apply] at h
  nlinarith [sq_nonneg ((U a a).im), sq_nonneg ((U a a).re - 1)]

/-- `Re tr (M U) ≤ tr M` for unitary `U` and positive quark masses. -/
theorem re_trace_mul_le (hm : ∀ a, 0 ≤ m a) {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ unitaryGroup (Fin 3) ℂ) : (quarkMassMatrix m * U).trace.re ≤ ∑ a, m a := by
  rw [re_trace_mass_mul]
  exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (hm a) (re_entry_le_one hU a)

/-- **Equality holds only for `U = 1`.** -/
theorem re_trace_mul_eq_iff (hm : ∀ a, 0 < m a) {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ unitaryGroup (Fin 3) ℂ) :
    (quarkMassMatrix m * U).trace.re = ∑ a, m a ↔ U = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  swap
  · rw [h, re_trace_mass_mul]
    simp
  rw [re_trace_mass_mul] at h
  have h1 : ∀ a, (U a a).re = 1 := by
    intro a
    have hle : ∀ b ∈ Finset.univ, m b * (U b b).re ≤ m b := fun b _ =>
      mul_le_of_le_one_right (hm b).le (re_entry_le_one hU b)
    have := (Finset.sum_eq_sum_iff_of_le hle).1 h a (Finset.mem_univ a)
    exact mul_left_cancel₀ (hm a).ne' (this.trans (mul_one _).symm)
  have h2 : ∀ a, U a a = 1 ∧ ∀ b ≠ a, U a b = 0 := by
    intro a
    have hrow := sum_normSq_row hU a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), normSq_apply, h1] at hrow
    have hsum : 0 ≤ ∑ b ∈ Finset.univ.erase a, normSq (U a b) :=
      Finset.sum_nonneg fun _ _ => normSq_nonneg _
    have him : (U a a).im = 0 := by
      have : (U a a).im * (U a a).im = 0 :=
        le_antisymm (by linarith) (mul_self_nonneg _)
      exact mul_self_eq_zero.1 this
    have hs0 : ∑ b ∈ Finset.univ.erase a, normSq (U a b) = 0 := by
      rw [him] at hrow
      linarith
    refine ⟨Complex.ext (h1 a) him, fun b hb => ?_⟩
    exact normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => normSq_nonneg _).1 hs0 b
      (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩))
  ext a b
  rcases eq_or_ne b a with rfl | hb
  · rw [one_apply_eq, (h2 b).1]
  · rw [one_apply_ne hb.symm, (h2 a).2 b hb]

/-- **The vacuum is `U = 1`**: the potential is smallest there, and only there. -/
theorem mesonPotential_min (hf : f ≠ 0) (hB : 0 < B) (hm : ∀ a, 0 < m a)
    {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ) :
    mesonPotential f B m 1 ≤ mesonPotential f B m U
      ∧ (mesonPotential f B m U = mesonPotential f B m 1 ↔ U = 1) := by
  have h1 : (quarkMassMatrix m * 1).trace.re = ∑ a, m a :=
    (re_trace_mul_eq_iff hm (one_mem _)).2 rfl
  have hc : 0 < f ^ 2 * B := mul_pos (pow_two_pos_of_ne_zero hf) hB
  rw [mesonPotential_eq, mesonPotential_eq, h1, ← re_trace_mul_eq_iff hm hU, neg_mul, neg_mul,
    neg_le_neg_iff, neg_inj, mul_right_inj' hc.ne']
  exact ⟨mul_le_mul_of_nonneg_left (re_trace_mul_le (fun a => (hm a).le) hU) hc.le, Iff.rfl⟩

/-! ### The field `Φ` -/

section Exponential

variable {Φ : Matrix (Fin 3) (Fin 3) ℂ}

/-- The entries of `exp(itΦ)` in a basis of eigenvectors of `Φ`. -/
private theorem exp_smul_entry (hΦ : Φ.IsHermitian) (t : ℝ) (a b : Fin 3) :
    exp (((t : ℂ) * I) • Φ) a b = ∑ j, hΦ.eigenvectorUnitary.1 a j
      * Complex.exp (t * I * hΦ.eigenvalues j) * conj (hΦ.eigenvectorUnitary.1 b j) := by
  set V := hΦ.eigenvectorUnitary with hV
  set D : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun j => (hΦ.eigenvalues j : ℂ) with hD
  have hΦV : Φ = V.1 * D * star V.1 := by
    have h := hΦ.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at h
  have hVV : V.1 * star V.1 = 1 := mem_unitaryGroup_iff.1 V.2
  have hVV' : star V.1 * V.1 = 1 := mem_unitaryGroup_iff'.1 V.2
  let u : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := ⟨V.1, star V.1, hVV, hVV'⟩
  have h : ((t : ℂ) * I) • Φ = (u : Matrix (Fin 3) (Fin 3) ℂ) * (((t : ℂ) * I) • D)
      * ((u⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) := by
    change _ = V.1 * (((t : ℂ) * I) • D) * star V.1
    rw [Matrix.mul_smul, Matrix.smul_mul, ← hΦV]
  have he : exp (((t : ℂ) * I) • D)
      = diagonal fun j => Complex.exp (t * I * hΦ.eigenvalues j) := by
    rw [hD, ← diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext j
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul]
  rw [h, Matrix.exp_units_conj, he]
  change (V.1 * diagonal (fun j => Complex.exp (t * I * hΦ.eigenvalues j)) * star V.1) a b = _
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, star_apply, Complex.star_def]

/-- `exp(itΦ)` is unitary for Hermitian `Φ`. -/
theorem exp_mem_unitaryGroup (hΦ : Φ.IsHermitian) (t : ℝ) :
    exp (((t : ℂ) * I) • Φ) ∈ unitaryGroup (Fin 3) ℂ := by
  have h : (((t : ℂ) * I) • Φ)ᴴ = -(((t : ℂ) * I) • Φ) := by
    rw [conjTranspose_smul, hΦ.eq, Complex.star_def, map_mul, conj_ofReal, conj_I, mul_neg,
      neg_smul]
  set X := ((t : ℂ) * I) • Φ
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, h,
    ← Matrix.exp_add_of_commute X (-X) (Commute.neg_right (Commute.refl X)), add_neg_cancel,
    NormedSpace.exp_zero]

/-- The sum `∑ m_a |V_aj|² g(λ_j)` is `Re tr (M g(Φ))`. -/
private theorem re_trace_exp (hΦ : Φ.IsHermitian) (t : ℝ) :
    (quarkMassMatrix m * exp (((t : ℂ) * I) • Φ)).trace.re
      = ∑ a, m a * ∑ j, normSq (hΦ.eigenvectorUnitary.1 a j)
          * Real.cos (t * hΦ.eigenvalues j) := by
  rw [re_trace_mass_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [exp_smul_entry hΦ, re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (t : ℂ) * I * hΦ.eigenvalues j = ((t * hΦ.eigenvalues j : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [mul_right_comm, mul_conj, re_ofReal_mul, h, exp_ofReal_mul_I_re]

/-- `tr (M Φ²) = ∑ m_a |V_aj|² λ_j²`. -/
private theorem re_trace_mass_sq (hΦ : Φ.IsHermitian) :
    (quarkMassMatrix m * (Φ * Φ)).trace.re
      = ∑ a, m a * ∑ j, normSq (hΦ.eigenvectorUnitary.1 a j) * hΦ.eigenvalues j ^ 2 := by
  set V := hΦ.eigenvectorUnitary with hV
  set D : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun j => (hΦ.eigenvalues j : ℂ) with hD
  have hΦV : Φ = V.1 * D * star V.1 := by
    have h := hΦ.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at h
  have hsq : Φ * Φ = V.1 * (D * D) * star V.1 := by
    have h : Φ * Φ = V.1 * D * (star V.1 * V.1) * D * star V.1 := by
      conv_lhs => rw [hΦV]
      simp only [Matrix.mul_assoc]
    rw [h, mem_unitaryGroup_iff'.1 V.2, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [re_trace_mass_mul, hsq, hD, diagonal_mul_diagonal]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [Matrix.mul_apply, re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, star_apply, Complex.star_def, mul_right_comm, mul_conj, ← ofReal_mul,
    ← ofReal_mul, ofReal_re, pow_two]

/-- **The quadratic part of the potential**: for `U = exp(itΦ/f)` with Hermitian `Φ`,
`V(U) = V(1) + t² (B/2) tr (M Φ²) + O(t⁴)`. -/
theorem mesonPotential_exp_expansion (hf : f ≠ 0) (hΦ : Φ.IsHermitian) :
    (fun t : ℝ => mesonPotential f B m (exp ((((t / f : ℝ) : ℂ) * I) • Φ))
        - (mesonPotential f B m 1
          + t ^ 2 * (B / 2 * (quarkMassMatrix m * (Φ * Φ)).trace.re)))
      =O[𝓝 0] fun t => t ^ 4 := by
  set w : Fin 3 → Fin 3 → ℝ := fun a j => normSq (hΦ.eigenvectorUnitary.1 a j) with hw
  set l := hΦ.eigenvalues with hl
  have h1 : (quarkMassMatrix m * 1).trace.re = ∑ a, m a * ∑ j, w a j := by
    rw [re_trace_mass_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hw, sum_normSq_row hΦ.eigenvectorUnitary.2, one_apply_eq, one_re]
  have hcos : ∀ c : ℝ, (fun t : ℝ => Real.cos (t / f * c) - (1 - (t / f * c) ^ 2 / 2))
      =O[𝓝 0] fun t => t ^ 4 := by
    intro c
    have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t / f * c| < 1 := by
      have h : Continuous fun t : ℝ => |t / f * c| := by fun_prop
      exact (h.tendsto' 0 0 (by simp)).eventually_lt_const one_pos
    refine IsBigO.of_bound (5 / 96 * |c / f| ^ 4) ?_
    filter_upwards [hsmall] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    refine (Real.cos_bound ht.le).trans_eq ?_
    rw [show t / f * c = c / f * t by ring, abs_mul]
    ring
  have h := IsBigO.sum (s := Finset.univ) fun a (_ : a ∈ Finset.univ) =>
    IsBigO.sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      (hcos (l j)).const_mul_left (-(f ^ 2 * B) * m a * w a j)
  refine h.congr_left fun t => ?_
  simp only [Finset.sum_apply]
  rw [mesonPotential_eq, mesonPotential_eq, re_trace_exp hΦ, h1, re_trace_mass_sq hΦ]
  simp only [← hl, hw, Fin.sum_univ_three]
  field_simp
  ring

/-- To first order `U = exp(itΦ/f)` is `1 + itΦ/f`: the derivative of its entries at `t = 0`. -/
theorem hasDerivAt_exp_entry (f : ℝ) (hΦ : Φ.IsHermitian) (a b : Fin 3) :
    HasDerivAt (fun t : ℝ => exp ((((t / f : ℝ) : ℂ) * I) • Φ) a b) (I / f * Φ a b) 0 := by
  set V := hΦ.eigenvectorUnitary.1 with hV
  set l := hΦ.eigenvalues with hl
  have hΦab : Φ a b = ∑ j, V a j * l j * conj (V b j) := by
    have h := hΦ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    conv_lhs => rw [h]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_diagonal, star_apply, Complex.star_def]
    rfl
  have hj : ∀ j, HasDerivAt (fun t : ℝ => V a j
      * Complex.exp (((t / f : ℝ) : ℂ) * I * l j) * conj (V b j))
      (I / f * (V a j * l j * conj (V b j))) 0 := by
    intro j
    have h0 : HasDerivAt (fun t : ℝ => ((t / f : ℝ) : ℂ) * I * l j)
        (((1 / f : ℝ) : ℂ) * I * l j) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).div_const f).ofReal_comp).mul_const I).mul_const _
    refine ((h0.cexp.const_mul (V a j)).mul_const (conj (V b j))).congr_deriv ?_
    simp only [zero_div, ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    push_cast
    ring
  rw [hΦab, Finset.mul_sum]
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hj j).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  exact exp_smul_entry hΦ _ a b

/-- The kinetic term `(f²/4) tr ∂U†∂U` with `∂U = i ∂Φ/f` is `¼ tr (∂Φ)²`. -/
theorem kinetic_leading (hf : f ≠ 0) {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : X.IsHermitian) :
    (f : ℂ) ^ 2 / 4 * (((I / f) • X)ᴴ * ((I / f) • X)).trace = (X * X).trace / 4 := by
  have hs : star (I / (f : ℂ)) = -(I / f) := by
    rw [Complex.star_def, map_div₀, conj_I, conj_ofReal, neg_div]
  have hf' : (f : ℂ) ≠ 0 := ofReal_ne_zero.2 hf
  rw [conjTranspose_smul, hX.eq, hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
    smul_eq_mul]
  field_simp
  rw [I_sq]
  ring

end Exponential

/-! ### The eight mesons -/

/-- **The matrix of the mesons** `Φ = ∑ φ_a λ_a`, with the neutral fields `π₀`, `η` and the
complex fields of `π⁺`, `K⁺`, `K⁰`. -/
noncomputable def mesonMatrix (pi0 eta : ℝ) (pip Kp K0 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(pi0 : ℂ) + eta / √3, √2 * pip, √2 * Kp;
    √2 * conj pip, -(pi0 : ℂ) + eta / √3, √2 * K0;
    √2 * conj Kp, √2 * conj K0, -2 * eta / √3]

theorem isHermitian_mesonMatrix (pi0 eta : ℝ) (pip Kp K0 : ℂ) :
    (mesonMatrix pi0 eta pip Kp K0).IsHermitian := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [mesonMatrix]

theorem trace_mesonMatrix (pi0 eta : ℝ) (pip Kp K0 : ℂ) :
    (mesonMatrix pi0 eta pip Kp K0).trace = 0 := by
  simp [mesonMatrix, trace_fin_three]
  ring

private theorem sq_sqrt_two : (√2 : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]

private theorem sq_sqrt_three : (√3 : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]

/-- **The kinetic term is canonical**: `¼ tr Φ² = |π⁺|² + |K⁺|² + |K⁰|² + ½π₀² + ½η²`. -/
theorem trace_mesonMatrix_sq (pi0 eta : ℝ) (pip Kp K0 : ℂ) :
    (mesonMatrix pi0 eta pip Kp K0 * mesonMatrix pi0 eta pip Kp K0).trace.re / 4
      = normSq pip + normSq Kp + normSq K0 + pi0 ^ 2 / 2 + eta ^ 2 / 2 := by
  have h3 : (√3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have h : (mesonMatrix pi0 eta pip Kp K0 * mesonMatrix pi0 eta pip Kp K0).trace
      = ((4 * (normSq pip + normSq Kp + normSq K0 + pi0 ^ 2 / 2 + eta ^ 2 / 2) : ℝ) : ℂ) := by
    have h3' : (√3 : ℂ) ≠ 0 := ofReal_ne_zero.2 h3
    push_cast
    simp only [← mul_conj, mesonMatrix, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val, cons_val_fin_one]
    field_simp
    ring_nf
    simp only [sq_sqrt_two, sq_sqrt_three]
    ring
  rw [h, ofReal_re]
  ring

/-- The square of the mass of the meson made of the quarks `a ≠ b`. -/
def mesonMassSq (B : ℝ) (m : Fin 3 → ℝ) (a b : Fin 3) : ℝ := B * (m a + m b)

/-- The square of the mass of `η` (the diagonal element of the field `η`). -/
noncomputable def etaMassSq (B : ℝ) (m : Fin 3 → ℝ) : ℝ := B * (m 0 + m 1 + 4 * m 2) / 3

/-- The mixing of `π₀` and `η`, which vanishes for `m_u = m_d`. -/
noncomputable def piEtaMixing (B : ℝ) (m : Fin 3 → ℝ) : ℝ := B * (m 0 - m 1) / √3

/-- **Gell-Mann, Oakes, Renner**: the quadratic part of the potential. The charged and strange
mesons have `m² = B (m_a + m_b)`, `π₀` has `m² = B (m_u + m_d)`, and `η` has
`m² = B (m_u + m_d + 4 m_s)/3`. -/
theorem trace_mass_mesonMatrix (pi0 eta : ℝ) (pip Kp K0 : ℂ) :
    B / 2 * (quarkMassMatrix m
        * (mesonMatrix pi0 eta pip Kp K0 * mesonMatrix pi0 eta pip Kp K0)).trace.re
      = mesonMassSq B m 0 1 * normSq pip + mesonMassSq B m 0 2 * normSq Kp
        + mesonMassSq B m 1 2 * normSq K0 + mesonMassSq B m 0 1 * pi0 ^ 2 / 2
        + etaMassSq B m * eta ^ 2 / 2 + piEtaMixing B m * pi0 * eta := by
  have h3 : (√3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have h : (quarkMassMatrix m
        * (mesonMatrix pi0 eta pip Kp K0 * mesonMatrix pi0 eta pip Kp K0)).trace
      = ((m 0 * ((pi0 + eta / √3) ^ 2 + 2 * normSq pip + 2 * normSq Kp)
        + m 1 * ((-pi0 + eta / √3) ^ 2 + 2 * normSq pip + 2 * normSq K0)
        + m 2 * ((-2 * eta / √3) ^ 2 + 2 * normSq Kp + 2 * normSq K0) : ℝ) : ℂ) := by
    have h3' : (√3 : ℂ) ≠ 0 := ofReal_ne_zero.2 h3
    push_cast
    rw [quarkMassMatrix, trace_fin_three]
    simp only [Matrix.diagonal_mul]
    simp only [← mul_conj, mesonMatrix, Matrix.mul_apply, Fin.sum_univ_three, of_apply,
      cons_val', cons_val_zero, cons_val_one, cons_val, cons_val_fin_one]
    field_simp
    ring_nf
    simp only [sq_sqrt_two, sq_sqrt_three]
    ring
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [h, ofReal_re]
  simp only [mesonMassSq, etaMassSq, piEtaMixing]
  field_simp
  ring_nf
  simp only [hs]
  ring

/-- **The relation of Gell-Mann and Okubo**: `4 m_K² = 3 m_η² + m_π²` for `m_u = m_d`. -/
theorem gellMann_okubo (B : ℝ) {m : Fin 3 → ℝ} (h : m 0 = m 1) :
    4 * mesonMassSq B m 0 2 = 3 * etaMassSq B m + mesonMassSq B m 0 1
      ∧ mesonMassSq B m 1 2 = mesonMassSq B m 0 2 ∧ piEtaMixing B m = 0 := by
  simp only [mesonMassSq, etaMassSq, piEtaMixing, h, sub_self, mul_zero, zero_div]
  exact ⟨by ring, trivial, trivial⟩

/-! ### Weinberg's ratios -/

/-- **Weinberg's ratios of the quark masses**, from the squares of the masses of `π⁺`, `π⁰`, `K⁺`,
`K⁰` with Dashen's theorem: `Δ` is the electromagnetic shift of `π⁺` and `K⁺`. -/
theorem weinberg_ratios {B Δ : ℝ} {m : Fin 3 → ℝ} (hB : B ≠ 0)
    {pip pi0 Kp K0 : ℝ} (h1 : pip = mesonMassSq B m 0 1 + Δ) (h2 : pi0 = mesonMassSq B m 0 1)
    (h3 : Kp = mesonMassSq B m 0 2 + Δ) (h4 : K0 = mesonMassSq B m 1 2) :
    m 0 / m 1 = (Kp - K0 + 2 * pi0 - pip) / (K0 - Kp + pip)
      ∧ m 2 / m 1 = (Kp + K0 - pip) / (K0 - Kp + pip) := by
  have hden : K0 - Kp + pip = 2 * B * m 1 := by
    rw [h1, h3, h4]
    simp only [mesonMassSq]
    ring
  have hu : Kp - K0 + 2 * pi0 - pip = 2 * B * m 0 := by
    rw [h1, h2, h3, h4]
    simp only [mesonMassSq]
    ring
  have hs : Kp + K0 - pip = 2 * B * m 2 := by
    rw [h1, h3, h4]
    simp only [mesonMassSq]
    ring
  have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
  rw [hden, hu, hs, mul_div_mul_left _ _ h2B, mul_div_mul_left _ _ h2B]
  exact ⟨rfl, rfl⟩

/-- With the measured masses (in MeV) `π⁺ 139.57`, `π⁰ 134.98`, `K⁺ 493.68`, `K⁰ 497.61` the
ratios are `m_u/m_d ≈ 0.56` and `m_s/m_d ≈ 20`. -/
theorem weinberg_ratios_measured {pip pi0 Kp K0 : ℝ} (h1 : pip = 139.57 ^ 2)
    (h2 : pi0 = 134.98 ^ 2) (h3 : Kp = 493.68 ^ 2) (h4 : K0 = 497.61 ^ 2) :
    (Kp - K0 + 2 * pi0 - pip) / (K0 - Kp + pip) ∈ Set.Ioo (0.55 : ℝ) 0.57
      ∧ (Kp + K0 - pip) / (K0 - Kp + pip) ∈ Set.Ioo (20 : ℝ) 20.4 := by
  subst h1 h2 h3 h4
  norm_num [Set.mem_Ioo]

/-! ### The condensate -/

/-- The energy density of the vacuum, `-f²B tr M`. -/
def vacuumEnergy (f B : ℝ) (m : Fin 3 → ℝ) : ℝ := -(f ^ 2 * B) * ∑ a, m a

/-- It is the smallest value of the potential on the unitary matrices. -/
theorem vacuumEnergy_isLeast (hB : 0 ≤ B) (hm : ∀ a, 0 ≤ m a) :
    IsLeast (mesonPotential f B m '' unitaryGroup (Fin 3) ℂ) (vacuumEnergy f B m) := by
  have hc : 0 ≤ f ^ 2 * B := mul_nonneg (sq_nonneg f) hB
  constructor
  · refine ⟨1, one_mem _, ?_⟩
    rw [mesonPotential_eq, vacuumEnergy, re_trace_mass_mul]
    simp
  · rintro _ ⟨U, hU, rfl⟩
    rw [mesonPotential_eq, vacuumEnergy, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (re_trace_mul_le hm hU) hc

/-- **The condensate** `⟨q̄q⟩` of the flavour `q`: the derivative of the energy of the vacuum in
the mass of the quark. -/
noncomputable def quarkCondensate (f B : ℝ) (m : Fin 3 → ℝ) (q : Fin 3) : ℝ :=
  deriv (fun x => vacuumEnergy f B (Function.update m q x)) (m q)

/-- `⟨q̄q⟩ = -f²B` for every flavour. -/
theorem quarkCondensate_eq (f B : ℝ) (m : Fin 3 → ℝ) (q : Fin 3) :
    quarkCondensate f B m q = -(f ^ 2 * B) := by
  have h : HasDerivAt (fun x => vacuumEnergy f B (Function.update m q x))
      (-(f ^ 2 * B) * 1) (m q) := by
    have he : (fun x => vacuumEnergy f B (Function.update m q x))
        = fun x => -(f ^ 2 * B) * (x + ∑ a ∈ Finset.univ.erase q, m a) := by
      funext x
      rw [vacuumEnergy, ← Finset.add_sum_erase _ _ (Finset.mem_univ q), Function.update_self,
        Finset.sum_congr rfl fun a ha => Function.update_of_ne (Finset.ne_of_mem_erase ha) x m]
    rw [he]
    exact ((hasDerivAt_id _).add_const _).const_mul _
  rw [quarkCondensate, h.deriv, mul_one]

/-- **The relation of Gell-Mann, Oakes and Renner**: `f² m_π² = -(m_u + m_d) ⟨q̄q⟩`. -/
theorem gellMann_oakes_renner (f B : ℝ) (m : Fin 3 → ℝ) (q : Fin 3) :
    f ^ 2 * mesonMassSq B m 0 1 = -(m 0 + m 1) * quarkCondensate f B m q := by
  rw [quarkCondensate_eq, mesonMassSq]
  ring

end PhysicsMath.ParticlePhysics.ChiralSymmetry
