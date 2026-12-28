module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.EnergyDensity
public import PhysicsMath.Mathematics.HermitianLevels
public import PhysicsMath.Mathematics.ParametricHolomorphic
public import PhysicsMath.StatisticalMechanics.Canonical.Thermodynamics

/-!
# No phase transition at positive temperature

In the canonical ensemble at `T > 0` the free energy per site of the ring and of the open chain
with `J > 0`, `h ≥ 0` tends to
`f(T, h) = -(T/π) ∫₀^π log (2 cosh (√(J² + h² - 2 J h cos q) / T)) dq`, which is real analytic in
`h` for all real `h`.

## Physical assumptions
Those of `Chain`, and the canonical distribution over the eigenvalues of the Hamiltonian.

## Main definitions
- `chainFreeEnergy J h T`: `-T log ∑_i e^(-E_i/T)`
- `isingFreeEnergyDensity J h T`: `f(T, h)`

## Main results
- `tendsto_ringFreeEnergy_div`, `tendsto_openFreeEnergy_div`
- `analyticAt_isingFreeEnergyDensity`

## References
- S. Katsura, Phys. Rev. **127**, 1508 (1962)
- P. Pfeuty, Ann. Phys. **57**, 79 (1970)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Matrix Finset Real Filter MeasureTheory PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics PhysicsMath.StatisticalMechanics.IsingModel
open PhysicsMath.CondensedMatter.TopologicalChains
open scoped Topology ComplexOrder

variable {N : ℕ} [NeZero N] {J h : ℝ}

theorem isHermitian_map_chainHamiltonian (J h : Fin N → ℝ) :
    ((chainHamiltonian J h).map Complex.ofReal).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  rw [map_apply, map_apply, Complex.star_def, Complex.conj_ofReal,
    isSymm_chainHamiltonian.apply i j]

/-- The **free energy** `-T log ∑_i e^(-E_i/T)` of the chain at the temperature `T`; the `E_i`
are the eigenvalues of the Hamiltonian, with their multiplicities. -/
noncomputable def chainFreeEnergy (J h : Fin N → ℝ) (T : ℝ) : ℝ :=
  Canonical.freeEnergy (isHermitian_map_chainHamiltonian J h).eigenvalues T

/-- The free energy per site of the infinite chain. -/
noncomputable def isingFreeEnergyDensity (J h T : ℝ) : ℝ :=
  -(T / π) * ∫ q in (0 : ℝ)..π,
    log (2 * cosh (√(J ^ 2 + h ^ 2 - 2 * J * h * cos q) / T))

private theorem abs_freeEnergy_sub_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {T c : ℝ} (hT : 0 < T)
    (h : ∀ v : m → ℂ, |(star v ⬝ᵥ (A *ᵥ v)).re - (star v ⬝ᵥ (B *ᵥ v)).re|
      ≤ c * (star v ⬝ᵥ v).re) :
    |Canonical.freeEnergy hA.eigenvalues T - Canonical.freeEnergy hB.eigenvalues T| ≤ c := by
  have key : ∀ (A B : Matrix m m ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      (∀ v : m → ℂ, (star v ⬝ᵥ (A *ᵥ v)).re
        ≤ (star v ⬝ᵥ (B *ᵥ v)).re + c * (star v ⬝ᵥ v).re) →
      Canonical.freeEnergy hA.eigenvalues T - Canonical.freeEnergy hB.eigenvalues T ≤ c := by
    intro A B hA hB h
    have h1 := sum_exp_eigenvalues_le hA hB (inv_nonneg.mpr hT.le) h
    have hpos := Canonical.partitionFunction_pos hA.eigenvalues T⁻¹
    have h2 := Real.log_le_log (Canonical.partitionFunction_pos hB.eigenvalues T⁻¹) h1
    change log (Canonical.partitionFunction hB.eigenvalues T⁻¹)
      ≤ log (exp (T⁻¹ * c) * Canonical.partitionFunction hA.eigenvalues T⁻¹) at h2
    rw [log_mul (exp_ne_zero _) hpos.ne', log_exp] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hT.le
    rw [mul_add, mul_inv_cancel_left₀ hT.ne'] at h3
    unfold Canonical.freeEnergy
    linear_combination h3
  rw [abs_sub_le_iff]
  constructor
  · exact key A B hA hB fun v => by linarith [(abs_le.mp (h v)).2]
  · exact key B A hB hA fun v => by linarith [(abs_le.mp (h v)).1]

/-- The free energy of the quadratic Hamiltonian with the antiperiodic closing sign on the whole
Fock space. -/
private theorem freeEnergy_antiperiodic (hJ : 0 < J) (hh : 0 ≤ h) {T : ℝ} :
    Canonical.freeEnergy
        (isHermitian_fockHamiltonian (J := fun _ : Fin N => J) (h := fun _ => h) 1).eigenvalues T
      = -T * ∑ k : Fin N,
          log (2 * cosh (isingDispersion J h ((2 * k + 1) * π / N) / (2 * T))) := by
  obtain ⟨b, hb, -⟩ := exists_fock_spectral_basis (N := N) hJ hh one_lt_two
  set e : Fin N → ℝ := fun k => isingDispersion J h ((2 * k + 1) * π / N) with he
  have hmode : ∀ k, modeEnergy J h 1 N k = e k := fun k => by
    have hq : closingMomentum 1 N k = (2 * k + 1) * π / N := by rw [closingMomentum, Nat.cast_one]
    rw [modeEnergy, ite_eq_right, hq]
    intro h1
    refine cos_antiMomentum_ne_one k ?_
    rw [antiMomentum_eq, ← Complex.exp_ofReal_mul_I_re, ← closingPhase, h1, Complex.one_re]
  have hZ : Canonical.partitionFunction
        (isHermitian_fockHamiltonian (J := fun _ : Fin N => J) (h := fun _ => h) 1).eigenvalues
          T⁻¹ = ∏ k, 2 * cosh (e k / (2 * T)) := by
    rw [Canonical.partitionFunction, sum_eigenvalues_eq_of_basis _ b _ hb
      fun x => exp (-T⁻¹ * x)]
    have h2 : ∀ k, 2 * cosh (e k / (2 * T))
        = exp (-(e k / (2 * T))) + exp (e k / (2 * T)) := fun k => by
      rw [cosh_eq]
      ring
    simp only [h2, Fintype.prod_add, hmode]
    refine sum_congr rfl fun S _ => ?_
    rw [← exp_sum, ← exp_sum, ← exp_add]
    congr 1
    rw [← sum_add_sum_compl S e, sum_neg_distrib, ← sum_div, ← sum_div]
    ring
  rw [Canonical.freeEnergy, hZ, log_prod fun k _ => (mul_pos two_pos (cosh_pos _)).ne']

private theorem abs_re_form_le {m : Type*} [Fintype m] [DecidableEq m] {P : Matrix m m ℂ}
    (hP : P.IsHermitian) (hP2 : P * P = 1) (v : m → ℂ) :
    |(star v ⬝ᵥ (P *ᵥ v)).re| ≤ (star v ⬝ᵥ v).re := by
  have hPP : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, hP.eq, ← dotProduct_mulVec, mulVec_mulVec, hP2, one_mulVec]
  have hPv : star (P *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (P *ᵥ v) := by
    rw [star_mulVec, hP.eq, ← dotProduct_mulVec]
  have h1 := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (v - P *ᵥ v))).1
  have h2 := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (v + P *ᵥ v))).1
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hPP, hPv] at h1
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, hPP, hPv] at h2
  simp only [Complex.sub_re, Complex.add_re] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- The open chain is similar to the quadratic Hamiltonian without the closing bond. -/
private theorem freeEnergy_open_eq (J h : ℝ) (s : ℕ) (T : ℝ) :
    chainFreeEnergy (N := N) (openCouplings J) (fun _ => h) T
      = Canonical.freeEnergy (isHermitian_fockHamiltonian
          (J := openCouplings (N := N) J) (h := fun _ => h) s).eigenvalues T := by
  have h2 : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  let W : (Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ)ˣ :=
    ⟨charMatrix N, (2 ^ N : ℂ)⁻¹ • charMatrix N,
      by rw [Matrix.mul_smul, charMatrix_mul_self, inv_smul_smul₀ h2],
      by rw [Matrix.smul_mul, charMatrix_mul_self, inv_smul_smul₀ h2]⟩
  have hsim : fockHamiltonian (openCouplings J) (fun _ => h) s * W.val
      = W.val * (chainHamiltonian (openCouplings (N := N) J) (fun _ => h)).map Complex.ofReal := by
    refine Matrix.ext_of_mulVec_single fun T => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact fockHamiltonian_mulVec_charMatrix_of_open
      (fun j hj => by simp [openCouplings, hj]) s _
  have hsum := sum_eigenvalues_eq_of_mul_eq
    (isHermitian_fockHamiltonian (J := openCouplings (N := N) J) (h := fun _ => h) s)
    (isHermitian_map_chainHamiltonian (openCouplings J) (fun _ => h)) W hsim
    (fun x => exp (-T⁻¹ * x))
  unfold chainFreeEnergy Canonical.freeEnergy Canonical.partitionFunction
  rw [hsum]

/-- The free energies of the open chain and of the antiperiodic Fock Hamiltonian differ by at most
`J`. -/
private theorem abs_openFreeEnergy_sub_le (hJ : 0 < J) (hh : 0 ≤ h) {T : ℝ} (hT : 0 < T) :
    |chainFreeEnergy (N := N) (openCouplings J) (fun _ => h) T
      - (-T * ∑ k : Fin N,
          log (2 * cosh (isingDispersion J h ((2 * k + 1) * π / N) / (2 * T))))| ≤ J := by
  rw [freeEnergy_open_eq J h 1, ← freeEnergy_antiperiodic hJ hh]
  refine abs_freeEnergy_sub_le _ _ hT fun v => ?_
  set P := pairTerm majorana (rowPairs N) (closingSign 1) (-1 : Fin N) with hP
  have hdiff : fockHamiltonian (openCouplings J) (fun _ => h) 1
      - fockHamiltonian (fun _ : Fin N => J) (fun _ => h) 1 = (J : ℂ) • P := by
    have hsum : ∀ j : Fin N,
        (J : ℂ) • pairTerm majorana (rowPairs N) (closingSign 1) j
          - (openCouplings J j : ℂ) • pairTerm majorana (rowPairs N) (closingSign 1) j
        = if j = -1 then (J : ℂ) • P else 0 := by
      intro j
      simp only [openCouplings, add_eq_zero_iff_eq_neg]
      split_ifs with hj
      · rw [Complex.ofReal_zero, zero_smul, sub_zero, hj]
      · rw [sub_self]
    rw [fockHamiltonian, fockHamiltonian, sub_sub_sub_cancel_right, neg_sub_neg,
      ← sum_sub_distrib]
    simp only [hsum, sum_ite_eq', mem_univ, ite_true]
  rw [← Complex.sub_re, ← dotProduct_sub, ← sub_mulVec, hdiff, smul_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos hJ]
  exact mul_le_mul_of_nonneg_left (abs_re_form_le
    (isHermitian_pairTerm isCliffordFamily_majorana _)
    (pairTerm_mul_self isCliffordFamily_majorana (closingSign_mul_self 1) _) v) hJ.le

/-- The free energies of the ring and of the open chain differ by at most `J`. -/
private theorem abs_ringFreeEnergy_sub_open_le (J h : ℝ) {T : ℝ} (hT : 0 < T) :
    |chainFreeEnergy (N := N) (fun _ => J) (fun _ => h) T
      - chainFreeEnergy (N := N) (openCouplings J) (fun _ => h) T| ≤ |J| := by
  refine abs_freeEnergy_sub_le _ _ hT fun v => ?_
  have hform : ∀ J' : Fin N → ℝ,
      (star v ⬝ᵥ ((chainHamiltonian J' (fun _ => h)).map Complex.ofReal *ᵥ v)).re
        = ∑ S, bondEnergy J' S * Complex.normSq (v S)
          - ∑ S, ∑ j : Fin N, h * (starRingEnd ℂ (v S) * v (flipSite j S)).re := by
    intro J'
    rw [dotProduct, Complex.re_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    have := chainHamiltonian_map_mulVec (J := J') (h := fun _ => h) Complex.ofRealHom v S
    simp only [Complex.ofRealHom_eq_coe] at this
    change (starRingEnd ℂ (v S) * _).re = _
    rw [show (chainHamiltonian J' fun _ => h).map Complex.ofReal
      = (chainHamiltonian J' fun _ => h).map Complex.ofRealHom from rfl, this, mul_sub,
      Complex.sub_re, mul_sum, Complex.re_sum]
    congr 1
    · rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    · exact sum_congr rfl fun j _ => by rw [mul_left_comm, Complex.re_ofReal_mul]
  have hnorm : (star v ⬝ᵥ v).re = ∑ S, Complex.normSq (v S) := by
    rw [dotProduct, Complex.re_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hbond : ∀ S : Finset (Fin N),
      |bondEnergy (fun _ => J) S - bondEnergy (openCouplings J) S| ≤ |J| := by
    intro S
    have h1 : bondEnergy (fun _ => J) S - bondEnergy (openCouplings J) S
        = ∑ j : Fin N, (openCouplings J j - J) * (rowSpin S j * rowSpin S (j + 1)) := by
      rw [bondEnergy, bondEnergy, neg_sub_neg, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => (sub_mul _ _ _).symm
    rw [h1, ← sum_abs_openCouplings_sub (N := N) J]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have h2 : |rowSpin S j * rowSpin S (j + 1)| = 1 := by
      unfold rowSpin
      split_ifs <;> norm_num
    rw [abs_mul, h2, mul_one]
  rw [hform, hform, hnorm, sub_sub_sub_cancel_right, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hbond S) (Complex.normSq_nonneg _)

private theorem tendsto_div_of_abs_sub_le {F G : ℕ → ℝ} {l C : ℝ}
    (hG : Tendsto (fun N : ℕ => G N / (N + 1 : ℕ)) atTop (𝓝 l)) (h : ∀ N, |F N - G N| ≤ C) :
    Tendsto (fun N : ℕ => F N / (N + 1 : ℕ)) atTop (𝓝 l) := by
  have hd : Tendsto (fun N : ℕ => F N / (N + 1 : ℕ) - G N / (N + 1 : ℕ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => C * (1 / ((N : ℝ) + 1))) (fun N => ?_) ?_
    · rw [Real.norm_eq_abs, ← sub_div, abs_div, Nat.abs_cast, mul_one_div, ← Nat.cast_add_one]
      exact div_le_div_of_nonneg_right (h N) (Nat.cast_nonneg _)
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  simpa using hd.add hG

/-- **The free energy per site of the open chain** tends to `f(T, h)`. -/
theorem tendsto_openFreeEnergy_div (hJ : 0 < J) (hh : 0 ≤ h) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun N : ℕ => chainFreeEnergy (N := N + 1) (openCouplings J) (fun _ => h) T
      / (N + 1 : ℕ)) atTop (𝓝 (isingFreeEnergyDensity J h T)) := by
  refine tendsto_div_of_abs_sub_le (C := J) ?_
    fun N => abs_openFreeEnergy_sub_le (N := N + 1) hJ hh hT
  have hcont : Continuous fun c : ℝ =>
      log (2 * cosh (√(J ^ 2 + h ^ 2 - 2 * J * h * c) / T)) :=
    Continuous.log (by fun_prop) fun c => (mul_pos two_pos (cosh_pos _)).ne'
  have h1 := ((tendsto_antiMomentum_mean hcont).comp (tendsto_add_atTop_nat 1)).const_mul (-T)
  have hlim : -T * ((∫ q in (0 : ℝ)..π,
        log (2 * cosh (√(J ^ 2 + h ^ 2 - 2 * J * h * cos q) / T))) / π)
      = isingFreeEnergyDensity J h T := by
    rw [isingFreeEnergyDensity]
    ring
  rw [hlim] at h1
  refine h1.congr fun N => ?_
  rw [Function.comp_apply, mul_div_assoc]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [isingDispersion, mul_div_mul_left _ _ two_ne_zero]

/-- **The free energy per site of the ring** tends to `f(T, h)`. -/
theorem tendsto_ringFreeEnergy_div (hJ : 0 < J) (hh : 0 ≤ h) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun N : ℕ => chainFreeEnergy (N := N + 1) (fun _ => J) (fun _ => h) T
      / (N + 1 : ℕ)) atTop (𝓝 (isingFreeEnergyDensity J h T)) :=
  tendsto_div_of_abs_sub_le (C := |J|) (tendsto_openFreeEnergy_div hJ hh hT)
    fun N => abs_ringFreeEnergy_sub_open_le (N := N + 1) J h hT

/-- The entire function `∑ w^n / (2n)!`, which is `cosh √w`. -/
private noncomputable def coshSqrt (w : ℂ) : ℂ := ∑' n : ℕ, w ^ n / (2 * n).factorial

private theorem differentiable_coshSqrt : Differentiable ℂ coshSqrt := by
  intro w
  set R : ℝ := ‖w‖ + 1 with hR
  have h : DifferentiableOn ℂ coshSqrt (Metric.ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun n => R ^ n / n.factorial)
      (Real.summable_pow_div_factorial R) (fun n => ?_) Metric.isOpen_ball fun n z hz => ?_
    · exact ((differentiable_pow n).div_const _).differentiableOn
    · rw [norm_div, norm_pow, Complex.norm_natCast]
      rw [mem_ball_zero_iff] at hz
      refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hz.le n)
        (by positivity) ?_
      exact_mod_cast Nat.factorial_le (by omega : n ≤ 2 * n)
  refine h.differentiableAt (Metric.isOpen_ball.mem_nhds ?_)
  rw [mem_ball_zero_iff, hR]
  exact lt_add_one _

private theorem coshSqrt_sq (x : ℝ) : coshSqrt ((x : ℂ) ^ 2) = (cosh x : ℂ) := by
  rw [Complex.ofReal_cosh, coshSqrt, ← (Complex.hasSum_cosh (x : ℂ)).tsum_eq]
  exact tsum_congr fun n => by rw [pow_mul]

/-- **No phase transition at positive temperature**: the free energy per site is real analytic in
the field. -/
theorem analyticAt_isingFreeEnergyDensity (J h T : ℝ) :
    AnalyticAt ℝ (fun h => isingFreeEnergyDensity J h T) h := by
  set U : ℂ → ℝ → ℂ := fun z q =>
    ((z - (J * cos q : ℝ)) ^ 2 + ((J * sin q : ℝ) : ℂ) ^ 2) / (T : ℂ) ^ 2 with hU
  set g : ℂ → ℂ := fun w => Complex.log (2 * coshSqrt w) with hg
  set s : Set ℂ := {w | 0 < (coshSqrt w).re} with hs
  have hre : ∀ x : ℝ, ∀ q : ℝ, U x q =
      ((√(J ^ 2 + x ^ 2 - 2 * J * x * cos q) / T : ℝ) : ℂ) ^ 2 := by
    intro x q
    have h0 : 0 ≤ J ^ 2 + x ^ 2 - 2 * J * x * cos q := by
      have h1 : J ^ 2 + x ^ 2 - 2 * J * x * cos q = (x - J * cos q) ^ 2 + (J * sin q) ^ 2 := by
        linear_combination -(J ^ 2) * sin_sq_add_cos_sq q
      rw [h1]
      positivity
    have h2 : (x - J * cos q) ^ 2 + (J * sin q) ^ 2
        = √(J ^ 2 + x ^ 2 - 2 * J * x * cos q) ^ 2 := by
      rw [sq_sqrt h0]
      linear_combination J ^ 2 * sin_sq_add_cos_sq q
    have h3 := congrArg (fun y : ℝ => (y : ℂ) / (T : ℂ) ^ 2) h2
    rw [Complex.ofReal_div, div_pow]
    simpa only [hU, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_sub] using h3
  have hsopen : IsOpen s :=
    isOpen_lt continuous_const (Complex.continuous_re.comp differentiable_coshSqrt.continuous)
  have hgd : DifferentiableOn ℂ g s := by
    intro w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.clog ((differentiable_coshSqrt w).const_mul 2) ?_
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    exact mul_pos two_pos hw
  have h1 := analyticAt_re_intervalIntegral_comp (U := U) (g := g) (s := s) (a := 0) (b := π)
    (x₀ := h) (by
      rw [hU]
      unfold Function.uncurry
      fun_prop)
    (fun q => by
      rw [hU]
      exact (((differentiable_id.sub_const _).pow 2).add_const _).div_const _) hsopen hgd
    (fun q _ => by
      rw [hs, Set.mem_ofPred_eq, hre, coshSqrt_sq, Complex.ofReal_re]
      exact cosh_pos _)
  refine (analyticAt_const (v := -(T / π))).mul h1 |>.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply, isingFreeEnergyDensity]
  congr 1
  refine intervalIntegral.integral_congr fun q _ => ?_
  have h2 : (2 : ℂ) * (cosh (√(J ^ 2 + x ^ 2 - 2 * J * x * cos q) / T) : ℂ)
      = ((2 * cosh (√(J ^ 2 + x ^ 2 - 2 * J * x * cos q) / T) : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [hg, hre, coshSqrt_sq, h2, Complex.log_ofReal_re]

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
