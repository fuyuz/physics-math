module

public import Mathlib.MeasureTheory.Integral.Pi
public import PhysicsMath.CondensedMatter.Superconductivity.FirstVariation
public import PhysicsMath.CondensedMatter.Superconductivity.Homogeneous
public import PhysicsMath.CondensedMatter.Superconductivity.London
public import PhysicsMath.Mathematics.OscillatorTrial

/-!
# The lowest Landau level and the upper critical field

The lower bound of the kinetic energy in a uniform magnetic field, and the normal state above the
upper critical field. See `CriticalField.lean`.
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff ComplexConjugate

namespace PhysicsMath.CondensedMatter.Superconductivity

variable {M : Material} {ψ : Space → ℂ} {A : Space → Space} {B : Space}

/-- The part of the free energy that depends on the order parameter. -/
noncomputable def orderEnergy (M : Material) (ψ : Space → ℂ) (A : Space → Space) : ℝ :=
  ∫ x, (bulkFreeEnergy M.α M.β (ψ x) + (∑ i, ‖kineticMomentum M A ψ i x‖ ^ 2) / (2 * M.m))

/-- The free energy density exceeds that of the normal state with the same `A` by the integrand of
`orderEnergy`. -/
theorem freeEnergyDensity_sub_normal (x : Space) :
    freeEnergyDensity M ψ A x - freeEnergyDensity M (fun _ => 0) A x
      = bulkFreeEnergy M.α M.β (ψ x)
        + (∑ i, ‖kineticMomentum M A ψ i x‖ ^ 2) / (2 * M.m) := by
  have h : ∀ i, kineticMomentum M A (fun _ => 0) i x = 0 := fun i => by simp [kineticMomentum]
  simp only [freeEnergyDensity, bulkFreeEnergy, h, norm_zero, zero_pow two_ne_zero,
    zero_pow four_ne_zero, Finset.sum_const_zero, mul_zero, zero_div, add_zero, zero_add]
  ring

/-! ### The lowest Landau level -/

/-- **The commutator of the kinetic momenta**: `[Π_i, Π_k] = iħq (∂_i A_k - ∂_k A_i)`. -/
theorem kineticMomentum_comm (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A) (i k : Fin 3)
    (x : Space) :
    kineticMomentum M A (kineticMomentum M A ψ k) i x
        - kineticMomentum M A (kineticMomentum M A ψ i) k x
      = Complex.I * M.ħ * M.q
        * (partialDeriv i (fun y => A y k) x - partialDeriv k (fun y => A y i) x : ℝ) * ψ x := by
  have hd : ∀ i k : Fin 3, partialDeriv i (kineticMomentum M A ψ k) x
      = -(Complex.I * M.ħ) * partialDeriv i (partialDeriv k ψ) x
        - (M.q : ℂ) * ((A x k : ℂ) * partialDeriv i ψ x
          + ψ x * (partialDeriv i (fun y => A y k) x : ℝ)) := by
    intro i k
    have h1 : HasFDerivAt (partialDeriv k ψ) (fderiv ℝ (partialDeriv k ψ) x) x :=
      ((contDiff_partialDeriv (n := 1) hψ).differentiable one_ne_zero x).hasFDerivAt
    have h2 : HasFDerivAt (fun y => ((M.q * A y k : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (M.q • fderiv ℝ (fun y => A y k) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x
        (((contDiff_pi.1 hA k).differentiable one_ne_zero x).hasFDerivAt.const_mul M.q)
    have h := (h1.const_mul (-(Complex.I * M.ħ))).sub
      (h2.mul (hψ.differentiable two_ne_zero x).hasFDerivAt)
    have he : kineticMomentum M A ψ k = (fun y => -(Complex.I * M.ħ) * partialDeriv k ψ y)
        - (fun y => ((M.q * A y k : ℝ) : ℂ)) * ψ := by
      funext y
      rw [Pi.sub_apply, Pi.mul_apply, kineticMomentum]
    rw [partialDeriv, he, h.fderiv]
    simp only [partialDeriv, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    push_cast
    ring
  have h : ∀ i k : Fin 3, kineticMomentum M A (kineticMomentum M A ψ k) i x
      = -(Complex.I * M.ħ) * partialDeriv i (kineticMomentum M A ψ k) x
        - ((M.q * A x i : ℝ) : ℂ) * kineticMomentum M A ψ k x := fun i k => by
    rw [kineticMomentum]
  rw [h i k, h k i, hd, hd, partialDeriv_comm hψ k i]
  simp only [kineticMomentum]
  push_cast
  ring

/-- In a uniform field the two kinetic momenta of the order parameter have the overlap
`Im ∫ conj (Π_i ψ) Π_k ψ = (ħq/2) F_ik ∫ |ψ|²` with `F_ik = ∂_i A_k - ∂_k A_i`. -/
private theorem integral_im_conj_kineticMomentum_mul (hψ : ContDiff ℝ 2 ψ)
    (hs : HasCompactSupport ψ) (hA : ContDiff ℝ 1 A) (hB : ∀ x, curl A x = B) (i k : Fin 3) :
    ∫ x, (conj (kineticMomentum M A ψ i x) * kineticMomentum M A ψ k x).im
      = M.ħ * M.q / 2 * (partialDeriv i (fun y => A y k) 0
        - partialDeriv k (fun y => A y i) 0) * ∫ x, ‖ψ x‖ ^ 2 := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le one_le_two
  have hP : ∀ i, ContDiff ℝ 1 (kineticMomentum M A ψ i) := fun i =>
    contDiff_kineticMomentum hA (by norm_num [hψ]) i
  have hPs : ∀ i, HasCompactSupport (kineticMomentum M A ψ i) := fun i =>
    hasCompactSupport_kineticMomentum hs i
  have hPPc : ∀ i k, Continuous (kineticMomentum M A (kineticMomentum M A ψ k) i) := fun i k =>
    (contDiff_kineticMomentum (n := 0) (hA.of_le zero_le_one) (by simpa using hP k) i).continuous
  have hIc : ∀ i k, Integrable fun x =>
      conj (kineticMomentum M A ψ i x) * kineticMomentum M A ψ k x := fun i k =>
    ((Complex.continuous_conj.comp (hP i).continuous).mul
      (hP k).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_conj (hPs i)).mul_right
  have hI2 : ∀ i k, Integrable fun x =>
      conj (ψ x) * kineticMomentum M A (kineticMomentum M A ψ k) i x := fun i k =>
    ((Complex.continuous_conj.comp hψ.continuous).mul
      (hPPc i k)).integrable_of_hasCompactSupport (hasCompactSupport_conj hs).mul_right
  set N : ℝ := ∫ x, ‖ψ x‖ ^ 2 with hN
  set F : ℝ := partialDeriv i (fun y => A y k) 0 - partialDeriv k (fun y => A y i) 0 with hF
  have hconst : ∀ x, partialDeriv i (fun y => A y k) x - partialDeriv k (fun y => A y i) x
      = F := by
    have hc : ∀ x y : Space, ∀ j, curl A x j = curl A y j := fun x y j => by rw [hB, hB]
    intro x
    have h0 := hc x 0 0
    have h1 := hc x 0 1
    have h2 := hc x 0 2
    simp only [curl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    simp only [hF]
    fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith
  have hsym : ∀ i k : Fin 3,
      ∫ x, conj (kineticMomentum M A ψ i x) * kineticMomentum M A ψ k x
        = ∫ x, conj (ψ x) * kineticMomentum M A (kineticMomentum M A ψ k) i x := fun i k =>
    integral_conj_kineticMomentum_mul hA hψ1 hs (hP k) i
  have hdiff : (∫ x, conj (kineticMomentum M A ψ i x) * kineticMomentum M A ψ k x)
      - ∫ x, conj (kineticMomentum M A ψ k x) * kineticMomentum M A ψ i x
      = Complex.I * M.ħ * M.q * F * N := by
    rw [hsym i k, hsym k i, ← integral_sub (hI2 i k) (hI2 k i)]
    have h : (fun x => conj (ψ x) * kineticMomentum M A (kineticMomentum M A ψ k) i x
          - conj (ψ x) * kineticMomentum M A (kineticMomentum M A ψ i) k x)
        = fun x => Complex.I * M.ħ * M.q * F * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      funext x
      rw [← mul_sub, kineticMomentum_comm hψ hA, hconst, Complex.ofReal_pow,
        ← Complex.conj_mul']
      ring
    rw [h, integral_const_mul, integral_complex_ofReal]
  have hconj : ∫ x, conj (kineticMomentum M A ψ k x) * kineticMomentum M A ψ i x
      = conj (∫ x, conj (kineticMomentum M A ψ i x) * kineticMomentum M A ψ k x) := by
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_conj, mul_comm]
  have him := integral_im (hIc i k)
  simp only [RCLike.im_to_complex] at him
  rw [him]
  rw [hconj] at hdiff
  have h := congrArg Complex.im hdiff
  simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, zero_add,
    sub_zero] at h
  linear_combination h / 2

/-- **The lowest Landau level**: in a uniform field `B = ∇×A`, a compactly supported `C²` order
parameter has `ħ|q||B| ∫|ψ|² ≤ ∫ |(-iħ∇ - qA)ψ|²`, where `|B|` is the Euclidean length. -/
theorem le_integral_kineticEnergy (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ)
    (hA : ContDiff ℝ 1 A) (hB : ∀ x, curl A x = B) :
    M.ħ * |M.q| * radius B * ∫ x, ‖ψ x‖ ^ 2
      ≤ ∫ x, ∑ i, ‖kineticMomentum M A ψ i x‖ ^ 2 := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le one_le_two
  have hP : ∀ i, ContDiff ℝ 1 (kineticMomentum M A ψ i) := fun i =>
    contDiff_kineticMomentum hA (by norm_num [hψ]) i
  have hPs : ∀ i, HasCompactSupport (kineticMomentum M A ψ i) := fun i =>
    hasCompactSupport_kineticMomentum hs i
  have hPPc : ∀ i k, Continuous (kineticMomentum M A (kineticMomentum M A ψ k) i) := fun i k =>
    (contDiff_kineticMomentum (n := 0) (hA.of_le zero_le_one) (by simpa using hP k) i).continuous
  have hIn : ∀ i, Integrable fun x => ‖kineticMomentum M A ψ i x‖ ^ 2 := fun i =>
    integrable_norm_pow (hP i).continuous (hPs i) two_ne_zero
  have hIc : ∀ i k, Integrable fun x =>
      conj (kineticMomentum M A ψ i x) * kineticMomentum M A ψ k x := fun i k =>
    ((Complex.continuous_conj.comp (hP i).continuous).mul
      (hP k).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_conj (hPs i)).mul_right
  set N : ℝ := ∫ x, ‖ψ x‖ ^ 2 with hN
  have key := integral_im_conj_kineticMomentum_mul (M := M) hψ hs hA hB
  simp only [← hN] at key
  have hbound : ∀ n : Space, ∑ i, n i ^ 2 = 1 →
      M.ħ * M.q * (∑ i, n i * B i) * N ≤ ∫ x, ∑ i, ‖kineticMomentum M A ψ i x‖ ^ 2 := by
    intro n hn
    have hIm : ∀ i k, Integrable fun x =>
        (conj (kineticMomentum M A ψ i x) * kineticMomentum M A ψ k x).im := fun i k =>
      (hIc i k).im
    set g : Space → ℝ := fun x =>
      n 0 * (conj (kineticMomentum M A ψ 1 x) * kineticMomentum M A ψ 2 x).im
      + n 1 * (conj (kineticMomentum M A ψ 2 x) * kineticMomentum M A ψ 0 x).im
      + n 2 * (conj (kineticMomentum M A ψ 0 x) * kineticMomentum M A ψ 1 x).im with hg
    have J0 := (hIm 1 2).const_mul (n 0)
    have J1 := (hIm 2 0).const_mul (n 1)
    have J2 := (hIm 0 1).const_mul (n 2)
    have J01 : Integrable fun x =>
        n 0 * (conj (kineticMomentum M A ψ 1 x) * kineticMomentum M A ψ 2 x).im
        + n 1 * (conj (kineticMomentum M A ψ 2 x) * kineticMomentum M A ψ 0 x).im := J0.add J1
    have Ig : Integrable g := J01.add J2
    have hgv : ∫ x, g x = M.ħ * M.q / 2 * (∑ i, n i * B i) * N := by
      have hB0 := congrFun (hB 0) 0
      have hB1 := congrFun (hB 0) 1
      have hB2 := congrFun (hB 0) 2
      simp only [curl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hB0 hB1 hB2
      simp only [hg]
      rw [integral_add J01 J2, integral_add J0 J1, integral_const_mul, integral_const_mul,
        integral_const_mul, key, key, key, hB0, hB1, hB2, Fin.sum_univ_three]
      ring
    have h2 : ∫ x, 2 * g x ≤ ∫ x, ∑ i, ‖kineticMomentum M A ψ i x‖ ^ 2 := by
      refine integral_mono (Ig.const_mul 2) (integrable_finsetSum _ fun i _ => hIn i) fun x => ?_
      exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
        (abs_sum_im_le n hn fun i => kineticMomentum M A ψ i x)
    rw [integral_const_mul, hgv] at h2
    linear_combination h2
  rcases (radius_nonneg B).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, zero_mul]
    exact integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  -- the unit vector along `q B`
  set s : ℝ := |M.q| / M.q with hs'
  have hq := M.q_ne_zero
  have hs2 : s ^ 2 = 1 := by
    rw [hs', div_pow, sq_abs, div_self (pow_ne_zero 2 hq)]
  have hBB : ∑ i, B i ^ 2 = radius B ^ 2 := by rw [radius_sq, radiusSq]
  have h := hbound (fun i => s * B i / radius B) (by
    simp only [div_pow, mul_pow, hs2, one_mul, ← Finset.sum_div, hBB]
    exact div_self (pow_ne_zero 2 h0.ne'))
  have hdot : ∑ i, s * B i / radius B * B i = s * radius B := by
    have h1 : ∑ i, s * B i / radius B * B i = s / radius B * ∑ i, B i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hBB]
    field_simp
  have hqs : M.q * s = |M.q| := by
    rw [hs', mul_div_cancel₀ _ hq]
  rw [hdot] at h
  rw [← hqs]
  linear_combination h

/-! ### The upper critical field -/

/-- The upper critical field `H_c2 = 2m|α|/(ħ|q|)`. -/
noncomputable def upperCriticalField (M : Material) : ℝ :=
  2 * M.m * |M.α| / (M.ħ * |M.q|)

/-- **The normal state is stable above `H_c2`**: for a uniform field with `|B| ≥ H_c2` the part of
the free energy that depends on `ψ` is nonnegative, and zero only for `ψ = 0`. -/
theorem normal_state_stable (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ)
    (hA : ContDiff ℝ 1 A) (hB : ∀ x, curl A x = B) (h : upperCriticalField M ≤ radius B) :
    0 ≤ orderEnergy M ψ A ∧ (orderEnergy M ψ A = 0 ↔ ψ = 0) := by
  have hm := M.m_pos
  have hβ := M.β_pos
  have hc : 0 < M.ħ * |M.q| := mul_pos M.ħ_pos (abs_pos.2 M.q_ne_zero)
  have hP : ∀ i, ContDiff ℝ 1 (kineticMomentum M A ψ i) := fun i =>
    contDiff_kineticMomentum hA (by norm_num [hψ]) i
  have hI2 : Integrable fun x => ‖ψ x‖ ^ 2 := integrable_norm_pow hψ.continuous hs two_ne_zero
  have hI4 : Integrable fun x => ‖ψ x‖ ^ 4 := integrable_norm_pow hψ.continuous hs four_ne_zero
  have hIK : Integrable fun x => ∑ i, ‖kineticMomentum M A ψ i x‖ ^ 2 :=
    integrable_finsetSum _ fun i _ => integrable_norm_pow (hP i).continuous
      (hasCompactSupport_kineticMomentum hs i) two_ne_zero
  have hsplit : orderEnergy M ψ A = M.α * (∫ x, ‖ψ x‖ ^ 2) + M.β / 2 * (∫ x, ‖ψ x‖ ^ 4)
      + (∫ x, ∑ i, ‖kineticMomentum M A ψ i x‖ ^ 2) / (2 * M.m) := by
    have J1 := hI2.const_mul M.α
    have J2 := hI4.const_mul (M.β / 2)
    have J12 : Integrable fun x => M.α * ‖ψ x‖ ^ 2 + M.β / 2 * ‖ψ x‖ ^ 4 := J1.add J2
    have J3 := hIK.div_const (2 * M.m)
    simp only [orderEnergy, bulkFreeEnergy]
    rw [integral_add J12 J3, integral_add J1 J2, integral_const_mul, integral_const_mul,
      integral_div]
  have hll := le_integral_kineticEnergy (M := M) hψ hs hA hB
  have hfield : 2 * M.m * |M.α| ≤ M.ħ * |M.q| * radius B := by
    rw [mul_comm _ (radius B)]
    exact (div_le_iff₀ hc).1 h
  set N : ℝ := ∫ x, ‖ψ x‖ ^ 2 with hN
  set K : ℝ := ∫ x, ∑ i, ‖kineticMomentum M A ψ i x‖ ^ 2 with hK
  have hN0 : 0 ≤ N := integral_nonneg fun x => sq_nonneg _
  have hF0 : 0 ≤ ∫ x, ‖ψ x‖ ^ 4 := integral_nonneg fun x => by positivity
  have hlin : 0 ≤ M.α * N + K / (2 * M.m) := by
    have h1 : -M.α * N ≤ K / (2 * M.m) := by
      rw [le_div_iff₀ (mul_pos two_pos hm)]
      have h2 := mul_le_mul_of_nonneg_right hfield hN0
      have h3 := mul_le_mul_of_nonneg_right (neg_le_abs M.α)
        (mul_nonneg (mul_nonneg zero_le_two hm.le) hN0)
      linarith
    linarith
  have hq : 0 ≤ M.β / 2 * ∫ x, ‖ψ x‖ ^ 4 := mul_nonneg (div_nonneg hβ.le zero_le_two) hF0
  refine ⟨by rw [hsplit]; linarith, fun h0 => ?_, fun h0 => ?_⟩
  · rw [hsplit] at h0
    have h4 : ∫ x, ‖ψ x‖ ^ 4 = 0 := by
      have : M.β / 2 * ∫ x, ‖ψ x‖ ^ 4 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (div_ne_zero hβ.ne' two_ne_zero)
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hI4).1 h4
    have hz : (fun x => ‖ψ x‖ ^ 4) = fun _ => 0 :=
      Measure.eq_of_ae_eq hae (hψ.continuous.norm.pow 4) continuous_const
    funext x
    exact norm_eq_zero.1 (eq_zero_of_pow_eq_zero (congrFun hz x))
  · have h1 : ∀ i x, kineticMomentum M A (0 : Space → ℂ) i x = 0 := fun i x => by
      have hz : partialDeriv i (0 : Space → ℂ) x = 0 := partialDeriv_const i 0 x
      rw [kineticMomentum, hz, Pi.zero_apply, mul_zero, mul_zero, sub_zero]
    simp [orderEnergy, bulkFreeEnergy, h0, h1]

end PhysicsMath.CondensedMatter.Superconductivity
