module

public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import PhysicsMath.CondensedMatter.AndersonLocalization.Basic
public import PhysicsMath.Mathematics.MatrixSiteMeasure
public import PhysicsMath.Mathematics.PiCoordinate
public import PhysicsMath.Mathematics.PoissonMeasureBound

/-!
# Spectral averaging and Wegner's bound

Let `μ_ω^x = ∑_n |ψ_n(x)|² δ_{E_n}` be the spectral measure of the site `x`. Averaged over the
potential at `x` alone, it has a bounded density:

`∫ μ_ω^x(B) dν(ω x) ≤ (R/λ) |B|`

for all values of the potential at the other sites. Summed over the sites this is Wegner's bound:
the expected number of eigenvalues in `B`, with multiplicity, is at most `(R/λ) |V| |B|`. The
density of states of a disordered crystal is bounded.

## Physical assumptions
As in `Basic`.

## Not covered
Lower bounds for the density of states, Minami's bound for two eigenvalues, the limit of the
density of states for an infinite crystal.

## Main definitions
- `spectralMeasure M lam ω x`: `μ_ω^x`
- `spectralKernel M lam x`: the same as a kernel, that is, measurably in `ω`

## Main results
- `lintegral_spectralMeasure_update_le`: spectral averaging
- `wegner`: Wegner's bound

## References
- F. Wegner, *Bounds on the density of states in disordered systems*, Z. Phys. B **44**, 9 (1981)
- M. Aizenman, S. Warzel, *Random Operators*, Graduate Studies in Mathematics 168, AMS (2015),
  ch. 4
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.AndersonLocalization

open Matrix Complex MeasureTheory ProbabilityTheory
open PhysicsMath.Mathematics
open scoped ENNReal Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ} (M : Hopping V D) (lam : ℝ)

/-- The **spectral measure** `∑_n |ψ_n(x)|² δ_{E_n}` of the site `x`: the distribution of the
energy of an electron that is at `x`. -/
noncomputable def spectralMeasure (ω : V → ℝ) (x : V) : Measure ℝ :=
  siteMeasure (isHermitian_hamiltonian M lam ω) x

instance (ω : V → ℝ) (x : V) : IsProbabilityMeasure (spectralMeasure M lam ω x) :=
  inferInstanceAs (IsProbabilityMeasure (siteMeasure _ x))

theorem measurable_spectralMeasure (x : V) :
    Measurable fun ω => spectralMeasure M lam ω x :=
  measurable_siteMeasure (continuous_hamiltonian M lam) (isHermitian_hamiltonian M lam) x

/-- The spectral measure of a site, measurably in the potential. -/
noncomputable def spectralKernel (x : V) : Kernel (V → ℝ) ℝ :=
  ⟨fun ω => spectralMeasure M lam ω x, measurable_spectralMeasure M lam x⟩

instance (x : V) : IsMarkovKernel (spectralKernel M lam x) :=
  ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (spectralMeasure M lam ω x))⟩

/-- **Spectral averaging**: averaged over the potential at `x`, the spectral measure of `x` has a
density at most `R/λ`, whatever the potential at the other sites. -/
theorem lintegral_spectralMeasure_update_le (P : Disorder) (hlam : 0 < lam) (ω : V → ℝ) (x : V)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ v, spectralMeasure M lam (Function.update ω x v) x B ∂P.ν
      ≤ ENNReal.ofReal (P.R / lam) * volume B := by
  have hμ : Measurable fun v => spectralMeasure M lam (Function.update ω x v) x :=
    (measurable_spectralMeasure M lam x).comp (measurable_update ω)
  set m : Measure ℝ := P.ν.bind fun v => spectralMeasure M lam (Function.update ω x v) x with hm
  have hmfin : IsFiniteMeasure m := by
    refine ⟨?_⟩
    rw [hm, Measure.bind_apply MeasurableSet.univ hμ.aemeasurable]
    simp only [measure_univ, lintegral_const, mul_one]
    exact ENNReal.one_lt_top
  have hmB : m B = ∫⁻ v, spectralMeasure M lam (Function.update ω x v) x B ∂P.ν :=
    Measure.bind_apply hB hμ.aemeasurable
  rw [← hmB]
  refine measure_le_of_lintegral_poisson_le ENNReal.ofReal_ne_top (fun E η hη => ?_) B
  -- the diagonal element of the Green function as a function of the potential at `x`
  set z : ℂ := E + η * I with hz
  have hzim : z.im = η := by simp [hz]
  have hzre : z.re = E := by simp [hz]
  have hz0 : 0 < z.im := hzim ▸ hη
  set β : ℂ := z - M.T x x + selfEnergy M lam ω Finset.univ z x with hβ
  have hG : ∀ v : ℝ, green M lam (Function.update ω x v) Finset.univ z x x
      = (((lam * v : ℝ) : ℂ) - β)⁻¹ := by
    intro v
    have h := green_diag_mul M lam (Function.update ω x v) hz0.ne' (Finset.mem_univ x)
    rw [selfEnergy_update, Function.update_self] at h
    have hden : ((lam * v : ℝ) : ℂ) + M.T x x - z - selfEnergy M lam ω Finset.univ z x
        = ((lam * v : ℝ) : ℂ) - β := by
      rw [hβ]
      ring
    rw [hden] at h
    exact eq_inv_of_mul_eq_one_left h
  have hβim : 0 < β.im := by
    have h : 0 < (green M lam (Function.update ω x 0) Finset.univ z x x).im :=
      im_restrictedResolvent_diag (isHermitian_hamiltonian M lam _) hz0 (Finset.mem_univ x)
    rw [hG, mul_zero, ofReal_zero, zero_sub, inv_im, neg_im, neg_neg] at h
    exact pos_of_mul_pos_left h (inv_nonneg.2 (normSq_nonneg _))
  have hpoisson : ∀ v : ℝ,
      ∫⁻ E', ENNReal.ofReal (η / ((E - E') ^ 2 + η ^ 2))
          ∂spectralMeasure M lam (Function.update ω x v) x
        = ENNReal.ofReal (β.im / ((lam * v - β.re) ^ 2 + β.im ^ 2)) := by
    intro v
    have h := im_inverse_sub_apply (isHermitian_hamiltonian M lam (Function.update ω x v)) hz0 x
    have hres : (hamiltonian M lam (Function.update ω x v) - z • (1 : Matrix V V ℂ))⁻¹ x x
        = green M lam (Function.update ω x v) Finset.univ z x x := by
      rw [green, restrictedResolvent_of_mem (Finset.mem_univ x) (Finset.mem_univ x),
        restrictedMatrix_univ]
    rw [hres, hG, hzim, hzre] at h
    have him : (((lam * v : ℝ) : ℂ) - β)⁻¹.im = β.im / ((lam * v - β.re) ^ 2 + β.im ^ 2) := by
      rw [inv_im, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, zero_sub, neg_neg]
      ring_nf
    rw [him] at h
    refine (lintegral_congr fun E' => ?_).trans h
    rw [sub_sq_comm]
  have hkernel : ∫⁻ v, ENNReal.ofReal (β.im / ((lam * v - β.re) ^ 2 + β.im ^ 2))
      = ENNReal.ofReal (Real.pi / lam) := by
    have h : ∀ v : ℝ, ENNReal.ofReal (β.im / ((lam * v - β.re) ^ 2 + β.im ^ 2))
        = ENNReal.ofReal lam⁻¹ * ENNReal.ofReal
          ((β.im / lam) / ((v - β.re / lam) ^ 2 + (β.im / lam) ^ 2)) := by
      intro v
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hlam.le)]
      congr 1
      have hden : (lam * v - β.re) ^ 2 + β.im ^ 2 ≠ 0 :=
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hβim 2)).ne'
      have hsq : (v - β.re / lam) ^ 2 + (β.im / lam) ^ 2
          = ((lam * v - β.re) ^ 2 + β.im ^ 2) / lam ^ 2 := by
        field_simp
      rw [hsq]
      field_simp
    simp only [h]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_poisson_kernel _ (div_pos hβim hlam), ← ENNReal.ofReal_mul (inv_nonneg.2 hlam.le),
      inv_mul_eq_div]
  have hPm : Measurable fun E' : ℝ => ENNReal.ofReal (η / ((E - E') ^ 2 + η ^ 2)) := by
    fun_prop
  rw [hm, Measure.lintegral_bind hμ.aemeasurable hPm.aemeasurable]
  simp only [hpoisson]
  refine (lintegral_mono' P.le_volume le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, hkernel, smul_eq_mul, ← ENNReal.ofReal_mul P.R_pos.le,
    ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  ring

/-- Integrating a function that does not depend on the potential at `x` against the averaged
spectral measure of `x`: `E ∫ h(ω, E) dμ_ω^x(E) ≤ (R/λ) ∫ E h(ω, E) dE`. -/
theorem lintegral_lintegral_spectralMeasure_le (P : Disorder) (hlam : 0 < lam) (x : V)
    {h : (V → ℝ) → ℝ → ℝ≥0∞} (hh : Measurable (Function.uncurry h))
    (hx : ∀ ω v, h (Function.update ω x v) = h ω) :
    ∫⁻ ω, ∫⁻ E, h ω E ∂spectralMeasure M lam ω x ∂P.measure V
      ≤ ENNReal.ofReal (P.R / lam) * ∫⁻ ω, (∫⁻ E, h ω E) ∂P.measure V := by
  have hF : Measurable fun ω => ∫⁻ E, h ω E ∂spectralMeasure M lam ω x :=
    Measurable.lintegral_kernel_prod_right (κ := spectralKernel M lam x) hh
  have hH : Measurable fun ω => ∫⁻ E, h ω E := hh.lintegral_prod_right'
  rw [Disorder.measure, lintegral_pi_update x hF, ← lintegral_const_mul _ hH]
  refine lintegral_mono fun ω => ?_
  have hω : Measurable (h ω) := hh.comp measurable_prodMk_left
  have hμ : Measurable fun v => spectralMeasure M lam (Function.update ω x v) x :=
    (measurable_spectralMeasure M lam x).comp (measurable_update ω)
  set m : Measure ℝ := P.ν.bind fun v => spectralMeasure M lam (Function.update ω x v) x with hm
  have hle : m ≤ ENNReal.ofReal (P.R / lam) • volume := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [hm, Measure.bind_apply hB hμ.aemeasurable, _root_.smul_apply, smul_eq_mul]
    exact lintegral_spectralMeasure_update_le M lam P hlam ω x hB
  calc ∫⁻ v, ∫⁻ E, h (Function.update ω x v) E
          ∂spectralMeasure M lam (Function.update ω x v) x ∂P.ν
      = ∫⁻ E, h ω E ∂m := by
        simp only [hx]
        rw [hm, Measure.lintegral_bind hμ.aemeasurable hω.aemeasurable]
    _ ≤ ∫⁻ E, h ω E ∂(ENNReal.ofReal (P.R / lam) • volume) := lintegral_mono' hle le_rfl
    _ = ENNReal.ofReal (P.R / lam) * ∫⁻ E, h ω E := by rw [lintegral_smul_measure, smul_eq_mul]

/-- The number of eigenvalues in `B`, with multiplicity, is the sum of the spectral measures. -/
theorem card_eigenvalues_mem (ω : V → ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    [DecidablePred (· ∈ B)] :
    ((Finset.univ.filter fun i => (isHermitian_hamiltonian M lam ω).eigenvalues i ∈ B).card
        : ℝ≥0∞) = ∑ x, spectralMeasure M lam ω x B := by
  have h : ∀ x, spectralMeasure M lam ω x B
      = ∑ i, ENNReal.ofReal (‖(isHermitian_hamiltonian M lam ω).eigenvectorBasis i x‖ ^ 2)
          * B.indicator 1 ((isHermitian_hamiltonian M lam ω).eigenvalues i) := by
    intro x
    rw [← lintegral_indicator_one hB, spectralMeasure, lintegral_siteMeasure]
  simp only [h]
  rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _,
    sum_norm_sq_eigenvectorBasis, ENNReal.ofReal_one, one_mul, Set.indicator_apply]
  split_ifs <;> simp

/-- **Wegner's bound**: the expected number of eigenvalues in `B`, with multiplicity, is at most
`(R/λ) |V| |B|`. The density of states is bounded. -/
theorem wegner (P : Disorder) (hlam : 0 < lam) {B : Set ℝ} (hB : MeasurableSet B)
    [DecidablePred (· ∈ B)] :
    ∫⁻ ω, ((Finset.univ.filter fun i =>
        (isHermitian_hamiltonian M lam ω).eigenvalues i ∈ B).card : ℝ≥0∞) ∂P.measure V
      ≤ ENNReal.ofReal (P.R / lam) * Fintype.card V * volume B := by
  have hm : ∀ x, Measurable fun ω => spectralMeasure M lam ω x B := fun x =>
    (Measure.measurable_coe hB).comp (measurable_spectralMeasure M lam x)
  simp only [card_eigenvalues_mem M lam _ hB]
  rw [lintegral_finsetSum _ fun x _ => hm x]
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (P.R / lam) * volume B)
    fun x _ => ?_).trans_eq ?_
  · rw [Disorder.measure, lintegral_pi_update x (hm x)]
    refine (lintegral_mono fun ω => lintegral_spectralMeasure_update_le M lam P hlam ω x hB
      ).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  · rw [Finset.card_univ, nsmul_eq_mul]
    ring

end PhysicsMath.CondensedMatter.AndersonLocalization
