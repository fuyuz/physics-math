module

public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.CondensedMatter.ChargePumps.MomentumEstimate
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.PropagatorParameter

/-!
# The charge transported by a slowly changing Hamiltonian with a crystal momentum

Independent electrons in one dimension: at each crystal momentum `k` the density matrix `ρ_k`
obeys the von Neumann equation with the Hamiltonian `K (k, 2π t / T)`, where `K (k, λ)` has the
period `2π` in `k`, and `K` has a group of levels, with projection `P`, that is separated from the
rest. At the time `0` the levels of the group are filled. The current in electrons per time is
`(1/ħ) ∫₀^{2π} dk/2π tr (ρ_k(t) ∂_k K)`. The charge transported while `λ` goes from `0` to `l` is,
up to an error of order `ħ / T`, `-(i/2π) ∫₀^{2π} ∫₀^l F dλ dk`, where
`F = tr (P [∂_k P, ∂_λ P])`: it depends only on the path of the Hamiltonian, not on the speed.

The space of states at one momentum is any finite-dimensional Hilbert space. `Basic.lean` applies
this to Bloch Hamiltonians.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian,
`LinearResponse.IsVonNeumannEvolution`. Independent electrons, translation invariance and zero
temperature at the start; the current `(1/ħ) tr (ρ ∂_k K)` of a momentum is an input, the same as
in `StatisticalMechanics/LinearResponse/HallResponse.lean`. The family `K` describes the system.

## Main results
- `exists_abs_transportedCharge_sub_le`: **adiabatic transport**

## Not covered
Interactions, disorder, finite temperature, boundaries of the sample, errors smaller than `ħ / T`
for a smooth switching on of the change.

## References
- D. J. Thouless, *Quantization of particle transport*, Phys. Rev. B **27**, 6083 (1983)
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real Topology

namespace PhysicsMath.CondensedMatter.ChargePumps

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.AdiabaticTheorem PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : ℝ × ℝ → Observable H} {P : ℝ × ℝ → H →L[ℂ] H}

/-! ### The crystal -/

/-- The integral over `k` and the parameter is continuous in `k`. -/
private theorem continuous_parameterIntegral (f : ℝ → ℝ → ℂ) (hf : Continuous (Function.uncurry f))
    (b : ℝ) : Continuous fun k => ∫ y in (0 : ℝ)..b, f k y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 b

/-- The integrand `tr (P ∂_k K)` of the displacement is continuous. -/
private theorem continuous_tr_mul_deriv_K [FiniteDimensional ℂ H] (h : IsSeparatedBands K P) :
    Continuous fun p : ℝ × ℝ => tr (P p * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) p (1, 0)) :=
  (traceCLM (H := H)).continuous.comp (h.contDiff_P.continuous.mul
    ((h.contDiff_K.continuous_fderiv two_ne_zero).clm_apply continuous_const))

private theorem continuous_operatorCurvature [FiniteDimensional ℂ H]
    (h : IsSeparatedBands K P) : Continuous (operatorCurvature P) := by
  have e : operatorCurvature P = fun q => -tr (P q * fderiv ℝ (interband P) q (0, 1)) :=
    funext fun q => by rw [tr_mul_deriv_interband h, neg_neg]
  rw [e]
  exact ((traceCLM (H := H)).continuous.comp (h.contDiff_P.continuous.mul
    (((contDiff_interband h).continuous_fderiv one_ne_zero).clm_apply continuous_const))).neg

/-- **The displacement along the path integrates to zero** over the momenta, by periodicity. -/
private theorem integral_tr_mul_deriv_K_eq_zero [FiniteDimensional ℂ H]
    (h : IsSeparatedBands K P) (hKp : ∀ q, K (q + (2 * π, 0)) = K q)
    (hPp : ∀ q, P (q + (2 * π, 0)) = P q) (l : ℝ) :
    ∫ k in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..l,
      tr (P (k, y) * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0)) = 0 := by
  have htrPK := continuous_tr_mul_deriv_K h
  rw [intervalIntegral_intervalIntegral_swap]
  · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun y _ => ?_).trans
      intervalIntegral.integral_zero
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
      (f := fun x => tr (P (x, y) * (K (x, y) : H →L[ℂ] H)))
      (fun x _ => tr_mul_deriv_K h (x, y))
      ((htrPK.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    have eP : P (2 * π, y) = P (0, y) := by
      have := hPp (0, y)
      rwa [Prod.mk_add_mk, zero_add, add_zero] at this
    have eK : K (2 * π, y) = K (0, y) := by
      have := hKp (0, y)
      rwa [Prod.mk_add_mk, zero_add, add_zero] at this
    rw [e, eP, eK, sub_self]
  · exact (htrPK.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- A solution that starts with the filled levels is `U P U†`. -/
private theorem eq_conj_propagator {ħ T : ℝ} {ρ : ℝ → ℝ → H →L[ℂ] H}
    (hρ : ∀ k, IsVonNeumannEvolution ħ (pumpHamiltonian K T k) (ρ k))
    (hρ0 : ∀ k, ρ k 0 = P (k, 0)) (k t : ℝ) :
    ρ k t = propagator ħ (pumpHamiltonian K T k) t * P (k, 0)
      * star (propagator ħ (pumpHamiltonian K T k) t) := by
  have e := congrFun (hρ k).eq_evolve t
  rwa [hρ0] at e

/-- The integrand of the current is continuous for `t ≥ 0`. -/
private theorem continuous_currentIntegrand [FiniteDimensional ℂ H] (h : IsSeparatedBands K P)
    {ħ T : ℝ} (hħ : 0 < ħ) {ρ : ℝ → ℝ → H →L[ℂ] H}
    (hρ : ∀ k, IsVonNeumannEvolution ħ (pumpHamiltonian K T k) (ρ k))
    (hρ0 : ∀ k, ρ k 0 = P (k, 0)) :
    Continuous fun p : ℝ × ℝ => tr (ρ p.1 (max p.2 0)
      * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (p.1, 2 * π * max p.2 0 / T) (1, 0)) := by
  have hfdK : Continuous fun q => fderiv ℝ (fun q => (K q : H →L[ℂ] H)) q (1, 0) :=
    (h.contDiff_K.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hHamc : ContDiff ℝ 1 fun p : ℝ × ℝ => (pumpHamiltonian K T p.1 p.2 : H →L[ℂ] H) :=
    (h.contDiff_K.of_le one_le_two).comp
      (contDiff_fst.prodMk (contDiff_const.mul (contDiff_snd.div_const T)))
  have hm : Continuous fun p : ℝ × ℝ => (p.1, max p.2 0) :=
    continuous_fst.prodMk (continuous_snd.max continuous_const)
  have hU : Continuous fun p : ℝ × ℝ => propagator ħ (pumpHamiltonian K T p.1) (max p.2 0) :=
    (continuousOn_propagator_param hħ hHamc).comp_continuous hm
      fun p => ⟨mem_univ _, le_max_right p.2 0⟩
  have hP0 : Continuous fun p : ℝ × ℝ => P (p.1, 0) :=
    h.contDiff_P.continuous.comp (continuous_fst.prodMk continuous_const)
  have hR : Continuous fun p : ℝ × ℝ => ρ p.1 (max p.2 0) := by
    simp only [eq_conj_propagator hρ hρ0]
    exact (hU.mul hP0).mul hU.star
  have hV : Continuous fun p : ℝ × ℝ =>
      fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (p.1, 2 * π * max p.2 0 / T) (1, 0) :=
    hfdK.comp (continuous_fst.prodMk (by fun_prop))
  exact (traceCLM (H := H)).continuous.comp (hR.mul hV)

/-- The transported charge as the integral over the momenta of the integrals over the time, for a
continuous integrand `g` of the current. -/
private theorem transportedCharge_eq_integral_momenta {ħ T t1 : ℝ} {ρ : ℝ → ℝ → H →L[ℂ] H}
    (ht1 : 0 ≤ t1) (g : ℝ → ℝ → ℂ) (hgc : Continuous (Function.uncurry g))
    (hg : ∀ k t, 0 ≤ t → g k t
      = tr (ρ k t * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * t / T) (1, 0))) :
    transportedCharge ħ K T ρ t1
      = ((2 * π : ℂ)⁻¹ * ∫ k in (0 : ℝ)..2 * π, (ħ : ℂ)⁻¹ * ∫ t in (0 : ℝ)..t1, g k t).re := by
  have hin : ∀ t ∈ uIcc 0 t1, pumpCurrent ħ K T ρ t
      = ((ħ : ℂ)⁻¹ * (2 * π : ℂ)⁻¹ * ∫ k in (0 : ℝ)..2 * π, g k t).re := by
    intro t ht
    rw [uIcc_of_le ht1] at ht
    have hc : Continuous fun k => g k t := hgc.comp (continuous_id.prodMk continuous_const)
    have e : ∫ k in (0 : ℝ)..2 * π, (g k t).re = (∫ k in (0 : ℝ)..2 * π, g k t).re :=
      Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)
    have e' : ((ħ : ℂ)⁻¹ * (2 * π : ℂ)⁻¹) = ((ħ⁻¹ * (2 * π)⁻¹ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e', Complex.re_ofReal_mul, ← e, pumpCurrent, intervalIntegral.integral_div]
    simp only [hg _ t ht.1]
    ring
  rw [transportedCharge, intervalIntegral.integral_congr hin]
  have hc : Continuous fun t => ∫ k in (0 : ℝ)..2 * π, g k t :=
    continuous_parameterIntegral (fun t k => g k t) (hgc.comp continuous_swap) (2 * π)
  refine (Complex.reCLM.intervalIntegral_comp_comm
    ((hc.const_mul _).intervalIntegrable _ _)).trans (congrArg Complex.re ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral_intervalIntegral_swap]
  · rw [intervalIntegral.integral_const_mul]
    ring
  · exact ((hgc.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- **Adiabatic transport**: for every solution of the von Neumann equation that starts with the
levels of the group filled, the charge transported while the parameter `2πt/T` goes from `0` to `l`
differs from `-(i/2π) ∫₀^{2π} ∫₀^l F dλ dk` by at most `C ħ / T`, where `C` depends only on the
family of Hamiltonians. -/
theorem exists_abs_transportedCharge_sub_le [FiniteDimensional ℂ H] (h : IsSeparatedBands K P)
    (hKp : ∀ q, K (q + (2 * π, 0)) = K q) (hPp : ∀ q, P (q + (2 * π, 0)) = P q) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T → ∀ ρ : ℝ → ℝ → H →L[ℂ] H,
      (∀ k, IsVonNeumannEvolution ħ (pumpHamiltonian K T k) (ρ k)) → (∀ k, ρ k 0 = P (k, 0)) →
      ∀ l ∈ Icc 0 (2 * π), |transportedCharge ħ K T ρ (l * T / (2 * π))
        - (-(Complex.I / (2 * π)) * ∫ k in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..l,
          operatorCurvature P (k, y)).re| ≤ C * ħ / T := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hscale : ContDiff ℝ 2 fun q : ℝ × ℝ => (q.1, 2 * π * q.2) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  obtain ⟨C1, hC10, hC1⟩ := (h.comp hscale).exists_norm_conj_sub_le
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))
  have hbox : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)) :=
    isCompact_Icc.prod isCompact_Icc
  have hfdK : Continuous fun q => fderiv ℝ (fun q => (K q : H →L[ℂ] H)) q (1, 0) :=
    (h.contDiff_K.continuous_fderiv two_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := hbox.exists_bound_of_continuousOn hfdK.continuousOn
  obtain ⟨Mx, hMx⟩ := hbox.exists_bound_of_continuousOn
    (contDiff_interband h).continuous.continuousOn
  obtain ⟨Mx', hMx'⟩ := hbox.exists_bound_of_continuousOn
    (((contDiff_interband h).continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := ((0 : ℝ), (1 : ℝ))))).continuousOn
  set τ := ‖traceCLM (H := H)‖ with hτ
  have hτ0 : 0 ≤ τ := ContinuousLinearMap.opNorm_nonneg (traceCLM (H := H))
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π) :=
    ⟨⟨le_rfl, h2π.le⟩, ⟨le_rfl, h2π.le⟩⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ h00)
  have hMx0 : 0 ≤ Mx := (norm_nonneg _).trans (hMx _ h00)
  have hMx'0 : 0 ≤ Mx' := (norm_nonneg _).trans (hMx' _ h00)
  set C0 := τ * C1 * Mx + 2 * π * (τ * C1 * Mx') + 2 * τ * C1 ^ 2 * M with hC0
  have hC00 : 0 ≤ C0 := by positivity
  refine ⟨C0, hC00, fun ħ T hħ hT ρ hρ hρ0 l hl => ?_⟩
  set t1 := l * T / (2 * π) with ht1
  have ht10 : 0 ≤ t1 := div_nonneg (mul_nonneg hl.1 hT.le) h2π.le
  -- the solutions are `U P U†`
  have hHt : ∀ k, Continuous fun t => (pumpHamiltonian K T k t : H →L[ℂ] H) := fun k =>
    (hρ k).continuous_ham
  have hρU := eq_conj_propagator hρ hρ0
  have hρρ : ∀ k t, ρ k t * ρ k t = ρ k t := by
    intro k t
    have hU := star_propagator_mul_self (ħ := ħ) (hHt k) t
    have hPP : P (k, 0) * P (k, 0) = P (k, 0) := (h.proj _).isIdempotentElem.eq
    rw [hρU]
    simp only [mul_assoc]
    rw [← mul_assoc (star _) (propagator ħ (pumpHamiltonian K T k) t), hU, one_mul,
      ← mul_assoc (P (k, 0)), hPP]
  -- the integrand of the current, continuous for `t ≥ 0`
  set g : ℝ → ℝ → ℂ := fun k t => tr (ρ k (max t 0)
    * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * max t 0 / T) (1, 0)) with hg
  have hgc : Continuous (Function.uncurry g) := continuous_currentIntegrand h hħ hρ hρ0
  set q : ℝ → ℂ := fun k => (ħ : ℂ)⁻¹ * ∫ t in (0 : ℝ)..t1, g k t with hq
  set m : ℝ → ℂ := fun k => (T / (2 * π * ħ) : ℝ) * (∫ y in (0 : ℝ)..l,
      tr (P (k, y) * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0)))
    - Complex.I * ∫ y in (0 : ℝ)..l, operatorCurvature P (k, y) with hm
  have htrPK := continuous_tr_mul_deriv_K h
  have hFc := continuous_operatorCurvature h
  have hqc : Continuous q := (continuous_parameterIntegral g hgc t1).const_mul _
  have hm1c : Continuous fun k => ∫ y in (0 : ℝ)..l,
      tr (P (k, y) * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0)) :=
    continuous_parameterIntegral
      (fun k y => tr (P (k, y) * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, y) (1, 0))) htrPK l
  have hm2c : Continuous fun k => ∫ y in (0 : ℝ)..l, operatorCurvature P (k, y) :=
    continuous_parameterIntegral (fun k y => operatorCurvature P (k, y)) hFc l
  have hmc : Continuous m := (hm1c.const_mul _).sub (hm2c.const_mul _)
  -- the estimate at each momentum
  have hk : ∀ k ∈ Icc 0 (2 * π), ‖q k - m k‖ ≤ C0 * (ħ / T) := by
    intro k hk
    have hmem : ∀ y ∈ Icc 0 l, (k, y) ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π) :=
      fun y hy => ⟨hk, ⟨hy.1, hy.2.trans hl.2⟩⟩
    have hqk : q k = (ħ : ℂ)⁻¹ * ∫ t in (0 : ℝ)..t1,
        tr (ρ k t * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * t / T) (1, 0)) := by
      refine congrArg _ (intervalIntegral.integral_congr fun t ht => ?_)
      rw [uIcc_of_le ht10] at ht
      simp only [hg, max_eq_left ht.1]
    have hδ : ∀ y ∈ Icc 0 l, ‖ρ k (y * T / (2 * π)) - P (k, y)‖ ≤ C1 * (ħ / T) := by
      intro y hy
      have hyT : y * T / (2 * π) ∈ Icc 0 T := by
        refine ⟨div_nonneg (mul_nonneg hy.1 hT.le) h2π.le, (div_le_iff₀ h2π).2 ?_⟩
        rw [mul_comm T]
        exact mul_le_mul_of_nonneg_right (hy.2.trans hl.2) hT.le
      have e := hC1 k hk ħ T hħ hT _ hyT
      have e2 : 2 * π * (y * T / (2 * π) / T) = y := by field_simp
      simp only [mul_zero, e2] at e
      rw [hρU]
      exact e.trans_eq (mul_div_assoc C1 ħ T)
    have e := norm_charge_momentum_sub_le h (l := l) (δ := C1 * (ħ / T)) (M := M) (Mx := Mx)
      (Mx' := Mx') hT (hρ k) (hρ0 k) (hρρ k) hl hδ (fun y hy => hM _ (hmem y hy))
      (fun y hy => hMx _ (hmem y hy)) (fun y hy => hMx' _ (hmem y hy))
    rw [hqk]
    refine e.trans (le_of_eq ?_)
    rw [hC0, ← hτ]
    have : ħ ≠ 0 := hħ.ne'
    have : T ≠ 0 := hT.ne'
    field_simp
  have hmint : ∫ k in (0 : ℝ)..2 * π, m k
      = -(Complex.I * ∫ k in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..l, operatorCurvature P (k, y)) := by
    simp only [hm]
    rw [intervalIntegral.integral_sub ((hm1c.const_mul _).intervalIntegrable _ _)
      ((hm2c.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_tr_mul_deriv_K_eq_zero h hKp hPp, mul_zero,
      zero_sub]
  -- the charge is the integral of `q` over the momenta
  have hQ : transportedCharge ħ K T ρ t1
      = ((2 * π : ℂ)⁻¹ * ∫ k in (0 : ℝ)..2 * π, q k).re :=
    transportedCharge_eq_integral_momenta ht10 g hgc fun k t ht => by
      simp only [hg, max_eq_left ht]
  have hdiff : (2 * π : ℂ)⁻¹ * (∫ k in (0 : ℝ)..2 * π, q k)
        - -(Complex.I / (2 * π)) * (∫ k in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..l,
          operatorCurvature P (k, y))
      = (2 * π : ℂ)⁻¹ * ∫ k in (0 : ℝ)..2 * π, (q k - m k) := by
    rw [intervalIntegral.integral_sub (hqc.intervalIntegrable _ _)
      (hmc.intervalIntegrable _ _), hmint]
    ring
  rw [hQ, ← Complex.sub_re, hdiff]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    (C := C0 * (ħ / T)) (f := fun k => q k - m k) fun k hk' => hk k (by
      rw [uIoc_of_le h2π.le] at hk'
      exact Ioc_subset_Icc_self hk')
  rw [sub_zero, abs_of_pos h2π] at hb
  have hn : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hn]
  refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.2 h2π.le)).trans (le_of_eq ?_)
  have := Real.pi_ne_zero
  field_simp

end PhysicsMath.CondensedMatter.ChargePumps
