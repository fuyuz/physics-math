module

public import PhysicsMath.CondensedMatter.ChargePumps.Transport

/-!
# The transported charge as a displacement

The current operator is the derivative of the Bloch Hamiltonian in the momentum, and the propagator
`U_k t` depends differentiably on the momentum. This gives the exact identity
`(1/ħ) ∫₀ᵗ tr (ρ_k ∂ₖK) = i tr (ρ_k(0) U_k† ∂ₖU_k)`, without any adiabatic approximation: the
charge transported up to the time `t` is `∫ dk/2π i tr (ρ_k(0) U_k(t)† ∂ₖU_k(t))`.

## Physical assumptions
Non-interacting electrons in a crystal. The von Neumann equation enters through
`IsVonNeumannEvolution`.

## Main results
- `I_mul_tr_star_propagator_mul_deriv`: the identity at one momentum
- `transportedCharge_eq_integral_displacement`: **the transported charge**

## Not covered
The position operator on the infinite chain and boundaries of a sample.

## References
- D. J. Thouless, *Quantization of particle transport*, Phys. Rev. B **27**, 6083 (1983)
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace PhysicsMath.CondensedMatter.ChargePumps

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.AdiabaticTheorem PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {K : ℝ × ℝ → Observable H}

omit [FiniteDimensional ℂ H] in
/-- The Hamiltonian of the pump is continuously differentiable in momentum and time. -/
private theorem contDiff_pumpHamiltonian
    (hK : ContDiff ℝ 1 fun q => (K q : H →L[ℂ] H)) (T : ℝ) :
    ContDiff ℝ 1 fun p : ℝ × ℝ => (pumpHamiltonian K T p.1 p.2 : H →L[ℂ] H) :=
  hK.comp (contDiff_fst.prodMk (contDiff_const.mul (contDiff_snd.div_const T)))

/-- **The displacement at one momentum**: `i tr (P₀ U† ∂ₖU)` at the time `t` is the time integral
`(1/ħ) ∫₀ᵗ tr (U P₀ U† ∂ₖK)`. -/
theorem I_mul_tr_star_propagator_mul_deriv {ħ : ℝ} (hħ : 0 < ħ)
    (hK : ContDiff ℝ 1 fun q => (K q : H →L[ℂ] H)) (T k : ℝ) (P₀ : H →L[ℂ] H) {t : ℝ}
    (ht : 0 ≤ t) :
    Complex.I * tr (P₀ * (star (propagator ħ (pumpHamiltonian K T k) t)
        * deriv (fun x => propagator ħ (pumpHamiltonian K T x) t) k))
      = (ħ : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t,
          tr (propagator ħ (pumpHamiltonian K T k) s * P₀
            * star (propagator ħ (pumpHamiltonian K T k) s)
            * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * s / T) (1, 0)) := by
  set D : ℝ → H →L[ℂ] H :=
    fun s => fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * s / T) (1, 0) with hD
  have hDc : Continuous D :=
    ((hK.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk (by fun_prop))).clm_apply
      continuous_const
  have hKD : ∀ s, HasDerivAt (fun x => (pumpHamiltonian K T x s : H →L[ℂ] H)) (D s) k := by
    intro s
    have h1 := ((hK.differentiable one_ne_zero) (k, 2 * π * (s / T))).hasFDerivAt.comp_hasDerivAt
      (f := fun x : ℝ => (x, 2 * π * (s / T))) k
      ((hasDerivAt_id k).prodMk (hasDerivAt_const k _))
    have e : 2 * π * (s / T) = 2 * π * s / T := by ring
    rw [e] at h1
    have e2 : (fun x => (pumpHamiltonian K T x s : H →L[ℂ] H))
        = (fun q => (K q : H →L[ℂ] H)) ∘ fun x => (x, 2 * π * s / T) :=
      funext fun x => by
        rw [Function.comp_apply, ← e]
        rfl
    rw [e2]
    exact h1
  have hH : ∀ x, Continuous fun s => (pumpHamiltonian K T x s : H →L[ℂ] H) := fun x =>
    (contDiff_pumpHamiltonian hK T).continuous.comp (continuous_const.prodMk continuous_id)
  have hd := hasDerivAt_propagator_param hħ (contDiff_pumpHamiltonian hK T) hDc ht hKD
  rw [hd.deriv, ← mul_assoc (star _), star_propagator_mul_self (hH k), one_mul]
  set U := propagator ħ (pumpHamiltonian K T k) with hU
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun s =>
    (hasDerivAt_propagator (hH k) s).continuousAt
  have hc1 : Continuous fun s => (-(Complex.I / ħ)) • D s := by fun_prop
  have hint : Continuous fun s => star (U s) * ((-(Complex.I / ħ)) • D s) * U s :=
    Continuous.fun_mul (Continuous.fun_mul (Continuous.star hUc) hc1) hUc
  obtain ⟨L, hL⟩ : ∃ L : (H →L[ℂ] H) →L[ℂ] ℂ, ∀ A, L A = tr (P₀ * A) :=
    ⟨traceCLM.comp (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) P₀), fun _ => rfl⟩
  rw [← hL, ← L.intervalIntegral_comp_comm (hint.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have e : tr (P₀ * (star (U s) * D s * U s)) = tr (U s * P₀ * star (U s) * D s) := by
    rw [← mul_assoc, tr_mul_comm]
    simp only [mul_assoc]
  have hc : Complex.I * -(Complex.I / ħ) = (ħ : ℂ)⁻¹ := by
    rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I, neg_div, neg_neg, one_div]
  rw [hL, mul_smul_comm, smul_mul_assoc, mul_smul_comm, tr_smul, e, ← mul_assoc, hc]

/-- **The transported charge is the integral of the displacement** `i tr (P₀ U† ∂ₖU)`, exactly, for
every solution of the von Neumann equation and every speed of the pump. -/
theorem transportedCharge_eq_integral_displacement {ħ T t : ℝ}
    (hK : ContDiff ℝ 1 fun q => (K q : H →L[ℂ] H)) {ρ : ℝ → ℝ → H →L[ℂ] H}
    (hρ : ∀ k, IsVonNeumannEvolution ħ (pumpHamiltonian K T k) (ρ k))
    (hρ0 : Continuous fun k => ρ k 0) (ht : 0 ≤ t) :
    transportedCharge ħ K T ρ t = ∫ k in (0 : ℝ)..2 * π,
      (Complex.I * tr (ρ k 0 * (star (propagator ħ (pumpHamiltonian K T k) t)
        * deriv (fun x => propagator ħ (pumpHamiltonian K T x) t) k))).re / (2 * π) := by
  have hħ : 0 < ħ := (hρ 0).hbar_pos
  set g : ℝ → ℝ → ℝ := fun s k => (tr (ρ k (max s 0)
    * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * max s 0 / T) (1, 0))).re / (2 * π)
    with hg
  have hρU : ∀ k s, ρ k s = propagator ħ (pumpHamiltonian K T k) s * ρ k 0
      * star (propagator ħ (pumpHamiltonian K T k) s) := fun k s =>
    congrFun (hρ k).eq_evolve s
  have hgc : Continuous (Function.uncurry g) := by
    have hm : Continuous fun p : ℝ × ℝ => (p.2, max p.1 0) :=
      continuous_snd.prodMk (continuous_fst.max continuous_const)
    have hU : Continuous fun p : ℝ × ℝ =>
        propagator ħ (pumpHamiltonian K T p.2) (max p.1 0) :=
      (continuousOn_propagator_param hħ (contDiff_pumpHamiltonian hK T)).comp_continuous hm
        fun p => ⟨mem_univ _, le_max_right p.1 0⟩
    have hR : Continuous fun p : ℝ × ℝ => ρ p.2 (max p.1 0) := by
      have e : (fun p : ℝ × ℝ => ρ p.2 (max p.1 0)) = fun p : ℝ × ℝ =>
          propagator ħ (pumpHamiltonian K T p.2) (max p.1 0) * ρ p.2 0
            * star (propagator ħ (pumpHamiltonian K T p.2) (max p.1 0)) :=
        funext fun p => hρU p.2 _
      rw [e]
      exact (hU.mul (hρ0.comp continuous_snd)).mul hU.star
    have hV : Continuous fun p : ℝ × ℝ =>
        fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (p.2, 2 * π * max p.1 0 / T) (1, 0) :=
      ((hK.continuous_fderiv one_ne_zero).comp (continuous_snd.prodMk (by fun_prop))).clm_apply
        continuous_const
    exact (Complex.continuous_re.comp
      ((traceCLM (H := H)).continuous.comp (hR.mul hV))).div_const _
  have h1 : transportedCharge ħ K T ρ t
      = (1 / ħ) * ∫ s in (0 : ℝ)..t, ∫ k in (0 : ℝ)..2 * π, g s k := by
    rw [transportedCharge, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [pumpCurrent, hg, max_eq_left hs.1]
  rw [h1, intervalIntegral_intervalIntegral_swap, ← intervalIntegral.integral_const_mul]
  swap
  · rw [uIoc_of_le ht, uIoc_of_le (by positivity)]
    exact (hgc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine intervalIntegral.integral_congr fun k _ => ?_
  have h2 := I_mul_tr_star_propagator_mul_deriv hħ hK T k (ρ k 0) ht
  have hc : Continuous fun s => tr (propagator ħ (pumpHamiltonian K T k) s * ρ k 0
      * star (propagator ħ (pumpHamiltonian K T k) s)
      * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * s / T) (1, 0)) := by
    have hUc : Continuous (propagator ħ (pumpHamiltonian K T k)) :=
      continuous_iff_continuousAt.2 fun s => (hasDerivAt_propagator (hρ k).continuous_ham
        s).continuousAt
    have hV : Continuous fun s : ℝ =>
        fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * s / T) (1, 0) :=
      ((hK.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk (by fun_prop))).clm_apply
        continuous_const
    exact (traceCLM (H := H)).continuous.comp (((hUc.mul continuous_const).mul hUc.star).mul hV)
  have h3 : (∫ s in (0 : ℝ)..t, g s k) = (∫ s in (0 : ℝ)..t,
      tr (propagator ħ (pumpHamiltonian K T k) s * ρ k 0
        * star (propagator ħ (pumpHamiltonian K T k) s)
        * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) (k, 2 * π * s / T) (1, 0))).re / (2 * π) := by
    have h4 := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
    simp only [Complex.reCLM_apply] at h4
    rw [← h4, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [hg, max_eq_left hs.1, ← hρU]
  simp only [h2, h3, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  ring

end PhysicsMath.CondensedMatter.ChargePumps
