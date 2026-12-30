module

public import PhysicsMath.Mathematics.GammaModulus
public import PhysicsMath.Mathematics.GaussianMellin
public import PhysicsMath.Mathematics.LinearODEUnique
public import PhysicsMath.QuantumFieldTheory.ParticleCreation.ElectricCrossing
public import PhysicsMath.QuantumFieldTheory.ParticleCreation.KleinGraphene
public import PhysicsMath.QuantumMechanics.LandauZener.ExactSolution

/-!
# The transmission of a p-n junction with a constant field (graphene)

A massless electron in the plane in the potential of a constant field, `E - V(x) = F x`, with the
momentum `k` along the junction. The chiral components `χ± = ψ₁ ± ψ₂` obey
`χ₊' = i F x χ₊ + k χ₋`, `χ₋' = -i F x χ₋ + k χ₊`, with the conserved current `|χ₊|² - |χ₋|²`.
A wave that comes in from the hole side is transmitted to the electron side with the probability
`e^(-π k²/F)`: the exponent of the creation of pairs (`ElectricCrossing.lean`), with `k` in the
place of the mass. Only electrons near normal incidence pass.

## Physical assumptions
As in `KleinGraphene.lean`: the massless Dirac equation for the electrons, in a given potential
that is linear everywhere. Units `ħ = v = 1`.

## Main results
- `IsGrapheneEquation.transmission_constant_field`: every solution without a wave that comes in
  from the right has the transmission `e^(-π k²/F)`
- `exists_isGrapheneEquation_constant_field`: there is such a solution with a nonzero wave

## Not covered
Junctions of finite width, where the potential is linear only near the crossing.

## References
- V. V. Cheianov, V. I. Fal'ko, *Selective transmission of Dirac electrons and ballistic
  magnetoresistance of n-p junctions in graphene*, Phys. Rev. B 74, 041403 (2006)
- F. Sauter, *Über das Verhalten eines Elektrons im homogenen elektrischen Feld nach der
  relativistischen Theorie Diracs*, Z. Phys. 69, 742 (1931)
- D. Allor, T. D. Cohen, D. A. McGady, *Schwinger mechanism and graphene*, Phys. Rev. D 78,
  096009 (2008)
-/

@[expose] public section

open Complex Filter Set PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.LandauZener
open scoped ComplexConjugate Topology

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

/-- The chiral equations `a' = i F x a + k b`, `b' = -i F x b + k a`. -/
private structure IsChiralPair (F k : ℝ) (a b : ℝ → ℂ) : Prop where
  first : ∀ x, HasDerivAt a (I * (F * x : ℝ) * a x + k * b x) x
  second : ∀ x, HasDerivAt b (-(I * (F * x : ℝ)) * b x + k * a x) x

private theorem IsChiralPair.swap {F k : ℝ} {a b : ℝ → ℂ} (h : IsChiralPair F k a b) :
    IsChiralPair F k (fun x => conj (b x)) (fun x => conj (a x)) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · refine ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x
      (h.second x)).congr_deriv ?_
    simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_add, map_mul, map_neg, conj_I,
      conj_ofReal]
    ring
  · refine ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x
      (h.first x)).congr_deriv ?_
    simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_add, map_mul, conj_I,
      conj_ofReal]
    ring

private theorem IsChiralPair.reflect {F k : ℝ} {a b : ℝ → ℂ} (h : IsChiralPair F k a b) :
    IsChiralPair F k (fun x => a (-x)) (fun x => -b (-x)) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · refine ((h.first (-x)).scomp x (hasDerivAt_neg x)).congr_deriv ?_
    rw [neg_one_smul]
    push_cast
    ring
  · refine ((h.second (-x)).scomp x (hasDerivAt_neg x)).fun_neg.congr_deriv ?_
    rw [neg_one_smul]
    push_cast
    ring

private theorem IsChiralPair.comb {F k : ℝ} {a b c d : ℝ → ℂ} (h : IsChiralPair F k a b)
    (h' : IsChiralPair F k c d) (α β : ℂ) :
    IsChiralPair F k (fun x => α * a x + β * c x) (fun x => α * b x + β * d x) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · refine (((h.first x).const_mul α).add ((h'.first x).const_mul β)).congr_deriv ?_
    ring
  · refine (((h.second x).const_mul α).add ((h'.second x).const_mul β)).congr_deriv ?_
    ring

/-- **The current `|a|² - |b|²` is conserved.** -/
private theorem IsChiralPair.current {F k : ℝ} {a b : ℝ → ℂ} (h : IsChiralPair F k a b) (x : ℝ) :
    ‖a x‖ ^ 2 - ‖b x‖ ^ 2 = ‖a 0‖ ^ 2 - ‖b 0‖ ^ 2 := by
  have hd : ∀ x, HasDerivAt (fun x => a x * conj (a x) - b x * conj (b x)) 0 x := fun x => by
    have ha := h.swap.second x
    have hb := h.swap.first x
    refine (((h.first x).mul ha).sub ((h.second x).mul hb)).congr_deriv ?_
    push_cast
    ring
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) x 0
  simp only [mul_conj'] at hc
  exact_mod_cast hc

/-- **Uniqueness**: a solution is determined by its values at `0`. -/
private theorem IsChiralPair.ext {F k : ℝ} {a b c d : ℝ → ℂ} (h : IsChiralPair F k a b)
    (h' : IsChiralPair F k c d) (ha : a 0 = c 0) (hb : b 0 = d 0) :
    (∀ x, a x = c x) ∧ ∀ x, b x = d x := by
  set A : ℝ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun x =>
    ((I * (F * x : ℝ)) • ContinuousLinearMap.fst ℝ ℂ ℂ
        + (k : ℂ) • ContinuousLinearMap.snd ℝ ℂ ℂ).prod
      ((-(I * (F * x : ℝ))) • ContinuousLinearMap.snd ℝ ℂ ℂ
        + (k : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℂ) with hA
  have hAc : Continuous A := by
    refine (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp₂ ?_ ?_ <;> fun_prop
  have key := eq_of_hasDerivAt_linear hAc (f := fun x => (a x, b x)) (g := fun x => (c x, d x))
    (fun x => (h.first x).prodMk (h.second x)) (fun x => (h'.first x).prodMk (h'.second x))
    (Prod.ext ha hb)
  exact ⟨fun x => congrArg Prod.fst (congrFun key x), fun x => congrArg Prod.snd (congrFun key x)⟩

/-- The solution that goes out to the right, for `F = 1`: it is made of
`U_ν((1 + i) τ)`, `ν = 1 - i k²/2`, and it has no `b` for `τ → ∞`. -/
private theorem exists_outgoing {k : ℝ} (hk : k ≠ 0) :
    ∃ a b : ℝ → ℂ, IsChiralPair 1 k a b ∧ Tendsto b atTop (𝓝 0) ∧
      0 < ‖a 0‖ ^ 2 - ‖b 0‖ ^ 2 ∧
      (‖a 0‖ ^ 2 - ‖b 0‖ ^ 2) / (‖a 0‖ ^ 2 + ‖b 0‖ ^ 2)
        = Real.exp (-(Real.pi * k ^ 2 / 2)) := by
  set ν : ℂ := 1 - (k ^ 2 / 2 : ℝ) * I with hν
  have hν1 : ν.re = 1 := by simp [hν, sq]
  have hν0 : 0 < ν.re := by
    rw [hν1]
    exact one_pos
  have hν2 : 0 < (ν + 1).re := by
    rw [add_re, hν1, one_re]
    norm_num
  set u : ℝ → ℂ := fun τ => weberFunction ν ((1 + I) * τ) with hu
  set v : ℝ → ℂ := fun τ => weberFunction (ν + 1) ((1 + I) * τ) with hv
  have hline : ∀ (s : ℂ), 0 < s.re → ∀ τ : ℝ,
      HasDerivAt (fun τ : ℝ => weberFunction s ((1 + I) * τ))
        ((1 + I) * (-((1 + I) * τ / 2) * weberFunction s ((1 + I) * τ)
          - weberFunction (s + 1) ((1 + I) * τ))) τ := fun s hs τ => by
    have h := (hasDerivAt_weberFunction hs ((1 + I) * τ)).comp (τ : ℂ)
      ((hasDerivAt_id (τ : ℂ)).const_mul (1 + I))
    rw [mul_one, mul_comm _ (1 + I)] at h
    exact h.comp_ofReal
  set a' : ℝ → ℂ := fun τ => (-(2 * I * τ) * u τ - (1 + I) * v τ) / k with ha'
  have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have hud : ∀ τ, HasDerivAt u (I * τ * u τ + k * a' τ) τ := fun τ => by
    refine (hline ν hν0 τ).congr_deriv ?_
    simp only [ha', hu, hv]
    field_simp
    linear_combination (-(τ * weberFunction ν ((1 + I) * τ))) * I_sq
  have had : ∀ τ, HasDerivAt a' (-(I * τ) * a' τ + k * u τ) τ := fun τ => by
    have hrec : weberFunction (ν + 1 + 1) ((1 + I) * τ) = ν * u τ - (1 + I) * τ * v τ := by
      have h := mul_gaussianMellin hν0 ((1 + I) * τ)
      have e : ν + 2 = ν + 1 + 1 := by ring
      rw [e] at h
      simp only [hu, hv, weberFunction]
      linear_combination (-cexp (-(((1 + I) * τ) ^ 2 / 4))) * h
    have h0 : HasDerivAt (fun τ : ℝ => -(2 * I * τ)) (-(2 * I)) τ := by
      simpa using ((hasDerivAt_id (τ : ℂ)).const_mul (2 * I)).fun_neg.comp_ofReal
    refine (((h0.mul (hline ν hν0 τ)).sub ((hline (ν + 1) hν2 τ).const_mul (1 + I))).div_const
      (k : ℂ)).congr_deriv ?_
    rw [hrec]
    simp only [ha', hu, hv, hν]
    push_cast
    set U := weberFunction (1 - k ^ 2 / 2 * I) ((1 + I) * τ)
    set V := weberFunction (1 - k ^ 2 / 2 * I + 1) ((1 + I) * τ)
    rw [div_eq_iff hkC]
    simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hkC]
    linear_combination (I * τ ^ 2 * U - (1 + I) * τ * V / 2 - k ^ 2 * U
      + (1 - k ^ 2 / 2 * I) * U) * I_sq
  have hpair : IsChiralPair 1 k u a' :=
    ⟨fun x => (hud x).congr_deriv (by rw [one_mul]), fun x => (had x).congr_deriv
      (by rw [one_mul])⟩
  -- the values at `0`
  have h0 : ∀ s, weberFunction s 0 = gaussianMellin s 0 := fun s => by
    rw [weberFunction, zero_pow two_ne_zero, zero_div, neg_zero, Complex.exp_zero, one_mul]
  have hzero : (1 + I) * ((0 : ℝ) : ℂ) = 0 := by rw [ofReal_zero, mul_zero]
  set y : ℝ := k ^ 2 / 4 with hy
  have hy0 : y ≠ 0 := by
    rw [hy]
    positivity
  have hpow : ∀ s : ℂ, ‖(2 : ℂ) ^ s‖ = (2 : ℝ) ^ s.re := fun s => by
    have h := norm_cpow_eq_rpow_re_of_pos two_pos s
    rwa [ofReal_ofNat] at h
  have hb : ‖u 0‖ ^ 2 = Real.pi / (2 * Real.cosh (Real.pi * y)) := by
    have e1 : ν / 2 = 1 / 2 + ((-y : ℝ) : ℂ) * I := by
      rw [hν, hy]
      push_cast
      ring
    have e2 : (ν / 2 - 1).re = -(1 / 2) := by
      rw [sub_re, div_ofNat_re, hν1, one_re]
      norm_num
    have e3 : ((2 : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / 2 := by
      rw [← Real.rpow_mul_natCast zero_le_two]
      norm_num [Real.rpow_neg_one]
    simp only [hu, hzero, h0]
    rw [gaussianMellin_zero hν0, norm_mul, mul_pow, hpow, e2, e3, e1,
      norm_Gamma_half_add_mul_I_sq, mul_neg, Real.cosh_neg]
    ring
  have ha : ‖a' 0‖ ^ 2 = Real.pi / (2 * Real.sinh (Real.pi * y)) := by
    have e1 : (ν + 1) / 2 = 1 + ((-y : ℝ) : ℂ) * I := by
      rw [hν, hy]
      push_cast
      ring
    have e2 : ((ν + 1) / 2 - 1).re = 0 := by
      rw [sub_re, div_ofNat_re, add_re, hν1, one_re]
      norm_num
    have e3 : ‖(1 + I : ℂ)‖ ^ 2 = 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      norm_num
    have e4 : a' 0 = -((1 + I) * v 0) / k := by
      simp only [ha', ofReal_zero, mul_zero, neg_zero, zero_mul, zero_sub]
    rw [e4, norm_div, norm_neg, norm_mul, div_pow, mul_pow, e3, norm_real, Real.norm_eq_abs,
      sq_abs]
    simp only [hv, hzero, h0]
    rw [gaussianMellin_zero hν2, norm_mul, mul_pow, hpow, e2, Real.rpow_zero, one_pow, one_mul,
      e1, norm_Gamma_one_add_mul_I_sq (neg_ne_zero.2 hy0)]
    simp only [mul_neg, Real.sinh_neg, neg_div_neg_eq]
    have : (k : ℝ) ^ 2 = 4 * y := by
      rw [hy]
      ring
    rw [this]
    field_simp
    ring
  -- swap the components: the outgoing solution
  refine ⟨fun x => conj (a' x), fun x => conj (u x), hpair.swap, ?_, ?_⟩
  · have hU : Tendsto u atTop (𝓝 0) := by
      have hw : 0 < (1 + I : ℂ).re := by simp
      have h1 := (tendsto_cpow_mul_gaussianMellin hν0 hw).norm
      have h2 := h1.mul (tendsto_rpow_neg_atTop hν0)
      rw [mul_zero] at h2
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_gt_atTop 0] with τ hτ
      have he : ‖cexp (-(((1 + I) * τ) ^ 2 / 4))‖ = 1 := by
        have e : -(((1 + I) * τ) ^ 2 / 4) = ((-(τ ^ 2 / 2) : ℝ) : ℂ) * I := by
          push_cast
          linear_combination (-(τ : ℂ) ^ 2 / 4) * I_sq
        rw [e, norm_exp_ofReal_mul_I]
      simp only [hu]
      rw [weberFunction, norm_mul, he, one_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hτ,
        mul_right_comm, ← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero, one_mul]
    have := (continuous_conj.tendsto (0 : ℂ)).comp hU
    rwa [map_zero] at this
  · simp only [norm_conj]
    rw [ha, hb]
    have hπ := Real.pi_pos
    have hy1 : 0 < y := by
      rw [hy]
      positivity
    have hs : 0 < Real.sinh (Real.pi * y) := Real.sinh_pos_iff.2 (mul_pos hπ hy1)
    have hc := Real.cosh_pos (Real.pi * y)
    have hlt := Real.sinh_lt_cosh (Real.pi * y)
    have e : Real.pi / (2 * Real.sinh (Real.pi * y)) - Real.pi / (2 * Real.cosh (Real.pi * y))
        = Real.pi * (Real.cosh (Real.pi * y) - Real.sinh (Real.pi * y))
          / (2 * Real.sinh (Real.pi * y) * Real.cosh (Real.pi * y)) := by
      have := hs.ne'
      have := hc.ne'
      field_simp
    have e' : Real.pi / (2 * Real.sinh (Real.pi * y)) + Real.pi / (2 * Real.cosh (Real.pi * y))
        = Real.pi * (Real.cosh (Real.pi * y) + Real.sinh (Real.pi * y))
          / (2 * Real.sinh (Real.pi * y) * Real.cosh (Real.pi * y)) := by
      have := hs.ne'
      have := hc.ne'
      field_simp
    refine ⟨?_, ?_⟩
    · rw [e]
      exact div_pos (mul_pos hπ (sub_pos.2 hlt)) (mul_pos (mul_pos two_pos hs) hc)
    · rw [e, e', div_div_div_cancel_right₀ (mul_pos (mul_pos two_pos hs) hc).ne',
        mul_div_mul_left _ _ hπ.ne', Real.cosh_sub_sinh, Real.cosh_add_sinh, ← Real.exp_sub]
      congr 1
      rw [hy]
      ring

/-- **The transmission** for `F = 1`, for every solution without `b` at `+∞`. -/
private theorem IsChiralPair.transmission_one {k : ℝ} (hk : k ≠ 0) {a b : ℝ → ℂ}
    (h : IsChiralPair 1 k a b) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ N : ℝ, Tendsto (fun x => ‖a x‖ ^ 2) atBot (𝓝 N) ∧
      Tendsto (fun x => ‖a x‖ ^ 2) atTop (𝓝 (Real.exp (-(Real.pi * k ^ 2)) * N)) := by
  obtain ⟨c, d, hY, hd, hpos, hratio⟩ := exists_outgoing hk
  set L := ‖c 0‖ ^ 2 - ‖d 0‖ ^ 2 with hL
  -- `|c|² → L`
  have hc2 : Tendsto (fun x => ‖c x‖ ^ 2) atTop (𝓝 L) := by
    have := (hd.norm.pow 2).add_const L
    rw [norm_zero, zero_pow two_ne_zero, zero_add] at this
    refine this.congr fun x => ?_
    have := hY.current x
    linear_combination -this
  have hcn : Tendsto (fun x => ‖c x‖) atTop (𝓝 √L) := by
    have := hc2.sqrt
    exact this.congr fun x => Real.sqrt_sq (norm_nonneg _)
  have hLC : ((L : ℝ) : ℂ) = c 0 * conj (c 0) - d 0 * conj (d 0) := by
    rw [hL, mul_conj', mul_conj']
    push_cast
    rfl
  have hLC0 : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hpos.ne'
  -- `(a, b)` in the basis of the outgoing solution and its swap
  set α : ℂ := (a 0 * conj (c 0) - b 0 * conj (d 0)) / L with hα
  set β : ℂ := (b 0 * c 0 - a 0 * d 0) / L with hβ
  have hab := h.ext (hY.comb hY.swap α β) (by
    rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hLC0]
    linear_combination (a 0) * hLC) (by
    rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hLC0]
    linear_combination (b 0) * hLC)
  have hβ0 : β = 0 := by
    have h1 := (hb.sub (hd.const_mul α)).norm
    rw [mul_zero, sub_zero, norm_zero] at h1
    have h2 : Tendsto (fun x => ‖β‖ * ‖c x‖) atTop (𝓝 0) := by
      refine h1.congr fun x => ?_
      rw [hab.2 x, add_sub_cancel_left, norm_mul, norm_conj]
    have h3 := tendsto_nhds_unique (hcn.const_mul ‖β‖) h2
    exact norm_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (Real.sqrt_pos.2 hpos).ne')
  have ha : ∀ x, a x = α * c x := fun x => by rw [hab.1 x, hβ0, zero_mul, add_zero]
  -- continuation to the left
  set A : ℂ := (c 0 * conj (c 0) + d 0 * conj (d 0)) / L with hA
  set B : ℂ := -(2 * c 0 * d 0) / L with hB
  have hrefl := hY.reflect.ext (hY.comb hY.swap A B) (by
    rw [neg_zero, hA, hB, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hLC0]
    linear_combination (c 0) * hLC) (by
    rw [neg_zero, hA, hB, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hLC0]
    linear_combination (-d 0) * hLC)
  have hAn : ‖A‖ = (‖c 0‖ ^ 2 + ‖d 0‖ ^ 2) / L := by
    have e : A = (((‖c 0‖ ^ 2 + ‖d 0‖ ^ 2) / L : ℝ) : ℂ) := by
      rw [hA, mul_conj', mul_conj']
      push_cast
      rfl
    rw [e, norm_real, Real.norm_of_nonneg (div_nonneg (by positivity) hpos.le)]
  have hleft : Tendsto (fun x => ‖c (-x)‖) atTop (𝓝 (‖A‖ * √L)) := by
    have h1 := hcn.const_mul ‖A‖
    have h2 : Tendsto (fun x => ‖B‖ * ‖d x‖) atTop (𝓝 0) := by
      simpa using hd.norm.const_mul ‖B‖
    have h3 : Tendsto (fun x => ‖A * c x + B * conj (d x)‖) atTop (𝓝 (‖A‖ * √L)) := by
      refine h1.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) h2)
      rw [Real.dist_eq, abs_sub_comm, ← norm_mul]
      refine (abs_norm_sub_norm_le _ _).trans_eq ?_
      rw [add_sub_cancel_left, norm_mul, norm_conj]
    exact h3.congr fun x => by rw [← hrefl.1 x]
  have hAne : ‖A‖ ≠ 0 := by
    rw [hAn]
    have : 0 < ‖c 0‖ ^ 2 + ‖d 0‖ ^ 2 := by
      have := sq_nonneg ‖d 0‖
      linarith
    exact (div_pos this hpos).ne'
  have hexp : Real.exp (-(Real.pi * k ^ 2)) = (‖A‖ ^ 2)⁻¹ := by
    have e : ‖A‖⁻¹ = Real.exp (-(Real.pi * k ^ 2 / 2)) := by
      rw [hAn, inv_div, ← hratio]
    rw [← inv_pow, e, pow_two (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  refine ⟨‖α‖ ^ 2 * (‖A‖ ^ 2 * L), ?_, ?_⟩
  · have h1 := ((hleft.comp tendsto_neg_atBot_atTop).pow 2).const_mul (‖α‖ ^ 2)
    rw [mul_pow, Real.sq_sqrt hpos.le] at h1
    refine h1.congr fun x => ?_
    rw [Function.comp_apply, neg_neg, ha, norm_mul, mul_pow]
  · have e : Real.exp (-(Real.pi * k ^ 2)) * (‖α‖ ^ 2 * (‖A‖ ^ 2 * L)) = ‖α‖ ^ 2 * L := by
      rw [hexp]
      field_simp
    rw [e]
    refine (hc2.const_mul (‖α‖ ^ 2)).congr fun x => ?_
    rw [ha, norm_mul, mul_pow]

variable {F k : ℝ} {ψ₁ ψ₂ : ℝ → ℂ}

/-- **The transmission of the junction** (Cheianov and Fal'ko): a solution without a wave that
comes in from the right, `ψ₁ - ψ₂ → 0` for `x → ∞`, has an incoming intensity `N` on the left and
the intensity `e^(-π k²/F) N` on the right. -/
theorem IsGrapheneEquation.transmission_constant_field
    (h : IsGrapheneEquation k (fun x => F * x) ψ₁ ψ₂ univ) (hF : 0 < F) (hk : k ≠ 0)
    (hout : Tendsto (fun x => ψ₁ x - ψ₂ x) atTop (𝓝 0)) :
    ∃ N : ℝ, Tendsto (fun x => ‖ψ₁ x + ψ₂ x‖ ^ 2) atBot (𝓝 N) ∧
      Tendsto (fun x => ‖ψ₁ x + ψ₂ x‖ ^ 2) atTop (𝓝 (pairProbability F k * N)) := by
  set r := √F with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hF
  have hr2 : r ^ 2 = F := Real.sq_sqrt hF.le
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  have hr2C : (r : ℂ) ^ 2 = F := by exact_mod_cast hr2
  have hscale : ∀ x : ℝ, HasDerivAt (fun x => x / r) r⁻¹ x := fun x =>
    ((hasDerivAt_id x).div_const r).congr_deriv (one_div r)
  have hpair : IsChiralPair 1 (k / r) (fun x => ψ₁ (x / r) + ψ₂ (x / r))
      (fun x => ψ₁ (x / r) - ψ₂ (x / r)) := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · refine (((h.first (x / r) trivial).scomp x (hscale x)).add
        ((h.second (x / r) trivial).scomp x (hscale x))).congr_deriv ?_
      simp only [real_smul, ← hr2]
      push_cast
      field_simp
      ring
    · refine (((h.first (x / r) trivial).scomp x (hscale x)).sub
        ((h.second (x / r) trivial).scomp x (hscale x))).congr_deriv ?_
      simp only [real_smul, ← hr2]
      push_cast
      field_simp
      ring
  obtain ⟨N, h1, h2⟩ := hpair.transmission_one (div_ne_zero hk hr0.ne')
    (hout.comp (tendsto_id.atTop_div_const hr0))
  have hback : ∀ x : ℝ, r * x / r = x := fun x => mul_div_cancel_left₀ x hr0.ne'
  have hexp : pairProbability F k = Real.exp (-(Real.pi * (k / r) ^ 2)) := by
    rw [pairProbability, div_pow, hr2, mul_div_assoc]
  refine ⟨N, ?_, ?_⟩
  · exact (h1.comp (tendsto_id.const_mul_atBot hr0)).congr fun x => by
      simp only [Function.comp_apply, id_eq, hback]
  · rw [hexp]
    exact (h2.comp (tendsto_id.const_mul_atTop hr0)).congr fun x => by
      simp only [Function.comp_apply, id_eq, hback]

/-- **Such a solution exists**, with a nonzero wave. -/
theorem exists_isGrapheneEquation_constant_field (hF : 0 < F) (hk : k ≠ 0) :
    ∃ ψ₁ ψ₂ : ℝ → ℂ, IsGrapheneEquation k (fun x => F * x) ψ₁ ψ₂ univ ∧
      Tendsto (fun x => ψ₁ x - ψ₂ x) atTop (𝓝 0) ∧ ψ₁ 0 + ψ₂ 0 ≠ 0 := by
  set r := √F with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hF
  have hr2 : r ^ 2 = F := Real.sq_sqrt hF.le
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  obtain ⟨a, b, h, hb, hpos, -⟩ := exists_outgoing (div_ne_zero hk hr0.ne')
  have hscale : ∀ x : ℝ, HasDerivAt (fun x => r * x) r x := fun x =>
    ((hasDerivAt_id x).const_mul r).congr_deriv (mul_one r)
  have hsum : ∀ x, (a x + b x) / 2 + (a x - b x) / 2 = a x := fun x => by ring
  have hdiff : ∀ x, (a x + b x) / 2 - (a x - b x) / 2 = b x := fun x => by ring
  refine ⟨fun x => (a (r * x) + b (r * x)) / 2, fun x => (a (r * x) - b (r * x)) / 2,
    ⟨fun x _ => ?_, fun x _ => ?_⟩, ?_, ?_⟩
  · refine ((((h.first (r * x)).scomp x (hscale x)).add
      ((h.second (r * x)).scomp x (hscale x))).div_const 2).congr_deriv ?_
    simp only [real_smul, ← hr2]
    push_cast
    field_simp
    ring
  · refine ((((h.first (r * x)).scomp x (hscale x)).sub
      ((h.second (r * x)).scomp x (hscale x))).div_const 2).congr_deriv ?_
    simp only [real_smul, ← hr2]
    push_cast
    field_simp
    ring
  · simp only [hdiff]
    exact hb.comp (tendsto_id.const_mul_atTop hr0)
  · rw [hsum, mul_zero]
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hpos
    linarith [sq_nonneg ‖b 0‖]

end PhysicsMath.QuantumFieldTheory.ParticleCreation
