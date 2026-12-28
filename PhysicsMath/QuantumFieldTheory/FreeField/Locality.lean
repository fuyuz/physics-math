module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import PhysicsMath.QuantumFieldTheory.FreeField.FourierSolution

/-!
# Commutators and locality of the free field

The commutator of the free field at two times is the solution of the Klein–Gordon equation,
`2 Im⟪K_t g, K_s h⟫ = ∫ g(x) u(s - t, x) dx` with `u(0) = 0`, `∂ₜu(0) = h`. Fields at equal
times commute, the time derivative of the commutator is the canonical commutation relation, and
by the finite speed of propagation fields in spacelike separated regions commute:
measurements there do not disturb each other.

## Physical assumptions
- The free field as defined in `OneParticle.lean`.

## Main results
- `two_im_inner_oneParticle_eq_integral`
- `two_im_inner_oneParticle_self`: equal-time fields commute
- `hasDerivAt_commutator`: the canonical commutation relation
- `commute_weyl_of_spacelike`: **locality**

## References
- P. Jordan, W. Pauli, *Zur Quantenelektrodynamik ladungsfreier Felder*, Z. Phys. **47**, 151
  (1928)
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric FourierTransform SchwartzMap PhysicsMath.Mathematics
open PhysicsMath.QuantumFieldTheory.FockSpace
open scoped InnerProductSpace ComplexConjugate Real Topology

namespace PhysicsMath.QuantumFieldTheory.FreeField

variable {d : ℕ} {m : ℝ}

/-- **The commutator function is the solution of the Klein–Gordon equation**:
`2 Im⟪K_t g, K_s h⟫ = ∫ g(x) u(s - t, x) dx`, where `u(0) = 0` and `∂ₜu(0) = h`. -/
theorem two_im_inner_oneParticle_eq_integral (hm : 0 < m) (t s : ℝ) (g h : TestFunction d) :
    2 * (⟪oneParticle hm t g, oneParticle hm s h⟫_ℂ).im
      = ∫ x, g x * kgSolution m h (s - t) x := by
  refine Complex.ofReal_injective ?_
  rw [two_im_inner_oneParticle, ← integral_complex_ofReal]
  set S : Space d → ℂ := fun ξ =>
    ((Real.sin (freq m ξ * (s - t)) / freq m ξ : ℝ) : ℂ) * testFourier h ξ with hS
  have hSi : Integrable S := by
    have hc := continuous_freq (d := d) m
    refine (testFourier h).integrable.bdd_mul (c := m⁻¹)
      (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp
        (hc.mul continuous_const)).div hc fun ξ => (freq_pos hm ξ).ne')).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (freq_pos hm ξ), inv_eq_one_div]
    exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hm (le_freq m ξ)
  have hgi : Integrable fun x : Space d => (g x : ℂ) := (toSchwartz g).integrable
  have hprod : Integrable (Function.uncurry fun (x ξ : Space d) =>
      (g x : ℂ) * (S ξ * (𝐞 ⟪ξ, x⟫_ℝ : ℂ))) (volume.prod volume) := by
    have hc : Continuous fun p : Space d × Space d => (𝐞 ⟪p.2, p.1⟫_ℝ : ℂ) :=
      continuous_subtypeVal.comp
        (Real.continuous_fourierChar.comp (continuous_snd.inner continuous_fst))
    refine ((hgi.mul_prod hSi).bdd_mul (c := 1) hc.aestronglyMeasurable
      (ae_of_all _ fun p => (Circle.norm_coe _).le)).congr (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry]
    ring
  have hr : ∀ x, ((g x * kgSolution m h (s - t) x : ℝ) : ℂ)
      = ∫ ξ, (g x : ℂ) * (S ξ * (𝐞 ⟪ξ, x⟫_ℝ : ℂ)) := by
    intro x
    rw [Complex.ofReal_mul, ofReal_kgSolution hm, integral_const_mul]
  simp only [hr]
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have hft : ∫ x, (g x : ℂ) * (𝐞 ⟪ξ, x⟫_ℝ : ℂ) = conj (testFourier g ξ) := by
    rw [← testFourier_neg, testFourier_apply]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [inner_neg_right, neg_neg, real_inner_comm x]
    ring
  have e : ∫ x, (g x : ℂ) * (S ξ * (𝐞 ⟪ξ, x⟫_ℝ : ℂ)) = S ξ * conj (testFourier g ξ) := by
    rw [← hft, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  refine Eq.trans ?_ e.symm
  simp only [hS, pairing]
  ring

/-- The fields at one time commute: `Im⟪K_t g, K_t h⟫ = 0`. -/
theorem two_im_inner_oneParticle_self (hm : 0 < m) (t : ℝ) (g h : TestFunction d) :
    (⟪oneParticle hm t g, oneParticle hm t h⟫_ℂ).im = 0 := by
  have h1 := two_im_inner_oneParticle_eq_integral hm t t g h
  simp only [sub_self, kgSolution_zero hm, mul_zero, integral_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

/-- **The canonical commutation relation**: at equal times the time derivative of the commutator
is `∫ g h`, so that the field and its time derivative behave like position and momentum. -/
theorem hasDerivAt_commutator (hm : 0 < m) (t : ℝ) (g h : TestFunction d) :
    HasDerivAt (fun s => 2 * (⟪oneParticle hm t g, oneParticle hm s h⟫_ℂ).im)
      (∫ x, g x * h x) t := by
  have hc := continuous_freq (d := d) m
  have h1 : HasDerivAt (fun s => ∫ ξ,
        ((Real.sin (freq m ξ * (s - t)) / freq m ξ : ℝ) : ℂ) * pairing g h ξ)
      (∫ ξ, ((Real.cos (freq m ξ * (t - t)) : ℝ) : ℂ) * pairing g h ξ) t := by
    have hcos : ∀ s : ℝ, Continuous fun ξ : Space d =>
        ((Real.cos (freq m ξ * (s - t)) : ℝ) : ℂ) := fun s =>
      Complex.continuous_ofReal.comp (Real.continuous_cos.comp (hc.mul continuous_const))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s ξ => ((Real.sin (freq m ξ * (s - t)) / freq m ξ : ℝ) : ℂ) * pairing g h ξ)
      (F' := fun s ξ => ((Real.cos (freq m ξ * (s - t)) : ℝ) : ℂ) * pairing g h ξ)
      (bound := fun ξ => ‖pairing g h ξ‖) Filter.univ_mem
      (Filter.Eventually.of_forall fun s => (integrable_div_freq_mul_pairing hm g h
        (by fun_prop) fun ξ => Real.abs_sin_le_one _).aestronglyMeasurable)
      (integrable_div_freq_mul_pairing hm g h (by fun_prop) fun ξ => Real.abs_sin_le_one _)
      ((hcos t).aestronglyMeasurable.mul (integrable_pairing g h).aestronglyMeasurable)
      (ae_of_all _ fun ξ s _ => ?_) (integrable_pairing g h).norm
      (ae_of_all _ fun ξ s _ => ?_)).2
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    · have h2 : HasDerivAt (fun s => Real.sin (freq m ξ * (s - t)) / freq m ξ)
          (Real.cos (freq m ξ * (s - t))) s := by
        refine ((((hasDerivAt_id' s).sub_const t).const_mul (freq m ξ)).sin.div_const
          (freq m ξ)).congr_deriv ?_
        rw [mul_one, mul_div_assoc, div_self (freq_pos hm ξ).ne', mul_one]
      exact h2.ofReal_comp.mul_const _
  have h3 : ∫ ξ, ((Real.cos (freq m ξ * (t - t)) : ℝ) : ℂ) * pairing g h ξ
      = ((∫ x, g x * h x : ℝ) : ℂ) := by
    have h4 := SchwartzMap.integral_inner_fourier_fourier (toSchwartz g) (toSchwartz h)
    simp only [RCLike.inner_apply] at h4
    simp only [sub_self, mul_zero, Real.cos_zero, Complex.ofReal_one, one_mul, pairing,
      testFourier]
    rw [← integral_complex_ofReal]
    refine (integral_congr_ae (ae_of_all _ fun ξ => mul_comm _ _)).trans
      (h4.trans (integral_congr_ae (ae_of_all _ fun x => ?_)))
    simp [mul_comm]
  rw [h3] at h1
  have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h5
  refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  change _ = (∫ ξ, ((Real.sin (freq m ξ * (s - t)) / freq m ξ : ℝ) : ℂ) * pairing g h ξ).re
  rw [← two_im_inner_oneParticle hm, Complex.ofReal_re]

/-- Every point of the support of `g` is spacelike to the whole support of `h`, at the times `t`
and `s`. -/
def Spacelike (t s : ℝ) (A B : Set (Space d)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, |t - s| < ‖x - y‖

/-- The commutator vanishes for spacelike separated test functions, by the finite speed of
propagation. -/
theorem im_inner_oneParticle_of_spacelike (hm : 0 < m) {t s : ℝ} {g h : TestFunction d}
    (hs : Spacelike t s (tsupport g) (tsupport h)) :
    (⟪oneParticle hm t g, oneParticle hm s h⟫_ℂ).im = 0 := by
  have h0 : ∀ x, g x * kgSolution m h (s - t) x = 0 := by
    intro x
    rcases eq_or_ne (g x) 0 with hx | hx
    · rw [hx, zero_mul]
    have hxs : x ∈ tsupport g := subset_tsupport _ hx
    obtain ⟨R, hR, hR0⟩ : ∃ R, |s - t| < R ∧ ∀ y, ‖y - x‖ < R → h y = 0 := by
      rcases (tsupport h).eq_empty_or_nonempty with he | hne
      · refine ⟨|s - t| + 1, lt_add_one _, fun y _ => image_eq_zero_of_notMem_tsupport ?_⟩
        rw [he]
        exact notMem_empty y
      · obtain ⟨z, hz, hzd⟩ := h.hasCompactSupport.isCompact.exists_infDist_eq_dist hne x
        refine ⟨‖x - z‖, by rw [abs_sub_comm]; exact hs x hxs z hz,
          fun y hy => image_eq_zero_of_notMem_tsupport fun hys => ?_⟩
        have h1 := infDist_le_dist_of_mem (x := x) hys
        rw [hzd, dist_eq_norm, dist_eq_norm, norm_sub_rev x y] at h1
        exact absurd hy (not_lt.2 h1)
    have h1 := (solvesKleinGordon_kgSolution hm h).eq_zero_of_cone hm (x₀ := x) (x := x)
      (R := R) (t := s - t) (fun y hy => ⟨kgSolution_zero hm h y, by
        rw [deriv_kgSolution_zero hm, hR0 y hy]⟩) (by rwa [sub_self, norm_zero, add_zero])
    rw [h1, mul_zero]
  have h1 := two_im_inner_oneParticle_eq_integral hm t s g h
  simp only [h0, integral_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

/-- **Locality**: the Weyl operators `e^{iφ(t, g)}` and `e^{iφ(s, h)}` commute if the supports of
`g` at the time `t` and of `h` at the time `s` are spacelike separated. -/
theorem commute_weyl_of_spacelike (hm : 0 < m) {t s : ℝ} {g h : TestFunction d}
    (hs : Spacelike t s (tsupport g) (tsupport h)) :
    Commute (weylOp (Complex.I • oneParticle hm t g))
      (weylOp (Complex.I • oneParticle hm s h)) := by
  refine (weyl_commute_iff _ _).2 ⟨0, ?_⟩
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I,
    neg_neg, one_mul, im_inner_oneParticle_of_spacelike hm hs, Int.cast_zero, zero_mul]

end PhysicsMath.QuantumFieldTheory.FreeField
