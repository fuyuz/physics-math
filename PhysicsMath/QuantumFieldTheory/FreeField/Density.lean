module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.RCLike.Extend
public import PhysicsMath.QuantumFieldTheory.FreeField.OneParticle

/-!
# The single-particle states of the field are total

The real combinations of the states `K_t g`, with real test functions `g` and all times `t`, are
dense in `L²`. (At one time they are not: they satisfy a reality condition.) This is why the
fields generate every state from the vacuum.

## Physical assumptions
- The free field as defined in `OneParticle.lean`.

## Main results
- `eq_zero_of_re_inner_oneParticle`
- `dense_span_real_oneParticle`
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set SchwartzMap FourierTransform PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate Real Topology ContDiff

namespace PhysicsMath.QuantumFieldTheory.FreeField

variable {d : ℕ} {m : ℝ}

/-- `K_t` is linear over the real numbers. -/
theorem oneParticle_smul (hm : 0 < m) (t r : ℝ) (g : TestFunction d) :
    oneParticle hm t (r • g) = (r : ℂ) • oneParticle hm t g := by
  have h : ∀ ξ : Space d, testFourier (r • g) ξ = (r : ℂ) * testFourier g ξ := by
    intro ξ
    rw [testFourier_apply, testFourier_apply, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  refine Lp.ext ?_
  filter_upwards [oneParticle_ae hm t (r • g), oneParticle_ae hm t g,
    Lp.coeFn_smul (r : ℂ) (oneParticle hm t g)] with ξ h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, amplitude, amplitude, h, smul_eq_mul]
  ring

/-- A square integrable function whose integrals against all `ĝ`, `g` a real test function,
vanish is zero. -/
theorem ae_eq_zero_of_integral_testFourier_mul {R : Space d → ℂ} (hR : MemLp R 2)
    (h : ∀ g : TestFunction d, ∫ ξ, testFourier g ξ * R ξ = 0) : R =ᵐ[volume] 0 := by
  have hRc : MemLp (fun ξ => conj (R ξ)) 2 := hR.star
  set Φ : OneParticle d := fourierUnitary.symm hRc.toLp with hΦ
  have h1 : (fun x => conj (Φ x)) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp Φ).star.locallyIntegrable one_le_two) fun g hg hgc => ?_
    set g' : TestFunction d := ⟨g, hg, hgc, subset_univ _⟩ with hg'
    have h2 : ⟪Φ, (toSchwartz g').toLp 2 volume⟫_ℂ = 0 := by
      have h3 : fourierUnitary ((toSchwartz g').toLp 2 volume)
          = (testFourier g').toLp 2 volume := SchwartzMap.toLp_fourier_eq _
      rw [← fourierUnitary.inner_map_map, hΦ, LinearIsometryEquiv.apply_symm_apply, h3,
        L2.inner_def, ← h g']
      refine integral_congr_ae ?_
      filter_upwards [hRc.coeFn_toLp, (testFourier g').coeFn_toLp two_ne_zero volume] with ξ e1 e2
      rw [e1, e2, RCLike.inner_apply, Complex.conj_conj]
    rw [L2.inner_def] at h2
    rw [← h2]
    refine integral_congr_ae ?_
    filter_upwards [(toSchwartz g').coeFn_toLp two_ne_zero volume] with x e
    rw [e, RCLike.inner_apply, Complex.real_smul]
    rfl
  have h4 : Φ = 0 := by
    refine Lp.ext ?_
    filter_upwards [h1, Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))] with x e e0
    rw [e0]
    exact (map_eq_zero (starRingEnd ℂ)).1 e
  have h5 : hRc.toLp = 0 := by
    have h6 := congrArg fourierUnitary h4
    rwa [hΦ, LinearIsometryEquiv.apply_symm_apply, map_zero] at h6
  have h7 : (fun ξ => conj (R ξ)) =ᵐ[volume] 0 := by
    refine hRc.coeFn_toLp.symm.trans ?_
    rw [h5]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))
  filter_upwards [h7] with ξ e
  exact (map_eq_zero (starRingEnd ℂ)).1 e

/-- A single-particle state that is orthogonal, in the real sense, to all `K_t g` vanishes. -/
theorem eq_zero_of_re_inner_oneParticle (hm : 0 < m) {F : OneParticle d}
    (hF : ∀ (t : ℝ) (g : TestFunction d), (⟪F, oneParticle hm t g⟫_ℂ).re = 0) : F = 0 := by
  have hc := continuous_freq (d := d) m
  have hneg : MemLp (fun ξ => F (-ξ)) 2 :=
    (Lp.memLp F).comp_measurePreserving (Measure.measurePreserving_neg volume)
  set e : ℝ → Space d → ℂ := fun t ξ => Complex.exp (((freq m ξ * t : ℝ) : ℂ) * Complex.I)
    with he
  set r : Space d → ℂ := fun ξ => (√(2 * freq m ξ) : ℂ) with hr
  have hr0 : ∀ ξ, r ξ ≠ 0 := fun ξ =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos two_pos (freq_pos hm ξ))).ne'
  have hrc : Continuous r := by
    simp only [hr]
    fun_prop
  have hb : ∀ (t : ℝ), MemLp (fun ξ => e t ξ / r ξ) ⊤ := by
    intro t
    have hec : Continuous (e t) := by
      simp only [he]
      fun_prop
    refine memLp_top_of_bound (hec.div hrc hr0).aestronglyMeasurable (√(2 * m))⁻¹
      (ae_of_all _ fun ξ => ?_)
    rw [norm_div, he, hr, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div]
    exact inv_anti₀ (Real.sqrt_pos.2 (mul_pos two_pos hm))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_freq m ξ) two_pos.le))
  have hR : ∀ t : ℝ, (fun ξ => conj (F ξ) * e t ξ / r ξ + F (-ξ) * e (-t) ξ / r ξ)
      =ᵐ[volume] 0 := by
    intro t
    have m1 : MemLp (fun ξ => conj (F ξ) * e t ξ / r ξ) 2 := by
      have h := (hb t).fun_mul (r := 2) (Lp.memLp F).star
      refine h.ae_eq (ae_of_all _ fun ξ => ?_)
      simp only [Pi.star_apply, RCLike.star_def, mul_div_assoc]
      ring
    have m2 : MemLp (fun ξ => F (-ξ) * e (-t) ξ / r ξ) 2 := by
      have h := (hb (-t)).fun_mul (r := 2) hneg
      refine h.ae_eq (ae_of_all _ fun ξ => ?_)
      simp only [mul_div_assoc]
      ring
    refine ae_eq_zero_of_integral_testFourier_mul (m1.add m2) fun g => ?_
    have hi1 : Integrable fun ξ => testFourier g ξ * (conj (F ξ) * e t ξ / r ξ) :=
      ((testFourier g).memLp 2 two_ne_zero volume).integrable_mul m1
    have hi2 : Integrable fun ξ => testFourier g ξ * (F (-ξ) * e (-t) ξ / r ξ) :=
      ((testFourier g).memLp 2 two_ne_zero volume).integrable_mul m2
    set I := ∫ ξ, testFourier g ξ * (conj (F ξ) * e t ξ / r ξ) with hI
    have h1 : ⟪F, oneParticle hm t g⟫_ℂ = I := by
      rw [L2.inner_def, hI]
      refine integral_congr_ae ?_
      filter_upwards [oneParticle_ae hm t g] with ξ h
      rw [h, RCLike.inner_apply, amplitude, he, hr]
      ring
    have h2 : ∫ ξ, testFourier g ξ * (F (-ξ) * e (-t) ξ / r ξ) = conj I := by
      rw [hI, ← integral_conj, ← integral_neg_eq_self
        (fun ξ => testFourier g ξ * (F (-ξ) * e (-t) ξ / r ξ))]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [neg_neg, he, hr, freq_neg, testFourier_neg, map_mul, map_div₀,
        Complex.conj_conj, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      congr 3
      push_cast
      ring_nf
    have h3 : I + conj I = 0 := by
      rw [Complex.add_conj, ← h1, hF, mul_zero, Complex.ofReal_zero]
    simp only [mul_add]
    rw [integral_add hi1 hi2, ← hI, h2, h3]
  have hall : ∀ᵐ ξ : Space d, ∀ n : ℕ,
      conj (F ξ) * e ((n : ℝ) + 1)⁻¹ ξ / r ξ + F (-ξ) * e (-((n : ℝ) + 1)⁻¹) ξ / r ξ = 0 :=
    ae_all_iff.2 fun n => hR _
  refine Lp.ext ?_
  filter_upwards [hR 0, hall, Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))] with ξ h0 hn hz
  rw [hz, Pi.zero_apply]
  have e0 : ∀ ξ, e 0 ξ = 1 := fun ξ => by simp [he]
  have h1 : F (-ξ) = -conj (F ξ) := by
    rw [neg_zero, Pi.zero_apply, e0, mul_one, mul_one, ← add_div,
      div_eq_zero_iff, or_iff_left (hr0 ξ)] at h0
    linear_combination h0
  obtain ⟨n, hn'⟩ := exists_nat_gt (freq m ξ)
  have h2 := hn n
  set t : ℝ := ((n : ℝ) + 1)⁻¹ with ht
  have htpos : 0 < freq m ξ * t := mul_pos (freq_pos hm ξ) (by positivity)
  have htlt : freq m ξ * t < π := by
    have h3 : freq m ξ * t < 1 := by
      rw [ht, ← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith
    exact h3.trans (by linarith [Real.two_le_pi])
  have hsin : e t ξ - e (-t) ξ = 2 * Complex.I * (Real.sin (freq m ξ * t) : ℂ) := by
    simp only [he, mul_neg]
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_sin]
    ring
  have h4 : conj (F ξ) * (e t ξ - e (-t) ξ) = 0 := by
    rw [h1, ← add_div, div_eq_zero_iff, or_iff_left (hr0 ξ)] at h2
    linear_combination h2
  have h5 : e t ξ - e (-t) ξ ≠ 0 := by
    rw [hsin]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi htpos htlt).ne')
  exact (map_eq_zero (starRingEnd ℂ)).1 ((mul_eq_zero.1 h4).resolve_right h5)

/-- **The real combinations of the states `K_t g` are dense.** -/
theorem dense_span_real_oneParticle (hm : 0 < m) :
    Dense (Submodule.span ℝ (range fun p : ℝ × TestFunction d => oneParticle hm p.1 p.2) :
      Set (OneParticle d)) := by
  set K := (Submodule.span ℝ
    (range fun p : ℝ × TestFunction d => oneParticle hm p.1 p.2)).topologicalClosure with hK
  intro x
  change x ∈ K
  by_contra hx
  obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_closed_point (E := OneParticle d)
    K.convex (Submodule.isClosed_topologicalClosure _) hx
  have hu : 0 < u := by simpa using h1 0 (zero_mem K)
  have h0 : ∀ v ∈ K, φ v = 0 := by
    intro v hv
    by_contra hv0
    have h3 := h1 ((u / φ v) • v) (K.smul_mem _ hv)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hv0] at h3
    exact lt_irrefl u h3
  set F : OneParticle d := (InnerProductSpace.toDual ℂ (OneParticle d)).symm
    (StrongDual.extendRCLike (𝕜 := ℂ) φ) with hF
  have hFv : ∀ v, (⟪F, v⟫_ℂ).re = φ v := by
    intro v
    rw [hF, InnerProductSpace.toDual_symm_apply]
    exact StrongDual.re_extendRCLike_apply (𝕜 := ℂ) φ v
  have hF0 : F = 0 := eq_zero_of_re_inner_oneParticle hm fun t g => by
    rw [hFv]
    exact h0 _ (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self (t, g))))
  have h3 : φ x = 0 := by rw [← hFv, hF0, inner_zero_left, Complex.zero_re]
  linarith

end PhysicsMath.QuantumFieldTheory.FreeField
