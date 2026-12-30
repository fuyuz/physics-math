module

public import PhysicsMath.Electromagnetism.Multipoles.Sources
public import PhysicsMath.Mathematics.SphereQuadraticForm

/-!
# Sources that are small compared with the wavelength

For a source of size `s` with `ωs` small the transform of the current is
`ĵ(ωn) = -iωp - iω μ × n - (ω²/2) M n + O((ωs)²)`, with the electric dipole moment `p`, the
magnetic dipole moment `μ` and the second moment `M` of the charge; in `n × ĵ` the matrix `M` may
be replaced by `Q/3`, `Q = 3M - (tr M) 1` the quadrupole moment. The mean powers of the leading
terms are `ω⁴|p|²/(12π)`, and for a source without electric dipole moment
`ω⁴|μ|²/(12π)` and `ω⁶ ∑|Q_ij|²/(1440π)`, without interference between the last two.

## Physical assumptions
As in `Sources.lean`: Maxwell's equations and a given monochromatic current that conserves charge.
The powers are those of the leading terms of `ĵ`; the errors of `ĵ` are bounded.

## Main definitions
- `electricDipole ρ`, `magneticDipole j`, `secondMoment ρ`, `quadrupole ρ`
- `totalMeanPower ω J`

## Main results
- `integral_current`: `∫j = -iωp`
- `norm_sourceTransform_add_le`, `norm_sourceTransform_sub_le`
- `cross_secondMoment`: `n × Mn = n × Qn/3`
- `power_electricDipole`, `power_magneticDipole`, `power_quadrupole`,
  `power_magnetic_add_quadrupole`

## References
- J. D. Jackson, *Classical Electrodynamics*, §9.2, §9.3
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §67, §71
-/

@[expose] public section

open MeasureTheory Matrix Complex PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Real

namespace PhysicsMath.Electromagnetism.Multipoles

variable {ω R : ℝ} {ρ : Space → ℂ} {j : Space → Fin 3 → ℂ} {n : Space}

/-- The electric dipole moment `p = ∫ y ρ` of the charge amplitude. -/
noncomputable def electricDipole (ρ : Space → ℂ) : Fin 3 → ℂ :=
  fun i => ∫ y, (y i : ℂ) * ρ y

/-- The magnetic dipole moment `μ = (1/2) ∫ y × j` of the current amplitude. -/
noncomputable def magneticDipole (j : Space → Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => (∫ y, ((fun k => (y k : ℂ)) ⨯₃ j y) i) / 2

/-- The second moment `M_ik = ∫ y_i y_k ρ` of the charge. -/
noncomputable def secondMoment (ρ : Space → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i k => ∫ y, (y i : ℂ) * y k * ρ y

/-- The quadrupole moment `Q = 3M - (tr M) 1`. -/
noncomputable def quadrupole (ρ : Space → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (3 : ℂ) • secondMoment ρ - (secondMoment ρ).trace • 1

theorem quadrupole_isSymm (ρ : Space → ℂ) : (quadrupole ρ).IsSymm := by
  have h : (secondMoment ρ).IsSymm := by
    refine Matrix.IsSymm.ext fun i k => ?_
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  exact (h.smul _).sub (Matrix.isSymm_one.smul _)

theorem trace_quadrupole (ρ : Space → ℂ) : (quadrupole ρ).trace = 0 := by
  rw [quadrupole, trace_sub, trace_smul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat, mul_comm, sub_self]

/-- `n × Mn = n × Qn/3`: only the quadrupole part of the second moment radiates. -/
theorem cross_secondMoment (ρ : Space → ℂ) (n : Fin 3 → ℂ) :
    n ⨯₃ (secondMoment ρ *ᵥ n) = (3 : ℂ)⁻¹ • (n ⨯₃ (quadrupole ρ *ᵥ n)) := by
  rw [quadrupole, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, map_sub, map_smul, map_smul,
    cross_self, smul_zero, sub_zero, inv_smul_smul₀ three_ne_zero]

/-! ### The moments of a conserved current -/

private theorem continuous_coe (i : Fin 3) : Continuous fun y : Space => (y i : ℂ) :=
  continuous_ofReal.comp (continuous_apply i)

private theorem contDiff_coe (i : Fin 3) : ContDiff ℝ 1 fun y : Space => (y i : ℂ) :=
  ofRealCLM.contDiff.comp (contDiff_pi.1 contDiff_id i)

private theorem partialDeriv_coe (i k : Fin 3) (y : Space) :
    partialDeriv k (fun z : Space => (z i : ℂ)) y = if i = k then 1 else 0 := by
  have h : HasFDerivAt (fun z : Space => (z i : ℂ)) _ y :=
    ofRealCLM.hasFDerivAt.comp y (hasFDerivAt_apply (𝕜 := ℝ) i y)
  rw [partialDeriv, h.fderiv]
  simp [Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)]

private theorem integrable_mul_current (h : IsMonochromaticSource ω R ρ j) {f : Space → ℂ}
    (hf : Continuous f) (k : Fin 3) : Integrable fun y => f y * j y k :=
  (hf.mul (h.contDiff_current k).continuous).integrable_of_hasCompactSupport
    (h.compact_current k).mul_left

private theorem integrable_mul_charge (h : IsMonochromaticSource ω R ρ j) {f : Space → ℂ}
    (hf : Continuous f) : Integrable fun y => f y * ρ y :=
  (hf.mul h.contDiff_charge.continuous).integrable_of_hasCompactSupport h.compact_charge.mul_left

/-- `∫ j · ∇f = -iω ∫ f ρ`, the weak form of the conservation of charge. -/
private theorem integral_gradient_current (h : IsMonochromaticSource ω R ρ j) {f : Space → ℂ}
    (hf : ContDiff ℝ 1 f) :
    ∫ y, ∑ i, partialDeriv i f y * j y i = -(I * ω) * ∫ y, f y * ρ y := by
  have hi : ∀ i, Integrable fun y => partialDeriv i f y * j y i := fun i =>
    integrable_mul_current h (continuous_partialDeriv hf) i
  have hi' : ∀ i, Integrable fun y => f y * partialDeriv i (fun z => j z i) y := fun i =>
    (hf.continuous.mul (continuous_partialDeriv ((h.contDiff_current i).of_le one_le_two))
      ).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (h.compact_current i)).mul_left
  have e : ∀ i, ∫ y, partialDeriv i f y * j y i
      = -∫ y, f y * partialDeriv i (fun z => j z i) y := fun i => by
    have := integral_partialDeriv_mul_complex ((h.contDiff_current i).of_le one_le_two)
      (h.compact_current i) hf i
    simpa only [mul_comm] using this
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [e, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ => hi' i, neg_mul, ← integral_const_mul]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun y => ?_))
  simp only [← Finset.mul_sum, h.continuity]
  ring

/-- **The integral of the current** is `-iωp`. -/
theorem integral_current (h : IsMonochromaticSource ω R ρ j) (i : Fin 3) :
    ∫ y, j y i = -(I * ω) * electricDipole ρ i := by
  have := integral_gradient_current h (contDiff_coe i)
  simpa only [partialDeriv_coe, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, electricDipole] using this

/-- The symmetric part of the first moments of the current is given by the charge. -/
theorem integral_moment_add (h : IsMonochromaticSource ω R ρ j) (i k : Fin 3) :
    (∫ y, (y i : ℂ) * j y k) + ∫ y, (y k : ℂ) * j y i = -(I * ω) * secondMoment ρ i k := by
  have hg : ContDiff ℝ 1 fun y : Space => (y i : ℂ) * y k := (contDiff_coe i).mul (contDiff_coe k)
  have hd : ∀ (y : Space) (m : Fin 3), partialDeriv m (fun y : Space => (y i : ℂ) * y k) y
      = (if i = m then (y k : ℂ) else 0) + if k = m then (y i : ℂ) else 0 := fun y m => by
    rw [partialDeriv_mul ((contDiff_coe i).differentiable one_ne_zero y)
      ((contDiff_coe k).differentiable one_ne_zero y), partialDeriv_coe, partialDeriv_coe]
    split_ifs <;> simp
  have := integral_gradient_current h hg
  simp only [hd, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at this
  rw [integral_add (integrable_mul_current h (continuous_coe k) i)
    (integrable_mul_current h (continuous_coe i) k), add_comm] at this
  exact this

/-- The first moment of the current along `n`:
`∑_i n_i ∫ y_i j = -(iω/2) M n + μ × n`. -/
theorem sum_moment (h : IsMonochromaticSource ω R ρ j) (n : Fin 3 → ℂ) (k : Fin 3) :
    ∑ i, n i * ∫ y, (y i : ℂ) * j y k
      = -(I * ω / 2) * (secondMoment ρ *ᵥ n) k + (magneticDipole j ⨯₃ n) k := by
  set F : Fin 3 → Fin 3 → ℂ := fun a b => ∫ y, (y a : ℂ) * j y b with hF
  have hm : ∀ a b : Fin 3, ∫ y, ((y a : ℂ) * j y b - y b * j y a) = F a b - F b a :=
    fun a b => integral_sub (integrable_mul_current h (continuous_coe a) b)
      (integrable_mul_current h (continuous_coe b) a)
  have hs : ∀ a b : Fin 3, F a b + F b a = -(I * ω) * secondMoment ρ a b :=
    integral_moment_add h
  have m0 : magneticDipole j 0 = (F 1 2 - F 2 1) / 2 := by
    simp only [magneticDipole, cross_apply, Matrix.cons_val_zero, hm]
  have m1 : magneticDipole j 1 = (F 2 0 - F 0 2) / 2 := by
    simp only [magneticDipole, cross_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hm]
  have m2 : magneticDipole j 2 = (F 0 1 - F 1 0) / 2 := by
    simp only [magneticDipole, cross_apply, Matrix.cons_val, hm]
  have sym : ∀ a b, secondMoment ρ a b = secondMoment ρ b a := fun a b => by
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  change ∑ i, n i * F i k = _
  have hF' : ∀ a : Fin 3, F a k = -(I * ω / 2) * secondMoment ρ k a + (F a k - F k a) / 2 :=
    fun a => by linear_combination (hs a k) / 2 + (I * ω / 2) * sym k a
  rw [Fin.sum_univ_three, hF' 0, hF' 1, hF' 2]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, cross_apply]
  fin_cases k <;> simp [m0, m1, m2] <;> ring

/-! ### The expansion of the transform -/

private theorem norm_le_of_supported (h : IsMonochromaticSource ω R ρ j)
    (k : Fin 3) {f : Space → ℂ} {C : ℝ}
    (hC : ∀ y, radius y ≤ R → ‖f y‖ ≤ C) :
    ‖∫ y, f y * j y k‖ ≤ C * ∫ y, ‖j y k‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrable_mul_current h (f := fun _ => 1) continuous_const k).norm.congr
      (ae_of_all _ fun y => by simp) |>.const_mul C) (ae_of_all _ fun y => ?_)
  rw [norm_mul]
  rcases lt_or_ge R (radius y) with hy | hy
  · simp [h.current_eq_zero y hy]
  · exact mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _)

private theorem abs_phase_le (hn : n ⬝ᵥ n = 1) (ω : ℝ) {y : Space} (hy : radius y ≤ R) :
    |(ω • n) ⬝ᵥ y| ≤ |ω| * R := by
  have h1 : radius n = 1 := by rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
  have h := abs_dotProduct_le_radius_mul n y
  rw [h1, one_mul] at h
  rw [smul_dotProduct, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h.trans hy) (abs_nonneg _)

private theorem integrable_phase_current (h : IsMonochromaticSource ω R ρ j) (κ : Space)
    (k : Fin 3) : Integrable fun y => cexp (-(I * (κ ⬝ᵥ y : ℝ))) * j y k := by
  refine integrable_mul_current h ?_ k
  have : Continuous fun y : Space => κ ⬝ᵥ y := by
    unfold dotProduct
    fun_prop
  fun_prop

/-- **Lowest order**: `ĵ(ωn) = -iωp` up to `|ω| R ∫|j|`. -/
theorem norm_sourceTransform_add_le (h : IsMonochromaticSource ω R ρ j) (hn : n ⬝ᵥ n = 1)
    (k : Fin 3) :
    ‖sourceTransform (fun y => j y k) (ω • n) + I * ω * electricDipole ρ k‖
      ≤ |ω| * R * ∫ y, ‖j y k‖ := by
  have e : sourceTransform (fun y => j y k) (ω • n) + I * ω * electricDipole ρ k
      = ∫ y, (cexp (-(I * ((ω • n) ⬝ᵥ y : ℝ))) - 1) * j y k := by
    simp only [sub_mul, one_mul]
    rw [integral_sub (integrable_phase_current h _ k)
      (by simpa only [one_mul] using integrable_mul_current h (f := fun _ => 1) continuous_const k),
      integral_current h, sourceTransform]
    ring
  rw [e]
  refine norm_le_of_supported h k fun y hy => ?_
  have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -((ω • n) ⬝ᵥ y))
  rw [ofReal_neg, mul_neg, Real.norm_eq_abs, abs_neg] at h1
  exact h1.trans (abs_phase_le hn ω hy)

private theorem norm_exp_sub_le (θ : ℝ) : ‖cexp (-(I * θ)) - 1 + I * θ‖ ≤ θ ^ 2 / 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (-(I * t)) - 1 + I * t)
      (-I * (cexp (-(I * t)) - 1)) t := fun t => by
    have h1 := ((hasDerivAt_id t).ofReal_comp).const_mul I
    refine ((h1.neg.cexp.sub_const 1).add h1).congr_deriv ?_
    simp only [id, Pi.neg_apply, ofReal_one, mul_one]
    ring
  have hb : ∀ t : ℝ, ‖-I * (cexp (-(I * t)) - 1)‖ ≤ |t| := fun t => by
    rw [norm_mul, norm_neg, norm_I, one_mul]
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -t)
    rwa [ofReal_neg, mul_neg, Real.norm_eq_abs, abs_neg] at h
  have main : ∀ θ : ℝ, 0 ≤ θ → ‖cexp (-(I * θ)) - 1 + I * θ‖ ≤ θ ^ 2 / 2 := by
    intro θ hθ
    have hc : Continuous fun t : ℝ => -I * (cexp (-(I * t)) - 1) := by fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ)
      (fun t _ => hd t) (hc.intervalIntegrable _ _)
    simp only [ofReal_zero, mul_zero, neg_zero, exp_zero, sub_self, add_zero, sub_zero] at h
    rw [← h]
    refine (intervalIntegral.norm_integral_le_of_norm_le hθ (ae_of_all _ fun t ht => ?_)
      (continuous_id.intervalIntegrable _ _)).trans_eq ?_
    · exact (hb t).trans_eq (abs_of_pos ht.1)
    · simp only [id]
      rw [integral_id]
      ring
  rcases le_total 0 θ with hθ | hθ
  · exact main θ hθ
  · have h := main (-θ) (neg_nonneg.2 hθ)
    have e : ‖cexp (-(I * θ)) - 1 + I * θ‖ = ‖cexp (-(I * (-θ : ℝ))) - 1 + I * (-θ : ℝ)‖ := by
      rw [← RCLike.norm_conj]
      congr 1
      simp only [map_add, map_sub, map_one, ← exp_conj, map_neg, map_mul, conj_I, conj_ofReal,
        ofReal_neg]
      ring_nf
    rw [e]
    exact h.trans_eq (by rw [neg_sq])

/-- **Next order**: `ĵ(ωn) = -iωp - iω μ × n - (ω²/2) M n` up to `((ωR)²/2) ∫|j|`. -/
theorem norm_sourceTransform_sub_le (h : IsMonochromaticSource ω R ρ j) (hn : n ⬝ᵥ n = 1)
    (k : Fin 3) :
    ‖sourceTransform (fun y => j y k) (ω • n)
        - (-(I * ω) * electricDipole ρ k
          - I * ω * (magneticDipole j ⨯₃ fun i => (n i : ℂ)) k
          - (ω ^ 2 / 2 : ℂ) * (secondMoment ρ *ᵥ fun i => (n i : ℂ)) k)‖
      ≤ (ω * R) ^ 2 / 2 * ∫ y, ‖j y k‖ := by
  have i0 : Integrable fun y => j y k := by
    simpa only [one_mul] using integrable_mul_current h (f := fun _ => 1) continuous_const k
  have im : ∀ i : Fin 3, Integrable fun y => (n i : ℂ) * ((y i : ℂ) * j y k) := fun i =>
    (integrable_mul_current h (continuous_coe i) k).const_mul _
  have isum : Integrable fun y => ∑ i, (n i : ℂ) * ((y i : ℂ) * j y k) :=
    integrable_finsetSum _ fun i _ => im i
  have e : sourceTransform (fun y => j y k) (ω • n)
        - (-(I * ω) * electricDipole ρ k
          - I * ω * (magneticDipole j ⨯₃ fun i => (n i : ℂ)) k
          - (ω ^ 2 / 2 : ℂ) * (secondMoment ρ *ᵥ fun i => (n i : ℂ)) k)
      = ∫ y, (cexp (-(I * ((ω • n) ⬝ᵥ y : ℝ))) - 1 + I * ((ω • n) ⬝ᵥ y : ℝ)) * j y k := by
    have e : ∀ y : Space, (cexp (-(I * ((ω • n) ⬝ᵥ y : ℝ))) - 1 + I * ((ω • n) ⬝ᵥ y : ℝ)) * j y k
        = cexp (-(I * ((ω • n) ⬝ᵥ y : ℝ))) * j y k - j y k
          + I * ω * ∑ i, (n i : ℂ) * ((y i : ℂ) * j y k) := fun y => by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, ofReal_add,
        ofReal_mul]
      ring
    simp only [e]
    have i1 := integrable_phase_current h (ω • n) k
    rw [integral_add (by exact i1.sub i0) (isum.const_mul _), integral_sub i1 i0,
      integral_const_mul, integral_finsetSum _ fun i _ => im i]
    simp only [integral_const_mul]
    rw [sum_moment h, integral_current h, sourceTransform]
    linear_combination ((ω : ℂ) ^ 2 / 2 * (secondMoment ρ *ᵥ fun i => (n i : ℂ)) k) * I_sq
  rw [e]
  refine norm_le_of_supported h k fun y hy => ?_
  refine (norm_exp_sub_le _).trans ?_
  have h1 : |(ω • n) ⬝ᵥ y| ≤ |ω * R| :=
    (abs_phase_le hn ω hy).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self R) (abs_nonneg ω))
  rw [← sq_abs (ω * R), ← sq_abs ((ω • n) ⬝ᵥ y)]
  gcongr

/-! ### The radiated powers -/

/-- The total mean power `∮ (ω²/32π²) |n × J(n)|² dΩ` of a far field with the transform `J`. -/
noncomputable def totalMeanPower (ω : ℝ) (J : Space → Fin 3 → ℂ) : ℝ :=
  ∫ n, ω ^ 2 / (32 * π ^ 2) * ∑ i, normSq (((fun k => (n k : ℂ)) ⨯₃ J n) i) ∂sphereMeasure 3

private theorem integrable_sphere {f : Space → ℝ} (hf : Continuous f) :
    Integrable f (sphereMeasure 3) := by
  have hS : IsCompact (Metric.closedBall (0 : Space) 1) := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
  refine hC n (mem_closedBall_zero_iff.2 ((norm_le_radius n).trans ?_))
  rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]

/-- `|n × (a + ib)|² = |n × a|² + |n × b|²`. -/
private theorem sum_normSq_cross (n : Fin 3 → ℝ) (a : Fin 3 → ℂ) :
    ∑ i, normSq (((fun k => (n k : ℂ)) ⨯₃ a) i)
      = radiusSq (n ⨯₃ fun i => (a i).re) + radiusSq (n ⨯₃ fun i => (a i).im) := by
  simp only [radiusSq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [normSq_apply, sq, sq]
  fin_cases i <;> simp [cross_apply]

private theorem radiusSq_cross (hn : n ⬝ᵥ n = 1) (a : Fin 3 → ℝ) :
    radiusSq (n ⨯₃ a) = a ⬝ᵥ a - (n ⬝ᵥ a) * (n ⬝ᵥ a) := by
  rw [radiusSq_eq_dotProduct, cross_dot_cross, hn, one_mul, dotProduct_comm a n]

private theorem radiusSq_cross_cross (hn : n ⬝ᵥ n = 1) (a : Fin 3 → ℝ) :
    radiusSq (n ⨯₃ (a ⨯₃ n)) = a ⬝ᵥ a - (n ⬝ᵥ a) * (n ⬝ᵥ a) := by
  have h : n ⬝ᵥ (a ⨯₃ n) = 0 := dot_cross_self ..
  have h' : radiusSq (a ⨯₃ n) = radiusSq (n ⨯₃ a) := by
    rw [← cross_anticomm n a]
    simp only [radiusSq, Pi.neg_apply, neg_sq]
  rw [radiusSq_cross hn, h, mul_zero, sub_zero, ← radiusSq_eq_dotProduct, h', radiusSq_cross hn]

private theorem integral_radiusSq_cross_cross (a : Fin 3 → ℝ) :
    ∫ n, radiusSq (n ⨯₃ (a ⨯₃ n)) ∂sphereMeasure 3 = 8 * π / 3 * (a ⬝ᵥ a) := by
  rw [← integral_sphereMeasure_transverse a a]
  refine integral_congr_ae ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
  exact radiusSq_cross_cross hn a

private theorem sum_normSq_eq (a : Fin 3 → ℂ) :
    ∑ i, normSq (a i) = (fun i => (a i).re) ⬝ᵥ (fun i => (a i).re)
      + (fun i => (a i).im) ⬝ᵥ (fun i => (a i).im) := by
  simp only [dotProduct, ← Finset.sum_add_distrib, normSq_apply]

/-- **Electric dipole radiation**: `ω⁴|p|²/(12π)`. -/
theorem power_electricDipole (ω : ℝ) (p : Fin 3 → ℂ) :
    totalMeanPower ω (fun _ => -(I * ω) • p) = ω ^ 4 * (∑ i, normSq (p i)) / (12 * π) := by
  have e : ∀ᵐ n ∂sphereMeasure 3,
      ω ^ 2 / (32 * π ^ 2) * ∑ i, normSq (((fun k => (n k : ℂ)) ⨯₃ (-(I * ω) • p)) i)
        = ω ^ 4 / (32 * π ^ 2)
          * (((fun i => (p i).re) ⬝ᵥ (fun i => (p i).re)
              - (n ⬝ᵥ fun i => (p i).re) * (n ⬝ᵥ fun i => (p i).re))
            + ((fun i => (p i).im) ⬝ᵥ (fun i => (p i).im)
              - (n ⬝ᵥ fun i => (p i).im) * (n ⬝ᵥ fun i => (p i).im))) := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have h : ∑ i, normSq (((fun k => (n k : ℂ)) ⨯₃ (-(I * ω) • p)) i)
        = ω ^ 2 * ∑ i, normSq (((fun k => (n k : ℂ)) ⨯₃ p) i) := by
      rw [map_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, map_mul, normSq_neg, map_mul, normSq_I, one_mul,
        normSq_ofReal, sq]
    rw [h, sum_normSq_cross, radiusSq_cross hn, radiusSq_cross hn]
    ring
  have ic : ∀ a : Fin 3 → ℝ,
      Integrable (fun n : Space => a ⬝ᵥ a - (n ⬝ᵥ a) * (n ⬝ᵥ a)) (sphereMeasure 3) := fun a =>
    integrable_sphere (by unfold dotProduct; fun_prop)
  rw [totalMeanPower, integral_congr_ae e, integral_const_mul, integral_add (ic _) (ic _),
    integral_sphereMeasure_transverse, integral_sphereMeasure_transverse, sum_normSq_eq]
  field_simp
  ring

/-- **Magnetic dipole radiation**: `ω⁴|μ|²/(12π)`. -/
theorem power_magneticDipole (ω : ℝ) (μ : Fin 3 → ℂ) :
    totalMeanPower ω (fun n => -(I * ω) • (μ ⨯₃ fun i => (n i : ℂ)))
      = ω ^ 4 * (∑ i, normSq (μ i)) / (12 * π) := by
  set a : Fin 3 → ℝ := fun i => (μ i).re with ha
  set b : Fin 3 → ℝ := fun i => (μ i).im with hb
  have e : ∀ n : Space, ω ^ 2 / (32 * π ^ 2) * ∑ i, normSq
        (((fun k => (n k : ℂ)) ⨯₃ (-(I * ω) • (μ ⨯₃ fun i => (n i : ℂ)))) i)
      = ω ^ 4 / (32 * π ^ 2)
        * (radiusSq (n ⨯₃ (a ⨯₃ n)) + radiusSq (n ⨯₃ (b ⨯₃ n))) := fun n => by
    have h : ∑ i, normSq (((fun k => (n k : ℂ)) ⨯₃ (-(I * ω) • (μ ⨯₃ fun i => (n i : ℂ)))) i)
        = ω ^ 2 * ∑ i, normSq (((fun k => (n k : ℂ)) ⨯₃ (μ ⨯₃ fun i => (n i : ℂ))) i) := by
      rw [map_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, map_mul, normSq_neg, map_mul, normSq_I, one_mul,
        normSq_ofReal, sq]
    have hr : (fun i => ((μ ⨯₃ fun i => (n i : ℂ)) i).re) = a ⨯₃ n := by
      funext i
      fin_cases i <;> simp [ha, cross_apply]
    have hi : (fun i => ((μ ⨯₃ fun i => (n i : ℂ)) i).im) = b ⨯₃ n := by
      funext i
      fin_cases i <;> simp [hb, cross_apply]
    rw [h, sum_normSq_cross, hr, hi]
    ring
  have ic : ∀ c : Fin 3 → ℝ,
      Integrable (fun n : Space => radiusSq (n ⨯₃ (c ⨯₃ n))) (sphereMeasure 3) := fun c =>
    integrable_sphere (by
      unfold radiusSq
      simp only [cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      fun_prop)
  simp only [totalMeanPower, e]
  rw [integral_const_mul, integral_add (ic _) (ic _), integral_radiusSq_cross_cross,
    integral_radiusSq_cross_cross, sum_normSq_eq]
  field_simp
  ring

/-- `∫ |n × Qn|² = (4π/5) tr Q²` for a real symmetric traceless matrix. -/
private theorem integral_radiusSq_cross_mulVec {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm)
    (ht : Q.trace = 0) :
    ∫ n, radiusSq (n ⨯₃ (Q *ᵥ n)) ∂sphereMeasure 3 = 4 * π / 5 * frobeniusSq Q := by
  have e : ∀ᵐ n ∂sphereMeasure 3, radiusSq (n ⨯₃ (Q *ᵥ n))
      = (∑ i, ∑ k, ∑ l, Q i k * Q i l * (n k * n l)) - quadraticForm Q n ^ 2 := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have h1 : n ⬝ᵥ (Q *ᵥ n) = quadraticForm Q n := by
      simp only [quadraticForm, dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have h2 : (Q *ᵥ n) ⬝ᵥ (Q *ᵥ n) = ∑ i, ∑ k, ∑ l, Q i k * Q i l * (n k * n l) := by
      simp only [dotProduct, mulVec, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by ring
    rw [radiusSq_cross hn, h1, h2, sq]
  have im : ∀ i : Fin 3, Integrable
      (fun n : Space => ∑ k, ∑ l, Q i k * Q i l * (n k * n l)) (sphereMeasure 3) := fun i =>
    integrable_sphere (by fun_prop)
  have iq : Integrable (fun n : Space => quadraticForm Q n ^ 2) (sphereMeasure 3) :=
    integrable_sphere ((continuous_quadraticForm Q).pow 2)
  have h3 : ∀ i : Fin 3, ∫ n, ∑ k, ∑ l, Q i k * Q i l * (n k * n l) ∂sphereMeasure 3
      = 4 * π / 3 * ∑ k, Q i k ^ 2 := fun i => by
    rw [integral_finsetSum _ fun k _ => integrable_sphere (by fun_prop), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => integrable_sphere (by fun_prop)]
    simp only [integral_const_mul, integral_sphereMeasure_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [integral_congr_ae e, integral_sub (integrable_finsetSum _ fun i _ => im i) iq,
    integral_finsetSum _ fun i _ => im i, integral_quadraticForm_sq hQ, ht]
  simp only [h3, ← Finset.mul_sum]
  rw [← frobeniusSq]
  ring

private theorem isSymm_map {Q : Matrix (Fin 3) (Fin 3) ℂ} (hQ : Q.IsSymm) (f : ℂ → ℝ) :
    (Q.map f).IsSymm :=
  hQ.map f

/-- **Electric quadrupole radiation**: `ω⁶ ∑|Q_ij|²/(1440π)` for a symmetric traceless `Q`. -/
theorem power_quadrupole (ω : ℝ) {Q : Matrix (Fin 3) (Fin 3) ℂ} (hQ : Q.IsSymm)
    (ht : Q.trace = 0) :
    totalMeanPower ω (fun n => -(ω ^ 2 / 6 : ℂ) • (Q *ᵥ fun i => (n i : ℂ)))
      = ω ^ 6 * (∑ i, ∑ k, normSq (Q i k)) / (1440 * π) := by
  have e : ∀ n : Space, ω ^ 2 / (32 * π ^ 2) * ∑ i, normSq
        (((fun k => (n k : ℂ)) ⨯₃ (-(ω ^ 2 / 6 : ℂ) • (Q *ᵥ fun i => (n i : ℂ)))) i)
      = ω ^ 6 / (1152 * π ^ 2)
        * (radiusSq (n ⨯₃ (Q.map re *ᵥ n)) + radiusSq (n ⨯₃ (Q.map im *ᵥ n))) := fun n => by
    have h : ∑ i, normSq (((fun k => (n k : ℂ))
          ⨯₃ (-(ω ^ 2 / 6 : ℂ) • (Q *ᵥ fun i => (n i : ℂ)))) i)
        = ω ^ 4 / 36
          * ∑ i, normSq (((fun k => (n k : ℂ)) ⨯₃ (Q *ᵥ fun i => (n i : ℂ))) i) := by
      rw [map_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (ω ^ 2 / 6 : ℂ) = ((ω ^ 2 / 6 : ℝ) : ℂ) := by push_cast; ring
      rw [Pi.smul_apply, smul_eq_mul, map_mul, normSq_neg, this, normSq_ofReal]
      ring
    have hr : (fun i => ((Q *ᵥ fun i => (n i : ℂ)) i).re) = Q.map re *ᵥ n := by
      funext i
      simp [mulVec, dotProduct]
    have hi : (fun i => ((Q *ᵥ fun i => (n i : ℂ)) i).im) = Q.map im *ᵥ n := by
      funext i
      simp [mulVec, dotProduct]
    rw [h, sum_normSq_cross, hr, hi]
    ring
  have ic : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      Integrable (fun n : Space => radiusSq (n ⨯₃ (M *ᵥ n))) (sphereMeasure 3) := fun M =>
    integrable_sphere (by
      unfold radiusSq
      simp only [cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mulVec, dotProduct]
      fun_prop)
  have tr : (Q.map re).trace = 0 ∧ (Q.map im).trace = 0 := by
    have h1 := congrArg re ht
    have h2 := congrArg im ht
    simp only [trace, diag, re_sum, im_sum, zero_re, zero_im] at h1 h2
    exact ⟨h1, h2⟩
  have hf : frobeniusSq (Q.map re) + frobeniusSq (Q.map im) = ∑ i, ∑ k, normSq (Q i k) := by
    simp only [frobeniusSq, map_apply, ← Finset.sum_add_distrib, normSq_apply, sq]
  simp only [totalMeanPower, e]
  rw [integral_const_mul, integral_add (ic _) (ic _),
    integral_radiusSq_cross_mulVec (isSymm_map hQ re) tr.1,
    integral_radiusSq_cross_mulVec (isSymm_map hQ im) tr.2, ← hf]
  field_simp
  ring

/-- `∫ (n × (a × n)) · (n × Qn) = 0` for a symmetric `Q`. -/
private theorem integral_cross_term (a : Fin 3 → ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.IsSymm) :
    ∫ n, (n ⨯₃ (a ⨯₃ n)) ⬝ᵥ (n ⨯₃ (Q *ᵥ n)) ∂sphereMeasure 3 = 0 := by
  have e : ∀ᵐ n ∂sphereMeasure 3, (n ⨯₃ (a ⨯₃ n)) ⬝ᵥ (n ⨯₃ (Q *ᵥ n))
      = -∑ k, ∑ l, (a ⨯₃ fun i => Q i l) k * (n k * n l) := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have h0 : (a ⨯₃ n) ⬝ᵥ n = 0 := by rw [dotProduct_comm, dot_cross_self]
    rw [cross_dot_cross, hn, h0, mul_zero, sub_zero, one_mul]
    simp only [dotProduct, mulVec, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h01 := hQ.apply 0 1
  have h02 := hQ.apply 0 2
  have h12 := hQ.apply 1 2
  rw [integral_congr_ae e, integral_neg, neg_eq_zero,
    integral_finsetSum _ fun k _ => integrable_sphere (by fun_prop)]
  have h : ∀ k : Fin 3, ∫ n, ∑ l, (a ⨯₃ fun i => Q i l) k * (n k * n l) ∂sphereMeasure 3
      = 4 * π / 3 * (a ⨯₃ fun i => Q i k) k := fun k => by
    rw [integral_finsetSum _ fun l _ => integrable_sphere (by fun_prop)]
    simp only [integral_const_mul, integral_sphereMeasure_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [Finset.sum_congr rfl fun k _ => h k]
  simp only [Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h01, h02, h12]
  ring

/-- **No interference**: the total power of the magnetic dipole and the electric quadrupole
together is the sum of their powers. -/
theorem power_magnetic_add_quadrupole (ω : ℝ) (μ : Fin 3 → ℂ) {Q : Matrix (Fin 3) (Fin 3) ℂ}
    (hQ : Q.IsSymm) :
    totalMeanPower ω (fun n => -(I * ω) • (μ ⨯₃ fun i => (n i : ℂ))
        + -(ω ^ 2 / 6 : ℂ) • (Q *ᵥ fun i => (n i : ℂ)))
      = totalMeanPower ω (fun n => -(I * ω) • (μ ⨯₃ fun i => (n i : ℂ)))
        + totalMeanPower ω (fun n => -(ω ^ 2 / 6 : ℂ) • (Q *ᵥ fun i => (n i : ℂ))) := by
  set U : Space → Fin 3 → ℂ := fun n =>
    (fun k => (n k : ℂ)) ⨯₃ (-(I * ω) • (μ ⨯₃ fun i => (n i : ℂ))) with hU
  set V : Space → Fin 3 → ℂ := fun n =>
    (fun k => (n k : ℂ)) ⨯₃ (-(ω ^ 2 / 6 : ℂ) • (Q *ᵥ fun i => (n i : ℂ))) with hV
  have cU : ∀ i, Continuous fun n => U n i := fun i => by
    fin_cases i <;> simp [hU, cross_apply] <;> fun_prop
  have cV : ∀ i, Continuous fun n => V n i := fun i => by
    fin_cases i <;> simp [hV, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> fun_prop
  set a : Fin 3 → ℝ := fun i => (μ i).re with ha
  set b : Fin 3 → ℝ := fun i => (μ i).im with hb
  set X : Space → ℝ := fun n => (n ⨯₃ (a ⨯₃ n)) ⬝ᵥ (n ⨯₃ (Q.map im *ᵥ n)) with hX
  set Y : Space → ℝ := fun n => (n ⨯₃ (b ⨯₃ n)) ⬝ᵥ (n ⨯₃ (Q.map re *ᵥ n)) with hY
  have cross : ∀ n : Space, ∑ i, (U n i * starRingEnd ℂ (V n i)).re
      = ω ^ 3 / 6 * (X n - Y n) := fun n => by
    simp only [hU, hV, hX, hY, ha, hb, dotProduct, mulVec, cross_apply, Fin.sum_univ_three,
      map_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_apply, mul_re, mul_im, map_mul, map_neg, neg_re,
      neg_im, sub_re, sub_im, add_re, add_im, conj_re, conj_im, ofReal_re, ofReal_im, I_re, I_im,
      map_div₀, conj_ofReal, map_ofNat, sq, div_ofNat_re, div_ofNat_im]
    ring
  have cXY : Continuous X ∧ Continuous Y := by
    constructor
    all_goals
      simp only [hX, hY, dotProduct, cross_apply, mulVec, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      fun_prop
  have hsum : ∀ n : Space, ∑ i, normSq (((fun k => (n k : ℂ))
        ⨯₃ (-(I * ω) • (μ ⨯₃ fun i => (n i : ℂ))
          + -(ω ^ 2 / 6 : ℂ) • (Q *ᵥ fun i => (n i : ℂ)))) i)
      = (∑ i, normSq (U n i)) + (∑ i, normSq (V n i)) + 2 * (ω ^ 3 / 6 * (X n - Y n)) := by
    intro n
    rw [← cross, map_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => normSq_add _ _
  have iU : Integrable (fun n => ω ^ 2 / (32 * π ^ 2) * ∑ i, normSq (U n i)) (sphereMeasure 3) :=
    integrable_sphere (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_normSq.comp (cU i)))
  have iV : Integrable (fun n => ω ^ 2 / (32 * π ^ 2) * ∑ i, normSq (V n i)) (sphereMeasure 3) :=
    integrable_sphere (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_normSq.comp (cV i)))
  have iX : Integrable X (sphereMeasure 3) := integrable_sphere cXY.1
  have iY : Integrable Y (sphereMeasure 3) := integrable_sphere cXY.2
  have zX : ∫ n, X n ∂sphereMeasure 3 = 0 := integral_cross_term a (isSymm_map hQ im)
  have zY : ∫ n, Y n ∂sphereMeasure 3 = 0 := integral_cross_term b (isSymm_map hQ re)
  have e : ∀ n : Space, ω ^ 2 / (32 * π ^ 2) * ((∑ i, normSq (U n i)) + (∑ i, normSq (V n i))
        + 2 * (ω ^ 3 / 6 * (X n - Y n)))
      = ω ^ 2 / (32 * π ^ 2) * (∑ i, normSq (U n i))
        + ω ^ 2 / (32 * π ^ 2) * (∑ i, normSq (V n i))
        + ω ^ 5 / (96 * π ^ 2) * (X n - Y n) := fun n => by ring
  simp only [totalMeanPower, hsum, e]
  have iD : Integrable (fun n => ω ^ 5 / (96 * π ^ 2) * (X n - Y n)) (sphereMeasure 3) :=
    (iX.sub iY).const_mul _
  have z : ∫ n, ω ^ 5 / (96 * π ^ 2) * (X n - Y n) ∂sphereMeasure 3 = 0 := by
    rw [integral_const_mul, integral_sub iX iY, zX, zY, sub_self, mul_zero]
  rw [integral_add (by exact iU.add iV) iD, integral_add iU iV, z, add_zero]

end PhysicsMath.Electromagnetism.Multipoles
