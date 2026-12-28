module

public import PhysicsMath.Mathematics.Radius
public import PhysicsMath.SoftMatter.LiquidCrystals.Orientations
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Onsager's theory of hard rods

Thin hard rods of length `L` and diameter `D` attract each other no more than they repel at a
distance: they only exclude each other. Two rods with the orientations `n` and `n'` cannot come
into a volume `2 L² D |n × n'|`, which vanishes for parallel rods. To second order in the density
the free energy per rod over `T` of a distribution `ρ` of orientations is
`F_b[ρ] = ∫ ρ log (4πρ) + b ∬ |n × n'| ρ(n) ρ(n')`, with `b = (number density) L² D`. Rods that
align lose orientational entropy and gain room. At high density they align.

## Physical assumptions
- The free energy `F_b` is an **input**: the entropy of the orientations and the second virial
  coefficient of long thin rods, half the excluded volume `2 L² D |n × n'|`. It is not derived from
  the statistical mechanics of the rods, and higher virial coefficients are neglected.

## Main definitions
- `rodSine`: `|n × n'|`
- `onsager`: `F_b[ρ]`

## Main results
- `onsager_isotropic`: `F_b = π b/4` in the isotropic state
- `onsager_isotropic_le`, `onsager_eq_isotropic_iff`: for `b ≤ 1` the isotropic state is the only
  minimizer
- `integral_rodSine_mul_legendreP2`: `∫ |n × n'| P₂(n'·e) dn'/4π = -(π/32) P₂(n·e)`
- `exists_onsager_lt_isotropic`: **for `b > 16/π` the isotropic state is not even a local
  minimum**: hard rods align at high density without any attraction

## Not covered
The existence and shape of the ordered minimizers, the dependence of the density on the pressure and
the coexistence of the isotropic and the nematic phase, rods of finite thickness, higher virial
coefficients and positional order.

## References
- L. Onsager, *The effects of shape on the interaction of colloidal particles*, Ann. N.Y. Acad.
  Sci. **51**, 627 (1949)
-/

@[expose] public section

open Real MeasureTheory Matrix PhysicsMath.Mathematics Finset

namespace PhysicsMath.SoftMatter.LiquidCrystals

variable {b : ℝ} {ρ : Space3 → ℝ} {n m e : Space3}

/-- `|n × m|`, the sine of the angle between two rods. -/
noncomputable def rodSine (n m : Space3) : ℝ := radius (n ⨯₃ m)

/-- The double integral `∬ |n × m| f(n) g(m)`. -/
noncomputable def rodPair (f g : Space3 → ℝ) : ℝ :=
  ∫ n, ∫ m, rodSine n m * f n * g m ∂sphereMeasure 3 ∂sphereMeasure 3

/-- **Onsager's free energy** per rod over `T`: `∫ ρ log (4πρ) + b ∬ |n × n'| ρ ρ'`. -/
noncomputable def onsager (b : ℝ) (ρ : Space3 → ℝ) : ℝ := alignmentCost ρ + b * rodPair ρ ρ

theorem rodSine_nonneg (n m : Space3) : 0 ≤ rodSine n m := radius_nonneg _

@[fun_prop]
theorem continuous_rodSine : Continuous fun p : Space3 × Space3 => rodSine p.1 p.2 := by
  unfold rodSine radius radiusSq
  refine continuous_sqrt.comp (continuous_finsetSum _ fun i _ => Continuous.pow ?_ 2)
  fin_cases i <;> simp [cross_apply] <;> fun_prop

private theorem radiusSq_cross (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    radiusSq (n ⨯₃ m) = 1 - (n ⬝ᵥ m) ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three] at hn hm
  simp only [radiusSq, Fin.sum_univ_three, cross_apply, dotProduct, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (m 0 * m 0 + m 1 * m 1 + m 2 * m 2) * hn + hm

/-- For unit vectors `|n × m| = √(1 - (n·m)²)`. -/
theorem rodSine_eq (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) : rodSine n m = √(1 - (m ⬝ᵥ n) ^ 2) := by
  rw [rodSine, radius, radiusSq_cross hn hm, dotProduct_comm]

theorem rodSine_le_one (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) : rodSine n m ≤ 1 := by
  rw [rodSine_eq hn hm]
  exact sqrt_le_one.2 (sub_le_self _ (sq_nonneg _))

/-- Rods are parallel or antiparallel if their excluded volume vanishes. -/
private theorem eq_or_eq_neg_of_rodSine_eq_zero (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (h : rodSine n m = 0) : m = n ∨ m = -n := by
  have h1 : (n ⬝ᵥ m) ^ 2 = 1 := by
    rw [rodSine, radius_eq_zero] at h
    have := radiusSq_cross hn hm
    rw [h] at this
    simp only [radiusSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero] at this
    linarith
  have h2 : (m - (n ⬝ᵥ m) • n) ⬝ᵥ (m - (n ⬝ᵥ m) • n) = 0 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hn, hm, dotProduct_comm m n]
    linear_combination -h1
  have h3 := sub_eq_zero.1 (dotProduct_self_eq_zero.1 h2)
  rcases sq_eq_one_iff.1 h1 with h4 | h4 <;> rw [h4] at h3
  · exact Or.inl (by rwa [one_smul] at h3)
  · exact Or.inr (by rwa [neg_one_smul] at h3)

private theorem ae_unit_pair :
    ∀ᵐ p ∂(sphereMeasure 3).prod (sphereMeasure 3), p.1 ⬝ᵥ p.1 = 1 ∧ p.2 ⬝ᵥ p.2 = 1 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_dotProduct_self_eq_one (d := 3))).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_dotProduct_self_eq_one (d := 3)))

private theorem integrable_rodPair {f g : Space3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (hg : Integrable g (sphereMeasure 3)) :
    Integrable (fun p : Space3 × Space3 => rodSine p.1 p.2 * f p.1 * g p.2)
      ((sphereMeasure 3).prod (sphereMeasure 3)) := by
  have h := (hf.mul_prod hg).bdd_mul (c := 1) continuous_rodSine.aestronglyMeasurable (by
    filter_upwards [ae_unit_pair] with p hp
    rw [Real.norm_of_nonneg (rodSine_nonneg _ _)]
    exact rodSine_le_one hp.1 hp.2)
  simpa only [mul_assoc] using h

private theorem rodPair_eq_prod {f g : Space3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (hg : Integrable g (sphereMeasure 3)) :
    rodPair f g = ∫ p, rodSine p.1 p.2 * f p.1 * g p.2
      ∂(sphereMeasure 3).prod (sphereMeasure 3) :=
  (integral_prod _ (integrable_rodPair hf hg)).symm

/-! ### The kernel on the Legendre polynomials -/

private theorem integral_sq_mul_sqrt :
    ∫ z in (-1 : ℝ)..1, z ^ 2 * √(1 - z ^ 2) = π / 8 := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := -(π / 2)) (b := π / 2)
    (f := sin) (f' := cos) (g := fun z => z ^ 2 * √(1 - z ^ 2))
    (fun x _ => hasDerivAt_sin x) continuous_cos.continuousOn (by fun_prop)
  rw [sin_neg, sin_pi_div_two] at h
  rw [← h]
  have hc : ∀ x ∈ Set.uIcc (-(π / 2)) (π / 2),
      ((fun z => z ^ 2 * √(1 - z ^ 2)) ∘ sin) x * cos x = sin x ^ 2 * cos x ^ 2 := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
    have h0 := cos_nonneg_of_mem_Icc hx
    simp only [Function.comp_apply]
    rw [← cos_sq', sqrt_sq h0]
    ring
  rw [intervalIntegral.integral_congr hc, integral_sin_sq_mul_cos_sq]
  have h4 : sin (4 * (π / 2)) = 0 := by
    rw [show 4 * (π / 2) = (2 : ℕ) * π by push_cast; ring, sin_nat_mul_pi]
  rw [mul_neg, sin_neg, h4]
  ring

/-- The mean of the excluded volume over the orientations of the other rod. -/
theorem integral_rodSine (hn : n ⬝ᵥ n = 1) : ∫ m, rodSine n m ∂sphereMeasure 3 = π ^ 2 := by
  have hc : Continuous fun z : ℝ => √(1 - z ^ 2) := by fun_prop
  have h : ∫ m, rodSine n m ∂sphereMeasure 3 = ∫ m, √(1 - (m ⬝ᵥ n) ^ 2) ∂sphereMeasure 3 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm using rodSine_eq hn hm
  rw [h, integral_sphere_zonal hn hc, integral_sqrt_one_sub_sq]
  ring

/-- **The excluded volume acts on `P₂` with a negative eigenvalue**:
`∫ |n × n'| P₂(n'·e) dn'/4π = -(π/32) P₂(n·e)`. -/
theorem integral_rodSine_mul_legendreP2 (hn : n ⬝ᵥ n = 1) (he : e ⬝ᵥ e = 1) :
    (∫ m, rodSine n m * legendreP2 (m ⬝ᵥ e) ∂sphereMeasure 3) / (4 * π)
      = -(π / 32) * legendreP2 (n ⬝ᵥ e) := by
  have hc : Continuous fun z : ℝ => √(1 - z ^ 2) := by fun_prop
  have h : ∫ m, rodSine n m * legendreP2 (m ⬝ᵥ e) ∂sphereMeasure 3
      = 3 / 2 * ∫ m, √(1 - (m ⬝ᵥ n) ^ 2) * (m ⬝ᵥ e) ^ 2 ∂sphereMeasure 3
        - 1 / 2 * ∫ m, √(1 - (m ⬝ᵥ n) ^ 2) ∂sphereMeasure 3 := by
    have h1 : Integrable (fun m => √(1 - (m ⬝ᵥ n) ^ 2) * (m ⬝ᵥ e) ^ 2) (sphereMeasure 3) :=
      integrable_sphereMeasure_of_continuous (by unfold dotProduct; fun_prop)
    have h2 : Integrable (fun m => √(1 - (m ⬝ᵥ n) ^ 2)) (sphereMeasure 3) :=
      integrable_sphereMeasure_of_continuous (by unfold dotProduct; fun_prop)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (h1.const_mul _) (h2.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
    rw [rodSine_eq hn hm, legendreP2]
    ring
  rw [h, integral_sphere_zonal_mul_sq hn e hc, integral_sphere_zonal hn hc, he,
    integral_sqrt_one_sub_sq]
  set c := n ⬝ᵥ e
  have h2 : ∫ z in (-1 : ℝ)..1, √(1 - z ^ 2) * (c ^ 2 * z ^ 2 + (1 - c ^ 2) * ((1 - z ^ 2) / 2))
      = c ^ 2 * (π / 8) + (1 - c ^ 2) / 2 * (π / 2 - π / 8) := by
    have h3 : ∀ z : ℝ, √(1 - z ^ 2) * (c ^ 2 * z ^ 2 + (1 - c ^ 2) * ((1 - z ^ 2) / 2))
        = (c ^ 2 - (1 - c ^ 2) / 2) * (z ^ 2 * √(1 - z ^ 2))
          + (1 - c ^ 2) / 2 * √(1 - z ^ 2) := fun z => by ring
    simp only [h3]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sq_mul_sqrt, integral_sqrt_one_sub_sq]
    · ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h2, legendreP2]
  field_simp
  ring

/-! ### The isotropic phase -/

private theorem rodPair_isotropic_left {g : Space3 → ℝ} (hg : Integrable g (sphereMeasure 3)) :
    rodPair isotropic g = π / 4 * ∫ m, g m ∂sphereMeasure 3 := by
  have hu : Integrable isotropic (sphereMeasure 3) := isOrientationDensity_isotropic.integrable
  rw [rodPair, integral_integral_swap (integrable_rodPair hu hg), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
  have h : ∫ n, rodSine n m * isotropic n * g m ∂sphereMeasure 3
      = (∫ n, rodSine m n ∂sphereMeasure 3) * ((4 * π)⁻¹ * g m) := by
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    rw [rodSine_eq hn hm, rodSine_eq hm hn, dotProduct_comm, isotropic, mul_assoc]
  rw [h, integral_rodSine hm]
  field_simp

private theorem rodPair_comm {f g : Space3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (hg : Integrable g (sphereMeasure 3)) : rodPair f g = rodPair g f := by
  rw [rodPair, integral_integral_swap (integrable_rodPair hf hg), rodPair]
  refine integral_congr_ae ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
  refine integral_congr_ae ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
  rw [rodSine_eq hn hm, rodSine_eq hm hn, dotProduct_comm, mul_right_comm]

/-- The free energy of the isotropic state is `π b/4`. -/
theorem onsager_isotropic (b : ℝ) : onsager b isotropic = π * b / 4 := by
  rw [onsager, alignmentCost_isotropic,
    rodPair_isotropic_left isOrientationDensity_isotropic.integrable, integral_isotropic]
  ring

/-- The difference to the isotropic state: the lost entropy and the interaction of the deviation
`h = ρ - 1/4π` with itself. -/
private theorem onsager_sub_isotropic (b : ℝ) (h : IsOrientationDensity ρ) :
    onsager b ρ - onsager b isotropic
      = alignmentCost ρ
        + b * rodPair (fun n => ρ n - isotropic n) (fun n => ρ n - isotropic n) := by
  have hu : Integrable isotropic (sphereMeasure 3) := isOrientationDensity_isotropic.integrable
  have hh : Integrable (fun n => ρ n - isotropic n) (sphereMeasure 3) := h.integrable.sub hu
  have h0 : ∫ n, ρ n - isotropic n ∂sphereMeasure 3 = 0 := by
    rw [integral_sub h.integrable hu, h.integral_eq_one, integral_isotropic, sub_self]
  have hadd : ∀ f g k : Space3 → ℝ, Integrable f (sphereMeasure 3) →
      Integrable g (sphereMeasure 3) → Integrable k (sphereMeasure 3) →
      rodPair (fun n => f n + g n) k = rodPair f k + rodPair g k := by
    intro f g k hf hg hk
    have hfg : Integrable (fun n => f n + g n) (sphereMeasure 3) := hf.add hg
    rw [rodPair_eq_prod hfg hk, rodPair_eq_prod hf hk, rodPair_eq_prod hg hk,
      ← integral_add (integrable_rodPair hf hk) (integrable_rodPair hg hk)]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  set k := fun n => ρ n - isotropic n with hk
  have hρ : ρ = fun n => isotropic n + k n := funext fun n => by simp [k]
  have hsum : Integrable (fun n => isotropic n + k n) (sphereMeasure 3) := hu.add hh
  have hsplit : rodPair ρ ρ = rodPair isotropic isotropic + rodPair k k := by
    conv_lhs => rw [hρ]
    rw [hadd _ _ _ hu hh hsum, rodPair_comm hu hsum, rodPair_comm hh hsum,
      hadd _ _ _ hu hh hu, hadd _ _ _ hu hh hh, rodPair_comm hh hu,
      rodPair_isotropic_left hh, h0]
    ring
  rw [onsager, onsager, alignmentCost_isotropic, hsplit]
  ring

/-- `0 ≤ |n × m| ≤ 1` bounds the interaction of a deviation of total mass zero. -/
private theorem neg_le_rodPair {k : Space3 → ℝ} (hk : Integrable k (sphereMeasure 3))
    (h0 : ∫ n, k n ∂sphereMeasure 3 = 0) :
    Integrable (fun p : Space3 × Space3 => |k p.1| * |k p.2| / 2
        + (rodSine p.1 p.2 - 1 / 2) * k p.1 * k p.2) ((sphereMeasure 3).prod (sphereMeasure 3))
      ∧ (∀ᵐ p ∂(sphereMeasure 3).prod (sphereMeasure 3),
        0 ≤ |k p.1| * |k p.2| / 2 + (rodSine p.1 p.2 - 1 / 2) * k p.1 * k p.2)
      ∧ ∫ p, (|k p.1| * |k p.2| / 2 + (rodSine p.1 p.2 - 1 / 2) * k p.1 * k p.2)
          ∂(sphereMeasure 3).prod (sphereMeasure 3)
        = (∫ n, |k n| ∂sphereMeasure 3) ^ 2 / 2 + rodPair k k := by
  have h1 : Integrable (fun p : Space3 × Space3 => |k p.1| * |k p.2| / 2)
      ((sphereMeasure 3).prod (sphereMeasure 3)) := (hk.abs.mul_prod hk.abs).div_const 2
  have h2 := integrable_rodPair hk hk
  have h3 : Integrable (fun p : Space3 × Space3 => k p.1 * k p.2 / 2)
      ((sphereMeasure 3).prod (sphereMeasure 3)) := (hk.mul_prod hk).div_const 2
  have he : ∀ p : Space3 × Space3, |k p.1| * |k p.2| / 2
        + (rodSine p.1 p.2 - 1 / 2) * k p.1 * k p.2
      = |k p.1| * |k p.2| / 2 + (rodSine p.1 p.2 * k p.1 * k p.2 - k p.1 * k p.2 / 2) :=
    fun p => by ring
  simp only [he]
  have h4 : Integrable (fun p : Space3 × Space3 =>
      rodSine p.1 p.2 * k p.1 * k p.2 - k p.1 * k p.2 / 2)
      ((sphereMeasure 3).prod (sphereMeasure 3)) := h2.sub h3
  refine ⟨h1.add h4, ?_, ?_⟩
  · filter_upwards [ae_unit_pair] with p hp
    have hK : |rodSine p.1 p.2 - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]
      exact ⟨by linarith [rodSine_nonneg p.1 p.2], by linarith [rodSine_le_one hp.1 hp.2]⟩
    have h5 : |(rodSine p.1 p.2 - 1 / 2) * (k p.1 * k p.2)| ≤ 1 / 2 * (|k p.1| * |k p.2|) := by
      rw [abs_mul, abs_mul (k p.1)]
      exact mul_le_mul_of_nonneg_right hK (by positivity)
    have h6 := (abs_le.1 h5).1
    linarith
  · rw [integral_add h1 h4, integral_sub h2 h3, ← rodPair_eq_prod hk hk, integral_div,
      integral_div, integral_prod_mul (fun n => |k n|) (fun n => |k n|), integral_prod_mul k k,
      h0]
    ring

/-- **For `b ≤ 1` the isotropic state has the lowest free energy.** -/
theorem onsager_isotropic_le (hb : 0 ≤ b) (hb1 : b ≤ 1) (h : IsOrientationDensity ρ) :
    onsager b isotropic ≤ onsager b ρ := by
  have hu : Integrable isotropic (sphereMeasure 3) := isOrientationDensity_isotropic.integrable
  have hk : Integrable (fun n => ρ n - isotropic n) (sphereMeasure 3) := h.integrable.sub hu
  have h0 : ∫ n, ρ n - isotropic n ∂sphereMeasure 3 = 0 := by
    rw [integral_sub h.integrable hu, h.integral_eq_one, integral_isotropic, sub_self]
  obtain ⟨-, hpos, hval⟩ := neg_le_rodPair hk h0
  have h1 := integral_nonneg_of_ae hpos
  rw [hval] at h1
  have h2 := sq_integral_abs_sub_isotropic_le h
  have h3 := alignmentCost_nonneg h
  have h4 := mul_le_mul_of_nonneg_left (show -alignmentCost ρ
    ≤ rodPair (fun n => ρ n - isotropic n) (fun n => ρ n - isotropic n) by linarith) hb
  have h5 := mul_le_of_le_one_left h3 hb1
  rw [← sub_nonneg, onsager_sub_isotropic b h]
  linarith

/-- **For `b ≤ 1` the isotropic state is the only minimizer.** -/
theorem onsager_eq_isotropic_iff (hb : 0 ≤ b) (hb1 : b ≤ 1) (h : IsOrientationDensity ρ) :
    onsager b ρ = onsager b isotropic ↔ ρ =ᵐ[sphereMeasure 3] isotropic := by
  have hu : Integrable isotropic (sphereMeasure 3) := isOrientationDensity_isotropic.integrable
  have hk : Integrable (fun n => ρ n - isotropic n) (sphereMeasure 3) := h.integrable.sub hu
  have h0 : ∫ n, ρ n - isotropic n ∂sphereMeasure 3 = 0 := by
    rw [integral_sub h.integrable hu, h.integral_eq_one, integral_isotropic, sub_self]
  set k := fun n => ρ n - isotropic n with hkdef
  have hsub := onsager_sub_isotropic b h
  rw [← hkdef] at hsub
  constructor
  swap
  · intro hae
    have hk0 : ∀ᵐ n ∂sphereMeasure 3, k n = 0 := by
      filter_upwards [hae] with n hn
      simp [k, hn]
    have h1 : rodPair k k = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hk0] with n hn
      simp [hn]
    have h2 : alignmentCost ρ = 0 := by
      rw [← alignmentCost_isotropic]
      refine integral_congr_ae ?_
      filter_upwards [hae] with n hn
      rw [hn]
    rw [← sub_eq_zero, hsub, h1, h2, mul_zero, add_zero]
  intro heq
  rw [heq, sub_self] at hsub
  obtain ⟨hint, hpos, hval⟩ := neg_le_rodPair hk h0
  have h2 : (∫ n, |k n| ∂sphereMeasure 3) ^ 2 ≤ 2 * alignmentCost ρ :=
    sq_integral_abs_sub_isotropic_le h
  have h3 := alignmentCost_nonneg h
  have h1 := integral_nonneg_of_ae hpos
  rw [hval] at h1
  rcases hb1.lt_or_eq with hlt | rfl
  · refine ae_eq_isotropic_of_alignmentCost_eq_zero h (le_antisymm ?_ h3)
    have h4 := mul_le_mul_of_nonneg_left (show -alignmentCost ρ ≤ rodPair k k by linarith) hb
    by_contra hpos'
    have h5 := mul_lt_of_lt_one_left (not_le.1 hpos') hlt
    linarith
  -- at `b = 1` the bound on the interaction must be attained
  have hzero : ∫ p, (|k p.1| * |k p.2| / 2 + (rodSine p.1 p.2 - 1 / 2) * k p.1 * k p.2)
      ∂(sphereMeasure 3).prod (sphereMeasure 3) = 0 :=
    le_antisymm (by rw [hval]; linarith) (integral_nonneg_of_ae hpos)
  have hae := Measure.ae_ae_of_ae_prod ((integral_eq_zero_iff_of_nonneg_ae hpos hint).1 hzero)
  have hle : ∀ᵐ n ∂sphereMeasure 3, k n ≤ 0 := by
    by_cases hex : ∀ᵐ n ∂sphereMeasure 3, k n ≤ 0
    · exact hex
    obtain ⟨n, hkn, hn, hn0⟩ : ∃ n, 0 < k n ∧ n ⬝ᵥ n = 1 ∧ ∀ᵐ m ∂sphereMeasure 3,
        |k n| * |k m| / 2 + (rodSine n m - 1 / 2) * k n * k m = 0 := by
      by_contra hcon
      refine hex ?_
      filter_upwards [ae_dotProduct_self_eq_one (d := 3), hae] with n hn h0n
      exact not_lt.1 fun hkn => hcon ⟨n, hkn, hn, h0n⟩
    have hnull : ∀ᵐ m ∂sphereMeasure 3, m ≠ n ∧ m ≠ -n :=
      (measure_eq_zero_iff_ae_notMem.1 (sphereMeasure_three_singleton n)).and
        (measure_eq_zero_iff_ae_notMem.1 (sphereMeasure_three_singleton (-n)))
    filter_upwards [hn0, hnull, ae_dotProduct_self_eq_one (d := 3)] with m h0m hne hm
    by_contra hkm
    rw [not_le] at hkm
    rw [abs_of_pos hkn, abs_of_pos hkm] at h0m
    have h6 : rodSine n m * (k n * k m) = 0 := by linear_combination h0m
    have h7 := (mul_eq_zero.1 h6).resolve_right (mul_pos hkn hkm).ne'
    exact (eq_or_eq_neg_of_rodSine_eq_zero hn hm h7).elim hne.1 hne.2
  have hle' : 0 ≤ᵐ[sphereMeasure 3] fun n => -k n := by
    filter_upwards [hle] with n hn using neg_nonneg.2 hn
  have h8 := (integral_eq_zero_iff_of_nonneg_ae hle' hk.neg).1 (by rw [integral_neg, h0, neg_zero])
  filter_upwards [h8] with n hn
  exact sub_eq_zero.1 (neg_eq_zero.1 hn)

/-! ### Hard rods align -/

/-- The density `(1 + ε P₂(n·e))/4π`: rods that prefer the axis `e`. -/
noncomputable def tilted (ε : ℝ) (e n : Space3) : ℝ := (4 * π)⁻¹ * (1 + ε * legendreP2 (n ⬝ᵥ e))

private theorem abs_legendreP2_le (hn : n ⬝ᵥ n = 1) (he : e ⬝ᵥ e = 1) :
    |legendreP2 (n ⬝ᵥ e)| ≤ 1 := by
  have h : (n ⬝ᵥ e) ^ 2 ≤ 1 := by
    have h1 := sum_mul_sq_le_sq_mul_sq univ n e
    simp only [dotProduct, sq] at hn he h1 ⊢
    rwa [hn, he, mul_one] at h1
  rw [legendreP2, abs_le]
  constructor <;> nlinarith [sq_nonneg (n ⬝ᵥ e)]

private theorem integral_legendreP2_axis (he : e ⬝ᵥ e = 1) :
    ∫ n, legendreP2 (n ⬝ᵥ e) ∂sphereMeasure 3 = 0
      ∧ ∫ n, legendreP2 (n ⬝ᵥ e) ^ 2 ∂sphereMeasure 3 = 4 * π / 5 := by
  constructor
  · rw [integral_sphere_zonal he continuous_legendreP2]
    have h : ∫ z in (-1 : ℝ)..1, legendreP2 z = 0 := by
      have h1 : ∀ z : ℝ, legendreP2 z = 3 / 2 * z ^ 2 - 1 / 2 := fun z => by
        rw [legendreP2]; ring
      simp only [h1]
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_pow,
        intervalIntegral.integral_const]
      · norm_num
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [h, mul_zero]
  · rw [integral_sphere_zonal he (f := fun z => legendreP2 z ^ 2) (by fun_prop)]
    have h : ∫ z in (-1 : ℝ)..1, legendreP2 z ^ 2 = 2 / 5 := by
      have h1 : ∀ z : ℝ, legendreP2 z ^ 2 = 9 / 4 * z ^ 4 - 3 / 2 * z ^ 2 + 1 / 4 := fun z => by
        rw [legendreP2]; ring
      simp only [h1]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
        integral_pow, intervalIntegral.integral_const]
      · norm_num
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [h]
    ring

/-- `(1 + x) log (1 + x) ≤ x + x²/2 + 4 |x|³` for `|x| ≤ 1/2`. -/
private theorem one_add_mul_log_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (1 + x) * log (1 + x) ≤ x + x ^ 2 / 2 + 4 * |x| ^ 3 := by
  have h := abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  simp only [sum_range_succ, sum_range_zero, abs_neg, sub_neg_eq_add] at h
  norm_num at h
  have hx' := abs_le.1 hx
  have h1 : |x| ^ 3 / (1 - |x|) ≤ 2 * |x| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  have h2 := (le_abs_self _).trans (h.trans h1)
  have h3 : log (1 + x) ≤ x - x ^ 2 / 2 + 2 * |x| ^ 3 := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + x)
  have h5 : -x ^ 3 ≤ |x| ^ 3 := by
    rw [← abs_pow]
    exact neg_le_abs _
  have h6 := mul_le_mul_of_nonneg_right hx'.2 (pow_nonneg (abs_nonneg x) 3)
  have h7 := pow_nonneg (abs_nonneg x) 3
  have h8 : (1 + x) * (x - x ^ 2 / 2 + 2 * |x| ^ 3)
      = x + x ^ 2 / 2 + (-x ^ 3) / 2 + 2 * |x| ^ 3 + 2 * (x * |x| ^ 3) := by ring
  linarith

/-- **For `b > 16/π` the isotropic state is not a local minimum**: arbitrarily close to it there
are states, with the rods preferring an axis, of lower free energy. -/
theorem exists_onsager_lt_isotropic (hb : 16 / π < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ, IsOrientationDensity ρ ∧ (∀ n, n ⬝ᵥ n = 1 → |ρ n - isotropic n| ≤ δ) ∧
      onsager b ρ < onsager b isotropic := by
  set e : Space3 := ![0, 0, 1] with hedef
  have he : e ⬝ᵥ e = 1 := by simp [e, dotProduct, Fin.sum_univ_three]
  have hgap : 0 < b * π / 160 - 1 / 10 := by
    rw [div_lt_iff₀ pi_pos] at hb
    linarith
  obtain ⟨ε, hε0, hε2, hεδ, hεg⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ε ≤ δ ∧
      4 * ε < b * π / 160 - 1 / 10 := by
    refine ⟨min (min (1 / 2) δ) ((b * π / 160 - 1 / 10) / 5), ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by norm_num) hδ) (by positivity)
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · linarith [min_le_right (min (1 / 2) δ) ((b * π / 160 - 1 / 10) / 5)]
  set P := fun n : Space3 => legendreP2 (n ⬝ᵥ e) with hP
  have hPc : Continuous P := by unfold P dotProduct; fun_prop
  obtain ⟨hP1, hP2⟩ := integral_legendreP2_axis he
  -- the positive part keeps the density nonnegative off the sphere
  set ρ := fun n : Space3 => max (tilted ε e n) 0 with hρdef
  have hpos : ∀ n : Space3, n ⬝ᵥ n = 1 → 0 ≤ tilted ε e n := by
    intro n hn
    have h1 := (abs_le.1 (abs_legendreP2_le hn he)).1
    refine mul_nonneg (by positivity) ?_
    nlinarith
  have hae : ρ =ᵐ[sphereMeasure 3] tilted ε e := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn using max_eq_left (hpos n hn)
  have htc : Continuous (tilted ε e) := by
    unfold tilted
    exact continuous_const.mul (continuous_const.add (continuous_const.mul hPc))
  have hρc : Continuous ρ := htc.max continuous_const
  have hρ1 : ∫ n, ρ n ∂sphereMeasure 3 = 1 := by
    rw [integral_congr_ae hae]
    have h1 : Integrable (fun n => ε * P n) (sphereMeasure 3) :=
      integrable_sphereMeasure_of_continuous (continuous_const.mul hPc)
    simp only [tilted]
    rw [integral_const_mul, integral_add (integrable_const _) h1, integral_const_mul, hP1,
      integral_const, sphereMeasure_three_real_univ, smul_eq_mul]
    field_simp
    ring
  have hρ : IsOrientationDensity ρ :=
    ⟨fun _ => le_max_right _ _, integrable_sphereMeasure_of_continuous hρc, hρ1,
      integrable_sphereMeasure_of_continuous (continuous_negMulLog.comp hρc)⟩
  have hk : ∀ᵐ n ∂sphereMeasure 3, ρ n - isotropic n = (4 * π)⁻¹ * ε * P n := by
    filter_upwards [hae] with n hn
    rw [hn, tilted, isotropic, hP]
    ring
  refine ⟨ρ, hρ, fun n hn => ?_, ?_⟩
  · have h1 : ρ n - isotropic n = (4 * π)⁻¹ * (ε * P n) := by
      rw [show ρ n = tilted ε e n from max_eq_left (hpos n hn), tilted, isotropic, hP]
      ring
    have h2 : (4 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [two_le_pi])
    rw [h1, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 * π)⁻¹),
      abs_of_pos hε0]
    refine (mul_le_of_le_one_left (by positivity) h2).trans ?_
    exact (mul_le_of_le_one_right hε0.le (abs_legendreP2_le hn he)).trans hεδ
  -- the entropy costs `ε²/10`
  have hcost : alignmentCost ρ ≤ ε ^ 2 / 10 + 4 * ε ^ 3 := by
    have hpt : ∀ᵐ n ∂sphereMeasure 3, ρ n * log (4 * π * ρ n)
        ≤ (4 * π)⁻¹ * (ε * P n + ε ^ 2 / 2 * P n ^ 2 + 4 * ε ^ 3) := by
      filter_upwards [hae, ae_dotProduct_self_eq_one (d := 3)] with n hn hn1
      have h1 := abs_legendreP2_le hn1 he
      have hx : |ε * P n| ≤ ε := by
        rw [abs_mul, abs_of_pos hε0]
        exact mul_le_of_le_one_right hε0.le h1
      have h2 := one_add_mul_log_le (hx.trans hε2)
      have h3 : 4 * π * ρ n = 1 + ε * P n := by
        rw [hn, tilted, hP]
        field_simp
      have h4 : ρ n = (4 * π)⁻¹ * (1 + ε * P n) := by rw [hn, tilted, hP]
      rw [h3, h4, mul_assoc]
      refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
      have h5 := pow_le_pow_left₀ (abs_nonneg _) hx 3
      linarith
    have h1 : Integrable (fun n => ε * P n) (sphereMeasure 3) :=
      integrable_sphereMeasure_of_continuous (continuous_const.mul hPc)
    have h2 : Integrable (fun n => ε ^ 2 / 2 * P n ^ 2) (sphereMeasure 3) :=
      integrable_sphereMeasure_of_continuous (continuous_const.mul (hPc.pow 2))
    have h12 : Integrable (fun n => ε * P n + ε ^ 2 / 2 * P n ^ 2) (sphereMeasure 3) := h1.add h2
    have h123 : Integrable (fun n => ε * P n + ε ^ 2 / 2 * P n ^ 2 + 4 * ε ^ 3)
        (sphereMeasure 3) := h12.add (integrable_const _)
    refine (integral_mono_ae hρ.integrable_alignmentCost (h123.const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul, integral_add h12 (integrable_const _), integral_add h1 h2,
      integral_const_mul, integral_const_mul, hP1, hP2, integral_const,
      sphereMeasure_three_real_univ, smul_eq_mul]
    field_simp
    ring
  -- the excluded volume gains `b π ε²/160`
  have hpair : rodPair (fun n => ρ n - isotropic n) (fun n => ρ n - isotropic n)
      = -(π * ε ^ 2 / 160) := by
    have h1 : ∀ᵐ n ∂sphereMeasure 3,
        ∫ m, rodSine n m * (ρ n - isotropic n) * (ρ m - isotropic m) ∂sphereMeasure 3
          = -(π / 32) * (4 * π)⁻¹ * ε ^ 2 * P n ^ 2 := by
      filter_upwards [hk, ae_dotProduct_self_eq_one (d := 3)] with n hn hn1
      have h2 : ∫ m, rodSine n m * (ρ n - isotropic n) * (ρ m - isotropic m) ∂sphereMeasure 3
          = (ρ n - isotropic n) * ε
            * ((∫ m, rodSine n m * legendreP2 (m ⬝ᵥ e) ∂sphereMeasure 3) / (4 * π)) := by
        rw [div_eq_inv_mul, ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hk] with m hm
        rw [hm, hP]
        ring
      rw [h2, integral_rodSine_mul_legendreP2 hn1 he, hn, hP]
      ring
    rw [rodPair, integral_congr_ae h1, integral_const_mul, hP2]
    field_simp
    ring
  rw [← sub_neg, onsager_sub_isotropic b hρ, hpair]
  have h1 := mul_lt_mul_of_pos_left hεg (pow_pos hε0 2)
  have h2 : ε ^ 2 * (4 * ε) = 4 * ε ^ 3 := by ring
  linarith

end PhysicsMath.SoftMatter.LiquidCrystals
