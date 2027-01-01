module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Sums over a row of equally spaced points, and two integrals along the row

The integral over one period of `∑ₙ h(z - nd)` is the integral of `h` over the line. The sum
`∑ₙ 1/(a² + (z - nd)²)` converges, uniformly in `z`. And

`∫ (1/√(ρ² + z²) - 1/√(B² + z²)) dz = 2 log(B/ρ)`, `∫ dz/(ρ² + z²)^(3/2) = 2/ρ²`.

## Main results
- `integral_tsum_sub_int_mul`
- `exists_forall_inv_sq_add_sq_le`, `exists_forall_tsum_inv_sq_add_sq_le`
- `integral_inv_sqrt_sub_inv_sqrt`, `integral_inv_sqrt_cube`
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped Topology

namespace PhysicsMath.Mathematics

variable {d a ρ B : ℝ}

/-- **Unfolding**: the integral of the periodized function over one period is the integral over
the line. -/
theorem integral_tsum_sub_int_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} (hd : 0 < d) (hh : Integrable h) :
    ∫ z in (0 : ℝ)..d, ∑' n : ℤ, h (z - n * d) = ∫ z, h z := by
  have hg : Integrable fun u => h (d * u) := hh.comp_mul_left' hd.ne'
  have hshift : ∀ (n : ℤ) (u : ℝ), h (d * u - n * d) = h (d * (u + ((-n : ℤ) : ℝ))) := by
    intro n u
    congr 1
    push_cast
    ring
  -- the sum of the integrals of the norms over one period is the integral of the norm
  have hnorm : Summable fun n : ℤ => ∫ u in Ioc (0 : ℝ) 1, ‖h (d * (u + (n : ℝ)))‖ := by
    refine (hg.norm.hasSum_intervalIntegral_comp_add_int.summable).congr fun n => ?_
    rw [intervalIntegral.integral_of_le zero_le_one]
  have hint : ∀ n : ℤ, IntegrableOn (fun u => h (d * (u + (n : ℝ)))) (Ioc 0 1) := fun n =>
    (hg.comp_add_right (n : ℝ)).integrableOn
  have key : ∫ u in (0 : ℝ)..1, ∑' n : ℤ, h (d * u - n * d) = ∫ u, h (d * u) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have e : ∀ u : ℝ, ∑' n : ℤ, h (d * u - n * d) = ∑' n : ℤ, h (d * (u + (n : ℝ))) := by
      intro u
      simp only [hshift]
      exact (Equiv.neg ℤ).tsum_eq fun n : ℤ => h (d * (u + (n : ℝ)))
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm hint hnorm,
      ← hg.hasSum_intervalIntegral_comp_add_int.tsum_eq]
    exact tsum_congr fun n => (intervalIntegral.integral_of_le zero_le_one).symm
  rw [intervalIntegral.integral_comp_mul_left (fun z => ∑' n : ℤ, h (z - n * d)) hd.ne',
    Measure.integral_comp_mul_left, mul_zero, mul_one, abs_of_pos (inv_pos.2 hd)] at key
  exact smul_right_injective E (inv_ne_zero hd.ne') key

/-- The points of the row, seen from `|z| ≤ R`, are at least as far as those seen from the
origin, up to a factor. -/
theorem exists_forall_inv_sq_add_sq_le (ha : 0 < a) (hd : 0 < d) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℝ, |z| ≤ R → ∀ n : ℤ,
      (a ^ 2 + (z - n * d) ^ 2)⁻¹ ≤ C * (1 / (1 + (n : ℝ) ^ 2)) := by
  set M := max ((d ^ 2 + 2 * R ^ 2) / a ^ 2) 2 with hM
  have hM0 : 0 ≤ M := le_trans zero_le_two (le_max_right _ _)
  refine ⟨M / d ^ 2, div_nonneg hM0 (sq_nonneg _), fun z hz n => ?_⟩
  have hp : 0 < a ^ 2 + (z - n * d) ^ 2 := add_pos_of_pos_of_nonneg (pow_pos ha 2) (sq_nonneg _)
  have h1 : d ^ 2 + 2 * R ^ 2 ≤ M * a ^ 2 := (div_le_iff₀ (pow_pos ha 2)).1 (le_max_left _ _)
  have h2 : 2 * (z - n * d) ^ 2 ≤ M * (z - n * d) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have h3 : z ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have key : d ^ 2 * (1 + (n : ℝ) ^ 2) ≤ M * (a ^ 2 + (z - n * d) ^ 2) := by
    nlinarith [sq_nonneg (z + (z - n * d))]
  rw [div_mul_div_comm, mul_one, inv_eq_one_div,
    div_le_div_iff₀ hp (mul_pos (pow_pos hd 2) (by positivity)), one_mul]
  exact key

theorem summable_one_div_one_add_int_sq : Summable fun n : ℤ => 1 / (1 + (n : ℝ) ^ 2) := by
  have h : Summable fun n : ℤ => 1 / (n : ℝ) ^ 2 := summable_one_div_int_pow.2 one_lt_two
  refine Summable.of_norm_bounded_eventually h ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n (hn : n ≠ 0)
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := pow_two_pos_of_ne_zero (Int.cast_ne_zero.2 hn)
  rw [norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le hn' (le_add_of_nonneg_left zero_le_one)

theorem summable_inv_sq_add_sq (ha : 0 < a) (hd : 0 < d) (z : ℝ) :
    Summable fun n : ℤ => (a ^ 2 + (z - n * d) ^ 2)⁻¹ := by
  obtain ⟨C, -, h⟩ := exists_forall_inv_sq_add_sq_le ha hd |z|
  exact Summable.of_nonneg_of_le (fun n => inv_nonneg.2 (by positivity)) (h z le_rfl)
    (summable_one_div_one_add_int_sq.mul_left C)

/-- The sum over the row is bounded uniformly in the position along the row. -/
theorem exists_forall_tsum_inv_sq_add_sq_le (ha : 0 < a) (hd : 0 < d) :
    ∃ C, ∀ z : ℝ, ∑' n : ℤ, (a ^ 2 + (z - n * d) ^ 2)⁻¹ ≤ C := by
  obtain ⟨C, -, h⟩ := exists_forall_inv_sq_add_sq_le ha hd d
  refine ⟨∑' n : ℤ, C * (1 / (1 + (n : ℝ) ^ 2)), fun z => ?_⟩
  have hper : Function.Periodic (fun z => ∑' n : ℤ, (a ^ 2 + (z - n * d) ^ 2)⁻¹) d := by
    intro z
    dsimp only
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun n : ℤ => (a ^ 2 + (z + d - n * d) ^ 2)⁻¹]
    refine tsum_congr fun n => ?_
    rw [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
    ring
  obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ hd z
  have hy' : |y| ≤ d := abs_le.2 ⟨(neg_nonpos.2 hd.le).trans hy.1, hy.2.le⟩
  rw [e]
  exact (summable_inv_sq_add_sq ha hd y).tsum_le_tsum (h y hy')
    (summable_one_div_one_add_int_sq.mul_left C)

/-- An even function whose integral over the positive half is known. -/
private theorem integrable_comp_sq_and_integral {f F : ℝ → ℝ} {L : ℝ}
    (hF : ∀ z, HasDerivAt F (f (z ^ 2)) z) (h0 : F 0 = 0) (hf : ∀ z, 0 ≤ f (z ^ 2))
    (hlim : Tendsto F atTop (𝓝 L)) :
    Integrable (fun z => f (z ^ 2)) ∧ ∫ z, f (z ^ 2) = 2 * L := by
  have hi : IntegrableOn (fun z => f (z ^ 2)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun z _ => hF z) (fun z _ => hf z) hlim
  have hv : ∫ z in Ioi 0, f (z ^ 2) = L := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun z _ => hF z) (fun z _ => hf z) hlim, h0,
      sub_zero]
  have h2 : IntegrableOn (fun z => f (z ^ 2)) (Iic 0) := by
    have h3 := IntegrableOn.comp_neg_Iic (c := (0 : ℝ)) (f := fun z => f (z ^ 2))
      (by
        rw [neg_zero]
        exact hi.congr_set_ae Ioi_ae_eq_Ici.symm)
    simpa only [neg_sq] using h3
  have h3 := h2.union hi
  rw [Iic_union_Ioi, integrableOn_univ] at h3
  refine ⟨h3, ?_⟩
  have h4 := integral_comp_abs (f := fun z => f (z ^ 2))
  simp only [sq_abs] at h4
  rw [h4, hv]

private theorem tendsto_sqrt_div_self (ρ : ℝ) :
    Tendsto (fun z : ℝ => √(ρ ^ 2 + z ^ 2) / z) atTop (𝓝 1) := by
  have h : Tendsto (fun z : ℝ => √((ρ / z) ^ 2 + 1)) atTop (𝓝 (√(0 ^ 2 + 1))) :=
    (((tendsto_const_nhds.div_atTop tendsto_id).pow 2).add_const 1).sqrt
  rw [zero_pow two_ne_zero, zero_add, sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  have e : (ρ / z) ^ 2 + 1 = (ρ ^ 2 + z ^ 2) / z ^ 2 := by
    have := hz.ne'
    field_simp
  rw [e, sqrt_div (by positivity), sqrt_sq hz.le]

private theorem hasDerivAt_arsinh_div (hρ : 0 < ρ) (z : ℝ) :
    HasDerivAt (fun z => arsinh (z / ρ)) (√(ρ ^ 2 + z ^ 2))⁻¹ z := by
  refine ((hasDerivAt_id' z).div_const ρ).arsinh.congr_deriv ?_
  have e : 1 + (z / ρ) ^ 2 = (ρ ^ 2 + z ^ 2) / ρ ^ 2 := by
    have := hρ.ne'
    field_simp
  rw [e, sqrt_div (by positivity), sqrt_sq hρ.le, smul_eq_mul]
  have := hρ.ne'
  have : √(ρ ^ 2 + z ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  field_simp

private theorem integrable_and_integral_inv_sqrt_sub (hρ : 0 < ρ) (hB : ρ ≤ B) :
    Integrable (fun z => (√(ρ ^ 2 + z ^ 2))⁻¹ - (√(B ^ 2 + z ^ 2))⁻¹) ∧
      ∫ z, ((√(ρ ^ 2 + z ^ 2))⁻¹ - (√(B ^ 2 + z ^ 2))⁻¹) = 2 * log (B / ρ) := by
  have hB0 : 0 < B := hρ.trans_le hB
  refine integrable_comp_sq_and_integral
    (f := fun s => (√(ρ ^ 2 + s))⁻¹ - (√(B ^ 2 + s))⁻¹)
    (F := fun z => arsinh (z / ρ) - arsinh (z / B))
    (fun z => (hasDerivAt_arsinh_div hρ z).sub (hasDerivAt_arsinh_div hB0 z))
    (by simp) (fun z => ?_) ?_
  · refine sub_nonneg.2 (inv_anti₀ (sqrt_pos.2 (by positivity)) (sqrt_le_sqrt ?_))
    exact add_le_add (pow_le_pow_left₀ hρ.le hB 2) le_rfl
  · have h1 : ∀ c : ℝ, Tendsto (fun z : ℝ => 1 + √(c ^ 2 + z ^ 2) / z) atTop (𝓝 (1 + 1)) :=
      fun c => (tendsto_sqrt_div_self c).const_add 1
    have h2 := (((h1 ρ).div (h1 B) (by norm_num)).log (by norm_num)).add_const (log (B / ρ))
    rw [div_self (by norm_num : (1 : ℝ) + 1 ≠ 0), log_one, zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with z hz
    have e : ∀ c : ℝ, 0 < c → arsinh (z / c) = log (z / c * (1 + √(c ^ 2 + z ^ 2) / z)) := by
      intro c hc
      have e1 : 1 + (z / c) ^ 2 = (c ^ 2 + z ^ 2) / c ^ 2 := by
        have := hc.ne'
        field_simp
      rw [arsinh, e1, sqrt_div (by positivity), sqrt_sq hc.le]
      congr 1
      have := hc.ne'
      have := hz.ne'
      field_simp
    have hp : ∀ c : ℝ, 0 < 1 + √(c ^ 2 + z ^ 2) / z := fun c =>
      add_pos_of_pos_of_nonneg one_pos (div_nonneg (sqrt_nonneg _) hz.le)
    rw [e ρ hρ, e B hB0, Pi.div_apply, log_mul (div_pos hz hρ).ne' (hp ρ).ne',
      log_mul (div_pos hz hB0).ne' (hp B).ne', log_div (hp ρ).ne' (hp B).ne',
      log_div hz.ne' hρ.ne', log_div hz.ne' hB0.ne', log_div hB0.ne' hρ.ne']
    ring

theorem integrable_inv_sqrt_sub_inv_sqrt (hρ : 0 < ρ) (hB : ρ ≤ B) :
    Integrable fun z => (√(ρ ^ 2 + z ^ 2))⁻¹ - (√(B ^ 2 + z ^ 2))⁻¹ :=
  (integrable_and_integral_inv_sqrt_sub hρ hB).1

/-- `∫ (1/√(ρ² + z²) - 1/√(B² + z²)) dz = 2 log(B/ρ)`. -/
theorem integral_inv_sqrt_sub_inv_sqrt (hρ : 0 < ρ) (hB : ρ ≤ B) :
    ∫ z, ((√(ρ ^ 2 + z ^ 2))⁻¹ - (√(B ^ 2 + z ^ 2))⁻¹) = 2 * log (B / ρ) :=
  (integrable_and_integral_inv_sqrt_sub hρ hB).2

private theorem integrable_and_integral_inv_sqrt_cube (hρ : 0 < ρ) :
    Integrable (fun z => (√(ρ ^ 2 + z ^ 2) ^ 3)⁻¹) ∧
      ∫ z, (√(ρ ^ 2 + z ^ 2) ^ 3)⁻¹ = 2 * (ρ ^ 2)⁻¹ := by
  refine integrable_comp_sq_and_integral (f := fun s => (√(ρ ^ 2 + s) ^ 3)⁻¹)
    (F := fun z => z / √(ρ ^ 2 + z ^ 2) * (ρ ^ 2)⁻¹) (fun z => ?_) (by simp)
    (fun z => inv_nonneg.2 (pow_nonneg (sqrt_nonneg _) 3)) ?_
  · have hp : 0 < ρ ^ 2 + z ^ 2 := by positivity
    have h := ((hasDerivAt_id' z).div (((hasDerivAt_pow 2 z).const_add (ρ ^ 2)).sqrt hp.ne')
      (sqrt_pos.2 hp).ne').mul_const (ρ ^ 2)⁻¹
    refine h.congr_deriv ?_
    have h2 : √(ρ ^ 2 + z ^ 2) ^ 2 = ρ ^ 2 + z ^ 2 := sq_sqrt hp.le
    have := (sqrt_pos.2 hp).ne'
    have := hρ.ne'
    push_cast
    field_simp
    linear_combination h2
  · have h := ((tendsto_sqrt_div_self ρ).inv₀ one_ne_zero).mul_const (ρ ^ 2)⁻¹
    rw [inv_one, one_mul] at h
    exact h.congr fun z => by rw [inv_div]

theorem integrable_inv_sqrt_cube (hρ : 0 < ρ) :
    Integrable fun z => (√(ρ ^ 2 + z ^ 2) ^ 3)⁻¹ :=
  (integrable_and_integral_inv_sqrt_cube hρ).1

/-- `∫ dz/(ρ² + z²)^(3/2) = 2/ρ²`. -/
theorem integral_inv_sqrt_cube (hρ : 0 < ρ) :
    ∫ z, (√(ρ ^ 2 + z ^ 2) ^ 3)⁻¹ = 2 * (ρ ^ 2)⁻¹ :=
  (integrable_and_integral_inv_sqrt_cube hρ).2

end PhysicsMath.Mathematics
