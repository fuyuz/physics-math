module

public import PhysicsMath.Mathematics.FermiDifferences
public import PhysicsMath.Mathematics.FermiTail

/-!
# Integrals over two energies with three Fermi functions

With `f(x) = 1/(eˣ + 1)`,

`∫∫ f(x/T) f(-y/T) f(-(e + x - y)/T) dx dy = (e² + π²T²)/(2(1 + e^{-e/T}))`.

Pure analysis; no physical assumption is used.

## Main results
- `integral_fermi_neg_mul_fermi_sub`: `∫ f(-x) f(x - a) dx = a/(1 - e^{-a})`
- `integral_id_mul_fermi_shifts`: `∫₀^∞ v (f(v - b) + f(v + b)) dv = b²/2 + π²/6`
- `integral_fermi_pair`: the double integral
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set Filter
open scoped Topology

variable {a b T e : ℝ}

/-- `f(-x) f(x - a) = (f(x - a) - f(x))/(1 - e^{-a})`. -/
theorem fermi_neg_mul_fermi_sub (ha : a ≠ 0) (x : ℝ) :
    fermi (-x) * fermi (x - a) = (fermi (x - a) - fermi x) / (1 - exp (-a)) := by
  have h1 : 1 - exp (-a) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => ha (neg_eq_zero.1 ((exp_eq_one_iff _).1 h.symm))
  rw [eq_div_iff h1]
  have hx : exp x + 1 ≠ 0 := by positivity
  have hxa : exp x + exp a ≠ 0 := by positivity
  rw [fermi, fermi, fermi, exp_neg, exp_sub, exp_neg]
  have := (exp_pos x).ne'
  have := (exp_pos a).ne'
  field_simp
  ring

private theorem integrable_fermi_neg_mul_fermi (ha : a ≠ 0) (hT : 0 < T) :
    Integrable fun x => fermi (-(x / T)) * fermi ((x - a) / T) := by
  have h := (integrable_fermi_sub a 0 hT hT).div_const (1 - exp (-(a / T)))
  simp only [sub_zero] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [sub_div x a T, fermi_neg_mul_fermi_sub (div_ne_zero ha hT.ne')]

/-- `∫ f(-x/T) f((x - a)/T) dx = a/(1 - e^{-a/T})`. -/
theorem integral_fermi_neg_mul_fermi_sub (ha : a ≠ 0) (hT : 0 < T) :
    ∫ x, fermi (-(x / T)) * fermi ((x - a) / T) = a / (1 - exp (-(a / T))) := by
  have e : ∀ x, fermi (-(x / T)) * fermi ((x - a) / T)
      = (fermi ((x - a) / T) - fermi ((x - 0) / T)) / (1 - exp (-(a / T))) := fun x => by
    rw [sub_zero, sub_div x a T, fermi_neg_mul_fermi_sub (div_ne_zero ha hT.ne')]
  simp only [e]
  rw [integral_div, integral_fermi_sub a 0 hT hT, sub_zero]

/-! ### The first moment of two shifted Fermi functions -/

private theorem integrableOn_mul_fermi_shift (b c : ℝ) :
    IntegrableOn (fun u => (u + c) * fermi u) (Ioi b) := by
  have h1 : IntegrableOn (fun u => u * fermi u) (Ioi b) := by
    have h2 : IntervalIntegrable (fun u => u * fermi u) volume b 0 :=
      (continuous_id.mul continuous_fermi).intervalIntegrable _ _
    rcases le_total b 0 with hb | hb
    · rw [← Ioc_union_Ioi_eq_Ioi hb]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1 h2).union integrableOn_mul_fermi
    · exact integrableOn_mul_fermi.mono_set (Ioi_subset_Ioi hb)
  refine (h1.add ((integrableOn_fermi_Ioi b).const_mul c)).congr_fun (fun u _ => ?_)
    measurableSet_Ioi
  simp only [Pi.add_apply]
  ring

private theorem preimage_shift (b : ℝ) : (fun v : ℝ => v + -b) ⁻¹' Ioi (-b) = Ioi 0 := by
  rw [preimage_add_const_Ioi, sub_self]

private theorem integrableOn_mul_fermi_sub_shift (b : ℝ) :
    IntegrableOn (fun v => v * fermi (v - b)) (Ioi 0) := by
  have h := ((measurePreserving_add_right volume (-b)).integrableOn_comp_preimage
    (Homeomorph.addRight (-b)).measurableEmbedding).2 (integrableOn_mul_fermi_shift (-b) b)
  rw [preimage_shift] at h
  refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
  simp only [Function.comp_apply]
  rw [← sub_eq_add_neg, sub_add_cancel]

private theorem integral_mul_fermi_sub_shift (b : ℝ) :
    ∫ v in Ioi (0 : ℝ), v * fermi (v - b) = ∫ u in Ioi (-b), (u + b) * fermi u := by
  have h := (measurePreserving_add_right volume (-b)).setIntegral_preimage_emb
    (Homeomorph.addRight (-b)).measurableEmbedding (fun u => (u + b) * fermi u) (Ioi (-b))
  rw [preimage_shift] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  rw [← sub_eq_add_neg, sub_add_cancel]

/-- `∫₀^∞ v (f(v - b) + f(v + b)) dv = b²/2 + π²/6`. -/
theorem integral_id_mul_fermi_shifts (b : ℝ) :
    ∫ v in Ioi (0 : ℝ), (v * fermi (v - b) + v * fermi (v + b)) = b ^ 2 / 2 + π ^ 2 / 6 := by
  have hp : IntegrableOn (fun v => v * fermi (v + b)) (Ioi 0) := by
    simpa only [sub_neg_eq_add] using integrableOn_mul_fermi_sub_shift (-b)
  rw [integral_add (integrableOn_mul_fermi_sub_shift b) hp, integral_mul_fermi_sub_shift]
  have e2 : ∫ v in Ioi (0 : ℝ), v * fermi (v + b) = ∫ u in Ioi b, (u + -b) * fermi u := by
    have h := integral_mul_fermi_sub_shift (-b)
    simpa only [sub_neg_eq_add, neg_neg] using h
  rw [e2]
  -- move both lower limits to zero
  have move : ∀ l c : ℝ, ∫ u in Ioi l, (u + c) * fermi u
      = (∫ u in l..0, (u + c) * fermi u) + ∫ u in Ioi (0 : ℝ), (u + c) * fermi u := by
    intro l c
    rw [← intervalIntegral.integral_interval_add_Ioi (integrableOn_mul_fermi_shift l c)
      (integrableOn_mul_fermi_shift 0 c)]
  have split : ∀ c : ℝ, ∫ u in Ioi (0 : ℝ), (u + c) * fermi u
      = π ^ 2 / 12 + c * ∫ u in Ioi (0 : ℝ), fermi u := by
    intro c
    have e : ∀ u : ℝ, (u + c) * fermi u = u * fermi u + c * fermi u := fun u => by ring
    simp only [e]
    rw [integral_add integrableOn_mul_fermi ((integrableOn_fermi_Ioi 0).const_mul c),
      integral_const_mul, integral_mul_fermi]
  -- the finite pieces, reflected with `f(-u) = 1 - f(u)`
  have hint : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 b := fun f hf =>
    hf.intervalIntegrable _ _
  have reflected : ∫ u in (-b)..0, (u + b) * fermi u
      = b ^ 2 / 2 - ∫ u in (0 : ℝ)..b, (b - u) * fermi u := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := b)
      (fun u => (u + b) * fermi u)
    rw [neg_zero] at h
    rw [← h]
    have e : ∀ u : ℝ, (-u + b) * fermi (-u) = (b - u) - (b - u) * fermi u := fun u => by
      rw [fermi_neg]
      ring
    have h1 : IntervalIntegrable (fun u : ℝ => b - u) volume 0 b := hint _ (by fun_prop)
    have h2 : IntervalIntegrable (fun u => (b - u) * fermi u) volume 0 b :=
      hint _ ((continuous_const.sub continuous_id).mul continuous_fermi)
    have h3 : IntervalIntegrable (fun _ : ℝ => b) volume 0 b := hint _ continuous_const
    have h4 : IntervalIntegrable (fun u : ℝ => u) volume 0 b := hint _ continuous_id
    simp only [e]
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_sub h3 h4,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have other : ∫ u in b..0, (u + -b) * fermi u = ∫ u in (0 : ℝ)..b, (b - u) * fermi u := by
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  rw [move (-b) b, move b (-b), split, split, reflected, other]
  ring

/-! ### The double integral -/

/-- `x/(eˣ - 1)` is integrable on the half line, with the integral `π²/6`. -/
private theorem integral_id_div_exp_sub_one :
    IntegrableOn (fun x : ℝ => x / (exp x - 1)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x / (exp x - 1) = π ^ 2 / 6 := by
  have h : ∫ x in Ioi (0 : ℝ), x / (exp x - 1) = π ^ 2 / 6 := by
    have h := integral_rpow_div_exp_sub_one (s := 2) one_lt_two
    have e : (2 : ℝ) - 1 = 1 := by norm_num
    have one : Gamma 2 = 1 := by simp
    simp only [e, rpow_one, one, one_mul, rpow_two] at h
    rw [h, hasSum_zeta_two.tsum_eq]
  refine ⟨Integrable.of_integral_ne_zero ?_, h⟩
  rw [h]
  positivity

/-- `∫ f(u - b) u/(1 - e^{-u}) du = (b² + π²)/(2(1 + e^{-b}))`, and the integrand is
integrable. -/
private theorem integral_fermi_mul_bose (b : ℝ) :
    Integrable (fun u => fermi (u - b) * (u / (1 - exp (-u)))) ∧
      ∫ u, fermi (u - b) * (u / (1 - exp (-u))) = (b ^ 2 + π ^ 2) / (2 * (1 + exp (-b))) := by
  set h : ℝ → ℝ := fun u => u * fermi (u - b) + u / (exp u - 1) with hh
  have hc : 1 + exp (-b) ≠ 0 := by positivity
  -- partial fractions
  have pf : ∀ u : ℝ, u ≠ 0 → fermi (u - b) * (u / (1 - exp (-u))) = h u / (1 + exp (-b)) := by
    intro u hu
    have h1 : exp u - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h => hu ((exp_eq_one_iff u).1 h)
    have h2 : exp u + exp b ≠ 0 := by positivity
    have e : 1 - exp (-u) = (exp u - 1) / exp u := by
      rw [exp_neg, eq_div_iff (exp_pos u).ne', sub_mul, one_mul, inv_mul_cancel₀ (exp_pos u).ne']
    rw [eq_div_iff hc, hh]
    dsimp only
    rw [e, fermi, exp_sub, exp_neg]
    have := (exp_pos u).ne'
    have := (exp_pos b).ne'
    field_simp
    ring
  -- the values at negative arguments
  have refl : ∀ v : ℝ, v ≠ 0 → h (-v) = v * fermi (v + b) + v / (exp v - 1) := by
    intro v hv
    have h1 : exp v - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h => hv ((exp_eq_one_iff v).1 h)
    have h2 : 1 - exp v ≠ 0 := by
      intro h
      exact h1 (by linear_combination -h)
    have e1 : fermi (-v - b) = 1 - fermi (v + b) := by
      rw [← fermi_neg, neg_add']
    have e2 : -v / (exp (-v) - 1) = v + v / (exp v - 1) := by
      have := (exp_pos v).ne'
      rw [exp_neg, inv_eq_one_div, div_sub_one this, div_div_eq_mul_div]
      field_simp
      ring
    rw [hh]
    dsimp only
    rw [e1, e2]
    ring
  have hB := integral_id_div_exp_sub_one
  have hpos : IntegrableOn h (Ioi 0) := (integrableOn_mul_fermi_sub_shift b).add hB.1
  have hm : IntegrableOn (fun v => v * fermi (v + b)) (Ioi 0) := by
    simpa only [sub_neg_eq_add] using integrableOn_mul_fermi_sub_shift (-b)
  have hneg : IntegrableOn (fun v => h (-v)) (Ioi 0) :=
    (hm.add hB.1).congr_fun (fun v (hv : 0 < v) => (refl v hv.ne').symm) measurableSet_Ioi
  have hIic : IntegrableOn h (Iic 0) := by
    have h2 : (fun v => h (- -v)) = h := funext fun v => by rw [neg_neg]
    have h1 := hneg.comp_neg
    rw [h2, neg_Ioi, neg_zero] at h1
    rwa [integrableOn_Iic_iff_integrableOn_Iio]
  have hi : Integrable h := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hpos
  have hae : (fun u => fermi (u - b) * (u / (1 - exp (-u))))
      =ᵐ[volume] fun u => h u / (1 + exp (-b)) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with u hu using pf u hu
  refine ⟨(hi.div_const _).congr hae.symm, ?_⟩
  have total : ∫ u, h u = (b ^ 2 + π ^ 2) / 2 := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hIic hpos]
    have e : ∫ u in Iic (0 : ℝ), h u
        = ∫ v in Ioi (0 : ℝ), (v * fermi (v + b) + v / (exp v - 1)) := by
      have h1 := integral_comp_neg_Ioi (0 : ℝ) h
      rw [neg_zero] at h1
      rw [← h1]
      exact setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => refl v hv.ne'
    have e' : ∫ u in Ioi (0 : ℝ), h u
        = ∫ v in Ioi (0 : ℝ), (v * fermi (v - b) + v / (exp v - 1)) := by
      simp only [hh]
    rw [e, e', integral_add hm hB.1, integral_add (integrableOn_mul_fermi_sub_shift b) hB.1]
    have hs := integral_id_mul_fermi_shifts b
    rw [integral_add (integrableOn_mul_fermi_sub_shift b) hm] at hs
    rw [hB.2]
    linear_combination hs
  rw [integral_congr_ae hae, integral_div, total, div_div]

/-- **The double integral with three Fermi functions**:
`∫∫ f(x/T) f(-y/T) f(-(e + x - y)/T) = (e² + π²T²)/(2(1 + e^{-e/T}))`, and the integrand is
integrable over the plane. -/
theorem integral_fermi_pair (e : ℝ) (hT : 0 < T) :
    Integrable (fun p : ℝ × ℝ => fermi (p.1 / T) * fermi (-(p.2 / T))
        * fermi (-((e + p.1 - p.2) / T))) (volume.prod volume) ∧
      ∫ p : ℝ × ℝ, fermi (p.1 / T) * fermi (-(p.2 / T)) * fermi (-((e + p.1 - p.2) / T))
          ∂volume.prod volume
        = (e ^ 2 + π ^ 2 * T ^ 2) / (2 * (1 + exp (-(e / T)))) := by
  set F : ℝ × ℝ → ℝ := fun p => fermi (p.1 / T) * fermi (-(p.2 / T))
    * fermi (-((e + p.1 - p.2) / T)) with hF
  have hFc : Continuous F := by
    have := continuous_fermi
    fun_prop
  have hF0 : ∀ p, 0 ≤ F p := fun p =>
    mul_nonneg (mul_nonneg (fermi_pos _).le (fermi_pos _).le) (fermi_pos _).le
  have hin : ∀ x y : ℝ, F (x, y)
      = fermi (x / T) * (fermi (-(y / T)) * fermi ((y - (e + x)) / T)) := fun x y => by
    rw [hF]
    dsimp only
    rw [show -((e + x - y) / T) = (y - (e + x)) / T by ring, mul_assoc]
  have hae : ∀ᵐ x : ℝ, e + x ≠ 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (-e))] with x hx h
    exact hx (eq_neg_of_add_eq_zero_right h)
  have inner : ∀ᵐ x : ℝ, Integrable (fun y => F (x, y)) ∧ ∫ y, F (x, y)
      = fermi (x / T) * ((e + x) / (1 - exp (-((e + x) / T)))) := by
    filter_upwards [hae] with x hx
    simp only [hin]
    exact ⟨(integrable_fermi_neg_mul_fermi hx hT).const_mul _,
      by rw [integral_const_mul, integral_fermi_neg_mul_fermi_sub hx hT]⟩
  -- the outer integrand in the variable `u = (e + x)/T`
  set G : ℝ → ℝ := fun u => fermi (u - e / T) * (u / (1 - exp (-u))) with hG
  have hGi := integral_fermi_mul_bose (e / T)
  have hout : ∀ x : ℝ, fermi (x / T) * ((e + x) / (1 - exp (-((e + x) / T))))
      = T * G ((x + e) / T) := fun x => by
    rw [hG]
    dsimp only
    rw [show (x + e) / T - e / T = x / T by ring, add_comm x e]
    have := hT.ne'
    field_simp
  have hGx : Integrable fun x => T * G ((x + e) / T) :=
    ((hGi.1.comp_div hT.ne').comp_add_right e).const_mul T
  have hint : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff hFc.aestronglyMeasurable).2 ⟨inner.mono fun x h => h.1, ?_⟩
    refine hGx.congr ?_
    filter_upwards [inner] with x hx
    simp only [Real.norm_of_nonneg (hF0 _)]
    rw [hx.2, hout]
  refine ⟨hint, ?_⟩
  rw [integral_prod F hint]
  have h1 : ∫ x, ∫ y, F (x, y) = ∫ x, T * G ((x + e) / T) := by
    refine integral_congr_ae ?_
    filter_upwards [inner] with x hx
    rw [hx.2, hout]
  rw [h1, integral_const_mul, integral_add_right_eq_self (fun x => G (x / T)) e,
    Measure.integral_comp_div, abs_of_pos hT, smul_eq_mul, hGi.2]
  have := hT.ne'
  field_simp

end PhysicsMath.Mathematics
