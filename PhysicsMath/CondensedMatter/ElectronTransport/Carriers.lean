module

public import Mathlib.Analysis.Complex.Basic
public import PhysicsMath.CondensedMatter.ElectronTransport.Drude

/-!
# Several kinds of carriers

Species `i` with the conductivity `σᵢ > 0` without field and the mobility `μᵢ = qᵢτᵢ/mᵢ`, whose
sign is that of the charge, in a magnetic field `B` along `z`. In the plane, with vectors written
as complex numbers `x + iy`, Drude's law of each species (`drude_law`) says
`jᵢ = σᵢ E/(1 + iμᵢB)`, so the total current is `j = S(B) E` with `S(B) = Σ σᵢ/(1 + iμᵢB)`.
For a current along `x`, `ρ_xx = Re (1/S)` and `ρ_xy = E_y/j_x = Im (1/S)`.

## Physical assumptions
Those of `Drude.lean` for each species; the species do not scatter into each other.

## Main definitions
- `planeConductivity`: `S(B)`; `resistivityXX`, `resistivityXY`

## Main results
- `total_current_eq`: `S(B)` from the Drude equations
- `resistivityXX_zero_le`, `resistivityXX_eq_zero_field_iff`: **the magnetoresistance is never
  negative**, and vanishes exactly if all mobilities are equal
- `tendsto_hall_coefficient_small_field`, `hall_coefficient_two_species`,
  `exists_hole_like_hall_coefficient`
- `tendsto_resistivity_strong_field`, `tendsto_resistivityXX_compensated`

## References
- P. Drude, *Zur Elektronentheorie der Metalle*, Ann. Phys. **306**, 566 (1900)
- E. H. Hall, *On a New Action of the Magnet on Electric Currents*, Am. J. Math. **2**, 287 (1879)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 1 and 12
-/

@[expose] public section

open Complex Filter Finset
open scoped Topology RealInnerProductSpace

namespace PhysicsMath.CondensedMatter.ElectronTransport

variable {ι : Type*} [Fintype ι] {σ μ : ι → ℝ} {B : ℝ}

/-- The conductivity `S(B) = Σ σᵢ/(1 + iμᵢB)` in the plane, as a complex number. -/
noncomputable def planeConductivity (σ μ : ι → ℝ) (B : ℝ) : ℂ := ∑ i, σ i / (1 + I * (μ i * B))

/-- The resistivity along the current, `Re (1/S)`. -/
noncomputable def resistivityXX (σ μ : ι → ℝ) (B : ℝ) : ℝ := ((planeConductivity σ μ B)⁻¹).re

/-- The Hall resistivity `E_y/j_x = Im (1/S)`. -/
noncomputable def resistivityXY (σ μ : ι → ℝ) (B : ℝ) : ℝ := ((planeConductivity σ μ B)⁻¹).im

/-- The complex number of the components of a vector in the plane perpendicular to the field. -/
noncomputable def planeNumber (u : Vec3) : ℂ := u 0 + I * u 1

/-- Drude's equation `m u/τ = q (E + u × B)` with `B` along `z` in complex notation:
`(1 + iμB) u = μ E` with `μ = qτ/m`. -/
theorem planeNumber_drift {q m τ : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0) {E u : Vec3} {B : ℝ}
    (h : (m / τ) • u = q • (E + cross u (EuclideanSpace.single 2 B))) :
    (1 + I * (q * τ / m * B : ℝ)) * planeNumber u = (q * τ / m : ℝ) * planeNumber E := by
  have h0 := congrArg (fun v : Vec3 => v 0) h
  have h1 := congrArg (fun v : Vec3 => v 1) h
  have c0 : cross u (EuclideanSpace.single 2 B) 0 = u 1 * B := by
    simp [cross, crossProduct]
  have c1 : cross u (EuclideanSpace.single 2 B) 1 = -(u 0 * B) := by
    simp [cross, crossProduct]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, c0, c1] at h0 h1
  have e0 : u 0 = q * τ / m * (E 0 + u 1 * B) := by
    field_simp at h0 ⊢
    linear_combination h0
  have e1 : u 1 = q * τ / m * (E 1 - u 0 * B) := by
    field_simp at h1 ⊢
    linear_combination h1
  unfold planeNumber
  refine Complex.ext ?_ ?_
  · simp only [mul_re, add_re, add_im, mul_im, one_re, one_im, I_re, I_im, ofReal_re, ofReal_im]
    linear_combination e0
  · simp only [mul_re, add_re, add_im, mul_im, one_re, one_im, I_re, I_im, ofReal_re, ofReal_im]
    linear_combination e1

/-- **The total conductivity**: if every species obeys Drude's equation, the current
`Σ qᵢnᵢuᵢ` is `S(B) E` with `σᵢ = nᵢqᵢ²τᵢ/mᵢ` and `μᵢ = qᵢτᵢ/mᵢ`. -/
theorem total_current_eq {q n m τ : ι → ℝ} (hm : ∀ i, m i ≠ 0) (hτ : ∀ i, τ i ≠ 0) {E : Vec3}
    {u : ι → Vec3}
    (h : ∀ i, (m i / τ i) • u i = q i • (E + cross (u i) (EuclideanSpace.single 2 B))) :
    ∑ i, ((q i * n i : ℝ) : ℂ) * planeNumber (u i)
      = planeConductivity (fun i => n i * q i ^ 2 * τ i / m i) (fun i => q i * τ i / m i) B
        * planeNumber E := by
  rw [planeConductivity, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have d := planeNumber_drift (hm i) (hτ i) (h i)
  have ne : (1 : ℂ) + I * (q i * τ i / m i * B : ℝ) ≠ 0 := fun h => by
    simpa using congrArg re h
  have e : ((n i * q i ^ 2 * τ i / m i : ℝ) : ℂ)
      = ((q i * n i : ℝ) : ℂ) * ((q i * τ i / m i : ℝ) : ℂ) := by
    push_cast
    ring
  have e' : (1 : ℂ) + I * (((q i * τ i / m i : ℝ) : ℂ) * (B : ℂ))
      = 1 + I * (q i * τ i / m i * B : ℝ) := by
    push_cast
    ring
  rw [e, e', div_mul_eq_mul_div, eq_div_iff ne, mul_assoc, mul_assoc, ← d]
  ring

/-- The weight `σᵢ/(1 + μᵢ²B²)`. -/
private noncomputable def weight (σ μ : ι → ℝ) (B : ℝ) (i : ι) : ℝ := σ i / (1 + (μ i * B) ^ 2)

private theorem planeConductivity_eq (σ μ : ι → ℝ) (B : ℝ) :
    planeConductivity σ μ B
      = (∑ i, weight σ μ B i : ℝ) - I * (B * ∑ i, weight σ μ B i * μ i : ℝ) := by
  have term : ∀ i, (σ i : ℂ) / (1 + I * (μ i * B))
      = (weight σ μ B i : ℂ) - I * (B * (weight σ μ B i * μ i) : ℝ) := by
    intro i
    have ne : (1 : ℂ) + I * (μ i * B) ≠ 0 := fun h => by
      simpa using congrArg re h
    have pos : (1 : ℝ) + (μ i * B) ^ 2 ≠ 0 := by positivity
    have pos' : (1 : ℂ) + (μ i * B) ^ 2 ≠ 0 := by exact_mod_cast pos
    have hw : (weight σ μ B i : ℂ) * (1 + (μ i * B) ^ 2) = σ i := by
      rw [weight]
      push_cast
      rw [div_mul_cancel₀ _ pos']
    rw [div_eq_iff ne]
    push_cast
    linear_combination (-1 : ℂ) * hw + (weight σ μ B i : ℂ) * (μ i : ℂ) ^ 2 * (B : ℂ) ^ 2 * I_sq
  simp only [planeConductivity, term, sum_sub_distrib, ← mul_sum, ← ofReal_sum]

omit [Fintype ι] in
private theorem weight_pos (hσ : ∀ i, 0 < σ i) (i : ι) : 0 < weight σ μ B i :=
  div_pos (hσ i) (by positivity)

private theorem resistivity_eq (σ μ : ι → ℝ) (B : ℝ) :
    resistivityXX σ μ B = (∑ i, weight σ μ B i)
        / ((∑ i, weight σ μ B i) ^ 2 + (B * ∑ i, weight σ μ B i * μ i) ^ 2)
      ∧ resistivityXY σ μ B = (B * ∑ i, weight σ μ B i * μ i)
        / ((∑ i, weight σ μ B i) ^ 2 + (B * ∑ i, weight σ μ B i * μ i) ^ 2) := by
  have h : ∀ a b : ℝ, ((a : ℂ) - I * b)⁻¹.re = a / (a ^ 2 + b ^ 2)
      ∧ ((a : ℂ) - I * b)⁻¹.im = b / (a ^ 2 + b ^ 2) := by
    intro a b
    rw [inv_re, inv_im, normSq_apply]
    simp [pow_two]
  rw [resistivityXX, resistivityXY, planeConductivity_eq]
  exact h _ _

/-- Without field `ρ = 1/Σσ`. -/
theorem resistivityXX_zero (σ μ : ι → ℝ) : resistivityXX σ μ 0 = (∑ i, σ i)⁻¹ := by
  simp [resistivityXX, planeConductivity, ← ofReal_sum, ← ofReal_inv]

/-- The identity of Lagrange behind the inequality of Cauchy and Schwarz. -/
private theorem sum_variance (w μ : ι → ℝ) :
    ∑ i, ∑ j, w i * w j * (μ i - μ j) ^ 2
      = 2 * ((∑ i, w i) * (∑ i, w i * μ i ^ 2) - (∑ i, w i * μ i) ^ 2) := by
  have e : ∀ i j, w i * w j * (μ i - μ j) ^ 2
      = w i * μ i ^ 2 * w j + w i * (w j * μ j ^ 2) - 2 * (w i * μ i * (w j * μ j)) := by
    intros
    ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

private theorem magnetoresistance_gap [Nonempty ι] (hσ : ∀ i, 0 < σ i) (μ : ι → ℝ) (B : ℝ) :
    resistivityXX σ μ B - resistivityXX σ μ 0
      = B ^ 2 / 2 * (∑ i, ∑ j, weight σ μ B i * weight σ μ B j * (μ i - μ j) ^ 2)
        / ((∑ i, σ i) * ((∑ i, weight σ μ B i) ^ 2
          + (B * ∑ i, weight σ μ B i * μ i) ^ 2)) := by
  have P : 0 < ∑ i, weight σ μ B i := sum_pos (fun i _ => weight_pos hσ i) univ_nonempty
  have S : 0 < ∑ i, σ i := sum_pos (fun i _ => hσ i) univ_nonempty
  have total : ∑ i, σ i
      = (∑ i, weight σ μ B i) + B ^ 2 * ∑ i, weight σ μ B i * μ i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : (1 : ℝ) + (μ i * B) ^ 2 ≠ 0 := by positivity
    unfold weight
    field_simp
  have den : (∑ i, weight σ μ B i) ^ 2 + (B * ∑ i, weight σ μ B i * μ i) ^ 2 ≠ 0 := by
    positivity
  rw [(resistivity_eq σ μ B).1, resistivityXX_zero, sum_variance]
  field_simp
  linear_combination (∑ i, weight σ μ B i) * total

/-- **The magnetoresistance is never negative**: `ρ_xx(B) ≥ ρ_xx(0)`. -/
theorem resistivityXX_zero_le (hσ : ∀ i, 0 < σ i) (μ : ι → ℝ) (B : ℝ) :
    resistivityXX σ μ 0 ≤ resistivityXX σ μ B := by
  cases isEmpty_or_nonempty ι
  · simp [resistivityXX, planeConductivity]
  rw [← sub_nonneg, magnetoresistance_gap hσ]
  have S : 0 < ∑ i, σ i := sum_pos (fun i _ => hσ i) univ_nonempty
  refine div_nonneg (mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_))
    (mul_nonneg S.le (by positivity))
  exact mul_nonneg (mul_pos (weight_pos hσ i) (weight_pos hσ j)).le (sq_nonneg _)

/-- In a field `B ≠ 0` there is **no magnetoresistance exactly if all mobilities are equal**; in
particular one kind of carriers has none. -/
theorem resistivityXX_eq_zero_field_iff (hσ : ∀ i, 0 < σ i) (hB : B ≠ 0) :
    resistivityXX σ μ B = resistivityXX σ μ 0 ↔ ∀ i j, μ i = μ j := by
  cases isEmpty_or_nonempty ι
  · simp [resistivityXX, planeConductivity]
  have P : 0 < ∑ i, weight σ μ B i := sum_pos (fun i _ => weight_pos hσ i) univ_nonempty
  have S : 0 < ∑ i, σ i := sum_pos (fun i _ => hσ i) univ_nonempty
  have den : (∑ i, σ i) * ((∑ i, weight σ μ B i) ^ 2
      + (B * ∑ i, weight σ μ B i * μ i) ^ 2) ≠ 0 := mul_ne_zero S.ne' (by positivity)
  have nn : ∀ i j, 0 ≤ weight σ μ B i * weight σ μ B j * (μ i - μ j) ^ 2 := fun i j =>
    mul_nonneg (mul_pos (weight_pos hσ i) (weight_pos hσ j)).le (sq_nonneg _)
  have B2 : B ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero _ hB) two_ne_zero
  rw [← sub_eq_zero, magnetoresistance_gap hσ, div_eq_zero_iff, or_iff_left den, mul_eq_zero,
    or_iff_right B2, sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => nn i j]
  simp only [sum_eq_zero_iff_of_nonneg fun j _ => nn _ j, mem_univ, forall_const, mul_eq_zero,
    (weight_pos hσ _).ne', false_or, sq_eq_zero_iff, sub_eq_zero]

omit [Fintype ι] in
private theorem tendsto_weight (i : ι) : Tendsto (fun B => weight σ μ B i) (𝓝 0) (𝓝 (σ i)) := by
  have c : ContinuousAt (fun B => weight σ μ B i) 0 :=
    ContinuousAt.div₀ continuousAt_const (by fun_prop) (by simp)
  simpa [weight] using c.tendsto

/-- **The Hall coefficient at small fields**: `ρ_xy/B → Σσᵢμᵢ/(Σσᵢ)²`. -/
theorem tendsto_hall_coefficient_small_field (hS : ∑ i, σ i ≠ 0) (μ : ι → ℝ) :
    Tendsto (fun B => resistivityXY σ μ B / B) (𝓝[≠] 0)
      (𝓝 ((∑ i, σ i * μ i) / (∑ i, σ i) ^ 2)) := by
  have P := tendsto_finsetSum univ fun i _ => tendsto_weight (σ := σ) (μ := μ) i
  have M := tendsto_finsetSum univ fun i _ => (tendsto_weight (σ := σ) (μ := μ) i).mul_const (μ i)
  have den := (P.pow 2).add ((tendsto_id.mul M).pow 2)
  rw [zero_mul, zero_pow two_ne_zero, add_zero] at den
  have h := (M.div den (pow_ne_zero 2 hS)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine h.congr' (eventually_mem_nhdsWithin.mono fun B (hB : B ≠ 0) => ?_)
  simp only [Pi.div_apply, id_eq]
  rw [(resistivity_eq σ μ B).2]
  rw [div_right_comm, mul_div_cancel_left₀ _ hB]

/-- **Electrons and holes**: with densities `n`, `p` and mobilities `μ_e, μ_h > 0` the Hall
coefficient at small fields is `(pμ_h² - nμ_e²)/(e (pμ_h + nμ_e)²)`. -/
theorem hall_coefficient_two_species {e n p μe μh : ℝ} (he : e ≠ 0) (hn : 0 < n) (hp : 0 < p)
    (hμe : 0 < μe) (hμh : 0 < μh) :
    Tendsto (fun B => resistivityXY ![n * e * μe, p * e * μh] ![-μe, μh] B / B) (𝓝[≠] 0)
      (𝓝 ((p * μh ^ 2 - n * μe ^ 2) / (e * (p * μh + n * μe) ^ 2))) := by
  have h1 : 0 < p * μh + n * μe := add_pos (mul_pos hp hμh) (mul_pos hn hμe)
  have h2 : n * e * μe + p * e * μh ≠ 0 := by
    rw [show n * e * μe + p * e * μh = e * (p * μh + n * μe) by ring]
    exact mul_ne_zero he h1.ne'
  have hS : ∑ i, (![n * e * μe, p * e * μh] : Fin 2 → ℝ) i ≠ 0 := by
    simpa [Fin.sum_univ_two] using h2
  have h := tendsto_hall_coefficient_small_field hS ![-μe, μh]
  have value : (∑ i, (![n * e * μe, p * e * μh] : Fin 2 → ℝ) i * (![-μe, μh] : Fin 2 → ℝ) i)
        / (∑ i, (![n * e * μe, p * e * μh] : Fin 2 → ℝ) i) ^ 2
      = (p * μh ^ 2 - n * μe ^ 2) / (e * (p * μh + n * μe) ^ 2) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring
  rwa [value] at h

/-- The sign of the Hall coefficient can be that of holes although **the electrons carry the larger
part of the current**. -/
theorem exists_hole_like_hall_coefficient :
    ∃ n p μe μh : ℝ, 0 < n ∧ 0 < p ∧ 0 < μe ∧ 0 < μh ∧ p * μh < n * μe ∧
      0 < p * μh ^ 2 - n * μe ^ 2 :=
  ⟨4, 1, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Strong fields -/

omit [Fintype ι] in
/-- `B² Re S` and `-B Im S` for `B → ∞`. -/
private theorem tendsto_sq_mul_weight (hμ : ∀ i, μ i ≠ 0) (i : ι) :
    Tendsto (fun B => B ^ 2 * weight σ μ B i) atTop (𝓝 (σ i / μ i ^ 2)) := by
  have h : Tendsto (fun B : ℝ => σ i / (B⁻¹ ^ 2 + μ i ^ 2)) atTop (𝓝 (σ i / (0 ^ 2 + μ i ^ 2))) :=
    tendsto_const_nhds.div ((tendsto_inv_atTop_zero.pow 2).add_const _)
      (by simpa using hμ i)
  rw [zero_pow two_ne_zero, zero_add] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun B hB => ?_)
  have : (1 : ℝ) + (μ i * B) ^ 2 ≠ 0 := by positivity
  have := hB.ne'
  unfold weight
  field_simp

/-- **Saturation**: if the net charge density `Q = Σσᵢ/μᵢ = Σqᵢnᵢ` does not vanish, then
`ρ_xx → Q⁻² Σσᵢ/μᵢ²` and `ρ_xy/B → 1/Q` for `B → ∞`. -/
theorem tendsto_resistivity_strong_field (hμ : ∀ i, μ i ≠ 0) (hQ : ∑ i, σ i / μ i ≠ 0) :
    Tendsto (resistivityXX σ μ) atTop
        (𝓝 ((∑ i, σ i / μ i ^ 2) / (∑ i, σ i / μ i) ^ 2))
      ∧ Tendsto (fun B => resistivityXY σ μ B / B) atTop (𝓝 (∑ i, σ i / μ i)⁻¹) := by
  have R := tendsto_finsetSum univ fun i _ => tendsto_sq_mul_weight (σ := σ) hμ i
  have M : Tendsto (fun B => B ^ 2 * ∑ i, weight σ μ B i * μ i) atTop
      (𝓝 (∑ i, σ i / μ i)) := by
    have h := tendsto_finsetSum univ fun i _ =>
      (tendsto_sq_mul_weight (σ := σ) hμ i).mul_const (μ i)
    have e : ∀ i, σ i / μ i ^ 2 * μ i = σ i / μ i := by
      intro i
      have := hμ i
      field_simp
    simp only [e] at h
    refine h.congr fun B => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have i0 : Tendsto (fun B : ℝ => B⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  -- `|B S|²`
  have den := ((i0.mul R).pow 2).add (M.pow 2)
  rw [zero_mul, zero_pow two_ne_zero, zero_add] at den
  have pos : (∑ i, σ i / μ i) ^ 2 ≠ 0 := pow_ne_zero 2 hQ
  refine ⟨?_, ?_⟩
  · refine (R.div den pos).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun B hB => ?_)
    have h : B⁻¹ * ∑ i, B ^ 2 * weight σ μ B i = B * ∑ i, weight σ μ B i := by
      rw [← mul_sum]
      field_simp
    have h' : B ^ 2 * ∑ i, weight σ μ B i * μ i = B * (B * ∑ i, weight σ μ B i * μ i) := by
      ring
    simp only [Pi.div_apply]
    rw [(resistivity_eq σ μ B).1, h, h', ← mul_sum, mul_pow B, mul_pow B, ← mul_add,
      mul_div_mul_left _ _ (pow_ne_zero 2 hB.ne')]
  · have h := M.div den pos
    have e : (∑ i, σ i / μ i) / (∑ i, σ i / μ i) ^ 2 = (∑ i, σ i / μ i)⁻¹ := by
      field_simp
    rw [e] at h
    refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun B hB => ?_)
    have h1 : B⁻¹ * ∑ i, B ^ 2 * weight σ μ B i = B * ∑ i, weight σ μ B i := by
      rw [← mul_sum]
      field_simp
    have h' : B ^ 2 * ∑ i, weight σ μ B i * μ i = B * (B * ∑ i, weight σ μ B i * μ i) := by
      ring
    simp only [Pi.div_apply]
    rw [(resistivity_eq σ μ B).2, h1, h', mul_pow B, mul_pow B, ← mul_add, pow_two B,
      mul_assoc B B, mul_div_mul_left _ _ hB.ne', div_right_comm,
      mul_div_cancel_left₀ _ hB.ne', mul_div_mul_left _ _ hB.ne']

/-- **Compensated metals**: if `Q = 0` (as many holes as electrons) then
`ρ_xx/B² → 1/Σ(σᵢ/μᵢ²)`: the resistance grows without limit. -/
theorem tendsto_resistivityXX_compensated (hσ : ∀ i, 0 < σ i) (hμ : ∀ i, μ i ≠ 0)
    (hQ : ∑ i, σ i / μ i = 0) :
    Tendsto (fun B => resistivityXX σ μ B / B ^ 2) atTop (𝓝 (∑ i, σ i / μ i ^ 2)⁻¹) := by
  cases isEmpty_or_nonempty ι
  · simp [resistivityXX, planeConductivity]
  have R := tendsto_finsetSum univ fun i _ => tendsto_sq_mul_weight (σ := σ) hμ i
  have pos : 0 < ∑ i, σ i / μ i ^ 2 :=
    sum_pos (fun i _ => div_pos (hσ i) (by have := hμ i; positivity)) univ_nonempty
  have i0 : Tendsto (fun B : ℝ => B⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  -- since `Q = 0`, the imaginary part is of the order `B⁻³`
  have M : Tendsto (fun B => B ^ 3 * ∑ i, weight σ μ B i * μ i) atTop (𝓝 0) := by
    have h := i0.mul (tendsto_finsetSum univ fun i _ =>
      (tendsto_sq_mul_weight (σ := σ) hμ i).div_const (μ i))
    rw [zero_mul] at h
    have h' := h.neg
    rw [neg_zero] at h'
    refine h'.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun B hB => ?_)
    have term : ∀ i, B ^ 3 * (weight σ μ B i * μ i)
        = B * (σ i / μ i) - B⁻¹ * (B ^ 2 * weight σ μ B i / μ i) := by
      intro i
      have : (1 : ℝ) + (μ i * B) ^ 2 ≠ 0 := by positivity
      have := hμ i
      have := hB.ne'
      unfold weight
      field_simp
      ring
    dsimp only
    rw [mul_sum univ (fun i => weight σ μ B i * μ i), sum_congr rfl fun i _ => term i,
      sum_sub_distrib, ← mul_sum, hQ, mul_zero, zero_sub, ← mul_sum]
  have den := (R.pow 2).add (M.pow 2)
  rw [zero_pow two_ne_zero, add_zero] at den
  have h := R.div den (pow_ne_zero 2 pos.ne')
  have e : (∑ i, σ i / μ i ^ 2) / (∑ i, σ i / μ i ^ 2) ^ 2 = (∑ i, σ i / μ i ^ 2)⁻¹ := by
    field_simp
  rw [e] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun B hB => ?_)
  have h1 : B ^ 3 * ∑ i, weight σ μ B i * μ i
      = B ^ 2 * (B * ∑ i, weight σ μ B i * μ i) := by
    ring
  have h2 : B ^ 4 = B ^ 2 * B ^ 2 := by ring
  simp only [Pi.div_apply]
  rw [(resistivity_eq σ μ B).1, h1, ← mul_sum, mul_pow (B ^ 2), mul_pow (B ^ 2),
    ← mul_add, pow_two (B ^ 2), mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hB.ne'),
    div_right_comm, div_div]

end PhysicsMath.CondensedMatter.ElectronTransport
