module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.ConstantOnClosedInterval

/-!
# A soap film between two rings

A film spanned between two coaxial rings of the radius `R` at the distance `2h` has, as a surface
of revolution `r(z)` of stationary area, the equation `r r'' = 1 + r'²` with `r(±h) = R`. Its
solutions are the catenoids `r = c cosh(z/c)`, and one passes through the rings exactly if
`R/h = cosh u/u` with `u = h/c`. With `u* tanh u* = 1` there are two such films for
`h/R < 1/sinh u*`, one at the border, and none beyond it, where the film breaks;
`0.662 < 1/sinh u* < 0.663`.

## Physical assumptions
The film has the energy of its surface tension times its area, so that at rest its area is
stationary; gravity and pressure differences are absent (**inputs**). Only surfaces of revolution
that are graphs `r(z) > 0` are considered, and the equation of Euler and Lagrange of
`∫ 2π r √(1 + r'²) dz` is taken as the starting point. Which of two films is stable is not
studied.

## Main definitions
- `IsFilmProfile`, `catenoid`

## Main results
- `isFilmProfile_catenoid`, `IsFilmProfile.exists_eq_catenoid`: **the solutions**
- `exists_criticalParameter`: `u*`
- `two_films`, `one_film`, `no_film`: **the number of films**
- `inv_sinh_criticalParameter_mem`: the critical distance

## References
None beyond textbook mathematics.
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.SoftMatter.LiquidSurfaces

variable {h R c u v : ℝ} {r r' : ℝ → ℝ}

/-- **A film profile** between rings of the radius `R` at `z = ±h`:
`r r'' = 1 + r'²` and `r > 0`. -/
structure IsFilmProfile (h R : ℝ) (r r' : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn r (Icc (-h) h)
  continuousOn_deriv : ContinuousOn r' (Icc (-h) h)
  pos : ∀ z ∈ Icc (-h) h, 0 < r z
  hasDerivAt : ∀ z ∈ Ioo (-h) h, HasDerivAt r (r' z) z
  equation : ∀ z ∈ Ioo (-h) h, HasDerivAt r' ((1 + r' z ^ 2) / r z) z
  left : r (-h) = R
  right : r h = R

/-- The catenary `c cosh(z/c)`. -/
noncomputable def catenoid (c z : ℝ) : ℝ :=
  c * cosh (z / c)

/-- A catenary through the rings is a film profile. -/
theorem isFilmProfile_catenoid (hc : 0 < c) (hR : c * cosh (h / c) = R) :
    IsFilmProfile h R (catenoid c) (fun z => sinh (z / c)) := by
  have hd : ∀ z, HasDerivAt (catenoid c) (sinh (z / c)) z := fun z => by
    refine ((((hasDerivAt_id' z).div_const c).cosh).const_mul c).congr_deriv ?_
    field_simp
  refine ⟨(continuous_iff_continuousAt.2 fun z => (hd z).continuousAt).continuousOn,
    (continuous_sinh.comp (continuous_id.div_const c)).continuousOn,
    fun z _ => mul_pos hc (cosh_pos _), fun z _ => hd z, fun z _ => ?_, ?_, hR⟩
  · refine (((hasDerivAt_id' z).div_const c).sinh).congr_deriv ?_
    have := hc.ne'
    have := (cosh_pos (z / c)).ne'
    rw [catenoid, add_comm, ← cosh_sq]
    field_simp
  · rw [catenoid, neg_div, cosh_neg, hR]

/-- The first integral `r/√(1 + r'²) = c` of a film profile: `r² = c² (1 + r'²)`, and hence
`r'' = r/c²`. -/
private theorem IsFilmProfile.exists_first_integral (H : IsFilmProfile h R r r') (hh : 0 < h) :
    ∃ c > 0, (∀ z ∈ Icc (-h) h, r z ^ 2 = c ^ 2 * (1 + r' z ^ 2))
      ∧ ∀ z ∈ Ioo (-h) h, HasDerivAt r' (r z / c ^ 2) z := by
  have h0 : (0 : ℝ) ∈ Icc (-h) h := ⟨(neg_neg_of_pos hh).le, hh.le⟩
  have hpos : ∀ z, 0 < 1 + r' z ^ 2 := fun z => by positivity
  set F : ℝ → ℝ := fun z => r z / √(1 + r' z ^ 2) with hF
  have hFc : ContinuousOn F (Icc (-h) h) :=
    H.continuousOn.div ((continuousOn_const.add (H.continuousOn_deriv.pow 2)).sqrt)
      fun z _ => (sqrt_pos.2 (hpos z)).ne'
  have hFd : ∀ z ∈ Ioo (-h) h, HasDerivAt F 0 z := fun z hz => by
    have h1 := (((H.equation z hz).fun_pow 2).const_add 1).sqrt (hpos z).ne'
    refine ((H.hasDerivAt z hz).fun_div h1 (sqrt_pos.2 (hpos z)).ne').congr_deriv ?_
    have h2 := (sqrt_pos.2 (hpos z)).ne'
    have h3 : √(1 + r' z ^ 2) ^ 2 = 1 + r' z ^ 2 := sq_sqrt (hpos z).le
    have h4 := (H.pos z (Ioo_subset_Icc_self hz)).ne'
    rw [div_eq_zero_iff]
    left
    push_cast
    field_simp
    linear_combination (r' z) * h3
  set c := F 0 with hcdef
  have hc : 0 < c := div_pos (H.pos 0 h0) (sqrt_pos.2 (hpos 0))
  have hsq : ∀ z ∈ Icc (-h) h, r z ^ 2 = c ^ 2 * (1 + r' z ^ 2) := fun z hz => by
    have hFz : F z = c := by
      rw [hcdef, eq_left_of_hasDerivAt_zero hFc hFd hz, eq_left_of_hasDerivAt_zero hFc hFd h0]
    have h1 : r z = c * √(1 + r' z ^ 2) := by
      rw [← hFz, hF, div_mul_cancel₀ _ (sqrt_pos.2 (hpos z)).ne']
    rw [h1, mul_pow, sq_sqrt (hpos z).le]
  refine ⟨c, hc, hsq, fun z hz => (H.equation z hz).congr_deriv ?_⟩
  have h1 := hsq z (Ioo_subset_Icc_self hz)
  have h2 := (H.pos z (Ioo_subset_Icc_self hz)).ne'
  have := hc.ne'
  field_simp
  linear_combination -h1

/-- A solution of `r'' = r/c²` on `[-h, h]` with equal values at the ends is even:
`r = r(0) cosh(z/c)` and `r'(0) = 0`. -/
private theorem eq_mul_cosh_of_deriv_deriv (hh : 0 < h) (hc : 0 < c)
    (huc : ContinuousOn r (Icc (-h) h)) (hvc : ContinuousOn r' (Icc (-h) h))
    (hu : ∀ z ∈ Ioo (-h) h, HasDerivAt r (r' z) z)
    (hv : ∀ z ∈ Ioo (-h) h, HasDerivAt r' (r z / c ^ 2) z) (hends : r (-h) = r h) :
    r' 0 = 0 ∧ ∀ z ∈ Icc (-h) h, r z = r 0 * cosh (z / c) := by
  have h0 : (0 : ℝ) ∈ Icc (-h) h := ⟨(neg_neg_of_pos hh).le, hh.le⟩
  have he : ∀ a z : ℝ, HasDerivAt (fun z => exp (a * z)) (exp (a * z) * a) z := fun a z => by
    simpa using ((hasDerivAt_id' z).const_mul a).exp
  -- the two first integrals `(r' ± r/c) e^{∓z/c}`
  have hfirst : ∀ s : ℝ, s ^ 2 = 1 → ∀ z ∈ Icc (-h) h,
      (r' z + s * r z / c) * exp (-(s / c) * z)
        = (r' 0 + s * r 0 / c) * exp (-(s / c) * 0) := by
    intro s hs z hz
    set G : ℝ → ℝ := fun z => (r' z + s * r z / c) * exp (-(s / c) * z)
    have hGc : ContinuousOn G (Icc (-h) h) :=
      (hvc.add ((continuousOn_const.mul huc).div_const c)).mul (by fun_prop)
    have hGd : ∀ z ∈ Ioo (-h) h, HasDerivAt G 0 z := fun z hz => by
      refine (((hv z hz).add (((hu z hz).const_mul s).div_const c)).mul
        (he (-(s / c)) z)).congr_deriv ?_
      have := hc.ne'
      simp only [Pi.add_apply]
      field_simp
      linear_combination -(r z * exp (-(s * z / c))) * hs
    change G z = G 0
    rw [eq_left_of_hasDerivAt_zero hGc hGd hz, eq_left_of_hasDerivAt_zero hGc hGd h0]
  set A := (r' 0 + r 0 / c) * c / 2 with hA
  set B := -((r' 0 - r 0 / c) * c / 2) with hB
  have hsol : ∀ z ∈ Icc (-h) h, r z = A * exp (z / c) + B * exp (-(z / c)) := by
    intro z hz
    have p := hfirst 1 (one_pow 2) z hz
    have q := hfirst (-1) neg_one_sq z hz
    have e1 : -(1 / c) * z = -(z / c) := by ring
    have e2 : -(-1 / c) * z = z / c := by ring
    rw [e1, mul_zero, exp_zero, mul_one, one_mul, one_mul] at p
    rw [e2, mul_zero, exp_zero, mul_one, neg_one_mul, neg_one_mul, neg_div, neg_div] at q
    have h1 : exp (z / c) * exp (-(z / c)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have p' : r' z + r z / c = (r' 0 + r 0 / c) * exp (z / c) := by
      linear_combination exp (z / c) * p - (r' z + r z / c) * h1
    have q' : r' z - r z / c = (r' 0 - r 0 / c) * exp (-(z / c)) := by
      have : r' z + -(r z / c) = r' z - r z / c := by ring
      rw [this, ← sub_eq_add_neg] at q
      linear_combination exp (-(z / c)) * q - (r' z - r z / c) * h1
    have := hc.ne'
    have h2 : r z = c / 2 * ((r' z + r z / c) - (r' z - r z / c)) := by
      field_simp
      ring
    rw [h2, p', q', hA, hB]
    ring
  have hAB : A = B := by
    have h1 := hsol h ⟨(neg_le_self hh.le), le_rfl⟩
    have h2 := hsol (-h) ⟨le_rfl, neg_le_self hh.le⟩
    rw [hends, neg_div, neg_neg] at h2
    have h3 : (A - B) * (exp (h / c) - exp (-(h / c))) = 0 := by linear_combination h2 - h1
    have h4 : exp (-(h / c)) < exp (h / c) :=
      exp_lt_exp.2 (neg_lt_self (div_pos hh hc))
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h4.ne'))
  have hcosh : ∀ z ∈ Icc (-h) h, r z = 2 * A * cosh (z / c) := fun z hz => by
    rw [hsol z hz, ← hAB, cosh_eq]
    ring
  have h2A : 2 * A = r 0 := by
    rw [hcosh 0 h0, zero_div, cosh_zero, mul_one]
  refine ⟨?_, fun z hz => by rw [hcosh z hz, h2A]⟩
  have h1 := hAB
  rw [hA, hB] at h1
  have h2 : r' 0 * c = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_right hc.ne'

/-- **Every film profile is a catenary** through the rings. -/
theorem IsFilmProfile.exists_eq_catenoid (H : IsFilmProfile h R r r') (hh : 0 < h) :
    ∃ c > 0, c * cosh (h / c) = R ∧ EqOn r (catenoid c) (Icc (-h) h) := by
  have h0 : (0 : ℝ) ∈ Icc (-h) h := ⟨(neg_neg_of_pos hh).le, hh.le⟩
  obtain ⟨c, hc, hsq, hr''⟩ := H.exists_first_integral hh
  obtain ⟨hr'0, hcosh⟩ := eq_mul_cosh_of_deriv_deriv hh hc H.continuousOn H.continuousOn_deriv
    H.hasDerivAt hr'' (H.left.trans H.right.symm)
  have hr0 : r 0 = c := by
    have h1 := hsq 0 h0
    rw [hr'0, zero_pow two_ne_zero, add_zero, mul_one] at h1
    exact (pow_left_inj₀ (H.pos 0 h0).le hc.le two_ne_zero).1 h1
  have heq : EqOn r (catenoid c) (Icc (-h) h) := fun z hz => by
    rw [hcosh z hz, hr0, catenoid]
  refine ⟨c, hc, ?_, heq⟩
  rw [← H.right, heq ⟨neg_le_self hh.le, le_rfl⟩, catenoid]

/-! ### How many catenaries pass through the rings -/

private theorem strictMonoOn_mul_tanh : StrictMonoOn (fun u => u * sinh u - cosh u) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun u => u * cosh u) (convex_Ici 0)
    (by fun_prop) (fun x _ => ?_) fun x hx => ?_
  · exact ((((hasDerivAt_id' x).mul (hasDerivAt_sinh x)).sub (hasDerivAt_cosh x)).congr_deriv
      (by ring)).hasDerivWithinAt
  · rw [interior_Ici] at hx
    exact mul_pos hx (cosh_pos x)

private theorem mul_tanh_eq_one_iff : u * tanh u = 1 ↔ u * sinh u - cosh u = 0 := by
  rw [tanh_eq_sinh_div_cosh, mul_div_assoc', div_eq_one_iff_eq (cosh_pos u).ne', sub_eq_zero]

/-- There is a positive `u*` with `u* tanh u* = 1`. -/
theorem exists_criticalParameter : ∃ u, 0 < u ∧ u * tanh u = 1 := by
  have h2 : 0 ≤ (2 : ℝ) * sinh 2 - cosh 2 := by
    have h3 : sinh 2 + cosh 2 = exp 2 := sinh_add_cosh 2
    have h4 : cosh 2 - sinh 2 = exp (-2) := cosh_sub_sinh 2
    have h5 : exp (-2) ≤ 1 := exp_le_one_iff.2 (by norm_num)
    have h6 : 3 ≤ exp 2 := by
      have := add_one_le_exp (2 : ℝ)
      linarith
    linarith
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc (f := fun u => u * sinh u - cosh u)
    (zero_le_two (α := ℝ)) (by fun_prop) ⟨by simp, h2⟩
  refine ⟨u, lt_of_le_of_ne hu.1 fun h => ?_, mul_tanh_eq_one_iff.2 he⟩
  rw [← h] at he
  simp at he

/-- `cosh u/u`, the ratio `R/h` of the catenary with `u = h/c`. -/
private noncomputable def ratio (u : ℝ) : ℝ :=
  cosh u / u

private theorem hasDerivAt_ratio (hu : u ≠ 0) :
    HasDerivAt ratio ((u * sinh u - cosh u) / u ^ 2) u :=
  ((hasDerivAt_cosh u).fun_div (hasDerivAt_id' u) hu).congr_deriv (by ring)

private theorem continuousOn_ratio : ContinuousOn ratio (Ioi 0) := fun _ hu =>
  (hasDerivAt_ratio (ne_of_gt hu)).continuousAt.continuousWithinAt

private theorem ratio_strictAntiOn (hv : 0 < v) (hv1 : v * tanh v = 1) :
    StrictAntiOn ratio (Ioc 0 v) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun u => (u * sinh u - cosh u) / u ^ 2)
    (convex_Ioc 0 v) (continuousOn_ratio.mono Ioc_subset_Ioi_self) (fun x hx => ?_) fun x hx => ?_
  all_goals rw [interior_Ioc] at hx
  · exact (hasDerivAt_ratio hx.1.ne').hasDerivWithinAt
  · have h1 := strictMonoOn_mul_tanh (mem_Ici.2 hx.1.le) (mem_Ici.2 hv.le) hx.2
    simp only [mul_tanh_eq_one_iff.1 hv1] at h1
    exact div_neg_of_neg_of_pos h1 (pow_pos hx.1 2)

private theorem ratio_strictMonoOn (hv : 0 < v) (hv1 : v * tanh v = 1) :
    StrictMonoOn ratio (Ici v) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun u => (u * sinh u - cosh u) / u ^ 2)
    (convex_Ici v) (continuousOn_ratio.mono fun x hx => hv.trans_le hx) (fun x hx => ?_)
    fun x hx => ?_
  all_goals rw [interior_Ici] at hx
  · exact (hasDerivAt_ratio (hv.trans hx).ne').hasDerivWithinAt
  · have h1 := strictMonoOn_mul_tanh (mem_Ici.2 hv.le) (mem_Ici.2 (hv.trans hx).le) hx
    simp only [mul_tanh_eq_one_iff.1 hv1] at h1
    exact div_pos h1 (pow_pos (hv.trans hx) 2)

private theorem ratio_crit (hv : 0 < v) (hv1 : v * tanh v = 1) : ratio v = sinh v := by
  rw [ratio, div_eq_iff hv.ne', mul_comm]
  exact (sub_eq_zero.1 (mul_tanh_eq_one_iff.1 hv1)).symm

private theorem sinh_lt_ratio (hv : 0 < v) (hv1 : v * tanh v = 1) (hu : 0 < u) (hne : u ≠ v) :
    sinh v < ratio u := by
  rw [← ratio_crit hv hv1]
  rcases hne.lt_or_gt with h | h
  · exact ratio_strictAntiOn hv hv1 ⟨hu, h.le⟩ ⟨hv, le_rfl⟩ h
  · exact ratio_strictMonoOn hv hv1 self_mem_Ici h.le h

/-- The catenary with `u = h/c` passes through the rings exactly if `cosh u/u = R/h`. -/
private theorem catenary_iff (hh : 0 < h) (hc : 0 < c) :
    c * cosh (h / c) = R ↔ ratio (h / c) = R / h := by
  have := hh.ne'
  have := hc.ne'
  rw [ratio, div_div_eq_mul_div, div_left_inj₀ hh.ne', mul_comm]

private theorem exists_catenary_of_ratio (hh : 0 < h) (hu : 0 < u) (he : ratio u = R / h) :
    0 < h / u ∧ h / u * cosh (h / (h / u)) = R := by
  refine ⟨div_pos hh hu, (catenary_iff hh (div_pos hh hu)).2 ?_⟩
  rwa [div_div_cancel₀ hh.ne']

/-- **Two films** pass through rings with `sinh u* < R/h`. -/
theorem two_films (hh : 0 < h) (hv : 0 < v) (hv1 : v * tanh v = 1) (hR : sinh v < R / h) :
    ∃ c₁ c₂ : ℝ, c₁ ≠ c₂ ∧ ∀ c, (0 < c ∧ c * cosh (h / c) = R) ↔ c = c₁ ∨ c = c₂ := by
  have hs : 0 < sinh v := sinh_pos_iff.2 hv
  have hq : 0 < R / h := hs.trans hR
  have hcrit := ratio_crit hv hv1
  -- a solution below `u*`
  obtain ⟨u₁, hu₁, he₁⟩ : ∃ u ∈ Ioo 0 v, ratio u = R / h := by
    set a := min (h / R) v with ha
    have hR0 : 0 < R := by
      have := mul_pos hq hh
      rwa [div_mul_cancel₀ _ hh.ne'] at this
    have ha0 : 0 < a := lt_min (div_pos hh hR0) hv
    have h1 : R / h ≤ ratio a := by
      rw [ratio, le_div_iff₀ ha0]
      refine le_trans ?_ (one_le_cosh a)
      calc R / h * a ≤ R / h * (h / R) := mul_le_mul_of_nonneg_left (min_le_left _ _) hq.le
        _ = 1 := by
          have := hh.ne'
          have := hR0.ne'
          field_simp
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc' (min_le_right (h / R) v)
      (continuousOn_ratio.mono fun x hx => ha0.trans_le hx.1) ⟨by rw [hcrit]; exact hR.le, h1⟩
    refine ⟨u, ⟨ha0.trans_le hu.1, lt_of_le_of_ne hu.2 fun h => ?_⟩, he⟩
    rw [h, hcrit] at he
    exact hR.ne he
  -- and one above
  obtain ⟨u₂, hu₂, he₂⟩ : ∃ u ∈ Ioi v, ratio u = R / h := by
    set b := max v (4 * (R / h)) with hb
    have hb0 : 0 < b := hv.trans_le (le_max_left _ _)
    have h1 : R / h ≤ ratio b := by
      rw [ratio, le_div_iff₀ hb0]
      have h2 : b ^ 2 / 4 ≤ cosh b := by
        have h3 := quadratic_le_exp_of_nonneg hb0.le
        rw [cosh_eq]
        have h4 := (exp_pos (-b)).le
        linarith
      refine le_trans ?_ h2
      have h5 : 4 * (R / h) ≤ b := le_max_right _ _
      have h6 := mul_le_mul_of_nonneg_right h5 hb0.le
      linarith [sq b]
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc (le_max_left v (4 * (R / h)))
      (continuousOn_ratio.mono fun x hx => hv.trans_le hx.1) ⟨by rw [hcrit]; exact hR.le, h1⟩
    refine ⟨u, lt_of_le_of_ne hu.1 fun h => ?_, he⟩
    rw [← h, hcrit] at he
    exact hR.ne he
  have hu₂0 : 0 < u₂ := hv.trans hu₂
  refine ⟨h / u₁, h / u₂, fun he => ?_, fun c => ⟨fun ⟨hc, hcR⟩ => ?_, ?_⟩⟩
  · rw [div_eq_div_iff hu₁.1.ne' hu₂0.ne'] at he
    exact (hu₁.2.trans hu₂).ne (mul_left_cancel₀ hh.ne' he).symm
  · have h1 := (catenary_iff hh hc).1 hcR
    have h2 : 0 < h / c := div_pos hh hc
    have h3 : c = h / (h / c) := (div_div_cancel₀ hh.ne').symm
    rcases le_or_gt (h / c) v with h4 | h4
    · left
      rw [h3, (ratio_strictAntiOn hv hv1).injOn ⟨h2, h4⟩ ⟨hu₁.1, hu₁.2.le⟩ (h1.trans he₁.symm)]
    · right
      rw [h3, (ratio_strictMonoOn hv hv1).injOn (mem_Ici.2 h4.le) (mem_Ici.2 hu₂.le)
        (h1.trans he₂.symm)]
  · rintro (rfl | rfl)
    · exact exists_catenary_of_ratio hh hu₁.1 he₁
    · exact exists_catenary_of_ratio hh hu₂0 he₂

/-- **One film** at the border `R/h = sinh u*`. -/
theorem one_film (hh : 0 < h) (hv : 0 < v) (hv1 : v * tanh v = 1) (hR : R / h = sinh v)
    (c : ℝ) : (0 < c ∧ c * cosh (h / c) = R) ↔ c = h / v := by
  constructor
  · rintro ⟨hc, hcR⟩
    have h1 := (catenary_iff hh hc).1 hcR
    have h2 : h / c = v := by
      by_contra hne
      exact (sinh_lt_ratio hv hv1 (div_pos hh hc) hne).ne' (h1.trans hR)
    rw [← h2, div_div_cancel₀ hh.ne']
  · rintro rfl
    exact exists_catenary_of_ratio hh hv (by rw [ratio_crit hv hv1, hR])

/-- **No film** for `R/h < sinh u*`: beyond this distance of the rings the film breaks. -/
theorem no_film (hh : 0 < h) (hv : 0 < v) (hv1 : v * tanh v = 1) (hR : R / h < sinh v)
    (hc : 0 < c) : c * cosh (h / c) ≠ R := fun hcR => by
  have h1 := (catenary_iff hh hc).1 hcR
  rcases eq_or_ne (h / c) v with h2 | h2
  · rw [h2, ratio_crit hv hv1] at h1
    exact hR.ne h1.symm
  · exact (sinh_lt_ratio hv hv1 (div_pos hh hc) h2).not_gt (h1 ▸ hR)

private theorem exp_bounds {x : ℝ} (hx : |x| ≤ 1) :
    |exp x - ∑ m ∈ Finset.range 9, x ^ m / m.factorial| ≤ 1 / 300000 := by
  refine (exp_bound hx (by norm_num : 0 < 9)).trans ?_
  have h1 : |x| ^ 9 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  norm_num [Nat.factorial]

/-- **The critical distance**: `0.662 < 1/sinh u* < 0.663`. -/
theorem inv_sinh_criticalParameter_mem (hv : 0 < v) (hv1 : v * tanh v = 1) :
    (sinh v)⁻¹ ∈ Ioo (0.662 : ℝ) 0.663 := by
  have hs : 0 < sinh v := sinh_pos_iff.2 hv
  -- the values of the exponential at `±0.6` and `±0.59975`
  have hexp : ∀ x lo hi : ℝ, |x| ≤ 1
      → lo + 1 / 300000 ≤ ∑ m ∈ Finset.range 9, x ^ m / m.factorial
      → ∑ m ∈ Finset.range 9, x ^ m / m.factorial ≤ hi - 1 / 300000
      → lo ≤ exp x ∧ exp x ≤ hi := fun x lo hi hx h1 h2 => by
    have h := abs_le.1 (exp_bounds hx)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hsq : ∀ x : ℝ, exp (2 * x) = exp x ^ 2 := fun x => by
    rw [sq, ← exp_add, two_mul]
  -- upper bound: the least value of `cosh u/u` is at most that at `1.2`
  have hup : sinh v < 1.5101 := by
    have h1 : sinh v ≤ ratio 1.2 := by
      rcases eq_or_ne (1.2 : ℝ) v with h | h
      · rw [h, ratio_crit hv hv1]
      · exact (sinh_lt_ratio hv hv1 (by norm_num) h).le
    refine h1.trans_lt ?_
    have a := (hexp 0.6 1.82211 1.82213 (by rw [abs_of_pos] <;> norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    have b := (hexp (-0.6) 0.54880 0.54882 (by rw [abs_of_neg] <;> norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    have e1 : exp 1.2 ≤ 1.82213 ^ 2 := by
      rw [show (1.2 : ℝ) = 2 * 0.6 by norm_num, hsq]
      exact pow_le_pow_left₀ (exp_pos _).le a.2 2
    have e2 : exp (-1.2) ≤ 0.54882 ^ 2 := by
      rw [show (-1.2 : ℝ) = 2 * (-0.6) by norm_num, hsq]
      exact pow_le_pow_left₀ (exp_pos _).le b.2 2
    rw [ratio, cosh_eq, div_lt_iff₀ (by norm_num), div_lt_iff₀ two_pos]
    norm_num at e1 e2 ⊢
    linarith
  -- lower bound: `u* > 1.1995`, and `sinh` increases
  have hlow : 1.5084 < sinh v := by
    have a := (hexp 0.59975 1.82165 1.82167 (by rw [abs_of_pos] <;> norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    have b := (hexp (-0.59975) 0.548944 0.548954 (by rw [abs_of_neg] <;> norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    have e1 : 1.82165 ^ 2 ≤ exp 1.1995 ∧ exp 1.1995 ≤ 1.82167 ^ 2 := by
      rw [show (1.1995 : ℝ) = 2 * 0.59975 by norm_num, hsq]
      exact ⟨pow_le_pow_left₀ (by norm_num) a.1 2, pow_le_pow_left₀ (exp_pos _).le a.2 2⟩
    have e2 : 0.548944 ^ 2 ≤ exp (-1.1995) ∧ exp (-1.1995) ≤ 0.548954 ^ 2 := by
      rw [show (-1.1995 : ℝ) = 2 * (-0.59975) by norm_num, hsq]
      exact ⟨pow_le_pow_left₀ (by norm_num) b.1 2, pow_le_pow_left₀ (exp_pos _).le b.2 2⟩
    have hsinh : 1.5084 < sinh 1.1995 := by
      rw [sinh_eq]
      norm_num at e1 e2 ⊢
      linarith [e1.1, e2.2]
    have hlt : (1.1995 : ℝ) < v := by
      have h1 : 1.1995 * sinh 1.1995 - cosh 1.1995 < v * sinh v - cosh v := by
        rw [mul_tanh_eq_one_iff.1 hv1, sinh_eq, cosh_eq]
        norm_num at e1 e2 ⊢
        linarith [e1.2, e2.1]
      exact (strictMonoOn_mul_tanh.lt_iff_lt (mem_Ici.2 (by norm_num)) (mem_Ici.2 hv.le)).1 h1
    exact hsinh.trans (sinh_strictMono hlt)
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hs]
    exact hup.trans (by norm_num)
  · rw [inv_lt_comm₀ hs (by norm_num)]
    exact lt_trans (by norm_num) hlow

end PhysicsMath.SoftMatter.LiquidSurfaces
