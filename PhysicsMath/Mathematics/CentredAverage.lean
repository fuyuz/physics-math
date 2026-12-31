module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The mean of a function over an interval around a fixed point

The mean `(1/(2u)) ∫_{c-u}^{c+u} g` increases with the half width `u` while the interval lies in a
region where `g` is strictly convex, and for an even function that decreases on `[0, ∞)` the mean
around `0` decreases. The first rests on the inequality of Hermite and Hadamard. Pure analysis; no
physical assumption is used.

## Main results
- `integral_lt_of_strictConvexOn`
- `strictMonoOn_centredAverage`
- `strictAntiOn_centredAverage_zero`
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace PhysicsMath.Mathematics

variable {g : ℝ → ℝ}

/-- The mean of `g` over `[c - u, c + u]`. -/
noncomputable def centredAverage (g : ℝ → ℝ) (c u : ℝ) : ℝ := (∫ s in c - u..c + u, g s) / (2 * u)

/-- **Hermite and Hadamard**: for a strictly convex function the integral is smaller than that of
the chord. -/
theorem integral_lt_of_strictConvexOn {a b : ℝ} (hab : a < b) (hg : Continuous g)
    (h : StrictConvexOn ℝ (Icc a b) g) : ∫ s in a..b, g s < (b - a) * ((g a + g b) / 2) := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  set L : ℝ → ℝ := fun s => g a + (g b - g a) / (b - a) * (s - a) with hL
  have hlt : ∀ s ∈ Ioo a b, g s < L s := fun s hs => by
    have h1 := h.2 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.ne
      (show 0 < (b - s) / (b - a) from div_pos (sub_pos.2 hs.2) (sub_pos.2 hab))
      (show 0 < (s - a) / (b - a) from div_pos (sub_pos.2 hs.1) (sub_pos.2 hab))
      (by field_simp; ring)
    have h2 : (b - s) / (b - a) * a + (s - a) / (b - a) * b = s := by
      field_simp
      ring
    have h3 : (b - s) / (b - a) * g a + (s - a) / (b - a) * g b = L s := by
      rw [hL]
      field_simp
      ring
    simp only [smul_eq_mul] at h1
    rwa [h2, h3] at h1
  have hLc : Continuous L := by fun_prop
  have hle : ∀ s ∈ Ioc a b, g s ≤ L s := fun s hs => by
    rcases hs.2.lt_or_eq with h' | rfl
    · exact (hlt s ⟨hs.1, h'⟩).le
    · rw [hL]
      simp only
      rw [div_mul_cancel₀ _ hba, add_sub_cancel]
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have h4 := integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab hg.continuousOn
    hLc.continuousOn hle ⟨_, Ioo_subset_Icc_self hmid, hlt _ hmid⟩
  refine h4.trans_eq ?_
  have h5 : ∫ s in a..b, L s
      = g a * (b - a) + (g b - g a) / (b - a) * ((b - a) ^ 2 / 2) := by
    have hi : ∫ s in a..b, (s - a) = (b - a) ^ 2 / 2 := by
      rw [integral_comp_sub_right (fun s => s), sub_self, integral_id]
      ring
    simp only [hL]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hi, smul_eq_mul, mul_comm (b - a)]
  rw [h5]
  field_simp
  ring

private theorem hasDerivAt_centred (hg : Continuous g) (c u : ℝ) :
    HasDerivAt (fun u => ∫ s in c - u..c + u, g s) (g (c + u) + g (c - u)) u := by
  set G : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, g s with hG
  have hd : ∀ x, HasDerivAt G (g x) x := fun x => hg.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have he : (fun u => ∫ s in c - u..c + u, g s) = fun u => G (c + u) - G (c - u) := by
    funext u
    exact (integral_interval_sub_left (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)).symm
  rw [he]
  have h1 := (hd (c + u)).comp u ((hasDerivAt_id' u).const_add c)
  have h2 := (hd (c - u)).comp u ((hasDerivAt_id' u).const_sub c)
  exact (h1.sub h2).congr_deriv (by ring)

private theorem hasDerivAt_centredAverage (hg : Continuous g) (c : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (centredAverage g c)
      ((u * (g (c + u) + g (c - u)) - ∫ s in c - u..c + u, g s) / (2 * u ^ 2)) u := by
  refine ((hasDerivAt_centred hg c u).fun_div ((hasDerivAt_id' u).const_mul 2)
    (mul_ne_zero two_ne_zero hu)).congr_deriv ?_
  field_simp

/-- **The mean grows with the width** while the interval stays where `g` is strictly convex. -/
theorem strictMonoOn_centredAverage (hg : Continuous g) {b c : ℝ}
    (h : StrictConvexOn ℝ (Ici b) g) : StrictMonoOn (centredAverage g c) (Ioc 0 (c - b)) := by
  have hd : ∀ u ∈ Ioc 0 (c - b), HasDerivAt (centredAverage g c) _ u := fun u hu =>
    hasDerivAt_centredAverage hg c hu.1.ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Ioc] at hu
  rw [(hd u (Ioo_subset_Ioc_self hu)).deriv]
  refine div_pos (sub_pos.2 ?_) (mul_pos two_pos (pow_pos hu.1 2))
  have h1 := integral_lt_of_strictConvexOn (a := c - u) (b := c + u) (by linarith [hu.1]) hg
    (h.subset (fun s hs => by
      have := hs.1
      rw [mem_Ici]
      linarith [hu.2]) (convex_Icc _ _))
  refine h1.trans_eq ?_
  ring

/-- **The mean around the maximum of an even function falls with the width.** -/
theorem strictAntiOn_centredAverage_zero (hg : Continuous g) (he : ∀ s, g (-s) = g s)
    (ha : StrictAntiOn g (Ici 0)) : StrictAntiOn (centredAverage g 0) (Ioi 0) := by
  have hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (centredAverage g 0) _ u := fun u hu =>
    hasDerivAt_centredAverage hg 0 (ne_of_gt hu)
  refine strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Ioi, mem_Ioi] at hu
  rw [(hd u hu).deriv]
  refine div_neg_of_neg_of_pos (sub_neg.2 ?_) (mul_pos two_pos (pow_pos hu 2))
  have hlt : ∀ s ∈ Ioo (-u) u, g u < g s := fun s hs => by
    have h1 : g u < g |s| := ha (abs_nonneg s) hu.le (abs_lt.2 hs)
    rcases abs_choice s with h | h
    · rwa [h] at h1
    · rwa [h, he] at h1
  have hle : ∀ s ∈ Ioc (-u) u, g u ≤ g s := fun s hs => by
    rcases hs.2.lt_or_eq with h | rfl
    · exact (hlt s ⟨hs.1, h⟩).le
    · exact le_rfl
  have h2 := integral_lt_integral_of_continuousOn_of_le_of_exists_lt (show -u < u by linarith)
    continuousOn_const hg.continuousOn hle
    ⟨0, ⟨by linarith, hu.le⟩, hlt 0 ⟨by linarith, hu⟩⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  simp only [zero_add, zero_sub, he]
  linear_combination h2

end PhysicsMath.Mathematics
