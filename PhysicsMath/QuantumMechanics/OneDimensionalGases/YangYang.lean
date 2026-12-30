module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.QuantumMechanics.OneDimensionalGases.Girardeau
public import PhysicsMath.QuantumMechanics.OneDimensionalGases.LiebLiniger

/-!
# Yang and Yang: Bethe's equations have exactly one solution for every set of quantum numbers

In logarithmic form Bethe's equations of `LiebLiniger.lean` are
`k_j L = 2π I_j - 2 ∑_l arctan((k_j - k_l)/c)`, with `I_j` integers for odd `N` and half integers
for even `N`. They say that the gradient of

`F(k) = (L/2) ∑ k_j² - 2π ∑ I_j k_j + ∑_{j<l} Θ(k_j - k_l)`, `Θ(k) = ∫₀^k 2 arctan(s/c) ds`,

vanishes. `F` is strictly convex and grows at infinity, so **for all `I_j` there is exactly one
solution**. The `k_j` are ordered like the `I_j`. For `c → ∞` they tend to `2π I_j/L`: with
`I_j = j - (N - 1)/2`, the momenta of the ground state, this is Girardeau's gas.

## Physical assumptions
Those of `LiebLiniger.lean`.

## Main results
- `isBetheSolution_of_isLogSolution`: solutions solve Bethe's equations
- `isLogSolution_iff_partialDeriv`: they are the critical points of `F`
- `strictConvexOn_yangAction`
- `existsUnique_isLogSolution`
- `lt_iff_of_isLogSolution`: the momenta are ordered like the quantum numbers
- `tendsto_isLogSolution`: `k_j → 2π I_j / L` for `c → ∞`

## Not covered
That `I_j = j - (N - 1)/2` gives the state of lowest energy; the thermodynamic limit and the
thermodynamics of Yang and Yang.

## References
- C. N. Yang, C. P. Yang, *Thermodynamics of a One-Dimensional System of Bosons with Repulsive
  Delta-Function Interaction*, J. Math. Phys. **10**, 1115 (1969)
- E. H. Lieb, W. Liniger, *Exact Analysis of an Interacting Bose Gas. I. The General Solution and
  the Ground State*, Phys. Rev. **130**, 1605 (1963)
-/

@[expose] public section

open Real Finset Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.QuantumMechanics.OneDimensionalGases

variable {N : ℕ} {c L : ℝ} {I k k' : Fin N → ℝ}

/-- `Θ(k) = ∫₀^k 2 arctan(s/c) ds`. -/
noncomputable def yangTheta (c k : ℝ) : ℝ := ∫ s in (0 : ℝ)..k, 2 * arctan (s / c)

/-- Yang and Yang's function `(L/2) ∑ k_j² - 2π ∑ I_j k_j + (1/2) ∑_{j,l} Θ(k_j - k_l)`; the last
sum is `∑_{j<l}` since `Θ` is even. -/
noncomputable def yangAction (c L : ℝ) (I k : Fin N → ℝ) : ℝ :=
  L / 2 * ∑ j, k j ^ 2 - 2 * π * ∑ j, I j * k j + (1 / 2) * ∑ j, ∑ l, yangTheta c (k j - k l)

/-- Bethe's equations in logarithmic form. -/
def IsLogSolution (c L : ℝ) (I k : Fin N → ℝ) : Prop :=
  ∀ j, k j * L = 2 * π * I j - 2 * ∑ l, arctan ((k j - k l) / c)

/-- `Θ'(k) = 2 arctan(k/c)`. -/
theorem hasDerivAt_yangTheta (c k : ℝ) :
    HasDerivAt (yangTheta c) (2 * arctan (k / c)) k := by
  have h : Continuous fun s : ℝ => 2 * arctan (s / c) :=
    continuous_const.mul (continuous_arctan.comp (continuous_id.div_const c))
  exact h.integral_hasStrictDerivAt 0 k |>.hasDerivAt

private theorem arctan_div_mono (hc : 0 < c) : Monotone fun s : ℝ => arctan (s / c) :=
  fun _ _ h => arctan_strictMono.monotone (div_le_div_of_nonneg_right h hc.le)

/-- `Θ ≥ 0`. -/
theorem yangTheta_nonneg (hc : 0 < c) (k : ℝ) : 0 ≤ yangTheta c k := by
  rcases le_total 0 k with h | h
  · refine intervalIntegral.integral_nonneg h fun s hs => mul_nonneg zero_le_two ?_
    exact arctan_nonneg.2 (div_nonneg hs.1 hc.le)
  · rw [yangTheta, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg h fun s hs => ?_
    have : arctan (s / c) ≤ 0 := by
      have h0 := arctan_div_mono hc hs.2
      simpa using h0
    linarith

/-- `Θ` is convex. -/
theorem convexOn_yangTheta (hc : 0 < c) : ConvexOn ℝ Set.univ (yangTheta c) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun k => (hasDerivAt_yangTheta c k).differentiableAt) ?_
  have e : deriv (yangTheta c) = fun k => 2 * arctan (k / c) :=
    funext fun k => (hasDerivAt_yangTheta c k).deriv
  rw [e]
  exact (arctan_div_mono hc).const_mul zero_le_two

/-! ### The gradient -/

private theorem hasFDerivAt_yangAction (c L : ℝ) (I k : Fin N → ℝ) :
    HasFDerivAt (yangAction c L I)
      ((L / 2) • ∑ j, (2 * k j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j
        - (2 * π) • ∑ j, I j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j
        + (1 / 2 : ℝ) • ∑ j, ∑ l, (2 * arctan ((k j - k l) / c)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j
            - ContinuousLinearMap.proj l)) k := by
  refine (((HasFDerivAt.fun_sum (u := univ) fun j _ => ?_).const_mul (L / 2)).sub
    ((HasFDerivAt.fun_sum (u := univ) fun j _ => ?_).const_mul (2 * π))).add
    ((HasFDerivAt.fun_sum (u := univ) fun j _ =>
      HasFDerivAt.fun_sum (u := univ) fun l _ => ?_).const_mul (1 / 2))
  · have h := hasFDerivAt_apply (𝕜 := ℝ) j k
    simpa only [sq, two_mul, add_smul] using h.fun_mul h
  · exact (hasFDerivAt_apply (𝕜 := ℝ) j k).const_mul (I j)
  · exact (hasDerivAt_yangTheta c _).comp_hasFDerivAt k
      ((hasFDerivAt_apply j k).sub (hasFDerivAt_apply l k))

/-- `∂_j F = L k_j - 2π I_j + 2 ∑_l arctan((k_j - k_l)/c)`. -/
theorem partialDeriv_yangAction (c L : ℝ) (I k : Fin N → ℝ) (j : Fin N) :
    partialDeriv j (yangAction c L I) k
      = L * k j - 2 * π * I j + 2 * ∑ l, arctan ((k j - k l) / c) := by
  have hodd : ∀ i : Fin N, arctan ((k i - k j) / c) = -arctan ((k j - k i) / c) := fun i => by
    rw [← arctan_neg, ← neg_div, neg_sub]
  rw [partialDeriv, (hasFDerivAt_yangAction c L I k).fderiv]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_sub, mul_ite, mul_one,
    mul_zero, sum_sub_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ,
    ite_eq_left, hodd, mul_neg, sum_neg_distrib, ← mul_sum]
  ring

/-- **Bethe's equations say that the gradient of `F` vanishes.** -/
theorem isLogSolution_iff_partialDeriv :
    IsLogSolution c L I k ↔ ∀ j, partialDeriv j (yangAction c L I) k = 0 := by
  refine forall_congr' fun j => ?_
  rw [partialDeriv_yangAction]
  constructor <;> intro h <;> linear_combination h

/-! ### Convexity, existence and uniqueness -/

/-- **`F` is strictly convex.** -/
theorem strictConvexOn_yangAction (hc : 0 < c) (hL : 0 < L) (I : Fin N → ℝ) :
    StrictConvexOn ℝ Set.univ (yangAction c L I) := by
  have h1 : StrictConvexOn ℝ Set.univ
      (fun k : Fin N → ℝ => L / 2 * ∑ j, k j ^ 2 - 2 * π * ∑ j, I j * k j) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
    have hpos : 0 < ∑ j, (x j - y j) ^ 2 :=
      sum_pos' (fun _ _ => sq_nonneg _)
        ⟨j, mem_univ _, by have := sub_ne_zero.2 hj; positivity⟩
    have hb' : b = 1 - a := by linarith
    have hsq : ∑ j, (a * x j + b * y j) ^ 2
        = a * ∑ j, x j ^ 2 + b * ∑ j, y j ^ 2 - a * b * ∑ j, (x j - y j) ^ 2 := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [hb']; ring
    have hlin : ∑ j, I j * (a * x j + b * y j)
        = a * ∑ j, I j * x j + b * ∑ j, I j * y j := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have hgap : 0 < L / 2 * (a * b * ∑ j, (x j - y j) ^ 2) := by positivity
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq, hlin]
    linear_combination hgap
  refine h1.add_convexOn (ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) ?_)
  have hsum : ∀ (s : Finset (Fin N × Fin N)), ConvexOn ℝ Set.univ
      fun k : Fin N → ℝ => ∑ p ∈ s, yangTheta c (k p.1 - k p.2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using convexOn_const 0 convex_univ
    | insert p s hp ih =>
      simp only [sum_insert hp]
      refine ConvexOn.add ?_ ih
      exact (convexOn_yangTheta hc).comp_linearMap
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) p.1 - LinearMap.proj p.2)
  simpa only [Fintype.sum_prod_type] using hsum univ

/-- The interaction is monotone: `∑ (k_j - k'_j)(∑_l arctan - ∑_l arctan') ≥ 0`. -/
private theorem interaction_monotone (hc : 0 < c) (k k' : Fin N → ℝ) :
    0 ≤ ∑ j, (k j - k' j) * (∑ l, arctan ((k j - k l) / c)
      - ∑ l, arctan ((k' j - k' l) / c)) := by
  set a : Fin N → Fin N → ℝ := fun j l =>
    arctan ((k j - k l) / c) - arctan ((k' j - k' l) / c) with ha
  set d : Fin N → ℝ := fun j => k j - k' j with hd
  have hodd : ∀ j l, a l j = -a j l := fun j l => by
    have h : ∀ x y : ℝ, arctan ((x - y) / c) = -arctan ((y - x) / c) := fun x y => by
      rw [← arctan_neg, ← neg_div, neg_sub]
    simp only [ha]
    rw [h (k l), h (k' l)]
    ring
  have hpos : ∀ j l, 0 ≤ (d j - d l) * a j l := by
    intro j l
    have e : d j - d l = (k j - k l) - (k' j - k' l) := by
      simp only [hd]
      ring
    rw [e]
    rcases le_total (k' j - k' l) (k j - k l) with h | h
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (arctan_div_mono hc h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
        (sub_nonpos.2 (arctan_div_mono hc h))
  have h1 : ∑ j, d j * ∑ l, a j l = ∑ j, ∑ l, d j * a j l :=
    sum_congr rfl fun j _ => mul_sum _ _ _
  have h2 : ∑ j, ∑ l, d l * a j l = -∑ j, ∑ l, d j * a j l := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun l _ => by rw [hodd j l, mul_neg]
  have h3 : 0 ≤ ∑ j, ∑ l, (d j - d l) * a j l :=
    sum_nonneg fun j _ => sum_nonneg fun l _ => hpos j l
  simp only [sub_mul, sum_sub_distrib, h2] at h3
  have e : ∑ j, (k j - k' j) * (∑ l, arctan ((k j - k l) / c)
      - ∑ l, arctan ((k' j - k' l) / c)) = ∑ j, ∑ l, d j * a j l := by
    rw [← h1]
    exact sum_congr rfl fun j _ => by rw [sum_sub_distrib]
  linarith

/-- There is at most one solution. -/
theorem isLogSolution_unique (hc : 0 < c) (hL : 0 < L) (h : IsLogSolution c L I k)
    (h' : IsLogSolution c L I k') : k = k' := by
  have hmono := interaction_monotone hc k k'
  have e : L * ∑ j, (k j - k' j) ^ 2 = -(2 * ∑ j, (k j - k' j)
      * (∑ l, arctan ((k j - k l) / c) - ∑ l, arctan ((k' j - k' l) / c))) := by
    rw [mul_sum, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    linear_combination (k j - k' j) * (h j - h' j)
  have h0 : ∑ j, (k j - k' j) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hL)
      (sum_nonneg fun _ _ => sq_nonneg _)
  funext j
  have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (k j - k' j)).1 h0 j (mem_univ j)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- A bound for every momentum of a point with `L ∑k² ≤ 4π ∑ I k`. -/
private theorem abs_le_of_sum_sq_le (hL : 0 < L)
    (h : L * ∑ j, k j ^ 2 ≤ 4 * π * ∑ j, I j * k j) (j : Fin N) :
    |k j| ≤ √(∑ j, (4 * π * I j / L) ^ 2) := by
  refine abs_le_sqrt ?_
  refine (single_le_sum (f := fun j => k j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans ?_
  have key : ∀ j, L * k j ^ 2 - 4 * π * (I j * k j)
      ≥ L / 2 * k j ^ 2 - L / 2 * (4 * π * I j / L) ^ 2 := by
    intro j
    have e : L * k j ^ 2 - 4 * π * (I j * k j)
        - (L / 2 * k j ^ 2 - L / 2 * (4 * π * I j / L) ^ 2)
        = L / 2 * (k j - 4 * π * I j / L) ^ 2 := by
      field_simp
      ring
    have : 0 ≤ L / 2 * (k j - 4 * π * I j / L) ^ 2 := by positivity
    linarith
  have hsum := sum_le_sum (s := univ) fun j _ => key j
  simp only [sum_sub_distrib, ← mul_sum] at hsum
  have h2 : L / 2 * ∑ j, k j ^ 2 ≤ L / 2 * ∑ j, (4 * π * I j / L) ^ 2 := by linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- **Bethe's equations have exactly one solution** for all quantum numbers `I_j`. -/
theorem existsUnique_isLogSolution (hc : 0 < c) (hL : 0 < L) (I : Fin N → ℝ) :
    ∃! k, IsLogSolution c L I k := by
  have hcont : Continuous (yangAction c L I) :=
    continuous_iff_continuousAt.2 fun k => (hasFDerivAt_yangAction c L I k).continuousAt
  have h0 : yangAction c L I 0 = 0 := by simp [yangAction, yangTheta]
  -- outside a box the function exceeds its value at `0`
  set R := √(∑ j, (4 * π * I j / L) ^ 2) with hR
  have hbig : ∀ᶠ k in cocompact (Fin N → ℝ), yangAction c L I 0 ≤ yangAction c L I k := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fin N => Set.Icc (-R) R) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    filter_upwards [hbox.compl_mem_cocompact] with k hk
    by_contra hlt
    refine hk fun j _ => abs_le.1 (abs_le_of_sum_sq_le hL ?_ j)
    have hθ : 0 ≤ ∑ j, ∑ l, yangTheta c (k j - k l) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => yangTheta_nonneg hc _
    rw [h0, not_le, yangAction] at hlt
    linarith
  obtain ⟨k, hk⟩ := hcont.exists_forall_le' 0 hbig
  have hmin : IsLocalMin (yangAction c L I) k := Eventually.of_forall hk
  have hsol : IsLogSolution c L I k := isLogSolution_iff_partialDeriv.2 fun j => by
    rw [partialDeriv, hmin.fderiv_eq_zero, _root_.zero_apply]
  exact ⟨k, hsol, fun k' h' => isLogSolution_unique hc hL h' hsol⟩

/-! ### Properties of the solution -/

/-- **The momenta are ordered like the quantum numbers**; in particular they are different if the
quantum numbers are. -/
theorem lt_iff_of_isLogSolution (hc : 0 < c) (hL : 0 < L) (h : IsLogSolution c L I k)
    (j l : Fin N) : k j < k l ↔ I j < I l := by
  have mono : ∀ a b : Fin N, k a ≤ k b →
      2 * π * I b - 2 * π * I a ≥ L * (k b - k a) := by
    intro a b hab
    have hsum : ∑ m, arctan ((k a - k m) / c) ≤ ∑ m, arctan ((k b - k m) / c) :=
      sum_le_sum fun m _ => arctan_div_mono hc (sub_le_sub_right hab _)
    linear_combination 2 * hsum + h b - h a
  have key : ∀ a b : Fin N, k a < k b → I a < I b := by
    intro a b hab
    have h1 := mono a b hab.le
    have h2 : 0 < L * (k b - k a) := mul_pos hL (sub_pos.2 hab)
    exact lt_of_mul_lt_mul_left (by linarith : 2 * π * I a < 2 * π * I b) (by positivity)
  refine ⟨key j l, fun hI => ?_⟩
  by_contra hk
  have h1 := mono l j (not_lt.1 hk)
  have h2 : 0 ≤ L * (k j - k l) := mul_nonneg hL.le (sub_nonneg.2 (not_lt.1 hk))
  have h3 : 2 * π * I j < 2 * π * I l := mul_lt_mul_of_pos_left hI (by positivity)
  linarith

/-- Every solution is bounded independently of `c`. -/
private theorem abs_le_of_isLogSolution (hc : 0 < c) (hL : 0 < L) (h : IsLogSolution c L I k)
    (j : Fin N) : |k j| ≤ √(∑ j, (4 * π * I j / L) ^ 2) := by
  refine abs_le_of_sum_sq_le hL ?_ j
  have hmono := interaction_monotone hc k 0
  simp only [Pi.zero_apply, sub_zero, sub_self, zero_div, arctan_zero, sum_const_zero] at hmono
  have e : L * ∑ j, k j ^ 2 = 2 * π * ∑ j, I j * k j
      - 2 * ∑ j, k j * ∑ l, arctan ((k j - k l) / c) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    linear_combination k j * h j
  have h0 : 0 ≤ L * ∑ j, k j ^ 2 := mul_nonneg hL.le (sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- **For `c → ∞`, `k_j → 2π I_j/L`**: the momenta of impenetrable particles. -/
theorem tendsto_isLogSolution (hL : 0 < L) {k : ℝ → Fin N → ℝ}
    (h : ∀ c, 0 < c → IsLogSolution c L I (k c)) (j : Fin N) :
    Tendsto (fun c => k c j) atTop (𝓝 (2 * π * I j / L)) := by
  set R := √(∑ j, (4 * π * I j / L) ^ 2) with hR
  have hterm : ∀ l, Tendsto (fun c => arctan ((k c j - k c l) / c)) atTop (𝓝 0) := by
    intro l
    have h0 : Tendsto (fun c => (k c j - k c l) / c) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := 2 * R).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop 0] with c hc
      rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos hc, id_eq]
      refine div_le_div_of_nonneg_right ?_ hc.le
      have h1 := abs_le_of_isLogSolution hc hL (h c hc) j
      have h2 := abs_le_of_isLogSolution hc hL (h c hc) l
      have h3 := abs_sub (k c j) (k c l)
      linarith
    have := (continuous_arctan.tendsto 0).comp h0
    rwa [arctan_zero] at this
  have hsum := tendsto_finsetSum univ fun l _ => hterm l
  rw [sum_const_zero] at hsum
  have hlim := ((hsum.const_mul 2).const_sub (2 * π * I j)).div_const L
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  rw [← h c hc j, mul_div_cancel_right₀ _ hL.ne']

/-- **Girardeau's gas** as the limit `c → ∞` of the ground state `I_j = j - (N - 1)/2`. -/
theorem tendsto_groundState_fermionMomentum (hL : 0 < L) {k : ℝ → Fin N → ℝ}
    (h : ∀ c, 0 < c → IsLogSolution c L (fun j => (j : ℝ) - ((N : ℝ) - 1) / 2) (k c))
    (j : Fin N) : Tendsto (fun c => k c j) atTop (𝓝 (fermionMomentum L N j)) := by
  have e : fermionMomentum L N j = 2 * π * ((j : ℝ) - ((N : ℝ) - 1) / 2) / L := by
    rw [fermionMomentum]
    ring
  rw [e]
  exact tendsto_isLogSolution hL h j

/-! ### Back to Bethe's equations -/

private theorem add_I_eq (hc : 0 < c) (Δ : ℝ) :
    (Δ : ℂ) + Complex.I * c
      = -Complex.exp (-(2 * arctan (Δ / c) : ℝ) * Complex.I) * ((Δ : ℂ) - Complex.I * c) := by
  set t := Δ / c with ht
  have hs : (√(1 + t ^ 2) : ℂ) ≠ 0 := by
    have : 0 < √(1 + t ^ 2) := sqrt_pos.2 (by positivity)
    exact_mod_cast this.ne'
  have hexp : Complex.exp ((arctan t : ℂ) * Complex.I)
      = (1 + Complex.I * t) / (√(1 + t ^ 2) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_arctan, sin_arctan]
    push_cast
    ring
  have h2 : Complex.exp (-(2 * arctan t : ℝ) * Complex.I)
      = (Complex.exp ((arctan t : ℂ) * Complex.I) ^ 2)⁻¹ := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_neg]
    push_cast
    ring_nf
  have hsq : (√(1 + t ^ 2) : ℂ) ^ 2 = 1 + (t : ℂ) ^ 2 := by
    exact_mod_cast sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)
  have h1 : (1 : ℂ) + Complex.I * t ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hΔ : (Δ : ℂ) = c * t := by
    rw [ht]
    push_cast
    field_simp
  rw [h2, hexp, div_pow, inv_div, hsq, hΔ, neg_mul, div_mul_eq_mul_div, eq_neg_iff_add_eq_zero,
    add_div' _ _ _ (pow_ne_zero 2 h1), div_eq_zero_iff]
  left
  linear_combination (c : ℂ) * ((t : ℂ) ^ 3 + 2 * t + Complex.I * t ^ 2) * Complex.I_sq

/-- **The logarithmic equations give Bethe's equations** if the `I_j - (N - 1)/2` are integers, that
is if the `I_j` are integers for odd `N` and half integers for even `N`. -/
theorem isBetheSolution_of_isLogSolution (hc : 0 < c) (h : IsLogSolution c L I k)
    (hI : ∀ j, ∃ m : ℤ, I j = m + ((N : ℝ) - 1) / 2) : IsBetheSolution c L k := by
  intro j
  have hN : 1 ≤ N := Fin.pos j
  have e : ∀ l ∈ univ.erase j, (k j : ℂ) - k l + Complex.I * c
      = -Complex.exp (-(2 * arctan ((k j - k l) / c) : ℝ) * Complex.I)
        * ((k j : ℂ) - k l - Complex.I * c) := by
    intro l _
    rw [← Complex.ofReal_sub]
    exact add_I_eq hc _
  rw [prod_congr rfl e, prod_mul_distrib, prod_neg, card_erase_of_mem (mem_univ j), card_univ,
    Fintype.card_fin, ← Complex.exp_sum]
  congr 1
  obtain ⟨m, hm⟩ := hI j
  have hsum : ∑ l ∈ univ.erase j, arctan ((k j - k l) / c)
      = ∑ l, arctan ((k j - k l) / c) :=
    sum_erase _ (by rw [sub_self, zero_div, arctan_zero])
  have hexp : ∑ l ∈ univ.erase j, -((2 * arctan ((k j - k l) / c) : ℝ) : ℂ) * Complex.I
      = -((2 * ∑ l, arctan ((k j - k l) / c) : ℝ) : ℂ) * Complex.I := by
    rw [← sum_mul, sum_neg_distrib, ← Complex.ofReal_sum, ← mul_sum, hsum]
  have hsign : (-1 : ℂ) ^ (N - 1) = Complex.exp ((N - 1 : ℕ) * (π * Complex.I)) := by
    rw [Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  rw [hexp, hsign, ← Complex.exp_add]
  have hk : ((k j * L : ℝ) : ℂ) * Complex.I
      = ((N - 1 : ℕ) * (π * Complex.I)
          + -((2 * ∑ l, arctan ((k j - k l) / c) : ℝ) : ℂ) * Complex.I)
        + m * (2 * π * Complex.I) := by
    rw [h j, hm, Nat.cast_sub hN]
    push_cast
    ring
  rw [mul_comm Complex.I, hk, Complex.exp_add _ (m * _), Complex.exp_int_mul_two_pi_mul_I,
    mul_one]

end PhysicsMath.QuantumMechanics.OneDimensionalGases
