module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PhysicsMath.Mathematics.ResolventBounds

/-!
# The resolvent functions are dense

The linear combinations of the functions `x ↦ (z - x)⁻¹`, `Im z ≠ 0`, are dense in the continuous
functions on `ℝ` vanishing at infinity. Pure mathematics; no physical assumption is used.

## Main definitions
- `resolventFunction z`

## Main results
- `mem_closure_span_resolventFunction`
-/

@[expose] public section

open Filter Set
open scoped Topology ComplexConjugate BoundedContinuousFunction

namespace PhysicsMath.Mathematics

/-- The function `x ↦ (z - x)⁻¹` for `Im z ≠ 0`. -/
noncomputable def resolventFunction (z : {z : ℂ // z.im ≠ 0}) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => (z.1 - x)⁻¹)
    ((continuous_const.sub Complex.continuous_ofReal).inv₀ (sub_ofReal_ne_zero_of_im_ne_zero z.2))
    |z.1.im|⁻¹ (norm_inv_sub_ofReal_le z.2)

@[simp]
theorem resolventFunction_apply (z : {z : ℂ // z.im ≠ 0}) (x : ℝ) :
    resolventFunction z x = (z.1 - x)⁻¹ := rfl

theorem norm_resolventFunction_le (z : {z : ℂ // z.im ≠ 0}) :
    ‖resolventFunction z‖ ≤ |z.1.im|⁻¹ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

private noncomputable abbrev resolventSpan : Submodule ℂ (ℝ →ᵇ ℂ) :=
  (Submodule.span ℂ (range resolventFunction)).topologicalClosure

private theorem resolventFunction_mem (z : {z : ℂ // z.im ≠ 0}) :
    resolventFunction z ∈ resolventSpan :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self z))

private theorem isClosed_resolventSpan : IsClosed (resolventSpan : Set (ℝ →ᵇ ℂ)) :=
  Submodule.isClosed_topologicalClosure _

private theorem mul_resolventFunction_mem_of_ne {z w : {z : ℂ // z.im ≠ 0}} (h : z ≠ w) :
    resolventFunction z * resolventFunction w ∈ resolventSpan := by
  have hzw : w.1 - z.1 ≠ 0 := sub_ne_zero.2 fun e => h (Subtype.ext e.symm)
  have e : resolventFunction z * resolventFunction w
      = (w.1 - z.1)⁻¹ • (resolventFunction z - resolventFunction w) := by
    ext x
    have h1 := sub_ofReal_ne_zero_of_im_ne_zero z.2 x
    have h2 := sub_ofReal_ne_zero_of_im_ne_zero w.2 x
    simp only [mul_apply, smul_apply,
      sub_apply, resolventFunction_apply, smul_eq_mul]
    field_simp
    ring
  rw [e]
  exact resolventSpan.smul_mem _ (resolventSpan.sub_mem (resolventFunction_mem z)
    (resolventFunction_mem w))

private theorem mul_resolventFunction_mem (z w : {z : ℂ // z.im ≠ 0}) :
    resolventFunction z * resolventFunction w ∈ resolventSpan := by
  rcases ne_or_eq z w with h | rfl
  · exact mul_resolventFunction_mem_of_ne h
  set h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hh
  have hpos : ∀ n, 0 < h n := fun n => by positivity
  set w : ℕ → {z : ℂ // z.im ≠ 0} := fun n => ⟨z.1 + (h n : ℂ), by simpa using z.2⟩ with hw
  have hne : ∀ n, z ≠ w n := fun n e => by
    have := congrArg (fun v : {z : ℂ // z.im ≠ 0} => v.1.re) e
    simp only [hw, Complex.add_re, Complex.ofReal_re] at this
    linarith [hpos n]
  have hlim : Tendsto (fun n => resolventFunction (w n)) atTop (𝓝 (resolventFunction z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => h n * (|z.1.im|⁻¹ * |z.1.im|⁻¹)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (|z.1.im|⁻¹ * |z.1.im|⁻¹)
      rwa [zero_mul] at this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    have hb : 0 ≤ h n * (|z.1.im|⁻¹ * |z.1.im|⁻¹) := mul_nonneg (hpos n).le (by positivity)
    refine (BoundedContinuousFunction.norm_le hb).2 fun x => ?_
    have h1 := sub_ofReal_ne_zero_of_im_ne_zero z.2 x
    have h2 := sub_ofReal_ne_zero_of_im_ne_zero (w n).2 x
    have e : (resolventFunction (w n) - resolventFunction z) x
        = -(h n : ℂ) * (resolventFunction (w n) x * resolventFunction z x) := by
      simp only [sub_apply, resolventFunction_apply]
      have h3 : (w n).1 = z.1 + (h n : ℂ) := rfl
      rw [h3] at h2 ⊢
      field_simp
      ring
    have him : (w n).1.im = z.1.im := by simp [hw]
    rw [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hpos n).le, norm_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      (hpos n).le
    · refine ((resolventFunction (w n)).norm_coe_le_norm x).trans ?_
      exact him ▸ norm_resolventFunction_le (w n)
    · exact ((resolventFunction z).norm_coe_le_norm x).trans (norm_resolventFunction_le z)
  exact isClosed_resolventSpan.mem_of_tendsto (hlim.const_mul _)
    (.of_forall fun n => mul_resolventFunction_mem_of_ne (hne n))

/-- A closed subspace that contains the images of the resolvent functions under a continuous
linear map contains the image of their closed span. -/
private theorem map_mem_resolventSpan (L : (ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ))
    (h : ∀ z, L (resolventFunction z) ∈ resolventSpan) {f : ℝ →ᵇ ℂ} (hf : f ∈ resolventSpan) :
    L f ∈ resolventSpan := by
  have hle : resolventSpan ≤ resolventSpan.comap L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (isClosed_resolventSpan.preimage L.continuous)
    rintro _ ⟨z, rfl⟩
    exact h z
  exact hle hf

private theorem mul_mem_resolventSpan {f g : ℝ →ᵇ ℂ} (hf : f ∈ resolventSpan)
    (hg : g ∈ resolventSpan) : f * g ∈ resolventSpan := by
  have h1 : ∀ z, resolventFunction z * g ∈ resolventSpan := fun z =>
    map_mem_resolventSpan (ContinuousLinearMap.mul ℂ (ℝ →ᵇ ℂ) (resolventFunction z))
      (fun w => mul_resolventFunction_mem z w) hg
  rw [mul_comm]
  exact map_mem_resolventSpan (ContinuousLinearMap.mul ℂ (ℝ →ᵇ ℂ) g)
    (fun z => by
      rw [ContinuousLinearMap.mul_apply', mul_comm]
      exact h1 z) hf

private theorem star_mem_resolventSpan {f : ℝ →ᵇ ℂ} (hf : f ∈ resolventSpan) :
    star f ∈ resolventSpan := by
  have hr : ∀ z, star (resolventFunction z) ∈ resolventSpan := fun z => by
    have hz : (conj z.1).im ≠ 0 := by simpa using z.2
    have e : star (resolventFunction z) = resolventFunction ⟨conj z.1, hz⟩ := by
      ext x
      simp [Complex.conj_ofReal]
    rw [e]
    exact resolventFunction_mem _
  have hle : (resolventSpan : Set (ℝ →ᵇ ℂ)) ⊆ star ⁻¹' (resolventSpan : Set (ℝ →ᵇ ℂ)) := by
    have hspan : (Submodule.span ℂ (range resolventFunction) : Set (ℝ →ᵇ ℂ))
        ⊆ star ⁻¹' (resolventSpan : Set (ℝ →ᵇ ℂ)) := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨z, rfl⟩ := hg
        exact hr z
      | zero => rw [Set.mem_preimage, star_zero]; exact resolventSpan.zero_mem
      | add a b _ _ ha hb =>
        rw [Set.mem_preimage, star_add]
        exact resolventSpan.add_mem ha hb
      | smul c a _ ha =>
        rw [Set.mem_preimage, star_smul]
        exact resolventSpan.smul_mem _ ha
    exact closure_minimal hspan (isClosed_resolventSpan.preimage continuous_star)
  exact hle hf

private theorem tendsto_resolventFunction_cocompact (z : {z : ℂ // z.im ≠ 0}) :
    Tendsto (resolventFunction z) (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun x : ℝ => (‖x‖ - ‖z.1‖)⁻¹) (cocompact ℝ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop)
  refine squeeze_zero' (.of_forall fun x => norm_nonneg _) ?_ h
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop ‖z.1‖] with x hx
  rw [resolventFunction_apply, norm_inv]
  refine inv_anti₀ (sub_pos.2 hx) ?_
  have := norm_sub_norm_le (x : ℂ) z.1
  rwa [Complex.norm_real, norm_sub_rev] at this

/-- A function vanishing at infinity extends to the one-point compactification. -/
private theorem exists_onePoint_extension (g : ℝ →ᵇ ℂ) (hg : Tendsto g (cocompact ℝ) (𝓝 0)) :
    ∃ G : C(OnePoint ℝ, ℂ), G (OnePoint.infty) = 0 ∧ ∀ x : ℝ, G x = g x := by
  have h : Tendsto g.toContinuousMap (coclosedCompact ℝ) (𝓝 0) := by
    rw [coclosedCompact_eq_cocompact]
    exact hg
  exact ⟨OnePoint.continuousMapMk g.toContinuousMap 0 h, rfl, fun _ => rfl⟩

section Extensions

variable {R : {z : ℂ // z.im ≠ 0} → C(OnePoint ℝ, ℂ)} (hRinf : ∀ z, R z OnePoint.infty = 0)
  (hR : ∀ z (x : ℝ), R z x = resolventFunction z x)
include hRinf hR

/-- The extensions of the resolvent functions separate the points. -/
private theorem separatesPoints_adjoin_range :
    (StarAlgebra.adjoin ℂ (range R)).SeparatesPoints := by
  have hz : (Complex.I).im ≠ 0 := by simp
  set i : {z : ℂ // z.im ≠ 0} := ⟨Complex.I, hz⟩ with hi
  refine fun p q hpq => ⟨R i, ⟨R i, StarAlgebra.subset_adjoin ℂ _ (mem_range_self i), rfl⟩, ?_⟩
  have h0 : ∀ x : ℝ, R i x ≠ 0 := fun x => by
    rw [hR, resolventFunction_apply]
    exact inv_ne_zero (sub_ofReal_ne_zero_of_im_ne_zero hz x)
  intro h
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => exact hpq rfl
    | coe y => exact h0 y (h.symm.trans (hRinf i))
  | coe x =>
    induction q using OnePoint.rec with
    | infty => exact h0 x (h.trans (hRinf i))
    | coe y =>
      rw [hR, hR, resolventFunction_apply, resolventFunction_apply, inv_inj, sub_right_inj,
        Complex.ofReal_inj] at h
      exact hpq (congrArg _ h)

/-- Every element of the algebra is a constant plus an element of the closed span. -/
private theorem exists_const_add_of_mem_adjoin {a : C(OnePoint ℝ, ℂ)}
    (ha : a ∈ StarAlgebra.adjoin ℂ (range R)) :
    ∃ c : ℂ, ∃ s ∈ resolventSpan, a OnePoint.infty = c ∧ ∀ x : ℝ, a x = c + s x := by
  induction ha using StarAlgebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨z, rfl⟩ := ha
    exact ⟨0, _, resolventFunction_mem z, hRinf z, fun x => by rw [hR, zero_add]⟩
  | algebraMap r => exact ⟨r, 0, zero_mem _, rfl, fun x => (add_zero r).symm⟩
  | add a b _ _ iha ihb =>
    obtain ⟨c, s, hs, hc, h⟩ := iha
    obtain ⟨d, t, ht, hd, h'⟩ := ihb
    refine ⟨c + d, s + t, add_mem hs ht, by rw [add_apply, hc, hd], fun x => ?_⟩
    rw [add_apply, h, h', add_apply]
    ring
  | mul a b _ _ iha ihb =>
    obtain ⟨c, s, hs, hc, h⟩ := iha
    obtain ⟨d, t, ht, hd, h'⟩ := ihb
    refine ⟨c * d, c • t + d • s + s * t, add_mem (add_mem (resolventSpan.smul_mem _ ht)
      (resolventSpan.smul_mem _ hs)) (mul_mem_resolventSpan hs ht),
      by rw [mul_apply, hc, hd], fun x => ?_⟩
    rw [mul_apply, h, h']
    simp only [add_apply, smul_apply,
      mul_apply, smul_eq_mul]
    ring
  | star a _ iha =>
    obtain ⟨c, s, hs, hc, h⟩ := iha
    refine ⟨star c, star s, star_mem_resolventSpan hs, by rw [ContinuousMap.star_apply, hc],
      fun x => ?_⟩
    rw [ContinuousMap.star_apply, h, star_add, BoundedContinuousFunction.star_apply]

end Extensions

/-- **The resolvent functions span a dense subspace** of the functions vanishing at infinity. -/
theorem mem_closure_span_resolventFunction (f : ℝ →ᵇ ℂ) (hf : Tendsto f (cocompact ℝ) (𝓝 0)) :
    f ∈ (Submodule.span ℂ (range resolventFunction)).topologicalClosure := by
  choose R hRinf hR using fun z =>
    exists_onePoint_extension _ (tendsto_resolventFunction_cocompact z)
  set A := StarAlgebra.adjoin ℂ (range R) with hA
  have hsep : A.SeparatesPoints := separatesPoints_adjoin_range hRinf hR
  obtain ⟨F, hFinf, hF⟩ := exists_onePoint_extension f hf
  have hmem : F ∈ closure (A : Set C(OnePoint ℝ, ℂ)) := by
    have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
    have : F ∈ A.topologicalClosure := h ▸ StarSubalgebra.mem_top
    exact this
  refine isClosed_resolventSpan.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 hmem (ε / 3) (by positivity)
  obtain ⟨c, s, hs, hc, h⟩ := exists_const_add_of_mem_adjoin hRinf hR ha
  refine ⟨s, hs, ?_⟩
  have hpt : ∀ p, dist (F p) (a p) < ε / 3 := fun p =>
    (ContinuousMap.dist_apply_le_dist p).trans_lt hd
  have hcn : ‖c‖ < ε / 3 := by
    have := hpt OnePoint.infty
    rwa [hFinf, hc, dist_zero_left] at this
  have hle : dist f s ≤ 2 * ε / 3 := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_
    have h1 := hpt x
    rw [hF, h] at h1
    have h2 : dist (c + s x) (s x) = ‖c‖ := by rw [dist_eq_norm, add_sub_cancel_right]
    have := dist_triangle (f x) (c + s x) (s x)
    linarith
  linarith

end PhysicsMath.Mathematics
