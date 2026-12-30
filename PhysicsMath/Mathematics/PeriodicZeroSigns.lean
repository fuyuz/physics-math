module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Basic.Sign.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.Separation.Hausdorff
public import PhysicsMath.Mathematics.PeriodicBox

/-!
# The signs of the zeros of a periodic map

A `C¹` map `d : ℝⁿ → ℝⁿ` with periods along the axes, all of whose zeros are nondegenerate
(`det d' ≠ 0`), has finitely many zeros in a period box. For a bump function `ρ` concentrated near
`0` with `∫ ρ = 1`, the change of variables near each zero gives
`∫_box ρ(d k) det d'(k) dk = ∑ sign det d'(z)`, the sum over the zeros `z` in the box. So if these
integrals vanish, the signs add up to zero. That the integrals vanish in one and three dimensions
is proved where it is used. Pure analysis; no physical assumption is used.

## Main results
- `finite_zeros_of_det_ne_zero`: finitely many zeros in a bounded set
- `sum_sign_det_eq_zero_of_integral_eq_zero`: **the signs of the zeros add up to zero** if the
  integrals `∫ ρ(d) det d'` vanish
-/

@[expose] public section

open MeasureTheory Set Metric Function
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {n : ℕ} {G : Fin n → ℝ} {d : (Fin n → ℝ) → (Fin n → ℝ)}

/-- A map with a nonzero Jacobian determinant at `z` is a local homeomorphism there. -/
private theorem exists_openPartialHomeomorph (hd : ContDiff ℝ 1 d) {z : Fin n → ℝ}
    (hz : (fderiv ℝ d z).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ), z ∈ e.source ∧ ⇑e = d := by
  have h : HasStrictFDerivAt d
      (((fderiv ℝ d z).toContinuousLinearEquivOfDetNeZero hz :
        (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) z := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hd.contDiffAt.hasStrictFDerivAt (hd.differentiable one_ne_zero z).hasFDerivAt one_ne_zero
  exact ⟨h.toOpenPartialHomeomorph d, h.mem_toOpenPartialHomeomorph_source,
    h.toOpenPartialHomeomorph_coe⟩

/-- Nondegenerate zeros are isolated: a bounded set contains only finitely many of them. -/
theorem finite_zeros_of_det_ne_zero (hd : ContDiff ℝ 1 d)
    (h : ∀ k, d k = 0 → (fderiv ℝ d k).det ≠ 0) {s : Set (Fin n → ℝ)}
    (hs : Bornology.IsBounded s) : (s ∩ d ⁻¹' {0}).Finite := by
  have hc : IsCompact (closure s ∩ d ⁻¹' {0}) :=
    hs.isCompact_closure.inter_right (isClosed_singleton.preimage hd.continuous)
  refine (hc.finite ?_).subset (inter_subset_inter_left _ subset_closure)
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro z ⟨hzs, hz⟩
  obtain ⟨e, hze, he⟩ := exists_openPartialHomeomorph hd (h z hz)
  refine ⟨e.source, e.open_source, ?_⟩
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hze, hzs, hz⟩)
  rintro w ⟨hw, -, hw0⟩
  refine e.injOn hw hze ?_
  rw [he, show d w = 0 from hw0, show d z = 0 from hz]

/-! ### Periodicity -/

/-- The point of the period box that differs from `x` by periods. -/
noncomputable def boxReduce (hG : ∀ i, 0 < G i) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => toIcoMod (hG i) 0 (x i)

theorem boxReduce_mem (hG : ∀ i, 0 < G i) (x : Fin n → ℝ) : boxReduce hG x ∈ periodBox G :=
  fun i _ => by simpa [boxReduce] using toIcoMod_mem_Ico (hG i) 0 (x i)

/-- A box periodic function has every integer combination of the periods as a period. -/
theorem IsBoxPeriodic.periodic_sum_zsmul {E : Type*} {g : (Fin n → ℝ) → E}
    (hg : IsBoxPeriodic G g) (m : Fin n → ℤ) :
    Periodic g (∑ i, m i • Pi.single i (G i)) :=
  Finset.sum_induction _ (Periodic g) (fun _ _ h h' => h.add_period h')
    (fun x => by rw [add_zero]) fun i _ => (hg i).zsmul (m i)

theorem sum_single_toIcoDiv (hG : ∀ i, 0 < G i) (x : Fin n → ℝ) :
    boxReduce hG x + ∑ i, toIcoDiv (hG i) 0 (x i) • Pi.single i (G i) = x := by
  funext j
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single j, Pi.smul_apply, Pi.single_eq_same]
  · exact toIcoMod_add_toIcoDiv_zsmul (hG j) 0 (x j)
  · intro i _ hi
    rw [Pi.smul_apply, Pi.single_eq_of_ne' hi, smul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- A box periodic function takes the same value at the reduced point. -/
theorem IsBoxPeriodic.apply_boxReduce {E : Type*} {g : (Fin n → ℝ) → E} (hg : IsBoxPeriodic G g)
    (hG : ∀ i, 0 < G i) (x : Fin n → ℝ) : g (boxReduce hG x) = g x := by
  conv_rhs => rw [← sum_single_toIcoDiv hG x]
  exact (hg.periodic_sum_zsmul _ _).symm

theorem boxReduce_of_mem (hG : ∀ i, 0 < G i) {x : Fin n → ℝ} (hx : x ∈ periodBox G) :
    boxReduce hG x = x := by
  funext i
  refine (toIcoMod_eq_self (hG i)).2 ?_
  simpa using hx i (mem_univ i)

theorem boxReduce_add_boxReduce (hG : ∀ i, 0 < G i) (x c : Fin n → ℝ) :
    boxReduce hG (boxReduce hG x + c) = boxReduce hG (x + c) := by
  funext i
  have h : boxReduce hG x i + c i = x i + c i - toIcoDiv (hG i) 0 (x i) • G i := by
    simp only [boxReduce, toIcoMod]
    ring
  change toIcoMod (hG i) 0 (boxReduce hG x i + c i) = toIcoMod (hG i) 0 (x i + c i)
  rw [h, toIcoMod_sub_zsmul]

/-- The derivative of a box periodic function is box periodic. -/
theorem IsBoxPeriodic.fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin n → ℝ) → E} (hg : IsBoxPeriodic G g) : IsBoxPeriodic G (fderiv ℝ g) := by
  intro i x
  have e : (fun y => g (y + Pi.single i (G i))) = g := funext (hg i)
  rw [← fderiv_comp_add_right, e]

/-! ### The integral near the zeros -/

/-- **The local degree**: on a set where `d` is injective and the Jacobian determinant has one
sign, `∫ ρ(d k) det d'(k) dk` is that sign if `ρ` has the integral `1` and is supported in the
image of the set. -/
private theorem setIntegral_comp_mul_det_eq_sign (hd : Differentiable ℝ d) {U : Set (Fin n → ℝ)}
    (hU : MeasurableSet U) (hinj : InjOn d U) {s : SignType}
    (hs : ∀ k ∈ U, SignType.sign (fderiv ℝ d k).det = s) {ρ : (Fin n → ℝ) → ℝ}
    (hsupp : ∀ y, ρ y ≠ 0 → y ∈ d '' U) (hρ : ∫ y, ρ y = 1) :
    ∫ k in U, ρ (d k) * (fderiv ℝ d k).det = (s : ℝ) := by
  have h1 : ∫ k in U, ρ (d k) * (fderiv ℝ d k).det
      = ∫ k in U, (s : ℝ) * (|(fderiv ℝ d k).det| * ρ (d k)) := by
    refine setIntegral_congr_fun hU fun k hk => ?_
    rw [← hs k hk, ← mul_assoc, sign_mul_abs, mul_comm]
  have h2 : ∫ k in U, |(fderiv ℝ d k).det| * ρ (d k) = ∫ y in d '' U, ρ y :=
    (integral_image_eq_integral_abs_det_fderiv_smul volume hU
      (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) hinj ρ).symm
  have h3 : ∫ y in d '' U, ρ y = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hρ]
    exact fun y hy => not_not.1 fun h => hy (hsupp y h)
  rw [h1, integral_const_mul, h2, h3, mul_one]

/-- The signs add up to zero if no zero lies on the boundary of the box. -/
private theorem sum_sign_det_eq_zero_of_interior (hd : ContDiff ℝ 1 d)
    (h : ∀ k, d k = 0 → (fderiv ℝ d k).det ≠ 0)
    (hint : ∀ k ∈ Icc 0 G, d k = 0 → ∀ i, k i ∈ Ioo 0 (G i))
    (Z : Finset (Fin n → ℝ)) (hZ : ∀ z, z ∈ Z ↔ z ∈ periodBox G ∧ d z = 0)
    (hv : ∀ ρ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
      ∫ k in periodBox G, ρ (d k) * (fderiv ℝ d k).det = 0) :
    ∑ z ∈ Z, ((SignType.sign (fderiv ℝ d z).det : SignType) : ℝ) = 0 := by
  set J : (Fin n → ℝ) → ℝ := fun k => (fderiv ℝ d k).det with hJ
  have hJc : Continuous J :=
    ContinuousLinearMap.continuous_det.comp (hd.continuous_fderiv one_ne_zero)
  have hmemIcc : ∀ z ∈ Z, z ∈ Icc 0 G := fun z hz =>
    have h1 := ((hZ z).1 hz).1
    ⟨fun i => (h1 i (mem_univ i)).1, fun i => (h1 i (mem_univ i)).2.le⟩
  obtain ⟨W, hW, hWd⟩ := (Z.finite_toSet).t2_separation
  -- neighbourhoods of the zeros on which `d` is injective and the sign of `det d'` is constant
  have hU : ∀ z ∈ Z, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ z ∈ U ∧ U ⊆ W z ∧ U ⊆ periodBox G ∧
      InjOn d U ∧ (∀ k ∈ U, SignType.sign (J k) = SignType.sign (J z)) ∧ IsOpen (d '' U) := by
    intro z hz
    have hz0 := ((hZ z).1 hz).2
    obtain ⟨e, hze, he⟩ := exists_openPartialHomeomorph hd (h z hz0)
    have hsign : IsOpen {k | 0 < J z * J k} := isOpen_lt continuous_const (continuous_const.mul hJc)
    have hbox : IsOpen (univ.pi fun i => Ioo 0 (G i)) := isOpen_set_pi finite_univ fun _ _ =>
      isOpen_Ioo
    set U := e.source ∩ W z ∩ {k | 0 < J z * J k} ∩ univ.pi fun i => Ioo 0 (G i) with hUd
    have hUo : IsOpen U := ((e.open_source.inter (hW z).2).inter hsign).inter hbox
    have hUs : U ⊆ e.source := fun k hk => hk.1.1.1
    refine ⟨U, hUo, ⟨⟨⟨hze, (hW z).1⟩, mul_self_pos.2 (h z hz0)⟩,
      fun i _ => hint z (hmemIcc z hz) hz0 i⟩, fun k hk => hk.1.1.2, fun k hk i _ =>
      ⟨(hk.2 i (mem_univ i)).1.le, (hk.2 i (mem_univ i)).2⟩, he ▸ e.injOn.mono hUs, ?_,
      he ▸ e.isOpen_image_of_subset_source hUo hUs⟩
    intro k hk
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos (show 0 < J z * J k from hk.1.2) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [sign_pos h1, sign_pos h2]
    · rw [sign_neg h1, sign_neg h2]
  choose! U hUo hzU hUW hUbox hUinj hUsign hUim using hU
  have hdisj : (Z : Set (Fin n → ℝ)).PairwiseDisjoint U := fun a ha b hb hab =>
    (hWd ha hb hab).mono (hUW a ha) (hUW b hb)
  -- a ball around `0` whose preimage lies in these neighbourhoods
  have hr : ∃ r > 0, (∀ z ∈ Z, ball 0 r ⊆ d '' U z)
      ∧ ∀ k ∈ periodBox G, (∀ z ∈ Z, k ∉ U z) → r ≤ ‖d k‖ := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ Z, ball 0 r ⊆ d '' U z := by
      refine (Filter.eventually_all_finset Z).2 fun z hz => ?_
      have h0 : (0 : Fin n → ℝ) ∈ d '' U z := ⟨z, hzU z hz, ((hZ z).1 hz).2⟩
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hUim z hz) 0 h0
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      exact (ball_subset_ball hs.2.le).trans hsub
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k ∈ periodBox G, (∀ z ∈ Z, k ∉ U z) → r ≤ ‖d k‖ := by
      set K := Icc 0 G \ ⋃ z ∈ Z, U z with hK
      have hKc : IsCompact K := isCompact_Icc.diff (isOpen_biUnion hUo)
      have hK0 : ∀ k ∈ K, 0 < ‖d k‖ := by
        rintro k ⟨hk, hkU⟩
        refine norm_pos_iff.2 fun h0 => hkU ?_
        have hkbox : k ∈ periodBox G := fun i _ =>
          ⟨(hint k hk h0 i).1.le, (hint k hk h0 i).2⟩
        have hkZ := (hZ k).2 ⟨hkbox, h0⟩
        exact mem_biUnion hkZ (hzU k hkZ)
      obtain ⟨r, hr, hle⟩ := hKc.exists_forall_le' hd.continuous.norm.continuousOn hK0
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs k hk hkU
      refine hs.2.le.trans (hle k ⟨⟨fun i => (hk i (mem_univ i)).1,
        fun i => (hk i (mem_univ i)).2.le⟩, ?_⟩)
      simpa using hkU
    obtain ⟨r, ⟨h1, h2⟩, hr⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨r, hr, h1, h2⟩
  obtain ⟨r, hr, hrim, hrout⟩ := hr
  -- the bump function
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set ρ := b.normed volume with hρ
  have hρs : ∀ y, r ≤ ‖y‖ → ρ y = 0 := by
    intro y hy
    refine notMem_support.1 fun hmem => ?_
    rw [hρ, b.support_normed_eq, mem_ball_zero_iff] at hmem
    exact absurd hmem (not_lt.2 hy)
  have hint0 : Integrable (fun k => ρ (d k) * J k) (volume.restrict (periodBox G)) :=
    integrableOn_periodBox ((b.contDiff_normed (n := 0)).continuous.comp hd.continuous
      |>.mul hJc)
  have hsplit : ∫ k in periodBox G, ρ (d k) * J k = ∑ z ∈ Z, ∫ k in U z, ρ (d k) * J k := by
    rw [← integral_biUnion_finset Z (fun z hz => (hUo z hz).measurableSet) hdisj fun z hz =>
      hint0.mono_measure (Measure.restrict_mono (hUbox z hz) le_rfl)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_periodBox G)
      (iUnion₂_subset hUbox) fun k hk => ?_
    have : r ≤ ‖d k‖ := hrout k hk.1 fun z hz hkz => hk.2 (mem_biUnion hz hkz)
    rw [hρs _ this, zero_mul]
  have hterm : ∀ z ∈ Z, ∫ k in U z, ρ (d k) * J k
      = ((SignType.sign (J z) : SignType) : ℝ) := by
    intro z hz
    refine setIntegral_comp_mul_det_eq_sign (hd.differentiable one_ne_zero) (hUo z hz).measurableSet
      (hUinj z hz) (hUsign z hz) ?_ (by rw [hρ, b.integral_normed])
    intro y hy
    by_contra hyU
    refine hy (hρs y (not_lt.1 fun hlt => hyU (hrim z hz ?_)))
    rwa [mem_ball_zero_iff]
  rw [← Finset.sum_congr rfl hterm, ← hsplit]
  exact hv ρ b.contDiff_normed b.hasCompactSupport_normed

/-- **The signs of the zeros of a periodic map add up to zero** if the integrals
`∫ ρ(d k) det d'(k) dk` over the period box vanish for all smooth `ρ` of compact support. -/
theorem sum_sign_det_eq_zero_of_integral_eq_zero (hG : ∀ i, 0 < G i) (hd : ContDiff ℝ 1 d)
    (hp : IsBoxPeriodic G d) (h : ∀ k, d k = 0 → (fderiv ℝ d k).det ≠ 0)
    (Z : Finset (Fin n → ℝ)) (hZ : ∀ z, z ∈ Z ↔ z ∈ periodBox G ∧ d z = 0)
    (hv : ∀ ρ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
      ∫ k in periodBox G, ρ (d k) * (fderiv ℝ d k).det = 0) :
    ∑ z ∈ Z, ((SignType.sign (fderiv ℝ d z).det : SignType) : ℝ) = 0 := by
  -- a shift such that no zero lies on the boundary of the box
  have hc : ∀ i, ∃ c ∈ Ico 0 (G i), ∀ z ∈ Z, z i ≠ c := by
    intro i
    obtain ⟨c, hc, hcZ⟩ := (Ico_infinite (hG i)).exists_notMem_finset (Z.image fun z => z i)
    exact ⟨c, hc, fun z hz h => hcZ (Finset.mem_image.2 ⟨z, hz, h⟩)⟩
  choose c hcm hcz using hc
  set d' : (Fin n → ℝ) → (Fin n → ℝ) := fun k => d (k + c) with hd'
  have hfd : ∀ k, fderiv ℝ d' k = fderiv ℝ d (k + c) := fun k => fderiv_comp_add_right c
  have hd'c : ContDiff ℝ 1 d' := hd.comp (contDiff_id.add contDiff_const)
  have hred : ∀ x, d (boxReduce hG x) = d x := hp.apply_boxReduce hG
  have hfred : ∀ x, fderiv ℝ d (boxReduce hG x) = fderiv ℝ d x := hp.fderiv.apply_boxReduce hG
  -- the zeros of the shifted map
  set e : (Fin n → ℝ) → (Fin n → ℝ) := fun z => boxReduce hG (z - c) with he
  have hback : ∀ z ∈ periodBox G, boxReduce hG (e z + c) = z := fun z hz => by
    rw [he, boxReduce_add_boxReduce, sub_add_cancel, boxReduce_of_mem hG hz]
  have hforth : ∀ w ∈ periodBox G, e (boxReduce hG (w + c)) = w := fun w hw => by
    change boxReduce hG (boxReduce hG (w + c) + -c) = w
    rw [boxReduce_add_boxReduce, add_neg_cancel_right, boxReduce_of_mem hG hw]
  have hde : ∀ z, d' (e z) = d z := fun z => by
    change d (e z + c) = d z
    rw [← hred, he, boxReduce_add_boxReduce, sub_add_cancel, hred]
  have hfe : ∀ z, fderiv ℝ d' (e z) = fderiv ℝ d z := fun z => by
    rw [hfd, ← hfred, he, boxReduce_add_boxReduce, sub_add_cancel, hfred]
  have hZ' : ∀ w, w ∈ Z.image e ↔ w ∈ periodBox G ∧ d' w = 0 := by
    intro w
    rw [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨boxReduce_mem hG _, (hde z).trans ((hZ z).1 hz).2⟩
    · rintro ⟨hw, h0⟩
      refine ⟨boxReduce hG (w + c), (hZ _).2 ⟨boxReduce_mem hG _, ?_⟩, hforth w hw⟩
      rw [hred]
      exact h0
  have hinj : InjOn e Z := fun a ha b hb hab => by
    rw [← hback a ((hZ a).1 ha).1, ← hback b ((hZ b).1 hb).1, hab]
  have key := sum_sign_det_eq_zero_of_interior (G := G) hd'c
    (fun k h0 => by rw [hfd]; exact h _ h0) ?_ (Z.image e) hZ' ?_
  · rw [Finset.sum_image hinj] at key
    simpa only [hfe] using key
  · intro k hk h0 i
    have hzZ : boxReduce hG (k + c) ∈ Z := (hZ _).2 ⟨boxReduce_mem hG _, (hred _).trans h0⟩
    have hne : ∀ m : ℤ, k i ≠ m • G i := by
      intro m hm
      refine hcz i _ hzZ ?_
      have h1 : toIcoMod (hG i) 0 (c i) = c i :=
        (toIcoMod_eq_self (hG i)).2 (by simpa using hcm i)
      change toIcoMod (hG i) 0 (k i + c i) = c i
      rw [hm, add_comm, toIcoMod_add_zsmul, h1]
    have h0i : k i ≠ 0 := by simpa using hne 0
    have h1i : k i ≠ G i := by simpa using hne 1
    exact ⟨lt_of_le_of_ne (hk.1 i) h0i.symm, lt_of_le_of_ne (hk.2 i) h1i⟩
  · intro ρ hρ hρc
    have hper : IsBoxPeriodic G fun k => ρ (d k) * (fderiv ℝ d k).det := fun i x => by
      change ρ (d (x + Pi.single i (G i))) * (fderiv ℝ d (x + Pi.single i (G i))).det = _
      rw [hp i x, hp.fderiv i x]
    simp only [d', hfd]
    rw [setIntegral_periodBox_add hG hper c]
    exact hv ρ hρ hρc

end PhysicsMath.Mathematics
