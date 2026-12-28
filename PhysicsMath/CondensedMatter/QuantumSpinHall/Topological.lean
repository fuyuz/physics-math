module

public import PhysicsMath.CondensedMatter.QuantumSpinHall.Invariant
public import PhysicsMath.Mathematics.ProjectionFrameFamily

/-!
# Topological invariance of the `ℤ₂` invariant

The invariant does not change while the band is deformed continuously without breaking time
reversal symmetry. Hence two gapped Hamiltonians with different invariants cannot be connected
without closing the gap or breaking the symmetry: a topological insulator is robust against every
small perturbation that respects time reversal.

## Physical assumptions
Those of `Invariant`. The family of bands, or of gapped Hamiltonians, is jointly continuous in the
parameter and the momentum.

## Main results
- `z2Invariant_eq_of_continuousOn`: **the invariant is constant along continuous families**
- `z2Invariant_filledBand_eq`: along gapped Hamiltonians with the symmetry
- `z2Invariant_filledBand_add`: a symmetric perturbation smaller than the gap does not change it

## Not covered
Disorder, which destroys the crystal momentum; interactions.

## References
- C. L. Kane, E. J. Mele, *Z₂ topological order and the quantum spin Hall effect*, Phys. Rev.
  Lett. **95**, 146802 (2005)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumSpinHall

open Matrix Complex Set Filter
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open scoped Real ComplexConjugate Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ}

/-- The invariant of a family of bands is locally constant in the parameter. -/
private theorem eventually_z2Invariant_eq {T : Type*} [TopologicalSpace T]
    {P : T → ℝ × ℝ → Matrix n n ℂ} (hP : ∀ t, IsKramersFamily W (P t))
    (hc : Continuous fun z : T × (ℝ × ℝ) => P z.1 z.2) (t₀ : T) :
    ∀ᶠ t in 𝓝 t₀, z2Invariant W (P t) = z2Invariant W (P t₀) := by
  have hπ := Real.pi_pos
  obtain ⟨r, V₀, hV₀⟩ := (hP t₀).exists_stripFrame hπ.le
  have hper : ∀ t x y, P t (x + 2 * π, y) = P t (x, y) := fun t x y => by
    have h := (hP t).periodic_fst (x, y)
    rwa [Prod.mk_add_mk, add_zero] at h
  obtain ⟨N, hNo, ht₀, V, hVc, hVN⟩ := exists_nhds_periodic_frame hc (fun t => (hP t).isHermitian)
    (fun t => (hP t).idem) hper hπ.le hV₀.continuous hV₀.periodic hV₀.frame
  have hVf : ∀ t : N, IsStripFrame (P t) (V t) 0 π := fun t =>
    ⟨hVc.comp (continuous_const.prodMk continuous_id), (hVN t t.2).1, (hVN t t.2).2⟩
  -- the sign is continuous in the parameter
  set t₁ : N := ⟨t₀, ht₀⟩ with ht₁
  obtain ⟨w, hw⟩ : ∃ w : N → ℝ → ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ,
      ∀ t, w t = sewing W (V t) := ⟨_, fun _ => rfl⟩
  have hwc : ∀ y, Continuous fun z : N × ℝ => w z.1 y z.2 := by
    intro y
    simp only [hw, sewing]
    refine (((hVc.comp (continuous_fst.prodMk (f := fun z : N × ℝ => z.1)
      (g := fun z => (-z.2, y)) (by fun_prop))).matrix_conjTranspose.matrix_mul
        continuous_const).matrix_mul ?_)
    exact (hVc.comp (continuous_fst.prodMk (g := fun z : N × ℝ => (z.2, y))
      (by fun_prop))).matrix_map continuous_conj
  have hsew : ∀ (t : N) (y : ℝ), y ∈ Icc 0 π → y = 0 ∨ y = π → IsSewing (w t y) :=
    fun t y hy hl => by
      rw [hw]
      exact (hVf t).isSewing (hP t) hy hl
  have hsign : ∀ y ∈ Icc 0 π, y = 0 ∨ y = π →
      ContinuousAt (fun t : N => sewingSign (w t y)) t₁ := by
    intro y hy hl
    obtain ⟨s₀, hs₀, hs₀2⟩ := (hsew t₁ y hy hl).exists_sqrt
    set q : N → ℝ → ℂ := fun t x => (w t y x).det / (w t₁ y x).det with hq
    have hqc : Continuous fun z : N × ℝ => q z.1 z.2 :=
      (hwc y).matrix_det.div₀ (((hwc y).comp (continuous_const.prodMk continuous_snd)).matrix_det)
        fun z => (hsew t₁ y hy hl).det_ne_zero _
    have hq1 : ∀ x, q t₁ x = 1 := fun x => div_self ((hsew t₁ y hy hl).det_ne_zero x)
    have hev : ∀ᶠ t in 𝓝 t₁, ∀ x ∈ Icc 0 π, ‖q t x - 1‖ < 1 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
      have h0 : ‖q t₁ x - 1‖ < 1 := by rw [hq1, sub_self, norm_zero]; exact one_pos
      exact ((hqc.sub continuous_const).norm.tendsto (t₁, x)).eventually (Iio_mem_nhds h0)
    have hslit : ∀ z : ℂ, ‖z - 1‖ < 1 → z ∈ slitPlane := fun z hz => by
      have h := mem_slitPlane_of_norm_lt_one hz
      rwa [add_sub_cancel] at h
    have h2 : ∀ z : ℂ, (z ^ (2 : ℂ)⁻¹) ^ 2 = z := fun z => cpow_nat_inv_pow z two_ne_zero
    have heq : (fun t : N => sewingSign (w t y)) =ᶠ[𝓝 t₁] fun t =>
        pfaffian (w t y 0) * pfaffian (w t y π)
          / (s₀ 0 * q t 0 ^ (2 : ℂ)⁻¹ * (s₀ π * q t π ^ (2 : ℂ)⁻¹)) := by
      filter_upwards [hev] with t ht
      refine (hsew t y hy hl).sewingSign_eq (s := fun x => s₀ x * q t x ^ (2 : ℂ)⁻¹) ?_
        fun x _ => ?_
      · exact hs₀.continuousOn.mul (ContinuousOn.cpow_const
          (hqc.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun x hx => hslit _ (ht x hx))
      · rw [mul_pow, hs₀2, h2, hq, mul_div_cancel₀ _ ((hsew t₁ y hy hl).det_ne_zero x)]
    refine ContinuousAt.congr ?_ heq.symm
    have hpf : ∀ x, Continuous fun t : N => pfaffian (w t y x) := fun x =>
      ((hwc y).comp (continuous_id.prodMk continuous_const)).matrix_pfaffian
    have hroot : ∀ x, ContinuousAt (fun t : N => q t x ^ (2 : ℂ)⁻¹) t₁ := fun x => by
      refine ContinuousAt.cpow ?_ continuousAt_const (by rw [hq1]; exact one_mem_slitPlane)
      exact (hqc.comp (continuous_id.prodMk continuous_const)).continuousAt
    refine ((hpf 0).continuousAt.mul (hpf π).continuousAt).div
      ((continuousAt_const.mul (hroot 0)).mul (continuousAt_const.mul (hroot π))) ?_
    have hs0 : ∀ x, s₀ x ≠ 0 := fun x h => (hsew t₁ y hy hl).det_ne_zero x (by
      rw [← hs₀2, h, zero_pow two_ne_zero])
    simp only [hq1, one_cpow, mul_one]
    exact mul_ne_zero (hs0 0) (hs0 π)
  have hz : ContinuousAt (fun t : N => z2Sign W (V t)) t₁ := by
    simp only [z2Sign, ← hw]
    exact (hsign 0 (left_mem_Icc.2 hπ.le) (Or.inl rfl)).mul
      (hsign π (right_mem_Icc.2 hπ.le) (Or.inr rfl))
  have hev : ∀ᶠ t : N in 𝓝 t₁, z2Sign W (V t) = z2Sign W (V t₁) := by
    have h := Metric.tendsto_nhds.1 hz 2 two_pos
    filter_upwards [h] with t ht
    have h1 := z2Sign_sq (hP t) (hVf t)
    have h2 := z2Sign_sq (hP t₁) (hVf t₁)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans h2.symm) with h | h
    · exact h
    have h3 : ‖z2Sign W (V t₁)‖ = 1 := by
      rcases sq_eq_one_iff.1 h2 with h4 | h4 <;> rw [h4] <;> simp
    rw [h, dist_eq_norm, ← neg_add', norm_neg, ← two_mul, norm_mul, h3,
      RCLike.norm_ofNat, mul_one] at ht
    exact absurd ht (lt_irrefl _)
  have hmap : map (Subtype.val : N → T) (𝓝 t₁) = 𝓝 t₀ := hNo.isOpenEmbedding_subtypeVal.map_nhds_eq
    t₁
  rw [← hmap, eventually_map]
  filter_upwards [hev] with t ht
  rw [z2Invariant_eq (hP t) (hVf t), ht, ← z2Invariant_eq (hP t₁) (hVf t₁)]

/-- **Topological invariance**: along a family of bands with time reversal symmetry that depends
continuously on a parameter in a connected set and on the momentum, the `ℤ₂` invariant is
constant. -/
theorem z2Invariant_eq_of_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {P : X → ℝ × ℝ → Matrix n n ℂ}
    (hP : ∀ t ∈ s, IsKramersFamily W (P t))
    (hc : ContinuousOn (fun z : X × (ℝ × ℝ) => P z.1 z.2) (s ×ˢ univ))
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) : z2Invariant W (P a) = z2Invariant W (P b) := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have hc' : Continuous fun z : s × (ℝ × ℝ) => P z.1 z.2 :=
    hc.comp_continuous (f := fun z : s × (ℝ × ℝ) => ((z.1 : X), z.2)) (by fun_prop)
      fun z => ⟨z.1.2, mem_univ _⟩
  have h : IsLocallyConstant fun t : s => z2Invariant W (P t) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ =>
      eventually_z2Invariant_eq (fun t : s => hP t t.2) hc' t₀
  exact h.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

/-- **Two gapped Hamiltonians with different invariants cannot be connected** without closing the
gap or breaking time reversal symmetry: along a continuous family of gapped Hamiltonians with the
symmetry the invariant of the filled states is constant. -/
theorem z2Invariant_filledBand_eq {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {H : X → ℝ × ℝ → Matrix n n ℂ} {μ : ℝ}
    (hH : ∀ t, t ∈ s → IsGappedHamiltonian (H t) μ)
    (hc : ContinuousOn (fun z : X × (ℝ × ℝ) => H z.1 z.2) (s ×ˢ univ)) (hW : Wᴴ * W = 1)
    (hsq : W * W.map (starRingEnd ℂ) = -1)
    (hsym : ∀ t ∈ s, ∀ k, W * (H t k).map (starRingEnd ℂ) * Wᴴ = H t (-k))
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) :
    z2Invariant W (hH a ha).filledBand = z2Invariant W (hH b hb).filledBand := by
  classical
  set P : X → ℝ × ℝ → Matrix n n ℂ := fun t k =>
    if h : t ∈ s then (hH t h).filledBand k else 0 with hP
  have hPe : ∀ t (h : t ∈ s), P t = (hH t h).filledBand := fun t h => by
    funext k
    simp only [hP, dite_eq_left h]
  rw [← hPe a ha, ← hPe b hb]
  refine z2Invariant_eq_of_continuousOn hs (fun t ht => ?_) ?_ ha hb
  · rw [hPe t ht]
    exact (isTimeReversalBand_filledBand (hH t ht) hW hsq (hsym t ht)).isKramersFamily
  -- the spectral projection is continuous along the family
  have hHe : ∀ z ∈ s ×ˢ (univ : Set (ℝ × ℝ)), (H z.1 z.2).IsHermitian := fun z hz =>
    (hH z.1 hz.1).isHermitian z.2
  set A : X × (ℝ × ℝ) → Matrix n n ℂ := fun z =>
    if (H z.1 z.2).IsHermitian then H z.1 z.2 else 0 with hA
  have hAh : ∀ z, (A z).IsHermitian := fun z => by
    simp only [hA]
    split_ifs with h
    exacts [h, isHermitian_zero]
  have hAe : ∀ z ∈ s ×ˢ (univ : Set (ℝ × ℝ)), A z = H z.1 z.2 := fun z hz => by
    simp only [hA, ite_eq_left (hHe z hz)]
  have hgap : ∀ z ∈ s ×ˢ (univ : Set (ℝ × ℝ)),
      (A z - (μ : ℂ) • (1 : Matrix n n ℂ)).det ≠ 0 := fun z hz => by
    rw [hAe z hz]
    exact (hH z.1 hz.1).gap z.2
  refine (continuousOn_spectralProjection hAh (hc.congr hAe) hgap).congr fun z hz => ?_
  have e : ∀ (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian), A = B →
      spectralProjection A hA μ = spectralProjection B hB μ := by
    rintro A _ hA hB rfl
    rfl
  rw [hPe z.1 hz.1]
  exact e _ _ _ _ (hAe z hz).symm

/-- **A small perturbation with time reversal symmetry does not change the invariant**: if
`H + λ V` is gapped for all `λ ∈ [0, 1]`, the filled states of `H + V` have the invariant of
those of `H`. The perturbation may break every other symmetry. -/
theorem z2Invariant_filledBand_add {H V : ℝ × ℝ → Matrix n n ℂ} {μ : ℝ}
    (hH : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      IsGappedHamiltonian (fun k => H k + (t : ℂ) • V k) μ)
    (hHc : Continuous H) (hVc : Continuous V) (hW : Wᴴ * W = 1)
    (hsq : W * W.map (starRingEnd ℂ) = -1)
    (hHs : ∀ k, W * (H k).map (starRingEnd ℂ) * Wᴴ = H (-k))
    (hVs : ∀ k, W * (V k).map (starRingEnd ℂ) * Wᴴ = V (-k)) :
    z2Invariant W (hH 1 (right_mem_Icc.2 zero_le_one)).filledBand
      = z2Invariant W (hH 0 (left_mem_Icc.2 zero_le_one)).filledBand := by
  refine z2Invariant_filledBand_eq isPreconnected_Icc (H := fun (t : ℝ) k => H k + (t : ℂ) • V k)
    hH ?_ hW hsq (fun t _ k => ?_) (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  · exact ((hHc.comp continuous_snd).add ((continuous_ofReal.comp continuous_fst).smul
      (hVc.comp continuous_snd))).continuousOn
  · have h : (H k + (t : ℂ) • V k).map (starRingEnd ℂ)
        = (H k).map (starRingEnd ℂ) + (t : ℂ) • (V k).map (starRingEnd ℂ) := by
      ext
      simp
    rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hHs, hVs]

end PhysicsMath.CondensedMatter.QuantumSpinHall
