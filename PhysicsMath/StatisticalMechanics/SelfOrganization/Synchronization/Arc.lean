module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.StatisticalMechanics.SelfOrganization.Synchronization.Kuramoto

/-!
# Phases that stay together

Two estimates for Kuramoto's model with `K > 0`: phases that start in an arc stay in it if the
coupling is strong enough, and two solutions whose phases stay close approach each other.

## Physical assumptions
None.

## Main results
- `IsKuramotoSolution.sub_lt_of_sub_lt`: an arc is invariant
- `IsKuramotoSolution.sum_sq_sub_le`: contraction of two solutions with the same mean phase

## References
- F. Dörfler, F. Bullo, *On the critical coupling for Kuramoto oscillators*,
  SIAM J. Appl. Dyn. Syst. **10**, 1070 (2011)
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

variable {ι : Type*} [Fintype ι] {ω : ι → ℝ} {K D : ℝ} {θ θ' : ℝ → ι → ℝ}

private theorem sin_le_sin_add_sin {a D : ℝ} (ha : 0 ≤ a) (haD : a ≤ D) (hD : D ≤ π) :
    sin D ≤ sin a + sin (D - a) := by
  have h1 : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha (haD.trans hD)
  have h2 : 0 ≤ sin (D - a) := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr haD) (by linarith)
  have h3 := sin_add a (D - a)
  rw [add_sub_cancel] at h3
  rw [h3]
  exact add_le_add (mul_le_of_le_one_right h1 (cos_le_one _))
    (mul_le_of_le_one_left h2 (cos_le_one _))

/-- At a state in which all phases lie in an arc of length `D` and two phases are at its ends,
their distance decreases. -/
private theorem kuramotoField_sub_lt (hK : 0 ≤ K) (hD : D ≤ π) {x : ι → ℝ} {i k : ι}
    (hx : ∀ a b, x a - x b ≤ D) (hik : x i - x k = D) (hω : ω i - ω k < K * sin D) :
    kuramotoField ω K x i - kuramotoField ω K x k < 0 := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have h : coupling x i - coupling x k ≤ -sin D := by
    rw [coupling, coupling, ← sub_div, ← Finset.sum_sub_distrib, div_le_iff₀ hN]
    have hj : ∀ j ∈ Finset.univ, sin (x j - x i) - sin (x j - x k) ≤ -sin D := fun j _ => by
      have h1 := sin_le_sin_add_sin (a := x i - x j) (D := D)
        (by linarith [hx j k]) (hx i j) hD
      rw [show D - (x i - x j) = x j - x k by linarith,
        show x i - x j = -(x j - x i) by ring, sin_neg] at h1
      linarith
    refine (Finset.sum_le_sum hj).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h1 := mul_le_mul_of_nonneg_left h hK
  simp only [kuramotoField]
  linarith

/-- **An arc is invariant**: if `ω i - ω k < K sin D` for all pairs, phases whose differences are
smaller than `D ≤ π` at time `0` keep this property. -/
theorem IsKuramotoSolution.sub_lt_of_sub_lt (h : IsKuramotoSolution ω K θ) (hK : 0 ≤ K)
    (hD : D ≤ π) (hω : ∀ i k, ω i - ω k < K * sin D) (h0 : ∀ i k, θ 0 i - θ 0 k < D) {t : ℝ}
    (ht : 0 ≤ t) (i k : ι) : θ t i - θ t k < D := by
  by_contra hcon
  have hc : ∀ i, Continuous fun t => θ t i := fun i => (continuous_apply i).comp h.continuous
  set B : Set ℝ := Ici 0 ∩ ⋃ p : ι × ι, {t | D ≤ θ t p.1 - θ t p.2} with hB
  have hBc : IsClosed B := isClosed_Ici.inter (isClosed_iUnion_of_finite fun p =>
    isClosed_le continuous_const ((hc p.1).sub (hc p.2)))
  have hBb : BddBelow B := ⟨0, fun t ht => ht.1⟩
  have hBne : B.Nonempty := ⟨t, ht, mem_iUnion.mpr ⟨(i, k), not_lt.mp hcon⟩⟩
  obtain ⟨hτ0, hτm⟩ := hBc.csInf_mem hBne hBb
  set τ := sInf B with hτ
  obtain ⟨⟨a, b⟩, hab⟩ := mem_iUnion.mp hτm
  have hbefore : ∀ s ∈ Ico 0 τ, ∀ i k, θ s i - θ s k < D := fun s hs i k => by
    by_contra h'
    exact notMem_of_lt_csInf hs.2 hBb ⟨hs.1, mem_iUnion.mpr ⟨(i, k), not_lt.mp h'⟩⟩
  have hτpos : 0 < τ := lt_of_le_of_ne hτ0 fun h' => (h0 a b).not_ge (h' ▸ hab)
  have hle : ∀ i k, θ τ i - θ τ k ≤ D := fun i k => by
    have hsub : Icc 0 τ ⊆ {s | θ s i - θ s k ≤ D} := by
      rw [← closure_Ico hτpos.ne]
      exact closure_minimal (fun s hs => (hbefore s hs i k).le)
        (isClosed_le ((hc i).sub (hc k)) continuous_const)
    exact hsub (right_mem_Icc.mpr hτ0)
  have heq : θ τ a - θ τ b = D := le_antisymm (hle a b) hab
  have hd := (h.hasDerivAt_apply τ a).sub (h.hasDerivAt_apply τ b)
  refine (kuramotoField_sub_lt hK hD hle heq (hω a b)).not_ge ?_
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE τ)
  refine ge_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsLT hτpos] with s hs
  rw [slope_def_field]
  refine div_nonneg_of_nonpos ?_ (sub_nonpos.mpr hs.2.le)
  have := hbefore s ⟨hs.1.le, hs.2⟩ a b
  simp only [Pi.sub_apply]
  linarith

/-- **Contraction**: two solutions with the same frequencies and the same total phase at time `0`,
whose phase differences satisfy `c (x - y)² ≤ (x - y) (sin x - sin y)`, approach each other at the
rate `2 K c`. -/
theorem IsKuramotoSolution.sum_sq_sub_le (h : IsKuramotoSolution ω K θ)
    (h' : IsKuramotoSolution ω K θ') (hK : 0 ≤ K) {c : ℝ}
    (hsum : ∑ i, θ 0 i = ∑ i, θ' 0 i)
    (hc : ∀ t, 0 ≤ t → ∀ i j,
      c * ((θ t j - θ t i) - (θ' t j - θ' t i)) ^ 2 ≤ ((θ t j - θ t i) - (θ' t j - θ' t i))
        * (sin (θ t j - θ t i) - sin (θ' t j - θ' t i))) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, (θ t i - θ' t i) ^ 2 ≤ (∑ i, (θ 0 i - θ' 0 i) ^ 2) * exp (-(2 * K * c * t)) := by
  set e : ℝ → ι → ℝ := fun t i => θ t i - θ' t i with he
  set V : ℝ → ℝ := fun t => ∑ i, e t i ^ 2 with hV
  have hmean : ∀ s, ∑ i, e s i = 0 := fun s => by
    simp only [he, Finset.sum_sub_distrib]
    have h1 := h.meanPhase_eq s
    have h2 := h'.meanPhase_eq s
    simp only [meanValue] at h1 h2
    rw [hsum, ← h2] at h1
    rcases isEmpty_or_nonempty ι
    · simp
    have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [(div_left_inj₀ hN).mp h1, sub_self]
  have hVd : ∀ s, HasDerivAt V (∑ i, 2 * e s i
      * (kuramotoField ω K (θ s) i - kuramotoField ω K (θ' s) i)) s := fun s =>
    HasDerivAt.fun_sum fun i _ => by
      refine (((h.hasDerivAt_apply s i).sub (h'.hasDerivAt_apply s i)).pow 2).congr_deriv ?_
      simp [he]
  have hle : ∀ s, 0 ≤ s → ∑ i, 2 * e s i
      * (kuramotoField ω K (θ s) i - kuramotoField ω K (θ' s) i) ≤ -(2 * K * c) * V s := by
    intro s hs
    set g : ι → ι → ℝ := fun i j => sin (θ s j - θ s i) - sin (θ' s j - θ' s i) with hg
    have h1 : ∑ i, 2 * e s i * (kuramotoField ω K (θ s) i - kuramotoField ω K (θ' s) i)
        = K / Fintype.card ι * ∑ i, ∑ j, (e s i - e s j) * g i j := by
      rw [sum_mul_sum_antisymm (e s) (g := g) fun i j => by
        simp only [hg]
        rw [neg_sub, show θ s i - θ s j = -(θ s j - θ s i) by ring,
          show θ' s i - θ' s j = -(θ' s j - θ' s i) by ring, sin_neg, sin_neg]
        ring]
      simp only [Finset.mul_sum (s := Finset.univ) (a := (2 : ℝ)),
        Finset.mul_sum (s := Finset.univ) (a := K / Fintype.card ι)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [kuramotoField, coupling, hg, Finset.sum_sub_distrib]
      ring
    have h2 : ∑ i, ∑ j, (e s i - e s j) * g i j ≤ -c * ∑ i, ∑ j, (e s i - e s j) ^ 2 := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have := hc s hs i j
      have h3 : e s i - e s j = -((θ s j - θ s i) - (θ' s j - θ' s i)) := by
        simp only [he]
        ring
      rw [h3, neg_sq, neg_mul, neg_mul]
      exact neg_le_neg this
    have h3 : ∑ i, ∑ j, (e s i - e s j) ^ 2 = 2 * Fintype.card ι * V s := by
      have h4 : ∀ i, ∑ j, (e s i - e s j) ^ 2 = Fintype.card ι * e s i ^ 2 + V s := fun i => by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hmean, mul_zero, sub_zero, hV]
      simp only [h4, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      simp only [hV]
      ring
    rcases isEmpty_or_nonempty ι
    · simp [hV]
    have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    rw [h1]
    refine (mul_le_mul_of_nonneg_left h2 (div_nonneg hK hN.le)).trans_eq ?_
    rw [h3]
    field_simp
  have hanti : AntitoneOn (fun s => V s * exp (2 * K * c * s)) (Ici 0) := by
    have hg : ∀ s, HasDerivAt (fun s => V s * exp (2 * K * c * s))
        ((∑ i, 2 * e s i * (kuramotoField ω K (θ s) i - kuramotoField ω K (θ' s) i)
          + 2 * K * c * V s) * exp (2 * K * c * s)) s := fun s => by
      have he' : HasDerivAt (fun s => exp (2 * K * c * s))
          (exp (2 * K * c * s) * (2 * K * c)) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * K * c)).exp
      exact ((hVd s).mul he').congr_deriv (by ring)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s _ => (hg s).hasDerivWithinAt) fun s hs => ?_
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
    linarith [hle s (interior_subset hs)]
  have h1 := hanti self_mem_Ici ht ht
  simp only [mul_zero, exp_zero, mul_one] at h1
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact h1

end PhysicsMath.StatisticalMechanics.SelfOrganization
