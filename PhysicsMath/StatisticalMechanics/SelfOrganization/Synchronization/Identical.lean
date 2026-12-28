module

public import PhysicsMath.StatisticalMechanics.SelfOrganization.Synchronization.Locking

/-!
# Identical oscillators synchronize

With one common frequency `ν` the order parameter of Kuramoto's model does not decrease for
`K ≥ 0`, and for `K > 0` phases that start in an open half circle converge to a common phase.

## Physical assumptions
None.

## Main results
- `IsKuramotoSolution.hasDerivAt_norm_sq_orderParameter`: `d r²/dt = (2K/N) ∑ (pull)²`
- `IsKuramotoSolution.monotone_norm_orderParameter`
- `IsKuramotoSolution.tendsto_common_phase`

## References
- S. H. Strogatz, *From Kuramoto to Crawford*, Physica D **143**, 1 (2000)
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

variable {ι : Type*} [Fintype ι] {K ν : ℝ} {θ : ℝ → ι → ℝ}

theorem norm_sq_orderParameter (x : ι → ℝ) : ‖orderParameter x‖ ^ 2
    = (∑ i, ∑ j, cos (x j - x i)) / (Fintype.card ι : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, re_orderParameter, im_orderParameter,
    div_mul_div_comm, div_mul_div_comm, ← add_div, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib, ← sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [cos_sub]
    ring

/-- **The order parameter of identical oscillators**: `d r²/dt = (2K/N) ∑ i (pull on i)²`. -/
theorem IsKuramotoSolution.hasDerivAt_norm_sq_orderParameter
    (h : IsKuramotoSolution (fun _ => ν) K θ) (t : ℝ) :
    HasDerivAt (fun s => ‖orderParameter (θ s)‖ ^ 2)
      (2 * K / Fintype.card ι * ∑ i, coupling (θ t) i ^ 2) t := by
  simp only [norm_sq_orderParameter]
  set v := kuramotoField (fun _ => ν) K (θ t) with hv
  have h1 : HasDerivAt (fun s => ∑ i, ∑ j, cos (θ s j - θ s i))
      (∑ i, ∑ j, -sin (θ t j - θ t i) * (v j - v i)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((h.hasDerivAt_apply t j).sub (h.hasDerivAt_apply t i)).cos
  refine (h1.div_const _).congr_deriv ?_
  have h2 : ∑ i, ∑ j, -sin (θ t j - θ t i) * (v j - v i)
      = 2 * ∑ i, v i * ∑ j, sin (θ t j - θ t i) := by
    rw [← sum_mul_sum_antisymm v (g := fun i j => sin (θ t j - θ t i))
      (fun i j => by rw [← sin_neg, neg_sub])]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rcases isEmpty_or_nonempty ι
  · simp
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h3 : ∑ i, v i * ∑ j, sin (θ t j - θ t i)
      = Fintype.card ι * K * ∑ i, coupling (θ t) i ^ 2 := by
    have h4 : ∀ i, v i * ∑ j, sin (θ t j - θ t i)
        = Fintype.card ι * ν * coupling (θ t) i
          + Fintype.card ι * K * coupling (θ t) i ^ 2 := fun i => by
      have h5 : ∑ j, sin (θ t j - θ t i) = Fintype.card ι * coupling (θ t) i := by
        rw [coupling, mul_div_cancel₀ _ hN]
      rw [h5, hv, kuramotoField]
      ring
    simp only [h4, Finset.sum_add_distrib, ← Finset.mul_sum, sum_coupling, mul_zero, zero_add]
  rw [h2, h3]
  field_simp

/-- **The order parameter of identical oscillators does not decrease** for `K ≥ 0`. -/
theorem IsKuramotoSolution.monotone_norm_orderParameter
    (h : IsKuramotoSolution (fun _ => ν) K θ) (hK : 0 ≤ K) :
    Monotone fun t => ‖orderParameter (θ t)‖ := by
  have h1 : Monotone fun t => ‖orderParameter (θ t)‖ ^ 2 := by
    refine monotone_of_hasDerivAt_nonneg (fun t => h.hasDerivAt_norm_sq_orderParameter t)
      fun t => ?_
    exact mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact fun a b hab => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1 hab)

/-- A chord of the sine: `(sin D / D) x² ≤ x sin x` for `|x| ≤ D ≤ π`. -/
private theorem sin_div_mul_sq_le {a D : ℝ} (hD0 : 0 < D) (hD : D ≤ π) (ha : |a| ≤ D) :
    sin D / D * a ^ 2 ≤ a * sin a := by
  have key : ∀ b, 0 ≤ b → b ≤ D → sin D / D * b ≤ sin b := fun b hb hbD => by
    have hcv := strictConcaveOn_sin_Icc.concaveOn.2
    have h := hcv (left_mem_Icc.mpr pi_pos.le) (show D ∈ Icc 0 π from ⟨hD0.le, hD⟩)
      (sub_nonneg.mpr ((div_le_one hD0).mpr hbD)) (div_nonneg hb hD0.le)
      (sub_add_cancel 1 (b / D))
    simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, div_mul_cancel₀ _ hD0.ne'] at h
    rwa [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  have h := key |a| (abs_nonneg a) ha
  have h1 : a * sin a = |a| * sin |a| := by
    rcases abs_cases a with ⟨h', _⟩ | ⟨h', _⟩
    · rw [h']
    · rw [h', sin_neg, neg_mul_neg]
  rw [h1, ← sq_abs a, sq, ← mul_assoc, mul_comm |a| (sin |a|)]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg a)

/-- **Identical oscillators in an open half circle synchronize**: all phases approach the rotation
`φ + ν t`, where `φ` is the mean of the initial phases. -/
theorem IsKuramotoSolution.tendsto_common_phase (h : IsKuramotoSolution (fun _ => ν) K θ)
    (hK : 0 < K) (h0 : ∀ i k, θ 0 i - θ 0 k < π) (i : ι) :
    Tendsto (fun t => θ t i - ν * t) atTop (𝓝 (meanValue (θ 0))) := by
  have : Nonempty ι := ⟨i⟩
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨⟨a, b⟩, hab⟩ := Finite.exists_max fun p : ι × ι => θ 0 p.1 - θ 0 p.2
  obtain ⟨D, hD1, hD⟩ := exists_between (max_lt (h0 a b) pi_pos)
  rw [max_lt_iff] at hD1
  have harc : ∀ t, 0 ≤ t → ∀ i k, θ t i - θ t k < D := fun t ht =>
    h.sub_lt_of_sub_lt hK.le hD.le (fun i k => by
      rw [sub_self]
      exact mul_pos hK (sin_pos_of_pos_of_lt_pi hD1.2 hD))
      (fun i k => (hab (i, k)).trans_lt hD1.1) ht
  set φ : ℝ := meanValue (θ 0) with hφ
  have hsol : IsKuramotoSolution (fun _ : ι => ν) K fun t _ => φ + ν * t := fun t => by
    refine hasDerivAt_pi.mpr fun _ => ?_
    have h1 : kuramotoField (fun _ : ι => ν) K (fun _ => φ + ν * t) i = ν := by
      simp [kuramotoField, coupling]
    have h2 : HasDerivAt (fun t => φ + ν * t) ν t := by
      simpa using ((hasDerivAt_id t).const_mul ν).const_add φ
    refine h2.congr_deriv ?_
    simp [kuramotoField, coupling]
  have hsum : ∑ i, θ 0 i = ∑ _i : ι, (φ + ν * 0) := by
    rw [mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hφ, meanValue,
      mul_div_cancel₀ _ hN]
  set c := sin D / D with hc
  have hc0 : 0 < c := div_pos (sin_pos_of_pos_of_lt_pi hD1.2 hD) hD1.2
  have hcon : ∀ t, 0 ≤ t → ∀ i j,
      c * ((θ t j - θ t i) - ((φ + ν * t) - (φ + ν * t))) ^ 2
      ≤ ((θ t j - θ t i) - ((φ + ν * t) - (φ + ν * t)))
        * (sin (θ t j - θ t i) - sin ((φ + ν * t) - (φ + ν * t))) := fun t ht i j => by
    rw [sub_self, sub_zero, sin_zero, sub_zero]
    exact sin_div_mul_sq_le hD1.2 hD.le
      (abs_le.mpr ⟨by linarith [harc t ht i j], (harc t ht j i).le⟩)
  set V₀ := ∑ i, (θ 0 i - (φ + ν * 0)) ^ 2 with hV₀
  have hlim : Tendsto (fun t => √(V₀ * exp (-(2 * K * c * t)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => exp (-(2 * K * c * t))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    simpa using (h1.const_mul V₀).sqrt
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h1 := h.sum_sq_sub_le hsol hK.le hsum hcon ht
  refine Real.le_sqrt_of_sq_le ((le_of_eq ?_).trans ((Finset.single_le_sum
    (f := fun i => (θ t i - (φ + ν * t)) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans h1))
  rw [Real.norm_eq_abs, sq_abs]
  ring

end PhysicsMath.StatisticalMechanics.SelfOrganization
