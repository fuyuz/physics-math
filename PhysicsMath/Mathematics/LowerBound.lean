module

public import PhysicsMath.Mathematics.SpectralTheorem
public import PhysicsMath.Mathematics.Yosida

/-!
# Self-adjoint operators that are bounded from below

If `m ‖ψ‖² ≤ ⟪ψ, A ψ⟫` on the domain of a self-adjoint `A`, then the spectrum of `A` lies in
`[m, ∞)`: every `E < m` is in the resolvent set, and the spectral measure gives no weight to
`(-∞, m)`. Pure mathematics; no physical assumption is used.

## Main results
- `bijective_sub_smul_of_lt_bound`: `A - E : D(A) → H` is bijective for `E < m`
- `measure_spectralMeasure_Iio_eq_zero`: `μ_ψ((-∞, m)) = 0`

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, Ch. VIII
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology ENNReal

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {m : ℝ}

omit [CompleteSpace H] in
/-- Below the lower bound `(A - E) ψ` controls `ψ`: `(m - E) ‖ψ‖ ≤ ‖(A - E) ψ‖`. -/
theorem sub_mul_norm_le (h : ∀ ψ : A.domain, m * ‖(ψ : H)‖ ^ 2 ≤ (⟪(ψ : H), A ψ⟫_ℂ).re)
    (E : ℝ) (ψ : A.domain) : (m - E) * ‖(ψ : H)‖ ≤ ‖A ψ - (E : ℂ) • (ψ : H)‖ := by
  rcases eq_or_ne ‖(ψ : H)‖ 0 with h0 | h0
  · rw [h0, mul_zero]
    exact norm_nonneg _
  have hpos : 0 < ‖(ψ : H)‖ := lt_of_le_of_ne (norm_nonneg _) h0.symm
  refine le_of_mul_le_mul_right ?_ hpos
  have h1 := (re_inner_le_norm (𝕜 := ℂ) (ψ : H) (A ψ - (E : ℂ) • (ψ : H)))
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, map_sub,
    RCLike.re_to_complex, RCLike.re_to_complex, ← RCLike.ofReal_pow,
    ← Complex.coe_algebraMap, ← map_mul, Complex.coe_algebraMap, Complex.ofReal_re] at h1
  nlinarith [h ψ]

/-- **The resolvent set contains `(-∞, m)`**: `A - E : D(A) → H` is bijective for `E < m`. -/
theorem bijective_sub_smul_of_lt_bound (hA : IsSelfAdjoint A)
    (h : ∀ ψ : A.domain, m * ‖(ψ : H)‖ ^ 2 ≤ (⟪(ψ : H), A ψ⟫_ℂ).re) {E : ℝ} (hE : E < m) :
    Function.Bijective fun ψ : A.domain => A ψ - (E : ℂ) • (ψ : H) := by
  have hm : 0 < m - E := sub_pos.mpr hE
  set T : A.domain →ₗ[ℂ] H := A.toFun - (E : ℂ) • A.domain.subtype with hT
  have hTa : ∀ ψ, T ψ = A ψ - (E : ℂ) • (ψ : H) := fun _ => rfl
  have hbound : ∀ ψ : A.domain, ‖(ψ : H)‖ ≤ (m - E)⁻¹ * ‖T ψ‖ := fun ψ => by
    rw [le_inv_mul_iff₀ hm, hTa]
    exact sub_mul_norm_le h E ψ
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun ψ h0 => ?_
    have := hbound ψ
    rw [h0, norm_zero, mul_zero] at this
    exact Subtype.ext (norm_le_zero_iff.mp this)
  refine ⟨hinj, fun y => ?_⟩
  have hclosed : IsClosed (LinearMap.range T : Set H) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hz
    choose ψ hψ using hu
    have hcauchy : CauchySeq fun n => (ψ n : H) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ((m - E) * ε) (mul_pos hm hε)
      refine ⟨N, fun i hi j hj => ?_⟩
      have h1 := hbound (ψ i - ψ j)
      rw [map_sub, hψ i, hψ j, Submodule.coe_sub, ← dist_eq_norm, ← dist_eq_norm] at h1
      refine h1.trans_lt ?_
      rw [inv_mul_lt_iff₀ hm]
      exact hN i hi j hj
    obtain ⟨φ, hφ⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hAlim : Tendsto (fun n => A (ψ n)) atTop (𝓝 (z + (E : ℂ) • φ)) := by
      refine (hlim.add (hφ.const_smul (E : ℂ))).congr fun n => ?_
      rw [← hψ n, hTa, sub_add_cancel]
    have hgraph : (φ, z + (E : ℂ) • φ) ∈ A.graph :=
      hA.isClosed.mem_of_tendsto (hφ.prodMk_nhds hAlim)
        (Eventually.of_forall fun n => A.mem_graph (ψ n))
    obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff A).mp hgraph
    refine ⟨x, ?_⟩
    have h1 : (x : H) = φ := hx1
    have h2 : A x = z + (E : ℂ) • φ := hx2
    rw [hTa, h1, h2, add_sub_cancel_right]
  have hdense : (LinearMap.range T).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro χ hχ
    have key : ∀ x : A.domain, ⟪(E : ℂ) • χ, (x : H)⟫_ℂ = ⟪χ, A x⟫_ℂ := by
      intro x
      have h0 : ⟪T x, χ⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self T x) hχ
      rw [hTa, inner_sub_left, inner_smul_left, Complex.conj_ofReal, sub_eq_zero] at h0
      rw [inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm χ (A x), h0, map_mul,
        Complex.conj_ofReal, inner_conj_symm]
    have hmem : χ ∈ A.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists χ ⟨_, key⟩
    have hval : A.adjoint ⟨χ, hmem⟩ = (E : ℂ) • χ :=
      LinearPMap.adjoint_apply_eq hA.dense_domain ⟨χ, hmem⟩ key
    have gen : ∀ B : H →ₗ.[ℂ] H, A.adjoint = B → ∃ hχ : χ ∈ B.domain, B ⟨χ, hχ⟩ = (E : ℂ) • χ := by
      rintro B rfl
      exact ⟨hmem, hval⟩
    obtain ⟨hχA, hv⟩ := gen A (LinearPMap.isSelfAdjoint_def.mp hA)
    have := hbound ⟨χ, hχA⟩
    rw [hTa, hv, sub_self, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  have hy : y ∈ (LinearMap.range T).topologicalClosure := hdense ▸ Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, hclosed.closure_eq] at hy
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, hx⟩

/-- **The spectral measure lives on `[m, ∞)`**: `μ_ψ((-∞, m)) = 0` for every `ψ`. -/
theorem measure_spectralMeasure_Iio_eq_zero (hA : IsSelfAdjoint A)
    (h : ∀ ψ : A.domain, m * ‖(ψ : H)‖ ^ 2 ≤ (⟪(ψ : H), A ψ⟫_ℂ).re) (ψ : H) :
    (spectralMeasure hA).measure ψ (Iio m) = 0 := by
  set F := spectralMeasure hA with hF
  have key : ∀ n : ℕ, F.measure ψ (Ico (-(n : ℝ)) m) = 0 := by
    intro n
    set s : Set ℝ := Ico (-(n : ℝ)) m with hs
    have hsm : MeasurableSet s := measurableSet_Ico
    set χ := F.integral (s.indicator 1) ψ with hχ
    have hμ : F.measure χ = (F.measure ψ).restrict s := by
      rw [hχ, F.measure_integral_apply (IsBddMeasurable.indicator hsm),
        ← withDensity_indicator_one hsm]
      congr 1
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    have hbdd : ∀ᵐ x ∂F.measure χ, x ∈ s := by
      rw [hμ]
      exact ae_restrict_mem hsm
    have hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) (F.measure χ) := fun k => by
      refine Integrable.of_bound (by fun_prop) ((n + |m|) ^ k) ?_
      filter_upwards [hbdd] with x hx
      rw [norm_pow, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) _
      · linarith [hx.1, abs_nonneg m]
      · exact hx.2.le.trans ((le_abs_self m).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    have hdom : χ ∈ A.domain := (mem_domain_iff_integrable_sq hA χ).mpr (hint 2)
    have hquad := h ⟨χ, hdom⟩
    rw [inner_apply_eq_integral hA ⟨χ, hdom⟩, Complex.ofReal_re, ← hF] at hquad
    change m * ‖χ‖ ^ 2 ≤ ∫ x, x ∂F.measure χ at hquad
    rw [← F.real_measure_univ χ] at hquad
    have hx1 : Integrable (fun x : ℝ => x) (F.measure χ) := by simpa using hint 1
    have h0 : ∫ x, (m - x) ∂F.measure χ = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae ?_)
      · rw [integral_sub (integrable_const _) hx1, integral_const, smul_eq_mul, mul_comm]
        linarith
      · filter_upwards [hbdd] with x hx
        exact sub_nonneg.mpr hx.2.le
    have h1 : ∀ᵐ x ∂F.measure χ, m - x = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ ((integrable_const _).sub hx1)).mp h0
      filter_upwards [hbdd] with x hx
      exact sub_nonneg.mpr hx.2.le
    have h2 : F.measure χ = 0 := by
      refine Measure.measure_univ_eq_zero.mp (measure_eq_zero_iff_ae_notMem.mpr ?_)
      filter_upwards [h1, hbdd] with x hx hx' _
      exact absurd (sub_eq_zero.mp hx) hx'.2.ne'
    have h3 := congrArg (fun μ : Measure ℝ => μ univ) (hμ.symm.trans h2)
    simpa using h3
  have hU : Iio m = ⋃ n : ℕ, Ico (-(n : ℝ)) m := by
    ext x
    simp only [mem_Iio, mem_iUnion, mem_Ico, exists_and_right, iff_and_self]
    intro _
    obtain ⟨n, hn⟩ := exists_nat_ge (-x)
    exact ⟨n, neg_le.mp hn⟩
  rw [hU]
  exact measure_iUnion_null key

end PhysicsMath.Mathematics
