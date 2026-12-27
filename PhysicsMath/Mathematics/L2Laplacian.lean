module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.LpSpace
public import PhysicsMath.Mathematics.MultiplicationOperator
public import PhysicsMath.Mathematics.Yosida

/-!
# The Laplacian on `L²`

For a real number `c` the operator `-c Δ` on `L²(E)`, `E` a finite-dimensional real inner product
space, is `𝓕⁻¹ M 𝓕` with the multiplication `M` by `c (2π ‖k‖)²`. It is self-adjoint, acts as
`-c Δ` on Schwartz functions, and for `c ≥ 0` the Schwartz functions are a core of it. Pure
mathematics; no physical assumption is used.

## Main definitions
- `laplacianSymbol c`: the function `k ↦ c (2π ‖k‖)²`
- `negLaplacian c`: the operator `-c Δ` with its maximal domain

## Main results
- `isSelfAdjoint_negLaplacian`
- `mem_domain_negLaplacian_iff`, `fourier_negLaplacian_ae`: domain and values in Fourier space
- `negLaplacian_toLp`: on Schwartz functions it is `-c Δ`
- `exists_schwartz_tendsto_negLaplacian`: **the Schwartz functions are a core**
- `mem_domain_negLaplacian_of_forall_inner`: `-c Δ ψ = η` if this holds weakly, tested against
  Schwartz functions

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* II, §IX.7
-/

@[expose] public section

open MeasureTheory Filter SchwartzMap FourierTransform Laplacian
open scoped InnerProductSpace ComplexConjugate Topology ContDiff Real

namespace PhysicsMath.Mathematics

/-- The Hilbert space of square integrable functions on `E`. -/
scoped notation "L²(" E ")" => MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Fourier transform on `L²(E)`, a unitary operator. -/
noncomputable abbrev fourierUnitary :
    L²(E) ≃ₗᵢ[ℂ] L²(E) :=
  Lp.fourierTransformₗᵢ E ℂ

/-- The Fourier transform of `-c Δ`: the function `k ↦ c (2π ‖k‖)²`. -/
noncomputable def laplacianSymbol (c : ℝ) (k : E) : ℝ := c * (2 * π * ‖k‖) ^ 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_laplacianSymbol (c : ℝ) : Continuous (laplacianSymbol (E := E) c) := by
  unfold laplacianSymbol
  fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_laplacianSymbol (c : ℝ) : Measurable (laplacianSymbol (E := E) c) :=
  (continuous_laplacianSymbol c).measurable

/-- **The operator `-c Δ`** on `L²`: `𝓕⁻¹ (c (2π ‖k‖)²) 𝓕`. -/
noncomputable def negLaplacian (c : ℝ) :
    L²(E) →ₗ.[ℂ] L²(E) :=
  positionIntegral ((multiplicationPVM (measurable_laplacianSymbol c)).unitaryConj
    fourierUnitary.symm)

/-- `-c Δ` is self-adjoint. -/
theorem isSelfAdjoint_negLaplacian (c : ℝ) : IsSelfAdjoint (negLaplacian (E := E) c) :=
  isSelfAdjoint_positionIntegral _

/-- The domain: `(2π‖k‖)² c 𝓕ψ` is square integrable. -/
theorem mem_domain_negLaplacian_iff (c : ℝ) (ψ : L²(E)) :
    ψ ∈ (negLaplacian c).domain
      ↔ MemLp (fun k => (laplacianSymbol c k : ℂ) * fourierUnitary ψ k) 2 :=
  ((multiplicationPVM (measurable_laplacianSymbol c)).mem_domain_unitaryConj
    fourierUnitary.symm).trans
      (mem_domain_multiplicationPMap_iff (measurable_laplacianSymbol c) _)

/-- The values: `𝓕(-c Δ ψ)(k) = c (2π‖k‖)² 𝓕ψ(k)`. -/
theorem fourier_negLaplacian_ae (c : ℝ) (ψ : (negLaplacian (E := E) c).domain) :
    fourierUnitary (negLaplacian c ψ)
      =ᵐ[volume] fun k => (laplacianSymbol c k : ℂ) * fourierUnitary (ψ : L²(E)) k := by
  have hm := measurable_laplacianSymbol (E := E) c
  have hψ : fourierUnitary (ψ : L²(E)) ∈ (multiplicationPMap (ν := volume) hm).domain :=
    ((multiplicationPVM hm).mem_domain_unitaryConj fourierUnitary.symm).mp ψ.2
  have h : negLaplacian c ψ
      = fourierUnitary.symm (multiplicationPMap hm ⟨_, hψ⟩) :=
    (multiplicationPVM hm).integralPMap_unitaryConj fourierUnitary.symm
      Complex.measurable_ofReal ψ
  rw [h, LinearIsometryEquiv.apply_symm_apply]
  exact multiplicationPMap_ae hm ⟨_, hψ⟩

/-- The Fourier transform of `-c Δ f` for a Schwartz function `f`. -/
theorem fourier_smul_laplacian (c : ℝ) (f : 𝓢(E, ℂ)) (k : E) :
    𝓕 ((-c : ℂ) • Δ f) k = (laplacianSymbol c k : ℂ) * 𝓕 f k := by
  have htg : (fun x : E => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  have h : 𝓕 (Δ f) = -(2 * π) ^ 2 • smulLeftCLM ℂ (fun x : E => ‖x‖ ^ 2) (𝓕 f) := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, ← Complex.coe_smul,
      FourierTransform.fourier_smul, Complex.coe_smul, fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq]
  rw [FourierTransform.fourier_smul, h, smul_apply, smul_apply, smulLeftCLM_apply_apply htg,
    laplacianSymbol, smul_eq_mul, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- **On Schwartz functions** the operator is `-c Δ`. -/
theorem negLaplacian_toLp (c : ℝ) (f : 𝓢(E, ℂ)) :
    ∃ h : f.toLp 2 volume ∈ (negLaplacian (E := E) c).domain,
      negLaplacian c ⟨f.toLp 2 volume, h⟩ = ((-c : ℂ) • Δ f).toLp 2 volume := by
  have hae : (fun k => (laplacianSymbol c k : ℂ) * fourierUnitary (f.toLp 2 volume) k)
      =ᵐ[volume] ⇑(fourierUnitary (((-c : ℂ) • Δ f).toLp 2 volume)) := by
    have h1 : fourierUnitary (f.toLp 2 volume) = (𝓕 f).toLp 2 volume :=
      SchwartzMap.toLp_fourier_eq f
    have h1' : fourierUnitary (((-c : ℂ) • Δ f).toLp 2 volume)
        = (𝓕 ((-c : ℂ) • Δ f)).toLp 2 volume := SchwartzMap.toLp_fourier_eq _
    rw [h1, h1']
    filter_upwards [(𝓕 f).coeFn_toLp two_ne_zero volume,
      (𝓕 ((-c : ℂ) • Δ f)).coeFn_toLp two_ne_zero volume] with k h2 h3
    rw [h2, h3, fourier_smul_laplacian]
  have hmem : f.toLp 2 volume ∈ (negLaplacian (E := E) c).domain :=
    (mem_domain_negLaplacian_iff c _).mpr ((Lp.memLp _).ae_eq hae.symm)
  refine ⟨hmem, fourierUnitary.injective (Lp.ext ?_)⟩
  exact (fourier_negLaplacian_ae c ⟨_, hmem⟩).trans hae

/-- `0 ≤ ⟪ψ, -c Δ ψ⟫` for `c ≥ 0`, as an integral in Fourier space. -/
theorem inner_negLaplacian_eq_integral (c : ℝ) (ψ : (negLaplacian (E := E) c).domain) :
    ⟪(ψ : L²(E)), negLaplacian c ψ⟫_ℂ
      = ((∫ k, laplacianSymbol c k * ‖fourierUnitary (ψ : L²(E)) k‖ ^ 2 : ℝ) : ℂ) := by
  rw [← fourierUnitary.inner_map_map, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [fourier_negLaplacian_ae c ψ] with k hk
  rw [hk, RCLike.inner_apply, mul_assoc, Complex.mul_conj']
  push_cast
  rfl

theorem re_inner_negLaplacian_nonneg {c : ℝ} (hc : 0 ≤ c)
    (ψ : (negLaplacian (E := E) c).domain) :
    0 ≤ (⟪(ψ : L²(E)), negLaplacian c ψ⟫_ℂ).re := by
  rw [inner_negLaplacian_eq_integral, Complex.ofReal_re]
  exact integral_nonneg fun k => mul_nonneg (mul_nonneg hc (sq_nonneg _)) (sq_nonneg _)

/-- For `c > 0`, `⟪ψ, -c Δ ψ⟫ ≤ 0` only for `ψ = 0`. -/
theorem eq_zero_of_re_inner_negLaplacian_nonpos [Nontrivial E] {c : ℝ} (hc : 0 < c)
    (ψ : (negLaplacian (E := E) c).domain)
    (h : (⟪(ψ : L²(E)), negLaplacian c ψ⟫_ℂ).re ≤ 0) : (ψ : L²(E)) = 0 := by
  rw [inner_negLaplacian_eq_integral, Complex.ofReal_re] at h
  have hnn : 0 ≤ fun k => laplacianSymbol c k * ‖fourierUnitary (ψ : L²(E)) k‖ ^ 2 :=
    fun k => mul_nonneg (mul_nonneg hc.le (sq_nonneg _)) (sq_nonneg _)
  have hint : Integrable fun k =>
      laplacianSymbol c k * ‖fourierUnitary (ψ : L²(E)) k‖ ^ 2 := by
    have h1 := (L2.integrable_inner (𝕜 := ℂ) (fourierUnitary (ψ : L²(E)))
      (fourierUnitary (negLaplacian c ψ))).re
    refine h1.congr ?_
    filter_upwards [fourier_negLaplacian_ae c ψ] with k hk
    rw [hk, RCLike.inner_apply, mul_assoc, Complex.mul_conj', RCLike.re_to_complex,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h0 := (integral_eq_zero_iff_of_nonneg hnn hint).mp
    (le_antisymm h (integral_nonneg hnn))
  have h1 : fourierUnitary (ψ : L²(E)) = 0 := by
    refine (Lp.eq_zero_iff_ae_eq_zero).mpr ?_
    filter_upwards [h0, volume.ae_ne (0 : E)] with k hk hk0
    have hpos : 0 < laplacianSymbol c k := by
      have := norm_pos_iff.mpr hk0
      unfold laplacianSymbol
      positivity
    simpa [hpos.ne'] using hk
  exact (map_eq_zero_iff _ fourierUnitary.injective).mp h1

/-- The range of `-c Δ + 1` on Schwartz functions is dense. -/
private theorem mem_closure_range_add_one {c : ℝ} (hc : 0 ≤ c) (y : L²(E)) :
    y ∈ closure (Set.range fun f : 𝓢(E, ℂ) =>
      ((-c : ℂ) • Δ f).toLp 2 volume + f.toLp 2 volume) := by
  let T : 𝓢(E, ℂ) →ₗ[ℂ] L²(E) :=
    (toLpCLM ℂ ℂ 2 volume).toLinearMap ∘ₗ
      ((-c : ℂ) • (LineDeriv.laplacianCLM ℂ E 𝓢(E, ℂ)).toLinearMap + LinearMap.id)
  have hT : ∀ f, T f = ((-c : ℂ) • Δ f).toLp 2 volume + f.toLp 2 volume := fun f => by
    change toLpCLM ℂ ℂ 2 volume ((-c : ℂ) • LineDeriv.laplacianCLM ℂ E 𝓢(E, ℂ) f + f) = _
    rw [map_add, SchwartzMap.laplacianCLM_eq]
    rfl
  have hdense : (LinearMap.range T).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro χ hχ
    set χ' := fourierUnitary χ with hχ'
    set w : E → ℂ := fun k => (laplacianSymbol c k + 1) • χ' k
    have hwi : LocallyIntegrable w := by
      have h1 : LocallyIntegrable χ' := (Lp.memLp χ').locallyIntegrable one_le_two
      rw [← locallyIntegrableOn_univ] at h1 ⊢
      exact h1.continuousOn_smul isOpen_univ.isLocallyClosed
        ((continuous_laplacianSymbol c).add continuous_const).continuousOn
    have hw : ∀ᵐ k, w k = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hwi fun φ hφ hφs => ?_
      have hsupp : HasCompactSupport fun x => (φ x : ℂ) := hφs.comp_left Complex.ofReal_zero
      set h : 𝓢(E, ℂ) := hsupp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
      set f : 𝓢(E, ℂ) := 𝓕⁻ h
      have hf : 𝓕 f = h := FourierTransform.fourier_fourierInv_eq h
      have h0 : ⟪T f, χ⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self T f) hχ
      rw [← fourierUnitary.inner_map_map, ← hχ', L2.inner_def] at h0
      rw [← h0]
      refine integral_congr_ae ?_
      have h1 : fourierUnitary (T f)
          = (𝓕 ((-c : ℂ) • Δ f)).toLp 2 volume + (𝓕 f).toLp 2 volume := by
        rw [hT, map_add]
        exact congrArg₂ (· + ·) (SchwartzMap.toLp_fourier_eq _) (SchwartzMap.toLp_fourier_eq _)
      rw [h1]
      filter_upwards [Lp.coeFn_add ((𝓕 ((-c : ℂ) • Δ f)).toLp 2 volume) ((𝓕 f).toLp 2 volume),
        (𝓕 ((-c : ℂ) • Δ f)).coeFn_toLp two_ne_zero volume, (𝓕 f).coeFn_toLp two_ne_zero volume]
        with k h2 h3 h4
      have hfk : 𝓕 f k = (φ k : ℂ) := by rw [hf]; rfl
      rw [h2, Pi.add_apply, h3, h4, fourier_smul_laplacian, hfk, RCLike.inner_apply]
      simp only [w, map_add, map_mul, Complex.conj_ofReal, Complex.real_smul]
      push_cast
      ring
    have h2 : χ' = 0 := by
      refine (Lp.eq_zero_iff_ae_eq_zero).mpr ?_
      filter_upwards [hw] with k hk
      have hpos : 0 < laplacianSymbol c k + 1 :=
        add_pos_of_nonneg_of_pos (mul_nonneg hc (sq_nonneg _)) one_pos
      exact (smul_eq_zero.mp hk).resolve_left hpos.ne'
    exact (map_eq_zero_iff _ fourierUnitary.injective).mp h2
  have h : y ∈ (LinearMap.range T).topologicalClosure := hdense ▸ Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at h
  rwa [show (T : 𝓢(E, ℂ) → L²(E))
    = fun f => ((-c : ℂ) • Δ f).toLp 2 volume + f.toLp 2 volume from funext hT] at h

/-- **The Schwartz functions are a core of `-c Δ`**, `c ≥ 0`: every `ψ` of the domain is the limit
of Schwartz functions `f n` such that `-c Δ (f n)` converges to `-c Δ ψ`. -/
theorem exists_schwartz_tendsto_negLaplacian {c : ℝ} (hc : 0 ≤ c)
    (ψ : (negLaplacian (E := E) c).domain) :
    ∃ f : ℕ → 𝓢(E, ℂ), Tendsto (fun n => (f n).toLp 2 volume) atTop (𝓝 (ψ : L²(E)))
      ∧ Tendsto (fun n => ((-c : ℂ) • Δ (f n)).toLp 2 volume) atTop (𝓝 (negLaplacian c ψ)) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
    (mem_closure_range_add_one hc (negLaplacian c ψ + (ψ : L²(E))))
  choose f hf using hu
  refine ⟨f, ?_⟩
  have key : ∀ φ : (negLaplacian (E := E) c).domain,
      ‖(φ : L²(E))‖ ≤ ‖negLaplacian c φ + (φ : L²(E))‖ ∧
        ‖negLaplacian c φ‖ ≤ ‖negLaplacian c φ + (φ : L²(E))‖ := by
    intro φ
    have h0 : 0 ≤ (⟪negLaplacian c φ, (φ : L²(E))⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
      exact re_inner_negLaplacian_nonneg hc φ
    have h := @norm_add_sq ℂ _ _ _ _ (negLaplacian c φ) (φ : L²(E))
    rw [RCLike.re_to_complex] at h
    constructor <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;> rw [h] <;>
      nlinarith [sq_nonneg ‖negLaplacian c φ‖, sq_nonneg ‖(φ : L²(E))‖]
  have hsm := fun n => negLaplacian_toLp (E := E) c (f n)
  choose hmem hval using hsm
  set d : ℕ → (negLaplacian (E := E) c).domain := fun n => ⟨_, hmem n⟩ - ψ with hd
  have hdv : ∀ n, negLaplacian c (d n)
      = ((-c : ℂ) • Δ (f n)).toLp 2 volume - negLaplacian c ψ := fun n =>
    (LinearPMap.map_sub _ _ _).trans (congrArg₂ (· - ·) (hval n) rfl)
  have hdc : ∀ n, (d n : L²(E)) = (f n).toLp 2 volume - (ψ : L²(E)) := fun _ => rfl
  have hsum : ∀ n, negLaplacian c (d n) + (d n : L²(E))
      = u n - (negLaplacian c ψ + (ψ : L²(E))) := fun n => by
    rw [hdv, hdc, ← hf n]
    exact sub_add_sub_comm _ _ _ _
  have h0 : Tendsto (fun n => ‖negLaplacian c (d n) + (d n : L²(E))‖) atTop (𝓝 0) := by
    simp only [hsum]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hlim
  constructor
  · exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (key (d n)).1) h0)
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0)
    exact (congrArg norm (hdv n)).symm.trans_le (key (d n)).2

/-- **The weak form**: if `⟪-c Δ f, ψ⟫ = ⟪f, η⟫` for all Schwartz functions `f`, then `ψ` is in the
domain and `-c Δ ψ = η`. -/
theorem mem_domain_negLaplacian_of_forall_inner {c : ℝ} (hc : 0 ≤ c)
    {ψ η : L²(E)}
    (h : ∀ f : 𝓢(E, ℂ), ⟪((-c : ℂ) • Δ f).toLp 2 volume, ψ⟫_ℂ = ⟪f.toLp 2 volume, η⟫_ℂ) :
    ∃ hψ : ψ ∈ (negLaplacian (E := E) c).domain, negLaplacian c ⟨ψ, hψ⟩ = η := by
  have hA := isSelfAdjoint_negLaplacian (E := E) c
  have key : ∀ φ : (negLaplacian (E := E) c).domain,
      ⟪η, (φ : L²(E))⟫_ℂ = ⟪ψ, negLaplacian c φ⟫_ℂ := by
    intro φ
    obtain ⟨f, h1, h2⟩ := exists_schwartz_tendsto_negLaplacian hc φ
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := η)).inner h1) ?_
    refine ((tendsto_const_nhds (x := ψ)).inner h2).congr fun n => ?_
    rw [← inner_conj_symm, h, inner_conj_symm]
  have hmem : ψ ∈ (negLaplacian (E := E) c).adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists ψ ⟨η, key⟩
  have hval : (negLaplacian (E := E) c).adjoint ⟨ψ, hmem⟩ = η :=
    LinearPMap.adjoint_apply_eq hA.dense_domain ⟨ψ, hmem⟩ key
  have e := LinearPMap.isSelfAdjoint_def.mp hA
  have gen : ∀ T : L²(E) →ₗ.[ℂ] L²(E),
      (negLaplacian (E := E) c).adjoint = T → ∃ hψ : ψ ∈ T.domain, T ⟨ψ, hψ⟩ = η := by
    rintro T rfl
    exact ⟨hmem, hval⟩
  exact gen _ e

end PhysicsMath.Mathematics
