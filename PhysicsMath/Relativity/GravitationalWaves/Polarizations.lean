module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhysicsMath.Relativity.GravitationalWaves.PlaneWaves

/-!
# The two polarizations of a gravitational wave

For a null wave covector `k ≠ 0` the amplitudes `A_μν` that solve the linearized vacuum equation
(`planeWave_isLinearizedVacuum_iff_null`), modulo the pure gauge amplitudes
`k_μ ξ_ν + ξ_μ k_ν`, form a space of dimension `2`. Each class has exactly one representative in
**transverse traceless gauge** relative to the time axis: `A_0ν = 0`, `η^μν A_μν = 0`,
`A_μν k^ν = 0`. For a wave along the third axis these are `h₊ e₊ + h_× e_×`, and a rotation by `ψ`
about that axis turns `(h₊, h_×)` by `2ψ`: the waves have spin `2`.

## Physical assumptions
None beyond those of `PlaneWaves.lean`: this file is about the amplitudes that are admissible there.

## Main definitions
- `admissibleAmplitudes k`, `pureGaugeAmplitudes k`, `IsTransverseTraceless k A`
- `plusPolarization`, `crossPolarization`, `rotationZ ψ`

## Main results
- `finrank_amplitudes_mod_gauge`: **exactly two polarizations**
- `existsUnique_transverseTraceless`
- `isTransverseTraceless_third_axis_iff`
- `rotationZ_polarization`: **spin 2**

## Not covered
The helicity as a representation of the little group, and quantization (gravitons).

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §107
-/

@[expose] public section

open scoped Matrix
open PhysicsMath.Mathematics.PseudoRiemannian PhysicsMath.SpaceTime.Minkowski Module

namespace PhysicsMath.Relativity.GravitationalWaves

variable {A : Matrix (Fin 4) (Fin 4) ℝ} {k : Fin 4 → ℝ}

/-- The symmetric amplitudes with `k^μ Ā_μν = 0`: those of the plane waves with the null wave
covector `k` that solve the linearized vacuum equation. -/
def admissibleAmplitudes (k : Fin 4 → ℝ) : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := {A | A.IsSymm ∧ traceReverse minkowskiMatrix A *ᵥ (minkowskiMatrix *ᵥ k) = 0}
  zero_mem' := ⟨Matrix.isSymm_zero, by simp [traceReverse]⟩
  add_mem' {A B} hA hB := by
    refine ⟨hA.1.add hB.1, ?_⟩
    have h : traceReverse minkowskiMatrix (A + B)
        = traceReverse minkowskiMatrix A + traceReverse minkowskiMatrix B := by
      simp only [traceReverse, Matrix.mul_add, Matrix.trace_add]
      module
    rw [h, Matrix.add_mulVec, hA.2, hB.2, add_zero]
  smul_mem' c A hA := by
    refine ⟨hA.1.smul c, ?_⟩
    have h : traceReverse minkowskiMatrix (c • A) = c • traceReverse minkowskiMatrix A := by
      rw [traceReverse, traceReverse, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      module
    rw [h, Matrix.smul_mulVec, hA.2, smul_zero]

/-- The map `ξ ↦ k ⊗ ξ + ξ ⊗ k`. -/
def gaugeMap (k : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun ξ := gaugeAmplitude k ξ
  map_add' ξ ζ := by
    rw [gaugeAmplitude, gaugeAmplitude, gaugeAmplitude, Matrix.vecMulVec_add,
      Matrix.add_vecMulVec]
    abel
  map_smul' c ξ := by
    rw [gaugeAmplitude, gaugeAmplitude, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec,
      RingHom.id_apply, smul_add]

theorem gaugeMap_apply (k ξ : Fin 4 → ℝ) : gaugeMap k ξ = gaugeAmplitude k ξ := rfl

/-- The pure gauge amplitudes. -/
def pureGaugeAmplitudes (k : Fin 4 → ℝ) : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) :=
  LinearMap.range (gaugeMap k)

theorem mem_pureGaugeAmplitudes : A ∈ pureGaugeAmplitudes k ↔ ∃ ξ, gaugeAmplitude k ξ = A :=
  Iff.rfl

/-- The components of `k^μ = η^μν k_ν`. -/
private theorem raise_apply (k : Fin 4 → ℝ) (a : Fin 4) :
    (minkowskiMatrix *ᵥ k) a = metricSign a * k a :=
  Matrix.mulVec_diagonal _ _ _

private theorem raise_ne_zero (hk : k ≠ 0) : minkowskiMatrix *ᵥ k ≠ 0 := fun h => by
  apply hk
  have h1 := congrArg (minkowskiMatrix *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec, minkowskiMatrix_mul_self] using h1

/-- Pure gauge amplitudes are admissible, for a null wave covector. -/
theorem pureGauge_le_admissible (hnull : k ⬝ᵥ (minkowskiMatrix *ᵥ k) = 0) :
    pureGaugeAmplitudes k ≤ admissibleAmplitudes k := by
  rintro _ ⟨ξ, rfl⟩
  refine ⟨gaugeAmplitude_isSymm k ξ, ?_⟩
  set q := minkowskiMatrix *ᵥ k with hq
  have htr : (minkowskiMatrix * gaugeAmplitude k ξ).trace = 2 * (ξ ⬝ᵥ q) := by
    have h : (minkowskiMatrix *ᵥ k) ⬝ᵥ ξ = (minkowskiMatrix *ᵥ ξ) ⬝ᵥ k := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        minkowskiMatrix_isSymm.eq]
    rw [gaugeAmplitude, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec,
      Matrix.trace_add, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec, ← h, ← hq,
      dotProduct_comm q]
    ring
  have hA : gaugeAmplitude k ξ *ᵥ q = (ξ ⬝ᵥ q) • k := by
    funext a
    have h : ∀ b, gaugeAmplitude k ξ a b * q b = k a * (ξ b * q b) + ξ a * (k b * q b) :=
      fun b => by
        rw [gaugeAmplitude_apply]
        ring
    have h0 : ∑ b, k b * q b = 0 := by simpa only [dotProduct] using hnull
    simp only [Matrix.mulVec, dotProduct, h, Finset.sum_add_distrib, ← Finset.mul_sum, h0,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hηq : minkowskiMatrix *ᵥ q = k := by
    rw [hq, Matrix.mulVec_mulVec, minkowskiMatrix_mul_self, Matrix.one_mulVec]
  rw [gaugeMap_apply, traceReverse, minkowskiMatrix_inv, htr, Matrix.sub_mulVec,
    Matrix.smul_mulVec, hA, hηq, mul_div_cancel_left₀ _ two_ne_zero, sub_self]

private theorem gaugeMap_injective (hk : k ≠ 0) : Function.Injective (gaugeMap k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ξ h
  rw [gaugeMap_apply] at h
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hk
  have h1 : ∀ b, k m * ξ b + ξ m * k b = 0 := fun b => by
    have := congrFun (congrFun h m) b
    rwa [gaugeAmplitude_apply] at this
  have h2 : ξ m = 0 := by
    have h3 : k m * ξ m = 0 := by linear_combination (1 / 2 : ℝ) * h1 m
    exact (mul_eq_zero.1 h3).resolve_left hm
  funext b
  have h3 := h1 b
  rw [h2, zero_mul, add_zero] at h3
  exact (mul_eq_zero.1 h3).resolve_left hm

/-! ### Counting -/

/-- The symmetric `4 × 4` matrices. -/
private def symmetricMatrices : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := {A | A.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

private def symmetricCoordinates : (Fin 10 → ℝ) ≃ₗ[ℝ] symmetricMatrices where
  toFun v := ⟨!![v 0, v 1, v 2, v 3; v 1, v 4, v 5, v 6; v 2, v 5, v 7, v 8;
      v 3, v 6, v 8, v 9], by
    refine Matrix.IsSymm.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp⟩
  invFun A := ![A.1 0 0, A.1 0 1, A.1 0 2, A.1 0 3, A.1 1 1, A.1 1 2, A.1 1 3, A.1 2 2,
    A.1 2 3, A.1 3 3]
  map_add' v w := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp
  map_smul' c v := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp
  left_inv v := by
    funext i
    fin_cases i <;> simp
  right_inv A := by
    have h : ∀ i j, A.1 j i = A.1 i j := fun i j => Matrix.IsSymm.apply A.2 i j
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]

private theorem finrank_symmetricMatrices : finrank ℝ symmetricMatrices = 10 := by
  rw [← symmetricCoordinates.finrank_eq, finrank_fin_fun]

/-- The map `A ↦ Ā_μν k^ν` on symmetric amplitudes. -/
private noncomputable def constraintMap (k : Fin 4 → ℝ) :
    symmetricMatrices →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun A := traceReverse minkowskiMatrix A.1 *ᵥ (minkowskiMatrix *ᵥ k)
  map_add' A B := by
    have h : traceReverse minkowskiMatrix (A.1 + B.1)
        = traceReverse minkowskiMatrix A.1 + traceReverse minkowskiMatrix B.1 := by
      simp only [traceReverse, Matrix.mul_add, Matrix.trace_add]
      module
    rw [Submodule.coe_add, h, Matrix.add_mulVec]
  map_smul' c A := by
    have h : traceReverse minkowskiMatrix (c • A.1) = c • traceReverse minkowskiMatrix A.1 := by
      rw [traceReverse, traceReverse, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      module
    rw [Submodule.coe_smul, h, Matrix.smul_mulVec, RingHom.id_apply]

private theorem constraintMap_apply (k : Fin 4 → ℝ) (A : symmetricMatrices) :
    constraintMap k A = traceReverse minkowskiMatrix A.1 *ᵥ (minkowskiMatrix *ᵥ k) := rfl

/-- The constraints `Ā_μν k^ν = 0` are independent. -/
private theorem constraintMap_surjective (hk : k ≠ 0) :
    Function.Surjective (constraintMap k) := fun w => by
  set q := minkowskiMatrix *ᵥ k with hq
  obtain ⟨m, hm⟩ := Function.ne_iff.1 (raise_ne_zero hk)
  set κ : Fin 4 → ℝ := Pi.single m (q m)⁻¹ with hκ
  have hκq : κ ⬝ᵥ q = 1 := by rw [hκ, single_dotProduct, inv_mul_cancel₀ hm]
  set B : Matrix (Fin 4) (Fin 4) ℝ := gaugeAmplitude κ w - (w ⬝ᵥ q) • Matrix.vecMulVec κ κ
    with hB
  have hBs : B.IsSymm := (gaugeAmplitude_isSymm κ w).sub
    (Matrix.IsSymm.smul (Matrix.transpose_vecMulVec κ κ) _)
  have hBq : B *ᵥ q = w := by
    funext a
    have h : ∀ b, B a b * q b
        = κ a * (w b * q b) + w a * (κ b * q b) - (w ⬝ᵥ q) * κ a * (κ b * q b) := fun b => by
      simp only [hB, Matrix.sub_apply, Matrix.smul_apply, gaugeAmplitude_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      ring
    have h1 : ∑ b, w b * q b = w ⬝ᵥ q := by simp only [dotProduct]
    have h2 : ∑ b, κ b * q b = 1 := hκq
    simp only [Matrix.mulVec, dotProduct.eq_def (fun b => B a b), h, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
    ring
  have hA : (traceReverse minkowskiMatrix B).IsSymm :=
    hBs.sub (minkowskiMatrix_isSymm.smul _)
  refine ⟨⟨traceReverse minkowskiMatrix B, hA⟩, ?_⟩
  rw [constraintMap_apply, ← hq, traceReverse_traceReverse minkowskiMatrix_det_ne_zero, hBq]

private theorem finrank_admissible (hk : k ≠ 0) :
    finrank ℝ (admissibleAmplitudes k) = 6 := by
  have h := (constraintMap k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (constraintMap_surjective hk), finrank_top, finrank_fin_fun,
    finrank_symmetricMatrices] at h
  have e : admissibleAmplitudes k
      = (LinearMap.ker (constraintMap k)).map symmetricMatrices.subtype := by
    ext A
    constructor
    · intro hA
      exact ⟨⟨A, hA.1⟩, hA.2, rfl⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨B.2, hB⟩
  rw [e, Submodule.finrank_map_subtype_eq]
  omega

/-- **Exactly two polarizations**: for a null wave covector `k ≠ 0` the admissible amplitudes
modulo gauge form a space of dimension `2`. -/
theorem finrank_amplitudes_mod_gauge (hk : k ≠ 0)
    (hnull : k ⬝ᵥ (minkowskiMatrix *ᵥ k) = 0) :
    finrank ℝ (admissibleAmplitudes k ⧸
      (pureGaugeAmplitudes k).comap (admissibleAmplitudes k).subtype) = 2 := by
  have h := Submodule.finrank_quotient_add_finrank
    ((pureGaugeAmplitudes k).comap (admissibleAmplitudes k).subtype)
  have hg : finrank ℝ ((pureGaugeAmplitudes k).comap (admissibleAmplitudes k).subtype) = 4 := by
    rw [(Submodule.comapSubtypeEquivOfLe (pureGauge_le_admissible hnull)).finrank_eq,
      pureGaugeAmplitudes, LinearMap.finrank_range_of_inj (gaugeMap_injective hk),
      finrank_fin_fun]
  rw [hg, finrank_admissible hk] at h
  omega

/-! ### Transverse traceless gauge -/

/-- The **transverse traceless gauge** relative to the time axis: `A_0ν = 0`, `η^μν A_μν = 0` and
`A_μν k^ν = 0`. -/
structure IsTransverseTraceless (k : Fin 4 → ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  isSymm : A.IsSymm
  time : ∀ ν, A 0 ν = 0
  traceless : (minkowskiMatrix * A).trace = 0
  transverse : A *ᵥ (minkowskiMatrix *ᵥ k) = 0

theorem IsTransverseTraceless.mem_admissible (h : IsTransverseTraceless k A) :
    A ∈ admissibleAmplitudes k := by
  have h0 : traceReverse minkowskiMatrix A = A := by
    rw [traceReverse, minkowskiMatrix_inv, h.traceless, zero_div, zero_smul, sub_zero]
  exact ⟨h.isSymm, h0.symm ▸ h.transverse⟩

/-- A null covector other than `0` has a time component. -/
private theorem time_ne_zero (hk : k ≠ 0) (hnull : k ⬝ᵥ (minkowskiMatrix *ᵥ k) = 0) :
    k 0 ≠ 0 := fun h0 => by
  rw [← minkowskiMatrix_inv, minkowskiSquare_covector, h0] at hnull
  apply hk
  have h : k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 = 0 := by linear_combination -hnull
  have h1 : k 1 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
  have h2 : k 2 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
  have h3 : k 3 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
  funext i
  fin_cases i <;> assumption

/-- **Every admissible amplitude has exactly one representative in transverse traceless gauge.** -/
theorem existsUnique_transverseTraceless (hk : k ≠ 0)
    (hnull : k ⬝ᵥ (minkowskiMatrix *ᵥ k) = 0) (hA : A ∈ admissibleAmplitudes k) :
    ∃! B, IsTransverseTraceless k B ∧ A - B ∈ pureGaugeAmplitudes k := by
  have h0 := time_ne_zero hk hnull
  -- the gauge that removes the time components
  set ξ : Fin 4 → ℝ := fun ν => (A 0 ν - A 0 0 / (2 * k 0) * k ν) / k 0 with hξ
  set B := A - gaugeAmplitude k ξ with hB
  have hBadm : B ∈ admissibleAmplitudes k :=
    (admissibleAmplitudes k).sub_mem hA (pureGauge_le_admissible hnull ⟨ξ, rfl⟩)
  have hBt : ∀ ν, B 0 ν = 0 := fun ν => by
    simp only [hB, Matrix.sub_apply, gaugeAmplitude_apply, hξ]
    field_simp
    ring
  have htr : (minkowskiMatrix * B).trace = 0 := by
    have h := congrFun hBadm.2 0
    have e : minkowskiMatrix *ᵥ (minkowskiMatrix *ᵥ k) = k := by
      rw [Matrix.mulVec_mulVec, minkowskiMatrix_mul_self, Matrix.one_mulVec]
    rw [traceReverse, minkowskiMatrix_inv, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec,
      e, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have h1 : (B *ᵥ (minkowskiMatrix *ᵥ k)) 0 = 0 := by
      simp only [Matrix.mulVec, dotProduct, hBt, zero_mul, Finset.sum_const_zero]
    rw [h1, zero_sub, neg_eq_zero, mul_eq_zero] at h
    exact (div_eq_zero_iff.1 (h.resolve_right h0)).resolve_right two_ne_zero
  have hBTT : IsTransverseTraceless k B := by
    refine ⟨hBadm.1, hBt, htr, ?_⟩
    have h := hBadm.2
    rwa [traceReverse, minkowskiMatrix_inv, htr, zero_div, zero_smul, sub_zero] at h
  refine ⟨B, ⟨hBTT, ⟨ξ, ?_⟩⟩, ?_⟩
  · rw [gaugeMap_apply, hB, sub_sub_cancel]
  · rintro C ⟨hC, ζ, hζ⟩
    rw [gaugeMap_apply] at hζ
    have hdiff : gaugeAmplitude k (ζ - ξ) = B - C := by
      have h : gaugeAmplitude k (ζ - ξ) = gaugeAmplitude k ζ - gaugeAmplitude k ξ :=
        map_sub (gaugeMap k) ζ ξ
      rw [h, hζ, hB]
      abel
    have htime : ∀ ν, k 0 * (ζ - ξ) ν + (ζ - ξ) 0 * k ν = 0 := fun ν => by
      have h := congrFun (congrFun hdiff 0) ν
      rwa [gaugeAmplitude_apply, Matrix.sub_apply, hBt, hC.time, sub_zero] at h
    have h00 : (ζ - ξ) 0 = 0 := by
      have h : k 0 * (ζ - ξ) 0 = 0 := by linear_combination (1 / 2 : ℝ) * htime 0
      exact (mul_eq_zero.1 h).resolve_left h0
    have hz : ζ - ξ = 0 := by
      funext ν
      have h := htime ν
      rw [h00, zero_mul, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left h0
    have h : B - C = 0 := by
      rw [← hdiff, hz]
      exact map_zero (gaugeMap k)
    exact (sub_eq_zero.1 h).symm

/-! ### A wave along the third axis -/

/-- The polarization `e₊`: stretches along the first axis what it compresses along the second. -/
def plusPolarization : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 0]

/-- The polarization `e_×`, which is `e₊` turned by `45°`. -/
def crossPolarization : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 0]

/-- For a wave along the third axis the transverse traceless amplitudes are
`h₊ e₊ + h_× e_×`. -/
theorem isTransverseTraceless_third_axis_iff (hk : k ≠ 0)
    (hnull : k ⬝ᵥ (minkowskiMatrix *ᵥ k) = 0) (h1 : k 1 = 0) (h2 : k 2 = 0) :
    IsTransverseTraceless k A
      ↔ A = A 1 1 • plusPolarization + A 1 2 • crossPolarization := by
  have h0 := time_ne_zero hk hnull
  have h3 : k 3 ≠ 0 := fun h3 => by
    rw [← minkowskiMatrix_inv, minkowskiSquare_covector, h1, h2, h3] at hnull
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hnull))
  have htr : ∀ B : Matrix (Fin 4) (Fin 4) ℝ,
      (minkowskiMatrix * B).trace = B 0 0 - B 1 1 - B 2 2 - B 3 3 := fun B => by
    simp only [Matrix.trace, Matrix.diag, minkowskiMatrix, Matrix.diagonal_mul,
      Fin.sum_univ_four]
    simp [metricSign]
    ring
  have hmv : ∀ (B : Matrix (Fin 4) (Fin 4) ℝ) a,
      (B *ᵥ (minkowskiMatrix *ᵥ k)) a = B a 0 * k 0 - B a 3 * k 3 := fun B a => by
    have e : minkowskiMatrix *ᵥ k = fun b => metricSign b * k b := funext (raise_apply k)
    rw [e]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, metricSign, h1, h2]
    ring
  constructor
  · intro h
    have hs : ∀ a b, A b a = A a b := fun a b => h.isSymm.apply a b
    have h30 : ∀ a, A a 3 = 0 := fun a => by
      have h4 := congrFun h.transverse a
      rw [hmv, hs 0 a, h.time, zero_mul, zero_sub, Pi.zero_apply, neg_eq_zero] at h4
      exact (mul_eq_zero.1 h4).resolve_right h3
    have h22 : A 2 2 = -A 1 1 := by
      have h4 := h.traceless
      rw [htr, h.time, h30 3] at h4
      linear_combination -h4
    have t : ∀ a, A 0 a = 0 := h.time
    have t' : ∀ a, A a 0 = 0 := fun a => by rw [hs 0 a, t]
    have z' : ∀ a, A 3 a = 0 := fun a => by rw [hs a 3, h30]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [plusPolarization, crossPolarization, t, t', h30, z', h22, hs 1 2]
  · intro h
    set a := A 1 1
    set b := A 1 2
    rw [h]
    have hsymm : (a • plusPolarization + b • crossPolarization).IsSymm := by
      refine Matrix.IsSymm.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [plusPolarization, crossPolarization]
    refine ⟨hsymm, fun ν => ?_, ?_, ?_⟩
    · fin_cases ν <;> simp [plusPolarization, crossPolarization]
    · rw [htr]
      simp [plusPolarization, crossPolarization]
    · funext i
      rw [hmv]
      fin_cases i <;> simp [plusPolarization, crossPolarization]

/-! ### Spin 2 -/

/-- The rotation by `ψ` in the plane of the first two space axes. -/
noncomputable def rotationZ (ψ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
    0, Real.cos ψ, -Real.sin ψ, 0;
    0, Real.sin ψ, Real.cos ψ, 0;
    0, 0, 0, 1]

/-- The rotation is a Lorentz transformation. -/
theorem rotationZ_preserves_metric (ψ : ℝ) :
    (rotationZ ψ)ᵀ * minkowskiMatrix * rotationZ ψ = minkowskiMatrix := by
  have h := Real.sin_sq_add_cos_sq ψ
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [rotationZ, minkowskiMatrix, metricSign, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.diagonal] <;> first | ring1 | linear_combination -h

/-- A covector along the third axis, `k₁ = k₂ = 0`, does not change under the rotation, so the
rotated wave runs in the same direction. -/
theorem rotationZ_mulVec_covector (ψ : ℝ) (h1 : k 1 = 0) (h2 : k 2 = 0) :
    (rotationZ ψ)ᵀ *ᵥ k = k := by
  funext a
  fin_cases a <;> simp [rotationZ, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h1, h2]

/-- **Spin 2**: the rotation by `ψ` about the direction of propagation turns the amplitudes
`(h₊, h_×)` by `2ψ`. The rotated wave `R h(R⁻¹ x) Rᵀ` has the amplitude `R A Rᵀ`. -/
theorem rotationZ_polarization (ψ a b : ℝ) :
    rotationZ ψ * (a • plusPolarization + b • crossPolarization) * (rotationZ ψ)ᵀ
      = (Real.cos (2 * ψ) * a - Real.sin (2 * ψ) * b) • plusPolarization
        + (Real.sin (2 * ψ) * a + Real.cos (2 * ψ) * b) • crossPolarization := by
  rw [Real.cos_two_mul', Real.sin_two_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationZ, plusPolarization, crossPolarization, Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring

end PhysicsMath.Relativity.GravitationalWaves
