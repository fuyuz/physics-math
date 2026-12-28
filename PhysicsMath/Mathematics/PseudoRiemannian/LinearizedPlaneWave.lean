module

public import PhysicsMath.Mathematics.PseudoRiemannian.LinearizedGauge

/-!
# Linearized curvature of a plane wave

For `h_ab(x) = f(k_c x^c) A_ab` the second derivatives are `f'' k_a k_b A`. This file is about the
algebra of the linearized curvature of `H a b = k_a k_b A`, for a covector `k` and an amplitude `A`,
in any dimension and signature. Pure algebra; no physical assumption is used.

## Main definitions
- `waveTensor k A`: `H a b = k_a k_b A`
- `gaugeAmplitude k ξ`: `k_a ξ_b + ξ_a k_b`

## Main results
- `linRiemannLower_waveTensor_eq_zero_iff`: the curvature vanishes exactly if `A` is pure gauge
- `linEinstein_waveTensor_null`: for `k` null, `G = 0 ↔ Ā_ab k^b = 0` (in dimensions other
  than `2`)
- `linEinstein_waveTensor_nonnull`: for `k` not null, `G = 0 ↔ A` is pure gauge (in dimensions
  other than `2`)

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §107
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.Mathematics.PseudoRiemannian

variable {n : ℕ} {η A : Matrix (Fin n) (Fin n) ℝ} {k : Fin n → ℝ}

/-- The second derivatives `k_a k_b A` of a plane wave, up to the factor `f''`. -/
def waveTensor (k : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ :=
  fun a b => (k a * k b) • A

/-- The amplitude `k_a ξ_b + ξ_a k_b` of a gauge transformation. -/
def gaugeAmplitude (k ξ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec k ξ + Matrix.vecMulVec ξ k

theorem gaugeAmplitude_apply (k ξ : Fin n → ℝ) (a b : Fin n) :
    gaugeAmplitude k ξ a b = k a * ξ b + ξ a * k b := rfl

theorem gaugeAmplitude_isSymm (k ξ : Fin n → ℝ) : (gaugeAmplitude k ξ).IsSymm :=
  Matrix.IsSymm.ext fun a b => by
    rw [gaugeAmplitude_apply, gaugeAmplitude_apply]
    ring

/-- The linearized tensors are linear in the second derivatives. -/
theorem linRiemannLower_smul (s : ℝ) (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (a b c d : Fin n) :
    linRiemannLower (fun i j => s • H i j) a b c d = s * linRiemannLower H a b c d := by
  simp only [linRiemannLower, Matrix.smul_apply, smul_eq_mul]
  ring

theorem linRiemann_smul (s : ℝ) (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) (c d : Fin n) :
    linRiemann η (fun i j => s • H i j) c d = s • linRiemann η H c d := by
  have h : (Matrix.of fun a b => linRiemannLower (fun i j => s • H i j) a b c d)
      = s • Matrix.of fun a b => linRiemannLower H a b c d := by
    ext a b
    simp [linRiemannLower_smul]
  rw [linRiemann, linRiemann, h, Matrix.mul_smul]

theorem linRicci_smul (s : ℝ) (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) :
    linRicci η (fun i j => s • H i j) = s • linRicci η H := by
  ext b d
  simp only [linRicci, linRiemann_smul, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]

theorem linEinstein_smul (s : ℝ) (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) :
    linEinstein η (fun i j => s • H i j) = s • linEinstein η H := by
  have h : linScalar η (fun i j => s • H i j) = s * linScalar η H := by
    rw [linScalar, linScalar, linRicci_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [linEinstein, linEinstein, linRicci_smul, h]
  module

/-- **A plane wave has no curvature exactly if its amplitude is pure gauge**, for `k ≠ 0`. -/
theorem linRiemannLower_waveTensor_eq_zero_iff (hk : k ≠ 0) (hA : A.IsSymm) :
    (∀ a b c d, linRiemannLower (waveTensor k A) a b c d = 0)
      ↔ ∃ ξ, A = gaugeAmplitude k ξ := by
  have hA' : ∀ a b, A b a = A a b := fun a b => hA.apply a b
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hk
    -- a vector with `k·u = 1`
    set u : Fin n → ℝ := Pi.single m (k m)⁻¹ with hu
    have hku : k ⬝ᵥ u = 1 := by
      rw [hu, dotProduct_single, mul_inv_cancel₀ hm]
    set v := A *ᵥ u with hv
    set q := u ⬝ᵥ v with hq
    refine ⟨v - (q / 2) • k, ?_⟩
    ext a d
    have hsum : ∑ b, ∑ c, u b * u c * (2 * linRiemannLower (waveTensor k A) a b c d) = 0 :=
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
        rw [h, mul_zero, mul_zero]
    have hexp : ∑ b, ∑ c, u b * u c * (2 * linRiemannLower (waveTensor k A) a b c d)
        = (k ⬝ᵥ u) * (k ⬝ᵥ u) * A a d + k a * k d * q
          - k a * (k ⬝ᵥ u) * (∑ b, u b * A b d) - k d * (k ⬝ᵥ u) * (∑ c, u c * A a c) := by
      have h1 : ∀ b c, u b * u c * (2 * linRiemannLower (waveTensor k A) a b c d)
          = (k b * u b) * (k c * u c) * A a d + k a * k d * (u b * (A b c * u c))
            - k a * (k c * u c) * (u b * A b d) - k d * (k b * u b) * (u c * A a c) := by
        intro b c
        simp only [linRiemannLower, waveTensor, Matrix.smul_apply, smul_eq_mul]
        ring
      simp only [h1, hq, hv, dotProduct, Matrix.mulVec, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · congr 1
        congr 1
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
    have hv1 : ∑ b, u b * A b d = v d := by
      simp only [hv, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun b _ => by rw [hA' d b, mul_comm]
    have hv2 : ∑ c, u c * A a c = v a := by
      simp only [hv, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hsum, hku, hv1, hv2] at hexp
    simp only [gaugeAmplitude_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -hexp
  · rintro ⟨ξ, rfl⟩ a b c d
    simp only [linRiemannLower, waveTensor, Matrix.smul_apply, smul_eq_mul, gaugeAmplitude_apply]
    ring

variable (hη : η.IsSymm) (hdet : η.det ≠ 0) (hA : A.IsSymm)
include hη hdet hA

omit hη hdet in
private theorem waveTensor_symm :
    (∀ a b, waveTensor k A a b = waveTensor k A b a) ∧ ∀ a b, (waveTensor k A a b).IsSymm :=
  ⟨fun a b => by rw [waveTensor, waveTensor, mul_comm], fun _ _ => hA.smul _⟩

omit hη hdet hA in
private theorem traceReverse_smul (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    traceReverse η (s • B) = s • traceReverse η B := by
  rw [traceReverse, traceReverse, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  module

omit hA hdet in
private theorem traceReverse_isSymm (hA : A.IsSymm) : (traceReverse η A).IsSymm :=
  hA.sub (hη.smul _)

omit hdet in
/-- `∂_a V_b = k_a (Ā k^)_b` for a plane wave. -/
private theorem derivDivergence_waveTensor :
    derivDivergence η (waveTensor k A)
      = Matrix.vecMulVec k (traceReverse η A *ᵥ (η⁻¹ *ᵥ k)) := by
  ext a b
  have hs : ∀ c, traceReverse η A b c = traceReverse η A c b :=
    fun c => (traceReverse_isSymm hη hA).apply c b
  simp only [derivDivergence, waveTensor, Matrix.of_apply, traceReverse_smul, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [hs c]; ring

omit hη hdet hA in
private theorem waveOfSecondDeriv_waveTensor :
    waveOfSecondDeriv η (waveTensor k A) = (k ⬝ᵥ (η⁻¹ *ᵥ k)) • A := by
  simp only [waveOfSecondDeriv, waveTensor, smul_smul, ← Finset.sum_smul]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- The linearized Ricci tensor of a plane wave: with `w = Ā k^`,
`R_ab = ½ (k_a w_b + w_a k_b - (k·k^) A_ab)`. -/
theorem linRicci_waveTensor :
    linRicci η (waveTensor k A)
      = (1 / 2 : ℝ) • (gaugeAmplitude k (traceReverse η A *ᵥ (η⁻¹ *ᵥ k))
        - (k ⬝ᵥ (η⁻¹ *ᵥ k)) • A) := by
  obtain ⟨h1, h2⟩ := waveTensor_symm (k := k) hA
  rw [linRicci_eq_divergence hη hdet h1 h2, derivDivergence_waveTensor hη hA,
    waveOfSecondDeriv_waveTensor, Matrix.transpose_vecMulVec, gaugeAmplitude]

/-- **For a null wave vector** the plane wave solves the linearized vacuum equation exactly if
`Ā_ab k^b = 0`. -/
theorem linEinstein_waveTensor_null (hn : n ≠ 2) (hk : k ≠ 0) (hnull : k ⬝ᵥ (η⁻¹ *ᵥ k) = 0) :
    linEinstein η (waveTensor k A) = 0 ↔ traceReverse η A *ᵥ (η⁻¹ *ᵥ k) = 0 := by
  rw [linEinstein_eq_zero_iff_linRicci_eq_zero hdet hn, linRicci_waveTensor hη hdet hA, hnull,
    zero_smul, sub_zero, smul_eq_zero]
  set w := traceReverse η A *ᵥ (η⁻¹ *ᵥ k)
  constructor
  · rintro (h | h)
    · norm_num at h
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hk
    have hm' : w m = 0 := by
      have h1 := congrFun (congrFun h m) m
      rw [gaugeAmplitude_apply, Matrix.zero_apply] at h1
      have h2 : k m * w m = 0 := by linear_combination (1 / 2 : ℝ) * h1
      exact (mul_eq_zero.1 h2).resolve_left hm
    funext b
    have h1 := congrFun (congrFun h m) b
    rw [gaugeAmplitude_apply, hm', zero_mul, add_zero, Matrix.zero_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_left hm
  · intro h
    refine Or.inr (Matrix.ext fun a b => ?_)
    rw [gaugeAmplitude_apply, h]
    simp

/-- **For a wave vector that is not null** only pure gauge amplitudes solve the linearized vacuum
equation. -/
theorem linEinstein_waveTensor_nonnull (hn : n ≠ 2) (hnull : k ⬝ᵥ (η⁻¹ *ᵥ k) ≠ 0) :
    linEinstein η (waveTensor k A) = 0 ↔ ∃ ξ, A = gaugeAmplitude k ξ := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hnull
  rw [linEinstein_eq_zero_iff_linRicci_eq_zero hdet hn]
  constructor
  · intro h
    rw [linRicci_waveTensor hη hdet hA, smul_eq_zero] at h
    set w := traceReverse η A *ᵥ (η⁻¹ *ᵥ k)
    set q := k ⬝ᵥ (η⁻¹ *ᵥ k)
    have h' : gaugeAmplitude k w = q • A :=
      sub_eq_zero.1 (h.resolve_left (by norm_num))
    refine ⟨q⁻¹ • w, ?_⟩
    have h2 : gaugeAmplitude k (q⁻¹ • w) = q⁻¹ • gaugeAmplitude k w := by
      rw [gaugeAmplitude, gaugeAmplitude, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec,
        smul_add]
    rw [h2, h', inv_smul_smul₀ hnull]
  · intro h
    have h0 := (linRiemannLower_waveTensor_eq_zero_iff hk hA).2 h
    have h1 : (Matrix.of fun a b : Fin n => (0 : ℝ)) = 0 := by
      ext a b
      simp
    ext b d
    simp [linRicci, linRiemann, h0, h1]

end PhysicsMath.Mathematics.PseudoRiemannian
