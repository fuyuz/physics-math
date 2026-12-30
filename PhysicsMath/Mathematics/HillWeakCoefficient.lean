module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `y'' + ε V y = 0` with a weak periodic coefficient

Let `V` be continuous with `∫₀ᵀ V = 0`, and `U` the primitive of `V` with `∫₀ᵀ U = 0`. If `C_ε`
and `S_ε` are the solutions with the initial values `(1, 0)` and `(0, 1)`, then

`(2 - (C_ε(T) + S_ε'(T)))/ε² → T ∫₀ᵀ U²` as `ε → 0`.

The left side is the trace of the map over one period. Pure analysis; no physical assumption is
used.

## Main results
- `tendsto_two_sub_trace_div_sq`
- `exists_primitive_integral_eq_zero`
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

variable {V U y y' f : ℝ → ℝ} {T : ℝ}

/-- A continuous function has a primitive with the integral zero over `[0, T]`. -/
theorem exists_primitive_integral_eq_zero (hV : Continuous V) (hT : T ≠ 0) :
    ∃ U : ℝ → ℝ, (∀ t, HasDerivAt U (V t) t) ∧ ∫ t in (0 : ℝ)..T, U t = 0 := by
  set W := fun t => ∫ s in (0 : ℝ)..t, V s with hW
  have d : ∀ t, HasDerivAt W (V t) t := fun t => (hV.integral_hasStrictDerivAt 0 t).hasDerivAt
  have c : Continuous W := continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  refine ⟨fun t => W t - (∫ s in (0 : ℝ)..T, W s) / T, fun t => (d t).sub_const _, ?_⟩
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel₀ _ hT, sub_self]

/-- Bounds for a function with a bounded second derivative on `[0, T]`. -/
private theorem abs_sub_le_of_second_deriv {F : ℝ} (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (f t) t) (hf : ∀ t ∈ Icc 0 T, |f t| ≤ F) :
    ∀ t ∈ Icc 0 T, |y t - y 0 - y' 0 * t| ≤ F * T ^ 2 ∧ |y' t - y' 0| ≤ F * T := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hF : 0 ≤ F := (abs_nonneg _).trans (hf 0 h0)
  have b1 : ∀ s ∈ Icc 0 T, |y' s - y' 0| ≤ F * T := by
    intro s hs
    have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := y') (f' := f) (C := F) (fun x _ => (hy' x).hasDerivWithinAt) hf h0 hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hs.2 hF)
  refine ⟨?_, b1 t ht⟩
  have d : ∀ x, HasDerivAt (fun x => y x - y' 0 * x) (y' x - y' 0) x := fun x => by
    have h := (hy x).sub ((hasDerivAt_id x).const_mul (y' 0))
    rwa [mul_one] at h
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => y x - y' 0 * x) (f' := fun x => y' x - y' 0) (C := F * T)
    (fun x _ => (d x).hasDerivWithinAt) b1 h0 ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1, mul_zero, sub_zero,
    sub_right_comm] at h
  refine h.trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hF hT)

/-- An a priori bound: the solutions stay bounded for a weak coefficient. -/
private theorem abs_le_of_weak {K ε B : ℝ} (hT : 0 ≤ T) (hK : ∀ t ∈ Icc 0 T, |V t| ≤ K)
    (hsmall : |ε| * K * T ^ 2 ≤ 1 / 2) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (-ε * V t * y t) t)
    (hB : ∀ t ∈ Icc 0 T, |y 0 + y' 0 * t| ≤ B) : ∀ t ∈ Icc 0 T, |y t| ≤ 2 * B := by
  have hc : ContinuousOn (fun t => |y t|) (Icc 0 T) := fun t _ =>
    (hy t).continuousAt.abs.continuousWithinAt
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  obtain ⟨m, hm, max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ hc
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 h0)
  set M := |y m| with hM
  have hf : ∀ t ∈ Icc 0 T, |-ε * V t * y t| ≤ |ε| * K * M := fun t ht => by
    rw [abs_mul, abs_mul, abs_neg]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hK t ht) (abs_nonneg ε)) (max ht)
      (abs_nonneg _) (mul_nonneg (abs_nonneg ε) hK0)
  have h1 := (abs_sub_le_of_second_deriv hy hy' hf m hm).1
  have h2 : |ε| * K * M * T ^ 2 ≤ 1 / 2 * M := by
    have := mul_le_mul_of_nonneg_right hsmall (abs_nonneg (y m))
    linear_combination this
  have h3 : M ≤ B + 1 / 2 * M := by
    have h4 := abs_sub_abs_le_abs_sub (y m) (y 0 + y' 0 * m)
    rw [← sub_sub] at h4
    linarith [hB m hm]
  intro t ht
  have h5 : |y t| ≤ M := max ht
  linarith

private theorem exists_primitive_zero {g : ℝ → ℝ} (hg : Continuous g) (T : ℝ) :
    ∃ G : ℝ → ℝ, (∀ t, HasDerivAt G (g t) t) ∧ G 0 = 0 ∧ Continuous G ∧
      G T = ∫ t in (0 : ℝ)..T, g t := by
  have d : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g t) t := fun t =>
    (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  exact ⟨_, d, integral_same, continuous_iff_continuousAt.2 fun t => (d t).continuousAt, rfl⟩

/-- **The expansion to second order in `ε`** of the solution of `y'' = -ε V y` with the initial
values `α` and `β`: `W'' = V (α + β t)` and `Z'' = V W` with vanishing initial values give the
first two orders, and the remainder is of third order. -/
private theorem abs_sub_expansion_le {W W' Z Z' : ℝ → ℝ} {K ε B α β : ℝ} (hT : 0 ≤ T)
    (hK : ∀ t ∈ Icc 0 T, |V t| ≤ K) (hsmall : |ε| * K * T ^ 2 ≤ 1 / 2)
    (hy : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, HasDerivAt y' (-ε * V t * y t) t)
    (h0 : y 0 = α) (h1 : y' 0 = β) (hB : ∀ t ∈ Icc 0 T, |α + β * t| ≤ B)
    (dW : ∀ t, HasDerivAt W (W' t) t) (dW' : ∀ t, HasDerivAt W' (V t * (α + β * t)) t)
    (W0 : W 0 = 0) (W0' : W' 0 = 0)
    (dZ : ∀ t, HasDerivAt Z (Z' t) t) (dZ' : ∀ t, HasDerivAt Z' (V t * W t) t)
    (Z0 : Z 0 = 0) (Z0' : Z' 0 = 0) :
    |y T - (α + β * T - ε * W T + ε ^ 2 * Z T)| ≤ |ε| ^ 3 * (2 * B * K ^ 3 * T ^ 6) ∧
      |y' T - (β - ε * W' T + ε ^ 2 * Z' T)| ≤ |ε| ^ 3 * (2 * B * K ^ 3 * T ^ 5) := by
  have h0m : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTm : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 h0m)
  have mulV : ∀ (r : ℝ → ℝ) (B : ℝ), (∀ t ∈ Icc 0 T, |r t| ≤ B) →
      ∀ t ∈ Icc 0 T, |-ε * V t * r t| ≤ |ε| * K * B := fun r B hr t ht => by
    rw [abs_mul, abs_mul, abs_neg]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hK t ht) (abs_nonneg ε)) (hr t ht)
      (abs_nonneg _) (mul_nonneg (abs_nonneg ε) hK0)
  have b : ∀ t ∈ Icc 0 T, |y t| ≤ 2 * B :=
    abs_le_of_weak hT hK hsmall hy hy' fun t ht => by
      rw [h0, h1]
      exact hB t ht
  have dz : ∀ t, HasDerivAt (fun t => α + β * t) β t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul β).const_add α
  have a1 : ∀ t ∈ Icc 0 T, |y t - (α + β * t)| ≤ |ε| * K * (2 * B) * T ^ 2 := by
    intro t ht
    have h := (abs_sub_le_of_second_deriv (y := fun t => y t - (α + β * t))
      (y' := fun t => y' t - β) (fun t => (hy t).sub (dz t)) (fun t => (hy' t).sub_const β)
      (mulV _ _ b) t ht).1
    simpa [h0, h1] using h
  have a2 : ∀ t ∈ Icc 0 T,
      |y t - (α + β * t) + ε * W t| ≤ |ε| * K * (|ε| * K * (2 * B) * T ^ 2) * T ^ 2 := by
    intro t ht
    have h := (abs_sub_le_of_second_deriv (y := fun t => y t - (α + β * t) + ε * W t)
      (y' := fun t => y' t - β + ε * W' t) (f := fun t => -ε * V t * (y t - (α + β * t)))
      (fun t => ((hy t).sub (dz t)).add ((dW t).const_mul ε))
      (fun t => (((hy' t).sub_const β).add ((dW' t).const_mul ε)).congr_deriv (by ring))
      (mulV _ _ a1) t ht).1
    simpa [h0, h1, W0, W0'] using h
  have h := abs_sub_le_of_second_deriv
    (y := fun t => y t - (α + β * t) + ε * W t - ε ^ 2 * Z t)
    (y' := fun t => y' t - β + ε * W' t - ε ^ 2 * Z' t)
    (f := fun t => -ε * V t * (y t - (α + β * t) + ε * W t))
    (fun t => (((hy t).sub (dz t)).add ((dW t).const_mul ε)).sub ((dZ t).const_mul (ε ^ 2)))
    (fun t => ((((hy' t).sub_const β).add ((dW' t).const_mul ε)).sub
      ((dZ' t).const_mul (ε ^ 2))).congr_deriv (by ring))
    (mulV _ _ a2) T hTm
  simp only [h0, h1, W0, W0', Z0, Z0', mul_zero, add_zero, sub_zero, sub_self, zero_mul] at h
  constructor
  · rw [show y T - (α + β * T - ε * W T + ε ^ 2 * Z T)
      = y T - (α + β * T) + ε * W T - ε ^ 2 * Z T by ring]
    exact h.1.trans (le_of_eq (by ring))
  · rw [show y' T - (β - ε * W' T + ε ^ 2 * Z' T)
      = y' T - β + ε * W' T - ε ^ 2 * Z' T by ring]
    exact h.2.trans (le_of_eq (by ring))

/-- The second order of the trace: with `P' = U`, `W₁'' = V t`, `W₂'' = V (P - U(0) t)` and
`W₃'' = V W₁`, one has `W₂(T) + W₃'(T) = -T ∫₀ᵀ U²`. -/
private theorem second_order_trace {P W1 W2 W2' W3' : ℝ → ℝ}
    (hU : ∀ t, HasDerivAt U (V t) t) (dP : ∀ t, HasDerivAt P (U t) t)
    (P0 : P 0 = 0) (PT : P T = 0) (U_T : U T = U 0)
    (dW1 : ∀ t, HasDerivAt W1 (t * U t - P t) t) (W10 : W1 0 = 0)
    (dW2' : ∀ t, HasDerivAt W2' (V t * (P t - U 0 * t)) t) (W2'0 : W2' 0 = 0)
    (dW2 : ∀ t, HasDerivAt W2 (W2' t) t) (W20 : W2 0 = 0)
    (dW3' : ∀ t, HasDerivAt W3' (V t * W1 t) t) (W3'0 : W3' 0 = 0) :
    W2 T + W3' T = -(T * ∫ t in (0 : ℝ)..T, U t ^ 2) := by
  have cU : Continuous U := continuous_iff_continuousAt.2 fun t => (hU t).continuousAt
  obtain ⟨Q, dQ, Q0, -, QT⟩ :=
    exists_primitive_zero (g := fun t => U t ^ 2) (cU.pow 2) T
  obtain ⟨R, dR, R0, -, -⟩ :=
    exists_primitive_zero (g := fun t => t * U t) (continuous_id.mul cU) T
  set g : ℝ → ℝ := fun t => (T - t) * (P t - U 0 * t) + W1 t with hg
  have dg : ∀ t, HasDerivAt g (-2 * P t + T * U t - T * U 0 + 2 * U 0 * t) t := fun t => by
    refine ((((hasDerivAt_id t).const_sub T).mul
      ((dP t).sub ((hasDerivAt_id t).const_mul (U 0)))).add (dW1 t)).congr_deriv ?_
    simp only [id_eq, Pi.sub_apply]
    ring
  set J1 : ℝ → ℝ := fun t => (T - t) * W2' t + W2 t + W3' t with hJ1
  set J2 : ℝ → ℝ := fun t =>
    U t * g t - (-(P t) ^ 2 + T * Q t - T * U 0 * P t + 2 * U 0 * R t) with hJ2
  have d1 : ∀ t, HasDerivAt J1 (V t * g t) t := fun t => by
    refine (((((hasDerivAt_id t).const_sub T).mul (dW2' t)).add (dW2 t)).add
      (dW3' t)).congr_deriv ?_
    simp only [hg, id_eq]
    ring
  have d2 : ∀ t, HasDerivAt J2 (V t * g t) t := fun t => by
    have h := ((hU t).mul (dg t)).sub
      ((((((dP t).pow 2).neg).add ((dQ t).const_mul T)).sub ((dP t).const_mul (T * U 0))).add
        ((dR t).const_mul (2 * U 0)))
    refine h.congr_deriv ?_
    push_cast
    ring
  have d : ∀ t, HasDerivAt (fun t => J1 t - J2 t) 0 t := fun t =>
    ((d1 t).sub (d2 t)).congr_deriv (sub_self _)
  have eq := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) T 0
  have gT : g T = 2 * R T := by
    have d : ∀ t, HasDerivAt (fun t => W1 t - (2 * R t - t * P t)) 0 t := fun t => by
      refine ((dW1 t).sub (((dR t).const_mul 2).sub
        ((hasDerivAt_id t).mul (dP t)))).congr_deriv ?_
      simp only [id_eq]
      ring
    have h := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
      (fun t => (d t).deriv) T 0
    simp only [W10, R0, P0, PT, mul_zero, sub_zero] at h
    simp only [hg, sub_self, zero_mul, zero_add]
    linarith
  have g0 : g 0 = 0 := by
    simp only [hg, P0, W10, mul_zero, sub_zero, add_zero]
  simp only [hJ1, hJ2, gT, g0, U_T, PT, P0, Q0, R0, W20, W2'0, W3'0, QT, sub_self,
    zero_mul, zero_add, mul_zero, sub_zero, add_zero] at eq
  linear_combination eq

/-- **The trace of the period map for a weak coefficient**:
`(2 - (C_ε(T) + S_ε'(T)))/ε² → T ∫₀ᵀ U²`. -/
theorem tendsto_two_sub_trace_div_sq {C C' S S' : ℝ → ℝ → ℝ} (hV : Continuous V) (hT : 0 < T)
    (hU : ∀ t, HasDerivAt U (V t) t) (hV0 : ∫ t in (0 : ℝ)..T, V t = 0)
    (hU0 : ∫ t in (0 : ℝ)..T, U t = 0)
    (hC : ∀ ε t, HasDerivAt (C ε) (C' ε t) t)
    (hC' : ∀ ε t, HasDerivAt (C' ε) (-ε * V t * C ε t) t)
    (hS : ∀ ε t, HasDerivAt (S ε) (S' ε t) t)
    (hS' : ∀ ε t, HasDerivAt (S' ε) (-ε * V t * S ε t) t)
    (c0 : ∀ ε, C ε 0 = 1) (c1 : ∀ ε, C' ε 0 = 0) (s0 : ∀ ε, S ε 0 = 0)
    (s1 : ∀ ε, S' ε 0 = 1) :
    Tendsto (fun ε => (2 - (C ε T + S' ε T)) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (T * ∫ t in (0 : ℝ)..T, U t ^ 2)) := by
  have cU : Continuous U := continuous_iff_continuousAt.2 fun t => (hU t).continuousAt
  obtain ⟨P, dP, P0, cP, PT⟩ := exists_primitive_zero cU T
  rw [hU0] at PT
  -- the first order: `W₀'' = V` and `W₁'' = V t`
  set W0 : ℝ → ℝ := fun t => P t - U 0 * t with hW0
  set W0' : ℝ → ℝ := fun t => U t - U 0 with hW0'
  set W1' : ℝ → ℝ := fun t => t * U t - P t with hW1'
  have dW0 : ∀ t, HasDerivAt W0 (W0' t) t := fun t => by
    have h := (dP t).sub ((hasDerivAt_id t).const_mul (U 0))
    rwa [mul_one] at h
  have dW0' : ∀ t, HasDerivAt W0' (V t) t := fun t => (hU t).sub_const _
  have cW0 : Continuous W0 := continuous_iff_continuousAt.2 fun t => (dW0 t).continuousAt
  have cW1' : Continuous W1' := (continuous_id.mul cU).sub cP
  have dW1' : ∀ t, HasDerivAt W1' (V t * t) t := fun t => by
    refine (((hasDerivAt_id t).mul (hU t)).sub (dP t)).congr_deriv ?_
    simp only [id_eq]
    ring
  obtain ⟨W1, dW1, W10, cW1, -⟩ := exists_primitive_zero cW1' T
  -- the second order: `W₂'' = V W₀` and `W₃'' = V W₁`
  obtain ⟨W2', dW2', W2'0, cW2', -⟩ :=
    exists_primitive_zero (g := fun t => V t * W0 t) (hV.mul cW0) T
  obtain ⟨W2, dW2, W20, -, -⟩ := exists_primitive_zero cW2' T
  obtain ⟨W3', dW3', W3'0, cW3', -⟩ :=
    exists_primitive_zero (g := fun t => V t * W1 t) (hV.mul cW1) T
  obtain ⟨W3, dW3, W30, -, -⟩ := exists_primitive_zero cW3' T
  have U_T : U T = U 0 := by
    have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun t _ => hU t)
      (hV.intervalIntegrable _ _)
    rw [hV0] at h
    linarith
  have first : W0 T + W1' T = 0 := by
    simp only [hW0, hW1', PT, U_T]
    ring
  have second : W2 T + W3' T = -(T * ∫ t in (0 : ℝ)..T, U t ^ 2) :=
    second_order_trace hU dP P0 PT U_T dW1 W10 dW2' W2'0 dW2 W20 dW3' W3'0
  -- the remainders
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) T)
    hV.continuousOn
  simp only [Real.norm_eq_abs] at hK
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 ⟨le_rfl, hT.le⟩)
  set M := 2 * K ^ 3 * T ^ 6 with hM
  have bound : ∀ ε : ℝ, |ε| * K * T ^ 2 ≤ 1 / 2 →
      |C ε T - (1 - ε * W0 T + ε ^ 2 * W2 T)| ≤ |ε| ^ 3 * M ∧
      |S' ε T - (1 - ε * W1' T + ε ^ 2 * W3' T)| ≤ |ε| ^ 3 * M := by
    intro ε hε
    have c := (abs_sub_expansion_le (α := 1) (β := 0) (B := 1) (W := W0) (W' := W0') (Z := W2)
      (Z' := W2') hT.le hK hε (hC ε) (hC' ε) (c0 ε) (c1 ε) (fun t _ => by simp) dW0
      (fun t => by simpa using dW0' t) (by simp [hW0, P0]) (by simp [hW0']) dW2 dW2' W20 W2'0).1
    have s := (abs_sub_expansion_le (α := 0) (β := 1) (B := T) (W := W1) (W' := W1') (Z := W3)
      (Z' := W3') hT.le hK hε (hS ε) (hS' ε) (s0 ε) (s1 ε)
      (fun t ht => by
        rw [zero_add, one_mul, abs_of_nonneg ht.1]
        exact ht.2)
      dW1 (fun t => by simpa using dW1' t) W10 (by simp [hW1', P0]) dW3 dW3' W30 W3'0).2
    rw [zero_mul, add_zero] at c
    refine ⟨c.trans (le_of_eq ?_), s.trans (le_of_eq ?_)⟩ <;> rw [hM] <;> ring
  -- the limit
  have small : ∀ᶠ ε : ℝ in 𝓝[≠] 0, |ε| * K * T ^ 2 ≤ 1 / 2 ∧ ε ≠ 0 := by
    have h : Tendsto (fun ε : ℝ => |ε| * K * T ^ 2) (𝓝 0) (𝓝 0) := by
      have c : Continuous fun ε : ℝ => |ε| * K * T ^ 2 := by fun_prop
      simpa using c.tendsto 0
    exact (((h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin).mono fun ε h => h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun ε : ℝ => |ε| * (2 * M)) (𝓝[≠] 0) (𝓝 0) := by
    have c : Continuous fun ε : ℝ => |ε| * (2 * M) := by fun_prop
    have h := c.tendsto 0
    rw [abs_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [small] with ε ⟨hε, hε0⟩
  obtain ⟨h1, h2⟩ := bound ε hε
  have e : (2 - (C ε T + S' ε T)) / ε ^ 2 - T * ∫ t in (0 : ℝ)..T, U t ^ 2
      = -((C ε T - (1 - ε * W0 T + ε ^ 2 * W2 T))
        + (S' ε T - (1 - ε * W1' T + ε ^ 2 * W3' T))) / ε ^ 2 := by
    rw [eq_neg_of_add_eq_zero_left first, ← neg_eq_iff_eq_neg.2 second]
    field_simp
    ring
  have hε2 : 0 < ε ^ 2 := by positivity
  rw [Real.norm_eq_abs, e, abs_div, abs_neg, abs_of_pos hε2, div_le_iff₀ hε2]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  rw [← sq_abs ε]
  ring

end PhysicsMath.Mathematics
