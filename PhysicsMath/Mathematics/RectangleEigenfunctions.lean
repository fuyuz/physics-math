module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Mathematics.CosineCompleteness
public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Mathematics.ProductModes

/-!
# The eigenfunctions of the Laplacian in a rectangle

A `C²` function with `Δu = -γ²u` in `[0, a] × [0, b]` that vanishes on the boundary, or whose
normal derivative vanishes there, is zero unless `γ² = π²(m²/a² + n²/b²)`: by Green's identity it
is orthogonal to all products of sines, or of cosines, and these are complete. No physical
assumption is used.

## Main results
- `eqOn_zero_of_dirichlet_eigen`, `eqOn_zero_of_neumann_eigen`
-/

@[expose] public section

open MeasureTheory Set Complex
open scoped Real

namespace PhysicsMath.Mathematics

variable {a b : ℝ} {u : (Fin 2 → ℝ) → ℂ}

/-- Two integrations by parts: the boundary terms vanish. -/
private theorem integral_deriv2_mul {L q : ℝ} {f f' f'' v v' : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : ∀ x, HasDerivAt v' (-(q : ℂ) ^ 2 * v x) x)
    (h₁ : f' L * v L - f L * v' L = 0) (h₀ : f' 0 * v 0 - f 0 * v' 0 = 0) :
    ∫ x in (0 : ℝ)..L, f'' x * v x = -(q : ℂ) ^ 2 * ∫ x in (0 : ℝ)..L, f x * v x := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have hW : ∀ x, HasDerivAt (fun x => f' x * v x - f x * v' x)
      (f'' x * v x - -(q : ℂ) ^ 2 * (f x * v x)) x := by
    intro x
    refine (((hf' x).mul (hv x)).sub ((hf x).mul (hv' x))).congr_deriv ?_
    ring
  have i1 : IntervalIntegrable (fun x => f'' x * v x) volume 0 L :=
    (hf''.mul cv).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => -(q : ℂ) ^ 2 * (f x * v x)) volume 0 L :=
    (continuous_const.mul (cf.mul cv)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L) (fun x _ => hW x)
    (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, h₁, h₀, sub_zero,
    sub_eq_zero] at h
  exact h

private theorem continuous_vec : Continuous fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ) :=
  continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

private theorem continuous_slice₂ {f : (Fin 2 → ℝ) → ℂ} (hf : Continuous f) (x : ℝ) :
    Continuous fun y => f ![x, y] :=
  hf.comp (continuous_vec.comp (Continuous.prodMk_right x))

private theorem hasDerivAt_line₀ {f : (Fin 2 → ℝ) → ℂ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun x => f ![x, y]) (partialDeriv 0 f ![x, y]) x := by
  have h : HasDerivAt (fun x : ℝ => (![x, y] : Fin 2 → ℝ)) (Pi.single 0 1) x := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa using hasDerivAt_id' x
    · simpa using hasDerivAt_const x y
  exact (hf _).hasFDerivAt.comp_hasDerivAt x h

private theorem hasDerivAt_line₁ {f : (Fin 2 → ℝ) → ℂ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun y => f ![x, y]) (partialDeriv 1 f ![x, y]) y := by
  have h : HasDerivAt (fun y : ℝ => (![x, y] : Fin 2 → ℝ)) (Pi.single 1 1) y := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa using hasDerivAt_const y x
    · simpa using hasDerivAt_id' y
  exact (hf _).hasFDerivAt.comp_hasDerivAt y h

private theorem swap_integrals {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) :
    ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b, F x y
      = ∫ y in (0 : ℝ)..b, ∫ x in (0 : ℝ)..a, F x y := by
  refine intervalIntegral_intervalIntegral_swap ?_
  exact ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

/-- If the test functions `v`, `w` allow the two integrations by parts with the constants `α`,
`β`, and `γ² ≠ α² + β²`, then `u` is orthogonal to `v(x) w(y)`. -/
private theorem integral_eq_zero_of_eigen {γ α β : ℝ} {v w : ℝ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ContDiff ℝ 2 u) (hv : Continuous v) (hw : Continuous w)
    (heq : ∀ p ∈ Icc ![0, 0] ![a, b], partialDeriv 0 (partialDeriv 0 u) p
      + partialDeriv 1 (partialDeriv 1 u) p + (γ ^ 2 : ℝ) * u p = 0)
    (hx : ∀ y ∈ Icc 0 b, ∫ x in (0 : ℝ)..a, partialDeriv 0 (partialDeriv 0 u) ![x, y] * v x
      = -(α : ℂ) ^ 2 * ∫ x in (0 : ℝ)..a, u ![x, y] * v x)
    (hy : ∀ x ∈ Icc 0 a, ∫ y in (0 : ℝ)..b, partialDeriv 1 (partialDeriv 1 u) ![x, y] * w y
      = -(β : ℂ) ^ 2 * ∫ y in (0 : ℝ)..b, u ![x, y] * w y)
    (hγ : γ ^ 2 ≠ α ^ 2 + β ^ 2) :
    ∫ x in (0 : ℝ)..a, v x * ∫ y in (0 : ℝ)..b, u ![x, y] * w y = 0 := by
  have c0 : Continuous (partialDeriv 0 (partialDeriv 0 u)) :=
    continuous_partialDeriv (contDiff_partialDeriv (n := 1) hu)
  have c1 : Continuous (partialDeriv 1 (partialDeriv 1 u)) :=
    continuous_partialDeriv (contDiff_partialDeriv (n := 1) hu)
  have joint : ∀ f : (Fin 2 → ℝ) → ℂ, Continuous f →
      Continuous (Function.uncurry fun x y => f ![x, y] * (v x * w y)) := fun f hf =>
    (hf.comp continuous_vec).mul ((hv.comp continuous_fst).mul (hw.comp continuous_snd))
  have inner : ∀ f : (Fin 2 → ℝ) → ℂ, Continuous f →
      IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..b, f ![x, y] * (v x * w y)) volume 0 a :=
    fun f hf => (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (joint f hf) 0 b).intervalIntegrable _ _
  set c : ℂ := ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b, u ![x, y] * (v x * w y) with hc
  have h1 : ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b,
      partialDeriv 1 (partialDeriv 1 u) ![x, y] * (v x * w y) = -(β : ℂ) ^ 2 * c := by
    rw [hc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx' => ?_
    rw [uIcc_of_le ha] at hx'
    simp only [mul_left_comm _ (v x), intervalIntegral.integral_const_mul, hy x hx']
  have h0 : ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b,
      partialDeriv 0 (partialDeriv 0 u) ![x, y] * (v x * w y) = -(α : ℂ) ^ 2 * c := by
    rw [hc, swap_integrals (joint _ c0), swap_integrals (joint _ hu.continuous),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy' => ?_
    rw [uIcc_of_le hb] at hy'
    simp only [← mul_assoc, intervalIntegral.integral_mul_const, hx y hy']
  have hsum : -(α : ℂ) ^ 2 * c + -(β : ℂ) ^ 2 * c + (γ : ℂ) ^ 2 * c = 0 := by
    have hz : ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b,
        (partialDeriv 0 (partialDeriv 0 u) ![x, y] * (v x * w y)
          + partialDeriv 1 (partialDeriv 1 u) ![x, y] * (v x * w y)
          + (γ : ℂ) ^ 2 * (u ![x, y] * (v x * w y))) = 0 := by
      refine intervalIntegral.integral_zero_ae (ae_of_all _ fun x hx' => ?_) |>.trans rfl
      rw [uIoc_of_le ha] at hx'
      refine intervalIntegral.integral_zero_ae (ae_of_all _ fun y hy' => ?_)
      rw [uIoc_of_le hb] at hy'
      have hp : (![x, y] : Fin 2 → ℝ) ∈ Icc ![0, 0] ![a, b] := by
        refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
          simp [hx'.1.le, hx'.2, hy'.1.le, hy'.2]
      have := heq _ hp
      push_cast at this
      linear_combination (v x * w y) * this
    have i : ∀ f : (Fin 2 → ℝ) → ℂ, Continuous f → ∀ x,
        IntervalIntegrable (fun y => f ![x, y] * (v x * w y)) volume 0 b := fun f hf x =>
      ((joint f hf).comp (Continuous.prodMk_right x)).intervalIntegrable _ _
    have split : ∀ x, ∫ y in (0 : ℝ)..b,
        (partialDeriv 0 (partialDeriv 0 u) ![x, y] * (v x * w y)
          + partialDeriv 1 (partialDeriv 1 u) ![x, y] * (v x * w y)
          + (γ : ℂ) ^ 2 * (u ![x, y] * (v x * w y)))
        = (∫ y in (0 : ℝ)..b, partialDeriv 0 (partialDeriv 0 u) ![x, y] * (v x * w y))
          + (∫ y in (0 : ℝ)..b, partialDeriv 1 (partialDeriv 1 u) ![x, y] * (v x * w y))
          + (γ : ℂ) ^ 2 * ∫ y in (0 : ℝ)..b, u ![x, y] * (v x * w y) := by
      intro x
      rw [intervalIntegral.integral_add ((i _ c0 x).add (i _ c1 x))
          ((i _ hu.continuous x).const_mul _), intervalIntegral.integral_add (i _ c0 x) (i _ c1 x),
        intervalIntegral.integral_const_mul]
    simp only [split] at hz
    rw [intervalIntegral.integral_add ((inner _ c0).add (inner _ c1))
        ((inner _ hu.continuous).const_mul _),
      intervalIntegral.integral_add (inner _ c0) (inner _ c1),
      intervalIntegral.integral_const_mul, h0, h1] at hz
    exact hz
  have hc0 : c = 0 := by
    have : ((γ ^ 2 - (α ^ 2 + β ^ 2) : ℝ) : ℂ) * c = 0 := by
      push_cast
      linear_combination hsum
    exact (mul_eq_zero.1 this).resolve_left (ofReal_ne_zero.2 (sub_ne_zero.2 hγ))
  rw [← hc0, hc]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [mul_left_comm _ (v x), intervalIntegral.integral_const_mul]

private theorem continuous_partialIntegral (hu : Continuous u) {w : ℝ → ℂ} (hw : Continuous w) :
    Continuous fun x => ∫ y in (0 : ℝ)..b, u ![x, y] * w y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => u ![x, y] * w y)
    ((hu.comp continuous_vec).mul (hw.comp continuous_snd)) 0 b

private theorem eq_of_mem_Icc_vec {p : Fin 2 → ℝ} (hp : p ∈ Icc ![0, 0] ![a, b]) :
    p 0 ∈ Icc 0 a ∧ p 1 ∈ Icc 0 b ∧ ![p 0, p 1] = p :=
  ⟨⟨hp.1 0, hp.2 0⟩, ⟨hp.1 1, hp.2 1⟩, by ext i; fin_cases i <;> rfl⟩

/-- **Dirichlet eigenfunctions of a rectangle**: none but those with
`γ² = π²(m²/a² + n²/b²)`, `m, n ≥ 1`. -/
theorem eqOn_zero_of_dirichlet_eigen {γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : ContDiff ℝ 2 u)
    (heq : ∀ p ∈ Icc ![0, 0] ![a, b], partialDeriv 0 (partialDeriv 0 u) p
      + partialDeriv 1 (partialDeriv 1 u) p + (γ ^ 2 : ℝ) * u p = 0)
    (hx : ∀ y ∈ Icc 0 b, u ![0, y] = 0 ∧ u ![a, y] = 0)
    (hy : ∀ x ∈ Icc 0 a, u ![x, 0] = 0 ∧ u ![x, b] = 0)
    (hγ : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → γ ^ 2 ≠ (m * π / a) ^ 2 + (n * π / b) ^ 2) :
    EqOn u 0 (Icc ![0, 0] ![a, b]) := by
  have d : Differentiable ℝ u := hu.differentiable two_ne_zero
  have d0 : Differentiable ℝ (partialDeriv 0 u) :=
    (contDiff_partialDeriv (n := 1) hu).differentiable one_ne_zero
  have d1 : Differentiable ℝ (partialDeriv 1 u) :=
    (contDiff_partialDeriv (n := 1) hu).differentiable one_ne_zero
  have sin_end : ∀ {L : ℝ}, L ≠ 0 → ∀ n : ℕ, sinWave (n * π / L) L = 0 := by
    intro L hL n
    rw [sinWave, div_mul_cancel₀ _ hL, Real.sin_nat_mul_pi, ofReal_zero]
  have sin_zero : ∀ q, sinWave q 0 = 0 := fun q => by simp [sinWave]
  have key : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ∫ x in (0 : ℝ)..a, sinWave (m * π / a) x
      * ∫ y in (0 : ℝ)..b, u ![x, y] * sinWave (n * π / b) y = 0 := by
    intro m n hm hn
    refine integral_eq_zero_of_eigen (α := m * π / a) (β := n * π / b) (γ := γ) ha.le hb.le hu
      (contDiff_sinWave _ (n := 0)).continuous (contDiff_sinWave _ (n := 0)).continuous heq
      (fun y hy' => ?_) (fun x hx' => ?_) (hγ m n hm hn)
    · refine integral_deriv2_mul (f := fun x => u ![x, y]) (fun x => hasDerivAt_line₀ d x y)
        (fun x => hasDerivAt_line₀ d0 x y)
        ((continuous_partialDeriv (contDiff_partialDeriv (n := 1) hu)).comp
          (continuous_vec.comp (Continuous.prodMk_left y)))
        (hasDerivAt_sinWave _) (fun x => ?_) ?_ ?_
      · refine ((hasDerivAt_cosWave _ x).const_mul _).congr_deriv ?_
        ring
      · rw [(hx y hy').2, sin_end ha.ne']
        ring
      · rw [(hx y hy').1, sin_zero]
        ring
    · refine integral_deriv2_mul (f := fun y => u ![x, y]) (fun y => hasDerivAt_line₁ d x y)
        (fun y => hasDerivAt_line₁ d1 x y)
        (continuous_slice₂ (continuous_partialDeriv (contDiff_partialDeriv (n := 1) hu)) x)
        (hasDerivAt_sinWave _) (fun y => ?_) ?_ ?_
      · refine ((hasDerivAt_cosWave _ y).const_mul _).congr_deriv ?_
        ring
      · rw [(hy x hx').2, sin_end hb.ne']
        ring
      · rw [(hy x hx').1, sin_zero]
        ring
  have cast : ∀ (L : ℝ) (n : ℕ) (x : ℝ),
      ((Real.sin ((n + 1) * π * x / L) : ℝ) : ℂ) = sinWave ((n + 1 : ℕ) * π / L) x := by
    intro L n x
    rw [sinWave]
    congr 2
    push_cast
    ring
  have inner : ∀ n : ℕ, n ≠ 0 →
      EqOn (fun x => ∫ y in (0 : ℝ)..b, u ![x, y] * sinWave (n * π / b) y) 0 (Icc 0 a) := by
    intro n hn
    refine eqOn_zero_of_integral_sin_eq_zero ha (continuous_partialIntegral hu.continuous
      (contDiff_sinWave _ (n := 0)).continuous) fun m => ?_
    simp only [cast]
    exact key (m + 1) n m.succ_ne_zero hn
  intro p hp
  obtain ⟨p0, p1, e⟩ := eq_of_mem_Icc_vec hp
  have hz : EqOn (fun y => u ![p 0, y]) 0 (Icc 0 b) := by
    refine eqOn_zero_of_integral_sin_eq_zero hb (continuous_slice₂ hu.continuous _) fun n => ?_
    simp only [cast, mul_comm (sinWave _ _)]
    exact inner (n + 1) n.succ_ne_zero p0
  simpa [e] using hz p1

/-- **Neumann eigenfunctions of a rectangle**: none but those with `γ² = π²(m²/a² + n²/b²)`. -/
theorem eqOn_zero_of_neumann_eigen {γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : ContDiff ℝ 2 u)
    (heq : ∀ p ∈ Icc ![0, 0] ![a, b], partialDeriv 0 (partialDeriv 0 u) p
      + partialDeriv 1 (partialDeriv 1 u) p + (γ ^ 2 : ℝ) * u p = 0)
    (hx : ∀ y ∈ Icc 0 b, partialDeriv 0 u ![0, y] = 0 ∧ partialDeriv 0 u ![a, y] = 0)
    (hy : ∀ x ∈ Icc 0 a, partialDeriv 1 u ![x, 0] = 0 ∧ partialDeriv 1 u ![x, b] = 0)
    (hγ : ∀ m n : ℕ, γ ^ 2 ≠ (m * π / a) ^ 2 + (n * π / b) ^ 2) :
    EqOn u 0 (Icc ![0, 0] ![a, b]) := by
  have d : Differentiable ℝ u := hu.differentiable two_ne_zero
  have d0 : Differentiable ℝ (partialDeriv 0 u) :=
    (contDiff_partialDeriv (n := 1) hu).differentiable one_ne_zero
  have d1 : Differentiable ℝ (partialDeriv 1 u) :=
    (contDiff_partialDeriv (n := 1) hu).differentiable one_ne_zero
  have sin_end : ∀ {L : ℝ}, L ≠ 0 → ∀ n : ℕ, sinWave (n * π / L) L = 0 := by
    intro L hL n
    rw [sinWave, div_mul_cancel₀ _ hL, Real.sin_nat_mul_pi, ofReal_zero]
  have sin_zero : ∀ q, sinWave q 0 = 0 := fun q => by simp [sinWave]
  have key : ∀ m n : ℕ, ∫ x in (0 : ℝ)..a, cosWave (m * π / a) x
      * ∫ y in (0 : ℝ)..b, u ![x, y] * cosWave (n * π / b) y = 0 := by
    intro m n
    refine integral_eq_zero_of_eigen (α := m * π / a) (β := n * π / b) (γ := γ) ha.le hb.le hu
      (contDiff_cosWave _ (n := 0)).continuous (contDiff_cosWave _ (n := 0)).continuous heq
      (fun y hy' => ?_) (fun x hx' => ?_) (hγ m n)
    · refine integral_deriv2_mul (f := fun x => u ![x, y]) (fun x => hasDerivAt_line₀ d x y)
        (fun x => hasDerivAt_line₀ d0 x y)
        ((continuous_partialDeriv (contDiff_partialDeriv (n := 1) hu)).comp
          (continuous_vec.comp (Continuous.prodMk_left y)))
        (hasDerivAt_cosWave _) (fun x => ?_) ?_ ?_
      · refine ((hasDerivAt_sinWave _ x).const_mul _).congr_deriv ?_
        ring
      · rw [(hx y hy').2, sin_end ha.ne']
        ring
      · rw [(hx y hy').1, sin_zero]
        ring
    · refine integral_deriv2_mul (f := fun y => u ![x, y]) (fun y => hasDerivAt_line₁ d x y)
        (fun y => hasDerivAt_line₁ d1 x y)
        (continuous_slice₂ (continuous_partialDeriv (contDiff_partialDeriv (n := 1) hu)) x)
        (hasDerivAt_cosWave _) (fun y => ?_) ?_ ?_
      · refine ((hasDerivAt_sinWave _ y).const_mul _).congr_deriv ?_
        ring
      · rw [(hy x hx').2, sin_end hb.ne']
        ring
      · rw [(hy x hx').1, sin_zero]
        ring
  have cast : ∀ (L : ℝ) (n : ℕ) (x : ℝ),
      ((Real.cos (n * π * x / L) : ℝ) : ℂ) = cosWave (n * π / L) x := by
    intro L n x
    rw [cosWave, div_mul_eq_mul_div]
  have inner : ∀ n : ℕ,
      EqOn (fun x => ∫ y in (0 : ℝ)..b, u ![x, y] * cosWave (n * π / b) y) 0 (Icc 0 a) := by
    intro n
    refine eqOn_zero_of_integral_cos_eq_zero ha (continuous_partialIntegral hu.continuous
      (contDiff_cosWave _ (n := 0)).continuous) fun m => ?_
    simp only [cast]
    exact key m n
  intro p hp
  obtain ⟨p0, p1, e⟩ := eq_of_mem_Icc_vec hp
  have hz : EqOn (fun y => u ![p 0, y]) 0 (Icc 0 b) := by
    refine eqOn_zero_of_integral_cos_eq_zero hb (continuous_slice₂ hu.continuous _) fun n => ?_
    simp only [cast, mul_comm (cosWave _ _)]
    exact inner n p0
  simpa [e] using hz p1

end PhysicsMath.Mathematics
