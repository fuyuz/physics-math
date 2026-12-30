module

public import PhysicsMath.Mathematics.PseudoRiemannian.CoordinateChange
public import PhysicsMath.Mathematics.PseudoRiemannian.Linearized

/-!
# Gauge transformations and the Lorenz gauge of linearized curvature

Pure geometry; no physical assumption is used.

## Gauge transformations
The change of coordinates `x ↦ x + ε ζ(x)` pulls `η + ε h` back to
`η + ε (h + ∂_a ξ_b + ∂_b ξ_a)` to first order, with `ξ_b = η_bc ζ^c`
(`FlatPerturbation.hasEntryDerivAt_pullback`). So the gauge transformations
`h_ab ↦ h_ab + ∂_a ξ_b + ∂_b ξ_a` are the infinitesimal changes of coordinates, and the
linearized Riemann tensor does not change under them.

## The Lorenz gauge
With `h̄ = h - ½ η tr h`, `V_b = η^cd ∂_d h̄_cb` and `□ = η^cd ∂_c ∂_d`,

`G_ab = ½ (∂_a V_b + ∂_b V_a - □ h̄_ab - η_ab η^cd ∂_c V_d)`,

so `G_ab = -½ □ h̄_ab` where `V = 0`.

## Main definitions
- `traceReverse η A`, `waveOfSecondDeriv η H`, `gaugePerturbation ξ`,
  `FlatPerturbation.lorenzVector`

## Main results
- `FlatPerturbation.linRiemannLower_add_gauge`
- `linRicci_eq_divergence`, `linEinstein_eq_divergence`: the identity above in terms of the
  second derivatives
- `linEinstein_eq_zero_iff_linRicci_eq_zero`
- `FlatPerturbation.linEinstein_of_lorenzGauge`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §107
- R. M. Wald, *General Relativity*, §4.4
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter

namespace PhysicsMath.Mathematics.PseudoRiemannian

variable {n : ℕ}

/-- The trace reversal `h̄_ab = h_ab - ½ η_ab η^cd h_dc`. -/
noncomputable def traceReverse (η A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A - ((η⁻¹ * A).trace / 2) • η

/-- Trace reversal is additive in `A`. -/
theorem traceReverse_add (η A B : Matrix (Fin n) (Fin n) ℝ) :
    traceReverse η (A + B) = traceReverse η A + traceReverse η B := by
  simp only [traceReverse, Matrix.mul_add, Matrix.trace_add]
  module

/-- Trace reversal commutes with multiplication by numbers. -/
theorem traceReverse_smul (η : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    traceReverse η (c • A) = c • traceReverse η A := by
  rw [traceReverse, traceReverse, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  module

/-- In four dimensions trace reversal is its own inverse. -/
theorem traceReverse_traceReverse {η : Matrix (Fin 4) (Fin 4) ℝ} (hdet : η.det ≠ 0)
    (A : Matrix (Fin 4) (Fin 4) ℝ) : traceReverse η (traceReverse η A) = A := by
  have h : (η⁻¹ * traceReverse η A).trace = -(η⁻¹ * A).trace := by
    rw [traceReverse, Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet.isUnit,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  rw [traceReverse, h, traceReverse]
  module

/-- Trace reversal commutes with the derivatives of a field of matrices. -/
theorem matrixDeriv_traceReverse {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hA : ∀ μ ν, DifferentiableAt ℝ (fun y => A y μ ν) x) (η : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    matrixDeriv i (fun y => traceReverse η (A y)) x = traceReverse η (matrixDeriv i A x) := by
  have dtr : DifferentiableAt ℝ (fun y => ∑ a, ∑ b, η⁻¹ a b * A y b a) x :=
    DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ => (hA b a).const_mul _
  ext μ ν
  have e : (fun y => traceReverse η (A y) μ ν)
      = fun y => A y μ ν - (η μ ν / 2) * ∑ a, ∑ b, η⁻¹ a b * A y b a := by
    funext y
    simp only [traceReverse, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
      Matrix.diag, Matrix.mul_apply]
    ring
  have htr : partialDeriv i (fun y => ∑ a, ∑ b, η⁻¹ a b * A y b a) x
      = ∑ a, ∑ b, η⁻¹ a b * partialDeriv i (fun y => A y b a) x := by
    rw [partialDeriv_sum (f := fun a y => ∑ b, η⁻¹ a b * A y b a) fun a _ =>
      DifferentiableAt.fun_sum fun b _ => (hA b a).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [partialDeriv_sum (f := fun b y => η⁻¹ a b * A y b a) fun b _ => (hA b a).const_mul _]
    exact Finset.sum_congr rfl fun b _ => partialDeriv_const_mul _ (hA b a)
  rw [matrixDeriv_apply, e, partialDeriv_sub (hA μ ν) (dtr.const_mul _),
    partialDeriv_const_mul _ dtr, htr]
  simp only [traceReverse, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, matrixDeriv_apply]
  ring

/-- `□ = η^cd ∂_c ∂_d`, as a function of the second derivatives `H c d = ∂_c ∂_d`. -/
noncomputable def waveOfSecondDeriv (η : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ c, ∑ d, η⁻¹ c d • H c d

/-- `∂_a V_b` with `V_b = η^cd ∂_d h̄_cb`, as a function of the second derivatives. -/
noncomputable def derivDivergence (η : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => ∑ c, ∑ d, η⁻¹ c d * traceReverse η (H a d) c b

private theorem sum_inverse_mul {η : Matrix (Fin n) (Fin n) ℝ} (hη : η.IsSymm)
    (hdet : η.det ≠ 0) (b d : Fin n) : ∑ c, η⁻¹ c d * η c b = if d = b then 1 else 0 := by
  have h : (η⁻¹ * η) d b = (1 : Matrix (Fin n) (Fin n) ℝ) d b := by
    rw [Matrix.nonsing_inv_mul _ hdet.isUnit]
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun c _ => by rw [hη.inv.apply d c]

/-- `∂_a V_b` splits into `∂_b ∂^e h_ea` and `-½ ∂_a ∂_b tr h`. -/
private theorem derivDivergence_eq {η : Matrix (Fin n) (Fin n) ℝ} (hη : η.IsSymm)
    (hdet : η.det ≠ 0) (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) :
    derivDivergence η H = (Matrix.of fun b d => ∑ a, ∑ e, η⁻¹ a e * H b a e d)
      - (1 / 2 : ℝ) • Matrix.of fun a b => (η⁻¹ * H a b).trace := by
  set P : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun b d => ∑ a, ∑ e, η⁻¹ a e * H b a e d with hP
  set T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => (η⁻¹ * H a b).trace with hT
  have hi : ∀ a e, η⁻¹ a e = η⁻¹ e a := fun a e => hη.inv.apply e a
  ext a b
  have h1 : ∑ c, ∑ d, η⁻¹ c d * H a d c b = P a b := by
    simp only [hP, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [hi d c]
  have h2 : ∑ c, ∑ d, η⁻¹ c d * (T a d / 2 * η c b) = T a b / 2 := by
    rw [Finset.sum_comm]
    have h3 : ∀ d, ∑ c, η⁻¹ c d * (T a d / 2 * η c b)
        = T a d / 2 * ∑ c, η⁻¹ c d * η c b := fun d => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp [h3, sum_inverse_mul hη hdet]
  have h4 : derivDivergence η H a b = ∑ c, ∑ d, η⁻¹ c d * H a d c b
      - ∑ c, ∑ d, η⁻¹ c d * (T a d / 2 * η c b) := by
    simp only [derivDivergence, Matrix.of_apply, traceReverse, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, hT]
  rw [h4, h1, h2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The linearized Ricci tensor in terms of the divergence of `h̄`**:
`R_ab = ½ (∂_a V_b + ∂_b V_a - □ h_ab)`. -/
theorem linRicci_eq_divergence {η : Matrix (Fin n) (Fin n) ℝ} (hη : η.IsSymm)
    (hdet : η.det ≠ 0) {H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hH : ∀ a b, H a b = H b a) (hH' : ∀ a b, (H a b).IsSymm) :
    linRicci η H = (1 / 2 : ℝ) • (derivDivergence η H + (derivDivergence η H)ᵀ
      - waveOfSecondDeriv η H) := by
  set P : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun b d => ∑ a, ∑ e, η⁻¹ a e * H b a e d with hP
  set T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => (η⁻¹ * H a b).trace with hT
  set B := waveOfSecondDeriv η H with hB
  set D := derivDivergence η H with hD
  have hi : ∀ a e, η⁻¹ a e = η⁻¹ e a := fun a e => hη.inv.apply e a
  have hDP : D = P - (1 / 2 : ℝ) • T := derivDivergence_eq hη hdet H
  have hTsymm : Tᵀ = T := by
    ext a b
    simp only [hT, Matrix.transpose_apply, Matrix.of_apply, hH a b]
  ext b d
  have h1 : linRicci η H b d
      = ∑ a, ∑ e, η⁻¹ a e * ((H b a e d + H e d b a - H e a b d - H b d e a) / 2) := by
    simp only [linRicci, linRiemann, Matrix.of_apply, Matrix.mul_apply, linRiemannLower]
  have h2 : ∑ a, ∑ e, η⁻¹ a e * H e d b a = P d b := by
    simp only [hP, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hi a e, hH e d, (hH' d e).apply b a]
  have h3 : ∑ a, ∑ e, η⁻¹ a e * H e a b d = B b d := by
    simp only [hB, waveOfSecondDeriv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
    rw [hH e a]
  have h4 : ∑ a, ∑ e, η⁻¹ a e * H b d e a = T b d := by
    simp only [hT, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h5 : linRicci η H b d = (P b d + P d b - B b d - T b d) / 2 := by
    have h6 : P b d = ∑ a, ∑ e, η⁻¹ a e * H b a e d := by simp only [hP, Matrix.of_apply]
    rw [h1, h6, ← h2, ← h3, ← h4]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by ring
  have hT' : T d b = T b d := by
    rw [← Matrix.transpose_apply T, hTsymm]
  rw [h5, hDP]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, hT']
  ring

/-- **The linearized Einstein tensor in terms of the divergence of `h̄`**:
`G_ab = ½ (∂_a V_b + ∂_b V_a - □ h̄_ab - η_ab η^cd ∂_c V_d)`. -/
theorem linEinstein_eq_divergence {η : Matrix (Fin n) (Fin n) ℝ} (hη : η.IsSymm)
    (hdet : η.det ≠ 0) {H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hH : ∀ a b, H a b = H b a) (hH' : ∀ a b, (H a b).IsSymm) :
    linEinstein η H = (1 / 2 : ℝ) • (derivDivergence η H + (derivDivergence η H)ᵀ
      - traceReverse η (waveOfSecondDeriv η H) - (η⁻¹ * derivDivergence η H).trace • η) := by
  set T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => (η⁻¹ * H a b).trace with hT
  set B := waveOfSecondDeriv η H with hB
  set D := derivDivergence η H with hD
  have hTsymm : Tᵀ = T := by
    ext a b
    simp only [hT, Matrix.transpose_apply, Matrix.of_apply, hH a b]
  have hric : linRicci η H = (1 / 2 : ℝ) • (D + Dᵀ - B) := linRicci_eq_divergence hη hdet hH hH'
  -- the traces
  have htr : (η⁻¹ * B).trace = (η⁻¹ * T).trace := by
    have h1 : (η⁻¹ * B).trace = ∑ c, ∑ d, η⁻¹ c d * T c d := by
      simp only [hB, waveOfSecondDeriv, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
        Matrix.trace_smul, smul_eq_mul, hT, Matrix.of_apply]
    have h2 : (η⁻¹ * T).trace = ∑ c, ∑ d, η⁻¹ c d * T c d := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      have h3 : T d c = T c d := by rw [← Matrix.transpose_apply T, hTsymm]
      rw [h3]
    rw [h1, h2]
  have htrD : (η⁻¹ * Dᵀ).trace = (η⁻¹ * D).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      hη.inv.eq, Matrix.trace_mul_comm]
  have hscalar : linScalar η H = (η⁻¹ * D).trace - (η⁻¹ * B).trace / 2 := by
    rw [linScalar, hric]
    simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_smul,
      Matrix.trace_sub, Matrix.trace_add, htrD, smul_eq_mul]
    ring
  rw [linEinstein, hscalar, hric, traceReverse]
  module

/-- Except in two dimensions, the linearized vacuum equation `G = 0` says `Ric = 0`. -/
theorem linEinstein_eq_zero_iff_linRicci_eq_zero {η : Matrix (Fin n) (Fin n) ℝ}
    (hdet : η.det ≠ 0) (hn : n ≠ 2) (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) :
    linEinstein η H = 0 ↔ linRicci η H = 0 := by
  constructor
  · intro h
    have htr : (η⁻¹ * linEinstein η H).trace = (1 - n / 2) * linScalar η H := by
      rw [linEinstein, Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet.isUnit,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, ← linScalar,
        smul_eq_mul]
      ring
    rw [h, Matrix.mul_zero, Matrix.trace_zero] at htr
    have hn' : (1 : ℝ) - n / 2 ≠ 0 := fun h0 => hn (by
      have h2 : (n : ℝ) = 2 := by linear_combination (-2 : ℝ) * h0
      exact_mod_cast h2)
    have h0 : linScalar η H = 0 := (mul_eq_zero.1 htr.symm).resolve_left hn'
    rwa [linEinstein, h0, zero_div, zero_smul, sub_zero] at h
  · intro h
    simp [linEinstein, linScalar, h]

/-- The perturbation `∂_a ξ_b + ∂_b ξ_a` of a gauge transformation. -/
noncomputable def gaugePerturbation (ξ : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => partialDeriv a (fun y => ξ y b) x + partialDeriv b (fun y => ξ y a) x

theorem gaugePerturbation_isSymm (ξ : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    (gaugePerturbation ξ x).IsSymm :=
  Matrix.IsSymm.ext fun a b => by simp only [gaugePerturbation, Matrix.of_apply, add_comm]

theorem smooth_gaugePerturbation {ξ : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hξ : SmoothVecAt ξ x) : SmoothMatrixAt (gaugePerturbation ξ) x := fun a b =>
  (contDiffAt_partialDeriv (hξ b)).add (contDiffAt_partialDeriv (hξ a))

/-- Third derivatives drop out of the linearized Riemann tensor of a gauge perturbation. -/
private theorem linRiemannLower_gauge {ξ : (Fin n → ℝ) → Fin n → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hξ : ∀ y ∈ U, SmoothVecAt ξ y) {x : Fin n → ℝ} (hx : x ∈ U)
    (a b c d : Fin n) :
    linRiemannLower (secondDeriv (gaugePerturbation ξ) x) a b c d = 0 := by
  set T : Fin n → Fin n → Fin n → Fin n → ℝ := fun p q r s =>
    partialDeriv p (partialDeriv q (partialDeriv r fun y => ξ y s)) x with hT
  have hsec : ∀ p q r s, secondDeriv (gaugePerturbation ξ) x p q r s
      = T p q r s + T p q s r := fun p q r s => by
    have h1 : ∀ y ∈ U, partialDeriv q (fun z => gaugePerturbation ξ z r s) y
        = partialDeriv q (partialDeriv r fun z => ξ z s) y
          + partialDeriv q (partialDeriv s fun z => ξ z r) y := fun y hy =>
      partialDeriv_add (differentiableAt_of_smooth (contDiffAt_partialDeriv (hξ y hy s)))
        (differentiableAt_of_smooth (contDiffAt_partialDeriv (hξ y hy r)))
    rw [secondDeriv_apply, partialDeriv_congr (Filter.eventually_of_mem (hU.mem_nhds hx) h1),
      partialDeriv_add (differentiableAt_of_smooth (contDiffAt_partialDeriv
        (contDiffAt_partialDeriv (hξ x hx s))))
      (differentiableAt_of_smooth (contDiffAt_partialDeriv
        (contDiffAt_partialDeriv (hξ x hx r))))]
  have h12 : ∀ p q r s, T p q r s = T q p r s := fun p q r s =>
    partialDeriv_comm_of_contDiffAt
      (contDiffAt_infty.1 (contDiffAt_partialDeriv (hξ x hx s)) 2) p q
  have h23 : ∀ p q r s, T p q r s = T p r q s := fun p q r s =>
    partialDeriv_congr (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
      partialDeriv_comm_of_contDiffAt (contDiffAt_infty.1 (hξ y hy s) 2) q r)
  have e1 : T b c d a = T b d c a := h23 b c d a
  have e2 : T a d c b = T a c d b := h23 a d c b
  have e3 : T b c a d = T a c b d := by rw [h23 b c a d, h12 b a c d, h23 a b c d]
  have e4 : T a d b c = T b d a c := by rw [h23 a d b c, h12 a b d c, h23 b a d c]
  rw [linRiemannLower, hsec, hsec, hsec, hsec, e1, e2, e3, e4]
  ring

namespace FlatPerturbation

variable (p : FlatPerturbation n) {x : Fin n → ℝ}

/-- **Gauge invariance**: `h ↦ h + ∂_a ξ_b + ∂_b ξ_a` does not change the linearized Riemann
tensor. -/
theorem linRiemannLower_add_gauge {ξ : (Fin n → ℝ) → Fin n → ℝ}
    (hξ : ∀ y ∈ p.domain, SmoothVecAt ξ y) (hx : x ∈ p.domain) (a b c d : Fin n) :
    linRiemannLower (secondDeriv (fun y => p.toFun y + gaugePerturbation ξ y) x) a b c d
      = linRiemannLower (secondDeriv p.toFun x) a b c d := by
  have hg : ∀ y ∈ p.domain, SmoothMatrixAt (gaugePerturbation ξ) y :=
    fun y hy => smooth_gaugePerturbation (hξ y hy)
  have hsum : ∀ i j, secondDeriv (fun y => p.toFun y + gaugePerturbation ξ y) x i j
      = secondDeriv p.toFun x i j + secondDeriv (gaugePerturbation ξ) x i j := fun i j => by
    have h1 : ∀ y ∈ p.domain, matrixDeriv j (fun z => p.toFun z + gaugePerturbation ξ z) y
        = matrixDeriv j p.toFun y + matrixDeriv j (gaugePerturbation ξ) y :=
      fun y hy => matrixDeriv_add (p.smooth y hy) (hg y hy)
    rw [secondDeriv, matrixDeriv_congr (Filter.eventually_of_mem
      (p.isOpen_domain.mem_nhds hx) h1), matrixDeriv_add (p.smooth x hx).matrixDeriv
      (hg x hx).matrixDeriv]
    simp only [secondDeriv]
  have h0 := linRiemannLower_gauge p.isOpen_domain hξ hx a b c d
  simp only [linRiemannLower, hsum, Matrix.add_apply] at h0 ⊢
  linear_combination h0

/-- **Gauge transformations are infinitesimal changes of coordinates**: under
`x ↦ x + ε ζ(x)` the metric `η + ε h` is pulled back to `η + ε (h + ∂_a ξ_b + ∂_b ξ_a)` to first
order, with `ξ = η ζ`. -/
theorem hasEntryDerivAt_pullback {ζ : (Fin n → ℝ) → Fin n → ℝ}
    (hd : ∀ a, DifferentiableAt ℝ (fun y => ζ y a) x) (hx : x ∈ p.domain) :
    HasEntryDerivAt
      (fun ε => (jacobian (fun z => z + ε • ζ z) x)ᵀ
        * (p.background + ε • p.toFun (x + ε • ζ x)) * jacobian (fun z => z + ε • ζ z) x)
      (p.toFun x + gaugePerturbation (fun y => p.background *ᵥ ζ y) x) 0 := by
  have hjac : ∀ ε : ℝ, jacobian (fun z => z + ε • ζ z) x = 1 + ε • jacobian ζ x := fun ε => by
    ext a b
    have h1 : DifferentiableAt ℝ (fun z : Fin n → ℝ => z a) x := by fun_prop
    have h2 : (fun z => (z + ε • ζ z) a) = fun z => z a + ε * ζ z a := by
      funext z
      simp
    simp only [jacobian, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h2, partialDeriv_add h1 ((hd a).const_mul ε), partialDeriv_coord,
      partialDeriv_const_mul ε (hd a), Matrix.one_apply]
    simp only [Pi.single_apply]
  have hJ : HasEntryDerivAt (fun ε : ℝ => 1 + ε • jacobian ζ x) (jacobian ζ x) 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (jacobian ζ x a b)).const_add
      ((1 : Matrix (Fin n) (Fin n) ℝ) a b)
  have hJT : HasEntryDerivAt (fun ε : ℝ => (1 + ε • jacobian ζ x)ᵀ) (jacobian ζ x)ᵀ 0 :=
    fun a b => hJ b a
  have hg : HasEntryDerivAt (fun ε : ℝ => p.background + ε • p.toFun (x + ε • ζ x))
      (p.toFun x) 0 := fun a b => by
    have hcurve : HasDerivAt (fun ε : ℝ => x + ε • ζ x) (ζ x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ζ x)).const_add x
    have hq : DifferentiableAt ℝ (fun ε : ℝ => p.toFun (x + ε • ζ x) a b) 0 := by
      have h1 : DifferentiableAt ℝ (fun y => p.toFun y a b) (x + (0 : ℝ) • ζ x) := by
        rw [zero_smul, add_zero]
        exact differentiableAt_of_smooth (p.smooth x hx a b)
      exact h1.comp (0 : ℝ) hcurve.differentiableAt
    have h := ((hasDerivAt_id (0 : ℝ)).fun_mul hq.hasDerivAt).const_add (p.background a b)
    simpa using h
  simp only [hjac]
  have h := (hJT.mul hg).mul hJ
  refine fun a b => (h a b).congr_deriv ?_
  have hlow : ∀ i j, partialDeriv i (fun y => (p.background *ᵥ ζ y) j) x
      = (p.background * jacobian ζ x) j i := fun i j => by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, jacobian, Matrix.of_apply]
    rw [partialDeriv_sum (f := fun k y => p.background j k * ζ y k)
      fun k _ => (hd k).const_mul _]
    exact Finset.sum_congr rfl fun k _ => partialDeriv_const_mul _ (hd k)
  have hsymm : (jacobian ζ x)ᵀ * p.background = (p.background * jacobian ζ x)ᵀ := by
    rw [Matrix.transpose_mul, p.background_isSymm.eq]
  have hgauge : gaugePerturbation (fun y => p.background *ᵥ ζ y) x
      = (jacobian ζ x)ᵀ * p.background + p.background * jacobian ζ x := by
    ext i j
    rw [hsymm]
    simp only [gaugePerturbation, Matrix.of_apply, Matrix.add_apply, Matrix.transpose_apply,
      hlow]
  simp only [zero_smul, add_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hgauge]
  simp only [Matrix.add_apply]
  ring

/-- `V_b = η^cd ∂_d h̄_cb`, the divergence of the trace-reversed perturbation. -/
noncomputable def lorenzVector (x : Fin n → ℝ) (b : Fin n) : ℝ :=
  ∑ c, ∑ d, p.background⁻¹ c d
    * partialDeriv d (fun y => traceReverse p.background (p.toFun y) c b) x

private theorem partialDeriv_traceReverse (hx : x ∈ p.domain) (e c b : Fin n) :
    partialDeriv e (fun y => traceReverse p.background (p.toFun y) c b) x
      = traceReverse p.background (matrixDeriv e p.toFun x) c b := by
  rw [← matrixDeriv_apply, matrixDeriv_traceReverse fun i j =>
    differentiableAt_of_smooth (p.smooth x hx i j)]

/-- The derivative of `V` is `derivDivergence` of the second derivatives of `h`. -/
theorem partialDeriv_lorenzVector (hx : x ∈ p.domain) (a b : Fin n) :
    partialDeriv a (fun y => p.lorenzVector y b) x
      = derivDivergence p.background (secondDeriv p.toFun x) a b := by
  have hd : ∀ d c, DifferentiableAt ℝ
      (fun y => traceReverse p.background (matrixDeriv d p.toFun y) c b) x := fun d c => by
    have h : ∀ i j, DifferentiableAt ℝ (fun y => matrixDeriv d p.toFun y i j) x :=
      fun i j => differentiableAt_of_smooth ((p.smooth x hx).matrixDeriv i j)
    simp only [traceReverse, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
      Matrix.diag, Matrix.mul_apply]
    have htr : DifferentiableAt ℝ
        (fun y => ∑ i, ∑ j, p.background⁻¹ i j * matrixDeriv d p.toFun y j i) x :=
      DifferentiableAt.fun_sum fun i _ =>
        DifferentiableAt.fun_sum fun j _ => (h j i).const_mul _
    have hc := h c b
    fun_prop
  have hV : (fun y => p.lorenzVector y b) =ᶠ[𝓝 x] fun y => ∑ c, ∑ d,
      p.background⁻¹ c d * traceReverse p.background (matrixDeriv d p.toFun y) c b := by
    filter_upwards [p.isOpen_domain.mem_nhds hx] with y hy
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
      rw [p.partialDeriv_traceReverse hy]
  -- the derivative of the trace reversal of `∂_d h`
  have hsec : ∀ d c, partialDeriv a
      (fun y => traceReverse p.background (matrixDeriv d p.toFun y) c b) x
      = traceReverse p.background (secondDeriv p.toFun x a d) c b := fun d c => by
    let q : FlatPerturbation n :=
      { p with
        toFun := matrixDeriv d p.toFun
        smooth := fun y hy => (p.smooth y hy).matrixDeriv
        isSymm := fun y hy => Matrix.IsSymm.ext fun i j => by
          refine partialDeriv_congr ?_
          filter_upwards [p.isOpen_domain.mem_nhds hy] with z hz
          exact (p.isSymm z hz).apply i j }
    exact q.partialDeriv_traceReverse hx a c b
  have hinner : ∀ c, DifferentiableAt ℝ (fun y => ∑ d,
      p.background⁻¹ c d * traceReverse p.background (matrixDeriv d p.toFun y) c b) x :=
    fun c => DifferentiableAt.fun_sum fun d _ => (hd d c).const_mul _
  rw [partialDeriv_congr hV, partialDeriv_sum (f := fun c y => ∑ d,
    p.background⁻¹ c d * traceReverse p.background (matrixDeriv d p.toFun y) c b)
    fun c _ => hinner c]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [partialDeriv_sum (f := fun d y =>
    p.background⁻¹ c d * traceReverse p.background (matrixDeriv d p.toFun y) c b)
    fun d _ => (hd d c).const_mul _]
  exact Finset.sum_congr rfl fun d _ => by rw [partialDeriv_const_mul _ (hd d c), hsec]

/-- **The Lorenz gauge**: where `∂^a h̄_ab = 0` near `x`, the linearized Einstein tensor is
`G_ab = -½ □ h̄_ab`. -/
theorem linEinstein_of_lorenzGauge (hx : x ∈ p.domain)
    (hgauge : ∀ᶠ y in 𝓝 x, ∀ b, p.lorenzVector y b = 0) :
    linEinstein p.background (secondDeriv p.toFun x)
      = -(1 / 2 : ℝ) • traceReverse p.background
          (waveOfSecondDeriv p.background (secondDeriv p.toFun x)) := by
  have h0 : derivDivergence p.background (secondDeriv p.toFun x) = 0 := by
    ext a b
    have h : (fun y => p.lorenzVector y b) =ᶠ[𝓝 x] fun _ => 0 := hgauge.mono fun y hy => hy b
    rw [← p.partialDeriv_lorenzVector hx, partialDeriv_congr h, partialDeriv_const,
      Matrix.zero_apply]
  have hsymm : ∀ a b, (secondDeriv p.toFun x a b).IsSymm := fun a b =>
    Matrix.IsSymm.ext fun c d => p.secondDeriv_apply_comm hx a b d c
  rw [linEinstein_eq_divergence p.background_isSymm p.background_det_ne_zero
    (p.secondDeriv_comm hx) hsymm, h0]
  simp only [Matrix.transpose_zero, add_zero, zero_sub, Matrix.mul_zero, Matrix.trace_zero,
    zero_smul, sub_zero]
  module

end FlatPerturbation

end PhysicsMath.Mathematics.PseudoRiemannian
