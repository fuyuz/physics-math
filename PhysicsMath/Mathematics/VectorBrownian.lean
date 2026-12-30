module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Algebra.Order.Chebyshev
public import PhysicsMath.Mathematics.BrownianMotionExistence
public import PhysicsMath.Mathematics.DrivenEquation
public import PhysicsMath.Mathematics.WienerIntegral

/-!
# Vectors of independent Brownian motions, and equations with additive noise

A `k`-dimensional Brownian motion is a family of `k` independent Brownian motions. Its increments
are independent of its past, and their moments scale with the square root of the time. An equation
`dY = b(Y) dt + L dW` with a Lipschitz field `b` and a constant linear map `L` is solved for each
path separately (`DrivenEquation.lean`); no stochastic integral is needed. Its solution at time `t`
is independent of the increments after `t`, if the initial value is independent of the noise. Pure
probability; no physical assumption is used.

## Main definitions
- `IsVectorBrownian W P`: the components of `W` are independent Brownian motions
- `noisePath L W ω`: the path `s ↦ L (W s ω)`
- `sdeSolution b L W y₀`: the solution of `Y(t) = y₀ + ∫₀ᵗ b(Y) + L W(t)`

## Main results
- `exists_vectorBrownian`: such a process exists
- `IsVectorBrownian.hasLaw_recursion`: a recursion driven by the increments keeps an invariant
  distribution
- `IsVectorBrownian.indepFun_prod_increment`: the increments after `t` are independent of the path
  up to `t` and of anything that is independent of the whole path
- `IsVectorBrownian.indepFun_sdeSolution_increment`: the same for the solution at time `t`
- `IsVectorBrownian.integral_increment_mul`: `E ΔWᵢ ΔWⱼ = h δᵢⱼ`
- `IsVectorBrownian.integral_sum_abs_increment_pow_le`: `E (∑ |ΔWᵢ|)ᵖ ≤ C √hᵖ`

## References
- P. Mörters, Y. Peres, *Brownian Motion*, Theorem 1.3 and §2
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PhysicsMath.Mathematics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {k : ℕ}

/-- **A `k`-dimensional Brownian motion**: the components are independent Brownian motions. Each
value is measurable, every path is continuous and every path starts at `0`. -/
structure IsVectorBrownian (W : ℝ≥0 → Ω → Fin k → ℝ) (P : Measure Ω) : Prop where
  preBrownian : ∀ i, IsPreBrownianReal (fun t ω => W t ω i) P
  independent : iIndepFun (fun i ω t => W t ω i) P
  measurable : ∀ t, Measurable (W t)
  continuous : ∀ ω, Continuous (W · ω)
  start : ∀ ω, W 0 ω = 0

/-- **Vector Brownian motion exists** in every dimension. -/
theorem exists_vectorBrownian (k : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → Fin k → ℝ),
      IsProbabilityMeasure P ∧ IsVectorBrownian W P := by
  obtain ⟨Ω, _, P, B, hP, hB, hm, hc, h0⟩ := exists_brownian
  set Q : Measure (Fin k → Ω) := Measure.pi fun _ => P with hQ
  have hpath : Measurable fun ω t => B t ω := Measurable.of_eval hm
  refine ⟨Fin k → Ω, inferInstance, Q, fun t ω i => B t (ω i), inferInstance, fun i => ?_, ?_,
    fun t => Measurable.of_eval fun i => (hm t).comp (measurable_pi_apply i),
    fun ω => continuous_pi fun i => hc (ω i), fun ω => funext fun i => h0 (ω i)⟩
  · have hev : MeasurePreserving (fun ω : Fin k → Ω => ω i) Q P :=
      measurePreserving_eval (fun _ => P) i
    exact ⟨fun I => (hB.toIsPreBrownianReal.hasLaw I).comp hev.hasLaw⟩
  · exact iIndepFun_pi (μ := fun _ : Fin k => P) (X := fun _ ω t => B t ω)
      fun _ => hpath.aemeasurable

/-- If the pairs `(Xᵢ, Yᵢ)` are independent of each other and `Xᵢ` is independent of `Yᵢ`, then the
family `X` is independent of the family `Y`. -/
theorem indepFun_pi_of_iIndepFun_prodMk [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {X : ι → Ω → α} {Y : ι → Ω → β} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (h : iIndepFun (fun i ω => (X i ω, Y i ω)) P) (hXY : ∀ i, IndepFun (X i) (Y i) P) :
    IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) P := by
  have hXi : iIndepFun X P := h.comp (fun _ => Prod.fst) fun _ => measurable_fst
  have hYi : iIndepFun Y P := h.comp (fun _ => Prod.snd) fun _ => measurable_snd
  have hXm : Measurable fun ω i => X i ω := Measurable.of_eval hX
  have hYm : Measurable fun ω i => Y i ω := Measurable.of_eval hY
  have (i : ι) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).2 inferInstance
  have (i : ι) : IsProbabilityMeasure (P.map (Y i)) :=
    (Measure.isProbabilityMeasure_map_iff (hY i).aemeasurable).2 inferInstance
  rw [indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable,
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).1 hXi,
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hY i).aemeasurable).1 hYi]
  have hpair := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((hX i).prodMk (hY i)).aemeasurable)).1 h
  have hprod : (fun i => P.map fun ω => (X i ω, Y i ω))
      = fun i => (P.map (X i)).prod (P.map (Y i)) := by
    funext i
    exact (indepFun_iff_map_prod_eq_prod_map_map (hX i).aemeasurable (hY i).aemeasurable).1 (hXY i)
  rw [hprod] at hpair
  have hmp := measurePreserving_arrowProdEquivProdArrow α β ι (fun i => P.map (X i))
    (fun i => P.map (Y i))
  rw [← hmp.map_eq, ← hpair, Measure.map_map hmp.measurable
    (Measurable.of_eval fun i => (hX i).prodMk (hY i))]
  rfl

namespace IsVectorBrownian

variable {W : ℝ≥0 → Ω → Fin k → ℝ} (hW : IsVectorBrownian W P)

include hW

theorem isProbabilityMeasure : IsProbabilityMeasure P :=
  hW.independent.isProbabilityMeasure

theorem measurable_eval (t : ℝ≥0) (i : Fin k) : Measurable fun ω => W t ω i :=
  (measurable_pi_apply i).comp (hW.measurable t)

theorem measurable_increment (t h : ℝ≥0) : Measurable fun ω => W (t + h) ω - W t ω :=
  (hW.measurable _).sub (hW.measurable _)

/-- The increments after `t` are independent of the path up to `t`. -/
theorem indepFun_past_increment (t h : ℝ≥0) :
    IndepFun (fun ω (s : Iic t) => W s ω) (fun ω => W (t + h) ω - W t ω) P := by
  have := hW.isProbabilityMeasure
  set X : Fin k → Ω → (Iic t → ℝ) := fun i ω s => W s ω i with hX
  set Y : Fin k → Ω → (ℝ≥0 → ℝ) := fun i ω s => W (t + s) ω i - W t ω i with hY
  have hXm : ∀ i, Measurable (X i) := fun i => Measurable.of_eval fun s => hW.measurable_eval _ i
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    Measurable.of_eval fun s => (hW.measurable_eval _ i).sub (hW.measurable_eval _ i)
  have hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P := by
    refine hW.independent.comp (fun _ (p : ℝ≥0 → ℝ) =>
      (fun s : Iic t => p s, fun s => p (t + s) - p t)) fun _ => ?_
    exact (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hXY : ∀ i, IndepFun (X i) (Y i) P := fun i =>
    ((hW.preBrownian i).indepFun_shift t).symm
  have hpi := indepFun_pi_of_iIndepFun_prodMk hXm hYm hind hXY
  exact hpi.comp (φ := fun (x : Fin k → Iic t → ℝ) (s : Iic t) (i : Fin k) => x i s)
    (ψ := fun (y : Fin k → ℝ≥0 → ℝ) (i : Fin k) => y i h)
    (Measurable.of_eval fun s => Measurable.of_eval fun i =>
      (measurable_pi_apply s).comp (measurable_pi_apply i))
    (Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply i))

/-- The increments after `t` are independent of the pair formed by the path up to `t` and by
anything that is independent of the whole path. -/
theorem indepFun_prod_increment {α : Type*} [MeasurableSpace α] {X : Ω → α} (hX : AEMeasurable X P)
    (hind : IndepFun X (fun ω t => W t ω) P) (t h : ℝ≥0) :
    IndepFun (fun ω => (X ω, fun s : Iic t => W s ω)) (fun ω => W (t + h) ω - W t ω) P := by
  have := hW.isProbabilityMeasure
  set past : (ℝ≥0 → Fin k → ℝ) → (Iic t → Fin k → ℝ) := fun p s => p s with hpast
  set incr : (ℝ≥0 → Fin k → ℝ) → (Fin k → ℝ) := fun p => p (t + h) - p t with hincr
  have hpm : Measurable past := Measurable.of_eval fun _ => measurable_pi_apply _
  have him : Measurable incr := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hWm : Measurable fun ω t => W t ω := Measurable.of_eval hW.measurable
  have hP : Measurable fun ω (s : Iic t) => W s ω := hpm.comp hWm
  have hI : Measurable fun ω => W (t + h) ω - W t ω := him.comp hWm
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hX hWm.aemeasurable).1 hind
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hP.aemeasurable hI.aemeasurable).1
    (hW.indepFun_past_increment t h)
  have h3 : P.map (fun ω => (X ω, fun s : Iic t => W s ω))
      = (P.map X).prod (P.map fun ω (s : Iic t) => W s ω) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX hP.aemeasurable).1
      (hind.comp measurable_id hpm)
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω (s : Iic t) => W s ω) :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω => W (t + h) ω - W t ω) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω t => W t ω) :=
    (Measure.isProbabilityMeasure_map_iff hWm.aemeasurable).2 inferInstance
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hP.aemeasurable) hI.aemeasurable, h3]
  -- The law of the three together is the product of the three laws.
  have h4 : P.map (fun ω => ((X ω, fun s : Iic t => W s ω), W (t + h) ω - W t ω))
      = ((P.map X).prod (P.map fun ω t => W t ω)).map
        (fun q => ((q.1, past q.2), incr q.2)) := by
    rw [← h1, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.prodMk hWm.aemeasurable)]
    rfl
  have h5 : (P.map fun ω t => W t ω).map (fun p => (past p, incr p))
      = (P.map fun ω (s : Iic t) => W s ω).prod (P.map fun ω => W (t + h) ω - W t ω) := by
    rw [← h2, Measure.map_map (hpm.prodMk him) hWm]
    rfl
  have h6 : (fun q : α × (ℝ≥0 → Fin k → ℝ) => ((q.1, past q.2), incr q.2))
      = MeasurableEquiv.prodAssoc.symm ∘ Prod.map id (fun p => (past p, incr p)) := rfl
  have h7 := (measurePreserving_prodAssoc (P.map X) (P.map fun ω (s : Iic t) => W s ω)
    (P.map fun ω => W (t + h) ω - W t ω)).symm MeasurableEquiv.prodAssoc
  rw [h4, h6, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
    (measurable_id.prodMap (hpm.prodMk him)),
    ← Measure.map_prod_map _ _ measurable_id (hpm.prodMk him), Measure.map_id, h5]
  exact h7.map_eq

/-! ### The moments of the increments -/

theorem hasLaw_increment (t h : ℝ≥0) (i : Fin k) :
    HasLaw (fun ω => W (t + h) ω i - W t ω i) (gaussianReal 0 h) P := by
  have h1 := (hW.preBrownian i).hasLaw_sub (t + h) t
  have h2 : nnDist ((t + h : ℝ≥0) : ℝ) (t : ℝ) = h := by
    refine NNReal.eq ?_
    rw [coe_nnDist, Real.dist_eq, NNReal.coe_add, add_sub_cancel_left]
    exact NNReal.abs_eq h
  rw [show nnDist ((t + h : ℝ≥0).val) t.val = h from h2] at h1
  exact h1

theorem integral_increment (t h : ℝ≥0) (i : Fin k) : ∫ ω, (W (t + h) ω i - W t ω i) ∂P = 0 := by
  rw [(hW.hasLaw_increment t h i).integral_eq, integral_id_gaussianReal]

theorem memLp_increment (t h : ℝ≥0) (i : Fin k) (p : ℝ≥0) :
    MemLp (fun ω => W (t + h) ω i - W t ω i) p P := by
  have h1 := hW.hasLaw_increment t h i
  have h2 := memLp_id_gaussianReal (μ := 0) (v := h) p
  rw [← h1.map_eq] at h2
  exact (memLp_map_measure_iff aestronglyMeasurable_id h1.aemeasurable).1 h2

/-- The increment of vector Brownian motion over a time `h` is a Gaussian vector with independent
components of variance `h`. -/
theorem hasLaw_increment_pi (t h : ℝ≥0) :
    HasLaw (fun ω => W (t + h) ω - W t ω) (Measure.pi fun _ => gaussianReal 0 h) P := by
  have := hW.isProbabilityMeasure
  have hm : Measurable fun ω => W (t + h) ω - W t ω := (hW.measurable _).sub (hW.measurable _)
  have hi : iIndepFun (fun i ω => (W (t + h) ω - W t ω) i) P :=
    hW.independent.comp (fun _ (p : ℝ≥0 → ℝ) => p (t + h) - p t)
      fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hmi : ∀ i, AEMeasurable (fun ω => (W (t + h) ω - W t ω) i) P := fun i =>
    ((measurable_pi_apply i).comp hm).aemeasurable
  refine ⟨hm.aemeasurable, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmi).1 hi]
  congr 1
  exact funext fun i => (hW.hasLaw_increment _ _ i).map_eq

/-- **A recursion driven by the increments keeps an invariant distribution**: let
`Z (n+1) = f (Z n, W ((n+1) h) - W (n h))`, with `Z 0` independent of `W` and of the law `μ`, and
let `f` map the product of `μ` and the law of an increment to `μ`. Then every `Z n` has the law
`μ`. -/
theorem hasLaw_recursion {α : Type*} [MeasurableSpace α] {μ : Measure α} (h : ℝ≥0)
    {f : α × (Fin k → ℝ) → α}
    (hf : MeasurePreserving f (μ.prod (Measure.pi fun _ => gaussianReal 0 h)) μ)
    {Z : ℕ → Ω → α} (h0 : HasLaw (Z 0) μ P) (hind : IndepFun (Z 0) (fun ω t => W t ω) P)
    (hZ : ∀ n ω, Z (n + 1) ω = f (Z n ω, W (n * h + h) ω - W (n * h) ω)) (n : ℕ) :
    HasLaw (Z n) μ P := by
  have := hW.isProbabilityMeasure
  -- `Z n` depends only on the initial value and on the path up to time `n h`
  have hdep : ∀ n : ℕ, ∃ Ψ : α × (Iic ((n : ℝ≥0) * h) → Fin k → ℝ) → α,
      Measurable Ψ ∧ ∀ ω, Z n ω = Ψ (Z 0 ω, fun s => W s ω) := by
    intro n
    induction n with
    | zero => exact ⟨Prod.fst, measurable_fst, fun ω => rfl⟩
    | succ n ih =>
      obtain ⟨Ψ, hΨ, hrep⟩ := ih
      have hle : (n : ℝ≥0) * h ≤ ((n + 1 : ℕ) : ℝ≥0) * h := by
        gcongr
        exact n.le_succ
      have hle' : (n : ℝ≥0) * h + h ≤ ((n + 1 : ℕ) : ℝ≥0) * h := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      set r : (Iic (((n + 1 : ℕ) : ℝ≥0) * h) → Fin k → ℝ) → (Iic ((n : ℝ≥0) * h) → Fin k → ℝ) :=
        fun p s => p ⟨s.1, le_trans s.2 hle⟩ with hr
      have hrm : Measurable r := Measurable.of_eval fun _ => measurable_pi_apply _
      refine ⟨fun q => f (Ψ (q.1, r q.2), q.2 ⟨_, hle'⟩ - q.2 ⟨_, hle⟩), ?_, fun ω => ?_⟩
      · refine hf.measurable.comp (Measurable.prodMk ?_ ?_)
        · exact hΨ.comp (measurable_fst.prodMk (hrm.comp measurable_snd))
        · exact ((measurable_pi_apply _).comp measurable_snd).sub
            ((measurable_pi_apply _).comp measurable_snd)
      · rw [hZ, hrep]
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨Ψ, hΨ, hrep⟩ := hdep n
    set Δ : Ω → Fin k → ℝ := fun ω => W (n * h + h) ω - W (n * h) ω with hΔ
    have hindn : IndepFun (Z n) Δ P := by
      have h1 := (hW.indepFun_prod_increment h0.aemeasurable hind (n * h) h).comp hΨ measurable_id
      rwa [show Z n = Ψ ∘ fun ω => (Z 0 ω, fun s : Iic ((n : ℝ≥0) * h) => W s ω) from
        funext hrep]
    have hΔlaw : HasLaw Δ (Measure.pi fun _ => gaussianReal 0 h) P := hW.hasLaw_increment_pi _ _
    have hjoint : HasLaw (fun ω => (Z n ω, Δ ω))
        (μ.prod (Measure.pi fun _ => gaussianReal 0 h)) P := by
      refine ⟨ih.aemeasurable.prodMk hΔlaw.aemeasurable, ?_⟩
      rw [(indepFun_iff_map_prod_eq_prod_map_map ih.aemeasurable hΔlaw.aemeasurable).1 hindn,
        ih.map_eq, hΔlaw.map_eq]
    have hstep : HasLaw f μ (μ.prod (Measure.pi fun _ => gaussianReal 0 h)) :=
      ⟨hf.measurable.aemeasurable, hf.map_eq⟩
    exact (hstep.comp hjoint).congr (ae_of_all _ fun ω => hZ n ω)

/-- `E ΔWᵢ ΔWⱼ = h δᵢⱼ`. -/
theorem integral_increment_mul (t h : ℝ≥0) (i j : Fin k) :
    ∫ ω, (W (t + h) ω i - W t ω i) * (W (t + h) ω j - W t ω j) ∂P
        = if i = j then (h : ℝ) else 0 := by
  have := hW.isProbabilityMeasure
  split_ifs with hij
  · subst hij
    have h1 := hW.hasLaw_increment t h i
    simp only [← sq]
    rw [← variance_of_integral_eq_zero h1.aemeasurable (hW.integral_increment t h i),
      h1.variance_eq, variance_id_gaussianReal]
  · have h1 : IndepFun (fun ω => W (t + h) ω i - W t ω i) (fun ω => W (t + h) ω j - W t ω j) P :=
      (hW.independent.indepFun hij).comp (φ := fun p : ℝ≥0 → ℝ => p (t + h) - p t)
        (ψ := fun p : ℝ≥0 → ℝ => p (t + h) - p t)
        ((measurable_pi_apply _).sub (measurable_pi_apply _))
        ((measurable_pi_apply _).sub (measurable_pi_apply _))
    rw [h1.integral_fun_mul_eq_mul_integral
        (hW.hasLaw_increment t h i).aemeasurable.aestronglyMeasurable
      (hW.hasLaw_increment t h j).aemeasurable.aestronglyMeasurable, hW.integral_increment,
      zero_mul]

/-- The sum `∑ |ΔWᵢ|` of the absolute values of the increments over `[t, t + h]`. -/
noncomputable def incrementSize (W : ℝ≥0 → Ω → Fin k → ℝ) (t h : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, |W (t + h) ω i - W t ω i|

omit hW in
theorem incrementSize_nonneg (t h : ℝ≥0) (ω : Ω) : 0 ≤ incrementSize W t h ω :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem integrable_incrementSize_pow (t h : ℝ≥0) (p : ℕ) :
    Integrable (fun ω => incrementSize W t h ω ^ p) P := by
  have := hW.isProbabilityMeasure
  have h1 : MemLp (incrementSize W t h) (p : ℝ≥0) P :=
    memLp_finsetSum _ fun i _ => (hW.memLp_increment t h i _).abs
  have h2 := h1.integrable_norm_pow'
  refine h2.congr (ae_of_all _ fun ω => ?_)
  simp [Real.norm_of_nonneg (incrementSize_nonneg t h ω)]

/-- **The moments of the increments** scale with the square root of the time:
`E (∑ |ΔWᵢ|)ᵖ ≤ C √hᵖ`. -/
theorem integral_sum_abs_increment_pow_le (p : ℕ) : ∃ C, 0 ≤ C ∧ ∀ t h : ℝ≥0,
    ∫ ω, incrementSize W t h ω ^ (p + 1) ∂P ≤ C * √(h : ℝ) ^ (p + 1) := by
  have := hW.isProbabilityMeasure
  set M := ∫ x, |x| ^ (p + 1) ∂gaussianReal 0 1 with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => by positivity
  refine ⟨(k : ℝ) ^ p * (k * M), by positivity, fun t h => ?_⟩
  have hmom : ∀ i, ∫ ω, |W (t + h) ω i - W t ω i| ^ (p + 1) ∂P = √(h : ℝ) ^ (p + 1) * M := by
    intro i
    have h1 := hW.hasLaw_increment t h i
    have h2 : HasLaw (fun x => √(h : ℝ) * x) (gaussianReal 0 h) (gaussianReal 0 1) := by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      rw [mul_one]
      refine NNReal.eq ?_
      rw [NNReal.coe_mk]
      exact Real.sq_sqrt h.coe_nonneg
    have h3 := h1.integral_comp (f := fun x => |x| ^ (p + 1))
      (by exact (by fun_prop : Continuous fun x : ℝ => |x| ^ (p + 1)).aestronglyMeasurable)
    have h4 := h2.integral_comp (f := fun x => |x| ^ (p + 1))
      (by exact (by fun_prop : Continuous fun x : ℝ => |x| ^ (p + 1)).aestronglyMeasurable)
    simp only [Function.comp_def] at h3 h4
    rw [h3, ← h4, hM, ← integral_const_mul]
    congr 1
    funext x
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  have hi : ∀ i, Integrable (fun ω => |W (t + h) ω i - W t ω i| ^ (p + 1)) P := by
    intro i
    have := (hW.memLp_increment t h i (p + 1 : ℕ)).integrable_norm_pow'
    simpa only [Real.norm_eq_abs] using this
  have hle : ∀ ω, incrementSize W t h ω ^ (p + 1)
      ≤ (k : ℝ) ^ p * ∑ i, |W (t + h) ω i - W t ω i| ^ (p + 1) := by
    intro ω
    have := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
      (f := fun i => |W (t + h) ω i - W t ω i|) (fun i _ => abs_nonneg _) p
    simpa [incrementSize] using this
  refine (integral_mono (hW.integrable_incrementSize_pow t h _)
    ((integrable_finsetSum _ fun i _ => hi i).const_mul _) hle).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  simp only [hmom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end IsVectorBrownian

/-! ### Equations with additive noise -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The path `s ↦ L (W s ω)` of the noise; negative times are not used. -/
def noisePath (L : (Fin k → ℝ) →L[ℝ] E) (W : ℝ≥0 → Ω → Fin k → ℝ) (ω : Ω) (s : ℝ) : E :=
  L (W s.toNNReal ω)

/-- **The solution of `dY = b(Y) dt + L dW`** with the initial value `y₀`, path by path:
`Y(t) = y₀ + ∫₀ᵗ b(Y) + L W(t)`. -/
noncomputable def sdeSolution (b : E → E) (L : (Fin k → ℝ) →L[ℝ] E) (W : ℝ≥0 → Ω → Fin k → ℝ)
    (y₀ : Ω → E) (t : ℝ) (ω : Ω) : E :=
  drivenSolution b (noisePath L W ω) (y₀ ω) t

variable {W : ℝ≥0 → Ω → Fin k → ℝ} {b : E → E} {K : ℝ≥0} {L : (Fin k → ℝ) →L[ℝ] E} {y₀ : Ω → E}

namespace IsVectorBrownian

variable (hW : IsVectorBrownian W P)

include hW

theorem continuous_noisePath (L : (Fin k → ℝ) →L[ℝ] E) (ω : Ω) :
    Continuous (noisePath L W ω) :=
  L.continuous.comp ((hW.continuous ω).comp continuous_real_toNNReal)

theorem noisePath_zero (L : (Fin k → ℝ) →L[ℝ] E) (ω : Ω) : noisePath L W ω 0 = 0 := by
  simp [noisePath, hW.start]

variable [FiniteDimensional ℝ E]

theorem isDrivenSolution_sdeSolution (hb : LipschitzWith K b) (ω : Ω) :
    IsDrivenSolution b (noisePath L W ω) (y₀ ω) (fun t => sdeSolution b L W y₀ t ω) :=
  isDrivenSolution_drivenSolution hb (hW.continuous_noisePath L ω) _

theorem continuous_sdeSolution (hb : LipschitzWith K b) (ω : Ω) :
    Continuous fun t => sdeSolution b L W y₀ t ω :=
  continuous_drivenSolution hb (hW.continuous_noisePath L ω) _

theorem sdeSolution_zero (hb : LipschitzWith K b) (ω : Ω) : sdeSolution b L W y₀ 0 ω = y₀ ω := by
  rw [(hW.isDrivenSolution_sdeSolution hb ω).eq 0 le_rfl, hW.noisePath_zero]
  simp

variable [MeasurableSpace E] [BorelSpace E]

/-- The solution at time `t` is a measurable function of the initial value and of the noise up to
time `t`. -/
theorem exists_measurable_sdeSolution (hb : LipschitzWith K b) (L : (Fin k → ℝ) →L[ℝ] E)
    (t : ℝ≥0) : ∃ Φ : E × (Iic t → Fin k → ℝ) → E, Measurable Φ ∧ ∀ (y₀ : Ω → E) (ω : Ω),
      sdeSolution b L W y₀ t ω = Φ (y₀ ω, fun s => W s ω) := by
  obtain ⟨Φ, hΦ, h⟩ := exists_measurable_drivenSolution hb L t
  refine ⟨Φ, hΦ, fun y₀ ω => ?_⟩
  have := h (y₀ ω) (fun s => W s.toNNReal ω) ((hW.continuous ω).comp continuous_real_toNNReal)
  simp only [Real.toNNReal_coe] at this
  exact this

theorem aemeasurable_sdeSolution (hb : LipschitzWith K b) (hy : AEMeasurable y₀ P) {t : ℝ}
    (ht : 0 ≤ t) : AEMeasurable (sdeSolution b L W y₀ t) P := by
  lift t to ℝ≥0 using ht
  obtain ⟨Φ, hΦ, h⟩ := hW.exists_measurable_sdeSolution hb L t
  have : sdeSolution b L W y₀ t = fun ω => Φ (y₀ ω, fun s => W s ω) := funext (h y₀)
  rw [this]
  exact hΦ.comp_aemeasurable
    (hy.prodMk (Measurable.of_eval fun s => hW.measurable _).aemeasurable)

/-- **The solution at time `t` is independent of the increments after `t`.** -/
theorem indepFun_sdeSolution_increment (hb : LipschitzWith K b) (hy : AEMeasurable y₀ P)
    (hind : IndepFun y₀ (fun ω t => W t ω) P) (t h : ℝ≥0) :
    IndepFun (sdeSolution b L W y₀ t) (fun ω => W (t + h) ω - W t ω) P := by
  obtain ⟨Φ, hΦ, heq⟩ := hW.exists_measurable_sdeSolution hb L t
  have : sdeSolution b L W y₀ t = fun ω => Φ (y₀ ω, fun s => W s ω) := funext (heq y₀)
  rw [this]
  exact (hW.indepFun_prod_increment hy hind t h).comp hΦ measurable_id

end IsVectorBrownian

end PhysicsMath.Mathematics
