module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Mathematics.PlaneDerivatives

/-!
# Integrals over a cell of a periodic layer

Functions of `(t, x₁, x₂, x₃)` that are periodic in `x₁`, `x₂` with the periods `L₁`, `L₂`, and
their integrals over a horizontal cross-section `[0, L₁] × [0, L₂]` at the height `x₃` and over the
cell `[0, L₁] × [0, L₂] × [0, h]`. Pure analysis; no physical assumption is used.

## Main definitions
- `layerPoint t x y z`, `IsCellPeriodic L₁ L₂ f`
- `planeIntegral L₁ L₂ f t z`, `layerIntegral L₁ L₂ h f t`

## Main results
- `hasDerivAt_planeIntegral_height`, `hasDerivAt_planeIntegral_time`,
  `hasDerivAt_layerIntegral_time`: derivatives may be taken under the integrals
- `hasDerivAt_integral_mul_planeIntegral`: the same with a weight that depends on the height
- `planeIntegral_partialDeriv_one`, `planeIntegral_partialDeriv_two`: the integral of a horizontal
  derivative of a periodic function vanishes
- `layerIntegral_div`: the divergence theorem in the cell
- `integral_planeIntegral_eq_column`: an integral over a slab of the cell is the integral of the
  integrals over the columns
-/

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The point `(t, x, y, z)`. -/
def layerPoint (t x y z : ℝ) : Fin 4 → ℝ := ![t, x, y, z]

/-- `f` is periodic in `x₁` with the period `L₁` and in `x₂` with the period `L₂`. -/
def IsCellPeriodic {E : Type*} (L₁ L₂ : ℝ) (f : (Fin 4 → ℝ) → E) : Prop :=
  ∀ x, f (x + Pi.single 1 L₁) = f x ∧ f (x + Pi.single 2 L₂) = f x

/-- The integral of `f` over the cross-section `[0, L₁] × [0, L₂]` at the time `t` and the
height `z`. -/
noncomputable def planeIntegral (L₁ L₂ : ℝ) (f : (Fin 4 → ℝ) → ℝ) (t z : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, f (layerPoint t x y z)

/-- The integral of `f` over the cell `[0, L₁] × [0, L₂] × [0, h]` at the time `t`. -/
noncomputable def layerIntegral (L₁ L₂ h : ℝ) (f : (Fin 4 → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..h, planeIntegral L₁ L₂ f t z

variable {L₁ L₂ h t z : ℝ} {f g : (Fin 4 → ℝ) → ℝ}

theorem continuous_layerPoint {α : Type*} [TopologicalSpace α] {a b c d : α → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous fun p => layerPoint (a p) (b p) (c p) (d p) :=
  continuous_pi fun i => by
    fin_cases i <;> assumption

theorem layerPoint_apply_zero (t x y z : ℝ) : layerPoint t x y z 0 = t := rfl

theorem layerPoint_apply_three (t x y z : ℝ) : layerPoint t x y z 3 = z := rfl

/-- Every point is given by its four coordinates. -/
theorem layerPoint_eta (p : Fin 4 → ℝ) : layerPoint (p 0) (p 1) (p 2) (p 3) = p := by
  funext i
  fin_cases i <;> rfl

theorem hasDerivAt_layerPoint_time (t x y z : ℝ) :
    HasDerivAt (fun s => layerPoint s x y z) (Pi.single 0 1) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i <;> first
    | exact hasDerivAt_id' t
    | exact hasDerivAt_const t _

theorem hasDerivAt_layerPoint_one (t x y z : ℝ) :
    HasDerivAt (fun s => layerPoint t s y z) (Pi.single 1 1) x := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i <;> first
    | exact hasDerivAt_id' x
    | exact hasDerivAt_const x _

theorem hasDerivAt_layerPoint_two (t x y z : ℝ) :
    HasDerivAt (fun s => layerPoint t x s z) (Pi.single 2 1) y := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i <;> first
    | exact hasDerivAt_id' y
    | exact hasDerivAt_const y _

theorem hasDerivAt_layerPoint_three (t x y z : ℝ) :
    HasDerivAt (fun s => layerPoint t x y s) (Pi.single 3 1) z := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i <;> first
    | exact hasDerivAt_id' z
    | exact hasDerivAt_const z _

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : (Fin 4 → ℝ) → E}

theorem hasDerivAt_comp_time (hF : Differentiable ℝ F) (t x y z : ℝ) :
    HasDerivAt (fun s => F (layerPoint s x y z)) (partialDeriv 0 F (layerPoint t x y z)) t :=
  (hF _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_layerPoint_time t x y z)

theorem hasDerivAt_comp_one (hF : Differentiable ℝ F) (t x y z : ℝ) :
    HasDerivAt (fun s => F (layerPoint t s y z)) (partialDeriv 1 F (layerPoint t x y z)) x :=
  (hF _).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_layerPoint_one t x y z)

theorem hasDerivAt_comp_two (hF : Differentiable ℝ F) (t x y z : ℝ) :
    HasDerivAt (fun s => F (layerPoint t x s z)) (partialDeriv 2 F (layerPoint t x y z)) y :=
  (hF _).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_layerPoint_two t x y z)

theorem hasDerivAt_comp_three (hF : Differentiable ℝ F) (t x y z : ℝ) :
    HasDerivAt (fun s => F (layerPoint t x y s)) (partialDeriv 3 F (layerPoint t x y z)) z :=
  (hF _).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_layerPoint_three t x y z)

end Lines

/-! ### Periodicity -/

theorem IsCellPeriodic.partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 4 → ℝ) → E} (hF : IsCellPeriodic L₁ L₂ F) (i : Fin 4) :
    IsCellPeriodic L₁ L₂ (partialDeriv i F) := by
  have key : ∀ c : Fin 4 → ℝ, (∀ x, F (x + c) = F x) →
      ∀ x, Mathematics.partialDeriv i F (x + c) = Mathematics.partialDeriv i F x := by
    intro c hc x
    have h : (fun y => F (y + c)) = F := funext hc
    unfold Mathematics.partialDeriv
    rw [← fderiv_comp_add_right, h]
  exact fun x => ⟨key _ (fun y => (hF y).1) x, key _ (fun y => (hF y).2) x⟩

theorem IsCellPeriodic.layerPoint_one {E : Type*} {F : (Fin 4 → ℝ) → E}
    (hF : IsCellPeriodic L₁ L₂ F) (t y z : ℝ) :
    F (layerPoint t L₁ y z) = F (layerPoint t 0 y z) := by
  have h : layerPoint t L₁ y z = layerPoint t 0 y z + Pi.single 1 L₁ := by
    funext i
    fin_cases i <;> simp [layerPoint]
  rw [h]
  exact (hF _).1

theorem IsCellPeriodic.layerPoint_two {E : Type*} {F : (Fin 4 → ℝ) → E}
    (hF : IsCellPeriodic L₁ L₂ F) (t x z : ℝ) :
    F (layerPoint t x L₂ z) = F (layerPoint t x 0 z) := by
  have h : layerPoint t x L₂ z = layerPoint t x 0 z + Pi.single 2 L₂ := by
    funext i
    fin_cases i <;> simp [layerPoint]
  rw [h]
  exact (hF _).2

/-! ### Derivatives under an integral -/

/-- Differentiation under an interval integral for a function and a derivative that are jointly
continuous. -/
theorem hasDerivAt_intervalIntegral_of_continuous_uncurry {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F F' : ℝ → ℝ → E} (hF : Continuous F.uncurry)
    (hF' : Continuous F'.uncurry) (hd : ∀ s x, HasDerivAt (fun r => F r x) (F' s x) s)
    (a b s : ℝ) :
    HasDerivAt (fun r => ∫ x in a..b, F r x) (∫ x in a..b, F' s x) s :=
  hasDerivAt_intervalIntegral_of_continuous (fun r => hF.comp (Continuous.prodMk_right r)) hF' hd s

/-! ### The cross-section -/

theorem continuous_planeSlice (hf : Continuous f) (t z : ℝ) :
    Continuous fun x => ∫ y in (0 : ℝ)..L₂, f (layerPoint t x y z) :=
  continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => f (layerPoint t x y z))
    (hf.comp (continuous_layerPoint continuous_const continuous_fst continuous_snd
      continuous_const)) _ _

theorem continuous_line (hf : Continuous f) (t x z : ℝ) :
    Continuous fun y => f (layerPoint t x y z) :=
  hf.comp (continuous_layerPoint continuous_const continuous_const continuous_id continuous_const)

theorem continuous_column (hf : Continuous f) (t x y : ℝ) :
    Continuous fun z => f (layerPoint t x y z) :=
  hf.comp (continuous_layerPoint continuous_const continuous_const continuous_const continuous_id)

/-- The integral over the cross-section depends continuously on the time and the height. -/
theorem continuous_planeIntegral (hf : Continuous f) :
    Continuous fun p : ℝ × ℝ => planeIntegral L₁ L₂ f p.1 p.2 := by
  have h : Continuous fun q : (ℝ × ℝ) × ℝ =>
      ∫ y in (0 : ℝ)..L₂, f (layerPoint q.1.1 q.2 y q.1.2) :=
    continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : (ℝ × ℝ) × ℝ) y => f (layerPoint q.1.1 q.2 y q.1.2))
      (hf.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
      _ _
  exact continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) x => ∫ y in (0 : ℝ)..L₂, f (layerPoint p.1 x y p.2)) h _ _

theorem continuous_planeIntegral_height (hf : Continuous f) (t : ℝ) :
    Continuous (planeIntegral L₁ L₂ f t) :=
  (continuous_planeIntegral hf).comp (Continuous.prodMk_right t)

theorem intervalIntegrable_planeIntegral (hf : Continuous f) (t a b : ℝ) :
    IntervalIntegrable (planeIntegral L₁ L₂ f t) volume a b :=
  (continuous_planeIntegral_height hf t).intervalIntegrable _ _

theorem planeIntegral_add (hf : Continuous f) (hg : Continuous g) :
    planeIntegral L₁ L₂ (fun x => f x + g x) t z
      = planeIntegral L₁ L₂ f t z + planeIntegral L₁ L₂ g t z := by
  unfold planeIntegral
  rw [← integral_add ((continuous_planeSlice hf t z).intervalIntegrable _ _)
    ((continuous_planeSlice hg t z).intervalIntegrable _ _)]
  exact integral_congr fun x _ => integral_add
    ((continuous_line hf t x z).intervalIntegrable _ _)
    ((continuous_line hg t x z).intervalIntegrable _ _)

theorem planeIntegral_sum {ι : Type*} (s : Finset ι) {F : ι → (Fin 4 → ℝ) → ℝ}
    (hF : ∀ i ∈ s, Continuous (F i)) :
    planeIntegral L₁ L₂ (fun x => ∑ i ∈ s, F i x) t z
      = ∑ i ∈ s, planeIntegral L₁ L₂ (F i) t z := by
  induction s using Finset.cons_induction with
  | empty => simp [planeIntegral]
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [planeIntegral_add (hF a (Finset.mem_cons_self _ _))
      (continuous_finsetSum _ fun i hi => hF i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_cons_of_mem hi)]

/-- A factor that depends only on the time and the height can be taken out. -/
theorem planeIntegral_mul_left {c : (Fin 4 → ℝ) → ℝ} {a : ℝ}
    (hc : ∀ x y, c (layerPoint t x y z) = a) :
    planeIntegral L₁ L₂ (fun x => c x * f x) t z = a * planeIntegral L₁ L₂ f t z := by
  simp only [planeIntegral, hc, intervalIntegral.integral_const_mul]

theorem planeIntegral_const_mul (a : ℝ) :
    planeIntegral L₁ L₂ (fun x => a * f x) t z = a * planeIntegral L₁ L₂ f t z :=
  planeIntegral_mul_left fun _ _ => rfl

theorem planeIntegral_const (a : ℝ) :
    planeIntegral L₁ L₂ (fun _ => a) t z = L₁ * L₂ * a := by
  simp [planeIntegral]
  ring

theorem planeIntegral_congr (hfg : ∀ x y, f (layerPoint t x y z) = g (layerPoint t x y z)) :
    planeIntegral L₁ L₂ f t z = planeIntegral L₁ L₂ g t z := by
  simp only [planeIntegral, hfg]

theorem planeIntegral_mono (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x y, f (layerPoint t x y z) ≤ g (layerPoint t x y z)) :
    planeIntegral L₁ L₂ f t z ≤ planeIntegral L₁ L₂ g t z :=
  integral_mono_on hL₁ ((continuous_planeSlice hf t z).intervalIntegrable _ _)
    ((continuous_planeSlice hg t z).intervalIntegrable _ _) fun x _ =>
    integral_mono_on hL₂ ((continuous_line hf t x z).intervalIntegrable _ _)
      ((continuous_line hg t x z).intervalIntegrable _ _) fun y _ => hfg x y

theorem planeIntegral_nonneg (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf : ∀ x y, 0 ≤ f (layerPoint t x y z)) : 0 ≤ planeIntegral L₁ L₂ f t z :=
  integral_nonneg hL₁ fun x _ => integral_nonneg hL₂ fun y _ => hf x y

/-- The derivative of a cross-section integral with respect to the height. -/
theorem hasDerivAt_planeIntegral_height (hf : ContDiff ℝ 1 f) (t z : ℝ) :
    HasDerivAt (planeIntegral L₁ L₂ f t) (planeIntegral L₁ L₂ (partialDeriv 3 f) t z) z := by
  have hf' := continuous_partialDeriv (i := 3) hf
  refine hasDerivAt_intervalIntegral_of_continuous_uncurry
    (F := fun z x => ∫ y in (0 : ℝ)..L₂, f (layerPoint t x y z))
    (F' := fun z x => ∫ y in (0 : ℝ)..L₂, partialDeriv 3 f (layerPoint t x y z))
    ?_ ?_ (fun z x => ?_) _ _ z
  · exact continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) y => f (layerPoint t q.2 y q.1))
      (hf.continuous.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop))) _ _
  · exact continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) y => partialDeriv 3 f (layerPoint t q.2 y q.1))
      (hf'.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop))) _ _
  · exact hasDerivAt_intervalIntegral_of_continuous_uncurry (F := fun z y => f (layerPoint t x y z))
      (F' := fun z y => partialDeriv 3 f (layerPoint t x y z))
      (hf.continuous.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop)))
      (hf'.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
      (fun z y => hasDerivAt_comp_three (hf.differentiable one_ne_zero) t x y z) _ _ z

/-- The derivative of a cross-section integral with respect to the time. -/
theorem hasDerivAt_planeIntegral_time (hf : ContDiff ℝ 1 f) (t z : ℝ) :
    HasDerivAt (fun s => planeIntegral L₁ L₂ f s z)
      (planeIntegral L₁ L₂ (partialDeriv 0 f) t z) t := by
  have hf' := continuous_partialDeriv (i := 0) hf
  refine hasDerivAt_intervalIntegral_of_continuous_uncurry
    (F := fun t x => ∫ y in (0 : ℝ)..L₂, f (layerPoint t x y z))
    (F' := fun t x => ∫ y in (0 : ℝ)..L₂, partialDeriv 0 f (layerPoint t x y z))
    ?_ ?_ (fun t x => ?_) _ _ t
  · exact continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) y => f (layerPoint q.1 q.2 y z))
      (hf.continuous.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop))) _ _
  · exact continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) y => partialDeriv 0 f (layerPoint q.1 q.2 y z))
      (hf'.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop))) _ _
  · exact hasDerivAt_intervalIntegral_of_continuous_uncurry (F := fun t y => f (layerPoint t x y z))
      (F' := fun t y => partialDeriv 0 f (layerPoint t x y z))
      (hf.continuous.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop)))
      (hf'.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
      (fun t y => hasDerivAt_comp_time (hf.differentiable one_ne_zero) t x y z) _ _ t

/-- The integral of `∂₁ f` over a cross-section vanishes for a periodic `f`. -/
theorem planeIntegral_partialDeriv_one (hf : ContDiff ℝ 1 f) (hp : IsCellPeriodic L₁ L₂ f)
    (t z : ℝ) : planeIntegral L₁ L₂ (partialDeriv 1 f) t z = 0 := by
  have hf' := continuous_partialDeriv (i := 1) hf
  unfold planeIntegral
  rw [intervalIntegral_intervalIntegral_swap]
  · refine (integral_congr (g := fun _ => (0 : ℝ)) fun y _ => ?_).trans integral_zero
    rw [integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_comp_one (hf.differentiable one_ne_zero) t x y z), hp.layerPoint_one,
      sub_self]
    exact (hf'.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop))).intervalIntegrable _ _
  · exact ((hf'.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop))).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- The integral of `∂₂ f` over a cross-section vanishes for a periodic `f`. -/
theorem planeIntegral_partialDeriv_two (hf : ContDiff ℝ 1 f) (hp : IsCellPeriodic L₁ L₂ f)
    (t z : ℝ) : planeIntegral L₁ L₂ (partialDeriv 2 f) t z = 0 := by
  have hf' := continuous_partialDeriv (i := 2) hf
  unfold planeIntegral
  refine (integral_congr (g := fun _ => (0 : ℝ)) fun x _ => ?_).trans integral_zero
  rw [integral_eq_sub_of_hasDerivAt
    (fun y _ => hasDerivAt_comp_two (hf.differentiable one_ne_zero) t x y z), hp.layerPoint_two,
    sub_self]
  exact (continuous_line hf' t x z).intervalIntegrable _ _

/-! ### The cell -/

theorem layerIntegral_add (hf : Continuous f) (hg : Continuous g) :
    layerIntegral L₁ L₂ h (fun x => f x + g x) t
      = layerIntegral L₁ L₂ h f t + layerIntegral L₁ L₂ h g t := by
  unfold layerIntegral
  rw [← integral_add (intervalIntegrable_planeIntegral hf _ _ _)
    (intervalIntegrable_planeIntegral hg _ _ _)]
  exact integral_congr fun z _ => planeIntegral_add hf hg

theorem layerIntegral_const_mul (a : ℝ) :
    layerIntegral L₁ L₂ h (fun x => a * f x) t = a * layerIntegral L₁ L₂ h f t := by
  simp only [layerIntegral, planeIntegral_const_mul, intervalIntegral.integral_const_mul]

theorem layerIntegral_neg : layerIntegral L₁ L₂ h (fun x => -f x) t
    = -layerIntegral L₁ L₂ h f t := by
  simpa using layerIntegral_const_mul (L₁ := L₁) (L₂ := L₂) (h := h) (t := t) (f := f) (-1)

theorem layerIntegral_sub (hf : Continuous f) (hg : Continuous g) :
    layerIntegral L₁ L₂ h (fun x => f x - g x) t
      = layerIntegral L₁ L₂ h f t - layerIntegral L₁ L₂ h g t := by
  simp only [sub_eq_add_neg]
  rw [layerIntegral_add (g := fun x => -g x) hf hg.neg, layerIntegral_neg]

theorem layerIntegral_sum {ι : Type*} (s : Finset ι) {F : ι → (Fin 4 → ℝ) → ℝ}
    (hF : ∀ i ∈ s, Continuous (F i)) :
    layerIntegral L₁ L₂ h (fun x => ∑ i ∈ s, F i x) t
      = ∑ i ∈ s, layerIntegral L₁ L₂ h (F i) t := by
  unfold layerIntegral
  rw [← intervalIntegral.integral_finsetSum fun i hi =>
    intervalIntegrable_planeIntegral (hF i hi) _ _ _]
  exact integral_congr fun z _ => planeIntegral_sum s hF

/-- Functions that agree in the layer have the same cell integral. -/
theorem layerIntegral_congr (hh : 0 ≤ h)
    (hfg : ∀ x y, ∀ z ∈ Icc 0 h, f (layerPoint t x y z) = g (layerPoint t x y z)) :
    layerIntegral L₁ L₂ h f t = layerIntegral L₁ L₂ h g t :=
  integral_congr fun z hz => planeIntegral_congr fun x y => hfg x y z (by rwa [uIcc_of_le hh] at hz)

theorem layerIntegral_mono (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hh : 0 ≤ h) (hf : Continuous f)
    (hg : Continuous g)
    (hfg : ∀ x y, ∀ z ∈ Icc 0 h, f (layerPoint t x y z) ≤ g (layerPoint t x y z)) :
    layerIntegral L₁ L₂ h f t ≤ layerIntegral L₁ L₂ h g t :=
  integral_mono_on hh (intervalIntegrable_planeIntegral hf _ _ _)
    (intervalIntegrable_planeIntegral hg _ _ _)
    fun z hz => planeIntegral_mono hL₁ hL₂ hf hg fun x y => hfg x y z hz

theorem layerIntegral_nonneg (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hh : 0 ≤ h) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ layerIntegral L₁ L₂ h f t :=
  integral_nonneg hh fun _ _ => planeIntegral_nonneg hL₁ hL₂ fun _ _ => hf _

/-- The cell integral depends continuously on the time. -/
theorem continuous_layerIntegral (hf : Continuous f) : Continuous (layerIntegral L₁ L₂ h f) :=
  continuous_parametric_intervalIntegral_of_continuous'
    (f := planeIntegral L₁ L₂ f) (continuous_planeIntegral hf) _ _

/-- The time derivative of a cell integral. -/
theorem hasDerivAt_layerIntegral_time (hf : ContDiff ℝ 1 f) (t : ℝ) :
    HasDerivAt (layerIntegral L₁ L₂ h f) (layerIntegral L₁ L₂ h (partialDeriv 0 f) t) t :=
  hasDerivAt_intervalIntegral_of_continuous_uncurry (F := planeIntegral L₁ L₂ f)
    (F' := planeIntegral L₁ L₂ (partialDeriv 0 f)) (continuous_planeIntegral hf.continuous)
    (continuous_planeIntegral (continuous_partialDeriv hf))
    (fun t z => hasDerivAt_planeIntegral_time hf t z) _ _ t

/-- The time derivative of the integral of the cross-sections with a weight that depends on the
height. -/
theorem hasDerivAt_integral_mul_planeIntegral {g : ℝ → ℝ} (hg : Continuous g)
    (hf : ContDiff ℝ 1 f) (a b t : ℝ) :
    HasDerivAt (fun s => ∫ z in a..b, g z * planeIntegral L₁ L₂ f s z)
      (∫ z in a..b, g z * planeIntegral L₁ L₂ (partialDeriv 0 f) t z) t :=
  hasDerivAt_intervalIntegral_of_continuous_uncurry
    (F := fun s z => g z * planeIntegral L₁ L₂ f s z)
    (F' := fun s z => g z * planeIntegral L₁ L₂ (partialDeriv 0 f) s z)
    ((hg.comp continuous_snd).mul (continuous_planeIntegral hf.continuous))
    ((hg.comp continuous_snd).mul (continuous_planeIntegral (continuous_partialDeriv hf)))
    (fun s z => (hasDerivAt_planeIntegral_time hf s z).const_mul _) a b t

/-- The integral of `∂₃ f` over the cell is the difference of the integrals over the walls. -/
theorem layerIntegral_partialDeriv_three (hf : ContDiff ℝ 1 f) (t : ℝ) :
    layerIntegral L₁ L₂ h (partialDeriv 3 f) t
      = planeIntegral L₁ L₂ f t h - planeIntegral L₁ L₂ f t 0 :=
  integral_eq_sub_of_hasDerivAt (fun z _ => hasDerivAt_planeIntegral_height hf t z)
    (intervalIntegrable_planeIntegral (continuous_partialDeriv hf) _ _ _)

theorem layerIntegral_partialDeriv_one (hf : ContDiff ℝ 1 f) (hp : IsCellPeriodic L₁ L₂ f)
    (t : ℝ) : layerIntegral L₁ L₂ h (partialDeriv 1 f) t = 0 := by
  simp [layerIntegral, planeIntegral_partialDeriv_one hf hp]

theorem layerIntegral_partialDeriv_two (hf : ContDiff ℝ 1 f) (hp : IsCellPeriodic L₁ L₂ f)
    (t : ℝ) : layerIntegral L₁ L₂ h (partialDeriv 2 f) t = 0 := by
  simp [layerIntegral, planeIntegral_partialDeriv_two hf hp]

/-- **The divergence theorem in the cell**: the integral of `∂₁F₁ + ∂₂F₂ + ∂₃F₃` of periodic
fields is the flux of `F₃` through the walls. -/
theorem layerIntegral_div {F : Fin 3 → (Fin 4 → ℝ) → ℝ} (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hp : ∀ i, IsCellPeriodic L₁ L₂ (F i)) (t : ℝ) :
    layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, partialDeriv i.succ (F i) x) t
      = planeIntegral L₁ L₂ (F 2) t h - planeIntegral L₁ L₂ (F 2) t 0 := by
  rw [layerIntegral_sum _ fun i _ => continuous_partialDeriv (hF i), Fin.sum_univ_three]
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  rw [e0, e1, e2, layerIntegral_partialDeriv_one (hF 0) (hp 0),
    layerIntegral_partialDeriv_two (hF 1) (hp 1), layerIntegral_partialDeriv_three (hF 2),
    zero_add, zero_add]

/-- The integral over a slab `a ≤ x₃ ≤ b` of the cell as the integral over `(x₁, x₂)` of the
integrals over the columns. -/
theorem integral_planeIntegral_eq_column (hf : Continuous f) (t a b : ℝ) :
    ∫ z in a..b, planeIntegral L₁ L₂ f t z
      = ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, ∫ z in a..b, f (layerPoint t x y z) := by
  have swap : ∀ {F : ℝ → ℝ → ℝ}, Continuous F.uncurry → ∀ a b c d : ℝ,
      ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
    intro F hF a b c d
    exact intervalIntegral_intervalIntegral_swap
      ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  unfold planeIntegral
  rw [swap (F := fun z x => ∫ y in (0 : ℝ)..L₂, f (layerPoint t x y z))]
  · refine integral_congr fun x _ => ?_
    exact swap (F := fun z y => f (layerPoint t x y z))
      (hf.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
      _ _ _ _
  · exact continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) y => f (layerPoint t q.2 y q.1))
      (hf.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop))) _ _

end PhysicsMath.Mathematics
