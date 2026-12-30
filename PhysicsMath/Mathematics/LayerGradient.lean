module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import PhysicsMath.Mathematics.LayerCalculus
public import PhysicsMath.Mathematics.SpacetimeOperators

/-!
# Integration by parts in a cell, and divergence-free fields in a layer

Green's identities in the cell of a periodic layer, for scalar fields and for fields `v` with
`div v = 0`. Pure analysis; no physical assumption is used.

## Main definitions
- `LayerEq L₃ t f g`: `f = g` at the time `t` for `0 ≤ x₃ ≤ h`
- `gradSq v`: `|∇v|² = ∑ᵢⱼ (∂ⱼvᵢ)²`

## Main results
- `partialDeriv_eq_zero_of_layer`: a function that vanishes in the layer has vanishing spatial
  derivatives there, walls included
- `layerIntegral_mul_laplacian`: `∫ f Δg = walls − ∫ ∇f · ∇g`
- `layerIntegral_transport`: `∫ v · ∇F = walls` if `div v = 0`
- `layerIntegral_cross_gradient`: `∫ ∑ᵢⱼ ∂ⱼvᵢ ∂ᵢvⱼ = walls` if `div v = 0`
- `le_layerIntegral_gradSq`: `∫ |∇v|² ≥ ∫ (2 (∂₃v₃)² + (∂₃v₁)² + (∂₃v₂)²)` if `div v = 0`
- `hasDerivAt_layerIntegral_energy`: the balance of `½∫|v|²` for a field with a given equation of
  motion, from which the balances of the fluid flows follow
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {L₁ L₂ h t : ℝ} {f g : (Fin 4 → ℝ) → ℝ} {v : (Fin 4 → ℝ) → Fin 3 → ℝ}

/-- A function that vanishes in the layer `0 ≤ x₃ ≤ h` at the time `t` has vanishing spatial
derivatives there, also at the walls. -/
theorem partialDeriv_eq_zero_of_layer (hh : 0 < h) (hf : Differentiable ℝ f)
    (h0 : ∀ x y, ∀ z ∈ Icc 0 h, f (layerPoint t x y z) = 0) (i : Fin 3) (x y : ℝ) {z : ℝ}
    (hz : z ∈ Icc 0 h) : partialDeriv i.succ f (layerPoint t x y z) = 0 := by
  fin_cases i
  · have hfun : (fun s => f (layerPoint t s y z)) = fun _ => 0 := funext fun s => h0 s y z hz
    have h1 := hasDerivAt_comp_one hf t x y z
    rw [hfun] at h1
    exact h1.unique (hasDerivAt_const x 0)
  · have hfun : (fun s => f (layerPoint t x s z)) = fun _ => 0 := funext fun s => h0 x s z hz
    have h1 := hasDerivAt_comp_two hf t x y z
    rw [hfun] at h1
    exact h1.unique (hasDerivAt_const y 0)
  · have h1 := (hasDerivAt_comp_three hf t x y z).hasDerivWithinAt (s := Icc 0 h)
    have h2 : HasDerivWithinAt (fun s => f (layerPoint t x y s)) 0 (Icc 0 h) z :=
      (hasDerivWithinAt_const z (Icc 0 h) (0 : ℝ)).congr (fun s hs => h0 x y s hs) (h0 x y z hz)
    exact (uniqueDiffOn_Icc hh z hz).eq_deriv _ h1 h2

theorem IsCellPeriodic.mul {f g : (Fin 4 → ℝ) → ℝ} (hf : IsCellPeriodic L₁ L₂ f)
    (hg : IsCellPeriodic L₁ L₂ g) : IsCellPeriodic L₁ L₂ fun x => f x * g x :=
  fun x => ⟨by simp only [(hf x).1, (hg x).1], by simp only [(hf x).2, (hg x).2]⟩

theorem IsCellPeriodic.sum {ι : Type*} {s : Finset ι} {F : ι → (Fin 4 → ℝ) → ℝ}
    (hF : ∀ i ∈ s, IsCellPeriodic L₁ L₂ (F i)) :
    IsCellPeriodic L₁ L₂ fun x => ∑ i ∈ s, F i x :=
  fun x => ⟨Finset.sum_congr rfl fun i hi => (hF i hi x).1,
    Finset.sum_congr rfl fun i hi => (hF i hi x).2⟩

theorem IsCellPeriodic.comp {E F : Type*} {f : (Fin 4 → ℝ) → E} (hf : IsCellPeriodic L₁ L₂ f)
    (φ : E → F) : IsCellPeriodic L₁ L₂ fun x => φ (f x) :=
  fun x => ⟨by simp only [(hf x).1], by simp only [(hf x).2]⟩

/-- **Green's identity** in the cell:
`∫ f Δg = [∫∫ f ∂₃g]₀ʰ − ∫ ∑ⱼ ∂ⱼf ∂ⱼg`. -/
theorem layerIntegral_mul_laplacian (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (pf : IsCellPeriodic L₁ L₂ f) (pg : IsCellPeriodic L₁ L₂ g) (t : ℝ) :
    layerIntegral L₁ L₂ h (fun x => f x * spatialLaplacian g x) t
      = planeIntegral L₁ L₂ (fun x => f x * partialDeriv 3 g x) t h
        - planeIntegral L₁ L₂ (fun x => f x * partialDeriv 3 g x) t 0
        - layerIntegral L₁ L₂ h
          (fun x => ∑ j : Fin 3, partialDeriv j.succ f x * partialDeriv j.succ g x) t := by
  have hg' : ∀ κ : Fin 4, ContDiff ℝ 1 (partialDeriv κ g) := fun κ =>
    contDiff_partialDeriv (n := 1) hg
  have hprod : ∀ x, ∑ j : Fin 3, partialDeriv j.succ (fun y => f y * partialDeriv j.succ g y) x
      = (∑ j : Fin 3, partialDeriv j.succ f x * partialDeriv j.succ g x)
        + f x * spatialLaplacian g x := by
    intro x
    rw [spatialLaplacian, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := (hf.differentiable one_ne_zero x).hasFDerivAt
    have h2 := ((hg' j.succ).differentiable one_ne_zero x).hasFDerivAt
    have h3 := (h1.mul h2).fderiv
    unfold partialDeriv at h3 ⊢
    change fderiv ℝ (f * fun y => fderiv ℝ g y (Pi.single j.succ 1)) x _ = _
    rw [h3]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have key := layerIntegral_div (L₁ := L₁) (L₂ := L₂) (h := h)
    (F := fun j x => f x * partialDeriv j.succ g x) (fun j => hf.mul (hg' j.succ))
    (fun j => pf.mul (pg.partialDeriv j.succ)) t
  have c1 : Continuous fun x => ∑ j : Fin 3, partialDeriv j.succ f x * partialDeriv j.succ g x :=
    continuous_finsetSum _ fun j _ =>
      (continuous_partialDeriv hf).mul (hg' j.succ).continuous
  have c2 : Continuous fun x => f x * spatialLaplacian g x :=
    hf.continuous.mul (continuous_finsetSum _ fun j _ => continuous_partialDeriv (hg' j.succ))
  simp only [hprod] at key
  rw [layerIntegral_add c1 c2] at key
  have e : (2 : Fin 3).succ = 3 := rfl
  rw [e] at key
  linear_combination key

/-- The divergence of `F v` for a divergence-free `v` is `v · ∇F`. -/
private theorem sum_partialDeriv_mul {F : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hF : DifferentiableAt ℝ F x) (hv : ∀ i, DifferentiableAt ℝ (fun y => v y i) x)
    (hdiv : spatialDiv v x = 0) :
    ∑ j : Fin 3, partialDeriv j.succ (fun y => F y * v y j) x
      = ∑ j : Fin 3, v x j * partialDeriv j.succ F x := by
  have h : ∀ j : Fin 3, partialDeriv j.succ (fun y => F y * v y j) x
      = v x j * partialDeriv j.succ F x + F x * partialDeriv j.succ (fun y => v y j) x := by
    intro j
    have h3 := (hF.hasFDerivAt.mul (hv j).hasFDerivAt).fderiv
    unfold partialDeriv
    change fderiv ℝ (F * fun y => v y j) x _ = _
    rw [h3]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [spatialDiv] at hdiv
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv, mul_zero, add_zero]

/-- **Transport by a divergence-free field**: `∫ v · ∇F` is the flux `∫∫ F v₃` through the
walls. -/
theorem layerIntegral_transport (hh : 0 ≤ h) {F : (Fin 4 → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (hv : ContDiff ℝ 1 v) (pF : IsCellPeriodic L₁ L₂ F) (pv : IsCellPeriodic L₁ L₂ v)
    (hdiv : ∀ x y, ∀ z ∈ Icc 0 h, spatialDiv v (layerPoint t x y z) = 0) :
    layerIntegral L₁ L₂ h (fun x => ∑ j : Fin 3, v x j * partialDeriv j.succ F x) t
      = planeIntegral L₁ L₂ (fun x => F x * v x 2) t h
        - planeIntegral L₁ L₂ (fun x => F x * v x 2) t 0 := by
  have hvj : ∀ j, ContDiff ℝ 1 fun y => v y j := contDiff_pi.1 hv
  rw [← layerIntegral_div (F := fun j x => F x * v x j) (fun j => hF.mul (hvj j))
    (fun j => pF.mul (pv.comp fun w => w j))]
  refine layerIntegral_congr hh fun x y z hz => ?_
  rw [sum_partialDeriv_mul (hF.differentiable one_ne_zero _)
    (fun j => (hvj j).differentiable one_ne_zero _) (hdiv x y z hz)]

/-- **The cross terms of the gradient** of a divergence-free field are a flux through the
walls. -/
theorem layerIntegral_cross_gradient (hh : 0 < h) (hv : ContDiff ℝ 2 v)
    (pv : IsCellPeriodic L₁ L₂ v)
    (hdiv : ∀ x y, ∀ z ∈ Icc 0 h, spatialDiv v (layerPoint t x y z) = 0) :
    layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
        partialDeriv j.succ (fun y => v y i) x * partialDeriv i.succ (fun y => v y j) x) t
      = planeIntegral L₁ L₂
          (fun x => ∑ i : Fin 3, v x i * partialDeriv i.succ (fun y => v y 2) x) t h
        - planeIntegral L₁ L₂
          (fun x => ∑ i : Fin 3, v x i * partialDeriv i.succ (fun y => v y 2) x) t 0 := by
  have hvj : ∀ j, ContDiff ℝ 2 fun y => v y j := contDiff_pi.1 hv
  have hv1 : ∀ j, ContDiff ℝ 1 fun y => v y j := fun j => (hvj j).of_le one_le_two
  have hd : ∀ (κ : Fin 4) (j : Fin 3), ContDiff ℝ 1 (partialDeriv κ fun y => v y j) :=
    fun _ j => contDiff_partialDeriv (n := 1) (hvj j)
  set F : Fin 3 → (Fin 4 → ℝ) → ℝ := fun j x =>
    ∑ i : Fin 3, v x i * partialDeriv i.succ (fun y => v y j) x with hF
  have hFc : ∀ j, ContDiff ℝ 1 (F j) := fun j =>
    ContDiff.sum fun i _ => (hv1 i).mul (hd i.succ j)
  have hFp : ∀ j, IsCellPeriodic L₁ L₂ (F j) := fun j =>
    IsCellPeriodic.sum fun i _ => (pv.comp fun w => w i).mul
      ((pv.comp fun w => w j).partialDeriv i.succ)
  have key := layerIntegral_div (h := h) hFc hFp t
  rw [← key]
  refine layerIntegral_congr hh.le fun x y z hz => ?_
  set p := layerPoint t x y z with hp
  have hdivd : Differentiable ℝ (spatialDiv v) :=
    (contDiff_spatialDiv (m := 1) hv).differentiable one_ne_zero
  have h0 : ∀ i : Fin 3, partialDeriv i.succ (spatialDiv v) p = 0 := fun i =>
    partialDeriv_eq_zero_of_layer hh hdivd hdiv i x y hz
  have h1 : ∀ j : Fin 3, partialDeriv j.succ (F j) p
      = ∑ i : Fin 3, (partialDeriv j.succ (fun y => v y i) p
            * partialDeriv i.succ (fun y => v y j) p
          + v p i * partialDeriv i.succ (partialDeriv j.succ fun y => v y j) p) := by
    intro j
    rw [hF]
    dsimp only
    rw [partialDeriv_sum (f := fun i x => v x i * partialDeriv i.succ (fun y => v y j) x)
      fun i _ => ((hv1 i).mul (hd i.succ j)).differentiable one_ne_zero p]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := (((hv1 i).differentiable one_ne_zero p).hasFDerivAt.mul
      ((hd i.succ j).differentiable one_ne_zero p).hasFDerivAt).fderiv
    rw [partialDeriv_comm (hvj j) i.succ j.succ]
    unfold partialDeriv at h3 ⊢
    change fderiv ℝ ((fun y => v y i)
      * fun y => fderiv ℝ (fun z => v z j) y (Pi.single i.succ 1)) p _ = _
    rw [h3]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ i : Fin 3, ∑ j : Fin 3, partialDeriv i.succ (partialDeriv j.succ fun y => v y j) p
      = 0 := fun i => by
    rw [← h0 i]
    exact (partialDeriv_sum fun j _ => (hd j.succ j).differentiable one_ne_zero p).symm
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i => v p i
    * partialDeriv i.succ (partialDeriv j.succ fun y => v y j) p)]
  simp only [← Finset.mul_sum, h2, mul_zero, Finset.sum_const_zero, add_zero]
  exact Finset.sum_comm

/-- `|∇v|² = ∑ᵢⱼ (∂ⱼvᵢ)²`, the squares of the spatial derivatives. -/
noncomputable def gradSq (v : (Fin 4 → ℝ) → Fin 3 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, partialDeriv j.succ (fun y => v y i) x ^ 2

theorem gradSq_nonneg (v : (Fin 4 → ℝ) → Fin 3 → ℝ) (x : Fin 4 → ℝ) : 0 ≤ gradSq v x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_gradSq (hv : ContDiff ℝ 1 v) : Continuous (gradSq v) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun _ _ =>
    (continuous_partialDeriv (contDiff_pi.1 hv i)).pow 2

/-- For a divergence-free periodic field the gradient controls the derivatives normal to the walls:
`∫ (2 (∂₃v₃)² + (∂₃v₁)² + (∂₃v₂)²) ≤ ∫ |∇v|²`. -/
theorem le_layerIntegral_gradSq (hh : 0 ≤ h) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hv : ContDiff ℝ 2 v) (pv : IsCellPeriodic L₁ L₂ v)
    (hdiv : ∀ x y, ∀ z ∈ Icc 0 h, spatialDiv v (layerPoint t x y z) = 0) :
    layerIntegral L₁ L₂ h (fun x => 2 * partialDeriv 3 (fun y => v y 2) x ^ 2
        + partialDeriv 3 (fun y => v y 0) x ^ 2 + partialDeriv 3 (fun y => v y 1) x ^ 2) t
      ≤ layerIntegral L₁ L₂ h (gradSq v) t := by
  have hvj : ∀ j, ContDiff ℝ 2 fun y => v y j := contDiff_pi.1 hv
  have hd : ∀ (κ : Fin 4) (j : Fin 3), ContDiff ℝ 1 (partialDeriv κ fun y => v y j) :=
    fun _ j => contDiff_partialDeriv (n := 1) (hvj j)
  have hdc : ∀ (κ : Fin 4) (j : Fin 3), Continuous (partialDeriv κ fun y => v y j) :=
    fun κ j => (hd κ j).continuous
  have pc : ∀ j : Fin 3, IsCellPeriodic L₁ L₂ fun y => v y j := fun j => pv.comp fun w => w j
  -- `∫ ∂₁v₁ ∂₂v₂ = ∫ ∂₂v₁ ∂₁v₂`
  set G : Fin 3 → (Fin 4 → ℝ) → ℝ := fun j =>
    ![fun x => v x 0 * partialDeriv 2 (fun y => v y 1) x,
      fun x => -(v x 0 * partialDeriv 1 (fun y => v y 1) x), fun _ => 0] j with hG
  have hv1 : ∀ j, ContDiff ℝ 1 fun y => v y j := fun j => (hvj j).of_le one_le_two
  have hGc : ∀ j, ContDiff ℝ 1 (G j) := fun j => by
    fin_cases j
    · exact (hv1 0).mul (hd 2 1)
    · exact ((hv1 0).mul (hd 1 1)).neg
    · exact contDiff_const
  have hGp : ∀ j, IsCellPeriodic L₁ L₂ (G j) := fun j => by
    fin_cases j
    · exact (pc 0).mul ((pc 1).partialDeriv 2)
    · exact ((pc 0).mul ((pc 1).partialDeriv 1)).comp Neg.neg
    · exact fun _ => ⟨rfl, rfl⟩
  have key := layerIntegral_div (h := h) hGc hGp t
  have hG2 : ∀ z, planeIntegral L₁ L₂ (G 2) t z = 0 := fun z => by
    have : G 2 = fun _ => 0 := rfl
    rw [this, planeIntegral_const, mul_zero]
  have hdivG : ∀ x, ∑ i : Fin 3, partialDeriv i.succ (G i) x
      = partialDeriv 1 (fun y => v y 0) x * partialDeriv 2 (fun y => v y 1) x
        - partialDeriv 2 (fun y => v y 0) x * partialDeriv 1 (fun y => v y 1) x := by
    intro x
    have e0 : (0 : Fin 3).succ = 1 := rfl
    have e1 : (1 : Fin 3).succ = 2 := rfl
    have g0 : G 0 = fun x => v x 0 * partialDeriv 2 (fun y => v y 1) x := rfl
    have g1 : G 1 = fun x => -(v x 0 * partialDeriv 1 (fun y => v y 1) x) := rfl
    have g2 : G 2 = fun _ => 0 := rfl
    have prod : ∀ κ ι : Fin 4, partialDeriv κ (fun x => v x 0 * partialDeriv ι (fun y => v y 1) x) x
        = partialDeriv κ (fun y => v y 0) x * partialDeriv ι (fun y => v y 1) x
          + v x 0 * partialDeriv κ (partialDeriv ι fun y => v y 1) x := by
      intro κ ι
      have h3 := (((hv1 0).differentiable one_ne_zero x).hasFDerivAt.mul
        ((hd ι 1).differentiable one_ne_zero x).hasFDerivAt).fderiv
      unfold partialDeriv at h3 ⊢
      change fderiv ℝ ((fun y => v y 0)
        * fun y => fderiv ℝ (fun z => v z 1) y (Pi.single ι 1)) x _ = _
      rw [h3]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    rw [Fin.sum_univ_three, g0, g1, g2, e0, e1, partialDeriv_const, partialDeriv_neg, prod, prod,
      partialDeriv_comm (hvj 1) 1 2]
    ring
  simp only [hdivG, hG2, sub_self] at key
  have c1 : Continuous fun x => partialDeriv 1 (fun y => v y 0) x
      * partialDeriv 2 (fun y => v y 1) x := (hdc _ _).mul (hdc _ _)
  have c2 : Continuous fun x => partialDeriv 2 (fun y => v y 0) x
      * partialDeriv 1 (fun y => v y 1) x := (hdc _ _).mul (hdc _ _)
  rw [layerIntegral_sub c1 c2, sub_eq_zero] at key
  -- the pointwise inequality, up to the cross terms
  set L : (Fin 4 → ℝ) → ℝ := fun x => 2 * partialDeriv 3 (fun y => v y 2) x ^ 2
    + partialDeriv 3 (fun y => v y 0) x ^ 2 + partialDeriv 3 (fun y => v y 1) x ^ 2 with hL
  have cL : Continuous L :=
    ((continuous_const.mul ((hdc _ _).pow 2)).add ((hdc _ _).pow 2)).add ((hdc _ _).pow 2)
  have cg : Continuous (gradSq v) := continuous_gradSq (hv.of_le one_le_two)
  have cc : Continuous fun x => 2 * (partialDeriv 1 (fun y => v y 0) x
        * partialDeriv 2 (fun y => v y 1) x)
      - 2 * (partialDeriv 2 (fun y => v y 0) x * partialDeriv 1 (fun y => v y 1) x) :=
    (continuous_const.mul c1).sub (continuous_const.mul c2)
  have pt : ∀ x y, ∀ z ∈ Icc 0 h, L (layerPoint t x y z)
      ≤ gradSq v (layerPoint t x y z)
        + (2 * (partialDeriv 1 (fun y => v y 0) (layerPoint t x y z)
            * partialDeriv 2 (fun y => v y 1) (layerPoint t x y z))
          - 2 * (partialDeriv 2 (fun y => v y 0) (layerPoint t x y z)
            * partialDeriv 1 (fun y => v y 1) (layerPoint t x y z))) := by
    intro x y z hz
    have h0 := hdiv x y z hz
    set p := layerPoint t x y z
    have e0 : (0 : Fin 3).succ = 1 := rfl
    have e1 : (1 : Fin 3).succ = 2 := rfl
    have e2 : (2 : Fin 3).succ = 3 := rfl
    simp only [spatialDiv, Fin.sum_univ_three, e0, e1, e2] at h0
    simp only [hL, gradSq, Fin.sum_univ_three, e0, e1, e2]
    have h3 : partialDeriv 3 (fun y => v y 2) p
        = -(partialDeriv 1 (fun y => v y 0) p + partialDeriv 2 (fun y => v y 1) p) := by
      linear_combination h0
    rw [h3]
    nlinarith [sq_nonneg (partialDeriv 2 (fun y => v y 0) p
        - partialDeriv 1 (fun y => v y 1) p),
      sq_nonneg (partialDeriv 1 (fun y => v y 2) p),
      sq_nonneg (partialDeriv 2 (fun y => v y 2) p)]
  have h4 := layerIntegral_mono (g := fun x => gradSq v x + (2 * (partialDeriv 1 (fun y => v y 0) x
        * partialDeriv 2 (fun y => v y 1) x)
      - 2 * (partialDeriv 2 (fun y => v y 0) x * partialDeriv 1 (fun y => v y 1) x)))
    hL₁ hL₂ hh cL (cg.add cc) pt
  have h5 : layerIntegral L₁ L₂ h (fun x => 2 * (partialDeriv 1 (fun y => v y 0) x
        * partialDeriv 2 (fun y => v y 1) x)
      - 2 * (partialDeriv 2 (fun y => v y 0) x * partialDeriv 1 (fun y => v y 1) x)) t = 0 := by
    have c3 : Continuous fun x => 2 * (partialDeriv 1 (fun y => v y 0) x
        * partialDeriv 2 (fun y => v y 1) x) := continuous_const.mul c1
    have c4 : Continuous fun x => 2 * (partialDeriv 2 (fun y => v y 0) x
        * partialDeriv 1 (fun y => v y 1) x) := continuous_const.mul c2
    rw [layerIntegral_sub c3 c4, layerIntegral_const_mul, layerIntegral_const_mul, key, sub_self]
  rw [layerIntegral_add cg cc, h5, add_zero] at h4
  exact h4

/-! ### Fields that do not cross the walls -/

/-- `∫ v · (v · ∇)v = 0` for a divergence-free `v` with `v₃ = 0` at the walls. -/
theorem layerIntegral_inner_convective (hh : 0 ≤ h) (hv : ContDiff ℝ 2 v)
    (pv : IsCellPeriodic L₁ L₂ v)
    (hdiv : ∀ x y, ∀ z ∈ Icc 0 h, spatialDiv v (layerPoint t x y z) = 0)
    (h0 : ∀ x y, v (layerPoint t x y 0) 2 = 0) (h1 : ∀ x y, v (layerPoint t x y h) 2 = 0) :
    layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i
        * ∑ j : Fin 3, v x j * partialDeriv j.succ (fun y => v y i) x) t = 0 := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le one_le_two
  have hvj : ∀ j, ContDiff ℝ 1 fun y => v y j := contDiff_pi.1 hv1
  set F : (Fin 4 → ℝ) → ℝ := fun x => ∑ i : Fin 3, v x i ^ 2 with hF
  have hFc : ContDiff ℝ 1 F := ContDiff.sum fun i _ => (hvj i).pow 2
  have hFp : IsCellPeriodic L₁ L₂ F := pv.comp fun w => ∑ i : Fin 3, w i ^ 2
  have key := layerIntegral_transport hh hFc hv1 hFp pv hdiv
  have z0 : planeIntegral L₁ L₂ (fun x => F x * v x 2) t 0 = 0 := by
    rw [planeIntegral_congr (g := fun _ => 0) fun x y => by rw [h0, mul_zero], planeIntegral_const,
      mul_zero]
  have z1 : planeIntegral L₁ L₂ (fun x => F x * v x 2) t h = 0 := by
    rw [planeIntegral_congr (g := fun _ => 0) fun x y => by rw [h1, mul_zero], planeIntegral_const,
      mul_zero]
  rw [z0, z1, sub_zero] at key
  have e : ∀ x, ∑ j : Fin 3, v x j * partialDeriv j.succ F x
      = 2 * ∑ i : Fin 3, v x i * ∑ j : Fin 3, v x j * partialDeriv j.succ (fun y => v y i) x := by
    intro x
    have hd : ∀ j : Fin 3, partialDeriv j.succ F x
        = ∑ i : Fin 3, 2 * (v x i * partialDeriv j.succ (fun y => v y i) x) := by
      intro j
      rw [hF, partialDeriv_sum (f := fun i x => v x i ^ 2)
        fun i _ => ((hvj i).pow 2).differentiable one_ne_zero x]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 := (((hvj i).differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv
      unfold partialDeriv
      rw [h3]
      simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, _root_.smul_apply,
        smul_eq_mul]
      ring
    simp only [hd, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e] at key
  rw [layerIntegral_const_mul] at key
  linear_combination key / 2

/-- `∫ v · ∇p = 0` for a divergence-free `v` with `v₃ = 0` at the walls and periodic `p`. -/
theorem layerIntegral_inner_gradient (hh : 0 ≤ h) {p : (Fin 4 → ℝ) → ℝ} (hp : ContDiff ℝ 1 p)
    (hv : ContDiff ℝ 1 v) (pp : IsCellPeriodic L₁ L₂ p) (pv : IsCellPeriodic L₁ L₂ v)
    (hdiv : ∀ x y, ∀ z ∈ Icc 0 h, spatialDiv v (layerPoint t x y z) = 0)
    (h0 : ∀ x y, v (layerPoint t x y 0) 2 = 0) (h1 : ∀ x y, v (layerPoint t x y h) 2 = 0) :
    layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i * partialDeriv i.succ p x) t = 0 := by
  rw [layerIntegral_transport hh hp hv pp pv hdiv,
    planeIntegral_congr (f := fun x => p x * v x 2) (g := fun _ => 0) (z := h) fun x y => by
      rw [h1, mul_zero],
    planeIntegral_congr (f := fun x => p x * v x 2) (g := fun _ => 0) (z := 0) fun x y => by
      rw [h0, mul_zero], planeIntegral_const, planeIntegral_const, sub_self]

/-- `∫ v · Δv = [∫∫ v · ∂₃v]₀ʰ − ∫ |∇v|²`. -/
theorem layerIntegral_inner_laplacian (hv : ContDiff ℝ 2 v) (pv : IsCellPeriodic L₁ L₂ v)
    (t : ℝ) :
    layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i * spatialLaplacian (fun y => v y i) x) t
      = planeIntegral L₁ L₂ (fun x => ∑ i : Fin 3, v x i * partialDeriv 3 (fun y => v y i) x) t h
        - planeIntegral L₁ L₂
          (fun x => ∑ i : Fin 3, v x i * partialDeriv 3 (fun y => v y i) x) t 0
        - layerIntegral L₁ L₂ h (gradSq v) t := by
  have hvj : ∀ j, ContDiff ℝ 2 fun y => v y j := contDiff_pi.1 hv
  have hv1 : ∀ j, ContDiff ℝ 1 fun y => v y j := fun j => (hvj j).of_le one_le_two
  have hd : ∀ (κ : Fin 4) (j : Fin 3), Continuous (partialDeriv κ fun y => v y j) :=
    fun _ j => continuous_partialDeriv (hv1 j)
  have c1 : ∀ i : Fin 3, Continuous fun x => v x i * spatialLaplacian (fun y => v y i) x :=
    fun i => (hv1 i).continuous.mul (continuous_finsetSum _ fun j _ =>
      continuous_partialDeriv (contDiff_partialDeriv (n := 1) (hvj i)))
  have c2 : ∀ i : Fin 3, Continuous fun x => v x i * partialDeriv 3 (fun y => v y i) x :=
    fun i => (hv1 i).continuous.mul (hd 3 i)
  have c3 : ∀ i : Fin 3, Continuous fun x => ∑ j : Fin 3,
      partialDeriv j.succ (fun y => v y i) x * partialDeriv j.succ (fun y => v y i) x :=
    fun i => continuous_finsetSum _ fun j _ => (hd _ _).mul (hd _ _)
  have split : ∀ z, planeIntegral L₁ L₂
      (fun x => ∑ i : Fin 3, v x i * partialDeriv 3 (fun y => v y i) x) t z
        = ∑ i : Fin 3, planeIntegral L₁ L₂
          (fun x => v x i * partialDeriv 3 (fun y => v y i) x) t z := fun _ =>
    planeIntegral_sum _ fun i _ => c2 i
  have e : gradSq v = fun x => ∑ i : Fin 3, ∑ j : Fin 3,
      partialDeriv j.succ (fun y => v y i) x * partialDeriv j.succ (fun y => v y i) x := by
    funext x
    simp only [gradSq, pow_two]
  rw [layerIntegral_sum _ fun i _ => c1 i, split, split, e, layerIntegral_sum _ fun i _ => c3 i,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => layerIntegral_mul_laplacian (hv1 i) (hvj i)
    (pv.comp fun w => w i) (pv.comp fun w => w i) t

/-- The time derivative of `∫ f²`. -/
theorem hasDerivAt_layerIntegral_sq (hf : ContDiff ℝ 1 f) (t : ℝ) :
    HasDerivAt (layerIntegral L₁ L₂ h fun x => f x ^ 2)
      (2 * layerIntegral L₁ L₂ h (fun x => f x * partialDeriv 0 f x) t) t := by
  have key := hasDerivAt_layerIntegral_time (L₁ := L₁) (L₂ := L₂) (h := h) (hf.pow 2) t
  have e : partialDeriv 0 (fun x => f x ^ 2) = fun x => 2 * (f x * partialDeriv 0 f x) := by
    funext x
    have h3 := ((hf.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv
    unfold partialDeriv
    rw [h3]
    simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, _root_.smul_apply,
      smul_eq_mul]
    ring
  rwa [e, layerIntegral_const_mul] at key

/-- The time derivative of `½ ∫ |v|²`. -/
theorem hasDerivAt_layerIntegral_norm_sq (hv : ContDiff ℝ 1 v) (t : ℝ) :
    HasDerivAt (fun s => 1 / 2 * layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) s)
      (layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i * partialDeriv 0 (fun y => v y i) x) t)
      t := by
  have hvj : ∀ j, ContDiff ℝ 1 fun y => v y j := contDiff_pi.1 hv
  have hsq : ∀ s, layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) s
      = ∑ i : Fin 3, layerIntegral L₁ L₂ h (fun x => v x i ^ 2) s := fun s =>
    layerIntegral_sum _ fun i _ => (hvj i).continuous.pow 2
  have hder := (HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    hasDerivAt_layerIntegral_sq (L₁ := L₁) (L₂ := L₂) (h := h) (hvj i) t).const_mul (1 / 2 : ℝ)
  simp only [← hsq] at hder
  refine hder.congr_deriv ?_
  rw [layerIntegral_sum (F := fun i x => v x i * partialDeriv 0 (fun y => v y i) x) _ fun i _ =>
    (hvj i).continuous.mul (continuous_partialDeriv (hvj i)), ← Finset.mul_sum]
  ring

/-- **The energy identity** of a divergence-free periodic field that does not cross the walls and
obeys `∂ₜvᵢ + v · ∇vᵢ = −a ∂ᵢp + ν Δvᵢ + fᵢ` in the layer at the time `t`:
`d/dt ½∫|v|² = ν [∫∫ v · ∂₃v]₀ʰ − ν ∫|∇v|² + ∫ f · v`. -/
theorem hasDerivAt_layerIntegral_energy (hh : 0 ≤ h) {f : (Fin 4 → ℝ) → Fin 3 → ℝ}
    {p : (Fin 4 → ℝ) → ℝ} {a ν : ℝ} (hv : ContDiff ℝ 2 v) (hp : ContDiff ℝ 1 p)
    (hf : Continuous f) (pv : IsCellPeriodic L₁ L₂ v) (pp : IsCellPeriodic L₁ L₂ p)
    (hdiv : ∀ x y, ∀ z ∈ Icc 0 h, spatialDiv v (layerPoint t x y z) = 0)
    (h0 : ∀ x y, v (layerPoint t x y 0) 2 = 0) (h1 : ∀ x y, v (layerPoint t x y h) 2 = 0)
    (heq : ∀ x y, ∀ z ∈ Icc 0 h, ∀ i : Fin 3,
      partialDeriv 0 (fun w => v w i) (layerPoint t x y z)
        = -(∑ j : Fin 3, v (layerPoint t x y z) j
            * partialDeriv j.succ (fun w => v w i) (layerPoint t x y z))
          + -a * partialDeriv i.succ p (layerPoint t x y z)
          + ν * spatialLaplacian (fun w => v w i) (layerPoint t x y z)
          + f (layerPoint t x y z) i) :
    HasDerivAt (fun s => 1 / 2 * layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) s)
      (ν * (planeIntegral L₁ L₂
            (fun x => ∑ i : Fin 3, v x i * partialDeriv 3 (fun y => v y i) x) t h
          - planeIntegral L₁ L₂
            (fun x => ∑ i : Fin 3, v x i * partialDeriv 3 (fun y => v y i) x) t 0)
        - ν * layerIntegral L₁ L₂ h (gradSq v) t
        + layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, f x i * v x i) t) t := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le one_le_two
  have hvj : ∀ j, ContDiff ℝ 1 fun y => v y j := contDiff_pi.1 hv1
  have hvc : ∀ j, Continuous fun y => v y j := fun j => (hvj j).continuous
  have hd : ∀ (κ : Fin 4) (j : Fin 3), Continuous (partialDeriv κ fun y => v y j) :=
    fun _ j => continuous_partialDeriv (hvj j)
  -- the four terms of `∫ v · ∂ₜv`
  set A : (Fin 4 → ℝ) → ℝ := fun x => ∑ i : Fin 3, v x i
    * ∑ j : Fin 3, v x j * partialDeriv j.succ (fun y => v y i) x with hA
  set B : (Fin 4 → ℝ) → ℝ := fun x => ∑ i : Fin 3, v x i * partialDeriv i.succ p x with hB
  set C : (Fin 4 → ℝ) → ℝ := fun x => ∑ i : Fin 3, v x i * spatialLaplacian (fun y => v y i) x
    with hC
  set D : (Fin 4 → ℝ) → ℝ := fun x => ∑ i : Fin 3, f x i * v x i with hD
  have cA : Continuous A := continuous_finsetSum _ fun i _ => (hvc i).mul
    (continuous_finsetSum _ fun j _ => (hvc j).mul (hd _ _))
  have cB : Continuous B := continuous_finsetSum _ fun i _ =>
    (hvc i).mul (continuous_partialDeriv hp)
  have cC : Continuous C := continuous_finsetSum _ fun i _ => (hvc i).mul
    (continuous_finsetSum _ fun j _ => continuous_partialDeriv
      (contDiff_partialDeriv (n := 1) (contDiff_pi.1 hv i)))
  have cD : Continuous D := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hf).mul (hvc i)
  have key : layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i * partialDeriv 0 (fun y => v y i) x)
      t = layerIntegral L₁ L₂ h (fun x => -A x + -a * B x + ν * C x + D x) t := by
    refine layerIntegral_congr hh fun x y z hz => ?_
    simp only [hA, hB, hC, hD, heq x y z hz, Fin.sum_univ_three]
    ring
  have c1 : Continuous fun x => -A x := cA.neg
  have c2 : Continuous fun x => -a * B x := continuous_const.mul cB
  have c3 : Continuous fun x => ν * C x := continuous_const.mul cC
  have c12 := c1.fun_add c2
  have c123 := c12.fun_add c3
  rw [layerIntegral_add c123 cD, layerIntegral_add c12 c3, layerIntegral_add c1 c2,
    layerIntegral_neg, layerIntegral_const_mul, layerIntegral_const_mul] at key
  have eA : layerIntegral L₁ L₂ h A t = 0 :=
    layerIntegral_inner_convective hh hv pv hdiv h0 h1
  have eB : layerIntegral L₁ L₂ h B t = 0 :=
    layerIntegral_inner_gradient hh hp hv1 pp pv hdiv h0 h1
  have eC := layerIntegral_inner_laplacian (h := h) hv pv t
  rw [← hC] at eC
  rw [eA, eB, eC, neg_zero, mul_zero, add_zero, zero_add] at key
  refine (hasDerivAt_layerIntegral_norm_sq hv1 t).congr_deriv ?_
  rw [key]
  ring

end PhysicsMath.Mathematics
