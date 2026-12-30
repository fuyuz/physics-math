module

public import PhysicsMath.Mathematics.LayerGradient
public import PhysicsMath.Mathematics.LayerInequalities

/-!
# Inequalities in a layer, column by column

The one-dimensional inequalities of `LayerInequalities` integrated over the cross-section of a
periodic layer. Pure analysis; no physical assumption is used.

## Main results
- `abs_integral_planeIntegral_mul_le`: for `F`, `G` that vanish on one face of the slab
  `a ≤ x₃ ≤ b`, `|∫ F G| ≤ (b - a)²/4 (s ∫ (∂₃F)² + s⁻¹ ∫ (∂₃G)²)`
- `wirtinger_layer`: `(π/h)² ∫ F² ≤ ∫ (∂₃F)²` if `F` vanishes at both walls
- `planeIntegral_normal_eq_zero`: a divergence-free periodic field with `v₃ = 0` at the lower wall
  has no mean normal component at any height
-/

@[expose] public section

open MeasureTheory Set intervalIntegral Real

namespace PhysicsMath.Mathematics

variable {L₁ L₂ h t a b : ℝ} {F G : (Fin 4 → ℝ) → ℝ}

/-- The derivative of a column is the derivative in `x₃`. -/
theorem deriv_column (hF : Differentiable ℝ F) (t x y : ℝ) :
    deriv (fun z => F (layerPoint t x y z)) = fun z => partialDeriv 3 F (layerPoint t x y z) :=
  funext fun z => (hasDerivAt_comp_three hF t x y z).deriv

theorem contDiff_column {n : ℕ∞} (hF : ContDiff ℝ n F) (t x y : ℝ) :
    ContDiff ℝ n fun z => F (layerPoint t x y z) := by
  refine hF.comp (contDiff_pi.2 fun i => ?_)
  fin_cases i <;> first
    | exact contDiff_const
    | exact contDiff_id

private theorem integral_column_mono (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) {P Q : ℝ → ℝ → ℝ}
    (hP : Continuous P.uncurry) (hQ : Continuous Q.uncurry) (h : ∀ x y, P x y ≤ Q x y) :
    ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, P x y
      ≤ ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, Q x y :=
  integral_mono_on hL₁
    ((continuous_parametric_intervalIntegral_of_continuous' hP _ _).intervalIntegrable _ _)
    ((continuous_parametric_intervalIntegral_of_continuous' hQ _ _).intervalIntegrable _ _)
    fun x _ => integral_mono_on hL₂ ((hP.comp (Continuous.prodMk_right x)).intervalIntegrable _ _)
      ((hQ.comp (Continuous.prodMk_right x)).intervalIntegrable _ _) fun y _ => h x y

private theorem continuous_columnIntegral (hF : Continuous F) (t a b : ℝ) :
    Continuous (Function.uncurry fun x y => ∫ z in a..b, F (layerPoint t x y z)) :=
  continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (q : ℝ × ℝ) z => F (layerPoint t q.1 q.2 z))
    (hF.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))) _ _

/-- A product of two functions that vanish on the same face of a slab is bounded by the squares of
their derivatives normal to the face. -/
theorem abs_integral_planeIntegral_mul_le (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hF : ContDiff ℝ 1 F)
    (hG : ContDiff ℝ 1 G) (hab : a ≤ b)
    (h0 : (∀ x y, F (layerPoint t x y a) = 0 ∧ G (layerPoint t x y a) = 0)
      ∨ ∀ x y, F (layerPoint t x y b) = 0 ∧ G (layerPoint t x y b) = 0)
    {s : ℝ} (hs : 0 < s) :
    |∫ z in a..b, planeIntegral L₁ L₂ (fun x => F x * G x) t z|
      ≤ (b - a) ^ 2 / 4 * (s * (∫ z in a..b,
            planeIntegral L₁ L₂ (fun x => partialDeriv 3 F x ^ 2) t z)
          + s⁻¹ * ∫ z in a..b, planeIntegral L₁ L₂ (fun x => partialDeriv 3 G x ^ 2) t z) := by
  have cF := continuous_partialDeriv (i := 3) hF
  have cG := continuous_partialDeriv (i := 3) hG
  have cFG : Continuous fun x => F x * G x := hF.continuous.mul hG.continuous
  set C : (Fin 4 → ℝ) → ℝ := fun x => (b - a) ^ 2 / 4
    * (s * partialDeriv 3 F x ^ 2 + s⁻¹ * partialDeriv 3 G x ^ 2) with hC
  have cC : Continuous C := continuous_const.mul
    ((continuous_const.mul (cF.pow 2)).add (continuous_const.mul (cG.pow 2)))
  have col : ∀ x y, |∫ z in a..b, F (layerPoint t x y z) * G (layerPoint t x y z)|
      ≤ ∫ z in a..b, C (layerPoint t x y z) := by
    intro x y
    have hf := contDiff_column (n := 1) hF t x y
    have hg := contDiff_column (n := 1) hG t x y
    have key : |∫ z in a..b, F (layerPoint t x y z) * G (layerPoint t x y z)|
        ≤ (b - a) ^ 2 / 4 * (s * (∫ z in a..b, deriv (fun z => F (layerPoint t x y z)) z ^ 2)
          + s⁻¹ * ∫ z in a..b, deriv (fun z => G (layerPoint t x y z)) z ^ 2) := by
      rcases h0 with h0 | h0
      · exact abs_integral_mul_le_left hf hg (h0 x y).1 (h0 x y).2 hab hs
      · exact abs_integral_mul_le_right hf hg (h0 x y).1 (h0 x y).2 hab hs
    rw [deriv_column (hF.differentiable one_ne_zero),
      deriv_column (hG.differentiable one_ne_zero)] at key
    refine key.trans_eq ?_
    have i1 : IntervalIntegrable (fun z => s * partialDeriv 3 F (layerPoint t x y z) ^ 2)
        volume a b :=
      (continuous_const.mul ((continuous_column cF t x y).pow 2)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun z => s⁻¹ * partialDeriv 3 G (layerPoint t x y z) ^ 2)
        volume a b :=
      (continuous_const.mul ((continuous_column cG t x y).pow 2)).intervalIntegrable _ _
    simp only [hC]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hR : (∫ z in a..b, planeIntegral L₁ L₂ C t z)
      = (b - a) ^ 2 / 4 * (s * (∫ z in a..b,
            planeIntegral L₁ L₂ (fun x => partialDeriv 3 F x ^ 2) t z)
          + s⁻¹ * ∫ z in a..b, planeIntegral L₁ L₂ (fun x => partialDeriv 3 G x ^ 2) t z) := by
    have c1 : Continuous fun x => s * partialDeriv 3 F x ^ 2 := continuous_const.mul (cF.pow 2)
    have c2 : Continuous fun x => s⁻¹ * partialDeriv 3 G x ^ 2 := continuous_const.mul (cG.pow 2)
    have e : ∀ z, planeIntegral L₁ L₂ C t z = (b - a) ^ 2 / 4
        * (s * planeIntegral L₁ L₂ (fun x => partialDeriv 3 F x ^ 2) t z
          + s⁻¹ * planeIntegral L₁ L₂ (fun x => partialDeriv 3 G x ^ 2) t z) := fun z => by
      rw [hC, planeIntegral_const_mul, planeIntegral_add c1 c2, planeIntegral_const_mul,
        planeIntegral_const_mul]
    have j1 : IntervalIntegrable (fun z => s
        * planeIntegral L₁ L₂ (fun x => partialDeriv 3 F x ^ 2) t z) volume a b :=
      (intervalIntegrable_planeIntegral (cF.pow 2) _ _ _).const_mul _
    have j2 : IntervalIntegrable (fun z => s⁻¹
        * planeIntegral L₁ L₂ (fun x => partialDeriv 3 G x ^ 2) t z) volume a b :=
      (intervalIntegrable_planeIntegral (cG.pow 2) _ _ _).const_mul _
    simp only [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add j1 j2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [← hR, integral_planeIntegral_eq_column cFG, integral_planeIntegral_eq_column cC, abs_le]
  have m1 := integral_column_mono hL₁ hL₂ (continuous_columnIntegral cFG t a b)
    (continuous_columnIntegral cC t a b) fun x y => (le_abs_self _).trans (col x y)
  have cn : Continuous fun x => -(F x * G x) := cFG.neg
  have m2 := integral_column_mono hL₁ hL₂ (continuous_columnIntegral cn t a b)
    (continuous_columnIntegral cC t a b) fun x y => by
      rw [intervalIntegral.integral_neg]
      exact (neg_le_abs _).trans (col x y)
  simp only [intervalIntegral.integral_neg] at m2
  exact ⟨neg_le.1 m2, m1⟩

/-- **Wirtinger's inequality in the layer** for a function that vanishes at both walls. -/
theorem wirtinger_layer (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hh : 0 < h) (hF : ContDiff ℝ 1 F)
    (h0 : ∀ x y, F (layerPoint t x y 0) = 0) (h1 : ∀ x y, F (layerPoint t x y h) = 0) :
    (π / h) ^ 2 * layerIntegral L₁ L₂ h (fun x => F x ^ 2) t
      ≤ layerIntegral L₁ L₂ h (fun x => partialDeriv 3 F x ^ 2) t := by
  have cF := continuous_partialDeriv (i := 3) hF
  have c1 : Continuous fun x => (π / h) ^ 2 * F x ^ 2 :=
    continuous_const.mul (hF.continuous.pow 2)
  have c2 : Continuous fun x => partialDeriv 3 F x ^ 2 := cF.pow 2
  rw [← layerIntegral_const_mul]
  unfold layerIntegral
  rw [integral_planeIntegral_eq_column c1, integral_planeIntegral_eq_column c2]
  refine integral_column_mono hL₁ hL₂ (continuous_columnIntegral c1 t 0 h)
    (continuous_columnIntegral c2 t 0 h) fun x y => ?_
  have w := wirtinger (contDiff_column (n := 1) hF t x y) hh (h0 x y) (h1 x y)
  rw [deriv_column (hF.differentiable one_ne_zero)] at w
  rwa [intervalIntegral.integral_const_mul]

/-- A divergence-free periodic field with `v₃ = 0` at the lower wall has `∫∫ v₃ = 0` at every
height. -/
theorem planeIntegral_normal_eq_zero {v : (Fin 4 → ℝ) → Fin 3 → ℝ} (hv : ContDiff ℝ 1 v)
    (pv : IsCellPeriodic L₁ L₂ v)
    (hdiv : ∀ x y, ∀ z ∈ Icc 0 h, spatialDiv v (layerPoint t x y z) = 0)
    (h0 : ∀ x y, v (layerPoint t x y 0) 2 = 0) {z : ℝ} (hz : z ∈ Icc 0 h) :
    planeIntegral L₁ L₂ (fun x => v x 2) t z = 0 := by
  have hvj : ∀ j, ContDiff ℝ 1 fun y => v y j := contDiff_pi.1 hv
  have key := layerIntegral_transport (L₁ := L₁) (L₂ := L₂) (h := z) (t := t) (F := fun _ => 1)
    hz.1 contDiff_const hv (fun _ => ⟨rfl, rfl⟩) pv
    (fun x y w hw => hdiv x y w ⟨hw.1, hw.2.trans hz.2⟩)
  have z0 : planeIntegral L₁ L₂ (fun x => v x 2) t 0 = 0 := by
    rw [planeIntegral_congr (g := fun _ => 0) h0, planeIntegral_const, mul_zero]
  simp only [partialDeriv_const, mul_zero, Finset.sum_const_zero, one_mul, z0, sub_zero] at key
  rw [← key]
  simp [layerIntegral, planeIntegral]

end PhysicsMath.Mathematics
