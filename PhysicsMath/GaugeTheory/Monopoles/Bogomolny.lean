module

public import PhysicsMath.GaugeTheory.Instantons.Bound
public import PhysicsMath.GaugeTheory.YangMills.FieldStrength
public import PhysicsMath.GaugeTheory.YangMills.TraceForm

/-!
# Static fields: the equation of Bogomolny

For a Euclidean gauge field that does not depend on `x⁰` the component `Φ = A₀` is a field in the
adjoint representation, and the gauge field with the Lagrangian of Yang, Mills and Higgs at
vanishing potential is obtained: `F_0i = -D_i Φ`, and with `B_i = ½ ε_ijk F_jk`
self-duality is the first-order equation `B = -DΦ`, anti-self-duality `B = DΦ`. With the norm
`|X|² = -2 tr X²` the energy density `|B|²/2 + |DΦ|²/2` is half the density of the Euclidean
action, and `∑_i ⟨B_i, D_iΦ⟩ = ∑_i ∂_i ⟨B_i, Φ⟩` is a divergence.

## Physical assumptions
The energy `(1/g²) ∫ (|B|²/2 + |DΦ|²/2) d³x` of static fields is an input that describes the
system.

## Main definitions
- `IsStatic A`, `higgsField A`, `magneticField A`, `higgsDeriv A`
- `adjointNormSq X = -2 tr X²`, `monopoleDensity A`, `monopoleEnergy g A`

## Main results
- `fieldStrength_zero_succ`: `F_0i = -D_iΦ`
- `dualStrength_eq_iff_magneticField`: self-duality is `B = -DΦ`
- `monopoleDensity_eq_actionDensity`
- `sum_traceForm_magneticField_higgsDeriv`: the divergence identity
- `monopoleDensity_eq_sq_add_divergence`

## References
- E. B. Bogomolny, *The stability of classical solutions*, Sov. J. Nucl. Phys. **24**, 449 (1976)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.GaugeTheory.YangMills PhysicsMath.GaugeTheory.Instantons MeasureTheory
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.Monopoles

variable {n : ℕ} {A : Potential n} {x : FourVector}

/-- A **static** potential: its derivative in `x⁰` vanishes. A differentiable potential then does
not depend on `x⁰`. -/
def IsStatic (A : Potential n) : Prop := ∀ x μ, partialDeriv 0 (fun y => A y μ) x = 0

/-- The **Higgs field** `Φ = A₀`. -/
def higgsField (A : Potential n) (x : FourVector) : CMatrix n := A x 0

/-- The covariant derivative `D_iΦ` in the three directions of space. -/
noncomputable def higgsDeriv (A : Potential n) (x : FourVector) (i : Fin 3) : CMatrix n :=
  covAdj A (higgsField A) x i.succ

/-- The **magnetic field** `B_i = ½ ε_ijk F_jk`. -/
noncomputable def magneticField (A : Potential n) (x : FourVector) : Fin 3 → CMatrix n :=
  ![fieldStrength A x 2 3, fieldStrength A x 3 1, fieldStrength A x 1 2]

/-- **`F_0i = -D_iΦ`** for static fields. -/
theorem fieldStrength_zero_succ (h : IsStatic A) (x : FourVector) (i : Fin 3) :
    fieldStrength A x 0 i.succ = -higgsDeriv A x i := by
  unfold fieldStrength higgsDeriv covAdj higgsField
  rw [h x, Ring.lie_def, Ring.lie_def]
  abel

/-- **Self-duality of static fields is `B = -DΦ`**, anti-self-duality `B = DΦ`. -/
theorem dualStrength_eq_iff_magneticField (h : IsStatic A) (x : FourVector) {s : ℝ}
    (hs : s ^ 2 = 1) :
    (dualStrength A x = fun μ ν => s • fieldStrength A x μ ν) ↔
      ∀ i, magneticField A x i = -(s • higgsDeriv A x i) := by
  have h1 : fieldStrength A x 0 1 = -higgsDeriv A x 0 := fieldStrength_zero_succ h x 0
  have h2 : fieldStrength A x 0 2 = -higgsDeriv A x 1 := fieldStrength_zero_succ h x 1
  have h3 : fieldStrength A x 0 3 = -higgsDeriv A x 2 := fieldStrength_zero_succ h x 2
  have h31 : fieldStrength A x 3 1 = -fieldStrength A x 1 3 := fieldStrength_antisymm A x 3 1
  constructor
  · intro hd i
    have e : ∀ μ ν, dualStrength A x μ ν = s • fieldStrength A x μ ν := fun μ ν =>
      congrFun (congrFun hd μ) ν
    simp only [dualStrength_eq] at e
    have e1 : fieldStrength A x 2 3 = s • fieldStrength A x 0 1 := e 0 1
    have e2 : -fieldStrength A x 1 3 = s • fieldStrength A x 0 2 := e 0 2
    have e3 : fieldStrength A x 1 2 = s • fieldStrength A x 0 3 := e 0 3
    fin_cases i
    · change fieldStrength A x 2 3 = -(s • higgsDeriv A x 0)
      rw [e1, h1, smul_neg]
    · change fieldStrength A x 3 1 = -(s • higgsDeriv A x 1)
      rw [h31, e2, h2, smul_neg]
    · change fieldStrength A x 1 2 = -(s • higgsDeriv A x 2)
      rw [e3, h3, smul_neg]
  · intro hB
    have htt : ∀ X : CMatrix n, s • s • X = X := fun X => by
      rw [smul_smul, ← sq, hs, one_smul]
    have b1 : fieldStrength A x 2 3 = s • fieldStrength A x 0 1 := by
      rw [h1, smul_neg]
      exact hB 0
    have b2 : fieldStrength A x 1 3 = -(s • fieldStrength A x 0 2) := by
      have : fieldStrength A x 3 1 = -(s • higgsDeriv A x 1) := hB 1
      rw [h31, neg_inj] at this
      rw [h2, smul_neg, neg_neg, this]
    have b3 : fieldStrength A x 1 2 = s • fieldStrength A x 0 3 := by
      rw [h3, smul_neg]
      exact hB 2
    have c1 : s • fieldStrength A x 2 3 = fieldStrength A x 0 1 := by rw [b1, htt]
    have c2 : s • fieldStrength A x 1 3 = -fieldStrength A x 0 2 := by rw [b2, smul_neg, htt]
    have c3 : s • fieldStrength A x 1 2 = fieldStrength A x 0 3 := by rw [b3, htt]
    rw [dualStrength_eq]
    funext μ ν
    have a : ∀ μ ν, fieldStrength A x μ ν = -fieldStrength A x ν μ := fieldStrength_antisymm A x
    fin_cases μ <;> fin_cases ν <;>
      simp [fieldStrength_self, a 1 0, a 2 0, a 3 0, a 2 1, a 3 1, a 3 2, b1, b2, b3, htt]

/-! ### Energy -/

/-- The norm `|X|² = -2 tr X²`, in which the generators `-iσ_a/2` of `su(2)` are orthonormal. -/
noncomputable def adjointNormSq (X : CMatrix n) : ℝ := -(2 * traceForm n X X)

/-- The **energy density** `|B|²/2 + |DΦ|²/2` of static fields. -/
noncomputable def monopoleDensity (A : Potential n) (x : FourVector) : ℝ :=
  ∑ i, (adjointNormSq (magneticField A x i) + adjointNormSq (higgsDeriv A x i)) / 2

/-- The **energy** `(1/g²) ∫ (|B|²/2 + |DΦ|²/2) d³x`, evaluated at `x⁰ = 0`. It is meaningful if the
density is integrable. -/
noncomputable def monopoleEnergy (g : ℝ) (A : Potential n) : ℝ :=
  (∫ y : Fin 3 → ℝ, monopoleDensity A (Fin.cons 0 y)) / g ^ 2

/-- For static fields the energy density is half the density of the Euclidean action. -/
theorem monopoleDensity_eq_actionDensity (h : IsStatic A) (x : FourVector) :
    monopoleDensity A x
      = actionDensity A x / 2 := by
  have h1 : fieldStrength A x 0 1 = -higgsDeriv A x 0 := fieldStrength_zero_succ h x 0
  have h2 : fieldStrength A x 0 2 = -higgsDeriv A x 1 := fieldStrength_zero_succ h x 1
  have h3 : fieldStrength A x 0 3 = -higgsDeriv A x 2 := fieldStrength_zero_succ h x 2
  have a : ∀ μ ν, fieldStrength A x ν μ = -fieldStrength A x μ ν := fun μ ν =>
    fieldStrength_antisymm A x ν μ
  simp only [monopoleDensity, actionDensity, adjointNormSq, magneticField, Fin.sum_univ_three,
    Fin.sum_univ_four, fieldStrength_self, a 0 1, a 0 2, a 0 3, a 1 2, a 2 3, a 1 3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, map_neg, LinearMap.neg_apply, map_zero, neg_neg, h1, h2, h3]
  ring

/-! ### The divergence -/

private theorem differentiableAt_higgsDeriv_data (hA : ContDiff ℝ 2 A) :
    (∀ μ ν, DifferentiableAt ℝ (fun y => fieldStrength A y μ ν) x) ∧
      DifferentiableAt ℝ (higgsField A) x :=
  ⟨fun μ ν => (contDiff_fieldStrength (m := 1) hA μ ν).differentiable one_ne_zero x,
    (contDiff_component hA 0).differentiable two_ne_zero x⟩

/-- **The divergence identity** `∑_i ∂_i ⟨B_i, Φ⟩ = ∑_i ⟨B_i, D_iΦ⟩`, by the identity of
Bianchi. -/
theorem sum_traceForm_magneticField_higgsDeriv (hA : ContDiff ℝ 2 A) (x : FourVector) :
    ∑ i : Fin 3, partialDeriv i.succ
        (fun y => traceForm n (magneticField A y i) (higgsField A y)) x
      = ∑ i, traceForm n (magneticField A x i) (higgsDeriv A x i) := by
  obtain ⟨hF, hΦ⟩ := differentiableAt_higgsDeriv_data (x := x) hA
  have hB : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => magneticField A y i) x := fun i => by
    fin_cases i
    · exact hF 2 3
    · exact hF 3 1
    · exact hF 1 2
  have h1 : ∀ i : Fin 3, partialDeriv i.succ
      (fun y => traceForm n (magneticField A y i) (higgsField A y)) x
      = traceForm n (covAdj A (fun y => magneticField A y i) x i.succ) (higgsField A x)
        + traceForm n (magneticField A x i) (higgsDeriv A x i) := fun i => by
    have h := traceForm_lie (magneticField A x i) (higgsField A x) (A x i.succ)
    rw [partialDeriv_bilinearMap (traceForm n) (hB i) hΦ]
    simp only [covAdj, higgsDeriv, map_add, LinearMap.add_apply]
    rw [h]
    ring
  have hb : ∑ i : Fin 3, covAdj A (fun y => magneticField A y i) x i.succ = 0 := by
    rw [Fin.sum_univ_three]
    exact bianchi hA x 1 2 3
  simp only [h1, Finset.sum_add_distrib]
  rw [← LinearMap.sum_apply, ← map_sum, hb, map_zero, LinearMap.zero_apply, zero_add]

/-- **The decomposition of Bogomolny**: for either sign `s`,
`|B|²/2 + |DΦ|²/2 = |B + s DΦ|²/2 + 2 s ∑_i ∂_i ⟨B_i, Φ⟩`. -/
theorem monopoleDensity_eq_sq_add_divergence (hA : ContDiff ℝ 2 A) {s : ℝ} (hs : s ^ 2 = 1)
    (x : FourVector) :
    monopoleDensity A x
      = ∑ i, adjointNormSq (magneticField A x i + s • higgsDeriv A x i) / 2
        + 2 * s * ∑ i : Fin 3, partialDeriv i.succ
          (fun y => traceForm n (magneticField A y i) (higgsField A y)) x := by
  rw [sum_traceForm_magneticField_higgsDeriv hA, monopoleDensity, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := traceForm_comm (higgsDeriv A x i) (magneticField A x i)
  simp only [adjointNormSq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, h]
  linear_combination (traceForm n (higgsDeriv A x i) (higgsDeriv A x i)) * hs

end PhysicsMath.GaugeTheory.Monopoles
