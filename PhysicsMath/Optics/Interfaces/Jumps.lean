module

public import PhysicsMath.Mathematics.HalfSpaceWeak
public import PhysicsMath.Optics.Interfaces.Postulates

/-!
# The jump conditions at a plane, derived from the weak form of Maxwell's equations

For fields that are continuously differentiable on each side of the plane `z = 0`, an equation of
Maxwell holds in the sense of distributions, integrated against smooth test fields of compact
support on spacetime, exactly if it holds classically on both sides and the fields satisfy a jump
condition at the plane. Surface charges and surface currents are sources concentrated on the plane.

Nothing is assumed about nature here: the theorems say what the distributional form of a first
order equation means for piecewise smooth fields.

## Main definitions
- `surfacePoint`: the point `(t, x, y, 0)` of the plane
- `IsWeakCurlEquation F₁ G₁ F₂ G₂ κ`: `∇ × F + ∂_t G = κ δ(z)` in the weak sense
- `IsWeakDivergenceEquation D₁ D₂ σ`: `∇ · D = σ δ(z)` in the weak sense

## Main results
- `isWeakCurlEquation_iff`: `∇ × F + ∂_t G = κ δ(z)` ⟺ classical on both sides and
  `n × (F₂ - F₁) = κ`, with `n` the unit vector in `z` direction
- `isWeakDivergenceEquation_iff`: `∇ · D = σ δ(z)` ⟺ classical on both sides and
  `D_z` jumps by `σ`

The measure on the plane is `dt dx dy`.

## References
- J. D. Jackson, *Classical Electrodynamics*, §I.5
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Optics.Interfaces

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The point `(t, x, y, 0)` of the plane `z = 0`. -/
def surfacePoint (y : Fin 3 → ℝ) : FourVector :=
  (3 : Fin 4).insertNth (0 : ℝ) y

@[simp]
theorem surfacePoint_three (y : Fin 3 → ℝ) : surfacePoint y 3 = 0 :=
  Fin.insertNth_apply_same _ _ _

theorem forall_interface_iff {P : FourVector → Prop} :
    (∀ x : FourVector, x 3 = 0 → P x) ↔ ∀ y, P (surfacePoint y) := by
  refine ⟨fun h y => h _ (surfacePoint_three y), fun h x hx => ?_⟩
  have e : surfacePoint ((3 : Fin 4).removeNth x) = x := by
    rw [surfacePoint, ← hx]
    exact Fin.insertNth_self_removeNth _ _
  exact e ▸ h _

theorem continuous_surfacePoint : Continuous surfacePoint :=
  continuous_insertNth_zero 3

/-- The field that is `F₁` in the half-space `z ≤ 0` and `F₂` in `z > 0`. -/
noncomputable abbrev glue (F₁ F₂ : VectorField V) : VectorField V :=
  piecewiseField 3 F₁ F₂

/-- **`∇ × F + ∂_t G = κ δ(z)` in the weak sense**: for every smooth test field `φ` of compact
support, `∫ (F · (∇ × φ) - G · ∂_t φ) d⁴x = ∫ κ · φ dt dx dy`. The fields are `F₁, G₁` for
`z ≤ 0` and `F₂, G₂` for `z > 0`. -/
def IsWeakCurlEquation (F₁ G₁ F₂ G₂ κ : VectorField V) : Prop :=
  ∀ φ : VectorField ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, ∑ j, (spatialCurl φ x j • glue F₁ F₂ x j
      - partialDeriv 0 (fun z => φ z j) x • glue G₁ G₂ x j)
      = ∫ y, ∑ j, φ (surfacePoint y) j • κ (surfacePoint y) j

/-- **`∇ · D = σ δ(z)` in the weak sense**: for every smooth test function `ψ` of compact support,
`-∫ D · ∇ψ d⁴x = ∫ σ ψ dt dx dy`. -/
def IsWeakDivergenceEquation (D₁ D₂ : VectorField V) (σ : FourVector → V) : Prop :=
  ∀ ψ : FourVector → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    -∫ x, ∑ i : Fin 3, partialDeriv i.succ ψ x • glue D₁ D₂ x i
      = ∫ y, ψ (surfacePoint y) • σ (surfacePoint y)

/-- The three spacetime fluxes whose divergences are the components of `∇ × F + ∂_t G`. -/
def curlFlux (F G : VectorField V) (j : Fin 3) (x : FourVector) : Fin 4 → V :=
  ![![G x 0, 0, F x 2, -F x 1], ![G x 1, -F x 2, 0, F x 0], ![G x 2, F x 1, -F x 0, 0]] j

/-- The spacetime flux `(0, D)` whose divergence is `∇ · D`. -/
def divFlux (D : VectorField V) (x : FourVector) : Fin 4 → V :=
  Fin.cons 0 (D x)

theorem contDiff_curlFlux {F G : VectorField V} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (j : Fin 3) : ContDiff ℝ 1 (curlFlux F G j) := by
  have hF' : ∀ i, ContDiff ℝ 1 fun x => F x i := contDiff_pi.1 hF
  have hG' : ∀ i, ContDiff ℝ 1 fun x => G x i := contDiff_pi.1 hG
  refine contDiff_pi.2 fun μ => ?_
  fin_cases j <;> fin_cases μ <;> simp [curlFlux] <;>
    first
      | exact hF' _
      | exact hG' _
      | exact (hF' _).neg
      | exact contDiff_const

theorem contDiff_divFlux {D : VectorField V} (hD : ContDiff ℝ 1 D) : ContDiff ℝ 1 (divFlux D) := by
  refine contDiff_pi.2 fun μ => ?_
  refine Fin.cases ?_ (fun i => ?_) μ
  · simpa [divFlux] using contDiff_const
  · simpa [divFlux] using contDiff_pi.1 hD i

theorem fluxDivergence_curlFlux (F G : VectorField V) (j : Fin 3) (x : FourVector) :
    fluxDivergence (curlFlux F G j) x = spatialCurl F x j + partialDeriv 0 (fun y => G y j) x := by
  fin_cases j <;>
    simp [fluxDivergence, curlFlux, spatialCurl, Fin.sum_univ_four, partialDeriv_neg] <;> abel

theorem fluxDivergence_divFlux (D : VectorField V) (x : FourVector) :
    fluxDivergence (divFlux D) x = spatialDiv D x := by
  rw [fluxDivergence, spatialDiv, Fin.sum_univ_succ]
  simp [divFlux]

theorem sum_curlTest (F₁ G₁ F₂ G₂ : VectorField V) (φ : VectorField ℝ) (x : FourVector) :
    ∑ j, (spatialCurl φ x j • glue F₁ F₂ x j
      - partialDeriv 0 (fun z => φ z j) x • glue G₁ G₂ x j)
      = -∑ j, ∑ μ, partialDeriv μ (fun z => φ z j) x
          • piecewiseField 3 (curlFlux F₁ G₁ j) (curlFlux F₂ G₂ j) x μ := by
  have h : ∀ j μ, piecewiseField 3 (curlFlux F₁ G₁ j) (curlFlux F₂ G₂ j) x μ
      = curlFlux (glue F₁ F₂) (glue G₁ G₂) j x μ := by
    intro j μ
    by_cases hx : x 3 ≤ 0 <;> simp only [glue, piecewiseField, curlFlux, hx, ite_true, ite_false]
  simp only [h]
  simp [curlFlux, spatialCurl, Fin.sum_univ_three, Fin.sum_univ_four, sub_smul]
  abel

variable [CompleteSpace V]

/-- **The jump condition of a curl equation**: for fields that are `C¹` on both sides,
`∇ × F + ∂_t G = κ δ(z)` holds weakly if and only if `∇ × F + ∂_t G = 0` on both closed half-spaces
and `n × (F₂ - F₁) = κ` on the plane, with `n` the unit vector in the `z` direction. -/
theorem isWeakCurlEquation_iff {F₁ G₁ F₂ G₂ κ : VectorField V} (hF₁ : ContDiff ℝ 1 F₁)
    (hG₁ : ContDiff ℝ 1 G₁) (hF₂ : ContDiff ℝ 1 F₂) (hG₂ : ContDiff ℝ 1 G₂) (hκ : Continuous κ) :
    IsWeakCurlEquation F₁ G₁ F₂ G₂ κ ↔
      (∀ x : FourVector, x 3 ≤ 0 → ∀ j, spatialCurl F₁ x j + partialDeriv 0 (fun y => G₁ y j) x = 0)
      ∧ (∀ x : FourVector, 0 ≤ x 3 → ∀ j,
          spatialCurl F₂ x j + partialDeriv 0 (fun y => G₂ y j) x = 0)
      ∧ ∀ x : FourVector, x 3 = 0 →
          -(F₂ x 1 - F₁ x 1) = κ x 0 ∧ F₂ x 0 - F₁ x 0 = κ x 1 ∧ 0 = κ x 2 := by
  have h := weakDivergence_family_iff (d := 3) (V := V) (Φ₁ := curlFlux F₁ G₁)
    (Φ₂ := curlFlux F₂ G₂) (contDiff_curlFlux hF₁ hG₁) (contDiff_curlFlux hF₂ hG₂)
    (τ := fun j y => κ (surfacePoint y) j)
    (fun j => (continuous_apply j).comp (hκ.comp continuous_surfacePoint)) 3
  have e : IsWeakCurlEquation F₁ G₁ F₂ G₂ κ ↔
      ∀ φ : FourVector → Fin 3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        -∫ x, ∑ j, ∑ μ, partialDeriv μ (fun z => φ z j) x
            • piecewiseField 3 (curlFlux F₁ G₁ j) (curlFlux F₂ G₂ j) x μ
          = ∫ y : Fin 3 → ℝ, ∑ j, φ ((3 : Fin 4).insertNth 0 y) j • κ (surfacePoint y) j := by
    refine forall_congr' fun φ => forall_congr' fun _ => forall_congr' fun _ => ?_
    simp only [sum_curlTest, integral_neg, surfacePoint]
  rw [e, h, forall_interface_iff]
  simp only [fluxDivergence_curlFlux]
  constructor
  · intro hh
    refine ⟨fun x hx j => (hh j).1 x hx, fun x hx j => (hh j).2.1 x hx, fun y => ?_⟩
    have h0 := (hh 0).2.2 y
    have h1 := (hh 1).2.2 y
    have h2 := (hh 2).2.2 y
    simp [curlFlux] at h0 h1 h2
    refine ⟨?_, h1, h2⟩
    rw [← h0]
    simp only [surfacePoint]
    abel
  · rintro ⟨hd₁, hd₂, hj⟩ j
    refine ⟨fun x hx => hd₁ x hx j, fun x hx => hd₂ x hx j, fun y => ?_⟩
    obtain ⟨h0, h1, h2⟩ := hj y
    fin_cases j
    · simp [curlFlux]
      rw [← h0]
      simp only [surfacePoint]
      abel
    · simp [curlFlux]
      exact h1
    · simp [curlFlux]
      exact h2

/-- **The jump condition of a divergence equation**: for fields that are `C¹` on both sides,
`∇ · D = σ δ(z)` holds weakly if and only if `∇ · D = 0` on both closed half-spaces and the normal
component `D_z` jumps by `σ`. -/
theorem isWeakDivergenceEquation_iff {D₁ D₂ : VectorField V} {σ : FourVector → V}
    (h₁ : ContDiff ℝ 1 D₁) (h₂ : ContDiff ℝ 1 D₂) (hσ : Continuous σ) :
    IsWeakDivergenceEquation D₁ D₂ σ ↔
      (∀ x : FourVector, x 3 ≤ 0 → spatialDiv D₁ x = 0)
      ∧ (∀ x : FourVector, 0 ≤ x 3 → spatialDiv D₂ x = 0)
      ∧ ∀ x : FourVector, x 3 = 0 → D₂ x 2 - D₁ x 2 = σ x := by
  have h := weakDivergence_iff (d := 3) (V := V) (contDiff_divFlux h₁) (contDiff_divFlux h₂)
    (τ := fun y => σ (surfacePoint y)) (hσ.comp continuous_surfacePoint) 3
  have e : IsWeakDivergenceEquation D₁ D₂ σ ↔
      ∀ ψ : FourVector → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        -∫ x, ∑ μ, partialDeriv μ ψ x • piecewiseField 3 (divFlux D₁) (divFlux D₂) x μ
          = ∫ y : Fin 3 → ℝ, ψ ((3 : Fin 4).insertNth 0 y) • σ (surfacePoint y) := by
    refine forall_congr' fun ψ => forall_congr' fun _ => forall_congr' fun _ => ?_
    have hx : ∀ x, ∑ μ, partialDeriv μ ψ x • piecewiseField 3 (divFlux D₁) (divFlux D₂) x μ
        = ∑ i : Fin 3, partialDeriv i.succ ψ x • glue D₁ D₂ x i := by
      intro x
      have hp : piecewiseField 3 (divFlux D₁) (divFlux D₂) x = divFlux (glue D₁ D₂) x := by
        by_cases h3 : x 3 ≤ 0 <;> simp only [glue, piecewiseField, divFlux, h3, ite_true, ite_false]
      rw [hp, Fin.sum_univ_succ]
      simp [divFlux]
    simp only [hx, surfacePoint]
  rw [e, h, forall_interface_iff]
  have h3 : (3 : Fin 4) = Fin.succ (2 : Fin 3) := by decide
  have hj : ∀ (D : VectorField V) (x : FourVector), divFlux D x 3 = D x 2 := fun D x => by
    rw [h3]
    simp only [divFlux, Fin.cons_succ]
  simp only [fluxDivergence_divFlux, hj, surfacePoint]

end PhysicsMath.Optics.Interfaces
