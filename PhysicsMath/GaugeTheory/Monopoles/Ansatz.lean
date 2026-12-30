module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import PhysicsMath.GaugeTheory.Instantons.Su2Fields
public import PhysicsMath.GaugeTheory.Monopoles.Bogomolny
public import PhysicsMath.Mathematics.RadialLaplacianPointwise

/-!
# The spherically symmetric ansatz for a monopole

With `v` the three spatial coordinates, `r = |v|` and `t_a = -iσ_a/2`,
`Φ = ∑_a v_a H(r)/r² t_a` and `A_i = ∑_a ε_aij v_j (1 - K(r))/r² t_a`. For `v ≠ 0` the equation
`B = -DΦ` of Bogomolny holds if `r K' = -K H` and `r H' = H + 1 - K²`.

## Physical assumptions
The first-order equation `B = -DΦ` is that of static fields, see `Bogomolny.lean`.

## Main definitions
- `monopoleAnsatz H K`

## Main results
- `isStatic_monopoleAnsatz`
- `higgsDeriv_monopoleAnsatz`, `magneticField_monopoleAnsatz`
- `magneticField_eq_neg_higgsDeriv_of_radial`
- `adjointNormSq_higgsDeriv_monopoleAnsatz`: the energy density of each direction
- `neg_traceForm_magneticField_higgsField`: the magnetic field along `Φ`

## References
- G. 't Hooft, *Magnetic monopoles in unified gauge theories*, Nucl. Phys. B **79**, 276 (1974)
- M. K. Prasad, C. M. Sommerfield, *Exact Classical Solution for the 't Hooft Monopole and the
  Julia-Zee Dyon*, Phys. Rev. Lett. **35**, 760 (1975)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.GaugeTheory.YangMills PhysicsMath.GaugeTheory.Instantons
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.Monopoles

variable {H K : ℝ → ℝ} {x : FourVector}

/-- The components of the potential of the ansatz, with the Higgs field in the direction `0`. -/
noncomputable def monopoleComponents (h k : (Fin 3 → ℝ) → ℝ) (x : FourVector) (a : Fin 3) :
    Fin 4 → ℝ :=
  Fin.cons (Fin.tail x a * h (Fin.tail x))
    fun i => crossProduct (Pi.single i 1) (Fin.tail x) a * k (Fin.tail x)

/-- **The ansatz** `Φ = ∑ v_a H(r)/r² t_a`, `A_i = ∑ ε_aij v_j (1 - K(r))/r² t_a`. -/
noncomputable def monopoleAnsatz (H K : ℝ → ℝ) : Potential 2 :=
  su2Potential (monopoleComponents (fun v => H (radius v) / radius v ^ 2)
    fun v => (1 - K (radius v)) / radius v ^ 2)

/-- A function of the spatial coordinates does not depend on `x⁰`. -/
private theorem partialDeriv_zero_comp_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) (x : FourVector) :
    partialDeriv 0 (fun y : FourVector => f (Fin.tail y)) x = 0 := by
  by_cases hd : DifferentiableAt ℝ (fun y : FourVector => f (Fin.tail y)) x
  · have h0 : x + (0 : ℝ) • (Pi.single 0 1 : FourVector) = x := by simp
    have h := hasDerivAt_line_partialDeriv (f := fun y : FourVector => f (Fin.tail y))
      (x := x) (i := 0) (t := 0) (by rwa [h0])
    rw [h0] at h
    have hc : (fun s : ℝ => f (Fin.tail (x + s • (Pi.single 0 1 : FourVector))))
        = fun _ => f (Fin.tail x) := by
      funext s
      congr 1
      funext i
      simp [Fin.tail, Fin.succ_ne_zero]
    rw [hc] at h
    exact h.unique (hasDerivAt_const _ _)
  · rw [partialDeriv, fderiv_zero_of_not_differentiableAt hd]
    rfl

private noncomputable def tailCLM : FourVector →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ

private theorem tailCLM_apply (y : FourVector) : tailCLM y = Fin.tail y := rfl

private theorem differentiableAt_comp_tail {f : (Fin 3 → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f (Fin.tail x)) :
    DifferentiableAt ℝ (fun y : FourVector => f (Fin.tail y)) x :=
  DifferentiableAt.comp x (g := f) (f := tailCLM) hf tailCLM.differentiableAt

private theorem partialDeriv_succ_comp_tail {f : (Fin 3 → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f (Fin.tail x)) (i : Fin 3) :
    partialDeriv i.succ (fun y : FourVector => f (Fin.tail y)) x
      = partialDeriv i f (Fin.tail x) := by
  have h := HasFDerivAt.comp x (g := f) (f := tailCLM) hf.hasFDerivAt tailCLM.hasFDerivAt
  have e : tailCLM (Pi.single i.succ 1) = Pi.single i 1 := by
    funext j
    simp [tailCLM_apply, Fin.tail, Pi.single_apply]
  rw [partialDeriv, partialDeriv]
  refine (congrArg (fun T : FourVector →L[ℝ] ℝ => T (Pi.single i.succ 1)) h.fderiv).trans ?_
  rw [ContinuousLinearMap.comp_apply, e]

/-- `∂_j (L v φ(r)) = L e_j φ(r) + L v φ'(r) v_j/r`. -/
private theorem partialDeriv_mul_radial (L : (Fin 3 → ℝ) →L[ℝ] ℝ) {φ : ℝ → ℝ} {φ' : ℝ}
    {v : Fin 3 → ℝ} (hv : v ≠ 0) (hφ : HasDerivAt φ φ' (radius v)) (j : Fin 3) :
    DifferentiableAt ℝ (fun w => L w * φ (radius w)) v ∧
    partialDeriv j (fun w => L w * φ (radius w)) v
      = L (Pi.single j 1) * φ (radius v) + L v * (φ' * (v j / radius v)) := by
  have hr : DifferentiableAt ℝ (fun w => φ (radius w)) v :=
    (hφ.comp_hasFDerivAt v (hasFDerivAt_radius hv)).differentiableAt
  refine ⟨L.differentiableAt.mul hr, ?_⟩
  have h := partialDeriv_bilinearMap (LinearMap.mul ℝ ℝ) (L.differentiableAt (x := v)) hr (i := j)
  simp only [LinearMap.mul_apply'] at h
  rw [h, partialDeriv_comp_radius hv hφ, partialDeriv, L.fderiv]

/-- The ansatz is static. -/
theorem isStatic_monopoleAnsatz (H K : ℝ → ℝ) : IsStatic (monopoleAnsatz H K) :=
  fun x μ => partialDeriv_zero_comp_tail (fun v => su2Combination fun a =>
    (Fin.cons (v a * (H (radius v) / radius v ^ 2)) fun i =>
      crossProduct (Pi.single i 1) v a * ((1 - K (radius v)) / radius v ^ 2) : Fin 4 → ℝ) μ) x

private theorem hasDerivAt_higgsProfile {r H' : ℝ} (hr : r ≠ 0) (hH : HasDerivAt H H' r) :
    HasDerivAt (fun r => H r / r ^ 2) (H' / r ^ 2 - 2 * H r / r ^ 3) r := by
  refine (hH.fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)).congr_deriv ?_
  push_cast
  field_simp

private theorem hasDerivAt_gaugeProfile {r K' : ℝ} (hr : r ≠ 0) (hK : HasDerivAt K K' r) :
    HasDerivAt (fun r => (1 - K r) / r ^ 2) (-K' / r ^ 2 - 2 * (1 - K r) / r ^ 3) r := by
  refine ((hK.const_sub 1).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)).congr_deriv ?_
  push_cast
  field_simp

private noncomputable def crossCLM (i a : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.proj a).comp (crossProduct (Pi.single i (1 : ℝ))))

/-- The derivatives of the components, at a point off the line `v = 0`. -/
private theorem components_deriv {H' K' : ℝ} (hv : Fin.tail x ≠ 0)
    (hH : HasDerivAt H H' (radius (Fin.tail x))) (hK : HasDerivAt K K' (radius (Fin.tail x))) :
    let v := Fin.tail x
    let r := radius v
    let α := monopoleComponents (fun v => H (radius v) / radius v ^ 2)
      fun v => (1 - K (radius v)) / radius v ^ 2
    (∀ a μ, DifferentiableAt ℝ (fun y => α y a μ) x) ∧
    (∀ a (j : Fin 3), partialDeriv j.succ (fun y => α y a 0) x
      = (Pi.single j 1 : Fin 3 → ℝ) a * (H r / r ^ 2)
        + v a * ((H' / r ^ 2 - 2 * H r / r ^ 3) * (v j / r))) ∧
    (∀ a (i j : Fin 3), partialDeriv j.succ (fun y => α y a i.succ) x
      = crossProduct (Pi.single i (1 : ℝ)) (Pi.single j 1) a * ((1 - K r) / r ^ 2)
        + crossProduct (Pi.single i (1 : ℝ)) v a
          * ((-K' / r ^ 2 - 2 * (1 - K r) / r ^ 3) * (v j / r))) := by
  intro v r α
  have hr : r ≠ 0 := (radius_pos hv).ne'
  have h0 := fun (a j : Fin 3) => partialDeriv_mul_radial
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a) hv
    (hasDerivAt_higgsProfile hr hH) j
  have h1 := fun (i a j : Fin 3) => partialDeriv_mul_radial (crossCLM i a) hv
    (hasDerivAt_gaugeProfile hr hK) j
  refine ⟨fun a μ => ?_, fun a j => ?_, fun a i j => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) μ
    · exact differentiableAt_comp_tail (h0 a 0).1
    · exact differentiableAt_comp_tail (h1 i a 0).1
  · exact (partialDeriv_succ_comp_tail (h0 a j).1 j).trans (h0 a j).2
  · exact (partialDeriv_succ_comp_tail (h1 i a j).1 j).trans (h1 i a j).2

/-- **The covariant derivative of the Higgs field**:
`D_iΦ_a = δ_ia HK/r² + v_i v_a (H'/r³ - H(1 + K)/r⁴)`. -/
theorem higgsDeriv_monopoleAnsatz {H' K' : ℝ} (hv : Fin.tail x ≠ 0)
    (hH : HasDerivAt H H' (radius (Fin.tail x))) (hK : HasDerivAt K K' (radius (Fin.tail x)))
    (i : Fin 3) :
    let v := Fin.tail x
    let r := radius v
    higgsDeriv (monopoleAnsatz H K) x i = su2Combination fun a =>
      H r * K r / r ^ 2 * (Pi.single i 1 : Fin 3 → ℝ) a
        + (H' / r ^ 3 - H r * (1 + K r) / r ^ 4) * v i * v a := by
  intro v r
  obtain ⟨hd, h0, -⟩ := components_deriv hv hH hK
  have hr : r ≠ 0 := (radius_pos hv).ne'
  have hr2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = r ^ 2 := by
    rw [radius_sq, radiusSq, Fin.sum_univ_three]
  have hΦ : higgsField (monopoleAnsatz H K) = fun y => su2Combination fun a =>
      monopoleComponents (fun v => H (radius v) / radius v ^ 2)
        (fun v => (1 - K (radius v)) / radius v ^ 2) y a 0 := rfl
  unfold higgsDeriv
  rw [hΦ, monopoleAnsatz, covAdj_su2Potential fun a => hd a 0]
  congr 1
  funext a
  rw [h0]
  change _ + crossProduct
      (fun b => crossProduct (Pi.single i 1) v b * ((1 - K r) / r ^ 2))
      (fun c => v c * (H r / r ^ 2)) a = _
  have e1 : radius v = r := rfl
  have e2 : Fin.tail x = v := rfl
  clear_value r v
  simp only [e2, e1]
  fin_cases i <;> fin_cases a <;>
    simp [cross_apply] <;> field_simp <;> (try rw [← hr2]) <;> ring

/-- **The magnetic field**: `B_ia = δ_ia K'/r - v_i v_a (K'/r³ + (1 - K²)/r⁴)`. -/
theorem magneticField_monopoleAnsatz {H' K' : ℝ} (hv : Fin.tail x ≠ 0)
    (hH : HasDerivAt H H' (radius (Fin.tail x))) (hK : HasDerivAt K K' (radius (Fin.tail x)))
    (i : Fin 3) :
    let v := Fin.tail x
    let r := radius v
    magneticField (monopoleAnsatz H K) x i = su2Combination fun a =>
      K' / r * (Pi.single i 1 : Fin 3 → ℝ) a
        + (-(K' / r ^ 3) - (1 - K r ^ 2) / r ^ 4) * v i * v a := by
  intro v r
  obtain ⟨hd, -, h1⟩ := components_deriv hv hH hK
  have hr : r ≠ 0 := (radius_pos hv).ne'
  have hr2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = r ^ 2 := by
    rw [radius_sq, radiusSq, Fin.sum_univ_three]
  have hF : ∀ j k : Fin 3, fieldStrength (monopoleAnsatz H K) x j.succ k.succ
      = su2Combination fun a => partialDeriv j.succ (fun y => monopoleComponents
            (fun v => H (radius v) / radius v ^ 2)
            (fun v => (1 - K (radius v)) / radius v ^ 2) y a k.succ) x
          - partialDeriv k.succ (fun y => monopoleComponents
            (fun v => H (radius v) / radius v ^ 2)
            (fun v => (1 - K (radius v)) / radius v ^ 2) y a j.succ) x
          + crossProduct
            (fun b => crossProduct (Pi.single j 1) v b * ((1 - K r) / r ^ 2))
            (fun c => crossProduct (Pi.single k 1) v c * ((1 - K r) / r ^ 2)) a :=
    fun j k => by
      rw [monopoleAnsatz, fieldStrength_su2Potential hd]
      rfl
  have key : ∀ j k : Fin 3, (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (1, 2, 0)
      ∨ (i, j, k) = (2, 0, 1) → fieldStrength (monopoleAnsatz H K) x j.succ k.succ
      = su2Combination fun a => K' / r * (Pi.single i 1 : Fin 3 → ℝ) a
        + (-(K' / r ^ 3) - (1 - K r ^ 2) / r ^ 4) * v i * v a := by
    intro j k h
    rw [hF]
    congr 1
    funext a
    rw [h1, h1]
    simp only [Prod.mk.injEq] at h
    have e1 : radius v = r := rfl
    have e2 : Fin.tail x = v := rfl
    clear_value r v
    simp only [e2, e1]
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      fin_cases a <;>
      simp [cross_apply] <;> field_simp <;> (try rw [← hr2]) <;>
      first | ring1 | linear_combination (r * K') * hr2
  fin_cases i
  · exact key 1 2 (Or.inl rfl)
  · exact key 2 0 (Or.inr (Or.inl rfl))
  · exact key 0 1 (Or.inr (Or.inr rfl))

/-- **The radial equations** `r K' = -K H` and `r H' = H + 1 - K²` give `B = -DΦ`. -/
theorem magneticField_eq_neg_higgsDeriv_of_radial {H' K' : ℝ} (hv : Fin.tail x ≠ 0)
    (hH : HasDerivAt H H' (radius (Fin.tail x))) (hK : HasDerivAt K K' (radius (Fin.tail x)))
    (eK : radius (Fin.tail x) * K' = -(K (radius (Fin.tail x)) * H (radius (Fin.tail x))))
    (eH : radius (Fin.tail x) * H'
      = H (radius (Fin.tail x)) + 1 - K (radius (Fin.tail x)) ^ 2) (i : Fin 3) :
    magneticField (monopoleAnsatz H K) x i = -higgsDeriv (monopoleAnsatz H K) x i := by
  rw [magneticField_monopoleAnsatz hv hH hK, higgsDeriv_monopoleAnsatz hv hH hK, ← map_neg]
  congr 1
  funext a
  have hr := (radius_pos hv).ne'
  set r := radius (Fin.tail x)
  have hK' : K' = -(K r * H r) / r := by
    field_simp
    linear_combination eK
  have hH' : H' = (H r + 1 - K r ^ 2) / r := by
    field_simp
    linear_combination eH
  simp only [Pi.neg_apply]
  rw [hK', hH']
  field_simp
  ring

/-- `∑_a (δ_ia P + Q v_i v_a)²` summed over `i`. -/
private theorem sum_adjointNormSq_radial (P Q : ℝ) (v : Fin 3 → ℝ) :
    ∑ i, adjointNormSq (su2Combination fun a => P * (Pi.single i 1 : Fin 3 → ℝ) a + Q * v i * v a)
      = 2 * P ^ 2 + (P + Q * ∑ i, v i ^ 2) ^ 2 := by
  simp only [adjointNormSq, traceForm_su2Combination, Fin.sum_univ_three, Pi.single_apply,
    Fin.reduceEq, ↓reduceIte]
  ring

/-- `∑_i |D_iΦ|² = 2 H²K²/r⁴ + (rH' - H)²/r⁴`. -/
theorem adjointNormSq_higgsDeriv_monopoleAnsatz {H' K' : ℝ} (hv : Fin.tail x ≠ 0)
    (hH : HasDerivAt H H' (radius (Fin.tail x))) (hK : HasDerivAt K K' (radius (Fin.tail x))) :
    let r := radius (Fin.tail x)
    ∑ i, adjointNormSq (higgsDeriv (monopoleAnsatz H K) x i)
      = 2 * (H r * K r) ^ 2 / r ^ 4 + (r * H' - H r) ^ 2 / r ^ 4 := by
  intro r
  have hr : r ≠ 0 := (radius_pos hv).ne'
  have hr2 : ∑ i, Fin.tail x i ^ 2 = r ^ 2 := (radius_sq _).symm
  simp only [higgsDeriv_monopoleAnsatz hv hH hK]
  rw [sum_adjointNormSq_radial, hr2]
  have e1 : radius (Fin.tail x) = r := rfl
  clear_value r
  rw [e1]
  field_simp
  ring

/-- The Higgs field has the length `H(r)/r`. -/
theorem adjointNormSq_higgsField_monopoleAnsatz (hv : Fin.tail x ≠ 0) :
    adjointNormSq (higgsField (monopoleAnsatz H K) x)
      = (H (radius (Fin.tail x)) / radius (Fin.tail x)) ^ 2 := by
  have hr := (radius_pos hv).ne'
  have hr2 : Fin.tail x 0 ^ 2 + Fin.tail x 1 ^ 2 + Fin.tail x 2 ^ 2 = radius (Fin.tail x) ^ 2 := by
    rw [radius_sq, radiusSq, Fin.sum_univ_three]
  have h : higgsField (monopoleAnsatz H K) x = su2Combination fun a =>
      Fin.tail x a * (H (radius (Fin.tail x)) / radius (Fin.tail x) ^ 2) := rfl
  rw [h, adjointNormSq, traceForm_su2Combination, Fin.sum_univ_three]
  field_simp
  linear_combination H (radius (Fin.tail x)) ^ 2 * hr2

/-- **The magnetic field along the Higgs field**:
`⟨B_i, Φ⟩ = -(1 - K²) H v_i / r⁴`, with `⟨X, Y⟩ = -2 tr XY`. -/
theorem neg_traceForm_magneticField_higgsField {H' K' : ℝ} (hv : Fin.tail x ≠ 0)
    (hH : HasDerivAt H H' (radius (Fin.tail x))) (hK : HasDerivAt K K' (radius (Fin.tail x)))
    (i : Fin 3) :
    -(2 * traceForm 2 (magneticField (monopoleAnsatz H K) x i)
        (higgsField (monopoleAnsatz H K) x))
      = -((1 - K (radius (Fin.tail x)) ^ 2) * H (radius (Fin.tail x)) * Fin.tail x i
        / radius (Fin.tail x) ^ 4) := by
  have hr := (radius_pos hv).ne'
  have hr2 : Fin.tail x 0 ^ 2 + Fin.tail x 1 ^ 2 + Fin.tail x 2 ^ 2 = radius (Fin.tail x) ^ 2 := by
    rw [radius_sq, radiusSq, Fin.sum_univ_three]
  have h : higgsField (monopoleAnsatz H K) x = su2Combination fun a =>
      Fin.tail x a * (H (radius (Fin.tail x)) / radius (Fin.tail x) ^ 2) := rfl
  have hB : magneticField (monopoleAnsatz H K) x i = su2Combination fun a =>
      K' / radius (Fin.tail x) * (Pi.single i 1 : Fin 3 → ℝ) a
        + (-(K' / radius (Fin.tail x) ^ 3)
          - (1 - K (radius (Fin.tail x)) ^ 2) / radius (Fin.tail x) ^ 4)
          * Fin.tail x i * Fin.tail x a :=
    magneticField_monopoleAnsatz hv hH hK i
  have e : ∀ P Q c : ℝ, ∑ a, (P * (Pi.single i 1 : Fin 3 → ℝ) a
        + Q * Fin.tail x i * Fin.tail x a) * (Fin.tail x a * c)
      = (P + Q * radius (Fin.tail x) ^ 2) * Fin.tail x i * c := fun P Q c => by
    rw [← hr2]
    simp only [Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring
  rw [h, hB, traceForm_su2Combination, e]
  field_simp
  ring

end PhysicsMath.GaugeTheory.Monopoles
