module

public import PhysicsMath.Mathematics.PeriodicPoincare
public import PhysicsMath.PlasmaPhysics.Dynamos.Induction

/-!
# A plane field has no dynamo

For a flow and a magnetic field in the plane `(x₁, x₂)` that do not depend on `x₃`, the field is
given by a potential `A`, `B = (∂₂A, -∂₁A, 0)`, and the induction equation follows from
`∂_t A + v·∇A = η ΔA`: the potential is carried by the flow and diffuses. For an incompressible
flow and periodic fields, `∫ A²` over a cell then falls at the rate `2η ∫ B²`, however the flow
moves, and decays exponentially if `A` has mean zero. So the field dies out in this sense, and a
steady field with a periodic potential vanishes (Zeldovich; Cowling's argument for steady fields).

## Physical assumptions
The equations describe a system (`IsPlaneAdvection`); they are not postulates.
- The induction equation with a constant resistivity, for a given velocity (`Induction.lean`).
- The flow is in the plane, incompressible, and like the potential independent of `x₃`.
- Periodic fields: the cell with the periods `G₀`, `G₁`.
- The solution is defined for all times.

## Main definitions
- `planeField`, `IsPlaneAdvection`, `potentialSq`, `fieldSq`

## Main results
- `IsPlaneAdvection.solvesResistiveInduction`: the field solves the induction equation
- `IsPlaneAdvection.hasDerivAt_potentialSq`: `d/dt ∫A² = -2η ∫B²`
- `IsPlaneAdvection.integral_fieldSq_le`: `2η ∫₀ᵀ∫B² ≤ ∫A²(0)`
- `IsPlaneAdvection.potentialSq_le_exp`: exponential decay
- `IsPlaneAdvection.planeField_eq_zero_of_steady`: no steady field

## Not covered
The decay of `∫B²` itself at all times (the flow may amplify it for a while), fields with a
component out of the plane, axially symmetric fields (the theorem of Cowling in a sphere).

## References
- T. G. Cowling, *The Magnetic Field of Sunspots*, Mon. Not. R. Astron. Soc. **94**, 39 (1933)
- Ya. B. Zeldovich, *The magnetic field in the two-dimensional motion of a conducting turbulent
  liquid*, Sov. Phys. JETP **4**, 460 (1957)
-/

@[expose] public section

open MeasureTheory Set Real Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff

namespace PhysicsMath.PlasmaPhysics

/-- The magnetic field `(∂₂A, -∂₁A, 0)` of the potential `A`. -/
noncomputable def planeField (A : ScalarField) : VectorField :=
  fun x => ![partialDeriv 2 A x, -partialDeriv 1 A x, 0]

/-- The potential `A` of a plane field in a plane incompressible flow `v`:
`∂_t A + v·∇A = η ΔA`, and nothing depends on `x₃`. -/
structure IsPlaneAdvection (η : ℝ) (v : VectorField) (A : ScalarField) : Prop where
  contDiff_velocity : ContDiff ℝ 1 v
  contDiff_potential : ContDiff ℝ 2 A
  /-- The flow stays in the plane. -/
  velocity_plane : ∀ x, v x 2 = 0
  potential_invariant : ∀ x, partialDeriv 3 A x = 0
  velocity_invariant : ∀ x i, partialDeriv 3 (fun y => v y i) x = 0
  div_free : ∀ x, spatialDiv v x = 0
  eq : ∀ x, materialDeriv v A x = η * spatialLaplacian A x

/-- The point of the plane `x₃ = 0` at the time `t`. -/
def planePoint (t : ℝ) (q : Fin 2 → ℝ) : Event := event t ![q 0, q 1, 0]

/-- The integral `∫ A²` over a periodic cell. -/
noncomputable def potentialSq (G : Fin 2 → ℝ) (A : ScalarField) (t : ℝ) : ℝ :=
  ∫ q in periodBox G, A (planePoint t q) ^ 2

/-- The integral `∫ B² = ∫ |∇A|²` over a periodic cell, twice the magnetic energy. -/
noncomputable def fieldSq (G : Fin 2 → ℝ) (A : ScalarField) (t : ℝ) : ℝ :=
  ∫ q in periodBox G, planeField A (planePoint t q) ⬝ᵥ planeField A (planePoint t q)

variable {η : ℝ} {v : VectorField} {A : ScalarField} {G : Fin 2 → ℝ}

/-- **The field of the potential solves the induction equation** with resistance. -/
theorem IsPlaneAdvection.solvesResistiveInduction (h : IsPlaneAdvection η v A)
    (hA : ContDiff ℝ 3 A) : SolvesResistiveInduction η v (planeField A) := by
  have hd : ∀ κ : Fin 4, ContDiff ℝ 2 (partialDeriv κ A) := fun κ =>
    contDiff_partialDeriv (n := 2) hA
  have hB : ContDiff ℝ 2 (planeField A) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact hd 2
    · exact (hd 1).neg
    · exact contDiff_const
  refine ⟨h.contDiff_velocity, hB, fun x i => ?_⟩
  set w : ScalarField := fun y => partialDeriv 0 A y - η * spatialLaplacian A y with hw
  have hcross : (fun y => v y ⨯₃ planeField A y) = fun y => ![0, 0, w y] := by
    funext y
    have e := h.eq y
    have e1 : (0 : Fin 3).succ = 1 := rfl
    have e2 : (1 : Fin 3).succ = 2 := rfl
    have e3 : (2 : Fin 3).succ = 3 := rfl
    simp only [materialDeriv, Fin.sum_univ_three, e1, e2, e3, h.velocity_plane, zero_mul,
      add_zero] at e
    have : w y = v y 0 * (-partialDeriv 1 A y) - v y 1 * partialDeriv 2 A y := by
      simp only [hw]
      linear_combination e
    rw [cross_apply, this]
    simp [planeField, h.velocity_plane]
  have hlapd : ∀ κ : Fin 4, spatialLaplacian (partialDeriv κ A) x
      = partialDeriv κ (spatialLaplacian A) x := by
    intro κ
    have e : spatialLaplacian A
        = fun y => ∑ j : Fin 3, partialDeriv j.succ (partialDeriv j.succ A) y := rfl
    have hdd : ∀ j : Fin 3, ContDiff ℝ 1 (partialDeriv j.succ (partialDeriv j.succ A)) :=
      fun j => contDiff_partialDeriv (n := 1) (hd _)
    rw [e, partialDeriv_sum fun j _ => (hdd j).differentiable one_ne_zero x]
    refine Finset.sum_congr rfl fun j _ => ?_
    have c : partialDeriv j.succ (partialDeriv κ A) = partialDeriv κ (partialDeriv j.succ A) :=
      funext fun y => partialDeriv_comm (hA.of_le (by norm_num)) _ _ _
    rw [c]
    exact partialDeriv_comm (hd _) _ _ _
  have hlapc : Differentiable ℝ (spatialLaplacian A) :=
    (ContDiff.sum fun j (_ : j ∈ Finset.univ) =>
      contDiff_partialDeriv (n := 1) (i := Fin.succ j) (hd j.succ)).differentiable one_ne_zero
  have hw' : ∀ κ : Fin 4, partialDeriv κ w x
      = partialDeriv 0 (partialDeriv κ A) x - η * spatialLaplacian (partialDeriv κ A) x := by
    intro κ
    rw [hw, partialDeriv_sub ((hd 0).differentiable two_ne_zero x) ((hlapc x).const_mul _),
      partialDeriv_const_mul _ (hlapc x), hlapd,
      partialDeriv_comm (hA.of_le (by norm_num)) κ 0]
  have hw3 : partialDeriv 3 (fun _ : Event => (0 : ℝ)) x = 0 := partialDeriv_const _ _ _
  rw [hcross]
  have z : spatialLaplacian (fun _ : Event => (0 : ℝ)) x = 0 := by
    have h0 : ∀ κ : Fin 4, partialDeriv κ (fun _ : Event => (0 : ℝ)) = fun _ => 0 := fun κ =>
      funext fun y => partialDeriv_const κ (0 : ℝ) y
    simp only [spatialLaplacian, h0, partialDeriv_const, Finset.sum_const_zero]
  have hneg : spatialLaplacian (fun y => -partialDeriv 1 A y) x
      = -spatialLaplacian (partialDeriv 1 A) x := by
    have e : ∀ j : Fin 3, partialDeriv j.succ (fun y => -partialDeriv 1 A y)
        = fun y => -partialDeriv j.succ (partialDeriv 1 A) y := fun j =>
      funext fun y => partialDeriv_neg
    simp only [spatialLaplacian, e, partialDeriv_neg, Finset.sum_neg_distrib]
  fin_cases i
  · simp only [Fin.zero_eta, planeField, spatialCurl, cons_val_zero, cons_val_one, cons_val,
      partialDeriv_const]
    rw [hw']
    ring
  · simp only [Fin.mk_one, planeField, spatialCurl, cons_val_one, cons_val_zero, cons_val,
      partialDeriv_neg, partialDeriv_const, hneg]
    rw [hw']
    ring
  · simp [planeField, spatialCurl, z]

/-! ### Integrals over a periodic cell -/

private theorem continuous_planePoint₂ :
    Continuous fun p : ℝ × (Fin 2 → ℝ) => planePoint p.1 p.2 :=
  continuous_fst.event (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)

private theorem continuous_planePoint (t : ℝ) : Continuous (planePoint t) :=
  continuous_planePoint₂.comp (Continuous.prodMk_right t)

/-- A derivative in the cell is a derivative of the field in `x₁` or `x₂`. -/
private theorem partialDeriv_comp_planePoint {f : ScalarField} (hf : ContDiff ℝ 1 f) (t : ℝ)
    (q : Fin 2 → ℝ) (i : Fin 2) :
    partialDeriv i (fun q => f (planePoint t q)) q
      = partialDeriv i.castSucc.succ f (planePoint t q) := by
  set L : (Fin 2 → ℝ) →L[ℝ] Event := ContinuousLinearMap.pi
    (Fin.cons (α := fun _ => (Fin 2 → ℝ) →L[ℝ] ℝ) 0
      (Fin.cons (ContinuousLinearMap.proj 0)
        (Fin.cons (ContinuousLinearMap.proj 1) (Fin.cons 0 finZeroElim)))) with hL
  have e : planePoint t = fun q => planePoint t 0 + L q := by
    funext q κ
    fin_cases κ <;> simp [planePoint, event, hL]
  have hd : HasFDerivAt (planePoint t) L q := by
    rw [e]
    exact L.hasFDerivAt.const_add _
  have hcomp := (hf.differentiable one_ne_zero (planePoint t q)).hasFDerivAt.comp q hd
  rw [partialDeriv, partialDeriv, show (fun q => f (planePoint t q)) = f ∘ planePoint t from rfl,
    hcomp.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  funext κ
  fin_cases i <;> fin_cases κ <;> simp [hL]

private theorem setIntegral_mul_partialDeriv (hG : ∀ i, 0 < G i) {f g : ScalarField}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (t : ℝ)
    (pf : IsBoxPeriodic G fun q => f (planePoint t q))
    (pg : IsBoxPeriodic G fun q => g (planePoint t q)) (i : Fin 2) :
    ∫ q in periodBox G, f (planePoint t q) * partialDeriv i.castSucc.succ g (planePoint t q)
      = -∫ q in periodBox G,
          g (planePoint t q) * partialDeriv i.castSucc.succ f (planePoint t q) := by
  have hp : ContDiff ℝ 1 (planePoint t) := by
    refine contDiff_pi.2 fun κ => ?_
    have h : ∀ i : Fin 2, ContDiff ℝ 1 fun q : Fin 2 → ℝ => q i := contDiff_pi.1 contDiff_id
    fin_cases κ
    · exact contDiff_const
    · exact h 0
    · exact h 1
    · exact contDiff_const
  have key := setIntegral_periodBox_mul_fderiv hG (hf.comp hp) (hg.comp hp) pf pg
    (Pi.single i 1)
  simp only [← partialDeriv_comp_planePoint hf, ← partialDeriv_comp_planePoint hg]
  exact key

variable (hper : ∀ t, IsBoxPeriodic G fun q => A (planePoint t q))
  (vper : ∀ t i, IsBoxPeriodic G fun q => v (planePoint t q) i)

private theorem periodic_partialDeriv_plane {f : ScalarField} (hf : ContDiff ℝ 1 f) {t : ℝ}
    (pf : IsBoxPeriodic G fun q => f (planePoint t q)) (i : Fin 2) :
    IsBoxPeriodic G fun q => partialDeriv i.castSucc.succ f (planePoint t q) := by
  intro j
  have h := periodic_partialDeriv (pf j) i
  simpa only [funext fun q => partialDeriv_comp_planePoint hf t q i] using h

include hper vper in
/-- The flow only moves `A` around: `∫ φ(A) v·∇A` vanishes for `φ = 1` and `φ = id`. -/
private theorem setIntegral_advection (h : IsPlaneAdvection η v A) (hG : ∀ i, 0 < G i) (t : ℝ) :
    (∫ q in periodBox G, ∑ i : Fin 2, v (planePoint t q) i.castSucc
        * partialDeriv i.castSucc.succ A (planePoint t q)) = 0 ∧
    (∫ q in periodBox G, A (planePoint t q) * ∑ i : Fin 2, v (planePoint t q) i.castSucc
        * partialDeriv i.castSucc.succ A (planePoint t q)) = 0 := by
  have hA : ContDiff ℝ 1 A := h.contDiff_potential.of_le one_le_two
  have hv : ∀ i, ContDiff ℝ 1 fun y => v y i := contDiff_pi.1 h.contDiff_velocity
  have cp := continuous_planePoint t
  have cv : ∀ i, Continuous fun q => v (planePoint t q) i := fun i => (hv i).continuous.comp cp
  have cA : Continuous fun q => A (planePoint t q) := hA.continuous.comp cp
  have cD : ∀ κ, Continuous fun q => partialDeriv κ A (planePoint t q) := fun κ =>
    (continuous_partialDeriv hA).comp cp
  have cdv : ∀ (i : Fin 3) (κ), Continuous fun q =>
      partialDeriv κ (fun y => v y i) (planePoint t q) := fun i κ =>
    (continuous_partialDeriv (hv i)).comp cp
  have div : ∀ x, ∑ i : Fin 2, partialDeriv i.castSucc.succ (fun y => v y i.castSucc) x = 0 := by
    intro x
    have := h.div_free x
    rw [spatialDiv, Fin.sum_univ_castSucc] at this
    have e : (Fin.last 2).succ = 3 := rfl
    rwa [e, h.velocity_invariant, add_zero] at this
  -- for every periodic function `f` of class `C¹`
  have parts : ∀ f : ScalarField, ContDiff ℝ 1 f →
      (IsBoxPeriodic G fun q => f (planePoint t q)) →
      ∫ q in periodBox G, ∑ i : Fin 2, v (planePoint t q) i.castSucc
          * partialDeriv i.castSucc.succ f (planePoint t q) = 0 := by
    intro f hf pf
    have cf : Continuous fun q => f (planePoint t q) := hf.continuous.comp cp
    have cDf : ∀ κ, Continuous fun q => partialDeriv κ f (planePoint t q) := fun κ =>
      (continuous_partialDeriv hf).comp cp
    rw [integral_finsetSum _ fun i _ => ?_]
    swap
    · exact integrableOn_periodBox ((cv _).mul (cDf _))
    have e : ∀ i : Fin 2, ∫ q in periodBox G, v (planePoint t q) i.castSucc
          * partialDeriv i.castSucc.succ f (planePoint t q)
        = -∫ q in periodBox G, f (planePoint t q)
          * partialDeriv i.castSucc.succ (fun y => v y i.castSucc) (planePoint t q) := fun i =>
      setIntegral_mul_partialDeriv hG (hv _) hf t (vper t _) pf i
    simp only [e, Finset.sum_neg_distrib]
    rw [← integral_finsetSum _ fun i _ => ?_]
    swap
    · exact integrableOn_periodBox (cf.mul (cdv _ _))
    simp only [← Finset.mul_sum, div, mul_zero, integral_zero, neg_zero]
  refine ⟨parts A hA (hper t), ?_⟩
  have hsq : ContDiff ℝ 1 fun y => A y ^ 2 / 2 := (hA.pow 2).div_const 2
  have d : ∀ x κ, partialDeriv κ (fun y => A y ^ 2 / 2) x = A x * partialDeriv κ A x := by
    intro x κ
    have hf := (((hA.differentiable one_ne_zero x).hasFDerivAt.pow 2).mul_const (2 : ℝ)⁻¹)
    simp only [div_eq_mul_inv]
    rw [partialDeriv, hf.fderiv]
    simp [partialDeriv]
    ring
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun q => ?_))
    (parts _ hsq fun j q => by simp only [hper t j q])
  simp only [d, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The equation of the potential in the plane. -/
private theorem IsPlaneAdvection.partialDeriv_zero (h : IsPlaneAdvection η v A) (x : Event) :
    partialDeriv 0 A x
      = η * (∑ i : Fin 2, partialDeriv i.castSucc.succ (partialDeriv i.castSucc.succ A) x)
        - ∑ i : Fin 2, v x i.castSucc * partialDeriv i.castSucc.succ A x := by
  have e := h.eq x
  have z : partialDeriv 3 A = fun _ => 0 := funext h.potential_invariant
  have e3 : (2 : Fin 3).succ = 3 := rfl
  simp only [materialDeriv, spatialLaplacian, Fin.sum_univ_three, e3, z, partialDeriv_const,
    mul_zero, add_zero, h.velocity_plane] at e
  simp only [Fin.sum_univ_two]
  exact eq_sub_of_add_eq e

include hper vper in
/-- **The potential decays**: `d/dt ∫ A² = -2η ∫ B²`, whatever the flow does. -/
theorem IsPlaneAdvection.hasDerivAt_potentialSq (h : IsPlaneAdvection η v A)
    (hG : ∀ i, 0 < G i) (t : ℝ) :
    HasDerivAt (potentialSq G A) (-(2 * η * fieldSq G A t)) t := by
  have hA : ContDiff ℝ 1 A := h.contDiff_potential.of_le one_le_two
  have hD : ∀ κ, ContDiff ℝ 1 (partialDeriv κ A) := fun κ =>
    contDiff_partialDeriv (n := 1) h.contDiff_potential
  have cp := continuous_planePoint t
  have cev := continuous_planePoint₂
  have dt : ∀ s q, HasDerivAt (fun s => A (planePoint s q) ^ 2)
      (2 * A (planePoint s q) * partialDeriv 0 A (planePoint s q)) s := by
    intro s q
    have hd := (hA.differentiable one_ne_zero (planePoint s q)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_event_time ![q 0, q 1, 0] s)
    refine (hd.fun_pow 2).congr_deriv ?_
    simp [partialDeriv, planePoint]
  have c0 : Continuous fun p : ℝ × (Fin 2 → ℝ) => A (planePoint p.1 p.2) :=
    hA.continuous.comp cev
  have c1 : Continuous fun p : ℝ × (Fin 2 → ℝ) => partialDeriv 0 A (planePoint p.1 p.2) :=
    (continuous_partialDeriv hA).comp cev
  have hder := hasDerivAt_setIntegral_periodBox (G := G)
    (F := fun s q => A (planePoint s q) ^ 2)
    (F' := fun s q => 2 * A (planePoint s q) * partialDeriv 0 A (planePoint s q))
    ((c0.pow 2).congr fun _ => by simp only [Pi.pow_apply, Function.uncurry_def])
    (((c0.const_mul 2).mul c1).congr fun _ => by
      simp only [Pi.mul_apply, Function.uncurry_def]) dt t
  refine hder.congr_deriv ?_
  have cA : Continuous fun q => A (planePoint t q) := hA.continuous.comp cp
  have cD : ∀ κ, Continuous fun q => partialDeriv κ A (planePoint t q) := fun κ =>
    (hD κ).continuous.comp cp
  have cDD : ∀ κ μ, Continuous fun q => partialDeriv μ (partialDeriv κ A) (planePoint t q) :=
    fun κ μ => (continuous_partialDeriv (hD κ)).comp cp
  have cv : ∀ i, Continuous fun q => v (planePoint t q) i := fun i =>
    (contDiff_pi.1 h.contDiff_velocity i).continuous.comp cp
  set lap : (Fin 2 → ℝ) → ℝ := fun q => A (planePoint t q)
    * ∑ i : Fin 2, partialDeriv i.castSucc.succ (partialDeriv i.castSucc.succ A) (planePoint t q)
  set adv : (Fin 2 → ℝ) → ℝ := fun q => A (planePoint t q)
    * ∑ i : Fin 2, v (planePoint t q) i.castSucc * partialDeriv i.castSucc.succ A (planePoint t q)
  have clap : Continuous lap := cA.mul (continuous_finsetSum _ fun i _ => cDD _ _)
  have cadv : Continuous adv := cA.mul (continuous_finsetSum _ fun i _ => (cv _).mul (cD _))
  have split : ∀ q, 2 * A (planePoint t q) * partialDeriv 0 A (planePoint t q)
      = 2 * η * lap q - 2 * adv q := fun q => by
    rw [h.partialDeriv_zero]
    simp only [lap, adv]
    ring
  have hlap : ∫ q in periodBox G, lap q = -fieldSq G A t := by
    have e : ∀ i : Fin 2, ∫ q in periodBox G, A (planePoint t q)
          * partialDeriv i.castSucc.succ (partialDeriv i.castSucc.succ A) (planePoint t q)
        = -∫ q in periodBox G, partialDeriv i.castSucc.succ A (planePoint t q) ^ 2 := by
      intro i
      rw [setIntegral_mul_partialDeriv hG hA (hD _) t (hper t)
        (periodic_partialDeriv_plane hA (hper t) i)]
      simp only [sq]
    simp only [lap, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => ?_]
    swap
    · exact integrableOn_periodBox (cA.mul (cDD _ _))
    simp only [e, Finset.sum_neg_distrib]
    rw [← integral_finsetSum _ fun i _ => ?_, fieldSq]
    swap
    · exact integrableOn_periodBox ((cD _).pow 2)
    congr 1
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have e1 : (0 : Fin 2).castSucc.succ = 1 := rfl
    have e2 : (1 : Fin 2).castSucc.succ = 2 := rfl
    simp only [planeField, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, cons_val_zero,
      cons_val_one, cons_val, e1, e2]
    ring
  have i1 : Integrable (fun q => 2 * η * lap q) (volume.restrict (periodBox G)) :=
    integrableOn_periodBox (continuous_const.mul clap)
  have i2 : Integrable (fun q => 2 * adv q) (volume.restrict (periodBox G)) :=
    integrableOn_periodBox (continuous_const.mul cadv)
  simp only [split]
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, hlap,
    (setIntegral_advection hper vper h hG t).2]
  ring

private theorem continuous_fieldSq (h : IsPlaneAdvection η v A) (G : Fin 2 → ℝ) :
    Continuous (fieldSq G A) := by
  have hD : ∀ κ, Continuous (partialDeriv κ A) := fun κ =>
    continuous_partialDeriv (h.contDiff_potential.of_le one_le_two)
  have cev := continuous_planePoint₂
  have hB : Continuous (planeField A) := continuous_pi fun i => by
    fin_cases i
    · exact hD 2
    · exact (hD 1).neg
    · exact continuous_const
  have hc : Continuous fun p : ℝ × (Fin 2 → ℝ) =>
      planeField A (planePoint p.1 p.2) ⬝ᵥ planeField A (planePoint p.1 p.2) :=
    (hB.comp cev).dotProduct (hB.comp cev)
  have e : fieldSq G A = fun t => ∫ q in closure (periodBox G),
      planeField A (planePoint t q) ⬝ᵥ planeField A (planePoint t q) := by
    funext t
    refine setIntegral_congr_set ?_
    have ep : periodBox G = univ.pi fun i => Ico 0 (G i) := rfl
    have ec : closure (periodBox G) = univ.pi fun i => closure (Ico 0 (G i)) := by
      rw [ep, closure_pi_set]
    rw [ec, ep]
    refine Measure.ae_eq_set_pi fun i _ => ?_
    rcases eq_or_ne (0 : ℝ) (G i) with h0 | h0
    · rw [← h0, Ico_self, closure_empty]
    · rw [closure_Ico h0]
      exact Ico_ae_eq_Icc
  rw [e]
  exact continuous_parametric_integral_of_continuous
    (f := fun t q => planeField A (planePoint t q) ⬝ᵥ planeField A (planePoint t q))
    hc (isBounded_periodBox G).isCompact_closure

include hper vper in
/-- **The field dies out**: `2η ∫₀ᵀ ∫ B² ≤ ∫ A²` at the time `0`, for every `T`. -/
theorem IsPlaneAdvection.integral_fieldSq_le (h : IsPlaneAdvection η v A) (hG : ∀ i, 0 < G i)
    {T : ℝ} : 2 * η * (∫ t in (0)..T, fieldSq G A t) ≤ potentialSq G A 0 := by
  have ci : IntervalIntegrable (fun t => -(2 * η * fieldSq G A t)) volume 0 T :=
    ((continuous_const.mul (continuous_fieldSq h G)).neg).intervalIntegrable _ _
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h.hasDerivAt_potentialSq hper vper hG t) ci
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at ftc
  have : 0 ≤ potentialSq G A T := integral_nonneg fun _ => sq_nonneg _
  linarith

include hper vper in
/-- The mean of the potential does not change. -/
theorem IsPlaneAdvection.integral_potential_eq (h : IsPlaneAdvection η v A)
    (hG : ∀ i, 0 < G i) (t : ℝ) :
    ∫ q in periodBox G, A (planePoint t q) = ∫ q in periodBox G, A (planePoint 0 q) := by
  have hA : ContDiff ℝ 1 A := h.contDiff_potential.of_le one_le_two
  have hD : ∀ κ, ContDiff ℝ 1 (partialDeriv κ A) := fun κ =>
    contDiff_partialDeriv (n := 1) h.contDiff_potential
  have cev := continuous_planePoint₂
  have der : ∀ s, HasDerivAt (fun s => ∫ q in periodBox G, A (planePoint s q)) 0 s := by
    intro s
    have c0 : Continuous fun p : ℝ × (Fin 2 → ℝ) => A (planePoint p.1 p.2) :=
      hA.continuous.comp cev
    have c1 : Continuous fun p : ℝ × (Fin 2 → ℝ) => partialDeriv 0 A (planePoint p.1 p.2) :=
      (continuous_partialDeriv hA).comp cev
    have hder := hasDerivAt_setIntegral_periodBox (G := G) (F := fun s q => A (planePoint s q))
      (F' := fun s q => partialDeriv 0 A (planePoint s q))
      (by simpa only [Function.uncurry_def] using c0) (by simpa only [Function.uncurry_def] using c1)
      (fun s q => by
        have hd := (hA.differentiable one_ne_zero (planePoint s q)).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_event_time ![q 0, q 1, 0] s)
        exact hd) s
    refine hder.congr_deriv ?_
    have cp := continuous_planePoint s
    have cDD : ∀ κ μ, Continuous fun q => partialDeriv μ (partialDeriv κ A) (planePoint s q) :=
      fun κ μ => (continuous_partialDeriv (hD κ)).comp cp
    have cv : ∀ i, Continuous fun q => v (planePoint s q) i := fun i =>
      (contDiff_pi.1 h.contDiff_velocity i).continuous.comp cp
    have i1 : Integrable (fun q => η * ∑ i : Fin 2,
        partialDeriv i.castSucc.succ (partialDeriv i.castSucc.succ A) (planePoint s q))
        (volume.restrict (periodBox G)) :=
      integrableOn_periodBox (continuous_const.mul (continuous_finsetSum _ fun i _ => cDD _ _))
    have i2 : Integrable (fun q => ∑ i : Fin 2, v (planePoint s q) i.castSucc
        * partialDeriv i.castSucc.succ A (planePoint s q)) (volume.restrict (periodBox G)) :=
      integrableOn_periodBox (continuous_finsetSum _ fun i _ =>
        (cv _).mul ((hD _).continuous.comp cp))
    have lap : ∫ q in periodBox G, ∑ i : Fin 2,
        partialDeriv i.castSucc.succ (partialDeriv i.castSucc.succ A) (planePoint s q) = 0 := by
      rw [integral_finsetSum _ fun i _ => ?_]
      swap
      · exact integrableOn_periodBox (cDD _ _)
      refine Finset.sum_eq_zero fun i _ => ?_
      have one : partialDeriv i.castSucc.succ (fun _ : Event => (1 : ℝ)) = fun _ => 0 :=
        funext fun y => partialDeriv_const _ _ _
      simpa [one] using setIntegral_mul_partialDeriv (G := G) hG (f := fun _ => 1)
        contDiff_const (hD i.castSucc.succ) s (fun _ _ => rfl)
        (periodic_partialDeriv_plane hA (hper s) i) i
    simp only [h.partialDeriv_zero]
    rw [integral_sub i1 i2, integral_const_mul, lap,
      (setIntegral_advection hper vper h hG s).1, mul_zero, sub_zero]
  exact is_const_of_deriv_eq_zero (fun s => (der s).differentiableAt) (fun s => (der s).deriv) t 0

include hper vper in
/-- **Exponential decay**: if the potential has mean zero,
`∫ A²(t) ≤ e^{-4ηt/(G₀² + G₁²)} ∫ A²(0)`. -/
theorem IsPlaneAdvection.potentialSq_le_exp (h : IsPlaneAdvection η v A) (hG : ∀ i, 0 < G i)
    (hη : 0 ≤ η) (hmean : ∫ q in periodBox G, A (planePoint 0 q) = 0) {t : ℝ} (ht : 0 ≤ t) :
    potentialSq G A t
      ≤ exp (-(4 * η / (G 0 ^ 2 + G 1 ^ 2)) * t) * potentialSq G A 0 := by
  have hA : ContDiff ℝ 1 A := h.contDiff_potential.of_le one_le_two
  set S := G 0 ^ 2 + G 1 ^ 2 with hS
  have S0 : 0 < S := add_pos (pow_pos (hG 0) 2) (pow_pos (hG 1) 2)
  have poincare : ∀ s, 2 * potentialSq G A s ≤ S * fieldSq G A s := by
    intro s
    have hp : ContDiff ℝ 1 fun q => A (planePoint s q) := by
      refine hA.comp (contDiff_pi.2 fun κ => ?_)
      have h : ∀ i : Fin 2, ContDiff ℝ 1 fun q : Fin 2 → ℝ => q i := contDiff_pi.1 contDiff_id
      fin_cases κ
      · exact contDiff_const
      · exact h 0
      · exact h 1
      · exact contDiff_const
    have key := two_mul_setIntegral_periodBox_sq_le hG hp (hper s)
      ((h.integral_potential_eq hper vper hG s).trans hmean)
    rw [Fin.sum_univ_two] at key
    refine key.trans_eq (congrArg (S * ·) (integral_congr_ae (ae_of_all _ fun q => ?_)))
    have e1 : (0 : Fin 2).castSucc.succ = 1 := rfl
    have e2 : (1 : Fin 2).castSucc.succ = 2 := rfl
    simp only [Fin.sum_univ_two, partialDeriv_comp_planePoint hA, e1, e2, planeField, dotProduct,
      Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val]
    ring
  have der : ∀ s, HasDerivAt (fun s => exp (4 * η / S * s) * potentialSq G A s)
      (exp (4 * η / S * s) * (4 * η / S * potentialSq G A s - 2 * η * fieldSq G A s)) s := by
    intro s
    have he := ((hasDerivAt_id s).const_mul (4 * η / S)).exp
    refine (he.mul (h.hasDerivAt_potentialSq hper vper hG s)).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have anti : Antitone fun s => exp (4 * η / S * s) * potentialSq G A s := by
    refine antitone_of_hasDerivAt_nonpos der fun s => ?_
    refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.2 ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ S0]
    nlinarith [mul_le_mul_of_nonneg_left (poincare s) (mul_nonneg zero_le_two hη)]
  have key := anti ht
  simp only [mul_zero, exp_zero, one_mul] at key
  rw [neg_mul, exp_neg, ← div_eq_inv_mul, le_div_iff₀' (exp_pos _)]
  exact key

include hper vper in
/-- **No steady field**: a potential that does not depend on time, in a conductor with
resistance, has no magnetic field anywhere in the plane. -/
theorem IsPlaneAdvection.planeField_eq_zero_of_steady (h : IsPlaneAdvection η v A)
    (hG : ∀ i, 0 < G i) (hη : 0 < η) (hsteady : ∀ x, partialDeriv 0 A x = 0) (t : ℝ)
    (q : Fin 2 → ℝ) : planeField A (planePoint t q) = 0 := by
  have hA : ContDiff ℝ 1 A := h.contDiff_potential.of_le one_le_two
  have hD : ∀ κ, Continuous (partialDeriv κ A) := fun κ => continuous_partialDeriv hA
  have zero : fieldSq G A t = 0 := by
    have der := h.hasDerivAt_potentialSq hper vper hG t
    have const : potentialSq G A = fun _ => potentialSq G A 0 := by
      funext s
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      have dt : ∀ s, HasDerivAt (fun s => A (planePoint s q)) 0 s := by
        intro s
        have hd := (hA.differentiable one_ne_zero (planePoint s q)).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_event_time ![q 0, q 1, 0] s)
        exact hd.congr_deriv (hsteady _)
      have := is_const_of_deriv_eq_zero (fun s => (dt s).differentiableAt)
        (fun s => (dt s).deriv) s 0
      simp only [this]
    rw [const] at der
    have := der.unique (hasDerivAt_const _ _)
    have h2 : 2 * η ≠ 0 := by positivity
    exact (mul_eq_zero.1 (neg_eq_zero.1 this)).resolve_left h2
  have hB : Continuous fun q => planeField A (planePoint t q) := by
    have cp := continuous_planePoint t
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (hD 2).comp cp
    · exact ((hD 1).comp cp).neg
    · exact continuous_const
  have per : IsBoxPeriodic G fun q =>
      planeField A (planePoint t q) ⬝ᵥ planeField A (planePoint t q) := by
    intro j q
    have p1 : partialDeriv 1 A (planePoint t (q + Pi.single j (G j)))
        = partialDeriv 1 A (planePoint t q) :=
      periodic_partialDeriv_plane hA (hper t) 0 j q
    have p2 : partialDeriv 2 A (planePoint t (q + Pi.single j (G j)))
        = partialDeriv 2 A (planePoint t q) :=
      periodic_partialDeriv_plane hA (hper t) 1 j q
    simp only [planeField, p1, p2]
  have := eq_zero_of_setIntegral_periodBox_eq_zero hG (hB.dotProduct hB) per
    (fun q => Finset.sum_nonneg fun i _ => mul_self_nonneg _) zero q
  exact dotProduct_self_eq_zero.1 this

end PhysicsMath.PlasmaPhysics
