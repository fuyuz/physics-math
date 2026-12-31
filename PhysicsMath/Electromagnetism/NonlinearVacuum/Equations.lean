module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Electromagnetism.Electrostatics.Static

/-!
# Electrodynamics with a nonlinear Lagrangian

The vacuum with a Lagrangian `L(S, P)` of the invariants `S = (E² - B²)/2`, `P = E·B` behaves like
a medium with `D = L_S E + L_P B` and `H = L_S B - L_P E`, and the fields obey Maxwell's four
equations without charges. A plane wave of any form that runs in one direction has `S = P = 0`
and is an exact solution for every `L`: light does not act on itself.

## Physical assumptions
The field equations `∇·D = 0`, `∇×H - ∂_t D = 0`, `∇·B = 0`, `∇×E + ∂_t B = 0` with these `D` and
`H` are taken as the definition of the theory with the Lagrangian `L`; that they are the equations
of stationary action is not derived here. The function `L` is an input. Heaviside–Lorentz units
with `c = 1`.

## Main definitions
- `fieldInvariantS`, `fieldInvariantP`, `displacement`, `magnetizingField`
- `IsNonlinearSolution`

## Main results
- `isNonlinearSolution_planeWave`: **a plane wave of any form is an exact solution**

## References
- M. Born, L. Infeld, *Foundations of the new field theory*, Proc. R. Soc. Lond. A **144**, 425
  (1934)
- G. Boillat, *Nonlinear Electrodynamics: Lagrangians and Equations of Motion*, J. Math. Phys.
  **11**, 941 (1970)
-/

@[expose] public section

namespace PhysicsMath.Electromagnetism.NonlinearVacuum

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Electrostatics

/-- The invariant `S = (E² - B²)/2`. -/
noncomputable def fieldInvariantS (E B : Space) : ℝ := (E ⬝ᵥ E - B ⬝ᵥ B) / 2

/-- The invariant `P = E·B`. -/
def fieldInvariantP (E B : Space) : ℝ := E ⬝ᵥ B

/-- The derivative `L_S = ∂L/∂S`. -/
noncomputable def derivS (L : ℝ → ℝ → ℝ) (S P : ℝ) : ℝ := deriv (fun s => L s P) S

/-- The derivative `L_P = ∂L/∂P`. -/
noncomputable def derivP (L : ℝ → ℝ → ℝ) (S P : ℝ) : ℝ := deriv (fun p => L S p) P

/-- The **displacement** `D = L_S E + L_P B`. -/
noncomputable def displacement (L : ℝ → ℝ → ℝ) (E B : Space) : Space :=
  derivS L (fieldInvariantS E B) (fieldInvariantP E B) • E
    + derivP L (fieldInvariantS E B) (fieldInvariantP E B) • B

/-- The **magnetizing field** `H = L_S B - L_P E`. -/
noncomputable def magnetizingField (L : ℝ → ℝ → ℝ) (E B : Space) : Space :=
  derivS L (fieldInvariantS E B) (fieldInvariantP E B) • B
    - derivP L (fieldInvariantS E B) (fieldInvariantP E B) • E

/-- The fields `E`, `B` solve the equations of the theory with the Lagrangian `L` on the set `U`
of spacetime. The differentiability conditions keep the derivatives from taking the value zero
for lack of a derivative. -/
structure IsNonlinearSolution (L : ℝ → ℝ → ℝ) (E B : FourVector → Space) (U : Set FourVector) :
    Prop where
  /-- `E` is differentiable. -/
  differentiable_E : ∀ x ∈ U, DifferentiableAt ℝ E x
  /-- `B` is differentiable. -/
  differentiable_B : ∀ x ∈ U, DifferentiableAt ℝ B x
  /-- `L` is differentiable at the values of the invariants. -/
  differentiable_L : ∀ x ∈ U, DifferentiableAt ℝ (fun p : ℝ × ℝ => L p.1 p.2)
    (fieldInvariantS (E x) (B x), fieldInvariantP (E x) (B x))
  /-- `D` is differentiable. -/
  differentiable_D : ∀ x ∈ U, DifferentiableAt ℝ (fun y => displacement L (E y) (B y)) x
  /-- `H` is differentiable. -/
  differentiable_H : ∀ x ∈ U, DifferentiableAt ℝ (fun y => magnetizingField L (E y) (B y)) x
  /-- `∇·D = 0`. -/
  gauss : ∀ x ∈ U, spatialDiv (fun y => displacement L (E y) (B y)) x = 0
  /-- `∇×H - ∂_t D = 0`. -/
  ampere : ∀ x ∈ U, ∀ i, spatialCurl (fun y => magnetizingField L (E y) (B y)) x i
    - partialDeriv 0 (fun y => displacement L (E y) (B y) i) x = 0
  /-- `∇·B = 0`. -/
  gauss_magnetic : ∀ x ∈ U, spatialDiv B x = 0
  /-- `∇×E + ∂_t B = 0`. -/
  faraday : ∀ x ∈ U, ∀ i, spatialCurl E x i + partialDeriv 0 (fun y => B y i) x = 0

/-! ### Fields that depend on one linear function -/

/-- The wave covector `(-ω, k)` as a linear function `k·x - ω t`. -/
noncomputable def wavePhase (ω : ℝ) (k : Space) : FourVector →L[ℝ] ℝ :=
  ∑ i, k i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ
    - ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0

theorem wavePhase_apply (ω : ℝ) (k : Space) (x : FourVector) :
    wavePhase ω k x = k ⬝ᵥ spatial x - ω * x 0 := by
  simp [wavePhase, dotProduct, spatial_apply]

variable {ω : ℝ} {k : Space} {F : ℝ → Space} {F' : Space} {x : FourVector}

private theorem partialDeriv_comp_wavePhase {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' (wavePhase ω k x)) (μ : Fin 4) :
    partialDeriv μ (fun y => f (wavePhase ω k y)) x = f' * wavePhase ω k (Pi.single μ 1) := by
  have h := hf.comp_hasFDerivAt x (wavePhase ω k).hasFDerivAt
  rw [partialDeriv, show (fun y => f (wavePhase ω k y)) = f ∘ wavePhase ω k from rfl, h.fderiv]
  rfl

private theorem wavePhase_single_zero : wavePhase ω k (Pi.single 0 1) = -ω := by
  have h : spatial (Pi.single 0 1 : FourVector) = 0 := by
    funext i
    simp [spatial_apply, Fin.succ_ne_zero]
  rw [wavePhase_apply, h, dotProduct_zero, Pi.single_eq_same, zero_sub, mul_one]

private theorem wavePhase_single_succ (j : Fin 3) :
    wavePhase ω k (Pi.single j.succ 1) = k j := by
  have h : spatial (Pi.single j.succ 1 : FourVector) = Pi.single j 1 := by
    funext i
    simp [spatial_apply, Pi.single_apply]
  rw [wavePhase_apply, h, dotProduct_single, mul_one,
    Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, mul_zero, sub_zero]

/-- The time derivative of `F(k·x - ω t)` is `-ω F'`. -/
theorem partialDeriv_zero_wave (hF : HasDerivAt F F' (wavePhase ω k x)) (i : Fin 3) :
    partialDeriv 0 (fun y => F (wavePhase ω k y) i) x = -ω * F' i := by
  rw [partialDeriv_comp_wavePhase (hasDerivAt_pi.1 hF i), wavePhase_single_zero, mul_comm]

/-- The divergence of `F(k·x - ω t)` is `k·F'`. -/
theorem spatialDiv_wave (hF : HasDerivAt F F' (wavePhase ω k x)) :
    spatialDiv (fun y => F (wavePhase ω k y)) x = k ⬝ᵥ F' := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialDeriv_comp_wavePhase (hasDerivAt_pi.1 hF i), wavePhase_single_succ, mul_comm]

/-- The curl of `F(k·x - ω t)` is `k × F'`. -/
theorem spatialCurl_wave (hF : HasDerivAt F F' (wavePhase ω k x)) :
    spatialCurl (fun y => F (wavePhase ω k y)) x = k ⨯₃ F' := by
  have h : ∀ (j l : Fin 3), partialDeriv j.succ (fun y => F (wavePhase ω k y) l) x
      = k j * F' l := fun j l => by
    rw [partialDeriv_comp_wavePhase (hasDerivAt_pi.1 hF l), wavePhase_single_succ, mul_comm]
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [spatialCurl, cross_apply, h1, h2, h3]
  simp only [h]

/-! ### A wave in one direction -/

private theorem differentiableAt_wave {F : ℝ → Space} (hF : Differentiable ℝ F)
    (ω : ℝ) (k : Space) (x : FourVector) :
    DifferentiableAt ℝ (fun y => F (wavePhase ω k y)) x :=
  (hF _).comp x (wavePhase ω k).differentiableAt

/-- **A plane wave of any form is an exact solution** of the theory with every Lagrangian that is
differentiable at `S = P = 0`: `E = F(n·x - t)`, `B = n × E`, with `F` across the unit vector
`n`. -/
theorem isNonlinearSolution_planeWave {L : ℝ → ℝ → ℝ}
    (hL : DifferentiableAt ℝ (fun p : ℝ × ℝ => L p.1 p.2) (0, 0)) {n : Space}
    (hn : n ⬝ᵥ n = 1) {F : ℝ → Space} (hF : Differentiable ℝ F) (hnF : ∀ s, n ⬝ᵥ F s = 0) :
    IsNonlinearSolution L (fun x => F (wavePhase 1 n x))
      (fun x => n ⨯₃ F (wavePhase 1 n x)) Set.univ := by
  set a := derivS L 0 0
  set c := derivP L 0 0
  set C : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap (crossProduct n) with hC
  have hCa : ∀ v, C v = n ⨯₃ v := fun v => rfl
  have hGd : Differentiable ℝ fun s => n ⨯₃ F s := fun s => C.differentiableAt.comp s (hF s)
  have hS : ∀ s, fieldInvariantS (F s) (n ⨯₃ F s) = 0 := fun s => by
    have h : (n ⨯₃ F s) ⬝ᵥ (n ⨯₃ F s) = F s ⬝ᵥ F s := by
      rw [cross_dot_cross, hn, hnF, dotProduct_comm (F s) n, hnF, one_mul, mul_zero, sub_zero]
    rw [fieldInvariantS, h, sub_self, zero_div]
  have hP : ∀ s, fieldInvariantP (F s) (n ⨯₃ F s) = 0 := fun s => dot_cross_self n (F s) ▸ rfl
  have hD : ∀ s, displacement L (F s) (n ⨯₃ F s) = a • F s + c • (n ⨯₃ F s) := fun s => by
    rw [displacement, hS, hP]
  have hH : ∀ s, magnetizingField L (F s) (n ⨯₃ F s) = a • (n ⨯₃ F s) - c • F s := fun s => by
    rw [magnetizingField, hS, hP]
  have hDd : Differentiable ℝ fun s => a • F s + c • (n ⨯₃ F s) :=
    (hF.const_smul a).add (hGd.const_smul c)
  have hHd : Differentiable ℝ fun s => a • (n ⨯₃ F s) - c • F s :=
    (hGd.const_smul a).sub (hF.const_smul c)
  have hnF' : ∀ s, n ⬝ᵥ deriv F s = 0 := fun s => by
    have h1 : HasDerivAt (fun t => n ⬝ᵥ F t) (n ⬝ᵥ deriv F s) s :=
      HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 (hF s).hasDerivAt i).const_mul (n i)
    simp only [hnF] at h1
    exact h1.unique (hasDerivAt_const s 0)
  have hG' : ∀ s, HasDerivAt (fun t => n ⨯₃ F t) (n ⨯₃ deriv F s) s := fun s =>
    C.hasFDerivAt.comp_hasDerivAt s (hF s).hasDerivAt
  have hnn : ∀ v : Space, n ⬝ᵥ v = 0 → n ⨯₃ (n ⨯₃ v) = -v := fun v hv => by
    rw [cross_cross_eq_smul_sub_smul', hv, hn, zero_smul, one_smul, zero_sub]
  have hD' : ∀ s, HasDerivAt (fun t => a • F t + c • (n ⨯₃ F t))
      (a • deriv F s + c • (n ⨯₃ deriv F s)) s := fun s =>
    ((hF s).hasDerivAt.const_smul a).add ((hG' s).const_smul c)
  have hH' : ∀ s, HasDerivAt (fun t => a • (n ⨯₃ F t) - c • F t)
      (a • (n ⨯₃ deriv F s) - c • deriv F s) s := fun s =>
    ((hG' s).const_smul a).sub ((hF s).hasDerivAt.const_smul c)
  refine ⟨fun x _ => differentiableAt_wave hF _ _ _, fun x _ => differentiableAt_wave hGd _ _ _,
    fun x _ => by rw [hS, hP]; exact hL, ?_, ?_, fun x _ => ?_, fun x _ i => ?_,
    fun x _ => ?_, fun x _ i => ?_⟩
  · intro x _
    simp only [hD]
    exact differentiableAt_wave hDd _ _ _
  · intro x _
    simp only [hH]
    exact differentiableAt_wave hHd _ _ _
  · simp only [hD]
    rw [spatialDiv_wave (hD' _), dotProduct_add, dotProduct_smul, dotProduct_smul, hnF',
      dot_self_cross, smul_zero, smul_zero, add_zero]
  · simp only [hD, hH]
    rw [spatialCurl_wave (hH' _), partialDeriv_zero_wave (hD' _), map_sub, map_smul, map_smul,
      hnn _ (hnF' _)]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  · rw [spatialDiv_wave (hG' _), dot_self_cross]
  · rw [spatialCurl_wave (hF _).hasDerivAt, partialDeriv_zero_wave (hG' _)]
    ring

end PhysicsMath.Electromagnetism.NonlinearVacuum
