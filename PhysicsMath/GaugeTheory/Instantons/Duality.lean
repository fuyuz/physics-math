module

public import PhysicsMath.GaugeTheory.YangMills.FieldStrength
public import PhysicsMath.GaugeTheory.YangMills.ThetaTerm
public import PhysicsMath.Mathematics.DualTwoForm
public import PhysicsMath.Mathematics.LocalExtension
public import PhysicsMath.Mathematics.MaximumPrinciple

/-!
# Self-dual gauge fields

A gauge potential on Euclidean `ℝ⁴`, with `x⁰` the Euclidean time. The field strength contains no
metric, so it is that of `GaugeTheory/YangMills`; only the Euclidean contraction of the indices
differs. The dual `(*F)_μν = ½ ε_μνρσ F_ρσ` with `ε_0123 = 1` satisfies `** = 1`, and by the
Bianchi identity `∑_μ D_μ (*F)_μν = 0` for every potential. So a **self-dual** or anti-self-dual
field, `F = ±*F`, solves the Euclidean Yang-Mills equations `∑_μ D_μ F_μν = 0`: a first-order
equation implies the second-order one.

## Physical assumptions
The Euclidean Yang-Mills equations are an input that describes the system (they are the
stationarity condition of the Euclidean action). The coupling is absorbed into the potential.

## Main definitions
- `dualStrength A x`
- `SolvesEuclideanYangMills A`

## Main results
- `sum_traceForm_dualStrength`, `sum_traceForm_dualStrength_dualStrength`
- `sum_covAdj_dualStrength`: the Bianchi identity for the dual
- `solvesEuclideanYangMills_of_dual_eq`: (anti-)self-dual fields solve the equations
- `sum_covAdj_fieldStrength_eq_zero_of_eventually`: the same near a point

## References
- A. A. Belavin, A. M. Polyakov, A. S. Schwartz, Yu. S. Tyupkin, *Pseudoparticle solutions of the
  Yang-Mills equations*, Phys. Lett. B **59**, 85 (1975)
-/

@[expose] public section

open Matrix Filter PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.GaugeTheory.YangMills
open scoped ContDiff Matrix.Norms.Operator Topology

namespace PhysicsMath.GaugeTheory.Instantons

variable {n : ℕ} {A : Potential n} {x : FourVector} {s : ℝ}

/-- The **dual field strength** `(*F)_μν = ½ ε_μνρσ F_ρσ` of the potential `A`. -/
noncomputable def dualStrength (A : Potential n) (x : FourVector) : Fin 4 → Fin 4 → CMatrix n :=
  dualTwoForm (fieldStrength A x)

/-- The dual of the field strength, component by component. -/
theorem dualStrength_eq (A : Potential n) (x : FourVector) :
    dualStrength A x = ![
      ![0, fieldStrength A x 2 3, -fieldStrength A x 1 3, fieldStrength A x 1 2],
      ![-fieldStrength A x 2 3, 0, fieldStrength A x 0 3, -fieldStrength A x 0 2],
      ![fieldStrength A x 1 3, -fieldStrength A x 0 3, 0, fieldStrength A x 0 1],
      ![-fieldStrength A x 1 2, fieldStrength A x 0 2, -fieldStrength A x 0 1, 0]] :=
  dualTwoForm_eq (fieldStrength_antisymm A x)

/-- `**F = F`. -/
theorem dualTwoForm_dualStrength (A : Potential n) (x : FourVector) :
    dualTwoForm (dualStrength A x) = fieldStrength A x :=
  dualTwoForm_dualTwoForm (fieldStrength_antisymm A x)

/-- `∑ ⟨F_μν, *F_μν⟩ = ½ ε^μνρσ Re tr (F_μν F_ρσ)`. -/
theorem sum_traceForm_dualStrength (A : Potential n) (x : FourVector) :
    ∑ μ, ∑ ν, traceForm n (fieldStrength A x μ ν) (dualStrength A x μ ν)
      = 1 / 2 * pseudoscalarContract (fieldStrength A x) :=
  sum_bilin_dualTwoForm (traceForm n) (fieldStrength A x)

/-- `∑ ⟨*F, *F⟩ = ∑ ⟨F, F⟩`. -/
theorem sum_traceForm_dualStrength_dualStrength (A : Potential n) (x : FourVector) :
    ∑ μ, ∑ ν, traceForm n (dualStrength A x μ ν) (dualStrength A x μ ν)
      = ∑ μ, ∑ ν, traceForm n (fieldStrength A x μ ν) (fieldStrength A x μ ν) :=
  sum_bilin_dualTwoForm_dualTwoForm (traceForm n) (fieldStrength_antisymm A x)

private theorem covAdj_zero (A : Potential n) (x : FourVector) (μ : Fin 4) :
    covAdj A (fun _ => 0) x μ = 0 := by
  simp [covAdj, Ring.lie_def]

private theorem covAdj_neg (A : Potential n) (X : FourVector → CMatrix n) (x : FourVector)
    (μ : Fin 4) : covAdj A (fun y => -X y) x μ = -covAdj A X x μ := by
  simp only [covAdj, partialDeriv_neg, Ring.lie_def]
  noncomm_ring

private theorem covAdj_const_smul (A : Potential n) {X : FourVector → CMatrix n}
    (hX : DifferentiableAt ℝ X x) (c : ℝ) (μ : Fin 4) :
    covAdj A (fun y => c • X y) x μ = c • covAdj A X x μ := by
  rw [covAdj, covAdj, partialDeriv_const_smul c hX, smul_add]
  congr 1
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- **The Bianchi identity for the dual**: `∑_μ D_μ (*F)_μν = 0` for every `C²` potential. -/
theorem sum_covAdj_dualStrength (hA : ContDiff ℝ 2 A) (x : FourVector) (ν : Fin 4) :
    ∑ μ, covAdj A (fun y => dualStrength A y μ ν) x μ = 0 := by
  have h : ∀ μ, (fun y => dualStrength A y μ ν) = fun y => ![
      ![0, fieldStrength A y 2 3, -fieldStrength A y 1 3, fieldStrength A y 1 2],
      ![-fieldStrength A y 2 3, 0, fieldStrength A y 0 3, -fieldStrength A y 0 2],
      ![fieldStrength A y 1 3, -fieldStrength A y 0 3, 0, fieldStrength A y 0 1],
      ![-fieldStrength A y 1 2, fieldStrength A y 0 2, -fieldStrength A y 0 1, 0]] μ ν :=
    fun μ => funext fun y => by rw [dualStrength_eq]
  have anti : ∀ μ ν, (fun y => fieldStrength A y μ ν) = fun y => -fieldStrength A y ν μ :=
    fun μ ν => funext fun y => fieldStrength_antisymm A y μ ν
  have b0 := bianchi hA x 1 2 3
  have b1 := bianchi hA x 0 2 3
  have b2 := bianchi hA x 0 3 1
  have b3 := bianchi hA x 0 1 2
  rw [anti 3 1, covAdj_neg] at b0
  rw [anti 3 0, covAdj_neg] at b1
  rw [anti 3 1, anti 1 0, covAdj_neg, covAdj_neg] at b2
  rw [anti 2 0, covAdj_neg] at b3
  obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by omega
  all_goals
    simp only [h, Fin.sum_univ_four, cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
      head_cons, tail_cons, covAdj_zero, covAdj_neg]
  · linear_combination (norm := module) -b0
  · linear_combination (norm := module) b1
  · linear_combination (norm := module) b2
  · linear_combination (norm := module) b3

/-- **The Euclidean Yang-Mills equations** `∑_μ D_μ F_μν = 0` for a `C²` potential. -/
structure SolvesEuclideanYangMills (A : Potential n) : Prop where
  contDiff : ContDiff ℝ 2 A
  equation : ∀ (x : FourVector) (ν : Fin 4),
    ∑ μ, covAdj A (fun y => fieldStrength A y μ ν) x μ = 0

/-- **A self-dual or anti-self-dual field solves the Yang-Mills equations**: more generally, any
field with `*F = s F`, `s ≠ 0`, does. -/
theorem solvesEuclideanYangMills_of_dual_eq (hA : ContDiff ℝ 2 A) (hs : s ≠ 0)
    (h : ∀ x, dualStrength A x = fun μ ν => s • fieldStrength A x μ ν) :
    SolvesEuclideanYangMills A := by
  refine ⟨hA, fun x ν => ?_⟩
  have hF : ∀ μ, DifferentiableAt ℝ (fun y => fieldStrength A y μ ν) x := fun μ =>
    (contDiff_fieldStrength (m := 1) hA μ ν).differentiable one_ne_zero x
  have h1 := sum_covAdj_dualStrength hA x ν
  have h2 : ∀ μ, (fun y => dualStrength A y μ ν) = fun y => s • fieldStrength A y μ ν :=
    fun μ => funext fun y => by rw [h]
  simp only [h2, covAdj_const_smul A (hF _), ← Finset.smul_sum] at h1
  exact (smul_eq_zero.1 h1).resolve_left hs

private theorem contDiff_fieldStrength_at {B : Potential n} (hB : ContDiff ℝ 2 B) (μ ν : Fin 4)
    {x : FourVector} : DifferentiableAt ℝ (fun y => fieldStrength B y μ ν) x :=
  (contDiff_fieldStrength (m := 1) hB μ ν).differentiable one_ne_zero x

/-- The same near a point: if the potential is `C²` at `x` and `*F = s F` near `x`, then the
Yang-Mills equations hold at `x`. -/
theorem sum_covAdj_fieldStrength_eq_zero_of_eventually (hA : ContDiffAt ℝ 2 A x) (hs : s ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, dualStrength A y = fun μ ν => s • fieldStrength A y μ ν) (ν : Fin 4) :
    ∑ μ, covAdj A (fun y => fieldStrength A y μ ν) x μ = 0 := by
  obtain ⟨u, hu, huA⟩ := hA.contDiffOn le_rfl (by simp)
  obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.1 hu
  obtain ⟨ε, hε, -, B, hB, hBA⟩ := exists_contDiff_eqOn_ball (n := 2) hv hxv (huA.mono hvu)
  have hev : ∀ᶠ y in 𝓝 x, B =ᶠ[𝓝 y] A := by
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact hBA hz
  have hF : ∀ᶠ y in 𝓝 x, fieldStrength B y = fieldStrength A y := by
    filter_upwards [hev] with y hy
    funext μ ν
    have hc : ∀ κ, (fun z => B z κ) =ᶠ[𝓝 y] fun z => A z κ := fun κ =>
      hy.mono fun z hz => congrFun hz κ
    have e : ∀ κ α, partialDeriv α (fun z => B z κ) y = partialDeriv α (fun z => A z κ) y :=
      fun κ α => partialDeriv_congr_of_eventuallyEq (hc κ) α
    simp only [fieldStrength, e, hy.self_of_nhds]
  have hB' : ContDiff ℝ 2 B := hB
  have key : ∀ μ, covAdj B (fun y => dualStrength B y μ ν) x μ
      = s • covAdj A (fun y => fieldStrength A y μ ν) x μ := by
    intro μ
    have hd : (fun y => dualStrength B y μ ν) =ᶠ[𝓝 x] fun y => s • fieldStrength B y μ ν := by
      filter_upwards [hF, h] with y hy hy'
      unfold dualStrength at hy' ⊢
      rw [hy, hy']
    have hFμ : (fun y => fieldStrength B y μ ν) =ᶠ[𝓝 x] fun y => fieldStrength A y μ ν :=
      hF.mono fun y hy => by simp only [hy]
    have hsame : ∀ (X Y : FourVector → CMatrix n), X =ᶠ[𝓝 x] Y →
        covAdj B X x μ = covAdj A Y x μ := fun X Y hXY => by
      rw [covAdj, covAdj, partialDeriv_congr_of_eventuallyEq hXY, hXY.self_of_nhds,
        (hev.self_of_nhds).self_of_nhds]
    have hsF : (fun y => s • fieldStrength B y μ ν)
        =ᶠ[𝓝 x] fun y => s • fieldStrength A y μ ν :=
      hFμ.mono fun y (hy : fieldStrength B y μ ν = fieldStrength A y μ ν) =>
        show s • fieldStrength B y μ ν = s • fieldStrength A y μ ν by rw [hy]
    rw [hsame _ _ (hd.trans hsF),
      covAdj_const_smul A ((contDiff_fieldStrength_at hB' μ ν).congr_of_eventuallyEq hFμ.symm)]
  have h1 := sum_covAdj_dualStrength hB' x ν
  simp only [key, ← Finset.smul_sum] at h1
  exact (smul_eq_zero.1 h1).resolve_left hs

end PhysicsMath.GaugeTheory.Instantons
