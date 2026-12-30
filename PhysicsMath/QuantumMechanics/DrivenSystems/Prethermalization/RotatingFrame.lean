module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.QuantumMechanics.DrivenSystems.Prethermalization.Commutator

/-!
# One rotating frame for a periodically driven many-body system

The Hamiltonian is `H t = D + V t` with a static potential `D` and a drive `V` of period `T` with
mean zero. Let `A` be an antiderivative of `V` and `Y t = e^{-i A t}` (units with `ħ = 1`). If
`i U' = H U`, then `Ũ = Y† U` satisfies `i Ũ' = (D + W t) Ũ` with

  `W = ∑_{k ≥ 1} (i ad_A)^k D / k! + ∑_{k ≥ 1} (i ad_A)^k V · k / (k + 1)!`,

the leading terms `V` cancel. `W` is again a potential, and for a fast drive it is small:
if `‖D‖_κ ≤ d`, `‖V‖_κ ≤ v` and `8 T v ≤ κ - κ'`, then
`‖W‖_κ' ≤ (8 T v / (κ - κ')) (d + v)`. The new static part is `D + ⟨W⟩` and the new drive is
`W - ⟨W⟩`, with the mean over a period. All constants are **independent of the number of sites**.

## Physical assumptions
The Schrödinger equation with a time-dependent Hamiltonian. The potentials `D`, `V` are inputs that
describe the system.

## Main definitions
- `IsDrive T D V`: self-adjoint potentials, `V` continuous, of period `T` and with mean zero
- `IsFrame H H' Y`: the unitaries `Y` turn the Hamiltonian `H` into `H'`
- `primitive centred T V`: the antiderivative `A` of `V`, with `A 0 = 0` or with mean zero
- `rotatedPart centred T D V t`: `W t`
- `rotationStep centred T`: `(D, V) ↦ (D + ⟨W⟩, W - ⟨W⟩)`, and `frameUnitary`: `Y`

## Main results
- `mem_unitary_of_hasDerivAt`: solutions of the Schrödinger equation are unitary
- `IsDrive.isFrame_rotationStep`: **the Hamiltonian in the rotating frame**
- `IsDrive.isDrive_rotationStep`: the new pair is again a drive
- `IsDrive.hasStrength_rotatedPart`: **the bound of `W`**

## References
- D. A. Abanin, W. De Roeck, W. W. Ho, F. Huveneers, *A Rigorous Theory of Many-Body
  Prethermalization for Periodically Driven and Closed Quantum Systems*, Commun. Math. Phys.
  354, 809 (2017)
-/

@[expose] public section

open Finset MeasureTheory NormedSpace
open Complex (I conj_I norm_I)
open scoped Matrix.Norms.L2Operator Nat

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics
open LocalPotential

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

/-! ### Frames -/

/-- The unitaries `Y t` turn the Hamiltonian `H` into `H'`: `(Y†)' = -i (H' Y† - Y† H)`, so that
`Y† U` evolves with `H'` if `U` evolves with `H`. -/
structure IsFrame (H H' Y : ℝ → Op Q) : Prop where
  /-- The change of frame is unitary. -/
  mem_unitary : ∀ t, Y t ∈ unitary (Op Q)
  /-- The equation of the change of frame. -/
  hasDerivAt : ∀ t, HasDerivAt (fun s => star (Y s))
    ((-I) • (H' t * star (Y t) - star (Y t) * H t)) t

/-- Nothing changes in the frame `Y = 1`. -/
theorem IsFrame.refl (H : ℝ → Op Q) : IsFrame H H fun _ => 1 :=
  ⟨fun _ => one_mem _, fun t => by
    simpa using hasDerivAt_const t (1 : Op Q)⟩

/-- Two changes of frame in succession: the unitaries are multiplied. -/
theorem IsFrame.trans {H H₁ H₂ Y₁ Y₂ : ℝ → Op Q} (h₁ : IsFrame H H₁ Y₁)
    (h₂ : IsFrame H₁ H₂ Y₂) : IsFrame H H₂ fun t => Y₁ t * Y₂ t := by
  refine ⟨fun t => mul_mem (h₁.mem_unitary t) (h₂.mem_unitary t), fun t => ?_⟩
  simp only [star_mul]
  refine ((h₂.hasDerivAt t).mul (h₁.hasDerivAt t)).congr_deriv ?_
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub, mul_assoc,
    sub_add_sub_cancel]

/-- **The Schrödinger equation in the new frame**: if `U' = -i H U`, then
`(Y† U)' = -i H' (Y† U)`. -/
theorem IsFrame.hasDerivAt_mul {H H' Y U : ℝ → Op Q} (h : IsFrame H H' Y)
    (hU : ∀ t, HasDerivAt U ((-I) • (H t * U t)) t) (t : ℝ) :
    HasDerivAt (fun s => star (Y s) * U s) ((-I) • (H' t * (star (Y t) * U t))) t := by
  refine ((h.hasDerivAt t).mul (hU t)).congr_deriv ?_
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_assoc, sub_add_cancel]

/-- **The evolution is unitary**: a solution of `U' = -i H U`, `U 0 = 1`, with self-adjoint
`H t`. -/
theorem mem_unitary_of_hasDerivAt {H U : ℝ → Op Q} (hH : ∀ t, IsSelfAdjoint (H t))
    (hU0 : U 0 = 1) (hU : ∀ t, HasDerivAt U ((-I) • (H t * U t)) t) (t : ℝ) :
    U t ∈ unitary (Op Q) := by
  have hd : ∀ s, HasDerivAt (fun s => star (U s) * U s) 0 s := by
    intro s
    refine ((hU s).star.mul (hU s)).congr_deriv ?_
    rw [star_smul, star_mul, (hH s).star_eq, star_neg, Complex.star_def, conj_I, neg_neg,
      smul_mul_assoc, mul_smul_comm, neg_smul, mul_assoc, add_neg_cancel]
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  simp only [hU0, mul_one, star_one] at h
  exact Unitary.mem_iff.2 ⟨h, mul_eq_one_comm.1 h⟩

/-! ### The data of a driven system -/

/-- A static potential `D` and a drive `V` of period `T`: all terms self-adjoint, `V` continuous
and with mean zero. -/
structure IsDrive (T : ℝ) (D : LocalPotential Q) (V : ℝ → LocalPotential Q) : Prop where
  /-- The terms of the static part are observables. -/
  static_hermitian : D.IsHermitian
  /-- The terms of the drive are observables. -/
  drive_hermitian : ∀ t, (V t).IsHermitian
  /-- The drive is continuous in time. -/
  continuous : Continuous V
  /-- The drive has the period `T`. -/
  periodic : Function.Periodic V T
  /-- The average of the drive over a period vanishes; an average belongs to `D`. -/
  mean_zero : ∫ t in (0 : ℝ)..T, V t = 0

/-- The average over a period. -/
noncomputable def periodAverage (T : ℝ) (f : ℝ → LocalPotential Q) : LocalPotential Q :=
  T⁻¹ • ∫ t in (0 : ℝ)..T, f t

/-- The antiderivative of the drive: `∫₀ᵗ V`, which vanishes at `t = 0`, or, if `centred`, the
same minus its average over a period. -/
noncomputable def primitive (centred : Bool) (T : ℝ) (V : ℝ → LocalPotential Q) (t : ℝ) :
    LocalPotential Q :=
  (∫ s in (0 : ℝ)..t, V s)
    - if centred then periodAverage T (fun u => ∫ s in (0 : ℝ)..u, V s) else 0

/-- The generator `i ad_A` of the change of frame on potentials. -/
noncomputable def rotationGenerator (A : LocalPotential Q) :
    LocalPotential Q →L[ℂ] LocalPotential Q :=
  I • ad A

/-- `W t`: the part of the Hamiltonian in the rotating frame that is not `D`. -/
noncomputable def rotatedPart (centred : Bool) (T : ℝ) (D : LocalPotential Q)
    (V : ℝ → LocalPotential Q) (t : ℝ) : LocalPotential Q :=
  exp (rotationGenerator (primitive centred T V t)) (D + V t)
    - (∫ s in (0 : ℝ)..1, exp (s • rotationGenerator (primitive centred T V t)) (V t)) - D

/-- **One step**: the new static potential `D + ⟨W⟩` and the new drive `W - ⟨W⟩`. -/
noncomputable def rotationStep (centred : Bool) (T : ℝ)
    (p : LocalPotential Q × (ℝ → LocalPotential Q)) :
    LocalPotential Q × (ℝ → LocalPotential Q) :=
  (p.1 + periodAverage T (rotatedPart centred T p.1 p.2),
    fun t => rotatedPart centred T p.1 p.2 t - periodAverage T (rotatedPart centred T p.1 p.2))

/-- The change of frame `Y t = e^{-i A t}`. -/
noncomputable def frameUnitary (centred : Bool) (T : ℝ) (V : ℝ → LocalPotential Q) (t : ℝ) :
    Op Q :=
  exp ((-I) • total (primitive centred T V t))

/-- `Y† = e^{i A}`. -/
theorem star_frameUnitary {centred : Bool} {T t : ℝ} {V : ℝ → LocalPotential Q}
    (hA : (primitive centred T V t).IsHermitian) :
    star (frameUnitary centred T V t) = exp (I • total (primitive centred T V t)) := by
  rw [frameUnitary, star_exp, star_smul, hA.isSelfAdjoint_total.star_eq, star_neg,
    Complex.star_def, conj_I, neg_neg]

/-! ### Properties of the step -/

/-- The operator of `i ad_A X` is the commutator of `i ∑ A` with the operator of `X`. -/
theorem total_rotationGenerator (A X : LocalPotential Q) :
    total (rotationGenerator A X) = adOp (I • total A) (total X) := by
  rw [rotationGenerator, _root_.smul_apply, map_smul, total_ad, map_smul, _root_.smul_apply]

theorem adjoint_I_smul (X : LocalPotential Q) : adjoint (I • X) = -(I • adjoint X) := by
  refine Subtype.ext (funext fun Z => ?_)
  rw [adjoint_apply, Submodule.coe_neg, Pi.neg_apply, Submodule.coe_smul, Pi.smul_apply,
    Submodule.coe_smul, Pi.smul_apply, adjoint_apply, star_smul, Complex.star_def, conj_I, neg_smul]

private theorem adjoint_rotationGenerator {A : LocalPotential Q} (hA : A.IsHermitian)
    (X : LocalPotential Q) :
    adjoint (rotationGenerator A X) = rotationGenerator A (adjoint X) := by
  rw [rotationGenerator, _root_.smul_apply, adjoint_I_smul, adjoint_ad, hA, smul_neg, neg_neg,
    _root_.smul_apply]

private theorem continuous_exp_potential :
    Continuous (exp : (LocalPotential Q →L[ℂ] LocalPotential Q) → _) := by
  let +nondep : NormedAlgebra ℚ (LocalPotential Q →L[ℂ] LocalPotential Q) :=
    .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous

private theorem continuous_exp_smul_apply (M : LocalPotential Q →L[ℂ] LocalPotential Q)
    (X : LocalPotential Q) : Continuous fun s : ℝ => exp (s • M) X :=
  (continuous_exp_potential.comp (continuous_id.smul continuous_const)).clm_apply
    continuous_const

namespace IsDrive

variable {T : ℝ} {D : LocalPotential Q} {V : ℝ → LocalPotential Q} (h : IsDrive T D V)
  (centred : Bool)

include h

theorem hasDerivAt_primitive (t : ℝ) : HasDerivAt (primitive centred T V) (V t) t :=
  (h.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.sub_const _

theorem continuous_primitive : Continuous (primitive centred T V) :=
  continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_primitive centred t).continuousAt

/-- The antiderivative has the period of the drive, since the drive has mean zero. -/
theorem periodic_primitive : Function.Periodic (primitive centred T V) T := by
  intro t
  have hi : ∀ a b, IntervalIntegrable V volume a b := fun a b =>
    h.continuous.intervalIntegrable a b
  have e : ∫ s in (0 : ℝ)..t + T, V s = ∫ s in (0 : ℝ)..t, V s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (t + T)),
      h.periodic.intervalIntegral_add_eq t 0, zero_add, h.mean_zero, add_zero]
  rw [primitive, primitive, e]

private theorem isHermitian_integral (a b : ℝ) : (∫ s in a..b, V s).IsHermitian :=
  .integral h.continuous h.drive_hermitian a b

theorem isHermitian_primitive (t : ℝ) : (primitive centred T V t).IsHermitian := by
  refine (h.isHermitian_integral 0 t).sub ?_
  split_ifs
  · refine .smul _ (.integral ?_ (fun u => h.isHermitian_integral 0 u) _ _)
    exact intervalIntegral.continuous_primitive (fun a b => h.continuous.intervalIntegrable a b) 0
  · exact map_zero _

/-- **`‖A t‖_κ ≤ T sup ‖V‖_κ`**, for both choices of the antiderivative. -/
theorem hasStrength_primitive (hT : 0 < T) {κ v : ℝ} (hv : 0 ≤ v)
    (hV : ∀ t, (V t).HasStrength κ v) (t : ℝ) :
    (primitive centred T V t).HasStrength κ (T * v) := by
  obtain ⟨u, hu, e⟩ := (h.periodic_primitive centred).exists_mem_Ico₀ hT t
  rw [e]
  have hint : ∀ a b : ℝ, a ≤ b → (∫ s in a..b, V s).HasStrength κ ((b - a) * v) := by
    intro a b hab
    refine (hasStrength_integral (g := fun _ => v) hab h.continuous intervalIntegrable_const
      fun s _ => hV s).mono le_rfl ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ((∫ r in (0 : ℝ)..u, V r) - ∫ r in (0 : ℝ)..s, V r).HasStrength κ (T * v) := by
    intro s hs
    rw [intervalIntegral.integral_interval_sub_left (h.continuous.intervalIntegrable _ _)
      (h.continuous.intervalIntegrable _ _)]
    rcases le_total s u with hsu | hsu
    · exact (hint s u hsu).mono le_rfl
        (mul_le_mul_of_nonneg_right (by linarith [hs.1, hu.2]) hv)
    · rw [intervalIntegral.integral_symm]
      exact (hint u s hsu).neg.mono le_rfl
        (mul_le_mul_of_nonneg_right (by linarith [hs.2, hu.1]) hv)
  cases centred
  · simpa [primitive] using hdiff 0 (Set.left_mem_Icc.2 hT.le)
  have hc : Continuous fun s => ∫ r in (0 : ℝ)..s, V r :=
    intervalIntegral.continuous_primitive (fun a b => h.continuous.intervalIntegrable a b) 0
  have e2 : primitive true T V u
      = T⁻¹ • ∫ s in (0 : ℝ)..T, ((∫ r in (0 : ℝ)..u, V r) - ∫ r in (0 : ℝ)..s, V r) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hT.ne',
      one_smul]
    rfl
  have h3 := hasStrength_integral (κ := κ) (g := fun _ => T * v) hT.le
    (f := fun s => (∫ r in (0 : ℝ)..u, V r) - ∫ r in (0 : ℝ)..s, V r)
    (continuous_const.sub hc) intervalIntegrable_const hdiff
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h3
  rw [e2]
  refine (h3.rsmul _).mono le_rfl (le_of_eq ?_)
  rw [abs_of_nonneg (inv_nonneg.2 hT.le), inv_mul_cancel_left₀ hT.ne']

theorem continuous_rotatedPart : Continuous (rotatedPart centred T D V) := by
  have hM : Continuous fun t => rotationGenerator (primitive centred T V t) :=
    (ad.continuous.comp (h.continuous_primitive centred)).const_smul I
  refine ((((continuous_exp_potential.comp hM).clm_apply
    (continuous_const.add h.continuous)).sub ?_).sub continuous_const)
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact (continuous_exp_potential.comp (continuous_snd.smul (hM.comp continuous_fst))).clm_apply
    (h.continuous.comp continuous_fst)

theorem periodic_rotatedPart : Function.Periodic (rotatedPart centred T D V) T := fun t => by
  rw [rotatedPart, rotatedPart, h.periodic_primitive centred t, h.periodic t]

theorem isHermitian_rotatedPart (t : ℝ) : (rotatedPart centred T D V t).IsHermitian := by
  have hA := h.isHermitian_primitive centred t
  set M := rotationGenerator (primitive centred T V t) with hM
  have hexp : ∀ (s : ℝ) (X : LocalPotential Q), X.IsHermitian → (exp (s • M) X).IsHermitian := by
    intro s X hX
    have h1 := exp_intertwine adjoint (s • M) (s • M) (fun Y => by
      rw [_root_.smul_apply, map_smul, _root_.smul_apply, hM,
        adjoint_rotationGenerator hA]) X
    rwa [hX] at h1
  refine (LocalPotential.IsHermitian.sub ?_ ?_).sub h.static_hermitian
  · simpa using hexp 1 _ (h.static_hermitian.add (h.drive_hermitian t))
  rw [IsHermitian, ← adjoint.intervalIntegral_comp_comm
    ((continuous_exp_smul_apply M (V t)).intervalIntegrable 0 1)]
  exact intervalIntegral.integral_congr fun s _ => hexp s _ (h.drive_hermitian t)

/-- The new pair is again a static potential and a drive with mean zero. -/
theorem isDrive_rotationStep (hT : T ≠ 0) :
    IsDrive T (rotationStep centred T (D, V)).1 (rotationStep centred T (D, V)).2 := by
  have hc := h.continuous_rotatedPart centred
  have havg : (periodAverage T (rotatedPart centred T D V)).IsHermitian :=
    .smul _ (.integral hc (h.isHermitian_rotatedPart centred) _ _)
  refine ⟨h.static_hermitian.add havg, fun t => (h.isHermitian_rotatedPart centred t).sub havg,
    hc.sub continuous_const, fun t => ?_, ?_⟩
  · change rotatedPart centred T D V (t + T) - _ = rotatedPart centred T D V t - _
    rw [h.periodic_rotatedPart centred t]
  · change ∫ t in (0 : ℝ)..T,
      (rotatedPart centred T D V t - periodAverage T (rotatedPart centred T D V)) = 0
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, periodAverage, smul_smul, mul_inv_cancel₀ hT,
      one_smul, sub_self]

/-- **The Hamiltonian in the rotating frame**: `Y t = e^{-iA t}` turns `D + V t` into `D + W t`,
which is the new static potential plus the new drive. -/
theorem isFrame_rotationStep :
    IsFrame (fun t => total (D + V t))
      (fun t => total ((DrivenSystems.rotationStep centred T (D, V)).1
        + (DrivenSystems.rotationStep centred T (D, V)).2 t))
      (frameUnitary centred T V) := by
  have hA := h.isHermitian_primitive centred
  refine ⟨fun t => ?_, fun t => ?_⟩
  · let +nondep : NormedAlgebra ℚ (Op Q) := .restrictScalars ℚ ℂ (Op Q)
    refine exp_mem_unitary_of_mem_skewAdjoint ?_
    rw [skewAdjoint.mem_iff, star_smul, (hA t).isSelfAdjoint_total.star_eq, star_neg,
      Complex.star_def, conj_I, neg_neg, neg_smul, neg_neg]
  set A := primitive centred T V t with hAdef
  set X : Op Q := I • total A with hX
  have hd : HasDerivAt (fun s => I • total (primitive centred T V s)) (I • total (V t)) t :=
    ((total.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (h.hasDerivAt_primitive centred t)).const_smul I
  have e1 : (fun s => star (frameUnitary centred T V s))
      = fun s => exp (I • total (primitive centred T V s)) :=
    funext fun s => star_frameUnitary (hA s)
  rw [e1, star_frameUnitary (hA t)]
  refine (hasDerivAt_exp_comp hd).congr_deriv ?_
  simp only [← hAdef, ← hX]
  set M := rotationGenerator A with hM
  -- the operators of the two potentials in `W`
  have hint : ∀ (s : ℝ) (Y : LocalPotential Q),
      total (exp (s • M) Y) = exp (s • adOp X) (total Y) := fun s Y =>
    exp_intertwine (total.restrictScalars ℝ) (s • M) (s • adOp X) (fun Z => by
      change total (s • M Z) = s • adOp X (total Z)
      rw [hM, hX, ← total_rotationGenerator]
      exact (total.restrictScalars ℝ).map_smul s _) Y
  set K : Op Q := ∫ s in (0 : ℝ)..1, exp (s • adOp X) (total (V t)) with hK
  have hKt : total (∫ s in (0 : ℝ)..1, exp (s • M) (V t)) = K := by
    rw [← total.intervalIntegral_comp_comm
      ((continuous_exp_smul_apply M (V t)).intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun s _ => hint s _
  have hK' : ∫ s in (0 : ℝ)..1, exp (s • adOp X) (I • total (V t)) = I • K := by
    rw [hK, ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun s _ => map_smul _ _ _
  have hH : total ((DrivenSystems.rotationStep centred T (D, V)).1
        + (DrivenSystems.rotationStep centred T (D, V)).2 t)
      = exp X * total (D + V t) * exp (-X) - K := by
    have e2 : (DrivenSystems.rotationStep centred T (D, V)).1
        + (DrivenSystems.rotationStep centred T (D, V)).2 t
        = exp M (D + V t) - ∫ s in (0 : ℝ)..1, exp (s • M) (V t) := by
      change D + periodAverage T (rotatedPart centred T D V)
        + (rotatedPart centred T D V t - periodAverage T (rotatedPart centred T D V)) = _
      rw [add_add_sub_cancel, rotatedPart, ← hAdef, ← hM, add_sub_cancel]
    have e3 := hint 1 (D + V t)
    rw [one_smul, one_smul, exp_adOp_apply] at e3
    rw [e2, map_sub, e3, hKt]
  have hinv : exp (-X) * exp X = 1 := by
    let +nondep : NormedAlgebra ℚ (Op Q) := .restrictScalars ℚ ℂ (Op Q)
    rw [← exp_add_of_commute (Commute.refl X).neg_left, neg_add_cancel, exp_zero]
  rw [hK', hH, sub_mul, mul_assoc, hinv, mul_one, sub_right_comm, sub_self, zero_sub, smul_neg,
    neg_smul, neg_neg, smul_mul_assoc]

/-- **The bound of `W`**: if `‖D‖_κ ≤ d`, `‖V t‖_κ ≤ v` and `8 T v ≤ κ - κ'`, then
`‖W t‖_κ' ≤ (8 T v / (κ - κ')) (d + v)`. -/
theorem hasStrength_rotatedPart (hT : 0 < T) {κ κ' d v : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hD : D.HasStrength κ d) (hV : ∀ t, (V t).HasStrength κ v) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (hfast : 8 * T * v ≤ κ - κ') (t : ℝ) :
    (rotatedPart centred T D V t).HasStrength κ' (8 * T * v / (κ - κ') * (d + v)) := by
  set A := primitive centred T V t with hAdef
  set M := rotationGenerator A with hM
  have hA : A.HasStrength κ (T * v) := h.hasStrength_primitive centred hT hv hV t
  have hδ : 0 < κ - κ' := sub_pos.2 hκ
  set r : ℝ := 4 * (T * v) / (κ - κ') with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ≤ 1 / 2 := by
    rw [hr, div_le_iff₀ hδ]
    linarith
  have hpow : ∀ (k : ℕ) (X : LocalPotential Q) (b : ℝ), X.HasStrength κ b →
      ((M ^ k) X).HasStrength κ' (k ! * r ^ k * b) := by
    intro k X b hX
    have h1 := (hA.ad_pow hX hκ' hκ k).smul (I ^ k)
    rw [norm_pow, norm_I, one_pow, one_mul] at h1
    have e : ∀ n : ℕ, (M ^ n) X = I ^ n • (ad A ^ n) X := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ' I, pow_succ' (ad A), mul_apply_eq_comp,
          hM, rotationGenerator, _root_.smul_apply, map_smul, smul_smul]
    rwa [e]
  -- the series of `W`
  have hsum : HasSum (fun n : ℕ => ((n + 1)! : ℂ)⁻¹ • (M ^ (n + 1)) (D + V t)
      - ((n + 2)! : ℂ)⁻¹ • (M ^ (n + 1)) (V t)) (rotatedPart centred T D V t) := by
    have h1 := (hasSum_exp_sub_self M (D + V t)).sub (hasSum_integral_exp_smul_sub_self M (V t))
    have e : exp M (D + V t) - (D + V t) - ((∫ s in (0 : ℝ)..1, exp (s • M) (V t)) - V t)
        = rotatedPart centred T D V t := by
      rw [rotatedPart, ← hAdef, ← hM]
      abel
    exact e ▸ h1
  have hgeo : HasSum (fun n : ℕ => r ^ (n + 1) * (d + v)) (r / (1 - r) * (d + v)) := by
    have h1 := (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left r
    rw [← div_eq_mul_inv] at h1
    exact (h1.congr_fun fun n => pow_succ' r n).mul_right _
  refine (hasStrength_hasSum hsum hgeo fun n => ?_).mono le_rfl ?_
  · set a : ℝ := ((n + 1)! : ℝ)⁻¹ with ha
    set b : ℝ := ((n + 2)! : ℝ)⁻¹ with hb
    have hba : b ≤ a := by
      rw [ha, hb]
      exact inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ (n + 1)))
    have e : ((n + 1)! : ℂ)⁻¹ • (M ^ (n + 1)) (D + V t) - ((n + 2)! : ℂ)⁻¹ • (M ^ (n + 1)) (V t)
        = (a : ℂ) • (M ^ (n + 1)) D + ((a - b : ℝ) : ℂ) • (M ^ (n + 1)) (V t) := by
      rw [ha, hb, map_add, smul_add]
      push_cast
      rw [sub_smul]
      abel
    rw [e]
    have h1 := (hpow (n + 1) D d hD).smul (a : ℂ)
    have h2 := (hpow (n + 1) (V t) v (hV t)).smul ((a - b : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hba)] at h2
    refine (h1.add h2).mono le_rfl ?_
    have haf : a * (n + 1)! = 1 := inv_mul_cancel₀ (by positivity)
    have hb0 : 0 ≤ b := by positivity
    calc a * ((n + 1)! * r ^ (n + 1) * d) + (a - b) * ((n + 1)! * r ^ (n + 1) * v)
        ≤ a * ((n + 1)! * r ^ (n + 1) * d) + a * ((n + 1)! * r ^ (n + 1) * v) := by
          gcongr
          exact sub_le_self _ hb0
      _ = (a * (n + 1)!) * (r ^ (n + 1) * (d + v)) := by ring
      _ = r ^ (n + 1) * (d + v) := by rw [haf, one_mul]
  · have h1 : r / (1 - r) ≤ 2 * r := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    refine (mul_le_mul_of_nonneg_right h1 (add_nonneg hd hv)).trans_eq ?_
    rw [hr]
    ring

end IsDrive

end PhysicsMath.QuantumMechanics.DrivenSystems
