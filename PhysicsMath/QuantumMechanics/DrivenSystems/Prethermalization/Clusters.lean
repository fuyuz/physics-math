module

public import PhysicsMath.Mathematics.ProximityClusters
public import PhysicsMath.QuantumMechanics.DrivenSystems.Prethermalization.EffectiveHamiltonian

/-!
# Potentials whose terms are clusters

Let the sites carry a distance. A potential is *clustered* with the step `a` if `Φ Z ≠ 0` only for
sets `Z` that are connected by steps of length at most `a`, as for interactions of neighbouring
sites. Unions of overlapping connected sets are connected, so all potentials of the construction of
`EffectiveHamiltonian.lean` have this property if `D` and `V` have it. Then the effective
Hamiltonian is a local interaction in the sense of `ManyBody/Interaction.lean`, with constants that
do not depend on the number of sites.

## Physical assumptions
None beyond those of `EffectiveHamiltonian.lean`; that the terms are clusters is a property of the
inputs `D`, `V`.

## Main definitions
- `LocalPotential.IsClustered a Φ`

## Main results
- `IsDrive.isClustered_rotationStage`
- `LocalPotential.isLocal_toInteraction`
-/

@[expose] public section

open Finset NormedSpace
open scoped Matrix.Norms.L2Operator
open Complex (I)

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [PseudoMetricSpace Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

namespace LocalPotential

variable {a : ℝ} {Φ A : LocalPotential Q}

/-- Only sets that are connected by steps of length at most `a` carry a term. -/
def IsClustered (a : ℝ) (Φ : LocalPotential Q) : Prop :=
  ∀ Z : Finset Λ, Φ.1 Z ≠ 0 → ((proximityGraph a).induce (Z : Set Λ)).Connected

theorem isClustered_iff : Φ.IsClustered a ↔
    ∀ Z : Finset Λ, ¬((proximityGraph a).induce (Z : Set Λ)).Connected → termMap Z Φ = 0 := by
  refine forall_congr' fun Z => ?_
  rw [termMap_apply]
  exact not_imp_comm

theorem IsClustered.add {Ψ : LocalPotential Q} (h : Φ.IsClustered a) (h' : Ψ.IsClustered a) :
    (Φ + Ψ).IsClustered a :=
  isClustered_iff.2 fun Z hZ => by
    rw [map_add, isClustered_iff.1 h Z hZ, isClustered_iff.1 h' Z hZ, add_zero]

theorem IsClustered.sub {Ψ : LocalPotential Q} (h : Φ.IsClustered a) (h' : Ψ.IsClustered a) :
    (Φ - Ψ).IsClustered a :=
  isClustered_iff.2 fun Z hZ => by
    rw [map_sub, isClustered_iff.1 h Z hZ, isClustered_iff.1 h' Z hZ, sub_zero]

theorem IsClustered.zero : (0 : LocalPotential Q).IsClustered a :=
  isClustered_iff.2 fun _ _ => map_zero _

theorem IsClustered.smul (r : ℝ) (h : Φ.IsClustered a) : (r • Φ).IsClustered a :=
  isClustered_iff.2 fun Z hZ => by
    rw [(termMap Z).map_smul_of_tower, isClustered_iff.1 h Z hZ, smul_zero]

theorem IsClustered.integral {f : ℝ → LocalPotential Q} (hf : Continuous f)
    (h : ∀ s, (f s).IsClustered a) (b c : ℝ) : (∫ s in b..c, f s).IsClustered a :=
  isClustered_iff.2 fun Z hZ => by
    rw [← (termMap Z).intervalIntegral_comp_comm (hf.intervalIntegrable b c),
      intervalIntegral.integral_congr (g := 0) fun s _ => isClustered_iff.1 (h s) Z hZ]
    exact intervalIntegral.integral_zero

theorem IsClustered.hasSum {f : ℕ → LocalPotential Q} (hf : HasSum f Φ)
    (h : ∀ n, (f n).IsClustered a) : Φ.IsClustered a :=
  isClustered_iff.2 fun Z hZ => (hf.mapL (termMap Z)).unique
    (hasSum_zero.congr_fun fun n => isClustered_iff.1 (h n) Z hZ)

/-- The commutator of clustered potentials is clustered: the union of two overlapping connected
sets is connected. -/
theorem IsClustered.ad (hA : A.IsClustered a) (hΦ : Φ.IsClustered a) :
    (LocalPotential.ad A Φ).IsClustered a := by
  intro Z hZ
  rw [ad_apply] at hZ
  obtain ⟨X, -, hX⟩ := exists_ne_zero_of_sum_ne_zero hZ
  obtain ⟨Y, -, hY⟩ := exists_ne_zero_of_sum_ne_zero hX
  split_ifs at hY with h
  swap
  · exact absurd rfl hY
  have hAX : A.1 X ≠ 0 := fun e => hY (by rw [e, map_zero, _root_.zero_apply])
  have hΦY : Φ.1 Y ≠ 0 := fun e => hY (by rw [e, map_zero])
  obtain ⟨x, hxX, hxY⟩ := not_disjoint_iff.1 h.2
  rw [← h.1, coe_union]
  exact SimpleGraph.induce_union_connected (hA X hAX).preconnected (hΦ Y hΦY).preconnected
    ⟨x, hxX, hxY⟩

theorem IsClustered.exp_rotationGenerator (hA : A.IsClustered a) (hΦ : Φ.IsClustered a)
    (s : ℝ) : (exp (s • rotationGenerator A) Φ).IsClustered a := by
  have hpow : ∀ n : ℕ, (((s • rotationGenerator A) ^ n) Φ).IsClustered a := by
    intro n
    induction n with
    | zero => simpa using hΦ
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      refine isClustered_iff.2 fun Z hZ => ?_
      have e : ∀ B : LocalPotential Q, (s • rotationGenerator A) B
          = s • I • LocalPotential.ad A B := fun _ => rfl
      rw [e, (termMap Z).map_smul_of_tower, map_smul, isClustered_iff.1 (hA.ad ih) Z hZ,
        smul_zero, smul_zero]
  refine isClustered_iff.2 fun Z hZ => ((hasSum_exp_apply (s • rotationGenerator A) Φ).mapL
    (termMap Z)).unique (hasSum_zero.congr_fun fun n => ?_)
  rw [map_smul, isClustered_iff.1 (hpow n) Z hZ, smul_zero]

/-- **A clustered potential of finite strength is a local interaction**: with the step `a > 0` and
`‖Φ‖_κ ≤ c` it is local with the decay rate `κ / (2a)` and the strength `2c / (e κ)`. -/
theorem isLocal_toInteraction (hΦ : Φ.IsHermitian) (hc : Φ.IsClustered a) (ha : 0 < a)
    {κ c : ℝ} (hκ : 0 < κ) (h : Φ.HasStrength κ c) :
    (Φ.toInteraction hΦ).IsLocal (κ / (2 * a)) (2 / (Real.exp 1 * κ) * c) := by
  intro x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x)
    (show 0 ≤ 2 / (Real.exp 1 * κ) by positivity))
  rw [mul_sum]
  refine sum_le_sum fun Z _ => ?_
  change ‖Φ.1 Z‖ * Interaction.weight (κ / (2 * a)) Z
    ≤ 2 / (Real.exp 1 * κ) * (Real.exp (κ * Z.card) * ‖Φ.1 Z‖)
  rcases eq_or_ne (Φ.1 Z) 0 with h0 | h0
  · simp [h0]
  have hdiam : Metric.diam (Z : Set Λ) ≤ a * Z.card :=
    (diam_le_of_connected_induce ha.le (hc Z h0)).trans
      (mul_le_mul_of_nonneg_left (by linarith) ha.le)
  have he : κ / (2 * a) * Metric.diam (Z : Set Λ) ≤ κ / 2 * Z.card := by
    refine (mul_le_mul_of_nonneg_left hdiam (by positivity)).trans_eq ?_
    field_simp
  have hm : (Z.card : ℝ) ≤ 2 / (Real.exp 1 * κ) * Real.exp (κ / 2 * Z.card) := by
    have h1 := Real.add_one_le_exp (κ / 2 * Z.card - 1)
    rw [sub_add_cancel, Real.exp_sub, le_div_iff₀ (Real.exp_pos 1)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (Real.exp_pos 1) hκ)]
    nlinarith
  have hw : Interaction.weight (κ / (2 * a)) Z
      ≤ 2 / (Real.exp 1 * κ) * Real.exp (κ * Z.card) := by
    refine (mul_le_mul hm (Real.exp_le_exp.2 he) (Real.exp_pos _).le (by positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  refine (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_eq ?_
  ring

end LocalPotential

namespace IsDrive

open LocalPotential

variable {T a : ℝ} {D : LocalPotential Q} {V : ℝ → LocalPotential Q} (h : IsDrive T D V)

include h

private theorem isClustered_primitive (centred : Bool) (hV : ∀ t, (V t).IsClustered a)
    (t : ℝ) : (primitive centred T V t).IsClustered a := by
  have hi : ∀ t, (∫ s in (0 : ℝ)..t, V s).IsClustered a := fun t =>
    .integral h.continuous hV 0 t
  refine (hi t).sub ?_
  split_ifs
  · exact .smul _ (.integral (intervalIntegral.continuous_primitive
      (fun b c => h.continuous.intervalIntegrable b c) 0) hi 0 T)
  · exact .zero

/-- One step preserves the clusters. -/
private theorem isClustered_step (centred : Bool) (hD : D.IsClustered a)
    (hV : ∀ t, (V t).IsClustered a) :
    (DrivenSystems.rotationStep centred T (D, V)).1.IsClustered a ∧
      ∀ t, ((DrivenSystems.rotationStep centred T (D, V)).2 t).IsClustered a := by
  have hW : ∀ t, (rotatedPart centred T D V t).IsClustered a := by
    intro t
    have hA := h.isClustered_primitive centred hV t
    refine (IsClustered.sub ?_ ?_).sub hD
    · simpa using hA.exp_rotationGenerator (hD.add (hV t)) 1
    refine .integral ?_ (fun s => hA.exp_rotationGenerator (hV t) s) 0 1
    let +nondep : NormedAlgebra ℚ (LocalPotential Q →L[ℂ] LocalPotential Q) :=
      .restrictScalars ℚ ℂ _
    have := NormedSpace.exp_continuous (𝔸 := LocalPotential Q →L[ℂ] LocalPotential Q)
    fun_prop
  have havg : (periodAverage T (rotatedPart centred T D V)).IsClustered a :=
    .smul _ (.integral (h.continuous_rotatedPart centred) hW _ _)
  exact ⟨hD.add havg, fun t => (hW t).sub havg⟩

/-- **All stages are clustered** if `D` and `V` are. -/
theorem isClustered_rotationStage (centred : Bool) (hT : T ≠ 0) (hD : D.IsClustered a)
    (hV : ∀ t, (V t).IsClustered a) (n : ℕ) :
    (rotationStage centred T D V n).1.IsClustered a ∧
      ∀ t, ((rotationStage centred T D V n).2 t).IsClustered a := by
  induction n with
  | zero => exact ⟨hD, hV⟩
  | succ n ih =>
    rw [rotationStage_succ]
    exact (h.isDrive_rotationStage centred hT n).isClustered_step centred ih.1 ih.2

end IsDrive

end PhysicsMath.QuantumMechanics.DrivenSystems
