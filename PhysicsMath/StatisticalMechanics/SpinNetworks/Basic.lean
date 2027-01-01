module

public import PhysicsMath.Mathematics.UnitSphereUniform
public import PhysicsMath.StatisticalMechanics.VectorSpins.Basic

/-!
# Two-terminal networks of classical spins

A network is built from single bonds by putting networks in series and in parallel. It has two
end sites and interior sites, and every site carries a unit vector of `ℝᴺ`. A bond between the
spins `a` and `c` has the energy `-J a·c`, in units of the temperature. The weight of the end
spins `a`, `c` is the Boltzmann factor of the network, integrated over all interior spins. If the
network is put in parallel with another one, the Boltzmann factor of the other one is multiplied by
this weight (`weight_parallel`): the network acts as the energy `-log weight` between its two ends.

## Physical assumptions
None beyond the input that describes the system: the network, the couplings `J` divided by the
temperature, the Boltzmann factor `exp (-energy)` and the uniform distribution of one spin. That
the state has this factor is the principle of maximum entropy (`GrandCanonical/Postulates.lean`),
as for the lattices of `VectorSpins/`.

## Main definitions
- `TwoTerminalNetwork`: bonds, networks in series, networks in parallel
- `TwoTerminalNetwork.Ferromagnetic`: all couplings are non-negative
- `TwoTerminalNetwork.energy`, `TwoTerminalNetwork.weight`

## Main results
- `TwoTerminalNetwork.weight_series`: the weight of networks in series is the average over the
  spin that joins them
- `TwoTerminalNetwork.weight_parallel`: the weights of networks in parallel are multiplied
- `TwoTerminalNetwork.weight_pos`

## References
- J. Zhang, *Positive bond correlations on series-parallel O(n) networks for every n ≥ 3*, public
  note (December 2026), https://github.com/powerofjinbo/rotor-series-parallel
-/

@[expose] public section

open MeasureTheory Real
open scoped InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.SpinNetworks

open PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.VectorSpins (Spin)

/-- A network with two end sites. The number `J` of a bond is the coupling divided by the
temperature. -/
inductive TwoTerminalNetwork
  /-- One bond between the two end sites. -/
  | bond (J : ℝ)
  /-- The second end of `A` is joined with the first end of `B`. -/
  | series (A B : TwoTerminalNetwork)
  /-- The first ends of `A` and `B` are joined, and the second ends are joined. -/
  | parallel (A B : TwoTerminalNetwork)

/-- The uniform probability distribution of one spin. -/
noncomputable def uniformSpin (N : ℕ) : Measure (Spin N) :=
  (unitSphereMeasure N Set.univ)⁻¹ • unitSphereMeasure N

instance (N : ℕ) [NeZero N] : IsProbabilityMeasure (uniformSpin N) := by
  have : NeZero (unitSphereMeasure N) := ⟨unitSphereMeasure_ne_zero N⟩
  unfold uniformSpin
  infer_instance

theorem ae_norm_uniformSpin (N : ℕ) : ∀ᵐ v ∂uniformSpin N, ‖v‖ = 1 :=
  Measure.ae_smul_measure (ae_norm_unitSphereMeasure N) _

theorem integral_uniformSpin {N : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : Spin N → G) : ∫ v, F v ∂uniformSpin N = ⨍ v, F v ∂unitSphereMeasure N := rfl

namespace TwoTerminalNetwork

/-- The interior sites. The joint of two networks in series is the site `Sum.inr ()`. -/
def Interior : TwoTerminalNetwork → Type
  | bond _ => Empty
  | series A B => (A.Interior ⊕ B.Interior) ⊕ Unit
  | parallel A B => A.Interior ⊕ B.Interior

/-- There are finitely many interior sites. -/
instance instFintypeInterior : ∀ A : TwoTerminalNetwork, Fintype A.Interior
  | bond _ => inferInstanceAs (Fintype Empty)
  | series A B =>
    letI := instFintypeInterior A
    letI := instFintypeInterior B
    inferInstanceAs (Fintype ((A.Interior ⊕ B.Interior) ⊕ Unit))
  | parallel A B =>
    letI := instFintypeInterior A
    letI := instFintypeInterior B
    inferInstanceAs (Fintype (A.Interior ⊕ B.Interior))

/-- All bonds favour parallel spins. -/
def Ferromagnetic : TwoTerminalNetwork → Prop
  | bond J => 0 ≤ J
  | series A B => A.Ferromagnetic ∧ B.Ferromagnetic
  | parallel A B => A.Ferromagnetic ∧ B.Ferromagnetic

variable {N : ℕ}

/-- The energy of the network, in units of the temperature, with the spins `a` and `c` at its ends
and the spins `φ` at the interior sites. -/
noncomputable def energy : (A : TwoTerminalNetwork) → Spin N → Spin N → (A.Interior → Spin N) → ℝ
  | bond J, a, c, _ => -(J * ⟪a, c⟫_ℝ)
  | series A B, a, c, φ =>
    A.energy a (φ (.inr ())) (fun i => φ (.inl (.inl i)))
      + B.energy (φ (.inr ())) c fun i => φ (.inl (.inr i))
  | parallel A B, a, c, φ =>
    A.energy a c (fun i => φ (.inl i)) + B.energy a c fun i => φ (.inr i)

/-- **The weight of the end spins**: the Boltzmann factor, averaged over the interior spins. -/
noncomputable def weight (A : TwoTerminalNetwork) (a c : Spin N) : ℝ :=
  ∫ φ, exp (-A.energy a c φ) ∂Measure.pi fun _ : A.Interior => uniformSpin N

/-- The energy is continuous in all spins together. -/
theorem continuous_energy (A : TwoTerminalNetwork) : Continuous
    fun x : (Spin N × Spin N) × (A.Interior → Spin N) => A.energy x.1.1 x.1.2 x.2 := by
  induction A with
  | bond J =>
    simp only [energy]
    fun_prop
  | series A B hA hB =>
    have h1 : Continuous fun x : (Spin N × Spin N) × ((series A B).Interior → Spin N) =>
        ((x.1.1, x.2 (.inr ())), fun i => x.2 (.inl (.inl i))) := by fun_prop
    have h2 : Continuous fun x : (Spin N × Spin N) × ((series A B).Interior → Spin N) =>
        ((x.2 (.inr ()), x.1.2), fun i => x.2 (.inl (.inr i))) := by fun_prop
    exact (hA.comp h1).add (hB.comp h2)
  | parallel A B hA hB =>
    have h1 : Continuous fun x : (Spin N × Spin N) × ((parallel A B).Interior → Spin N) =>
        (x.1, fun i => x.2 (.inl i)) := by fun_prop
    have h2 : Continuous fun x : (Spin N × Spin N) × ((parallel A B).Interior → Spin N) =>
        (x.1, fun i => x.2 (.inr i)) := by fun_prop
    exact (hA.comp h1).add (hB.comp h2)

variable [NeZero N]

@[simp] theorem weight_bond (J : ℝ) (a c : Spin N) : (bond J).weight a c = exp (J * ⟪a, c⟫_ℝ) := by
  simp [weight, energy]

/-- The average over two families of spins. -/
private theorem integral_spins_sum {α β : Type*} [Fintype α] [Fintype β]
    (F : (α ⊕ β → Spin N) → ℝ) :
    ∫ φ, F φ ∂(Measure.pi fun _ : α ⊕ β => uniformSpin N)
      = ∫ x, F (Sum.elim x.1 x.2) ∂((Measure.pi fun _ : α => uniformSpin N).prod
        (Measure.pi fun _ : β => uniformSpin N)) := by
  refine ((measurePreserving_sumPiEquivProdPi_symm
    (fun _ : α ⊕ β => uniformSpin N)).integral_comp' F).symm.trans ?_
  refine integral_congr_ae (.of_forall fun x => congrArg F (funext fun i => ?_))
  cases i <;> rfl

/-- The product of two weights is the average over the interior spins of both networks. -/
private theorem weight_mul_weight (A B : TwoTerminalNetwork) (a b b' c : Spin N) :
    A.weight a b * B.weight b' c = ∫ φ : A.Interior ⊕ B.Interior → Spin N,
      exp (-(A.energy a b (fun i => φ (.inl i)) + B.energy b' c fun i => φ (.inr i)))
      ∂Measure.pi fun _ => uniformSpin N := by
  rw [integral_spins_sum, weight, weight, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Sum.elim_inl, Sum.elim_inr, neg_add, exp_add]

/-- **Networks in parallel**: the weights are multiplied. -/
theorem weight_parallel (A B : TwoTerminalNetwork) (a c : Spin N) :
    (parallel A B).weight a c = A.weight a c * B.weight a c :=
  (weight_mul_weight A B a c a c).symm

/-- **Networks in series**: the weight is the average over the spin that joins them. -/
theorem weight_series (A B : TwoTerminalNetwork) (a c : Spin N) :
    (series A B).weight a c = ⨍ b, A.weight a b * B.weight b c ∂unitSphereMeasure N := by
  let F : ((A.Interior ⊕ B.Interior) ⊕ Unit → Spin N) → ℝ := fun φ =>
    exp (-(A.energy a (φ (.inr ())) (fun i => φ (.inl (.inl i)))
      + B.energy (φ (.inr ())) c fun i => φ (.inl (.inr i))))
  have hF : Continuous F := by
    have h1 : Continuous fun φ : (A.Interior ⊕ B.Interior) ⊕ Unit → Spin N =>
        ((a, φ (.inr ())), fun i => φ (.inl (.inl i))) := by fun_prop
    have h2 : Continuous fun φ : (A.Interior ⊕ B.Interior) ⊕ Unit → Spin N =>
        ((φ (.inr ()), c), fun i => φ (.inl (.inr i))) := by fun_prop
    exact continuous_exp.comp ((A.continuous_energy.comp h1).add (B.continuous_energy.comp h2)).neg
  have hi : Integrable F (Measure.pi fun _ => uniformSpin N) :=
    VectorSpins.integrable_of_continuous (ae_norm_uniformSpin N) hF
  have hi' : Integrable (fun x : (A.Interior ⊕ B.Interior → Spin N) × (Unit → Spin N) =>
      F (Sum.elim x.1 x.2)) ((Measure.pi fun _ => uniformSpin N).prod
        (Measure.pi fun _ => uniformSpin N)) := by
    refine ((measurePreserving_sumPiEquivProdPi_symm (fun _ : (A.Interior ⊕ B.Interior) ⊕ Unit =>
      uniformSpin N)).integrable_comp_of_integrable hi).congr
        (.of_forall fun x => congrArg F (funext fun i => ?_))
    cases i <;> rfl
  calc (series A B).weight a c = ∫ φ, F φ ∂Measure.pi fun _ => uniformSpin N := rfl
    _ = ∫ y : Unit → Spin N, A.weight a (y ()) * B.weight (y ()) c
        ∂Measure.pi fun _ => uniformSpin N := by
      rw [integral_spins_sum, integral_prod_symm _ hi']
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [weight_mul_weight, F, Sum.elim_inl, Sum.elim_inr]
    _ = ∫ b, A.weight a b * B.weight b c ∂uniformSpin N :=
      (measurePreserving_funUnique (uniformSpin N) Unit).integral_comp'
        fun b => A.weight a b * B.weight b c
    _ = ⨍ b, A.weight a b * B.weight b c ∂unitSphereMeasure N := integral_uniformSpin _

/-- The weight is positive. -/
theorem weight_pos (A : TwoTerminalNetwork) (a c : Spin N) : 0 < A.weight a c :=
  integral_exp_pos (VectorSpins.integrable_of_continuous (ae_norm_uniformSpin N)
    ((continuous_exp.comp A.continuous_energy.neg).comp
      (by fun_prop : Continuous fun φ : A.Interior → Spin N => ((a, c), φ))))

end TwoTerminalNetwork

end PhysicsMath.StatisticalMechanics.SpinNetworks
