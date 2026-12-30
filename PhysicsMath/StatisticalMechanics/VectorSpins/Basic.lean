module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PhysicsMath.CondensedMatter.LatticeVibrations.Basic
public import PhysicsMath.Mathematics.PiCoordinate
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Density

/-!
# Classical spins with `N` components

Every site carries a unit vector of `ℝ^N`: an Ising spin for `N = 1`, a plane rotator for `N = 2`,
a classical Heisenberg spin for `N = 3`. The energy is `-∑_b J_b φ_{s b} · φ_{t b}` over a finite
set of bonds `b` that join the sites `s b` and `t b`. The reference measure is the product of a
measure `ν` of one spin, concentrated on the unit sphere (for instance `unitSphereMeasure N`), and
the state is the canonical density of `GrandCanonical/Density.lean`.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`): the state is the canonical
  density `exp (-β H) / Z`.

The energy, and the measure `ν` with which the orientations of a spin are counted, are an input
that describes the system.

## Main definitions
- `spinEnergy`: the energy on a finite graph
- `spinMean`: the canonical expectation value
- `IsRotationInvariant ν`: every orthogonal map of `ℝ^N` preserves `ν`
- `torusEnergy`, `torusMean`: nearest neighbours on the torus `(ℤ/L)^d` with `J = 1`
- `magnetization`: the mean spin `L^{-d} ∑_x φ_x`
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.VectorSpins

open PhysicsMath.StatisticalMechanics.GrandCanonical

/-- The values of a spin with `N` components. -/
abbrev Spin (N : ℕ) := EuclideanSpace ℝ (Fin N)

variable {V B : Type*} [Fintype V] [Fintype B] {N : ℕ}

/-- The energy `-∑_b J_b φ_{s b} · φ_{t b}` of the spins `φ`. -/
noncomputable def spinEnergy (s t : B → V) (J : B → ℝ) (φ : V → Spin N) : ℝ :=
  -∑ b, J b * ⟪φ (s b), φ (t b)⟫_ℝ

/-- The expectation value of `f` in the canonical state of the energy `H` at inverse temperature
`β`, the spins being counted with the measure `ν` at every site. -/
noncomputable def spinMean (ν : Measure (Spin N)) (H : (V → Spin N) → ℝ) (β : ℝ)
    (f : (V → Spin N) → ℝ) : ℝ :=
  expectation (Measure.pi fun _ : V => ν) (gibbsDensity (Measure.pi fun _ : V => ν) H β) f

/-- Every orthogonal map of `ℝ^N` preserves the measure of one spin. -/
def IsRotationInvariant (ν : Measure (Spin N)) : Prop :=
  ∀ R : Spin N ≃ₗᵢ[ℝ] Spin N, MeasurePreserving R ν ν

omit [Fintype V] in
theorem continuous_spinEnergy (s t : B → V) (J : B → ℝ) :
    Continuous (spinEnergy s t J : (V → Spin N) → ℝ) := by
  unfold spinEnergy
  fun_prop

omit [Fintype V] in
/-- The energy does not change when all spins are turned together. -/
theorem spinEnergy_comp_isometry (s t : B → V) (J : B → ℝ) (R : Spin N ≃ₗᵢ[ℝ] Spin N)
    (φ : V → Spin N) : spinEnergy s t J (fun x => R (φ x)) = spinEnergy s t J φ := by
  simp only [spinEnergy, R.inner_map_map]

variable {ν : Measure (Spin N)} [IsFiniteMeasure ν] {H f g : (V → Spin N) → ℝ} {β : ℝ}

/-- All spins have length one, almost everywhere. -/
theorem ae_norm_eq_one (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) :
    ∀ᵐ φ ∂Measure.pi (fun _ : V => ν), ∀ x, ‖φ x‖ = 1 :=
  ae_all_iff.2 fun x => (Measure.quasiMeasurePreserving_eval (μ := fun _ : V => ν) x).ae hν

/-- A continuous function of the spins is integrable. -/
theorem integrable_of_continuous (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : V => ν) := by
  have hK : IsCompact (Set.univ.pi fun _ : V => Metric.closedBall (0 : Spin N) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine .of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_norm_eq_one (V := V) hν] with φ hφ
  exact hC φ fun x _ => mem_closedBall_zero_iff.2 (hφ x).le

/-- The partition function is positive. -/
theorem statePartitionFunction_pos [NeZero ν] (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hH : Continuous H) :
    0 < statePartitionFunction (Measure.pi fun _ : V => ν) H β := by
  exact integral_exp_pos (integrable_of_continuous hν (by fun_prop))

omit [IsFiniteMeasure ν] in
/-- The expectation value as a ratio of two integrals with the Boltzmann factor. -/
theorem spinMean_eq_div (f : (V → Spin N) → ℝ) :
    spinMean ν H β f = (∫ φ, exp (-β * H φ) * f φ ∂Measure.pi (fun _ : V => ν))
      / statePartitionFunction (Measure.pi fun _ : V => ν) H β := by
  rw [spinMean, expectation, ← integral_div]
  exact integral_congr_ae (.of_forall fun φ => by simp only [gibbsDensity, div_mul_eq_mul_div])

theorem spinMean_const [NeZero ν] (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hH : Continuous H) (c : ℝ) :
    spinMean ν H β (fun _ => c) = c := by
  rw [spinMean_eq_div, integral_mul_const]
  exact mul_div_cancel_left₀ c (statePartitionFunction_pos hν hH).ne'

omit [IsFiniteMeasure ν] in
theorem spinMean_nonneg (hf : ∀ φ, 0 ≤ f φ) : 0 ≤ spinMean ν H β f := by
  rw [spinMean_eq_div]
  exact div_nonneg (integral_nonneg fun φ => mul_nonneg (exp_pos _).le (hf φ))
    (integral_nonneg fun φ => (exp_pos _).le)

theorem spinMean_add (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hH : Continuous H) (hf : Continuous f)
    (hg : Continuous g) :
    spinMean ν H β (fun φ => f φ + g φ) = spinMean ν H β f + spinMean ν H β g := by
  simp only [spinMean_eq_div, mul_add]
  rw [integral_add (integrable_of_continuous hν (by fun_prop))
    (integrable_of_continuous hν (by fun_prop)), add_div]

omit [IsFiniteMeasure ν] in
theorem spinMean_const_mul (c : ℝ) :
    spinMean ν H β (fun φ => c * f φ) = c * spinMean ν H β f := by
  simp only [spinMean_eq_div, mul_left_comm _ c]
  rw [integral_const_mul, mul_div_assoc]

theorem spinMean_sum {ι : Type*} (s : Finset ι) {F : ι → (V → Spin N) → ℝ}
    (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hH : Continuous H) (hF : ∀ i, Continuous (F i)) :
    spinMean ν H β (fun φ => ∑ i ∈ s, F i φ) = ∑ i ∈ s, spinMean ν H β (F i) := by
  simp only [spinMean_eq_div, mul_sum]
  rw [integral_finsetSum s (fun i _ => integrable_of_continuous hν (by fun_prop)), sum_div]

/-- Functions that agree on all configurations of unit spins have the same expectation value. -/
theorem spinMean_congr (hν : ∀ᵐ v ∂ν, ‖v‖ = 1)
    (h : ∀ φ : V → Spin N, (∀ x, ‖φ x‖ = 1) → f φ = g φ) :
    spinMean ν H β f = spinMean ν H β g := by
  simp only [spinMean_eq_div]
  refine congrArg (· / _) (integral_congr_ae ?_)
  filter_upwards [ae_norm_eq_one (V := V) hν] with φ hφ
  rw [h φ hφ]

/-- Expectation values respect inequalities that hold for all configurations of unit spins. -/
theorem spinMean_mono (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hH : Continuous H) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ φ : V → Spin N, (∀ x, ‖φ x‖ = 1) → f φ ≤ g φ) :
    spinMean ν H β f ≤ spinMean ν H β g := by
  simp only [spinMean_eq_div]
  refine div_le_div_of_nonneg_right ?_ (integral_nonneg fun φ => (exp_pos _).le)
  refine integral_mono_ae (integrable_of_continuous hν (by fun_prop))
    (integrable_of_continuous hν (by fun_prop)) ?_
  filter_upwards [ae_norm_eq_one (V := V) hν] with φ hφ
  exact mul_le_mul_of_nonneg_left (h φ hφ) (exp_pos _).le

omit [IsFiniteMeasure ν] in
/-- A change of variables that preserves the reference measure and the energy preserves the
expectation values. -/
theorem spinMean_comp (T : (V → Spin N) ≃ᵐ (V → Spin N))
    (hT : MeasurePreserving T (Measure.pi fun _ : V => ν) (Measure.pi fun _ : V => ν))
    (hH : ∀ φ, H (T φ) = H φ) (f : (V → Spin N) → ℝ) :
    spinMean ν H β (fun φ => f (T φ)) = spinMean ν H β f := by
  simp only [spinMean_eq_div]
  rw [← hT.integral_comp' fun φ => exp (-β * H φ) * f φ]
  simp only [hH]

/-- **Rotation symmetry**: turning all spins together does not change expectation values. -/
theorem spinMean_comp_isometry {s t : B → V} {J : B → ℝ} (hrot : IsRotationInvariant ν)
    (R : Spin N ≃ₗᵢ[ℝ] Spin N) (f : (V → Spin N) → ℝ) :
    spinMean ν (spinEnergy s t J) β (fun φ => f fun x => R (φ x))
      = spinMean ν (spinEnergy s t J) β f := by
  set T : (V → Spin N) ≃ᵐ (V → Spin N) :=
    MeasurableEquiv.piCongrRight fun _ => R.toHomeomorph.toMeasurableEquiv with hT
  exact spinMean_comp T (measurePreserving_pi _ _ fun _ => hrot R)
    (spinEnergy_comp_isometry s t J R) f

/-! ### Nearest neighbours on a torus -/

open PhysicsMath.CondensedMatter.LatticeVibrations

variable {d L : ℕ} [NeZero L]

/-- The energy `-∑_{x,i} φ_x · φ_{x+e_i}` on the torus `(ℤ/L)^d`. For `L = 2` every bond occurs
twice. -/
noncomputable def torusEnergy (φ : Site d L → Spin N) : ℝ :=
  spinEnergy (B := Site d L × Fin d) Prod.fst (fun b => b.1 + step b.2) (fun _ => 1) φ

/-- The canonical expectation value of nearest neighbour spins on the torus. -/
noncomputable def torusMean (ν : Measure (Spin N)) (β : ℝ) (f : (Site d L → Spin N) → ℝ) : ℝ :=
  spinMean ν torusEnergy β f

/-- The magnetization `M = L^{-d} ∑_x φ_x`. -/
noncomputable def magnetization (φ : Site d L → Spin N) : Spin N :=
  ((L : ℝ) ^ d)⁻¹ • ∑ x, φ x

theorem continuous_torusEnergy : Continuous (torusEnergy : (Site d L → Spin N) → ℝ) :=
  continuous_spinEnergy _ _ _

theorem continuous_magnetization :
    Continuous (magnetization : (Site d L → Spin N) → Spin N) := by
  unfold magnetization
  fun_prop

/-- **Rotation symmetry** of the state on the torus. -/
theorem torusMean_comp_isometry (hrot : IsRotationInvariant ν) (R : Spin N ≃ₗᵢ[ℝ] Spin N)
    (f : (Site d L → Spin N) → ℝ) :
    torusMean ν β (fun φ => f fun x => R (φ x)) = torusMean ν β f :=
  spinMean_comp_isometry (V := Site d L) (s := Prod.fst)
    (t := fun b : Site d L × Fin d => b.1 + step b.2) (J := fun _ => 1) hrot R f

/-- **Translation invariance** of the state on the torus. -/
theorem torusMean_translate (a : Site d L) (f : (Site d L → Spin N) → ℝ) :
    torusMean ν β (fun φ => f fun x => φ (x + a)) = torusMean ν β f := by
  set T : (Site d L → Spin N) ≃ᵐ (Site d L → Spin N) :=
    MeasurableEquiv.piCongrLeft (fun _ : Site d L => Spin N) (Equiv.addRight (-a)) with hT
  have happ : ∀ φ : Site d L → Spin N, T φ = fun x => φ (x + a) := fun φ => by
    funext x
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site d L => Spin N)
      (Equiv.addRight (-a)) φ (x + a)
    simpa using h
  have hmp : MeasurePreserving T (Measure.pi fun _ : Site d L => ν)
      (Measure.pi fun _ : Site d L => ν) :=
    measurePreserving_piCongrLeft (fun _ : Site d L => ν) (Equiv.addRight (-a))
  have h := spinMean_comp (H := torusEnergy) (β := β) T hmp (fun φ => by
    rw [happ]
    simp only [torusEnergy, spinEnergy, Fintype.sum_prod_type]
    refine congrArg _ (Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_)
    simp only [Equiv.coe_addRight, add_right_comm x _ a]) f
  simpa only [happ, torusMean] using h

end PhysicsMath.StatisticalMechanics.VectorSpins
