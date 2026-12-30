module

public import PhysicsMath.StatisticalMechanics.Fluids.CanonicalCorrelations
public import PhysicsMath.StatisticalMechanics.IdealGases.ClassicalGas

/-!
# The classical gas with a pair interaction

`N` particles of mass `M` in a region `Λ` of three-dimensional space, with the energy
`H = ∑ |p i|²/(2M) + ∑_{i<j} u(q i - q j)`, counted with the reference measure
`dq dp/(N! h^{3N})` of `IdealGases/ClassicalGas.lean`. The momenta separate from the positions:
the partition function is `Z_N = Q_N/(N! λ^{3N})`, and the mean of a function of the positions is
its mean with the weight `∏_{i<j} exp (-β u(q i - q j))`. These relations are exact.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`).
- The reference measure and the pair potential `u`, measurable and bounded below (inputs
  that describe the system).

## Main definitions
- `boltzmannFactor`: `exp (-β u)`
- `pairEnergy`, `interactingEnergy`: `U` and `H`

## Main results
- `interactingPartitionFunction_eq`: `Z = Q_N/(N! λ^{3N})`
- `expectation_positions`: the mean of a function of the positions
- `isGibbsIntegrable_interacting`, `isEquilibrium_interacting`: the canonical density maximizes
  the entropy

## Not covered
Hard cores (`u = ∞`) are not covered by the potential `u : ℝ³ → ℝ`; the other files of this
directory treat them by their Boltzmann factor.

## References
- J. E. Mayer, *The Statistical Mechanics of Condensing Systems. I*, J. Chem. Phys. **5**, 67
  (1937)
-/

@[expose] public section

open Real MeasureTheory Finset
open PhysicsMath.StatisticalMechanics.GrandCanonical
open PhysicsMath.StatisticalMechanics.IdealGases

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {N : ℕ} {M h β B : ℝ} {Λ : Set (Fin 3 → ℝ)} {u : (Fin 3 → ℝ) → ℝ}

/-- The Boltzmann factor `exp (-β u(t))` of the pair potential `u`. -/
noncomputable def boltzmannFactor {X : Type*} (β : ℝ) (u : X → ℝ) (t : X) : ℝ :=
  exp (-β * u t)

/-- The potential energy `∑_{i<j} u(q i - q j)`. -/
def pairEnergy {X : Type*} [Sub X] (u : X → ℝ) (q : Fin N → X) : ℝ :=
  ∑ i, ∑ j ∈ Ioi i, u (q i - q j)

/-- The energy `∑ |p i|²/(2M) + ∑_{i<j} u(q i - q j)` of the microstate `(q, p)`. -/
noncomputable def interactingEnergy (M : ℝ) (u : (Fin 3 → ℝ) → ℝ)
    (x : Coordinates N × Coordinates N) : ℝ :=
  gasEnergy M x + pairEnergy u x.1

theorem boltzmannWeight_boltzmannFactor {X : Type*} [AddCommGroup X] (β : ℝ) (u : X → ℝ)
    (q : Fin N → X) :
    boltzmannWeight (boltzmannFactor β u) q = exp (-β * pairEnergy u q) := by
  simp only [boltzmannWeight, boltzmannFactor, pairEnergy, mul_sum, exp_sum]

/-- The Boltzmann factor of an even potential that is **stable**, `∑_{i<j} u ≥ -B N`, is a stable
factor for `β ≥ 0`. -/
theorem isStableFactor_boltzmannFactor {X : Type*} [AddCommGroup X] [MeasurableSpace X]
    {u : X → ℝ} (hu : Measurable u) (he : ∀ t, u (-t) = u t) (hβ : 0 ≤ β)
    (hs : ∀ (N : ℕ) (q : Fin N → X), -(B * N) ≤ pairEnergy u q) :
    IsStableFactor (boltzmannFactor β u) (β * B) where
  measurable := (hu.const_mul _).exp
  nonneg _ := (exp_pos _).le
  even t := by simp only [boltzmannFactor, he]
  weight_le N q := by
    rw [boltzmannWeight_boltzmannFactor, exp_le_exp]
    exact (mul_le_mul_of_nonpos_left (hs N q) (neg_nonpos.2 hβ)).trans_eq (by ring)

private theorem exp_interactingEnergy (x : Coordinates N × Coordinates N) :
    exp (-β * interactingEnergy M u x)
      = boltzmannWeight (boltzmannFactor β u) x.1 * exp (-β * gasEnergy M x) := by
  rw [boltzmannWeight_boltzmannFactor, ← exp_add, interactingEnergy]
  ring_nf

/-- The integral of the momentum part of the Boltzmann factor. -/
private theorem integral_momenta (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) :
    ∫ p : Coordinates N, ∏ i, ∏ a, exp (-(β / (2 * M)) * p i a ^ 2)
      = (h / thermalWavelength M h β) ^ (3 * N) := by
  have h1 : h / thermalWavelength M h β = √(π / (β / (2 * M))) := by
    rw [thermalWavelength, div_div_cancel₀ hh.ne']
    congr 1
    field_simp
  rw [h1, integral_fintype_prod_volume_eq_pow (ι := Fin N)
      (f := fun v : Fin 3 → ℝ => ∏ a, exp (-(β / (2 * M)) * v a ^ 2)),
    integral_fintype_prod_volume_eq_pow (ι := Fin 3)
      (f := fun y : ℝ => exp (-(β / (2 * M)) * y ^ 2)),
    integral_gaussian, ← pow_mul, Fintype.card_fin, Fintype.card_fin]

/-- The integral over phase space of a function of the positions times the Boltzmann factor of
the momenta. -/
private theorem integral_gasMeasure_positions (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (F : Coordinates N → ℝ) :
    ∫ x, F x.1 * exp (-β * gasEnergy M x) ∂gasMeasure N h Λ
      = (∫ q, F q ∂(Measure.pi fun _ : Fin N => volume.restrict Λ))
        / (N.factorial * thermalWavelength M h β ^ (3 * N)) := by
  have hr : volume.restrict (Set.univ.pi fun _ : Fin N => Λ)
      = Measure.pi fun _ : Fin N => volume.restrict Λ := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hexp : ∀ x : Coordinates N × Coordinates N, exp (-β * gasEnergy M x)
      = ∏ i, ∏ a, exp (-(β / (2 * M)) * x.2 i a ^ 2) := fun x => by
    simp only [← exp_sum, gasEnergy, mul_sum]
    exact congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring)
  have hc : (0 : ℝ) ≤ ((N.factorial : ℝ) * h ^ (3 * N))⁻¹ := by positivity
  have hl := (thermalWavelength_pos hM hh hβ).ne'
  simp only [hexp]
  rw [gasMeasure, integral_smul_measure, ENNReal.toReal_ofReal hc, hr,
    integral_prod_mul F (fun p : Coordinates N => ∏ i, ∏ a, exp (-(β / (2 * M)) * p i a ^ 2)),
    integral_momenta hM hh hβ, smul_eq_mul, div_pow]
  have := hh.ne'
  field_simp

/-- **The partition function of the interacting gas** is `Z = Q_N/(N! λ^{3N})`. -/
theorem interactingPartitionFunction_eq (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) :
    statePartitionFunction (gasMeasure N h Λ) (interactingEnergy M u) β
      = configIntegral (volume.restrict Λ) (boltzmannFactor β u) N
        / (N.factorial * thermalWavelength M h β ^ (3 * N)) := by
  simp only [statePartitionFunction, exp_interactingEnergy]
  exact integral_gasMeasure_positions hM hh hβ _

/-- **The mean of a function of the positions** in the canonical state of the interacting gas is
its mean with the weight of the configurations. -/
theorem expectation_positions (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (F : Coordinates N → ℝ) :
    expectation (gasMeasure N h Λ)
        (gibbsDensity (gasMeasure N h Λ) (interactingEnergy M u) β) (fun x => F x.1)
      = canonicalMean (volume.restrict Λ) (boltzmannFactor β u) N F := by
  have hl := (thermalWavelength_pos hM hh hβ).ne'
  have hN : ((N.factorial : ℝ) * thermalWavelength M h β ^ (3 * N)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 N.factorial_ne_zero) (pow_ne_zero _ hl)
  have h1 : ∀ x : Coordinates N × Coordinates N,
      gibbsDensity (gasMeasure N h Λ) (interactingEnergy M u) β x * F x.1
        = F x.1 * boltzmannWeight (boltzmannFactor β u) x.1 * exp (-β * gasEnergy M x)
          / statePartitionFunction (gasMeasure N h Λ) (interactingEnergy M u) β := fun x => by
    rw [gibbsDensity, exp_interactingEnergy]; ring
  rw [expectation]
  simp only [h1]
  rw [integral_div, integral_gasMeasure_positions hM hh hβ
      (fun q => F q * boltzmannWeight (boltzmannFactor β u) q),
    interactingPartitionFunction_eq hM hh hβ, canonicalMean, div_div_div_cancel_right₀ hN]

private theorem abs_mul_exp_neg_le {U c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (hU : -c ≤ U) :
    |exp (-β * U) * U| ≤ β⁻¹ + exp (β * c) * c := by
  rw [abs_mul, abs_of_pos (exp_pos _)]
  have h2 : 0 ≤ exp (β * c) * c := mul_nonneg (exp_pos _).le hc
  rcases le_total 0 U with h0 | h0
  · have h1 : exp (-β * U) * (β * U) ≤ 1 := by
      have := add_one_le_exp (β * U)
      rw [neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
      linarith
    have : exp (-β * U) * |U| ≤ β⁻¹ := by
      rw [abs_of_nonneg h0, ← one_div, le_div_iff₀ hβ]
      linarith
    linarith
  · have : exp (-β * U) * |U| ≤ exp (β * c) * c := by
      refine mul_le_mul (exp_le_exp.2 ?_) (abs_le.2 ⟨hU, h0.trans hc⟩) (abs_nonneg _)
        (exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left hU hβ.le]
    have := inv_nonneg.2 hβ.le
    linarith

/-- The interacting gas with a potential bounded below has a canonical state at every `β > 0`. -/
theorem isGibbsIntegrable_interacting (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hV : volume Λ ≠ 0) (hΛ : volume Λ ≠ ⊤) (hu : Measurable u) (hB : ∀ t, -B ≤ u t) :
    IsGibbsIntegrable (gasMeasure N h Λ) (interactingEnergy M u) β := by
  have h0 := isGibbsIntegrable_classicalGas (N := N) hM hh hβ hV hΛ
  set B' := max B 0 with hB'
  set c : ℝ := ∑ i : Fin N, ∑ _j ∈ Ioi i, B' with hc
  have hc0 : 0 ≤ c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_right _ _
  have hU : ∀ q : Coordinates N, -c ≤ pairEnergy u q := by
    intro q
    simp only [hc, pairEnergy, ← sum_neg_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      (neg_le_neg (le_max_left _ _)).trans (hB _)
  have hUm : Measurable fun x : Coordinates N × Coordinates N => pairEnergy u x.1 := by
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hu.comp ?_
    exact ((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply j).comp measurable_fst)
  have hw : ∀ x : Coordinates N × Coordinates N,
      |boltzmannWeight (boltzmannFactor β u) x.1| ≤ exp (β * c) := fun x => by
    rw [boltzmannWeight_boltzmannFactor, abs_of_pos (exp_pos _), exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (hU x.1) hβ.le]
  have hwm : Measurable fun x : Coordinates N × Coordinates N =>
      boltzmannWeight (boltzmannFactor β u) x.1 := by
    simp only [boltzmannWeight_boltzmannFactor]
    exact (hUm.const_mul _).exp
  have hmain : Integrable (fun x => exp (-β * interactingEnergy M u x)) (gasMeasure N h Λ) := by
    simp only [exp_interactingEnergy]
    exact h0.integrable_weight.bdd_mul hwm.aestronglyMeasurable (ae_of_all _ hw)
  refine ⟨hmain, ?_⟩
  have h1 : Integrable (fun x => boltzmannWeight (boltzmannFactor β u) x.1
      * (exp (-β * gasEnergy M x) * gasEnergy M x)) (gasMeasure N h Λ) :=
    h0.integrable_energy.bdd_mul hwm.aestronglyMeasurable (ae_of_all _ hw)
  have h2 : Integrable (fun x => exp (-β * pairEnergy u x.1) * pairEnergy u x.1
      * exp (-β * gasEnergy M x)) (gasMeasure N h Λ) :=
    h0.integrable_weight.bdd_mul (((hUm.const_mul _).exp.mul hUm).aestronglyMeasurable)
      (ae_of_all _ fun x => abs_mul_exp_neg_le hβ hc0 (hU x.1))
  refine (h1.add h2).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, exp_interactingEnergy, boltzmannWeight_boltzmannFactor]
  rw [interactingEnergy]
  ring

/-- **The canonical density of the interacting gas is an equilibrium state**: it has the largest
entropy among all states with the same mean energy. -/
theorem isEquilibrium_interacting (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hV : volume Λ ≠ 0)
    (hΛ : volume Λ ≠ ⊤) (hu : Measurable u) (hB : ∀ t, -B ≤ u t) :
    IsEquilibrium (gasMeasure N h Λ) (interactingEnergy M u)
      (expectation (gasMeasure N h Λ)
        (gibbsDensity (gasMeasure N h Λ) (interactingEnergy M u) β) (interactingEnergy M u))
      (gibbsDensity (gasMeasure N h Λ) (interactingEnergy M u) β) := by
  have := neZero_gasMeasure (N := N) hh hV
  exact isEquilibrium_gibbsDensity (isGibbsIntegrable_interacting hM hh hβ hV hΛ hu hB)

end PhysicsMath.StatisticalMechanics.Fluids
