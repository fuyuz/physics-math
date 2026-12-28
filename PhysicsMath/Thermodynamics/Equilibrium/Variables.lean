module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Constructions
public import PhysicsMath.Thermodynamics.Equilibrium.Exchange

/-!
# Temperature, pressure and chemical potential

The variables are `X 0 = U`, `X 1 = V`, `X 2 = N`. The intensive quantities are defined by
`1/T = ∂S/∂U`, `p/T = ∂S/∂V` and `-μ/T = ∂S/∂N`. Units are such that `k_B = 1`.

## Main results
- `thermalEquilibrium_iff`: exchange of energy is in equilibrium exactly if the temperatures agree
- `mechanicalEquilibrium_iff`: energy and volume, exactly if `T` and `p` agree
- `diffusiveEquilibrium_iff`: energy and matter, exactly if `T` and `μ` agree
- `zeroth_law`: thermal equilibrium is transitive
- `temperature_lt_of_entropy_lt`: heat flows from hot to cold

## References
- H. B. Callen, *Thermodynamics*, 2nd ed., Ch. 2
-/

@[expose] public section

open Set

namespace PhysicsMath.Thermodynamics.Equilibrium

/-- The vector of extensive quantities `(U, V, N)`. -/
abbrev State := Fin 3 → ℝ

/-- The states with positive energy, volume and amount of matter. -/
def positiveStates : Set State :=
  {X | ∀ i, 0 < X i}

/-- The positive states form a state cone. -/
theorem isStateCone_positiveStates : IsStateCone positiveStates where
  isOpen := by
    have : positiveStates = univ.pi fun _ : Fin 3 => Ioi (0 : ℝ) := by
      ext X; simp [positiveStates]
    rw [this]
    exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi
  add_mem _ hX _ hY i := add_pos (hX i) (hY i)
  smul_mem _ ht _ hX i := mul_pos ht (hX i)

/-- The inverse temperature `1/T = ∂S/∂U`. -/
noncomputable def invTemperature (S : State → ℝ) (X : State) : ℝ :=
  fderiv ℝ S X (Pi.single 0 1)

/-- The temperature `T`, the inverse of `∂S/∂U`. -/
noncomputable def temperature (S : State → ℝ) (X : State) : ℝ :=
  (invTemperature S X)⁻¹

/-- The pressure `p = T ∂S/∂V`. -/
noncomputable def pressure (S : State → ℝ) (X : State) : ℝ :=
  temperature S X * fderiv ℝ S X (Pi.single 1 1)

/-- The chemical potential `μ = -T ∂S/∂N`. -/
noncomputable def chemicalPotential (S : State → ℝ) (X : State) : ℝ :=
  -(temperature S X * fderiv ℝ S X (Pi.single 2 1))

/-- The subspace of exchanges of energy alone. -/
def energyExchange : Submodule ℝ State :=
  Submodule.span ℝ {Pi.single 0 1}

/-- The subspace of exchanges of energy and volume. -/
def energyVolumeExchange : Submodule ℝ State :=
  Submodule.span ℝ {Pi.single 0 1, Pi.single 1 1}

/-- The subspace of exchanges of energy and matter. -/
def energyMatterExchange : Submodule ℝ State :=
  Submodule.span ℝ {Pi.single 0 1, Pi.single 2 1}

variable {D D₁ D₂ D₃ : Set State} {S S₁ S₂ S₃ : State → ℝ} {X Y Z : State}

/-- A nonzero inverse temperature implies that the entropy is differentiable. -/
theorem differentiableAt_of_invTemperature_ne_zero (h : invTemperature S X ≠ 0) :
    DifferentiableAt ℝ S X := by
  by_contra hn
  exact h (by rw [invTemperature, fderiv_zero_of_not_differentiableAt hn, _root_.zero_apply])

/-- Positive temperature implies that the entropy is differentiable. -/
theorem HasPositiveTemperature.differentiableAt (h : HasPositiveTemperature D S) (hX : X ∈ D) :
    DifferentiableAt ℝ S X :=
  differentiableAt_of_invTemperature_ne_zero (h X hX).ne'

/-- With positive temperature, `T > 0`. -/
theorem HasPositiveTemperature.temperature_pos (h : HasPositiveTemperature D S) (hX : X ∈ D) :
    0 < temperature S X :=
  inv_pos.mpr (h X hX)

private theorem forall_mem_span_iff (s : Set State) (f g : State →L[ℝ] ℝ) :
    (∀ d ∈ Submodule.span ℝ s, f d = g d) ↔ ∀ d ∈ s, f d = g d :=
  ⟨fun h d hd => h d (Submodule.subset_span hd),
    fun h _ hd => LinearMap.eqOn_span (f := f.toLinearMap) (g := g.toLinearMap) h hd⟩

/-- **Thermal equilibrium**: two systems that exchange energy are in equilibrium if and only if
their temperatures are equal. -/
theorem thermalEquilibrium_iff (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (h₁ : ConcaveOn ℝ D₁ S₁)
    (h₂ : ConcaveOn ℝ D₂ S₂) (hX : X ∈ D₁) (hY : Y ∈ D₂) (hd₁ : DifferentiableAt ℝ S₁ X)
    (hd₂ : DifferentiableAt ℝ S₂ Y) :
    IsExchangeEquilibrium D₁ D₂ S₁ S₂ energyExchange X Y
      ↔ temperature S₁ X = temperature S₂ Y := by
  rw [isExchangeEquilibrium_iff hD₁ hD₂ h₁ h₂ hX hY hd₁ hd₂, energyExchange,
    forall_mem_span_iff]
  simp [temperature, invTemperature]

/-- **Mechanical equilibrium**: two systems that exchange energy and volume are in equilibrium if
and only if their temperatures and pressures are equal. -/
theorem mechanicalEquilibrium_iff (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (h₁ : ConcaveOn ℝ D₁ S₁)
    (h₂ : ConcaveOn ℝ D₂ S₂) (hX : X ∈ D₁) (hY : Y ∈ D₂) (hT₁ : invTemperature S₁ X ≠ 0)
    (hT₂ : invTemperature S₂ Y ≠ 0) :
    IsExchangeEquilibrium D₁ D₂ S₁ S₂ energyVolumeExchange X Y
      ↔ temperature S₁ X = temperature S₂ Y ∧ pressure S₁ X = pressure S₂ Y := by
  rw [isExchangeEquilibrium_iff hD₁ hD₂ h₁ h₂ hX hY
    (differentiableAt_of_invTemperature_ne_zero hT₁)
    (differentiableAt_of_invTemperature_ne_zero hT₂), energyVolumeExchange, forall_mem_span_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  simp only [pressure, temperature, invTemperature, inv_inj]
  refine and_congr_right fun h => ?_
  unfold invTemperature at hT₁
  rw [← h, mul_right_inj' (inv_ne_zero hT₁)]

/-- **Diffusive equilibrium**: two systems that exchange energy and matter are in equilibrium if and
only if their temperatures and chemical potentials are equal. -/
theorem diffusiveEquilibrium_iff (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (h₁ : ConcaveOn ℝ D₁ S₁)
    (h₂ : ConcaveOn ℝ D₂ S₂) (hX : X ∈ D₁) (hY : Y ∈ D₂) (hT₁ : invTemperature S₁ X ≠ 0)
    (hT₂ : invTemperature S₂ Y ≠ 0) :
    IsExchangeEquilibrium D₁ D₂ S₁ S₂ energyMatterExchange X Y
      ↔ temperature S₁ X = temperature S₂ Y
        ∧ chemicalPotential S₁ X = chemicalPotential S₂ Y := by
  rw [isExchangeEquilibrium_iff hD₁ hD₂ h₁ h₂ hX hY
    (differentiableAt_of_invTemperature_ne_zero hT₁)
    (differentiableAt_of_invTemperature_ne_zero hT₂), energyMatterExchange, forall_mem_span_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  simp only [chemicalPotential, temperature, invTemperature, inv_inj, neg_inj]
  refine and_congr_right fun h => ?_
  unfold invTemperature at hT₁
  rw [← h, mul_right_inj' (inv_ne_zero hT₁)]

/-- **Zeroth law**: if a system is in thermal equilibrium with a second one, and the second with a
third one, then the first is in thermal equilibrium with the third. -/
theorem zeroth_law (h₁₂ : IsExchangeEquilibrium D₁ D₂ S₁ S₂ energyExchange X Y)
    (h₂₃ : IsExchangeEquilibrium D₂ D₃ S₂ S₃ energyExchange Y Z) (hD₂ : IsOpen D₂)
    (hc₁ : ConcaveOn ℝ D₁ S₁) (hc₃ : ConcaveOn ℝ D₃ S₃) (hd₂ : DifferentiableAt ℝ S₂ Y) :
    IsExchangeEquilibrium D₁ D₃ S₁ S₃ energyExchange X Z :=
  h₁₂.trans h₂₃ hD₂ hc₁ hc₃ hd₂

/-- **Heat flows from hot to cold**: if moving the energy `q > 0` from the first system to the
second raises the total entropy, then before the exchange the first system was hotter. Only the
first temperature has to be assumed positive; that of the second is then positive too. -/
theorem temperature_lt_of_entropy_lt (h₁ : ConcaveOn ℝ D₁ S₁) (h₂ : ConcaveOn ℝ D₂ S₂)
    (hT₁ : 0 < invTemperature S₁ X) (hd₂ : DifferentiableAt ℝ S₂ Y) (hX : X ∈ D₁)
    (hY : Y ∈ D₂) {q : ℝ} (hq : 0 < q) (hX' : X - q • Pi.single 0 1 ∈ D₁)
    (hY' : Y + q • Pi.single 0 1 ∈ D₂)
    (h : S₁ X + S₂ Y < S₁ (X - q • Pi.single 0 1) + S₂ (Y + q • Pi.single 0 1)) :
    temperature S₂ Y < temperature S₁ X := by
  have a := h₁.le_add_fderiv hX hX' (differentiableAt_of_invTemperature_ne_zero hT₁.ne')
  have b := h₂.le_add_fderiv hY hY' hd₂
  rw [sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul] at a
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at b
  have hlt : q * invTemperature S₁ X < q * invTemperature S₂ Y := by
    unfold invTemperature; linarith
  exact inv_strictAnti₀ hT₁ (lt_of_mul_lt_mul_left hlt hq.le)

end PhysicsMath.Thermodynamics.Equilibrium
