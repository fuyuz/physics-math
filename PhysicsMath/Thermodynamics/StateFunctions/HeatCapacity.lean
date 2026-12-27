module

public import PhysicsMath.Thermodynamics.StateFunctions.EnergyEquation

/-!
# Heat capacities

The heat capacity at constant `h` is `C_h = T (∂S/∂T)_h`: the heat `T dS` taken up per change of
temperature, along the states on which `h` is constant. The statements with `derivAtConst` hold in
any coordinates.

## Physical assumptions
- The fundamental relation (`IsFundamentalRelation`).

## Main results
- `heatCapacity_along`: `C_h` is `T dS/dT` along a curve on which `h` is constant
- `heatCapacity_sub`: `C_p - C_V = -T (∂p/∂T)_V² / (∂p/∂V)_T`
- `heatCapacity_sub_eq_expansion`: `C_p - C_V = T V α² / κ_T`
- `heatCapacity_volume_le_pressure`: `C_V ≤ C_p` where `(∂p/∂V)_T < 0` and `T > 0`
- `heatCapacity_ratio`: `C_p / C_V = κ_T / κ_S`
- `heatCapacity_of_coords_TV`, `heatCapacity_sub_of_coords_TV`: the same in coordinates `(T, V)`

## References
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., §3.9, §7.3
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Thermodynamics.StateFunctions

variable {Ω : Set (ℝ × ℝ)} {T p V S U h : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

/-- The heat capacity `C_h = T (∂S/∂T)_h` at constant `h`: `C_V` for `h = V`, `C_p` for
`h = p`. -/
noncomputable def heatCapacity (T S h : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  T x * derivAtConst S T h x

/-- The coefficient of thermal expansion `α = (∂V/∂T)_p / V`. -/
noncomputable def thermalExpansion (T p V : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  derivAtConst V T p x / V x

/-- The compressibility `κ_h = -(∂V/∂p)_h / V` at constant `h`: the isothermal one `κ_T` for
`h = T`, the adiabatic one `κ_S` for `h = S`. -/
noncomputable def compressibility (p V h : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  -derivAtConst V p h x / V x

namespace IsFundamentalRelation

/-- `C_h` is the heat per temperature along a curve `γ` of states on which `h` is constant:
`T dS/dt = C_h dT/dt`. -/
theorem heatCapacity_along (hF : IsFundamentalRelation Ω T p V S U) {γ : ℝ → ℝ × ℝ}
    {γ' : ℝ × ℝ} {t s' τ' : ℝ} (hγ : HasDerivAt γ γ' t) (hx : γ t ∈ Ω)
    (hh : DifferentiableAt ℝ h (γ t)) (hconst : ∀ᶠ τ in 𝓝 t, h (γ τ) = h (γ t))
    (hJ : jacobian T h (γ t) ≠ 0) (hs : HasDerivAt (fun τ => S (γ τ)) s' t)
    (hτ : HasDerivAt (fun τ => T (γ τ)) τ' t) :
    T (γ t) * s' = heatCapacity T S h (γ t) * τ' := by
  have h1 := hs.unique (hasDerivAt_comp_of_const (g := T) hγ
    (hF.differentiableAt_entropy hx) hh hconst hJ)
  have h2 := hτ.unique ((hF.differentiableAt_temperature hx).hasFDerivAt.comp_hasDerivAt t hγ)
  rw [h1, ← h2, heatCapacity, mul_assoc]

/-- `C_p - C_V = -T (∂p/∂T)_V² / (∂p/∂V)_T`, where `(T, V)` and `(T, p)` are independent. -/
theorem heatCapacity_sub (hF : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω)
    (hTV : jacobian T V x ≠ 0) (hTp : jacobian T p x ≠ 0) :
    heatCapacity T S p x - heatCapacity T S V x
      = -T x * derivAtConst p T V x ^ 2 / derivAtConst p V T x := by
  have plucker : jacobian S p x * jacobian T V x - jacobian S V x * jacobian T p x
      = jacobian S T x * jacobian p V x := by simp only [jacobian]; ring
  rw [jacobian_swap T S, hF.jacobian_temperature_entropy hx] at plucker
  have h1 : jacobian S p x
      = (jacobian S V x * jacobian T p x - jacobian p V x ^ 2) / jacobian T V x := by
    rw [eq_div_iff hTV]; linear_combination plucker
  simp only [heatCapacity, derivAtConst]
  rw [jacobian_swap T p, jacobian_swap T V, neg_div_neg_eq, h1]
  field_simp
  ring

/-- `C_p - C_V = T V α² / κ_T`. -/
theorem heatCapacity_sub_eq_expansion (hF : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω)
    (hTV : jacobian T V x ≠ 0) (hTp : jacobian T p x ≠ 0) (hV : V x ≠ 0) :
    heatCapacity T S p x - heatCapacity T S V x
      = T x * V x * thermalExpansion T p V x ^ 2 / compressibility p V T x := by
  rw [hF.heatCapacity_sub hx hTV hTp]
  simp only [thermalExpansion, compressibility, derivAtConst]
  rw [jacobian_swap p V, jacobian_swap T V, jacobian_swap T p, neg_div_neg_eq]
  rcases eq_or_ne (jacobian p V x) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- Mechanical stability `(∂p/∂V)_T < 0` and `T > 0` give `C_V ≤ C_p`. -/
theorem heatCapacity_volume_le_pressure (hF : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω)
    (hT : 0 < T x) (hstab : derivAtConst p V T x < 0) :
    heatCapacity T S V x ≤ heatCapacity T S p x := by
  have h0 := hstab.ne
  rw [derivAtConst, div_ne_zero_iff, jacobian_swap T p, jacobian_swap T V, neg_ne_zero,
    neg_ne_zero] at h0
  rw [← sub_nonneg, hF.heatCapacity_sub hx h0.2 h0.1]
  exact div_nonneg_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hT.le) (sq_nonneg _)) hstab.le

end IsFundamentalRelation

/-- `C_p / C_V = κ_T / κ_S`. This is an identity of Jacobians and needs no physical law. -/
theorem heatCapacity_ratio (hT : T x ≠ 0) (hV : V x ≠ 0) :
    heatCapacity T S p x / heatCapacity T S V x
      = compressibility p V T x / compressibility p V S x := by
  simp only [heatCapacity, compressibility, derivAtConst]
  rw [jacobian_swap T V, jacobian_swap T p, jacobian_swap S V, jacobian_swap S p]
  simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg]
  field_simp

namespace IsFundamentalRelation

/-- In coordinates `(T, V)`: `C_V = T ∂S/∂T = ∂U/∂T`. -/
theorem heatCapacity_of_coords_TV (hF : IsFundamentalRelation Ω T p V S U)
    (hT : Set.EqOn T Prod.fst Ω) (hV : Set.EqOn V Prod.snd Ω) (hx : x ∈ Ω) :
    heatCapacity T S V x = x.1 * partialFst S x ∧ heatCapacity T S V x = partialFst U x := by
  have h1 : heatCapacity T S V x = x.1 * partialFst S x := by
    rw [heatCapacity, derivAtConst_fst hF.isOpen hT hV hx, hT hx]
  exact ⟨h1, h1.trans (hF.partialFst_energy_of_coords_TV hT hV hx).symm⟩

/-- In coordinates `(T, V)`, where `∂p/∂V ≠ 0`: `C_p - C_V = -T (∂p/∂T)² / (∂p/∂V)`. -/
theorem heatCapacity_sub_of_coords_TV (hF : IsFundamentalRelation Ω T p V S U)
    (hT : Set.EqOn T Prod.fst Ω) (hV : Set.EqOn V Prod.snd Ω) (hx : x ∈ Ω)
    (hp : partialSnd p x ≠ 0) :
    heatCapacity T S p x - heatCapacity T S V x
      = -x.1 * partialFst p x ^ 2 / partialSnd p x := by
  have hT' := partial_of_eqOn_fst hF.isOpen hT hx
  have hV' := partial_of_eqOn_snd hF.isOpen hV hx
  have hTV : jacobian T V x = 1 := by simp [jacobian, hT', hV']
  have hTp : jacobian T p x = partialSnd p x := by simp [jacobian, hT']
  rw [hF.heatCapacity_sub hx (by simp [hTV]) (by rwa [hTp]),
    derivAtConst_fst hF.isOpen hT hV hx, derivAtConst_snd hF.isOpen hV hT hx, hT hx]

end IsFundamentalRelation

end PhysicsMath.Thermodynamics.StateFunctions
