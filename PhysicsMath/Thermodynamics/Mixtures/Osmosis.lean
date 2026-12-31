module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Osmotic pressure

A membrane that only lets the solvent through separates a solution from the pure solvent. They are
in equilibrium if the solution is under the excess pressure `Π` with `Π v = -T ln x`, where `v` is
the volume per particle of the solvent and `x` its mole fraction. For a dilute solution this is
van 't Hoff's law `Π = T n₂ / V`, the pressure of an ideal gas of the dissolved particles.

Compare `SoftMatter/IonTransport/Donnan.lean`, where the pressure of the ions is an input.

## Physical assumptions
- **Ideal solution**: the chemical potential of the solvent is that of the pure solvent at the same
  pressure plus `T ln x`. An input and an approximation.
- **Incompressible solvent** (approximation): the chemical potential of the pure solvent at the
  pressure `q` is `μ₀ + v q`.
- The least work of an isothermal process is the change of the free energy, and the free energy of
  mixing is `T (n₁ ln x₁ + n₂ ln x₂)`.

## Main results
- `equilibrium_iff_osmoticPressure`: `Π v = -T ln x`
- `le_osmoticPressure_mul`: `T (1 - x) ≤ Π v`
- `tendsto_osmoticPressure_div`: **van 't Hoff's law**
- `hasDerivAt_mixingFreeEnergy_pressed`: the least work to press out solvent is `Π` per volume

## Not covered
Solutions that are not ideal and the motion of the solvent through the membrane.

## References
- J. H. van 't Hoff, *Die Rolle des osmotischen Druckes in der Analogie zwischen Lösungen und
  Gasen*, Z. Phys. Chem. **1U**, 481 (1887)
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.Thermodynamics.Mixtures

/-- The osmotic pressure `-T ln x / v` of a solution with the mole fraction `x` of a solvent with
the volume `v` per particle. -/
noncomputable def osmoticPressure (T v x : ℝ) : ℝ := -(T * log x) / v

variable {T v x : ℝ}

/-- **The equilibrium across the membrane**: the solvent has the same chemical potential on both
sides exactly if the excess pressure `P` of the solution is the osmotic pressure. -/
theorem equilibrium_iff_osmoticPressure {μ : ℝ → ℝ} {μ₀ p P : ℝ} (hμ : ∀ q, μ q = μ₀ + v * q)
    (hv : v ≠ 0) : μ (p + P) + T * log x = μ p ↔ P = osmoticPressure T v x := by
  rw [osmoticPressure, eq_div_iff hv, hμ, hμ]
  constructor <;> intro h <;> linear_combination h

/-- `Π v ≥ T (1 - x)`. -/
theorem le_osmoticPressure_mul (hT : 0 ≤ T) (hv : v ≠ 0) (hx : 0 < x) :
    T * (1 - x) ≤ osmoticPressure T v x * v := by
  rw [osmoticPressure, div_mul_cancel₀ _ hv]
  have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx) hT
  linarith

/-- **Van 't Hoff's law** `Π = T n₂ / V` in the limit of small concentration: with `n₁` molecules
of solvent, of the volume `V = n₁ v`, and `n₂ → 0` dissolved particles, the ratio of the osmotic
pressure to `T n₂ / V` tends to `1`. -/
theorem tendsto_osmoticPressure_div {n₁ : ℝ} (hT : T ≠ 0) (hv : v ≠ 0) (hn : n₁ ≠ 0) :
    Tendsto (fun n₂ => osmoticPressure T v (n₁ / (n₁ + n₂)) / (T * n₂ / (n₁ * v)))
      (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt (fun n₂ => -log (n₁ / (n₁ + n₂))) n₁⁻¹ 0 := by
    have h1 : HasDerivAt (fun n₂ : ℝ => log (n₁ + n₂) - log n₁) n₁⁻¹ 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_add n₁).log (by simpa using hn)).sub_const _
        ).congr_deriv (by rw [add_zero, one_div])
    refine h1.congr_of_eventuallyEq ?_
    have hne : ∀ᶠ n₂ in 𝓝 (0 : ℝ), n₁ + n₂ ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by simpa using hn)
    filter_upwards [hne] with n₂ h2
    rw [log_div hn h2, neg_sub]
  have h2 := h.tendsto_slope_zero.const_mul n₁
  rw [mul_inv_cancel₀ hn] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with n₂ (h0 : n₂ ≠ 0)
  simp only [zero_add, add_zero, div_self hn, log_one, neg_zero, sub_zero, smul_eq_mul,
    osmoticPressure]
  field_simp

/-- The free energy of mixing `T (n₁ ln x₁ + n₂ ln x₂)` of `n₁` molecules of solvent and `n₂`
dissolved particles. -/
noncomputable def mixingFreeEnergy (T n₁ n₂ : ℝ) : ℝ :=
  T * (n₁ * log (n₁ / (n₁ + n₂)) + n₂ * log (n₂ / (n₁ + n₂)))

/-- `∂F/∂n₁ = T ln x₁`. -/
theorem hasDerivAt_mixingFreeEnergy {n₁ n₂ : ℝ} (h1 : 0 < n₁) (h2 : 0 < n₂) :
    HasDerivAt (fun n => mixingFreeEnergy T n n₂) (T * log (n₁ / (n₁ + n₂))) n₁ := by
  have h0 : 0 < n₁ + n₂ := add_pos h1 h2
  have hs : HasDerivAt (fun n => (n + n₂) * log (n + n₂)) (log (n₁ + n₂) + 1) n₁ :=
    (hasDerivAt_mul_log h0.ne').comp_add_const n₁ n₂
  have h := (((hasDerivAt_mul_log h1.ne').add_const (n₂ * log n₂)).sub hs).const_mul T
  have heq : (fun n => mixingFreeEnergy T n n₂)
      =ᶠ[𝓝 n₁] fun n => T * (n * log n + n₂ * log n₂ - (n + n₂) * log (n + n₂)) := by
    filter_upwards [lt_mem_nhds h1] with n hn
    have hn0 : n + n₂ ≠ 0 := (add_pos hn h2).ne'
    rw [mixingFreeEnergy, log_div hn.ne' hn0, log_div h2.ne' hn0]
    ring
  refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [log_div h1.ne' h0.ne']
  ring

/-- **The least work to press out solvent is `Π` per volume**: after the volume `V` of solvent has
left a solution that held `n` molecules of it, the free energy grows with `V` at the rate of the
osmotic pressure of the solution at that stage. -/
theorem hasDerivAt_mixingFreeEnergy_pressed {n n₂ V : ℝ} (h1 : 0 < n - V / v)
    (h2 : 0 < n₂) :
    HasDerivAt (fun W => mixingFreeEnergy T (n - W / v) n₂)
      (osmoticPressure T v ((n - V / v) / (n - V / v + n₂))) V := by
  have h : HasDerivAt (fun W => n - W / v) (-(1 / v)) V :=
    ((hasDerivAt_id' V).div_const v).const_sub n
  refine ((hasDerivAt_mixingFreeEnergy h1 h2).comp V h).congr_deriv ?_
  rw [osmoticPressure]
  ring

end PhysicsMath.Thermodynamics.Mixtures
