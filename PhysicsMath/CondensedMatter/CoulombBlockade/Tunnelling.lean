module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.FermiDifferences

/-!
# Tunnelling through a junction at a given cost of energy

An electron tunnels from a conductor, where the states are occupied with the Fermi function
`f(ε) = 1/(e^{ε/T} + 1)`, into an empty state of a second conductor, and the event costs the
energy `Δ` (for a junction next to a small island: the change of the charging energy minus the work
of the sources). With densities of states and tunnelling amplitudes that do not depend on the energy
the golden rule gives the rate `g ∫ f(ε) (1 - f(ε - Δ)) dε = g Δ/(e^{Δ/T} - 1)`. Energies and `T`
are measured in the same unit, `k_B = 1`.

## Physical assumptions
- **Tunnelling at the rate of the golden rule** between two conductors in equilibrium, with constant
  densities of states and matrix elements; `g` is the product of these constants. This is an
  approximation and an input, not derived here. In units with `e = ħ = 1` the constant `g` is the
  conductance of the junction.
- The surroundings of the junction take up no energy.

## Main definitions
- `tunnellingRate`

## Main results
- `integral_fermi_mul_one_sub_shift`: `∫ f(ε)(1 - f(ε - Δ)) dε = Δ/(e^{Δ/T} - 1)` for `Δ ≠ 0`
- `tunnellingRate_eq`, `tunnellingRate_zero`
- `tunnellingRate_neg`: detailed balance, the reverse event is faster by `e^{Δ/T}`
- `tendsto_tunnellingRate_zero_temperature`: for `T → 0` the rate is `g max(0, -Δ)`

## References
- D. V. Averin, K. K. Likharev, *Coulomb blockade of single-electron tunneling, and coherent
  oscillations in small tunnel junctions*, J. Low Temp. Phys. **62**, 345 (1986), doi
  10.1007/BF00683469
- C. W. J. Beenakker, *Theory of Coulomb-blockade oscillations in the conductance of a quantum dot*,
  Phys. Rev. B **44**, 1646 (1991), doi 10.1103/PhysRevB.44.1646
-/

@[expose] public section

open Real Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.CoulombBlockade

variable {g T Δ : ℝ}

/-- The rate of a tunnelling event that costs the energy `Δ`, by the golden rule with constant
densities of states: `g ∫ f(ε)(1 - f(ε - Δ)) dε`. -/
noncomputable def tunnellingRate (g T Δ : ℝ) : ℝ :=
  g * ∫ ε, fermi (ε / T) * (1 - fermi ((ε - Δ) / T))

private theorem fermi_mul_one_sub_fermi {a b : ℝ} (h : a ≠ b) :
    fermi a * (1 - fermi b) = (fermi b - fermi a) / (exp (a - b) - 1) := by
  have h1 : exp (a - b) - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, exp_eq_one_iff, sub_eq_zero]
    exact h
  have h2 : exp a + 1 ≠ 0 := by positivity
  have h3 : exp b + 1 ≠ 0 := by positivity
  rw [eq_div_iff h1, exp_sub, fermi, fermi]
  field_simp
  ring

/-- `∫ f(ε)(1 - f(ε - Δ)) dε = Δ/(e^{Δ/T} - 1)`. -/
theorem integral_fermi_mul_one_sub_shift (hT : 0 < T) (hΔ : Δ ≠ 0) :
    ∫ ε, fermi (ε / T) * (1 - fermi ((ε - Δ) / T)) = Δ / (exp (Δ / T) - 1) := by
  have h : ∀ ε, fermi (ε / T) * (1 - fermi ((ε - Δ) / T))
      = (fermi ((ε - Δ) / T) - fermi ((ε - 0) / T)) / (exp (Δ / T) - 1) := fun ε => by
    have hne : ε / T ≠ (ε - Δ) / T := fun h => by
      rw [div_left_inj₀ hT.ne'] at h
      exact hΔ (by linear_combination h)
    rw [fermi_mul_one_sub_fermi hne, sub_zero, ← sub_div ε, sub_sub_cancel]
  simp only [h]
  rw [integral_div, integral_fermi_sub Δ 0 hT hT, sub_zero]

/-- **The tunnelling rate** is `g Δ/(e^{Δ/T} - 1)`. -/
theorem tunnellingRate_eq (g : ℝ) (hT : 0 < T) (hΔ : Δ ≠ 0) :
    tunnellingRate g T Δ = g * (Δ / (exp (Δ / T) - 1)) := by
  rw [tunnellingRate, integral_fermi_mul_one_sub_shift hT hΔ]

/-- An event without cost has the rate `g T`. -/
theorem tunnellingRate_zero (g : ℝ) (hT : 0 < T) : tunnellingRate g T 0 = g * T := by
  have h := integral_fermi_mul_one_sub 0 hT
  simp only [sub_zero] at h
  simp only [tunnellingRate, sub_zero, h]

/-- The rate for every `Δ`, with `dslope exp 0 x = (eˣ - 1)/x`, continued by `1` to `x = 0`. -/
theorem tunnellingRate_eq_div_dslope (g Δ : ℝ) (hT : 0 < T) :
    tunnellingRate g T Δ = g * (T / dslope exp 0 (Δ / T)) := by
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · rw [tunnellingRate_zero g hT, zero_div, dslope_same, Real.deriv_exp, exp_zero, div_one]
  · rw [tunnellingRate_eq g hT hΔ, dslope_of_ne _ (div_ne_zero hΔ hT.ne'), slope_def_field,
      exp_zero, sub_zero]
    have hT' := hT.ne'
    have h1 : exp (Δ / T) - 1 ≠ 0 := by
      rw [sub_ne_zero, Ne, exp_eq_one_iff]
      exact div_ne_zero hΔ hT'
    field_simp

private theorem dslope_exp_pos (x : ℝ) : 0 < dslope exp 0 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [dslope_of_ne _ hx, slope_def_field, exp_zero, sub_zero]
  rcases hx.lt_or_gt with h | h
  · exact div_pos_of_neg_of_neg (sub_neg.2 (exp_lt_one_iff.2 h)) h
  · exact div_pos (sub_pos.2 (one_lt_exp_iff.2 h)) h

theorem tunnellingRate_pos (hg : 0 < g) (hT : 0 < T) (Δ : ℝ) : 0 < tunnellingRate g T Δ := by
  rw [tunnellingRate_eq_div_dslope g Δ hT]
  exact mul_pos hg (div_pos hT (dslope_exp_pos _))

/-- The rate depends continuously on the cost. -/
theorem continuous_tunnellingRate (g : ℝ) (hT : 0 < T) : Continuous (tunnellingRate g T) := by
  have hd : Continuous (dslope exp 0) := continuous_iff_continuousAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · exact continuousAt_dslope_same.2 differentiableAt_exp
    · exact (continuousAt_dslope_of_ne hx).2 continuous_exp.continuousAt
  have h : tunnellingRate g T = fun Δ => g * (T / dslope exp 0 (Δ / T)) :=
    funext fun Δ => tunnellingRate_eq_div_dslope g Δ hT
  rw [h]
  exact continuous_const.mul (continuous_const.div (hd.comp (continuous_id.div_const T))
    fun x => (dslope_exp_pos _).ne')

/-- **Detailed balance**: the event with the cost `-Δ` is faster by the factor `e^{Δ/T}`. -/
theorem tunnellingRate_neg (g Δ : ℝ) (hT : 0 < T) :
    tunnellingRate g T (-Δ) = exp (Δ / T) * tunnellingRate g T Δ := by
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · simp
  rw [tunnellingRate_eq g hT (neg_ne_zero.2 hΔ), tunnellingRate_eq g hT hΔ, neg_div T Δ, exp_neg]
  have h1 : exp (Δ / T) - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, exp_eq_one_iff]
    exact div_ne_zero hΔ hT.ne'
  have h2 : 1 - exp (Δ / T) ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.2 h1
  have h3 := (exp_pos (Δ / T)).ne'
  field_simp
  ring

private theorem tendsto_rate_of_pos (g : ℝ) (hΔ : 0 < Δ) :
    Tendsto (fun T => tunnellingRate g T Δ) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun T : ℝ => exp (Δ / T) - 1) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_add_const_right _ (-1) (tendsto_exp_atTop.comp ?_)
    exact Tendsto.const_mul_atTop hΔ tendsto_inv_nhdsGT_zero
  have h2 := (tendsto_const_nhds (x := g * Δ)).div_atTop h
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [tunnellingRate_eq g hT hΔ.ne', mul_div_assoc]

/-- **At zero temperature** the rate is `g max(0, -Δ)`: only events that gain energy happen. -/
theorem tendsto_tunnellingRate_zero_temperature (g Δ : ℝ) :
    Tendsto (fun T => tunnellingRate g T Δ) (𝓝[>] 0) (𝓝 (g * max 0 (-Δ))) := by
  rcases lt_trichotomy Δ 0 with hΔ | rfl | hΔ
  · have h : Tendsto (fun T => g * -Δ + tunnellingRate g T (-Δ)) (𝓝[>] 0) (𝓝 (g * -Δ + 0)) :=
      tendsto_const_nhds.add (tendsto_rate_of_pos g (neg_pos.2 hΔ))
    rw [add_zero] at h
    rw [max_eq_right (neg_nonneg.2 hΔ.le)]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    have h3 : exp (Δ / T) - 1 ≠ 0 := by
      rw [sub_ne_zero, Ne, exp_eq_one_iff]
      exact div_ne_zero hΔ.ne (ne_of_gt hT)
    rw [tunnellingRate_neg g Δ hT, tunnellingRate_eq g hT hΔ.ne]
    field_simp
    ring
  · rw [neg_zero, max_self, mul_zero]
    have h : Tendsto (fun T : ℝ => g * T) (𝓝[>] 0) (𝓝 (g * 0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul g
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    rw [tunnellingRate_zero g hT]
  · rw [max_eq_left (neg_nonpos.2 hΔ.le), mul_zero]
    exact tendsto_rate_of_pos g hΔ

end PhysicsMath.CondensedMatter.CoulombBlockade
