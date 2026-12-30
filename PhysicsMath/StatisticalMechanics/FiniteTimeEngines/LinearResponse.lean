module

public import PhysicsMath.StatisticalMechanics.QuantumTransport.Thermoelectric.Seebeck

/-!
# The efficiency of an engine in linear response

An engine near equilibrium is described by two forces, the voltage `v` and the relative difference
of temperature `d = ΔT/T`, which is Carnot's efficiency to first order, and by the currents

`I = a v + b d`, `J = b v + c d`

with a symmetric positive definite matrix, `a > 0`, `b² < a c` (Onsager). It delivers the power
`P = -v I` and takes the heat `J`. Everything about its efficiency depends only on the **figure of
merit** `z = b²/(a c - b²)`:

* the greatest efficiency is `d (√(1+z) - 1)/(√(1+z) + 1)`;
* the efficiency at the greatest power is `(d/2) z/(z + 2)` (Van den Broeck);
* for `z → ∞` they tend to `d` and `d/2`.

For the thermoelectric coefficients of `Conductor`, `z = T S² L 0/K`.

## Physical assumptions
Linear response with Onsager's symmetry; the matrix is an input that describes the engine. For a
conductor it is derived in `QuantumTransport.Thermoelectric.Coefficients`.

Not covered: the next order in the forces, broken time-reversal symmetry (a matrix that is not
symmetric).

## Main definitions
- `linearPower`, `linearHeat`, `figureOfMerit`

## Main results
- `isGreatest_linear_efficiency`
- `linearPower_le`, `linear_efficiency_at_greatest_power`
- `tendsto_greatest_efficiency`, `tendsto_efficiency_at_greatest_power`
- `figureOfMerit_transportCoefficient`

## References
- L. Onsager, *Reciprocal Relations in Irreversible Processes. I.*, Phys. Rev. **37**, 405 (1931)
- C. Van den Broeck, *Thermodynamic Efficiency at Maximum Power*, Phys. Rev. Lett. **95**, 190602
  (2005)
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.FiniteTimeEngines

open QuantumTransport

/-- The **power** `P = -v I` with the current `I = a v + b d`. -/
def linearPower (a b d v : ℝ) : ℝ := -v * (a * v + b * d)

/-- The **heat** `J = b v + c d` that the engine takes per time from the hot side. -/
def linearHeat (b c d v : ℝ) : ℝ := b * v + c * d

/-- The **figure of merit** `z = b²/(a c - b²)`. -/
noncomputable def figureOfMerit (a b c : ℝ) : ℝ := b ^ 2 / (a * c - b ^ 2)

variable {a b c d : ℝ}

/-- **The greatest efficiency** of an engine in linear response is
`d (√(1+z) - 1)/(√(1+z) + 1)`, and it is smaller than Carnot's `d`. -/
theorem isGreatest_linear_efficiency (ha : 0 < a) (hdet : b ^ 2 < a * c) (hb : b ≠ 0)
    (hd : 0 < d) :
    IsGreatest {η | ∃ v, 0 < linearPower a b d v ∧ 0 < linearHeat b c d v
        ∧ η = linearPower a b d v / linearHeat b c d v}
      (d * ((√(1 + figureOfMerit a b c) - 1) / (√(1 + figureOfMerit a b c) + 1))) ∧
    d * ((√(1 + figureOfMerit a b c) - 1) / (√(1 + figureOfMerit a b c) + 1)) < d := by
  set s := √(1 + figureOfMerit a b c) with hs
  have D : 0 < a * c - b ^ 2 := sub_pos.2 hdet
  have z0 : 0 < figureOfMerit a b c := div_pos (by positivity) D
  have s1 : 1 < s := by
    rw [hs, lt_sqrt zero_le_one, one_pow]
    linarith
  have s2 : s ^ 2 * (a * c - b ^ 2) = a * c := by
    rw [hs, sq_sqrt (by linarith), figureOfMerit, add_mul, one_mul, div_mul_cancel₀ _ D.ne']
    ring
  have s0 : s + 1 ≠ 0 := by linarith
  set η := d * ((s - 1) / (s + 1)) with hη
  have η0 : 0 < η := mul_pos hd (div_pos (by linarith) (by linarith))
  -- the discriminant of `η J - P`, seen as a polynomial in `v`, vanishes
  have disc : (b * (d + η)) ^ 2 = 4 * a * (η * c * d) := by
    rw [hη]
    field_simp
    linear_combination (-4 : ℝ) * s2
  have key : ∀ v, η * linearHeat b c d v - linearPower a b d v
      = a * (v + b * (d + η) / (2 * a)) ^ 2 := by
    intro v
    rw [linearHeat, linearPower]
    field_simp
    linear_combination -disc
  refine ⟨⟨?_, ?_⟩, mul_lt_of_lt_one_right hd ((div_lt_one (by linarith)).2 (by linarith))⟩
  · set v := -(b * (d + η) / (2 * a)) with hv
    have hJ : 0 < linearHeat b c d v := by
      have e : linearHeat b c d v = d * (a * c * (s + 1) - b ^ 2 * s) / (a * (s + 1)) := by
        rw [linearHeat, hv, hη]
        field_simp
        ring
      rw [e]
      refine div_pos (mul_pos hd ?_) (mul_pos ha (by linarith))
      nlinarith
    have h := key v
    rw [hv, neg_add_cancel, zero_pow two_ne_zero, mul_zero, sub_eq_zero, ← hv] at h
    exact ⟨v, h ▸ mul_pos η0 hJ, hJ, by rw [← h, mul_div_cancel_right₀ _ hJ.ne']⟩
  · rintro _ ⟨v, -, hJ, rfl⟩
    rw [div_le_iff₀ hJ, ← sub_nonneg, key]
    positivity

/-- The greatest power is `b² d²/(4a)`, and it is reached only at `v = -b d/(2a)`. -/
theorem linearPower_le (ha : 0 < a) (b d v : ℝ) :
    linearPower a b d v ≤ linearPower a b d (-(b * d) / (2 * a)) ∧
      (linearPower a b d v = linearPower a b d (-(b * d) / (2 * a))
        ↔ v = -(b * d) / (2 * a)) := by
  have e : linearPower a b d (-(b * d) / (2 * a)) - linearPower a b d v
      = a * (v - -(b * d) / (2 * a)) ^ 2 := by
    rw [linearPower, linearPower]
    field_simp
    ring
  refine ⟨sub_nonneg.1 (e ▸ by positivity), fun h => ?_, fun h => by rw [h]⟩
  rw [h, sub_self] at e
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
    ((mul_eq_zero.1 e.symm).resolve_left ha.ne'))

/-- **The efficiency at the greatest power** is `(d/2) z/(z + 2)`, at most half of Carnot's. -/
theorem linear_efficiency_at_greatest_power (ha : 0 < a) (hdet : b ^ 2 < a * c) (hd : 0 < d) :
    linearPower a b d (-(b * d) / (2 * a)) / linearHeat b c d (-(b * d) / (2 * a))
        = d / 2 * (figureOfMerit a b c / (figureOfMerit a b c + 2)) ∧
      d / 2 * (figureOfMerit a b c / (figureOfMerit a b c + 2)) ≤ d / 2 := by
  have D : 0 < a * c - b ^ 2 := sub_pos.2 hdet
  have z0 : 0 ≤ figureOfMerit a b c := div_nonneg (sq_nonneg b) D.le
  have D' : 0 < 2 * a * c - b ^ 2 := by nlinarith [sq_nonneg b]
  refine ⟨?_, mul_le_of_le_one_right (by positivity)
    ((div_le_one (by linarith)).2 (by linarith))⟩
  have hz : figureOfMerit a b c / (figureOfMerit a b c + 2) = b ^ 2 / (2 * a * c - b ^ 2) := by
    have e : figureOfMerit a b c + 2 = (2 * a * c - b ^ 2) / (a * c - b ^ 2) := by
      rw [figureOfMerit, div_add' _ _ _ D.ne']
      ring
    rw [e, figureOfMerit, div_div_div_cancel_right₀ D.ne']
  have hJ : linearHeat b c d (-(b * d) / (2 * a)) = d * (2 * a * c - b ^ 2) / (2 * a) := by
    rw [linearHeat]
    field_simp
    ring
  have hP : linearPower a b d (-(b * d) / (2 * a)) = b ^ 2 * d ^ 2 / (4 * a) := by
    rw [linearPower]
    field_simp
    ring
  have h1 := D'.ne'
  have h2 := hd.ne'
  rw [hz, hJ, hP]
  field_simp
  ring

/-- For a large figure of merit the greatest efficiency tends to Carnot's. -/
theorem tendsto_greatest_efficiency (d : ℝ) :
    Tendsto (fun z => d * ((√(1 + z) - 1) / (√(1 + z) + 1))) atTop (𝓝 d) := by
  have s : Tendsto (fun z : ℝ => √(1 + z) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id))
  have h := ((s.inv_tendsto_atTop.const_mul 2).const_sub 1).const_mul d
  rw [mul_zero, sub_zero, mul_one] at h
  refine h.congr' (Eventually.of_forall fun z => ?_)
  have h1 : √(1 + z) + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (sqrt_nonneg _) one_pos).ne'
  rw [Pi.inv_apply]
  field_simp
  ring

/-- For a large figure of merit the efficiency at the greatest power tends to half of
Carnot's. -/
theorem tendsto_efficiency_at_greatest_power (d : ℝ) :
    Tendsto (fun z => d / 2 * (z / (z + 2))) atTop (𝓝 (d / 2)) := by
  have s : Tendsto (fun z : ℝ => z + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h := ((s.inv_tendsto_atTop.const_mul 2).const_sub 1).const_mul (d / 2)
  rw [mul_zero, sub_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have h1 : z + 2 ≠ 0 := by linarith
  rw [Pi.inv_apply]
  field_simp
  ring

/-- **The figure of merit of a thermoelectric conductor** is `z = T S² G/K` with the conductance
`G = L 0`. -/
theorem figureOfMerit_transportCoefficient (𝒯 : ℝ → ℝ) (μ : ℝ) {T : ℝ} (hT : T ≠ 0)
    (h : transportCoefficient 𝒯 μ T 0 ≠ 0) :
    figureOfMerit (transportCoefficient 𝒯 μ T 0) (transportCoefficient 𝒯 μ T 1)
        (transportCoefficient 𝒯 μ T 2)
      = T * seebeckCoefficient 𝒯 μ T ^ 2 * transportCoefficient 𝒯 μ T 0
        / openHeatConductance 𝒯 μ T := by
  rw [figureOfMerit, seebeckCoefficient, openHeatConductance]
  set a := transportCoefficient 𝒯 μ T 0
  set b := transportCoefficient 𝒯 μ T 1
  set c := transportCoefficient 𝒯 μ T 2
  have e : (c - b ^ 2 / a) / T = (a * c - b ^ 2) / (a * T) := by
    field_simp
  have f : T * (b / (T * a)) ^ 2 * a = b ^ 2 / (a * T) := by
    field_simp
  rw [e, f, div_div_div_cancel_right₀ (mul_ne_zero h hT)]

end PhysicsMath.StatisticalMechanics.FiniteTimeEngines
