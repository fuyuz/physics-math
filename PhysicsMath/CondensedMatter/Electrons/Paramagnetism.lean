module

public import PhysicsMath.CondensedMatter.Electrons.ElectronGas

/-!
# Pauli paramagnetism

A magnetic field `B` splits the energies of the two spin states of an electron to `ε ∓ μ_B B`. Each
spin has half of the density of states `g`. At zero temperature the states below the chemical
potential are filled, and the magnetization is `μ_B` times the difference of the numbers of
electrons of the two spins,

`M = (μ_B/2) ∫_{μ - μ_B B}^{μ + μ_B B} g`,

so that the susceptibility is `χ = μ_B² g(ε_F)`. It does not matter for this whether the chemical
potential or the particle number is kept fixed.

## Physical assumptions
- Those of `ElectronGas.lean`.
- The Zeeman energies `∓μ_B B` of the two spin states (`g`-factor 2), an input.

## Not covered
The temperature dependence of `χ`. For the action of the field on the orbital motion see
`OrbitalMagnetism/LandauDiamagnetism.lean`, for interactions `Stoner.lean`.

## Main results
- `tendsto_magnetization_zero_temperature`: the formula above as the limit `T → 0`
- `tendsto_magnetization_div`: **`M/B → μ_B² g(ε_F)`** for every `μ(B) → ε_F`
- `exists_chemicalPotential_field`: at fixed particle number such `μ(B)` exist

## References
- W. Pauli, *Über Gasentartung und Paramagnetismus*, Z. Phys. **41**, 81 (1927)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 31
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open Real MeasureTheory Set Filter
open PhysicsMath.Mathematics
open scoped Topology

/-- The number of electrons of the spin whose energy is lowered by `s`, at temperature `T`. -/
noncomputable def spinNumber (g : ℝ → ℝ) (μ s T : ℝ) : ℝ := electronNumber g (μ + s) T / 2

/-- The magnetization at zero temperature, `(μ_B/2) (N(μ + μ_B B) - N(μ - μ_B B))`. -/
noncomputable def magnetization (g : ℝ → ℝ) (μB μ B : ℝ) : ℝ :=
  μB / 2 * (statesBelow g (μ + μB * B) - statesBelow g (μ - μB * B))

variable {g : ℝ → ℝ} {εF μB : ℝ}

/-- The magnetization at zero temperature is the limit of `μ_B (N_↑ - N_↓)`. -/
theorem tendsto_magnetization_zero_temperature (hg : IsCutoffGrowth g) (μB μ B : ℝ) :
    Tendsto (fun T => μB * (spinNumber g μ (μB * B) T - spinNumber g μ (-(μB * B)) T))
      (𝓝[>] 0) (𝓝 (magnetization g μB μ B)) := by
  have h := (((tendsto_electronNumber_zero hg (μ + μB * B)).div_const 2).sub
    ((tendsto_electronNumber_zero hg (μ + -(μB * B))).div_const 2)).const_mul μB
  have e : μB * (statesBelow g (μ + μB * B) / 2 - statesBelow g (μ + -(μB * B)) / 2)
      = magnetization g μB μ B := by
    rw [magnetization, ← sub_eq_add_neg]
    ring
  exact e ▸ h

/-- The mean of `g` over a small interval near a point of continuity. -/
private theorem tendsto_integral_div {α : Type*} {l : Filter α} (hg : IsCutoffGrowth g)
    (hc : ContinuousAt g εF) {m b : α → ℝ} (hm : Tendsto m l (𝓝 εF)) (hb : Tendsto b l (𝓝 0))
    (hb0 : ∀ᶠ a in l, b a ≠ 0) :
    Tendsto (fun a => (∫ ε in (m a - b a)..(m a + b a), g ε) / b a) l (𝓝 (2 * g εF)) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨r, hr, near⟩ := Metric.continuousAt_iff.1 hc (η / 4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hm (r / 2) (half_pos hr),
    Metric.tendsto_nhds.1 hb (r / 2) (half_pos hr), hb0] with a h1 h2 h3
  rw [dist_eq] at h1 h2
  rw [sub_zero] at h2
  have length : m a + b a - (m a - b a) = 2 * b a := by ring
  have bound : ‖∫ ε in (m a - b a)..(m a + b a), (g ε - g εF)‖
      ≤ η / 4 * |m a + b a - (m a - b a)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ε hε => ?_
    have close : |ε - m a| ≤ |b a| := by
      have h := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hε)
      have h' := abs_sub_left_of_mem_uIcc (a := m a - b a) (b := m a) (c := m a + b a)
      rcases le_total 0 (b a) with hb' | hb'
      · rw [uIoc_of_le (by linarith)] at hε
        rw [abs_of_nonneg hb', abs_le]
        constructor <;> linarith [hε.1, hε.2]
      · rw [uIoc_of_ge (by linarith)] at hε
        rw [abs_of_nonpos hb', abs_le]
        constructor <;> linarith [hε.1, hε.2]
    have inside : dist ε εF < r := by
      rw [dist_eq]
      exact (abs_sub_le ε (m a) εF).trans_lt (by linarith)
    exact (near inside).le
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, length,
    norm_eq_abs, abs_mul, abs_two] at bound
  have pos : 0 < |b a| := abs_pos.2 h3
  have e : (∫ ε in (m a - b a)..(m a + b a), g ε) / b a - 2 * g εF
      = ((∫ ε in (m a - b a)..(m a + b a), g ε) - 2 * b a * g εF) / b a := by
    field_simp
  rw [dist_eq, e, abs_div, div_lt_iff₀ pos]
  refine bound.trans_lt ?_
  have := mul_pos hη pos
  linear_combination (1 / 2 : ℝ) * this

/-- **The Pauli susceptibility**: `M/B → μ_B² g(ε_F)` as `B → 0`, at fixed chemical potential or
for any chemical potential `μ(B) → ε_F`. -/
theorem tendsto_magnetization_div (hg : IsCutoffGrowth g) (hc : ContinuousAt g εF)
    {μ : ℝ → ℝ} (hμ : Tendsto μ (𝓝[≠] 0) (𝓝 εF)) :
    Tendsto (fun B => magnetization g μB (μ B) B / B) (𝓝[≠] 0) (𝓝 (μB ^ 2 * g εF)) := by
  rcases eq_or_ne μB 0 with rfl | hμB
  · simp [magnetization]
  have hb : Tendsto (fun B => μB * B) (𝓝[≠] 0) (𝓝 0) := by
    have h : Tendsto (fun B => μB * B) (𝓝 0) (𝓝 (μB * 0)) := tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have lim := (tendsto_integral_div hg hc hμ hb
    (eventually_mem_nhdsWithin.mono fun B hB => mul_ne_zero hμB hB)).const_mul (μB ^ 2 / 2)
  have e : μB ^ 2 / 2 * (2 * g εF) = μB ^ 2 * g εF := by ring
  rw [e] at lim
  refine lim.congr' (eventually_mem_nhdsWithin.mono fun B (hB : B ≠ 0) => ?_)
  have h : statesBelow g (μ B + μB * B) - statesBelow g (μ B - μB * B)
      = ∫ ε in (μ B - μB * B)..(μ B + μB * B), g ε := hg.integral_Iic_sub _ _
  dsimp only
  rw [magnetization, h]
  field_simp

/-- **At fixed particle number** there is a chemical potential for every small field, and it tends
to `ε_F`. -/
theorem exists_chemicalPotential_field (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) (μB : ℝ) :
    ∃ μ : ℝ → ℝ, Tendsto μ (𝓝 0) (𝓝 εF) ∧ ∀ᶠ B in 𝓝 0,
      statesBelow g (μ B + μB * B) / 2 + statesBelow g (μ B - μB * B) / 2 = statesBelow g εF := by
  have cont : Continuous (statesBelow g) := hg.toIsCutoffGrowth.continuous_integral_Iic
  refine exists_tendsto_solution
    (F := fun B m => statesBelow g (m + μB * B) / 2 + statesBelow g (m - μB * B) / 2)
    (Eventually.of_forall fun B => ?_) fun δ hδ => ?_
  · exact ((cont.comp (continuous_add_const _)).div_const 2).add
      ((cont.comp (continuous_sub_right _)).div_const 2)
  · have limit : ∀ m, Tendsto
        (fun B => statesBelow g (m + μB * B) / 2 + statesBelow g (m - μB * B) / 2) (𝓝 0)
        (𝓝 (statesBelow g m)) := by
      intro m
      have h : Continuous fun B => statesBelow g (m + μB * B) / 2
          + statesBelow g (m - μB * B) / 2 :=
        ((cont.comp (by fun_prop)).div_const 2).add ((cont.comp (by fun_prop)).div_const 2)
      have := h.tendsto 0
      rwa [mul_zero, add_zero, sub_zero, add_halves] at this
    have h := statesBelow_lt hg hc hpos hδ
    exact ((limit _).eventually_lt_const h.1).and ((limit _).eventually_const_lt h.2)

end PhysicsMath.CondensedMatter.Electrons
