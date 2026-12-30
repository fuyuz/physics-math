module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The de Haas–van Alphen effect of a degenerate gas in the plane

Without field the plane holds `g` states per energy and area; in a field it has the levels
`h(n + ½)`, `h = ħω`, with `D = gh` states per area each. For `N` particles per area at `T = 0`
the lowest energy per area is

`E(B) = E(0) + (g/2)(ħω)² θ(1 - θ)`, `E(0) = N²/2g`,

with `θ` the fractional part of `N/D`: the field raises the energy, except when the levels are
exactly full. The magnetization per particle is, with `p = ⌊N/D⌋` and `ħω = 2μ*B`,

`M = -(1/N) dE/dB = μ* (-(2p + 1) + 2p(p + 1) D/N)`.

At every `B_p = N/(2gμ* p)`, where `p` levels are full, it jumps from `+μ*` to `-μ*`: **the
oscillations of de Haas and van Alphen**, equidistant in `1/B`.

## Physical assumptions
Non-interacting fermions of one spin state in the plane at `T = 0`, at fixed density. The levels
and their degeneracy are those of `QuantumHall/`. The Zeeman energy of the spin and disorder are
neglected.

## Main results
- `isLeast_zeroField`: `E(0) = N²/2g`
- `isLeast_landauFilling`: **the lowest energy in the field**
- `zeroField_le_planeGroundEnergy`, `planeGroundEnergy_eq_zeroField_iff`
- `hasDerivAt_planeGroundEnergy`: the magnetization
- `tendsto_planeMagnetization_left`, `tendsto_planeMagnetization_right`: the jumps
- `inv_field_full_levels`: the period `Δ(1/B) = 2πe/(ħ πk_F²)`

## References
- L. Onsager, *Interpretation of the de Haas-van Alphen effect*, Philos. Mag. **43**, 1006 (1952)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.CondensedMatter.OrbitalMagnetism

variable {g h N : ℝ}

/-! ### Without field -/

/-- A filling of the states of the plane without field: at most `g` particles per area and energy,
`N` particles per area in total. -/
structure IsPlaneFilling (g N : ℝ) (f : ℝ → ℝ) : Prop where
  /-- Pauli's principle. -/
  mem_Icc : ∀ ε, f ε ∈ Icc 0 g
  /-- The density is finite. -/
  integrableOn : IntegrableOn f (Ioi 0)
  /-- The energy is finite. -/
  integrableOn_energy : IntegrableOn (fun ε => ε * f ε) (Ioi 0)
  /-- There are `N` particles per area. -/
  integral_eq : ∫ ε in Ioi 0, f ε = N

/-- **The ground state without field** has the energy `N²/2g` per area. -/
theorem isLeast_zeroField (hg : 0 < g) (hN : 0 ≤ N) :
    IsLeast {U | ∃ f, IsPlaneFilling g N f ∧ ∫ ε in Ioi 0, ε * f ε = U} (N ^ 2 / (2 * g)) := by
  set μ := N / g with hμ
  have μ0 : 0 ≤ μ := div_nonneg hN hg.le
  set f₀ := (Ioc 0 μ).indicator fun _ => g with hf₀
  have sub : Ioi (0 : ℝ) ∩ Ioc 0 μ = Ioc 0 μ := inter_eq_right.2 Ioc_subset_Ioi_self
  have int0 : IntegrableOn f₀ (Ioi 0) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator
      measurableSet_Ioc).integrableOn
  have eqe : (fun ε => ε * f₀ ε) = (Ioc 0 μ).indicator fun ε => ε * g := by
    funext ε
    by_cases m : ε ∈ Ioc 0 μ <;> simp [hf₀, m]
  have int1 : IntegrableOn (fun ε => ε * f₀ ε) (Ioi 0) := by
    rw [eqe]
    exact (((continuous_id.mul continuous_const).integrableOn_Ioc).integrable_indicator
      measurableSet_Ioc).integrableOn
  have v0 : ∫ ε in Ioi 0, f₀ ε = N := by
    rw [hf₀, setIntegral_indicator measurableSet_Ioc, sub, setIntegral_const,
      Real.volume_real_Ioc_of_le μ0, sub_zero, smul_eq_mul, hμ, div_mul_cancel₀ _ hg.ne']
  have v1 : ∫ ε in Ioi 0, ε * f₀ ε = N ^ 2 / (2 * g) := by
    rw [eqe, setIntegral_indicator measurableSet_Ioc, sub,
      ← intervalIntegral.integral_of_le μ0, intervalIntegral.integral_mul_const, integral_id, hμ]
    field_simp
    ring
  refine ⟨⟨f₀, ⟨fun ε => ?_, int0, int1, v0⟩, v1⟩, ?_⟩
  · by_cases m : ε ∈ Ioc 0 μ <;> simp [hf₀, m, hg.le]
  rintro U ⟨f, hf, rfl⟩
  have pos : ∀ ε ∈ Ioi (0 : ℝ), 0 ≤ (ε * f ε - ε * f₀ ε) - μ * (f ε - f₀ ε) := by
    intro ε (hε : 0 < ε)
    have e : (ε * f ε - ε * f₀ ε) - μ * (f ε - f₀ ε) = (ε - μ) * (f ε - f₀ ε) := by ring
    rw [e]
    rcases le_or_gt ε μ with le | gt
    · have v : f₀ ε = g := indicator_of_mem (show ε ∈ Ioc 0 μ from ⟨hε, le⟩) _
      rw [v]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 le) (sub_nonpos.2 (hf.mem_Icc ε).2)
    · have v : f₀ ε = 0 := indicator_of_notMem (fun m : ε ∈ Ioc 0 μ => m.2.not_gt gt) _
      rw [v, sub_zero]
      exact mul_nonneg (sub_nonneg.2 gt.le) (hf.mem_Icc ε).1
  have key := setIntegral_nonneg (μ := volume) measurableSet_Ioi pos
  have d1 : IntegrableOn (fun ε => ε * f ε - ε * f₀ ε) (Ioi 0) :=
    hf.integrableOn_energy.sub int1
  have d2 : IntegrableOn (fun ε => μ * (f ε - f₀ ε)) (Ioi 0) :=
    (hf.integrableOn.sub int0).const_mul μ
  rw [integral_sub d1 d2, integral_const_mul, integral_sub hf.integrableOn_energy int1,
    integral_sub hf.integrableOn int0, hf.integral_eq, v0, v1, sub_self, mul_zero,
    sub_zero] at key
  exact sub_nonneg.1 key

/-! ### In the field -/

/-- A filling of the Landau levels: `ν n` particles per area in the level `n`, at most `D`. -/
structure IsLandauFilling (D N : ℝ) (ν : ℕ → ℝ) : Prop where
  /-- Pauli's principle. -/
  mem_Icc : ∀ n, ν n ∈ Icc 0 D
  /-- There are `N` particles per area. -/
  hasSum : HasSum ν N

/-- The lowest energy per area in the levels `h(n + ½)` with `gh` states each. -/
noncomputable def planeGroundEnergy (g h N : ℝ) : ℝ :=
  N ^ 2 / (2 * g) + g / 2 * h ^ 2 * (Int.fract (N / (g * h)) * (1 - Int.fract (N / (g * h))))

private theorem fract_eq_sub_natFloor {x : ℝ} (hx : 0 ≤ x) : Int.fract x = x - ⌊x⌋₊ := by
  rw [Int.fract, natCast_floor_eq_intCast_floor hx]

/-- The energy in terms of the number `p` of full levels:
`h(p + ½)N - g h² p(p + 1)/2`. -/
theorem planeGroundEnergy_eq (hg : 0 < g) (hh : 0 < h) (hN : 0 ≤ N) :
    planeGroundEnergy g h N
      = h * (⌊N / (g * h)⌋₊ + 1 / 2) * N
        - g * h ^ 2 * ⌊N / (g * h)⌋₊ * (⌊N / (g * h)⌋₊ + 1) / 2 := by
  rw [planeGroundEnergy, fract_eq_sub_natFloor (div_nonneg hN (mul_pos hg hh).le)]
  have := hg.ne'
  have := hh.ne'
  field_simp
  ring

/-- **The lowest energy in the field**, over all fillings of the levels. It is reached by filling
the lowest levels. -/
theorem isLeast_landauFilling (hg : 0 < g) (hh : 0 < h) (hN : 0 ≤ N) :
    IsLeast {U | ∃ ν, IsLandauFilling (g * h) N ν ∧ HasSum (fun n => ν n * (h * (n + 1 / 2))) U}
      (planeGroundEnergy g h N) := by
  have D0 : 0 < g * h := mul_pos hg hh
  set D := g * h with hD
  set p := ⌊N / D⌋₊ with hp
  set θ := Int.fract (N / D) with hθ
  have θ0 : 0 ≤ θ := Int.fract_nonneg _
  have θ1 : θ < 1 := Int.fract_lt_one _
  have Ndef : N = D * (p + θ) := by
    have e : (p : ℝ) + θ = N / D := by
      rw [hθ, fract_eq_sub_natFloor (div_nonneg hN D0.le), ← hp]
      ring
    rw [e, mul_div_cancel₀ _ D0.ne']
  set ν₀ : ℕ → ℝ := fun n => if n < p then D else if n = p then D * θ else 0 with hν₀
  have out : ∀ n ∉ Finset.range (p + 1), ν₀ n = 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    simp only [hν₀, ite_eq_right (show ¬n < p by omega), ite_eq_right (show n ≠ p by omega)]
  have below : ∀ n ∈ Finset.range p, ν₀ n = D := fun n hn => by
    simp only [hν₀, ite_eq_left (Finset.mem_range.1 hn)]
  have at_p : ν₀ p = D * θ := by simp [hν₀]
  have gauss : ∀ q : ℕ, ∑ n ∈ Finset.range q, ((n : ℝ) + 1 / 2) = (q : ℝ) ^ 2 / 2 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have S0 : HasSum ν₀ N := by
    have s := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) out
    have v : ∑ n ∈ Finset.range (p + 1), ν₀ n = N := by
      rw [Finset.sum_range_succ, Finset.sum_congr rfl below, at_p, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Ndef]
      ring
    rwa [v] at s
  have S1 : HasSum (fun n => ν₀ n * (h * (n + 1 / 2))) (planeGroundEnergy g h N) := by
    have s := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (f := fun n => ν₀ n * (h * (n + 1 / 2))) (s := Finset.range (p + 1))
      fun n hn => by rw [out n hn, zero_mul]
    have v : ∑ n ∈ Finset.range (p + 1), ν₀ n * (h * ((n : ℝ) + 1 / 2))
        = planeGroundEnergy g h N := by
      have low : ∑ n ∈ Finset.range p, ν₀ n * (h * ((n : ℝ) + 1 / 2))
          = D * h * ((p : ℝ) ^ 2 / 2) := by
        rw [← gauss p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [below n hn]
        ring
      rw [Finset.sum_range_succ, low, at_p, planeGroundEnergy, ← hD, ← hθ, Ndef, hD]
      have := hg.ne'
      field_simp
      ring
    rwa [v] at s
  refine ⟨⟨ν₀, ⟨fun n => ?_, S0⟩, S1⟩, ?_⟩
  · simp only [hν₀]
    split_ifs
    · exact ⟨D0.le, le_rfl⟩
    · exact ⟨mul_nonneg D0.le θ0, mul_le_of_le_one_right D0.le θ1.le⟩
    · exact ⟨le_rfl, D0.le⟩
  rintro U ⟨ν, hν, hU⟩
  -- moving particles out of the lowest levels costs energy
  have key := (hU.sub S1).sub ((hν.hasSum.sub S0).mul_left (h * (p + 1 / 2)))
  rw [sub_self, mul_zero, sub_zero] at key
  refine sub_nonneg.1 (key.nonneg fun n => ?_)
  have e : ν n * (h * (n + 1 / 2)) - ν₀ n * (h * (n + 1 / 2)) - h * (p + 1 / 2) * (ν n - ν₀ n)
      = h * (((n : ℝ) - p) * (ν n - ν₀ n)) := by ring
  rw [e]
  refine mul_nonneg hh.le ?_
  rcases lt_trichotomy n p with lt | eq | gt
  · rw [below n (Finset.mem_range.2 lt)]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (by exact_mod_cast lt.le))
      (sub_nonpos.2 (hν.mem_Icc n).2)
  · rw [eq, sub_self, zero_mul]
  · rw [out n (by rw [Finset.mem_range]; omega), sub_zero]
    exact mul_nonneg (sub_nonneg.2 (by exact_mod_cast gt.le)) (hν.mem_Icc n).1

/-- **The field raises the energy.** -/
theorem zeroField_le_planeGroundEnergy (hg : 0 ≤ g) (h N : ℝ) :
    N ^ 2 / (2 * g) ≤ planeGroundEnergy g h N :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (div_nonneg hg two_pos.le) (sq_nonneg h))
    (mul_nonneg (Int.fract_nonneg _) (sub_nonneg.2 (Int.fract_lt_one _).le)))

/-- The energy is the one without field exactly if the levels are full. -/
theorem planeGroundEnergy_eq_zeroField_iff (hg : 0 < g) (hh : h ≠ 0) (N : ℝ) :
    planeGroundEnergy g h N = N ^ 2 / (2 * g) ↔ Int.fract (N / (g * h)) = 0 := by
  have c : g / 2 * h ^ 2 ≠ 0 := mul_ne_zero (div_ne_zero hg.ne' two_ne_zero) (pow_ne_zero 2 hh)
  have l : 1 - Int.fract (N / (g * h)) ≠ 0 := (sub_pos.2 (Int.fract_lt_one _)).ne'
  rw [planeGroundEnergy, add_eq_left, mul_eq_zero, or_iff_right c, mul_eq_zero, or_iff_left l]

/-- The energy tends to the one without field for `B → 0`. -/
theorem tendsto_planeGroundEnergy (hg : 0 ≤ g) (N : ℝ) :
    Tendsto (fun h => planeGroundEnergy g h N) (𝓝 0) (𝓝 (N ^ 2 / (2 * g))) := by
  have upper : Tendsto (fun h : ℝ => N ^ 2 / (2 * g) + g / 2 * h ^ 2) (𝓝 0)
      (𝓝 (N ^ 2 / (2 * g))) := by
    have c : Continuous fun h : ℝ => N ^ 2 / (2 * g) + g / 2 * h ^ 2 := by fun_prop
    simpa using c.tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun h => zeroField_le_planeGroundEnergy hg h N) fun h => ?_
  refine add_le_add le_rfl (mul_le_of_le_one_right
    (mul_nonneg (div_nonneg hg two_pos.le) (sq_nonneg h)) ?_)
  have a := Int.fract_nonneg (N / (g * h))
  have b := (Int.fract_lt_one (N / (g * h))).le
  exact (mul_le_of_le_one_left (sub_nonneg.2 b) b).trans (sub_le_self _ a)

/-! ### The magnetization -/

/-- The magnetization per particle, `μ*(-(2p + 1) + 2p(p + 1)D/N)` with `D = 2gμ*B` and
`p = ⌊N/D⌋`. -/
noncomputable def planeMagnetization (g μ N B : ℝ) : ℝ :=
  μ * (-(2 * ⌊N / (g * (2 * μ * B))⌋₊ + 1)
    + 2 * ⌊N / (g * (2 * μ * B))⌋₊ * (⌊N / (g * (2 * μ * B))⌋₊ + 1) * (g * (2 * μ * B)) / N)

variable {μ B : ℝ}

/-- **The magnetization** `-(1/N) dE/dB`, away from the fields where the levels are full. -/
theorem hasDerivAt_planeGroundEnergy (hg : 0 < g) (hμ : 0 < μ) (hN : 0 < N) (hB : 0 < B)
    (full : Int.fract (N / (g * (2 * μ * B))) ≠ 0) :
    HasDerivAt (fun B => planeGroundEnergy g (2 * μ * B) N)
      (-(N * planeMagnetization g μ N B)) B := by
  set x := fun b => N / (g * (2 * μ * b)) with hx
  set p := ⌊x B⌋₊ with hp
  have x0 : 0 < x B := div_pos hN (mul_pos hg (mul_pos (mul_pos two_pos hμ) hB))
  have lo : (p : ℝ) < x B := by
    refine lt_of_le_of_ne (Nat.floor_le x0.le) fun e => full ?_
    show Int.fract (x B) = 0
    rw [← e, Int.fract_natCast]
  have hi : x B < p + 1 := Nat.lt_floor_add_one _
  have cont : ContinuousAt x B := by
    refine continuousAt_const.div (by fun_prop) ?_
    exact (mul_pos hg (mul_pos (mul_pos two_pos hμ) hB)).ne'
  have near : ∀ᶠ b in 𝓝 B, ⌊x b⌋₊ = p := by
    filter_upwards [cont.preimage_mem_nhds (Ioo_mem_nhds lo hi)] with b hb
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg p).trans hb.1.le)).2 ⟨hb.1.le, hb.2⟩
  have rep : (fun b => planeGroundEnergy g (2 * μ * b) N) =ᶠ[𝓝 B]
      fun b => 2 * μ * b * (p + 1 / 2) * N - g * (2 * μ * b) ^ 2 * p * (p + 1) / 2 := by
    filter_upwards [near, Ioi_mem_nhds hB] with b hb (b0 : 0 < b)
    rw [planeGroundEnergy_eq hg (mul_pos (mul_pos two_pos hμ) b0) hN.le]
    rw [hx] at hb
    simp only [hb]
  have lin : HasDerivAt (fun b => 2 * μ * b) (2 * μ) B := by
    simpa using (hasDerivAt_id B).const_mul (2 * μ)
  have d := ((lin.mul_const ((p : ℝ) + 1 / 2)).mul_const N).sub
    (((((lin.pow 2).const_mul g).mul_const (p : ℝ)).mul_const ((p : ℝ) + 1)).div_const 2)
  refine (d.congr_of_eventuallyEq rep).congr_deriv ?_
  have pdef : ⌊N / (g * (2 * μ * B))⌋₊ = p := rfl
  rw [planeMagnetization, pdef]
  have := hN.ne'
  push_cast
  field_simp
  ring

private theorem tendsto_planeMagnetization {p q : ℕ} (hg : 0 < g) (hμ : 0 < μ) (hN : 0 < N)
    (hp : 0 < p) {l : Filter ℝ} (hl : l ≤ 𝓝 (N / (2 * g * μ * p)))
    (near : ∀ᶠ b in l, ⌊N / (g * (2 * μ * b))⌋₊ = q) :
    Tendsto (planeMagnetization g μ N) l (𝓝 (μ * (-(2 * q + 1) + 2 * q * (q + 1) / p))) := by
  have c : Continuous fun b =>
      μ * (-(2 * (q : ℝ) + 1) + 2 * q * (q + 1) * (g * (2 * μ * b)) / N) := by fun_prop
  have v : μ * (-(2 * (q : ℝ) + 1) + 2 * q * (q + 1) * (g * (2 * μ * (N / (2 * g * μ * p)))) / N)
      = μ * (-(2 * q + 1) + 2 * q * (q + 1) / p) := by
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    have := hg.ne'
    have := hμ.ne'
    have := hN.ne'
    field_simp
  have t := (c.tendsto (N / (2 * g * μ * p))).mono_left hl
  rw [v] at t
  refine t.congr' (near.mono fun b hb => ?_)
  rw [planeMagnetization, hb]

/-- The field `N/(2gμ* p)` fills exactly `p` levels. -/
private theorem levels_at_full {p : ℕ} (hg : 0 < g) (hμ : 0 < μ) (hN : 0 < N) (hp : 0 < p) :
    ContinuousAt (fun b => N / (g * (2 * μ * b))) (N / (2 * g * μ * p)) ∧
      N / (g * (2 * μ * (N / (2 * g * μ * p)))) = p ∧ 0 < N / (2 * g * μ * p) := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have B0 : 0 < N / (2 * g * μ * p) := by positivity
  refine ⟨continuousAt_const.div (by fun_prop)
    (mul_pos hg (mul_pos (mul_pos two_pos hμ) B0)).ne', ?_, B0⟩
  have := p0.ne'
  have := hg.ne'
  have := hμ.ne'
  have := hN.ne'
  field_simp

/-- Below the field where `p` levels are full the magnetization tends to `+μ*`. -/
theorem tendsto_planeMagnetization_left {p : ℕ} (hg : 0 < g) (hμ : 0 < μ) (hN : 0 < N)
    (hp : 0 < p) :
    Tendsto (planeMagnetization g μ N) (𝓝[<] (N / (2 * g * μ * p))) (𝓝 μ) := by
  obtain ⟨cont, value, B0⟩ := levels_at_full hg hμ hN hp
  have near : ∀ᶠ b in 𝓝[<] (N / (2 * g * μ * p)), ⌊N / (g * (2 * μ * b))⌋₊ = p := by
    have up : ∀ᶠ b in 𝓝 (N / (2 * g * μ * p)), N / (g * (2 * μ * b)) < p + 1 :=
      cont.eventually_lt_const (value.trans_lt (lt_add_one _))
    filter_upwards [up.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds B0)] with b h1 (h2 : b < _) (b0 : b ∈ Ioi 0)
    replace b0 : 0 < b := b0
    have lt : (p : ℝ) < N / (g * (2 * μ * b)) := by
      rw [← value]
      refine div_lt_div_of_pos_left hN (mul_pos hg (mul_pos (mul_pos two_pos hμ) b0)) ?_
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2 (mul_pos two_pos hμ)) hg
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg p).trans lt.le)).2 ⟨lt.le, h1⟩
  have t := tendsto_planeMagnetization hg hμ hN hp nhdsWithin_le_nhds near
  have v : μ * (-(2 * (p : ℝ) + 1) + 2 * p * (p + 1) / p) = μ := by
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    field_simp
    ring
  rwa [v] at t

/-- Above the field where `p` levels are full the magnetization tends to `-μ*`. -/
theorem tendsto_planeMagnetization_right {p : ℕ} (hg : 0 < g) (hμ : 0 < μ) (hN : 0 < N)
    (hp : 0 < p) :
    Tendsto (planeMagnetization g μ N) (𝓝[>] (N / (2 * g * μ * p))) (𝓝 (-μ)) := by
  obtain ⟨cont, value, B0⟩ := levels_at_full hg hμ hN hp
  have pred : ((p - 1 : ℕ) : ℝ) = p - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  have near : ∀ᶠ b in 𝓝[>] (N / (2 * g * μ * p)), ⌊N / (g * (2 * μ * b))⌋₊ = p - 1 := by
    have dn : ∀ᶠ b in 𝓝 (N / (2 * g * μ * p)), (p : ℝ) - 1 < N / (g * (2 * μ * b)) :=
      cont.eventually_const_lt ((sub_one_lt _).trans_eq value.symm)
    filter_upwards [dn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b h1 (h2 : _ < b)
    have b0 : 0 < b := B0.trans h2
    have lt : N / (g * (2 * μ * b)) < p := by
      conv_rhs => rw [← value]
      refine div_lt_div_of_pos_left hN (mul_pos hg (mul_pos (mul_pos two_pos hμ) B0)) ?_
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2 (mul_pos two_pos hμ)) hg
    have nn : 0 ≤ N / (g * (2 * μ * b)) :=
      (div_pos hN (mul_pos hg (mul_pos (mul_pos two_pos hμ) b0))).le
    refine (Nat.floor_eq_iff nn).2 ?_
    rw [pred]
    exact ⟨h1.le, by linarith⟩
  have t := tendsto_planeMagnetization hg hμ hN hp nhdsWithin_le_nhds near
  have v : μ * (-(2 * ((p - 1 : ℕ) : ℝ) + 1)
      + 2 * ((p - 1 : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ) + 1) / p) = -μ := by
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    rw [pred]
    field_simp
    ring
  rwa [v] at t

/-- **The period in `1/B`**: with `g = m/2πħ²` states per energy and area, `μ* = eħ/2m` and the
density `πk_F²/(2π)²` of a Fermi circle, `p` levels are full at `1/B = 2πe p/(ħ πk_F²)`. -/
theorem inv_field_full_levels {m : ℝ} (hm : m ≠ 0) (e ħ k : ℝ) (p : ℕ) :
    (Real.pi * k ^ 2 / (2 * Real.pi) ^ 2
          / (2 * (m / (2 * Real.pi * ħ ^ 2)) * (e * ħ / (2 * m)) * p))⁻¹
      = 2 * Real.pi * e / (ħ * (Real.pi * k ^ 2)) * p := by
  have := Real.pi_ne_zero
  rcases eq_or_ne ħ 0 with rfl | hħ
  · simp
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [inv_div]
  field_simp

end PhysicsMath.CondensedMatter.OrbitalMagnetism
