module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The range of a charged particle and Bragg's peak

A particle that loses the energy `S(E)` per length has after the depth `x` the energy `E(x)` with
`E' = -S(E)`. It stops at the depth `R(E₀) = ∫₀^{E₀} dE/S(E)`, its range. If the stopping power
has the form `S(E) = Z² s(E/M)` (mass `M`, charge number `Z`, the same function of the speed for
all particles), then `R(E₀) = (M/Z²) ρ(E₀/M)`: at equal speed a proton goes as far as an alpha
particle, and a deuteron twice as far. With `S = a/E` (the logarithm of Bethe's formula held
constant) the range grows like the fourth power of the speed, and the energy that is deposited per
length increases with the depth and grows without bound at the end of the path (**Bragg's peak**):
half of the energy is deposited in the last quarter.

## Physical input
Continuous slowing down: the energy is a differentiable function of the depth with `E' = -S(E)`.
This is an approximation; the fluctuations of the loss (straggling) and the deflections of the
particle are left out. The stopping power `S` is given. No postulate is added.

## Main definitions
- `IsStoppingLaw S`: `S` is continuous and positive on `(0, ∞)`, and `1/S` is integrable at `0`
- `IsSlowingDown S E₀ L E`: `E` solves `E' = -S(E)` with `E > 0` from `E₀` up to the depth `L`
- `csdaRange S E₀`: `∫₀^{E₀} dE/S(E)`

## Main results
- `exists_isSlowingDown`, `IsSlowingDown.eqOn`: **exactly one motion up to the range**
- `IsSlowingDown.csdaRange_eq`, `IsSlowingDown.le_csdaRange`, `IsSlowingDown.tendsto_zero`
- `csdaRange_scaling`, `csdaRange_equal_speed`
- `isSlowingDown_sqrt`, `tendsto_deposit_atTop`, `sqrt_energy_three_quarters`: **Bragg's peak**

## Not covered
The density of the deposited energy averaged over the straggling of a beam (the peak of a real beam
is finite), nuclear reactions, multiple scattering.

## References
- W. H. Bragg, R. Kleeman, *On the α particles of radium, and their loss of range in passing through
  various atoms and molecules*, Philos. Mag. **10**, 318 (1905)
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped Topology

namespace PhysicsMath.AtomicPhysics.StoppingPower

/-- A stopping power: continuous and positive for positive energies, with `1/S` integrable at
zero. -/
structure IsStoppingLaw (S : ℝ → ℝ) : Prop where
  /-- Continuity. -/
  continuousOn : ContinuousOn S (Ioi 0)
  /-- The particle always loses energy. -/
  pos : ∀ E, 0 < E → 0 < S E
  /-- The last part of the path is finite. -/
  intervalIntegrable : IntervalIntegrable (fun E => (S E)⁻¹) volume 0 1

/-- The range `∫₀^{E₀} dE/S(E)` in the approximation of continuous slowing down. -/
noncomputable def csdaRange (S : ℝ → ℝ) (E₀ : ℝ) : ℝ := ∫ E in (0 : ℝ)..E₀, (S E)⁻¹

/-- The energy `E x` at the depth `x < L` of a particle that enters with the energy `E₀` and loses
`S(E)` per length, as long as it has energy. -/
structure IsSlowingDown (S : ℝ → ℝ) (E₀ L : ℝ) (E : ℝ → ℝ) : Prop where
  /-- The energy at the entrance. -/
  initial : E 0 = E₀
  /-- The particle still moves. -/
  pos : ∀ x ∈ Ico 0 L, 0 < E x
  /-- Continuous slowing down. -/
  hasDerivAt : ∀ x ∈ Ico 0 L, HasDerivAt E (-S (E x)) x

variable {S E E' : ℝ → ℝ} {E₀ L x a M Z v : ℝ}

namespace IsStoppingLaw

variable (h : IsStoppingLaw S)
include h

private theorem continuousAt_inv (hx : 0 < x) : ContinuousAt (fun E => (S E)⁻¹) x :=
  (h.continuousOn.continuousAt (Ioi_mem_nhds hx)).inv₀ (h.pos x hx).ne'

/-- `1/S` is integrable up to every energy. -/
theorem intervalIntegrable_inv {b : ℝ} (hb : 0 < b) :
    IntervalIntegrable (fun E => (S E)⁻¹) volume 0 b := by
  refine h.intervalIntegrable.trans (ContinuousOn.intervalIntegrable fun y hy => ?_)
  exact (h.continuousAt_inv (lt_of_lt_of_le (lt_min one_pos hb) hy.1)).continuousWithinAt

/-- `dR/dE = 1/S(E)`. -/
theorem hasDerivAt_csdaRange (hx : 0 < x) : HasDerivAt (csdaRange S) (S x)⁻¹ x := by
  have hc : ContinuousOn (fun E => (S E)⁻¹) (Ioi 0) := fun y hy =>
    (h.continuousAt_inv hy).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable_inv hx)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx) (h.continuousAt_inv hx)

private theorem intervalIntegrable_of_nonneg {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun E => (S E)⁻¹) volume 0 b := by
  rcases hb.eq_or_lt with rfl | hb
  exacts [IntervalIntegrable.refl, h.intervalIntegrable_inv hb]

/-- The range grows with the energy. -/
theorem strictMonoOn_csdaRange : StrictMonoOn (csdaRange S) (Ici 0) := by
  intro b (hb : 0 ≤ b) c (hc : 0 ≤ c) hbc
  have h1 := h.intervalIntegrable_of_nonneg hb
  have h2 := h.intervalIntegrable_of_nonneg hc
  have hbc' := h1.symm.trans h2
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hbc'
    (fun y hy => inv_pos.2 (h.pos y (hb.trans_lt hy.1))) hbc
  have e := intervalIntegral.integral_add_adjacent_intervals h1 hbc'
  rw [csdaRange, csdaRange, ← e]
  linarith

private theorem continuousOn_csdaRange {b : ℝ} (hb : 0 < b) :
    ContinuousOn (csdaRange S) (Icc 0 b) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval
    (a := (0 : ℝ)) (b := b) (μ := volume) (f := fun E => (S E)⁻¹)
    (by
      rw [uIcc_of_le hb.le, integrableOn_Icc_iff_integrableOn_Ioc,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
      exact h.intervalIntegrable_inv hb)
  rwa [uIcc_of_le hb.le] at h1

theorem csdaRange_pos (hx : 0 < x) : 0 < csdaRange S x := by
  have h1 := h.strictMonoOn_csdaRange self_mem_Ici (mem_Ici.2 hx.le) hx
  rwa [csdaRange, intervalIntegral.integral_same] at h1

/-- **Existence**: there is a motion with `E > 0` up to the depth `R(E₀)`. -/
theorem exists_isSlowingDown (hE₀ : 0 < E₀) :
    ∃ E, IsSlowingDown S E₀ (csdaRange S E₀) E := by
  set M := E₀ + 1 with hM
  have hM0 : 0 < M := by linarith
  have hE₀M : E₀ < M := by linarith
  set R := csdaRange S with hR
  have hR0 : R 0 = 0 := intervalIntegral.integral_same
  have hmono : StrictMonoOn R (Icc 0 M) := h.strictMonoOn_csdaRange.mono Icc_subset_Ici_self
  set g := Function.invFunOn R (Icc 0 M) with hg
  have hex : ∀ y ∈ Icc 0 (R M), ∃ b ∈ Icc 0 M, R b = y := fun y hy =>
    intermediate_value_Icc hM0.le (h.continuousOn_csdaRange hM0) (by rwa [← hR, hR0])
  have hg1 : ∀ y ∈ Icc 0 (R M), g y ∈ Icc 0 M := fun y hy => Function.invFunOn_mem (hex y hy)
  have hg2 : ∀ y ∈ Icc 0 (R M), R (g y) = y := fun y hy => Function.invFunOn_eq (hex y hy)
  have hleft : ∀ b ∈ Icc 0 M, g (R b) = b := fun b hb => by
    have hy : R b ∈ Icc 0 (R M) := by
      have h1 := hmono.monotoneOn (left_mem_Icc.2 hM0.le) hb hb.1
      have h2 := hmono.monotoneOn hb (right_mem_Icc.2 hM0.le) hb.2
      rw [hR0] at h1
      exact ⟨h1, h2⟩
    exact hmono.injOn (hg1 _ hy) hb (hg2 _ hy)
  have hgmono : MonotoneOn g (Icc 0 (R M)) := fun y hy z hz hyz => by
    rw [← hmono.le_iff_le (hg1 y hy) (hg1 z hz), hg2 y hy, hg2 z hz]
    exact hyz
  have himg : g '' Icc 0 (R M) = Icc 0 M := by
    refine Subset.antisymm (image_subset_iff.2 hg1) fun b hb => ⟨R b, ?_, hleft b hb⟩
    have h1 := hmono.monotoneOn (left_mem_Icc.2 hM0.le) hb hb.1
    have h2 := hmono.monotoneOn hb (right_mem_Icc.2 hM0.le) hb.2
    rw [hR0] at h1
    exact ⟨h1, h2⟩
  have hlt : R E₀ < R M := hmono ⟨hE₀.le, hE₀M.le⟩ (right_mem_Icc.2 hM0.le) hE₀M
  -- the inverse at the depth `x`
  have key : ∀ x ∈ Ico 0 (R E₀), 0 < g (R E₀ - x) ∧
      HasDerivAt (fun x => g (R E₀ - x)) (-S (g (R E₀ - x))) x := by
    intro x hx
    set y := R E₀ - x with hy
    have hy0 : 0 < y := sub_pos.2 hx.2
    have hyM : y < R M := lt_of_le_of_lt (sub_le_self _ hx.1) hlt
    have hymem : y ∈ Icc 0 (R M) := ⟨hy0.le, hyM.le⟩
    have hgy := hg1 y hymem
    have hgy0 : 0 < g y := by
      refine hgy.1.lt_of_ne fun e => hy0.ne ?_
      rw [← hg2 y hymem, ← e, hR0]
    have hgyM : g y < M := by
      refine hgy.2.lt_of_ne fun e => hyM.ne ?_
      rw [← hg2 y hymem, e]
    have hnhds : Icc 0 (R M) ∈ 𝓝 y := Icc_mem_nhds hy0 hyM
    have hcont : ContinuousAt g y := continuousAt_of_monotoneOn_of_image_mem_nhds hgmono hnhds
      (himg ▸ Icc_mem_nhds hgy0 hgyM)
    have hd : HasDerivAt g (S (g y)) y := by
      have h1 := HasDerivAt.of_local_left_inverse hcont (h.hasDerivAt_csdaRange hgy0)
        (inv_ne_zero (h.pos _ hgy0).ne') (by
          filter_upwards [hnhds] with z hz using hg2 z hz)
      rwa [inv_inv] at h1
    exact ⟨hgy0, HasDerivAt.comp_const_sub (R E₀) x hd⟩
  refine ⟨fun x => g (R E₀ - x), ⟨?_, fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩⟩
  simp only [sub_zero]
  exact hleft E₀ ⟨hE₀.le, hE₀M.le⟩

end IsStoppingLaw

namespace IsSlowingDown

/-- **The depth and the energy**: `R(E(x)) = R(E₀) - x`. -/
theorem csdaRange_eq (hE : IsSlowingDown S E₀ L E) (h : IsStoppingLaw S) (hx : x ∈ Ico 0 L) :
    csdaRange S (E x) = csdaRange S E₀ - x := by
  have hsub : ∀ y ∈ Icc 0 x, y ∈ Ico 0 L := fun y hy => ⟨hy.1, hy.2.trans_lt hx.2⟩
  have hd : ∀ y ∈ Icc 0 x, HasDerivAt (fun y => csdaRange S (E y) + y) 0 y := by
    intro y hy
    have h0 := hE.pos y (hsub y hy)
    refine (((h.hasDerivAt_csdaRange h0).comp y (hE.hasDerivAt y (hsub y hy))).add
      (hasDerivAt_id' y)).congr_deriv ?_
    rw [mul_neg, inv_mul_cancel₀ (h.pos _ h0).ne', neg_add_cancel]
  have hc := constant_of_has_deriv_right_zero
    (f := fun y => csdaRange S (E y) + y) (a := 0) (b := x)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (Ico_subset_Icc_self hy)).hasDerivWithinAt) x (right_mem_Icc.2 hx.1)
  rw [hE.initial, add_zero] at hc
  linarith

/-- The particle does not get farther than its range. -/
theorem le_csdaRange (hE : IsSlowingDown S E₀ L E) (h : IsStoppingLaw S) (hL : 0 < L) :
    L ≤ csdaRange S E₀ := by
  by_contra hlt
  rw [not_le] at hlt
  have h0 : 0 < E₀ := hE.initial ▸ hE.pos 0 ⟨le_rfl, hL⟩
  have hx : csdaRange S E₀ ∈ Ico 0 L := ⟨(h.csdaRange_pos h0).le, hlt⟩
  have h1 := h.csdaRange_pos (hE.pos _ hx)
  rw [hE.csdaRange_eq h hx, sub_self] at h1
  exact lt_irrefl _ h1

/-- **Uniqueness**. -/
theorem eqOn (hE : IsSlowingDown S E₀ L E) (hE' : IsSlowingDown S E₀ L E')
    (h : IsStoppingLaw S) : EqOn E E' (Ico 0 L) := fun x hx =>
  h.strictMonoOn_csdaRange.injOn (mem_Ici.2 (hE.pos x hx).le) (mem_Ici.2 (hE'.pos x hx).le)
    (by rw [hE.csdaRange_eq h hx, hE'.csdaRange_eq h hx])

/-- **The particle stops at its range**: `E(x) → 0` for `x → R(E₀)`. -/
theorem tendsto_zero (h : IsStoppingLaw S) (hE₀ : 0 < E₀)
    (hE : IsSlowingDown S E₀ (csdaRange S E₀) E) :
    Tendsto E (𝓝[<] csdaRange S E₀) (𝓝 0) := by
  have hR := h.csdaRange_pos hE₀
  have hev : ∀ᶠ x in 𝓝[<] csdaRange S E₀, x ∈ Ico 0 (csdaRange S E₀) := Ico_mem_nhdsLT hR
  refine tendsto_order.2 ⟨fun b hb => ?_, fun ε hε => ?_⟩
  · filter_upwards [hev] with x hx using hb.trans (hE.pos x hx)
  · have h1 : ∀ᶠ x in 𝓝[<] csdaRange S E₀, csdaRange S E₀ - csdaRange S ε < x :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (sub_lt_self _ (h.csdaRange_pos hε)))
    filter_upwards [hev, h1] with x hx h2
    rw [← h.strictMonoOn_csdaRange.lt_iff_lt (mem_Ici.2 (hE.pos x hx).le) (mem_Ici.2 hε.le),
      hE.csdaRange_eq h hx]
    linarith

end IsSlowingDown

/-! ### Particles of different mass and charge -/

/-- **The scaling of the range**: if `S(E) = Z² s(E/M)`, then `R(E₀) = (M/Z²) ρ(E₀/M)`. -/
theorem csdaRange_scaling (s : ℝ → ℝ) (hM : M ≠ 0) (Z E₀ : ℝ) :
    csdaRange (fun E => Z ^ 2 * s (E / M)) E₀ = M / Z ^ 2 * csdaRange s (E₀ / M) := by
  simp only [csdaRange, mul_inv]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun u => (s u)⁻¹) hM, zero_div, smul_eq_mul,
    div_eq_mul_inv M]
  ring

/-- **Equal speeds**: a particle of mass `M`, charge number `Z` and speed `v` goes the distance
`(M/Z²) ρ(v²/2)`. So a proton (`M`, `1`) goes as far as an alpha particle (`4M`, `2`), and a
deuteron (`2M`, `1`) twice as far. -/
theorem csdaRange_equal_speed (s : ℝ → ℝ) (hM : M ≠ 0) (Z v : ℝ) :
    csdaRange (fun E => Z ^ 2 * s (E / M)) (M * v ^ 2 / 2)
      = M / Z ^ 2 * csdaRange s (v ^ 2 / 2) := by
  rw [csdaRange_scaling s hM, mul_div_assoc, mul_div_cancel_left₀ _ hM]

/-! ### Bragg's peak -/

/-- `S = a/E`: Bethe's formula with the logarithm held constant. -/
theorem isStoppingLaw_div (ha : 0 < a) : IsStoppingLaw fun E => a / E where
  continuousOn := continuousOn_const.div continuousOn_id fun _ hx => (mem_Ioi.1 hx).ne'
  pos _ hE := div_pos ha hE
  intervalIntegrable := by
    simp only [inv_div]
    exact (continuous_id.div_const a).intervalIntegrable _ _

/-- The range is `E₀²/(2a)`. With `E₀ = M v²/2` it grows like `v⁴`. -/
theorem csdaRange_div (a E₀ : ℝ) : csdaRange (fun E => a / E) E₀ = E₀ ^ 2 / (2 * a) := by
  simp only [csdaRange, inv_div]
  rw [intervalIntegral.integral_div, integral_id, zero_pow two_ne_zero, sub_zero, div_div]

private theorem sub_pos_of_lt_range (ha : 0 < a) (hx : x < E₀ ^ 2 / (2 * a)) :
    0 < E₀ ^ 2 - 2 * a * x := by
  rw [lt_div_iff₀ (by positivity)] at hx
  linarith

/-- The energy at the depth `x` is `√(E₀² - 2ax)`. -/
theorem isSlowingDown_sqrt (ha : 0 < a) (hE₀ : 0 ≤ E₀) :
    IsSlowingDown (fun E => a / E) E₀ (E₀ ^ 2 / (2 * a)) fun x => √(E₀ ^ 2 - 2 * a * x) where
  initial := by rw [mul_zero, sub_zero, sqrt_sq hE₀]
  pos _ hx := sqrt_pos.2 (sub_pos_of_lt_range ha hx.2)
  hasDerivAt x hx := by
    have h := sub_pos_of_lt_range ha hx.2
    refine ((((hasDerivAt_id' x).const_mul (2 * a)).const_sub (E₀ ^ 2)).sqrt h.ne').congr_deriv ?_
    have := (sqrt_pos.2 h).ne'
    field_simp

/-- The energy that is deposited per length, `a/E(x)`, increases with the depth. -/
theorem strictMonoOn_deposit (ha : 0 < a) :
    StrictMonoOn (fun x => a / √(E₀ ^ 2 - 2 * a * x)) (Iio (E₀ ^ 2 / (2 * a))) := by
  intro x _ y hy hxy
  refine div_lt_div_of_pos_left ha (sqrt_pos.2 (sub_pos_of_lt_range ha hy)) ?_
  exact sqrt_lt_sqrt (sub_pos_of_lt_range ha hy).le
    (sub_lt_sub_left (mul_lt_mul_of_pos_left hxy (by positivity)) _)

/-- **Bragg's peak**: at the end of the path the deposited energy per length grows without
bound. -/
theorem tendsto_deposit_atTop (ha : 0 < a) (E₀ : ℝ) :
    Tendsto (fun x => a / √(E₀ ^ 2 - 2 * a * x)) (𝓝[<] (E₀ ^ 2 / (2 * a))) atTop := by
  have h0 : Tendsto (fun x => √(E₀ ^ 2 - 2 * a * x)) (𝓝[<] (E₀ ^ 2 / (2 * a))) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun x => √(E₀ ^ 2 - 2 * a * x) := by fun_prop
      have h := hc.tendsto (E₀ ^ 2 / (2 * a))
      rw [mul_div_cancel₀ _ (by positivity : 2 * a ≠ 0), sub_self, sqrt_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sqrt_pos.2 (sub_pos_of_lt_range ha hx)
  exact (h0.inv_tendsto_nhdsGT_zero.const_mul_atTop ha).congr fun x => by
    rw [Pi.inv_apply, div_eq_mul_inv]

/-- After three quarters of the path the particle still has half of its energy: **half of the
energy is deposited in the last quarter**. -/
theorem sqrt_energy_three_quarters (ha : a ≠ 0) (hE₀ : 0 ≤ E₀) :
    √(E₀ ^ 2 - 2 * a * (3 / 4 * (E₀ ^ 2 / (2 * a)))) = E₀ / 2 := by
  have e : E₀ ^ 2 - 2 * a * (3 / 4 * (E₀ ^ 2 / (2 * a))) = (E₀ / 2) ^ 2 := by
    field_simp
    ring
  rw [e, sqrt_sq (div_nonneg hE₀ zero_le_two)]

end PhysicsMath.AtomicPhysics.StoppingPower
