module

public import PhysicsMath.StatisticalMechanics.IdealGases.BoseCondensation.ExcitedStates

/-!
# Bose–Einstein condensation

The gas of bosons in a periodic box of side `L` with a given density `ρ` of particles. For every `L`
there is exactly one chemical potential `μ_L < 0` with this density. As `L → ∞`, the density in the
ground state tends to `max (ρ - ρ_c) 0` in dimensions `d ≥ 3`, where `ρ_c = ζ(d/2)/λ^d` and
`λ = h/√(2πMT)`: above the critical density a fixed fraction of all particles is in one state. Every
other state holds a vanishing fraction. In one and two dimensions `ζ(d/2)` is replaced by a
divergent series, and there is no condensation at any density and any positive temperature.

The limits are along any filter for the sides `Ls i → ∞` with chemical potentials `μs i`, so both
for a real side and for a sequence of sides. The density is the grand canonical mean
(`meanNumber_box`).

## Physical assumptions
Those of `Box.lean`.

## Not covered
The canonical ensemble with a fixed number of particles; the fluctuations of the number of
particles in the ground state; interacting particles; traps.

## Main results
- `existsUnique_chemicalPotential`
- `tendsto_chemicalPotential_zero`, `tendsto_chemicalPotential`
- `tendsto_condensateDensity`: `ρ_0 → max (ρ - ρ_c) 0` for `d ≥ 3`
- `tendsto_condensateDensity_low`: `ρ_0 → 0` for `d = 1, 2`
- `tendsto_excitedMode`: no other state is occupied macroscopically

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §62
- P. C. Hohenberg, *Existence of long-range order in one and two dimensions*, Phys. Rev. **158**,
  383 (1967)
-/

@[expose] public section

open Real Filter Set PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.IdealGases

variable {d : ℕ} {M h β μ ν ρ L : ℝ}

/-- The number of particles per volume in a box of side `L`, the ground state included. -/
noncomputable def boxDensity (d : ℕ) (M h β μ L : ℝ) : ℝ :=
  (∑' k : Fin d → ℤ, boseOccupation (boxEnergy M h L) β μ k) / L ^ d

/-- The density of particles in an infinitely large box at `μ < 0`, `λ^{-d} g_{d/2}(e^{βμ})`. -/
noncomputable def limitDensity (d : ℕ) (M h β μ : ℝ) : ℝ :=
  boseFunction (d / 2) (exp (β * μ)) / thermalWavelength M h β ^ d

/-- The **critical density** `ρ_c = ζ(d/2)/λ^d`, meaningful for `d ≥ 3`. -/
noncomputable def criticalDensity (d : ℕ) (M h β : ℝ) : ℝ :=
  (∑' n : ℕ, 1 / (n : ℝ) ^ ((d : ℝ) / 2)) / thermalWavelength M h β ^ d

private theorem summable_boseOccupation_box (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : L ≠ 0)
    (hμ : μ < 0) : Summable (boseOccupation (boxEnergy (d := d) M h L) β μ) :=
  summable_boseOccupation hβ (lt_boxEnergy hM.le hμ) (summable_exp_box hM hh hβ hL μ)

/-- The occupation of the ground state. -/
theorem boseOccupation_box_zero (M h β μ L : ℝ) :
    boseOccupation (boxEnergy M h L) β μ (0 : Fin d → ℤ) = 1 / (exp (-(β * μ)) - 1) := by
  rw [boseOccupation, boxEnergy_zero, zero_sub, mul_neg]

/-- The density is the density in the ground state plus the density in the excited states. -/
theorem boxDensity_eq_add (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : L ≠ 0) (hμ : μ < 0) :
    boxDensity d M h β μ L
      = boseOccupation (boxEnergy M h L) β μ (0 : Fin d → ℤ) / L ^ d
        + excitedBoxDensity d M h β μ L := by
  classical
  have hs := summable_boseOccupation_box (d := d) hM hh hβ hL hμ
  have h1 := hs.sum_add_tsum_subtype_compl {0}
  rw [Finset.sum_singleton] at h1
  rw [boxDensity, excitedBoxDensity, ← add_div, ← h1]
  congr 2
  exact (Equiv.subtypeEquivRight fun k => by rw [Finset.mem_singleton]).tsum_eq
    fun k : {k : Fin d → ℤ // k ≠ 0} => boseOccupation (boxEnergy M h L) β μ k.1

private theorem boseOccupation_box_lt (hM : 0 < M) (hβ : 0 < β) (hμν : μ < ν) (hν : ν < 0)
    (k : Fin d → ℤ) :
    boseOccupation (boxEnergy M h L) β μ k < boseOccupation (boxEnergy M h L) β ν k := by
  have h1 : 0 < exp (β * (boxEnergy M h L k - ν)) - 1 :=
    sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hβ (sub_pos.mpr (lt_boxEnergy hM.le hν k))))
  exact one_div_lt_one_div_of_lt h1
    (sub_lt_sub_right (exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_left hμν _) hβ)) 1)

/-- The density increases with the chemical potential. -/
theorem strictMonoOn_boxDensity (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : 0 < L) :
    StrictMonoOn (fun μ => boxDensity d M h β μ L) (Iio 0) := by
  intro μ (hμ : μ < 0) ν (hν : ν < 0) hμν
  refine div_lt_div_of_pos_right ?_ (pow_pos hL d)
  exact (summable_boseOccupation_box hM hh hβ hL.ne' hμ).tsum_lt_tsum (i := 0)
    (fun k => (boseOccupation_box_lt hM hβ hμν hν k).le) (boseOccupation_box_lt hM hβ hμν hν 0)
    (summable_boseOccupation_box hM hh hβ hL.ne' hν)

private theorem continuousOn_boxDensity (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : L ≠ 0)
    (hν : ν < 0) : ContinuousOn (fun μ => boxDensity d M h β μ L) (Iic ν) := by
  have hpos : ∀ μ < 0, ∀ k : Fin d → ℤ, 0 < exp (β * (boxEnergy M h L k - μ)) - 1 :=
    fun μ hμ k =>
      sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hβ (sub_pos.mpr (lt_boxEnergy hM.le hμ k))))
  refine ContinuousOn.div_const (continuousOn_tsum
    (u := boseOccupation (boxEnergy M h L) β ν) (fun k => ?_)
    (summable_boseOccupation_box hM hh hβ hL hν) fun k μ (hμ : μ ≤ ν) => ?_) _
  · refine continuousOn_const.div (by fun_prop) fun μ (hμ : μ ≤ ν) => ?_
    exact (hpos μ (hμ.trans_lt hν) k).ne'
  · have hμ0 : μ < 0 := hμ.trans_lt hν
    rw [norm_of_nonneg (boseOccupation_pos hβ (lt_boxEnergy hM.le hμ0) k).le]
    rcases hμ.lt_or_eq with hlt | rfl
    · exact (boseOccupation_box_lt hM hβ hlt hν k).le
    · exact le_rfl

/-- Far below zero the density is small: `ρ(μ) ≤ e^{β(μ+1)} ρ(-1)`. -/
private theorem boxDensity_le_exp_mul (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : 0 < L)
    (hμ : μ ≤ -1) :
    boxDensity d M h β μ L ≤ exp (β * (μ + 1)) * boxDensity d M h β (-1) L := by
  have h1 : (-1 : ℝ) < 0 := neg_one_lt_zero
  have hμ0 : μ < 0 := hμ.trans_lt h1
  rw [boxDensity, boxDensity, ← mul_div_assoc, ← tsum_mul_left]
  refine div_le_div_of_nonneg_right ((summable_boseOccupation_box hM hh hβ hL.ne' hμ0).tsum_le_tsum
    (fun k => ?_) ((summable_boseOccupation_box hM hh hβ hL.ne' h1).mul_left _))
    (pow_nonneg hL.le d)
  set x := β * (boxEnergy M h L k - -1) with hx
  have hx0 : 0 < x := mul_pos hβ (sub_pos.mpr (lt_boxEnergy hM.le h1 k))
  set a := -(β * (μ + 1)) with ha
  have ha0 : 0 ≤ a := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith))
  have e : β * (boxEnergy M h L k - μ) = a + x := by
    rw [ha, hx]
    ring
  have hex : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx0)
  have e' : β * (μ + 1) = -a := by rw [ha, neg_neg]
  rw [boseOccupation, boseOccupation, ← hx, e, e', exp_neg, mul_one_div, inv_eq_one_div,
    div_div]
  refine one_div_le_one_div_of_le (mul_pos (exp_pos a) hex) ?_
  rw [exp_add, mul_sub, mul_one]
  exact sub_le_sub_left (one_le_exp ha0) _

/-- **For every density there is exactly one chemical potential** `μ < 0`. -/
theorem existsUnique_chemicalPotential (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : 0 < L)
    (hρ : 0 < ρ) : ∃! μ, μ < 0 ∧ boxDensity d M h β μ L = ρ := by
  have hV : 0 < L ^ d := pow_pos hL d
  -- a chemical potential at which the ground state alone has the density `ρ`
  set μ₁ := -(log (1 + 1 / (ρ * L ^ d)) / β) with hμ₁
  have hy : 0 < 1 / (ρ * L ^ d) := one_div_pos.mpr (mul_pos hρ hV)
  have hμ₁0 : μ₁ < 0 := neg_neg_of_pos (div_pos (log_pos (lt_add_of_pos_right 1 hy)) hβ)
  have h1 : ρ ≤ boxDensity d M h β μ₁ L := by
    have h2 : boseOccupation (boxEnergy M h L) β μ₁ (0 : Fin d → ℤ) / L ^ d = ρ := by
      have e : -(β * μ₁) = log (1 + 1 / (ρ * L ^ d)) := by
        rw [hμ₁, mul_neg, neg_neg, mul_div_cancel₀ _ hβ.ne']
      rw [boseOccupation_box_zero, e, exp_log (add_pos one_pos hy), add_sub_cancel_left,
        one_div_one_div, mul_div_cancel_right₀ _ hV.ne']
    rw [← h2]
    exact div_le_div_of_nonneg_right
      ((summable_boseOccupation_box hM hh hβ hL.ne' hμ₁0).le_tsum 0
        fun k _ => (boseOccupation_pos hβ (lt_boxEnergy hM.le hμ₁0) k).le) hV.le
  -- a chemical potential with a smaller density
  set D := boxDensity d M h β (-1) L with hD
  have hD0 : 0 ≤ D := div_nonneg (tsum_nonneg fun k =>
    (boseOccupation_pos hβ (lt_boxEnergy hM.le neg_one_lt_zero) k).le) hV.le
  set μ₀ := min μ₁ (-1 - D / (ρ * β)) with hμ₀
  have hμ₀1 : μ₀ ≤ -1 := (min_le_right _ _).trans
    (sub_le_self _ (div_nonneg hD0 (mul_pos hρ hβ).le))
  have h0 : boxDensity d M h β μ₀ L < ρ := by
    refine (boxDensity_le_exp_mul hM hh hβ hL hμ₀1).trans_lt ?_
    have h3 : β * (μ₀ + 1) ≤ -(D / ρ) := by
      have h4 := mul_le_mul_of_nonneg_left (min_le_right μ₁ (-1 - D / (ρ * β))) hβ.le
      have e : β * (-1 - D / (ρ * β)) = -β - D / ρ := by
        have := hβ.ne'
        field_simp
      rw [← hμ₀, e] at h4
      linarith
    have h5 : D < exp (D / ρ) * ρ :=
      (div_lt_iff₀ hρ).mp (lt_of_lt_of_le (lt_add_one _) (add_one_le_exp _))
    refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h3) hD0).trans_lt ?_
    rw [exp_neg, inv_mul_eq_div, div_lt_iff₀ (exp_pos _), mul_comm]
    exact h5
  have hcont := (continuousOn_boxDensity (d := d) hM hh hβ hL.ne' hμ₁0).mono
    (Icc_subset_Iic_self (a := μ₀))
  obtain ⟨μ, hμ, hμρ⟩ := intermediate_value_Icc (min_le_left _ _) hcont ⟨h0.le, h1⟩
  have hμ0 : μ < 0 := hμ.2.trans_lt hμ₁0
  refine ⟨μ, ⟨hμ0, hμρ⟩, fun ν hν => ?_⟩
  exact (strictMonoOn_boxDensity hM hh hβ hL).injOn hν.1 hμ0 (hν.2.trans hμρ.symm)

/-! ### The limit of a large box -/

variable {ι : Type*} {l : Filter ι} {Ls μs : ι → ℝ}

/-- The ground state does not contribute to the density at a fixed `μ < 0`. -/
private theorem tendsto_ground_div (hd : d ≠ 0) (hL : Tendsto Ls l atTop) :
    Tendsto (fun i => boseOccupation (boxEnergy M h (Ls i)) β μ (0 : Fin d → ℤ) / Ls i ^ d) l
      (𝓝 0) := by
  simp only [boseOccupation_box_zero]
  exact ((tendsto_pow_atTop hd).comp hL).const_div_atTop _

/-- **The density at a fixed chemical potential** tends to `λ^{-d} g_{d/2}(e^{βμ})`. -/
theorem tendsto_boxDensity (hd : d ≠ 0) (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hL : Tendsto Ls l atTop) (hμ : μ < 0) :
    Tendsto (fun i => boxDensity d M h β μ (Ls i)) l (𝓝 (limitDensity d M h β μ)) := by
  have h1 := (tendsto_ground_div (M := M) (h := h) (β := β) (μ := μ) hd hL).add
    (tendsto_excitedBoxDensity (μs := fun _ => μ) hd hM hh hβ hL
      (Eventually.of_forall fun _ => hμ.le) tendsto_const_nhds (Or.inr hμ))
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with i hi
  exact (boxDensity_eq_add hM hh hβ hi.ne' hμ).symm

/-- A fixed `ν` with limit density below `ρ` is eventually below the chemical potential. -/
private theorem eventually_lt_chemicalPotential (hd : d ≠ 0) (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hL : Tendsto Ls l atTop)
    (hμs : ∀ᶠ i in l, μs i < 0 ∧ boxDensity d M h β (μs i) (Ls i) = ρ) (hν : ν < 0)
    (hρ : limitDensity d M h β ν < ρ) : ∀ᶠ i in l, ν < μs i := by
  filter_upwards [hμs, hL.eventually_gt_atTop 0,
    (tendsto_boxDensity hd hM hh hβ hL hν).eventually_lt_const hρ] with i hi hLi hlt
  refine ((strictMonoOn_boxDensity (d := d) hM hh hβ hLi).lt_iff_lt hν hi.1).mp ?_
  exact hlt.trans_eq hi.2.symm

private theorem eventually_chemicalPotential_lt (hd : d ≠ 0) (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hL : Tendsto Ls l atTop)
    (hμs : ∀ᶠ i in l, μs i < 0 ∧ boxDensity d M h β (μs i) (Ls i) = ρ) (hν : ν < 0)
    (hρ : ρ < limitDensity d M h β ν) : ∀ᶠ i in l, μs i < ν := by
  filter_upwards [hμs, hL.eventually_gt_atTop 0,
    (tendsto_boxDensity hd hM hh hβ hL hν).eventually_const_lt hρ] with i hi hLi hlt
  refine ((strictMonoOn_boxDensity (d := d) hM hh hβ hLi).lt_iff_lt hi.1 hν).mp ?_
  exact hi.2.trans_lt hlt

private theorem exp_beta_mul_mem (hβ : 0 < β) (hμ : μ < 0) : exp (β * μ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨exp_pos _, exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hβ hμ)⟩

/-- The limit density increases with the chemical potential. -/
theorem strictMonoOn_limitDensity (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) :
    StrictMonoOn (limitDensity d M h β) (Iio 0) := by
  intro μ (hμ : μ < 0) ν (hν : ν < 0) hμν
  refine div_lt_div_of_pos_right ?_ (pow_pos (thermalWavelength_pos hM hh hβ) d)
  exact strictMonoOn_boseFunction (by positivity) (Ioo_subset_Ico_self (exp_beta_mul_mem hβ hμ))
    (Ioo_subset_Ico_self (exp_beta_mul_mem hβ hν)) (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hμν hβ))

/-- **Below the critical density, and in one and two dimensions at every density**, there is exactly
one `μ < 0` at which the limit density is `ρ`. -/
theorem existsUnique_limitDensity_eq (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hρ : 0 < ρ)
    (hc : 2 < d → ρ < criticalDensity d M h β) :
    ∃! μ, μ < 0 ∧ limitDensity d M h β μ = ρ := by
  have hw : 0 < thermalWavelength M h β ^ d := pow_pos (thermalWavelength_pos hM hh hβ) d
  have hz : 1 < (d : ℝ) / 2 → ρ * thermalWavelength M h β ^ d < boseFunction (d / 2) 1 := by
    intro h1
    have h2 : 2 < d := by
      have : (2 : ℝ) < d := by linarith
      exact_mod_cast this
    rw [boseFunction_one h1, ← lt_div_iff₀ hw]
    exact hc h2
  obtain ⟨z, ⟨hz01, hzρ⟩, -⟩ := existsUnique_boseFunction_eq (by positivity) (mul_pos hρ hw) hz
  have hμ : log z / β < 0 := div_neg_of_neg_of_pos (log_neg hz01.1 hz01.2) hβ
  have hμρ : limitDensity d M h β (log z / β) = ρ := by
    rw [limitDensity, mul_div_cancel₀ _ hβ.ne', exp_log hz01.1, hzρ,
      mul_div_cancel_right₀ _ hw.ne']
  exact ⟨_, ⟨hμ, hμρ⟩, fun ν hν =>
    (strictMonoOn_limitDensity hM hh hβ).injOn hν.1 hμ (hν.2.trans hμρ.symm)⟩

/-- If the limit density is `ρ` at `μ < 0`, then the chemical potential tends to `μ`. -/
theorem tendsto_chemicalPotential (hd : d ≠ 0) (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hL : Tendsto Ls l atTop)
    (hμs : ∀ᶠ i in l, μs i < 0 ∧ boxDensity d M h β (μs i) (Ls i) = ρ) (hμ : μ < 0)
    (hρ : limitDensity d M h β μ = ρ) : Tendsto μs l (𝓝 μ) := by
  have hm := strictMonoOn_limitDensity (d := d) hM hh hβ
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have ha0 : a < 0 := ha.trans hμ
    exact eventually_lt_chemicalPotential hd hM hh hβ hL hμs ha0 (hρ ▸ hm ha0 hμ ha)
  · obtain ⟨c, hμc, hc⟩ := exists_between (lt_min hb hμ)
    have hc0 : c < 0 := hc.trans_le (min_le_right _ _)
    filter_upwards [eventually_chemicalPotential_lt hd hM hh hβ hL hμs hc0
      (hρ ▸ hm hμ hc0 hμc)] with i hi
    exact hi.trans (hc.trans_le (min_le_left _ _))

private theorem limitDensity_lt_criticalDensity (hd : 2 < d) (hM : 0 < M) (hh : 0 < h)
    (hβ : 0 < β) (hμ : μ < 0) : limitDensity d M h β μ < criticalDensity d M h β := by
  have hs : 1 < (d : ℝ) / 2 := by
    have : (2 : ℝ) < d := by exact_mod_cast hd
    linarith
  refine div_lt_div_of_pos_right ?_ (pow_pos (thermalWavelength_pos hM hh hβ) d)
  rw [← boseFunction_one hs]
  have hz := exp_beta_mul_mem hβ hμ
  exact strictMonoOn_boseFunction_of_one_lt hs (Ioo_subset_Icc_self hz)
    (right_mem_Icc.mpr zero_le_one) hz.2

/-- **Above the critical density the chemical potential tends to zero** (`d ≥ 3`). -/
theorem tendsto_chemicalPotential_zero (hd : 2 < d) (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hL : Tendsto Ls l atTop)
    (hμs : ∀ᶠ i in l, μs i < 0 ∧ boxDensity d M h β (μs i) (Ls i) = ρ)
    (hρ : criticalDensity d M h β ≤ ρ) : Tendsto μs l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · exact eventually_lt_chemicalPotential (by omega) hM hh hβ hL hμs ha
      ((limitDensity_lt_criticalDensity hd hM hh hβ ha).trans_le hρ)
  · filter_upwards [hμs] with i hi
    exact hi.1.trans hb

/-- Below the critical density, or in low dimensions, the ground state holds a vanishing
fraction of the particles. -/
private theorem tendsto_condensate_zero (hd : d ≠ 0) (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hρ : 0 < ρ) (hL : Tendsto Ls l atTop)
    (hμs : ∀ᶠ i in l, μs i < 0 ∧ boxDensity d M h β (μs i) (Ls i) = ρ)
    (hc : 2 < d → ρ < criticalDensity d M h β) :
    Tendsto (fun i => boseOccupation (boxEnergy M h (Ls i)) β (μs i) (0 : Fin d → ℤ) / Ls i ^ d) l
      (𝓝 0) := by
  obtain ⟨μ, ⟨hμ, hμρ⟩, -⟩ := existsUnique_limitDensity_eq hM hh hβ hρ hc
  have hμ2 : μ / 2 < 0 := by linarith
  have hlim := tendsto_chemicalPotential hd hM hh hβ hL hμs hμ hμρ
  refine squeeze_zero' ?_ ?_ (tendsto_ground_div (M := M) (h := h) (β := β) (μ := μ / 2) hd hL)
  · filter_upwards [hμs, hL.eventually_gt_atTop 0] with i hi hLi
    exact div_nonneg (boseOccupation_pos hβ (lt_boxEnergy hM.le hi.1) _).le (pow_nonneg hLi.le d)
  · filter_upwards [hlim.eventually_lt_const (by linarith : μ < μ / 2),
      hL.eventually_gt_atTop 0] with i hi hLi
    exact div_le_div_of_nonneg_right (boseOccupation_box_lt hM hβ hi hμ2 0).le
      (pow_nonneg hLi.le d)

/-- **Bose–Einstein condensation**: in `d ≥ 3` dimensions, at a density `ρ` of particles, the
density of particles in the ground state tends to `max (ρ - ρ_c) 0` as the box becomes large. -/
theorem tendsto_condensateDensity (hd : 2 < d) (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hρ : 0 < ρ) (hL : Tendsto Ls l atTop)
    (hμs : ∀ᶠ i in l, μs i < 0 ∧ boxDensity d M h β (μs i) (Ls i) = ρ) :
    Tendsto (fun i => boseOccupation (boxEnergy M h (Ls i)) β (μs i) (0 : Fin d → ℤ) / Ls i ^ d) l
      (𝓝 (max (ρ - criticalDensity d M h β) 0)) := by
  have hd0 : d ≠ 0 := by omega
  rcases lt_or_ge ρ (criticalDensity d M h β) with hlt | hge
  · rw [max_eq_right (sub_nonpos.mpr hlt.le)]
    exact tendsto_condensate_zero hd0 hM hh hβ hρ hL hμs fun _ => hlt
  rw [max_eq_left (sub_nonneg.mpr hge)]
  have h0 := tendsto_chemicalPotential_zero hd hM hh hβ hL hμs hge
  have hex := tendsto_excitedBoxDensity hd0 hM hh hβ hL (hμs.mono fun i hi => hi.1.le) h0
    (Or.inl hd)
  have hs : 1 < (d : ℝ) / 2 := by
    have : (2 : ℝ) < d := by exact_mod_cast hd
    linarith
  rw [mul_zero, exp_zero, boseFunction_one hs, ← criticalDensity] at hex
  refine (tendsto_const_nhds.sub hex).congr' ?_
  filter_upwards [hμs, hL.eventually_gt_atTop 0] with i hi hLi
  rw [← hi.2, boxDensity_eq_add hM hh hβ hLi.ne' hi.1, add_sub_cancel_right]

/-- **No condensation in one and two dimensions**: the density in the ground state tends to zero at
every density and every positive temperature. -/
theorem tendsto_condensateDensity_low (hd : d = 1 ∨ d = 2) (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hρ : 0 < ρ) (hL : Tendsto Ls l atTop)
    (hμs : ∀ᶠ i in l, μs i < 0 ∧ boxDensity d M h β (μs i) (Ls i) = ρ) :
    Tendsto (fun i => boseOccupation (boxEnergy M h (Ls i)) β (μs i) (0 : Fin d → ℤ) / Ls i ^ d) l
      (𝓝 0) :=
  tendsto_condensate_zero (by omega) hM hh hβ hρ hL hμs fun h => by omega

/-- **Only the ground state is occupied macroscopically**: every other state holds a vanishing
fraction of the particles, in every dimension `d ≥ 1`. -/
theorem tendsto_excitedMode (hd : d ≠ 0) (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hρ : 0 < ρ)
    (hL : Tendsto Ls l atTop)
    (hμs : ∀ᶠ i in l, μs i < 0 ∧ boxDensity d M h β (μs i) (Ls i) = ρ) {k : Fin d → ℤ}
    (hk : k ≠ 0) :
    Tendsto (fun i => boseOccupation (boxEnergy M h (Ls i)) β (μs i) k / Ls i ^ d) l (𝓝 0) := by
  have h0 : ∀ᶠ i in l, 0 ≤ boseOccupation (boxEnergy M h (Ls i)) β (μs i) k / Ls i ^ d := by
    filter_upwards [hμs, hL.eventually_gt_atTop 0] with i hi hLi
    exact div_nonneg (boseOccupation_pos hβ (lt_boxEnergy hM.le hi.1) _).le (pow_nonneg hLi.le d)
  by_cases hd2 : 2 < d
  · -- the occupation is at most `1/(β ε k)`, which grows like `L²` only
    have hw := thermalWavelength_pos hM hh hβ
    set c := π * thermalWavelength M h β ^ 2 * ∑ i, (k i : ℝ) ^ 2 with hc
    have hlim : Tendsto (fun i => 1 / c / Ls i ^ (d - 2)) l (𝓝 0) :=
      ((tendsto_pow_atTop (by omega)).comp hL).const_div_atTop _
    refine squeeze_zero' h0 ?_ hlim
    filter_upwards [hμs, hL.eventually_gt_atTop 0] with i hi hLi
    have hε := boxEnergy_pos hM hh.ne' hLi.ne' hk
    have hc0 : 0 < c / Ls i ^ 2 := by
      have e : c / Ls i ^ 2 = β * boxEnergy M h (Ls i) k := by
        rw [beta_mul_boxEnergy hM hβ, hc, div_mul_eq_mul_div]
      rw [e]
      exact mul_pos hβ hε
    have hle : boseOccupation (boxEnergy M h (Ls i)) β (μs i) k ≤ 1 / (c / Ls i ^ 2) := by
      refine one_div_le_one_div_of_le hc0 ?_
      have e : c / Ls i ^ 2 ≤ β * (boxEnergy M h (Ls i) k - μs i) := by
        rw [hc, ← div_mul_eq_mul_div, ← beta_mul_boxEnergy hM hβ]
        exact mul_le_mul_of_nonneg_left (le_sub_self_iff _ |>.mpr hi.1.le) hβ.le
      linarith [add_one_le_exp (β * (boxEnergy M h (Ls i) k - μs i))]
    refine (div_le_div_of_nonneg_right hle (pow_nonneg hLi.le d)).trans_eq ?_
    have ed : Ls i ^ d = Ls i ^ (d - 2) * Ls i ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hd2.le]
    have := hLi.ne'
    rw [ed]
    field_simp
  · -- in low dimensions already the ground state holds a vanishing fraction
    refine squeeze_zero' h0 ?_ (tendsto_condensate_zero hd hM hh hβ hρ hL hμs
      fun h => absurd h hd2)
    filter_upwards [hμs, hL.eventually_gt_atTop 0] with i hi hLi
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hLi.le d)
    have hx : 0 < β * (boxEnergy M h (Ls i) (0 : Fin d → ℤ) - μs i) :=
      mul_pos hβ (sub_pos.mpr (lt_boxEnergy hM.le hi.1 0))
    refine one_div_le_one_div_of_le (sub_pos.mpr (one_lt_exp_iff.mpr hx))
      (sub_le_sub_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) hβ.le)) 1)
    rw [boxEnergy_zero]
    exact boxEnergy_nonneg hM.le k

end PhysicsMath.StatisticalMechanics.IdealGases
