module

public import PhysicsMath.Mathematics.BoseFunction
public import PhysicsMath.StatisticalMechanics.IdealGases.BoseCondensation.Box
public import PhysicsMath.StatisticalMechanics.IdealGases.BoseEinsteinCondensation

/-!
# The density of the excited particles in a large box

The number of particles per volume in the states `k ≠ 0` of a periodic box of side `L` is
`ρ_ex(L, μ) = L^{-d} ∑_{k ≠ 0} 1/(exp (β (ε k - μ)) - 1)`. As `L → ∞` it tends to
`λ^{-d} g_{d/2}(e^{βμ})`, where `g_s(z) = ∑_{j ≥ 1} z^j/j^s`. This holds for `μ < 0` in every
dimension `d ≥ 1`, and up to `μ = 0` for `d ≥ 3`; the chemical potential may depend on `L`.

In three dimensions the limit is `excitedDensity` of `IdealGases/BoseEinsteinCondensation.lean`,
which takes the density of one-particle states as an input. So that input gives the right density.

## Physical assumptions
Those of `Box.lean`.

## Not covered
The density of states itself, as a limit of the number of states per volume.

## Main results
- `hasSum_boseOccupation_excited`: the expansion in `θ(t) = ∑_{n ∈ ℤ} e^{-t n²}`
- `tendsto_excitedBoxDensity`
- `excitedDensity_eq_boseFunction`
- `tendsto_excitedBoxDensity_three`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §62
-/

@[expose] public section

open Real MeasureTheory Filter Set PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.IdealGases

variable {d : ℕ} {M h β μ L : ℝ}

/-- The number of particles per volume in the excited states, `k ≠ 0`, of a box of side `L`. -/
noncomputable def excitedBoxDensity (d : ℕ) (M h β μ L : ℝ) : ℝ :=
  (∑' k : {k : Fin d → ℤ // k ≠ 0}, boseOccupation (boxEnergy M h L) β μ k.1) / L ^ d

/-- The occupations of the excited states are summable for `μ ≤ 0`. -/
theorem summable_boseOccupation_excited (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : L ≠ 0)
    (hμ : μ ≤ 0) :
    Summable fun k : {k : Fin d → ℤ // k ≠ 0} => boseOccupation (boxEnergy M h L) β μ k.1 :=
  summable_boseOccupation (ε := fun k : {k : Fin d → ℤ // k ≠ 0} => boxEnergy M h L k.1) hβ
    (fun k => hμ.trans_lt (boxEnergy_pos hM hh.ne' hL k.2))
    ((summable_exp_box hM hh hβ hL μ).subtype _)

/-- The expansion of a sum over the excited states, weighted with `|w k| ≤ 1`, in the number `j` of
times a state is occupied. `A j` is the sum over all states of `e^{-jπλ²|k|²/L²} w k`. -/
theorem hasSum_boseOccupation_excited_mul (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : L ≠ 0)
    (hμ : μ ≤ 0) {w : (Fin d → ℤ) → ℝ} (hw : ∀ k, |w k| ≤ 1) {A : ℕ → ℝ}
    (hA : ∀ j : ℕ, HasSum (fun k : Fin d → ℤ =>
      exp (-((j + 1) * (π * thermalWavelength M h β ^ 2 / L ^ 2)) * ∑ i, (k i : ℝ) ^ 2) * w k)
      (A j)) :
    HasSum (fun j : ℕ => exp (β * μ) ^ (j + 1) * (A j - w 0))
      (∑' k : {k : Fin d → ℤ // k ≠ 0}, boseOccupation (boxEnergy M h L) β μ k.1 * w k.1) := by
  set t := π * thermalWavelength M h β ^ 2 / L ^ 2 with htdef
  set F : ℕ × {k : Fin d → ℤ // k ≠ 0} → ℝ := fun p =>
    exp (-(((p.1 : ℝ) + 1) * (β * (boxEnergy M h L p.2.1 - μ)))) with hF
  have hk : ∀ k : {k : Fin d → ℤ // k ≠ 0},
      HasSum (fun j => F (j, k)) (boseOccupation (boxEnergy M h L) β μ k.1) := fun k =>
    hasSum_exp_neg_nat_mul
      (mul_pos hβ (sub_pos.mpr (hμ.trans_lt (boxEnergy_pos hM hh.ne' hL k.2))))
  have hF0 : ∀ p, 0 ≤ F p := fun p => by
    rw [hF]
    exact (exp_pos _).le
  have hF1 : ∀ (j : ℕ) (k : {k : Fin d → ℤ // k ≠ 0}), F (j, k)
      = exp (-(((j : ℝ) + 1) * (β * (boxEnergy M h L k.1 - μ)))) := fun j k => by rw [hF]
  clear_value F
  have h0 : Summable fun p : {k : Fin d → ℤ // k ≠ 0} × ℕ => F p.swap :=
    (summable_prod_of_nonneg fun p => hF0 p.swap).mpr
      ⟨fun k => (hk k).summable, (summable_boseOccupation_excited hM hh hβ hL hμ).congr
        fun k => (hk k).tsum_eq.symm⟩
  have hs : Summable fun p : ℕ × {k : Fin d → ℤ // k ≠ 0} => F p * w p.2.1 :=
    Summable.of_norm_bounded h0.prod_symm fun p => by
      rw [norm_mul, norm_of_nonneg (hF0 p)]
      exact mul_le_of_le_one_right (hF0 p) (hw _)
  have hk' : ∑' p : ℕ × {k : Fin d → ℤ // k ≠ 0}, F p * w p.2.1
      = ∑' k : {k : Fin d → ℤ // k ≠ 0}, boseOccupation (boxEnergy M h L) β μ k.1 * w k.1 := by
    have h1 := hs.prod_symm.hasSum
    refine ((Equiv.prodComm {k : Fin d → ℤ // k ≠ 0} ℕ).tsum_eq
      fun p => F p * w p.2.1).symm.trans ?_
    exact (h1.prod_fiberwise fun k => (hk k).mul_right (w k.1)).tsum_eq.symm
  refine HasSum.prod_fiberwise (hk' ▸ hs.hasSum) fun j => ?_
  have h1 := ((hA j).sub (hasSum_ite_eq (0 : Fin d → ℤ) (w 0))).mul_left (exp (β * μ) ^ (j + 1))
  have h2 := (Subtype.val_injective.hasSum_iff (f := fun k : Fin d → ℤ => exp (β * μ) ^ (j + 1)
      * (exp (-(((j : ℝ) + 1) * t) * ∑ i, (k i : ℝ) ^ 2) * w k - if k = 0 then w 0 else 0))
    (g := fun k : {k : Fin d → ℤ // k ≠ 0} => k.1) fun k hk => by
      have h0 : k = 0 := by
        by_contra hc
        exact hk ⟨⟨k, hc⟩, rfl⟩
      simp [h0]).mpr h1
  refine h2.congr_fun fun k => ?_
  simp only [hF1, Function.comp_apply, k.2, ite_false, sub_zero]
  rw [mul_sub β, beta_mul_boxEnergy hM hβ, ← htdef, ← mul_assoc, ← exp_natCast_mul, ← exp_add]
  congr 2
  push_cast
  ring

/-- **The excited states, summed over the number of times a state is occupied**:
`∑_{k ≠ 0} n k = ∑_{j ≥ 1} e^{jβμ} (θ(jπλ²/L²)^d - 1)`. -/
theorem hasSum_boseOccupation_excited (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : L ≠ 0)
    (hμ : μ ≤ 0) :
    HasSum (fun j : ℕ => exp (β * μ) ^ (j + 1)
        * (latticeTheta ((j + 1) * (π * thermalWavelength M h β ^ 2 / L ^ 2)) ^ d - 1))
      (∑' k : {k : Fin d → ℤ // k ≠ 0}, boseOccupation (boxEnergy M h L) β μ k.1) := by
  have ht : 0 < π * thermalWavelength M h β ^ 2 / L ^ 2 := by
    have := thermalWavelength_pos hM hh hβ
    have := pi_pos
    positivity
  have h1 := hasSum_boseOccupation_excited_mul (d := d) hM hh hβ hL hμ (w := fun _ => 1)
    (fun _ => abs_one.le) (A := fun j => latticeTheta ((j + 1)
      * (π * thermalWavelength M h β ^ 2 / L ^ 2)) ^ d) fun j => by
      simp only [mul_one]
      exact hasSum_latticeGaussian d (mul_pos (by positivity) ht)
  simpa only [mul_one] using h1

private theorem sqrt_pow_eq_rpow_half {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    √x ^ d = x ^ ((d : ℝ) / 2) := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx]
  congr 1
  ring

/-- The `j`-th term of the expansion, divided by the volume, tends to `j^{-d/2}/λ^d`. -/
private theorem tendsto_excitedTerm (hd : d ≠ 0) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Tendsto (fun L => (latticeTheta (x * (π * a ^ 2 / L ^ 2)) ^ d - 1) / L ^ d) atTop
      (𝓝 (1 / (x ^ ((d : ℝ) / 2) * a ^ d))) := by
  have hπ := pi_pos
  have ht : Tendsto (fun L : ℝ => x * (π * a ^ 2 / L ^ 2)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((tendsto_pow_atTop two_ne_zero).const_div_atTop (π * a ^ 2)).const_mul x
    · filter_upwards [eventually_gt_atTop 0] with L hL
      exact mul_pos hx (div_pos (by positivity) (by positivity))
  have h1 := ((tendsto_sqrt_mul_latticeTheta.comp ht).pow d).div_const ((√x * a) ^ d)
  have h2 : Tendsto (fun L : ℝ => 1 / L ^ d) atTop (𝓝 0) :=
    (tendsto_pow_atTop hd).const_div_atTop 1
  have h3 := h1.sub h2
  rw [one_pow, sub_zero, mul_pow, sqrt_pow_eq_rpow_half hx.le] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hs : √(x * (π * a ^ 2 / L ^ 2) / π) = √x * a / L := by
    have e : x * (π * a ^ 2 / L ^ 2) / π = x * (a / L) ^ 2 := by
      field_simp
    rw [e, sqrt_mul hx.le, sqrt_sq (div_nonneg ha.le hL.le), mul_div_assoc]
  have hxa : (√x * a) ^ d ≠ 0 := pow_ne_zero _ (mul_pos (sqrt_pos.mpr hx) ha).ne'
  rw [Function.comp_apply, hs, ← sqrt_pow_eq_rpow_half hx.le, ← mul_pow (√x), sub_div]
  congr 1
  rw [mul_pow, div_pow, div_mul_eq_mul_div, div_div, mul_comm (L ^ d),
    mul_div_mul_left _ _ hxa]

/-- The terms of the expansion of the density have a summable bound, uniform in the side of the box
and in the chemical potential, if `d ≥ 3` or `μ < 0`. -/
theorem exists_summable_bound_excitedTerm {ι : Type*} {l : Filter ι} {Ls μs : ι → ℝ}
    (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : Tendsto Ls l atTop) (hμs : ∀ᶠ i in l, μs i ≤ 0)
    (hμ : Tendsto μs l (𝓝 μ)) (hcase : 2 < d ∨ μ < 0) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ᶠ i in l, ∀ j : ℕ,
      exp (β * μs i) ^ (j + 1) * ((latticeTheta
        ((j + 1) * (π * thermalWavelength M h β ^ 2 / Ls i ^ 2)) ^ d - 1) / Ls i ^ d) ≤ B j := by
  have hw : 0 < thermalWavelength M h β := thermalWavelength_pos hM hh hβ
  set a := thermalWavelength M h β
  have hπ := pi_pos
  obtain ⟨C, hC, hbound⟩ := exists_latticeTheta_pow_sub_one_le d
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, (Summable fun j : ℕ => r ^ (j + 1) / ((j : ℝ) + 1) ^ ((d : ℝ) / 2))
      ∧ ∀ᶠ i in l, exp (β * μs i) ≤ r := by
    rcases hcase with hd3 | hμ0
    · have hs : 1 < (d : ℝ) / 2 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        linarith
      refine ⟨1, summable_boseFunction_of_one_lt hs zero_le_one le_rfl, ?_⟩
      filter_upwards [hμs] with i hi
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hi)
    · refine ⟨exp (β * (μ / 2)), summable_boseFunction (by positivity) (exp_pos _).le
        (exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hβ (by linarith))), ?_⟩
      filter_upwards [hμ.eventually_le_const (by linarith : μ < μ / 2)] with i hi
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hβ.le)
  refine ⟨fun j => r ^ (j + 1) / ((j : ℝ) + 1) ^ ((d : ℝ) / 2) * (C / a ^ d), hr.mul_right _, ?_⟩
  filter_upwards [hr', hL.eventually_gt_atTop 0] with i hi hLi j
  have hj : (0 : ℝ) < j + 1 := by positivity
  set t := ((j : ℝ) + 1) * (π * a ^ 2 / Ls i ^ 2) with ht
  have ht0 : 0 < t := mul_pos hj (div_pos (by positivity) (by positivity))
  have hθ : 0 ≤ latticeTheta t ^ d - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (one_le_latticeTheta ht0))
  have hst : √((j : ℝ) + 1) * a ≤ √t * Ls i := by
    have e : √t * Ls i = √((j : ℝ) + 1) * √π * a := by
      have e' : t = ((j : ℝ) + 1) * π * (a / Ls i) ^ 2 := by rw [ht]; ring
      rw [e', sqrt_mul (by positivity), sqrt_mul hj.le,
        sqrt_sq (div_nonneg hw.le hLi.le)]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hw.le
    exact le_mul_of_one_le_right (sqrt_nonneg _)
      (one_le_sqrt.mpr (one_le_two.trans two_le_pi))
  have hterm : (latticeTheta t ^ d - 1) / Ls i ^ d
      ≤ C / a ^ d / ((j : ℝ) + 1) ^ ((d : ℝ) / 2) := by
    refine (div_le_div_of_nonneg_right (hbound t ht0) (pow_nonneg hLi.le d)).trans ?_
    rw [div_div, div_div, ← mul_pow, ← sqrt_pow_eq_rpow_half hj.le, mul_comm (a ^ d),
      ← mul_pow]
    exact div_le_div_of_nonneg_left hC
      (pow_pos (mul_pos (sqrt_pos.mpr hj) hw) d)
      (pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) hw.le) hst d)
  have h0 : 0 ≤ (latticeTheta t ^ d - 1) / Ls i ^ d := div_nonneg hθ (pow_nonneg hLi.le d)
  refine (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le hi _) hterm h0
    (pow_nonneg ((exp_pos _).le.trans hi) _)).trans_eq ?_
  ring

/-- **The density of the excited particles for `L → ∞`** is `λ^{-d} g_{d/2}(e^{βμ})`. The chemical
potential may depend on the side of the box. In dimensions `d ≥ 3` the limit `μ = 0` is included. -/
theorem tendsto_excitedBoxDensity {ι : Type*} {l : Filter ι} {Ls μs : ι → ℝ} (hd : d ≠ 0)
    (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : Tendsto Ls l atTop) (hμs : ∀ᶠ i in l, μs i ≤ 0)
    (hμ : Tendsto μs l (𝓝 μ)) (hcase : 2 < d ∨ μ < 0) :
    Tendsto (fun i => excitedBoxDensity d M h β (μs i) (Ls i)) l
      (𝓝 (boseFunction (d / 2) (exp (β * μ)) / thermalWavelength M h β ^ d)) := by
  have hw : 0 < thermalWavelength M h β := thermalWavelength_pos hM hh hβ
  obtain ⟨B, hB, hbound⟩ : ∃ B : ℕ → ℝ, Summable B ∧ ∀ᶠ i in l, ∀ j : ℕ,
      exp (β * μs i) ^ (j + 1) * ((latticeTheta
        ((j + 1) * (π * thermalWavelength M h β ^ 2 / Ls i ^ 2)) ^ d - 1) / Ls i ^ d) ≤ B j :=
    exists_summable_bound_excitedTerm hM hh hβ hL hμs hμ hcase
  set a := thermalWavelength M h β
  have hπ := pi_pos
  set T : ι → ℕ → ℝ := fun i j => exp (β * μs i) ^ (j + 1)
    * ((latticeTheta ((j + 1) * (π * a ^ 2 / Ls i ^ 2)) ^ d - 1) / Ls i ^ d) with hT
  have hlim : Tendsto (fun i => ∑' j, T i j) l
      (𝓝 (∑' j : ℕ, exp (β * μ) ^ (j + 1) / ((j : ℝ) + 1) ^ ((d : ℝ) / 2) / a ^ d)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := B) hB (fun j => ?_) ?_
    · have h1 := ((continuous_exp.tendsto _).comp (hμ.const_mul β)).pow (j + 1)
      have h2 := (tendsto_excitedTerm hd hw (by positivity : (0 : ℝ) < j + 1)).comp hL
      have h3 := h1.mul h2
      rwa [mul_one_div, ← div_div] at h3
    · filter_upwards [hbound, hL.eventually_gt_atTop 0] with i hi hLi j
      have ht0 : 0 < ((j : ℝ) + 1) * (π * a ^ 2 / Ls i ^ 2) := by positivity
      have h0 : 0 ≤ (latticeTheta ((j + 1) * (π * a ^ 2 / Ls i ^ 2)) ^ d - 1) / Ls i ^ d :=
        div_nonneg (sub_nonneg.mpr (one_le_pow₀ (one_le_latticeTheta ht0)))
          (pow_nonneg hLi.le d)
      rw [norm_of_nonneg (mul_nonneg (pow_nonneg (exp_pos _).le _) h0)]
      exact hi j
  rw [tsum_div_const] at hlim
  refine hlim.congr' ?_
  filter_upwards [hμs, hL.eventually_gt_atTop 0] with i hμi hLi
  rw [excitedBoxDensity,
    ← (hasSum_boseOccupation_excited hM hh hβ hLi.ne' hμi).tsum_eq, ← tsum_div_const]
  exact tsum_congr fun j => (mul_div_assoc _ _ _).symm

/-- The density computed with the density of states, `excitedDensity`, is `λ^{-3} g_{3/2}(e^{βμ})`
for `μ ≤ 0`. -/
theorem excitedDensity_eq_boseFunction (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hμ : μ ≤ 0) :
    excitedDensity M h β μ
      = boseFunction (3 / 2) (exp (β * μ)) / thermalWavelength M h β ^ 3 := by
  set D := 2 * π * (2 * M * √(2 * M)) / h ^ 3 with hD
  set K := D * (Gamma (3 / 2) / β ^ (3 / 2 : ℝ)) with hK
  have hD0 : 0 ≤ D := by
    have := pi_pos
    positivity
  have key : ∀ ν ≤ 0, excitedDensity M h β ν = K * boseFunction (3 / 2) (exp (β * ν)) := by
    intro ν hν
    set f : ℕ → ℝ → ℝ := fun j x => D * exp (β * ν) ^ (j + 1)
      * (x ^ ((3 / 2 : ℝ) - 1) * exp (-((((j : ℝ) + 1) * β) * x))) with hf
    have hj : ∀ j : ℕ, 0 < ((j : ℝ) + 1) * β := fun j => mul_pos (by positivity) hβ
    have hint : ∀ j : ℕ, ∫ x in Ioi 0, f j x
        = K * (exp (β * ν) ^ (j + 1) / ((j : ℝ) + 1) ^ (3 / 2 : ℝ)) := fun j => by
      rw [hf, integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (hj j),
        one_div, inv_rpow (hj j).le, mul_rpow (by positivity) hβ.le, hK]
      ring
    have hi : ∀ j : ℕ, IntegrableOn (f j) (Ioi 0) := fun j => by
      refine Integrable.const_mul ?_ _
      by_contra hc
      have h1 := integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (by norm_num) (hj j)
      rw [integral_undef hc] at h1
      exact (mul_pos (rpow_pos_of_pos (one_div_pos.mpr (hj j)) _)
        (Gamma_pos_of_pos (by norm_num))).ne h1
    have hf0 : ∀ j, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f j x := fun j x (hx : 0 < x) =>
      mul_nonneg (mul_nonneg hD0 (pow_nonneg (exp_pos _).le _))
        (mul_nonneg (rpow_nonneg hx.le _) (exp_pos _).le)
    have hs : Summable fun j => ∫ x in Ioi 0, ‖f j x‖ := by
      have h1 := (summable_boseFunction_of_one_lt (s := 3 / 2) (by norm_num) (exp_pos (β * ν)).le
        (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hν))).mul_left K
      refine h1.congr fun j => ?_
      rw [← hint j]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx => (norm_of_nonneg (hf0 j x hx)).symm
    have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) hi hs
    rw [boseFunction, ← tsum_mul_left, ← tsum_congr hint, h.tsum_eq, excitedDensity]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    have hy : 0 < β * (x - ν) := mul_pos hβ (sub_pos.mpr (hν.trans_lt hx))
    have h2 := (hasSum_exp_neg_nat_mul hy).mul_left (D * √x)
    have e : (fun j => f j x) = fun j : ℕ => D * √x * exp (-(((j : ℝ) + 1) * (β * (x - ν)))) := by
      funext j
      have e1 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
      have e2 : exp (β * ν) ^ (j + 1) * exp (-((((j : ℝ) + 1) * β) * x))
          = exp (-(((j : ℝ) + 1) * (β * (x - ν)))) := by
        rw [← exp_natCast_mul, ← exp_add]
        congr 1
        push_cast
        ring
      simp only [hf, e1, ← sqrt_eq_rpow, ← e2]
      ring
    rw [e, h2.tsum_eq, particleDensityOfStates, ← hD, mul_one_div]
  have hKw : K = 1 / thermalWavelength M h β ^ 3 := by
    have h0 := key 0 le_rfl
    rw [excitedDensity_zero hM hh hβ, mul_zero, exp_zero, boseFunction_one (by norm_num),
      div_eq_mul_one_div, mul_comm K] at h0
    have hz : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) :=
      (summable_one_div_nat_rpow.mpr (by norm_num)).tsum_pos (fun _ => by positivity) 1 (by simp)
    exact (mul_left_cancel₀ hz.ne' h0).symm
  rw [key μ hμ, hKw, one_div_mul_eq_div]

/-- **In three dimensions the box gives the density of states**: the density of excited particles in
the box tends to `excitedDensity`, also at `μ = 0`. -/
theorem tendsto_excitedBoxDensity_three {ι : Type*} {l : Filter ι} {Ls μs : ι → ℝ}
    (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : Tendsto Ls l atTop) (hμs : ∀ᶠ i in l, μs i ≤ 0)
    (hμ : Tendsto μs l (𝓝 μ)) (hμ0 : μ ≤ 0) :
    Tendsto (fun i => excitedBoxDensity 3 M h β (μs i) (Ls i)) l (𝓝 (excitedDensity M h β μ)) := by
  rw [excitedDensity_eq_boseFunction hM hh hβ hμ0]
  exact_mod_cast tendsto_excitedBoxDensity (d := 3) three_ne_zero hM hh hβ hL hμs hμ
    (Or.inl (by norm_num))

end PhysicsMath.StatisticalMechanics.IdealGases
