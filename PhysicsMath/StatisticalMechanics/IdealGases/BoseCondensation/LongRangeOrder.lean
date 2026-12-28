module

public import PhysicsMath.StatisticalMechanics.IdealGases.BoseCondensation.Condensation

/-!
# Off-diagonal long-range order

The one-particle density matrix of the gas in a periodic box, as a function of the separation `x`
of its two arguments, is `γ_L(x) = L^{-d} ∑_k ⟨n k⟩ e^{2πik·x/L}`. The expression in terms of the
occupations of the plane waves is taken as its definition. As `L → ∞` it tends to the condensate
density plus `λ^{-d} ∑_{j ≥ 1} e^{jβμ} j^{-d/2} e^{-π|x|²/(jλ²)}`. The second term vanishes for
`|x| → ∞`, so the density matrix at large separations tends to the density of the condensate: it
does not vanish exactly if there is a condensate (Penrose and Onsager).

## Physical assumptions
Those of `Box.lean`, and the formula for the one-particle density matrix of a translation invariant
state.

## Main results
- `tsum_boseOccupation_mul_cexp`: the sum with `e^{2πik·x/L}` is real
- `tendsto_densityMatrix`: the limit of a large box, for `d ≥ 3` at a given density `ρ ≥ ρ_c`
- `tendsto_densityMatrix_of_lt`: the same below the critical density, where there is no
  condensate term
- `tendsto_thermalCorrelation`: the other term vanishes at large separations

## References
- O. Penrose, L. Onsager, *Bose–Einstein condensation and liquid helium*, Phys. Rev. **104**, 576
  (1956)
-/

@[expose] public section

open Real Filter Bornology PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.IdealGases

variable {d : ℕ} {M h β μ ρ L : ℝ}

/-- The one-particle density matrix of the gas in a box of side `L` at the separation `x`,
`L^{-d} ∑_k ⟨n k⟩ cos (2π k·x/L)`. -/
noncomputable def densityMatrix (d : ℕ) (M h β μ L : ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑' k : Fin d → ℤ,
    boseOccupation (boxEnergy M h L) β μ k * cos (2 * π * ∑ i, k i * (x i / L))) / L ^ d

/-- The contribution of the excited particles to the density matrix of the infinite system,
`λ^{-d} ∑_{j ≥ 1} e^{jβμ} j^{-d/2} e^{-π|x|²/(jλ²)}`. -/
noncomputable def thermalCorrelation (d : ℕ) (M h β μ : ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑' j : ℕ, exp (β * μ) ^ (j + 1) / ((j : ℝ) + 1) ^ ((d : ℝ) / 2)
    * exp (-(π * ∑ i, x i ^ 2) / (((j : ℝ) + 1) * thermalWavelength M h β ^ 2)))
      / thermalWavelength M h β ^ d

/-- The occupations are even in `k`, so the sum with `e^{2πik·x/L}` is the sum with the cosine. -/
theorem tsum_boseOccupation_mul_cexp (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : L ≠ 0)
    (hμ : μ < 0) (x : Fin d → ℝ) :
    ∑' k : Fin d → ℤ, (boseOccupation (boxEnergy M h L) β μ k : ℂ)
        * Complex.exp ((2 * π * ∑ i, k i * (x i / L) : ℝ) * Complex.I)
      = (densityMatrix d M h β μ L x * L ^ d : ℝ) := by
  set n := boseOccupation (boxEnergy (d := d) M h L) β μ with hn
  set φ : (Fin d → ℤ) → ℝ := fun k => 2 * π * ∑ i, k i * (x i / L) with hφ
  have hs : Summable n :=
    summable_boseOccupation hβ (lt_boxEnergy hM.le hμ) (summable_exp_box hM hh hβ hL μ)
  have hnn : ∀ k, 0 ≤ n k := fun k => (boseOccupation_pos hβ (lt_boxEnergy hM.le hμ) k).le
  have hc : Summable fun k => (n k : ℂ) * Complex.exp (φ k * Complex.I) := by
    refine Summable.of_norm (hs.congr fun k => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      norm_of_nonneg (hnn k)]
  have hneg : ∀ k, n (-k) = n k := fun k => by
    simp only [hn, boseOccupation, boxEnergy, Pi.neg_apply, Int.cast_neg, neg_sq]
  have hφneg : ∀ k, φ (-k) = -φ k := fun k => by
    simp only [hφ, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]
  have hodd : ∑' k, n k * sin (φ k) = 0 := by
    have h1 := (Equiv.neg (Fin d → ℤ)).tsum_eq fun k => n k * sin (φ k)
    simp only [Equiv.neg_apply, hneg, hφneg, sin_neg, mul_neg, tsum_neg] at h1
    linarith
  have hL' : L ^ d ≠ 0 := pow_ne_zero _ hL
  refine Complex.ext ?_ ?_
  · rw [Complex.re_tsum hc, Complex.ofReal_re, densityMatrix, div_mul_cancel₀ _ hL']
    exact tsum_congr fun k => by
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · rw [Complex.im_tsum hc, Complex.ofReal_im, ← hodd]
    exact tsum_congr fun k => by
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- The ground state and the excited states in the density matrix. -/
private theorem densityMatrix_eq_add (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hL : L ≠ 0)
    (hμ : μ < 0) (x : Fin d → ℝ) :
    densityMatrix d M h β μ L x
      = boseOccupation (boxEnergy M h L) β μ (0 : Fin d → ℤ) / L ^ d
        + (∑' j : ℕ, exp (β * μ) ^ (j + 1)
            * (∏ i, cosTheta ((j + 1) * (π * thermalWavelength M h β ^ 2 / L ^ 2)) (x i / L) - 1))
          / L ^ d := by
  classical
  have ht : 0 < π * thermalWavelength M h β ^ 2 / L ^ 2 := by
    have := thermalWavelength_pos hM hh hβ
    have := pi_pos
    positivity
  set w : (Fin d → ℤ) → ℝ := fun k => cos (2 * π * ∑ i, k i * (x i / L)) with hw
  have hw0 : w 0 = 1 := by simp [hw]
  have hex := hasSum_boseOccupation_excited_mul hM hh hβ hL hμ.le (w := w)
    (fun k => abs_cos_le_one _) (A := fun j => ∏ i, cosTheta
      ((j + 1) * (π * thermalWavelength M h β ^ 2 / L ^ 2)) (x i / L))
    fun j => hasSum_latticeGaussian_cos (mul_pos (by positivity) ht) _
  rw [hw0] at hex
  have hs : Summable fun k => boseOccupation (boxEnergy (d := d) M h L) β μ k * w k := by
    refine Summable.of_norm_bounded
      (summable_boseOccupation hβ (lt_boxEnergy hM.le hμ) (summable_exp_box hM hh hβ hL μ))
      fun k => ?_
    have h0 := (boseOccupation_pos hβ (lt_boxEnergy (h := h) (L := L) hM.le hμ) k).le
    rw [norm_mul, norm_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (abs_cos_le_one _)
  have h1 := hs.sum_add_tsum_subtype_compl {0}
  rw [Finset.sum_singleton, hw0, mul_one] at h1
  rw [hex.tsum_eq, ← add_div, densityMatrix, ← h1]
  congr 2
  exact (Equiv.subtypeEquivRight fun k => by rw [Finset.mem_singleton]).tsum_eq
    fun k : {k : Fin d → ℤ // k ≠ 0} => boseOccupation (boxEnergy M h L) β μ k.1 * w k.1

/-- The `j`-th term of the density matrix, divided by the volume. -/
private theorem tendsto_correlationTerm (hd : d ≠ 0) {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (x : Fin d → ℝ) :
    Tendsto (fun L => (∏ i, cosTheta (u * (π * a ^ 2 / L ^ 2)) (x i / L) - 1) / L ^ d) atTop
      (𝓝 (exp (-(π * ∑ i, x i ^ 2) / (u * a ^ 2)) / (u ^ ((d : ℝ) / 2) * a ^ d))) := by
  have hπ := pi_pos
  set c := π / (u * a ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have h1 := (tendsto_finsetProd Finset.univ fun i _ =>
    tendsto_shifted_gaussian_sum (y := x i) hc0).div_const ((√u * a) ^ d)
  have h2 : Tendsto (fun L : ℝ => 1 / L ^ d) atTop (𝓝 0) :=
    (tendsto_pow_atTop hd).const_div_atTop 1
  have h3 := h1.sub h2
  have hpow : (√u) ^ d = u ^ ((d : ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hu.le]
    congr 1
    ring
  have hexp : ∏ i, exp (-c * x i ^ 2) = exp (-(π * ∑ i, x i ^ 2) / (u * a ^ 2)) := by
    rw [← exp_sum, ← Finset.mul_sum, hc]
    congr 1
    ring
  rw [sub_zero, mul_pow, hpow, hexp] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have ht : 0 < u * (π * a ^ 2 / L ^ 2) := by positivity
  have hs : √(π / (u * (π * a ^ 2 / L ^ 2))) = L / (√u * a) := by
    have e : π / (u * (π * a ^ 2 / L ^ 2)) = (L / a) ^ 2 / u := by
      field_simp
    rw [e, sqrt_div (sq_nonneg _), sqrt_sq (div_nonneg hL.le ha.le), div_div, mul_comm]
  have he : π ^ 2 / (u * (π * a ^ 2 / L ^ 2)) = c * L ^ 2 := by
    rw [hc]
    field_simp
  simp only [cosTheta_eq_poisson ht, hs, he]
  have h4 : L ^ d ≠ 0 := pow_ne_zero _ hL.ne'
  have h6 : (√u * a) ^ d = u ^ ((d : ℝ) / 2) * a ^ d := by rw [mul_pow, hpow]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow,
    h6, sub_div]
  congr 1
  generalize (∏ i, ∑' n : ℤ, exp (-(π * L ^ 2 / (u * a ^ 2)) * ((n : ℝ) - x i / L) ^ 2)) = P
  generalize L ^ d = V at h4 ⊢
  field_simp

variable {ι : Type*} {l : Filter ι} {Ls μs : ι → ℝ}

/-- The excited part of the density matrix tends to the thermal correlation, for chemical potentials
that may depend on the side of the box. -/
private theorem tendsto_excitedMatrix (hd : d ≠ 0) (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hL : Tendsto Ls l atTop) (hμs : ∀ᶠ i in l, μs i ≤ 0) (hμ : Tendsto μs l (𝓝 μ))
    (hcase : 2 < d ∨ μ < 0) (x : Fin d → ℝ) :
    Tendsto (fun n => (∑' j : ℕ, exp (β * μs n) ^ (j + 1)
        * (∏ i, cosTheta ((j + 1) * (π * thermalWavelength M h β ^ 2 / Ls n ^ 2)) (x i / Ls n)
          - 1)) / Ls n ^ d) l (𝓝 (thermalCorrelation d M h β μ x)) := by
  have hw : 0 < thermalWavelength M h β := thermalWavelength_pos hM hh hβ
  have hπ := pi_pos
  -- the bound is the one for the density
  obtain ⟨B, hB, hbound⟩ : ∃ B : ℕ → ℝ, Summable B ∧ ∀ᶠ n in l, ∀ j : ℕ,
      exp (β * μs n) ^ (j + 1) * ((latticeTheta
        ((j + 1) * (π * thermalWavelength M h β ^ 2 / Ls n ^ 2)) ^ d - 1) / Ls n ^ d) ≤ B j :=
    exists_summable_bound_excitedTerm hM hh hβ hL hμs hμ hcase
  set a := thermalWavelength M h β
  rw [thermalCorrelation, ← tsum_div_const]
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := l)
    (f := fun n (j : ℕ) => exp (β * μs n) ^ (j + 1)
      * ((∏ i, cosTheta ((j + 1) * (π * a ^ 2 / Ls n ^ 2)) (x i / Ls n) - 1) / Ls n ^ d))
    (g := fun j : ℕ => exp (β * μ) ^ (j + 1) / ((j : ℝ) + 1) ^ ((d : ℝ) / 2)
      * exp (-(π * ∑ i, x i ^ 2) / (((j : ℝ) + 1) * a ^ 2)) / a ^ d)
    (bound := B) hB (fun j => ?_) ?_
  · refine hlim.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← tsum_div_const]
    exact tsum_congr fun j => (mul_div_assoc _ _ _).symm
  · have h1 := ((continuous_exp.tendsto _).comp (hμ.const_mul β)).pow (j + 1)
    have h2 := (tendsto_correlationTerm hd hw (by positivity : (0 : ℝ) < j + 1) x).comp hL
    have h3 := h1.mul h2
    have e : exp (β * μ) ^ (j + 1)
          * (exp (-(π * ∑ i, x i ^ 2) / (((j : ℝ) + 1) * a ^ 2))
            / (((j : ℝ) + 1) ^ ((d : ℝ) / 2) * a ^ d))
        = exp (β * μ) ^ (j + 1) / ((j : ℝ) + 1) ^ ((d : ℝ) / 2)
          * exp (-(π * ∑ i, x i ^ 2) / (((j : ℝ) + 1) * a ^ 2)) / a ^ d := by ring
    rwa [e] at h3
  · filter_upwards [hbound, hL.eventually_gt_atTop 0] with n hn hLn j
    have ht : 0 < ((j : ℝ) + 1) * (π * a ^ 2 / Ls n ^ 2) := by positivity
    rw [norm_mul, norm_of_nonneg (pow_nonneg (exp_pos _).le _), norm_div,
      norm_of_nonneg (pow_nonneg hLn.le d)]
    refine le_trans ?_ (hn j)
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (pow_nonneg hLn.le d))
      (pow_nonneg (exp_pos _).le _)
    exact norm_prod_cosTheta_sub_one_le ht _

/-- **Off-diagonal long-range order**: above the critical density, in `d ≥ 3` dimensions, the
density matrix of a large box is the condensate density plus the thermal correlation at `μ = 0`. -/
theorem tendsto_densityMatrix (hd : 2 < d) (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hρ : 0 < ρ)
    (hL : Tendsto Ls l atTop)
    (hμs : ∀ᶠ i in l, μs i < 0 ∧ boxDensity d M h β (μs i) (Ls i) = ρ)
    (hc : criticalDensity d M h β ≤ ρ) (x : Fin d → ℝ) :
    Tendsto (fun i => densityMatrix d M h β (μs i) (Ls i) x) l
      (𝓝 (ρ - criticalDensity d M h β + thermalCorrelation d M h β 0 x)) := by
  have h0 := tendsto_chemicalPotential_zero hd hM hh hβ hL hμs hc
  have h1 := tendsto_condensateDensity hd hM hh hβ hρ hL hμs
  rw [max_eq_left (sub_nonneg.mpr hc)] at h1
  have h2 := tendsto_excitedMatrix (d := d) (by omega) hM hh hβ hL (hμs.mono fun i hi => hi.1.le)
    h0 (Or.inl hd) x
  refine (h1.add h2).congr' ?_
  filter_upwards [hμs, hL.eventually_gt_atTop 0] with i hi hLi
  exact (densityMatrix_eq_add hM hh hβ hLi.ne' hi.1 x).symm

/-- Below the critical density, and in one and two dimensions, the density matrix of a large box is
the thermal correlation alone. -/
theorem tendsto_densityMatrix_of_lt (hd : d ≠ 0) (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hL : Tendsto Ls l atTop)
    (hμs : ∀ᶠ i in l, μs i < 0 ∧ boxDensity d M h β (μs i) (Ls i) = ρ) (hμ : μ < 0)
    (hρ : limitDensity d M h β μ = ρ) (x : Fin d → ℝ) :
    Tendsto (fun i => densityMatrix d M h β (μs i) (Ls i) x) l
      (𝓝 (thermalCorrelation d M h β μ x)) := by
  have h0 := tendsto_chemicalPotential hd hM hh hβ hL hμs hμ hρ
  have h2 := tendsto_excitedMatrix hd hM hh hβ hL (hμs.mono fun i hi => hi.1.le) h0 (Or.inr hμ) x
  have h1 : Tendsto (fun i => boseOccupation (boxEnergy M h (Ls i)) β (μs i) (0 : Fin d → ℤ)
      / Ls i ^ d) l (𝓝 0) := by
    simp only [boseOccupation_box_zero]
    have h3 : Tendsto (fun i => 1 / (exp (-(β * μs i)) - 1)) l (𝓝 (1 / (exp (-(β * μ)) - 1))) := by
      refine tendsto_const_nhds.div
        (((continuous_exp.tendsto _).comp (h0.const_mul β).neg).sub_const 1) ?_
      exact (sub_pos.mpr (one_lt_exp_iff.mpr
        (neg_pos.mpr (mul_neg_of_pos_of_neg hβ hμ)))).ne'
    exact h3.div_atTop ((tendsto_pow_atTop hd).comp hL)
  rw [← zero_add (thermalCorrelation d M h β μ x)]
  refine (h1.add h2).congr' ?_
  filter_upwards [hμs, hL.eventually_gt_atTop 0] with i hi hLi
  exact (densityMatrix_eq_add hM hh hβ hLi.ne' hi.1 x).symm

/-- **The thermal correlation vanishes at large separations.** -/
theorem tendsto_thermalCorrelation (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hμ : μ ≤ 0)
    (hcase : 2 < d ∨ μ < 0) :
    Tendsto (thermalCorrelation d M h β μ) (cobounded (Fin d → ℝ)) (𝓝 0) := by
  have hw : 0 < thermalWavelength M h β := thermalWavelength_pos hM hh hβ
  set a := thermalWavelength M h β with ha
  have hsum : Summable fun j : ℕ => exp (β * μ) ^ (j + 1) / ((j : ℝ) + 1) ^ ((d : ℝ) / 2) := by
    rcases hcase with hd | hμ0
    · have hs : 1 < (d : ℝ) / 2 := by
        have : (2 : ℝ) < d := by exact_mod_cast hd
        linarith
      exact summable_boseFunction_of_one_lt hs (exp_pos _).le
        (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hμ))
    · exact summable_boseFunction (by positivity) (exp_pos _).le
        (exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hβ hμ0))
  have hx : Tendsto (fun x : Fin d → ℝ => ∑ i, x i ^ 2) (cobounded (Fin d → ℝ)) atTop := by
    refine tendsto_atTop_mono (fun x => ?_)
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop)
    have h0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mpr ?_ |>.trans_eq (sq_sqrt h0)
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
    rw [norm_eq_abs, ← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := cobounded (Fin d → ℝ))
    (f := fun x (j : ℕ) => exp (β * μ) ^ (j + 1) / ((j : ℝ) + 1) ^ ((d : ℝ) / 2)
      * exp (-(π * ∑ i, x i ^ 2) / (((j : ℝ) + 1) * a ^ 2)))
    (g := fun _ => 0) (bound := fun j : ℕ => exp (β * μ) ^ (j + 1) / ((j : ℝ) + 1) ^ ((d : ℝ) / 2))
    hsum (fun j => ?_) (Eventually.of_forall fun x j => ?_)
  · rw [tsum_zero] at hlim
    have h := hlim.div_const (a ^ d)
    rwa [zero_div] at h
  · have hu : 0 < ((j : ℝ) + 1) * a ^ 2 := by positivity
    have h1 := tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (hx.const_mul_atTop pi_pos)).atBot_div_const hu)
    have h2 := h1.const_mul (exp (β * μ) ^ (j + 1) / ((j : ℝ) + 1) ^ ((d : ℝ) / 2))
    rwa [mul_zero] at h2
  · have h0 : 0 ≤ exp (β * μ) ^ (j + 1) / ((j : ℝ) + 1) ^ ((d : ℝ) / 2) :=
      div_nonneg (pow_nonneg (exp_pos _).le _) (rpow_nonneg (by positivity) _)
    rw [norm_mul, norm_of_nonneg h0, norm_of_nonneg (exp_pos _).le]
    refine mul_le_of_le_one_right h0 (exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg pi_pos.le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (mul_nonneg (by positivity) (sq_nonneg _))

end PhysicsMath.StatisticalMechanics.IdealGases
