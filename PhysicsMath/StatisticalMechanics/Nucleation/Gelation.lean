module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import PhysicsMath.StatisticalMechanics.Nucleation.Coagulation

/-!
# Gelation

Smoluchowski's equations with the kernel `K_ij = i j`: every unit of a cluster can bind.

## Physical assumptions
The equations of `Coagulation` with the product kernel (an input). The results are exact within
these equations. Beyond `t = 1` they would have to be changed to describe the interaction with the
gel; here only the equations as written are considered.

## Main definitions
- `productKernel`, `HasBoundedThirdMoment`

## Main results
- `gelation`: **a solution with a bounded third moment exists at most until `t = 1`**: the mass is
  `1` and `∑ k² n_k = 1/(1−t)`

The explicit solution, which shows that the assumptions can be satisfied up to `t = 1`, is in
`GelationSolution`.

## Not covered
Existence and uniqueness of solutions in general; the behaviour after gelation.

## References
- M. von Smoluchowski, *Drei Vorträge über Diffusion, Brownsche Bewegung und Koagulation von
  Kolloidteilchen*, Phys. Z. 17, 557 (1916)
- J. B. McLeod, *On an infinite set of non-linear differential equations*, Q. J. Math. 13, 119
  (1962)
-/

@[expose] public section

open Finset Set MeasureTheory
open scoped ENNReal

namespace PhysicsMath.StatisticalMechanics.Nucleation

/-- The product kernel `K_ij = i j`. -/
def productKernel (i j : ℕ) : ℝ := i * j

/-- The third moment `∑ k³ |n_k|` is bounded on every interval `[0, τ]`, `τ < T`. -/
def HasBoundedThirdMoment (n : ℕ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ τ < T, ∃ C, ∀ t ∈ Icc 0 τ, Summable (fun k : ℕ => (k : ℝ) ^ 3 * |n k t|) ∧
    ∑' k : ℕ, (k : ℝ) ^ 3 * |n k t| ≤ C

/-! ## The moments -/

private theorem summable_moment {a : ℕ → ℝ} (ha : Summable fun k : ℕ => (k : ℝ) ^ 3 * |a k|)
    (h0 : a 0 = 0) {p : ℕ} (hp : p ≤ 3) :
    (Summable fun k : ℕ => (k : ℝ) ^ p * a k) ∧
      ∀ k : ℕ, |(k : ℝ) ^ p * a k| ≤ (k : ℝ) ^ 3 * |a k| := by
  have hle : ∀ k : ℕ, |(k : ℝ) ^ p * a k| ≤ (k : ℝ) ^ 3 * |a k| := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [h0]
    rw [abs_mul, abs_pow, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (Nat.one_le_cast.2 hk) hp) (abs_nonneg _)
  exact ⟨Summable.of_norm_bounded ha hle, hle⟩

private theorem hasSum_antidiagonal {g : ℕ × ℕ → ℝ} (hg : Summable g) :
    HasSum (fun k => ∑ p ∈ antidiagonal k, g p) (∑' p, g p) := by
  have h := (Equiv.hasSum_iff HasAntidiagonal.sigmaAntidiagonalEquivProd (f := g)).2 hg.hasSum
  refine h.sigma fun k => ?_
  rw [← sum_attach (antidiagonal k) g]
  exact hasSum_fintype _

/-- The sum `∑_k k^p` times the rate of change of `n_k`, for `p = 1, 2`. -/
private theorem hasSum_moment_rate {a : ℕ → ℝ} {C : ℝ}
    (ha : Summable fun k : ℕ => (k : ℝ) ^ 3 * |a k|)
    (haC : ∑' k : ℕ, (k : ℝ) ^ 3 * |a k| ≤ C) (h0 : a 0 = 0) {p : ℕ} (hp1 : 1 ≤ p)
    (hp : p ≤ 2) :
    HasSum (fun k : ℕ => (k : ℝ) ^ p * coagulationRate productKernel a k)
        ((∑' q : ℕ × ℕ, ((q.1 + q.2 : ℕ) : ℝ) ^ p * (productKernel q.1 q.2 * a q.1 * a q.2)) / 2
          - (∑' k : ℕ, (k : ℝ) ^ (p + 1) * a k) * ∑' j : ℕ, (j : ℝ) * a j) ∧
      (Summable fun k : ℕ => |(k : ℝ) ^ p * coagulationRate productKernel a k|) ∧
      ∑' k : ℕ, |(k : ℝ) ^ p * coagulationRate productKernel a k| ≤ 3 * C ^ 2 := by
  set b := fun k : ℕ => (k : ℝ) ^ 3 * |a k| with hb
  have hb0 : ∀ k, 0 ≤ b k := fun k => mul_nonneg (pow_nonneg (Nat.cast_nonneg k) 3) (abs_nonneg _)
  set g := fun q : ℕ × ℕ =>
    ((q.1 + q.2 : ℕ) : ℝ) ^ p * (productKernel q.1 q.2 * a q.1 * a q.2) with hg
  have hbb : Summable fun q : ℕ × ℕ => b q.1 * b q.2 := ha.mul_of_nonneg ha hb0 hb0
  have hbbsum : ∑' q : ℕ × ℕ, b q.1 * b q.2 ≤ C ^ 2 := by
    rw [← ha.tsum_mul_tsum ha hbb, sq]
    exact mul_le_mul haC haC (tsum_nonneg hb0) ((tsum_nonneg hb0).trans haC)
  have hgle : ∀ q, |g q| ≤ 4 * (b q.1 * b q.2) := by
    rintro ⟨i, j⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa [hg, productKernel, h0] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (mul_nonneg (hb0 0) (hb0 j))
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa [hg, productKernel, h0] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (mul_nonneg (hb0 i) (hb0 0))
    have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.2 hi
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 hj
    have hsum : ((i + j : ℕ) : ℝ) ≤ 2 * (i * j) := by
      push_cast
      nlinarith
    have hpow : ((i + j : ℕ) : ℝ) ^ p ≤ 4 * (i * j) ^ 2 := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hsum p).trans ?_
      rw [mul_pow]
      exact mul_le_mul ((pow_le_pow_right₀ one_le_two hp).trans_eq (by norm_num))
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hi1 hj1) hp)
        (by positivity) (by norm_num)
    simp only [hg, hb, productKernel, abs_mul, abs_pow, Nat.abs_cast]
    have := mul_le_mul_of_nonneg_right hpow
      (show (0 : ℝ) ≤ i * j * |a i| * |a j| by positivity)
    exact this.trans_eq (by ring)
  have hgs : Summable g := Summable.of_norm_bounded (hbb.mul_left 4) hgle
  have hgabs : Summable fun q => |g q| := hgs.abs
  have hgsum : ∑' q, |g q| ≤ 4 * C ^ 2 := by
    refine (hgabs.tsum_le_tsum hgle (hbb.mul_left 4)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hbbsum (by norm_num)
  have h1 := summable_moment ha h0 (p := 1) (by omega)
  have hp' := summable_moment ha h0 (p := p + 1) (by omega)
  simp only [pow_one] at h1
  set M1 := ∑' j : ℕ, (j : ℝ) * a j with hM1
  have hloss : ∀ k : ℕ, (∑' j, productKernel k j * a j) = k * M1 := fun k => by
    rw [hM1, ← tsum_mul_left]
    exact tsum_congr fun j => mul_assoc _ _ _
  have hterm : ∀ k : ℕ, (k : ℝ) ^ p * coagulationRate productKernel a k
      = (∑ q ∈ antidiagonal k, g q) / 2 - (k : ℝ) ^ (p + 1) * a k * M1 := by
    intro k
    have e : ∑ q ∈ antidiagonal k, g q
        = (k : ℝ) ^ p * ∑ q ∈ antidiagonal k, productKernel q.1 q.2 * a q.1 * a q.2 := by
      rw [mul_sum]
      refine sum_congr rfl fun q hq => ?_
      rw [hg]
      simp only [mem_antidiagonal.1 hq]
    rw [coagulationRate, hloss, e, pow_succ]
    ring
  have hsum := ((hasSum_antidiagonal hgs).div_const 2).sub (hp'.1.hasSum.mul_right M1)
  refine ⟨hsum.congr_fun hterm, ?_⟩
  -- the absolute values
  have hbound : ∀ k : ℕ, |(k : ℝ) ^ p * coagulationRate productKernel a k|
      ≤ (∑ q ∈ antidiagonal k, |g q|) / 2 + b k * |M1| := by
    intro k
    rw [hterm]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_two]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) two_pos.le
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hp'.2 k) (abs_nonneg _)
  have hmaj := ((hasSum_antidiagonal hgabs).div_const 2).add (ha.hasSum.mul_right |M1|)
  have habs : Summable fun k : ℕ => |(k : ℝ) ^ p * coagulationRate productKernel a k| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbound hmaj.summable
  have hM1abs : |M1| ≤ C := by
    refine (norm_tsum_le_tsum_norm h1.1.norm).trans (le_trans ?_ haC)
    exact h1.1.norm.tsum_le_tsum h1.2 ha
  refine ⟨habs, (habs.tsum_le_tsum hbound hmaj.summable).trans ?_⟩
  rw [hmaj.tsum_eq]
  have hC0 : 0 ≤ C := (tsum_nonneg hb0).trans haC
  have := mul_le_mul haC hM1abs (abs_nonneg _) hC0
  nlinarith

/-- **Gelation**: a solution of the equations with the kernel `i j` that starts from monomers and
has a bounded third moment has the mass `1` and `∑ k² n_k = 1/(1 − t)`; hence `T ≤ 1`. -/
theorem gelation {n : ℕ → ℝ → ℝ} {T : ℝ}
    (h : IsSmoluchowskiSolution productKernel n (Ico 0 T))
    (hinit : ∀ k, n k 0 = if k = 1 then 1 else 0) (hM : HasBoundedThirdMoment n T) :
    (∀ t ∈ Ico 0 T, HasSum (fun k : ℕ => k * n k t) 1 ∧
      HasSum (fun k : ℕ => (k : ℝ) ^ 2 * n k t) (1 / (1 - t))) ∧ T ≤ 1 := by
  -- everything on an interval `[0, τ]`
  have key : ∀ τ ∈ Ico 0 T, τ < 1 ∧ HasSum (fun k : ℕ => k * n k τ) 1 ∧
      HasSum (fun k : ℕ => (k : ℝ) ^ 2 * n k τ) (1 / (1 - τ)) := by
    intro τ hτ
    obtain ⟨C, hC⟩ := hM τ hτ.2
    have hsub : Icc 0 τ ⊆ Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hτ.2⟩
    set M : ℕ → ℝ → ℝ := fun p t => ∑' k : ℕ, (k : ℝ) ^ p * n k t with hMdef
    have hsm : ∀ t ∈ Icc 0 τ, ∀ p ≤ 3, Summable fun k : ℕ => (k : ℝ) ^ p * n k t :=
      fun t ht p hp => (summable_moment (hC t ht).1 (h.zero t) hp).1
    set r : ℕ → ℝ → ℝ := fun k t => coagulationRate productKernel (fun j => n j t) k with hr
    have hcont : ∀ k, ContinuousOn (n k) (Icc 0 τ) := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [show n 0 = fun _ => 0 from funext h.zero]
        exact continuousOn_const
      exact fun t ht => ((h.hasDerivAt k hk t (hsub ht)).mono hsub).continuousWithinAt
    have hderiv : ∀ k, 1 ≤ k → ∀ t ∈ Ioo 0 τ, HasDerivAt (n k) (r k t) t := by
      intro k hk t ht
      exact (h.hasDerivAt k hk t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Ico_mem_nhds ht.1 (ht.2.trans hτ.2))
    -- the integral form of the moments `p = 1, 2`
    have hint : ∀ p : ℕ, 1 ≤ p → p ≤ 2 → ∀ t ∈ Icc 0 τ,
        M p t = M p 0 + ∫ s in (0 : ℝ)..t, ∑' k : ℕ, (k : ℝ) ^ p * r k s ∧
          IntervalIntegrable (fun s => ∑' k : ℕ, (k : ℝ) ^ p * r k s) volume 0 t := by
      intro p hp1 hp2 t ht
      have ht0 : (0 : ℝ) ≤ t := ht.1
      set μ := volume.restrict (Ioo (0 : ℝ) t) with hμ
      have htτ : Ioo 0 t ⊆ Ioo 0 τ := Ioo_subset_Ioo_right ht.2
      have hae : ∀ᵐ s ∂μ, s ∈ Ioo 0 τ := (ae_restrict_mem measurableSet_Ioo).mono
        fun s hs => htτ hs
      -- the rates are measurable
      have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun s => (k : ℝ) ^ p * r k s) μ := by
        intro k
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have : (fun s => ((0 : ℕ) : ℝ) ^ p * r 0 s) = fun _ => 0 :=
            funext fun s => by rw [Nat.cast_zero, zero_pow (by omega), zero_mul]
          rw [this]
          exact aestronglyMeasurable_const
        refine ((aestronglyMeasurable_deriv (n k) μ).congr ?_).const_mul _
        filter_upwards [hae] with s hs using (hderiv k hk s hs).deriv
      have habs : ∀ᵐ s ∂μ, (Summable fun k : ℕ => ‖(k : ℝ) ^ p * r k s‖) ∧
          ∑' k : ℕ, ‖(k : ℝ) ^ p * r k s‖ ≤ 3 * C ^ 2 := by
        filter_upwards [hae] with s hs
        have hsI := Ioo_subset_Icc_self hs
        exact (hasSum_moment_rate (hC s hsI).1 (hC s hsI).2 (h.zero s) hp1 hp2).2
      have hfin : ∑' k : ℕ, ∫⁻ s, ‖(k : ℝ) ^ p * r k s‖ₑ ∂μ ≠ ∞ := by
        rw [← lintegral_tsum fun k => (hmeas k).eNorm]
        have : IsFiniteMeasure μ := by
          rw [hμ]
          infer_instance
        refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top μ univ)) ((lintegral_mono_ae (g := fun _ => ENNReal.ofReal (3 * C ^ 2))
            ?_).trans_eq (lintegral_const _))
        filter_upwards [habs] with s hs
        simp_rw [← ofReal_norm]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs.1]
        exact ENNReal.ofReal_le_ofReal hs.2
      -- each term is integrable
      have hr_int : ∀ k : ℕ, ∫ s in (0 : ℝ)..t, (k : ℝ) ^ p * r k s
          = (k : ℝ) ^ p * n k t - (k : ℝ) ^ p * n k 0 ∧
            IntervalIntegrable (fun s => (k : ℝ) ^ p * r k s) volume 0 t := by
        intro k
        have hi : IntervalIntegrable (fun s => (k : ℝ) ^ p * r k s) volume 0 t := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht0]
          refine ⟨hmeas k, ?_⟩
          exact (ne_top_of_tsum_ne_top hfin k).lt_top
        refine ⟨?_, hi⟩
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [zero_pow (by omega : p ≠ 0)]
        rw [← mul_sub, intervalIntegral.integral_const_mul]
        have hk0 : ((k : ℝ) ^ p) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hk.ne')
        have hi' : IntervalIntegrable (r k) volume 0 t := by
          have := hi.const_mul ((k : ℝ) ^ p)⁻¹
          simpa only [inv_mul_cancel_left₀ hk0] using this
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0
          ((hcont k).mono (Icc_subset_Icc_right ht.2)) (fun s hs => hderiv k hk s (htτ hs)) hi']
      have hsumint : HasSum (fun k : ℕ => ∫ s in (0 : ℝ)..t, (k : ℝ) ^ p * r k s)
          (∫ s in (0 : ℝ)..t, ∑' k : ℕ, (k : ℝ) ^ p * r k s) := by
        simp_rw [intervalIntegral.integral_of_le ht0, integral_Ioc_eq_integral_Ioo, ← hμ]
        rw [integral_tsum hmeas hfin]
        refine (Summable.of_norm_bounded
          (g := fun k : ℕ => (∫⁻ s, ‖(k : ℝ) ^ p * r k s‖ₑ ∂μ).toReal)
          (ENNReal.summable_toReal hfin) fun k => ?_).hasSum
        rw [← toReal_eNorm]
        exact ENNReal.toReal_mono (ne_top_of_tsum_ne_top hfin k)
          (eNorm_integral_le_lintegral_eNorm _)
      have h0I : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.1⟩
      have hdiff := (hsm t ht p (by omega)).hasSum.sub (hsm 0 h0I p (by omega)).hasSum
      have := hsumint.unique (hdiff.congr_fun fun k => (hr_int k).1)
      refine ⟨by rw [this]; simp only [hMdef]; ring, ?_⟩
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht0]
      refine Integrable.of_bound (C := 3 * C ^ 2) ?_ ?_
      · refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
          (f := fun N s => ∑ k ∈ range N, (k : ℝ) ^ p * r k s)
          (fun N => Finset.aestronglyMeasurable_fun_sum _ fun k _ => hmeas k) ?_
        filter_upwards [habs] with s hs
        exact hs.1.of_norm.hasSum.tendsto_sum_nat
      · filter_upwards [habs] with s hs
        exact (norm_tsum_le_tsum_norm hs.1).trans hs.2
    -- the values of the sum of the rates
    have hrate : ∀ p : ℕ, 1 ≤ p → p ≤ 2 → ∀ s ∈ Icc 0 τ, ∑' k : ℕ, (k : ℝ) ^ p * r k s
        = (∑' q : ℕ × ℕ, ((q.1 + q.2 : ℕ) : ℝ) ^ p * (productKernel q.1 q.2 * n q.1 s * n q.2 s))
          / 2 - M (p + 1) s * M 1 s := by
      intro p hp1 hp2 s hs
      have := (hasSum_moment_rate (hC s hs).1 (hC s hs).2 (h.zero s) hp1 hp2).1.tsum_eq
      rw [hr]
      simp only [hMdef, pow_one]
      exact this
    have hprod : ∀ s ∈ Icc 0 τ, ∀ a b : ℕ, a ≤ 3 → b ≤ 3 →
        HasSum (fun q : ℕ × ℕ => ((q.1 : ℝ) ^ a * n q.1 s) * ((q.2 : ℝ) ^ b * n q.2 s))
          (M a s * M b s) := by
      intro s hs a b ha hb
      have h1 := hsm s hs a ha
      have h2 := hsm s hs b hb
      exact h1.hasSum.mul h2.hasSum (summable_mul_of_summable_norm h1.norm h2.norm)
    -- the first moment is conserved
    have hM1 : ∀ t ∈ Icc 0 τ, M 1 t = 1 := by
      intro t ht
      have h0 : M 1 0 = 1 := by
        refine (tsum_eq_single 1 fun k hk => ?_).trans (by simp [hinit])
        rw [hinit, ite_eq_right hk, mul_zero]
      have hz : ∀ s ∈ Icc 0 τ, ∑' k : ℕ, (k : ℝ) ^ 1 * r k s = 0 := by
        intro s hs
        rw [hrate 1 le_rfl one_le_two s hs]
        have hsum := (hprod s hs 2 1 (by omega) (by omega)).add
          (hprod s hs 1 2 (by omega) (by omega))
        have e := (hsum.congr_fun (g := fun q : ℕ × ℕ => ((q.1 + q.2 : ℕ) : ℝ) ^ 1
            * (productKernel q.1 q.2 * n q.1 s * n q.2 s)) fun q => by
          simp only [productKernel]
          push_cast
          ring).tsum_eq
        rw [e]
        ring
      rw [(hint 1 le_rfl one_le_two t ht).1, h0, add_eq_left]
      refine intervalIntegral.integral_zero_ae (.of_forall fun s hs => hz s ?_)
      rw [uIoc_of_le ht.1] at hs
      exact ⟨hs.1.le, hs.2.trans ht.2⟩
    -- the second moment obeys `M₂' = M₂²`
    have hM2 : ∀ t ∈ Icc 0 τ, M 2 t = 1 + ∫ s in (0 : ℝ)..t, M 2 s ^ 2 := by
      intro t ht
      have h0 : M 2 0 = 1 := by
        refine (tsum_eq_single 1 fun k hk => ?_).trans (by simp [hinit])
        rw [hinit, ite_eq_right hk, mul_zero]
      rw [(hint 2 one_le_two le_rfl t ht).1, h0]
      refine congrArg (1 + ·) (intervalIntegral.integral_congr fun s hs => ?_)
      rw [uIcc_of_le ht.1] at hs
      have hsI : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
      rw [hrate 2 one_le_two le_rfl s hsI, show 2 + 1 = 3 from rfl]
      have hsum := ((hprod s hsI 3 1 (by omega) (by omega)).add
        ((hprod s hsI 2 2 (by omega) (by omega)).mul_left 2)).add
          (hprod s hsI 1 3 (by omega) (by omega))
      have e := (hsum.congr_fun (g := fun q : ℕ × ℕ => ((q.1 + q.2 : ℕ) : ℝ) ^ 2
          * (productKernel q.1 q.2 * n q.1 s * n q.2 s)) fun q => by
        simp only [productKernel]
        push_cast
        ring).tsum_eq
      rw [e, hM1 s hsI]
      ring
    have hτI : τ ∈ Icc 0 τ := ⟨hτ.1, le_rfl⟩
    have h0I : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.1⟩
    -- solving `M₂' = M₂²`
    have hge : ∀ t ∈ Icc 0 τ, 1 ≤ M 2 t := fun t ht => by
      rw [hM2 t ht]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _)
    have hc : ContinuousOn (M 2) (Icc 0 τ) := by
      have hi : IntegrableOn (fun s => ∑' k : ℕ, (k : ℝ) ^ 2 * r k s) (uIcc 0 τ) volume := by
        have := (hint 2 one_le_two le_rfl τ hτI).2
        rwa [intervalIntegrable_iff', ] at this
      have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := τ) hi
      rw [uIcc_of_le hτ.1] at this
      exact (continuousOn_const.add this).congr fun t ht => (hint 2 one_le_two le_rfl t ht).1
    have hd : ∀ t ∈ Ioo 0 τ, HasDerivAt (M 2) (M 2 t ^ 2) t := by
      intro t ht
      have hc2 : ContinuousOn (fun s => M 2 s ^ 2) (Ioo 0 τ) :=
        (hc.mono Ioo_subset_Icc_self).pow 2
      have hi : IntervalIntegrable (fun s => M 2 s ^ 2) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.1.le]
        exact (hc.mono (Icc_subset_Icc_right ht.2.le)).pow 2
      refine ((intervalIntegral.integral_hasDerivAt_right hi
        (hc2.stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hc2.continuousAt (isOpen_Ioo.mem_nhds ht))).const_add 1).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hM2 s (Ioo_subset_Icc_self hs)
    have hinv : (M 2 τ)⁻¹ = 1 - τ := by
      have hne : ∀ t ∈ Icc 0 τ, M 2 t ≠ 0 := fun t ht => (one_pos.trans_le (hge t ht)).ne'
      have hF : ∀ t ∈ Icc 0 τ, (M 2 t)⁻¹ + t = (M 2 0)⁻¹ + 0 := by
        refine constant_of_has_deriv_right_zero (f := fun t => (M 2 t)⁻¹ + t)
          ((hc.inv₀ hne).add continuousOn_id) fun t ht => ?_
        rcases ht.1.eq_or_lt with rfl | ht0
        · -- the derivative at the start, from the right
          have hτ0 : (0 : ℝ) < τ := ht.2
          have h2 : HasDerivWithinAt (M 2) (M 2 0 ^ 2) (Ici 0) 0 := by
            refine hasDerivWithinAt_Ici_of_tendsto_deriv
              (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
              ((hc 0 h0I).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hτ0) ?_
            have hlim : Filter.Tendsto (fun s => M 2 s ^ 2) (nhdsWithin 0 (Ioi 0))
                (nhds (M 2 0 ^ 2)) := by
              refine Filter.Tendsto.pow ?_ 2
              refine (hc 0 h0I).tendsto.mono_left ?_
              rw [← nhdsWithin_Ioo_eq_nhdsGT hτ0]
              exact nhdsWithin_mono 0 Ioo_subset_Icc_self
            refine hlim.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT hτ0] with s hs using (hd s hs).deriv.symm
          refine ((h2.inv (hne 0 h0I)).add (hasDerivWithinAt_id 0 _)).congr_deriv ?_
          have := hne 0 h0I
          field_simp
          ring
        · have htI : t ∈ Ioo 0 τ := ⟨ht0, ht.2⟩
          have := hne t (Ioo_subset_Icc_self htI)
          refine (((hd t htI).inv this).add (hasDerivAt_id t)).hasDerivWithinAt.congr_deriv ?_
          field_simp
          ring
      have h0 : M 2 0 = 1 := by
        rw [hM2 0 h0I, intervalIntegral.integral_same, add_zero]
      have := hF τ hτI
      rw [h0, inv_one, add_zero] at this
      linarith
    have hpos : 0 < M 2 τ := one_pos.trans_le (hge τ hτI)
    refine ⟨by have := inv_pos.2 hpos; linarith, ?_, ?_⟩
    · have := (hsm τ hτI 1 (by omega)).hasSum
      have e : ∑' k : ℕ, (k : ℝ) ^ 1 * n k τ = 1 := hM1 τ hτI
      rw [e] at this
      simpa only [pow_one] using this
    · have := (hsm τ hτI 2 (by omega)).hasSum
      have e : ∑' k : ℕ, (k : ℝ) ^ 2 * n k τ = 1 / (1 - τ) := by
        rw [← hinv, one_div, inv_inv]
      rwa [e] at this
  refine ⟨fun t ht => (key t ht).2, ?_⟩
  by_contra hT
  exact lt_irrefl (1 : ℝ) (key 1 ⟨zero_le_one, not_le.1 hT⟩).1

end PhysicsMath.StatisticalMechanics.Nucleation
