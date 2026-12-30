module

public import Mathlib.MeasureTheory.Group.Integral
public import PhysicsMath.Mathematics.ProductBounds
public import PhysicsMath.StatisticalMechanics.Fluids.GrandCanonical

/-!
# The second virial coefficient of a repulsive gas, with an error bound

Particles with a repulsive pair interaction, `0 ≤ e = exp (-β u) ≤ 1`, in a region `Λ` of finite
volume `V`, at fugacity `z`. With Mayer's function `f = e - 1` and `C = ∫ |f|`, which does not
depend on the volume, the density and the pressure agree with their expansions to second order,
with errors of third order **with the same constant in every volume**. Everything is exact.

The space `X` is any group with a measure that is invariant under translations and reflections,
such as `ℝ^d` with its volume.

## Physical assumptions
- A repulsive pair interaction with integrable `f` (inputs that describe the system).
- The pressure of a region is defined by `p V/T = log Ξ` (see `GrandCanonical.lean`).

## Main definitions
- `mayerIntegral`: `C = ∫ |f|`
- `clusterIntegral`: Mayer's integral `b₂(Λ) = (1/2V) ∫∫_{Λ²} f`; the second virial coefficient of
  the region is `-b₂(Λ)`

## Main results
- `density_mem_Icc`, `pairDensity_le`: `0 ≤ ρ(x) ≤ z` and `0 ≤ ρ₂(x, y) ≤ z² e(x - y)`
- `density_expansion`: `ρ(x) = z - z² ∫_Λ |f(x - y)| dy + r` with `0 ≤ r ≤ (3/2) C² z³`

The mean density, the pressure and the virial equation follow in `VirialEquation.lean`.

## Not covered
Higher virial coefficients, convergence of the expansion, interactions with an attractive part.

## References
- J. E. Mayer, *The Statistical Mechanics of Condensing Systems. I*, J. Chem. Phys. **5**, 67
  (1937)
- J. Groeneveld, *Two theorems on classical many-particle systems*, Phys. Lett. **3**, 50 (1962)
-/

@[expose] public section

open MeasureTheory Finset Real Set PhysicsMath.Mathematics
open scoped Nat

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {X : Type*} [AddCommGroup X] [MeasureSpace X] {e : X → ℝ} {z : ℝ} {Λ : Set X}

/-- `C = ∫ |e - 1|`, the integral of Mayer's function. -/
noncomputable def mayerIntegral (e : X → ℝ) : ℝ :=
  ∫ t, |e t - 1|

/-- **Mayer's cluster integral** of two particles in the region `Λ`:
`b₂(Λ) = (1/2V) ∫∫_{Λ²} (e(x - y) - 1)`. The second virial coefficient of the region is `-b₂(Λ)`. -/
noncomputable def clusterIntegral (e : X → ℝ) (Λ : Set X) : ℝ :=
  (∫ x in Λ, ∫ y in Λ, (e (x - y) - 1)) / (2 * volume.real Λ)

/-- A repulsive pair interaction with a short range: `0 ≤ e ≤ 1`, and `e - 1` is integrable. -/
structure IsRepulsive (e : X → ℝ) : Prop where
  measurable : Measurable e
  nonneg : ∀ t, 0 ≤ e t
  le_one : ∀ t, e t ≤ 1
  even : ∀ t, e (-t) = e t
  integrable : Integrable fun t => e t - 1

theorem IsRepulsive.isStableFactor (h : IsRepulsive e) : IsStableFactor e 0 :=
  isStableFactor_of_le_one h.measurable h.nonneg h.even h.le_one

omit [AddCommGroup X] in
theorem mayerIntegral_nonneg (e : X → ℝ) : 0 ≤ mayerIntegral e :=
  integral_nonneg fun _ => abs_nonneg _

section Bounds

variable [MeasurableSub₂ X]

variable {μ : Measure X} [IsFiniteMeasure μ]

private theorem insertion_le_configIntegral (h : IsRepulsive e) {n : ℕ} (y : Fin n → X)
    (N : ℕ) : insertion μ e N y ≤ configIntegral μ e N := by
  refine integral_mono (h.isStableFactor.integrable_insertion y)
    h.isStableFactor.integrable_weight fun x => ?_
  refine mul_le_of_le_one_left (boltzmannWeight_nonneg h.nonneg _) ?_
  exact prod_le_one₀ (fun _ _ => prod_nonneg fun _ _ => h.nonneg _) fun _ _ =>
    prod_le_one₀ (fun _ _ => h.nonneg _) fun _ _ => h.le_one _

/-- `Ξ_y ≤ Ξ`: fixed particles repel the others. -/
private theorem grandSum_le (h : IsRepulsive e) (hz : 0 ≤ z) {n : ℕ} (y : Fin n → X) :
    grandSum μ e z y ≤ partitionSum μ e z :=
  (h.isStableFactor.summable_grandSum y z).tsum_le_tsum
    (fun N => mul_le_mul_of_nonneg_left (insertion_le_configIntegral h y N) (by positivity))
    (h.isStableFactor.summable_partitionSum z)

private theorem density_le (h : IsRepulsive e) (hz : 0 ≤ z) {n : ℕ} (y : Fin n → X) :
    correlationDensity μ e z y ∈ Set.Icc 0 (z ^ n * boltzmannWeight e y) := by
  have hZ := h.isStableFactor.partitionSum_pos (μ := μ) hz
  have hw := boltzmannWeight_nonneg h.nonneg y
  have h0 := h.isStableFactor.grandSum_nonneg (μ := μ) hz y
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg (by positivity) hw) h0) hZ.le, ?_⟩
  rw [correlationDensity, div_le_iff₀ hZ]
  exact mul_le_mul_of_nonneg_left (grandSum_le h hz y) (mul_nonneg (by positivity) hw)

/-- **The density is at most the fugacity**: `0 ≤ ρ(x) ≤ z`. -/
theorem density_mem_Icc (h : IsRepulsive e) (hz : 0 ≤ z) (x : X) :
    correlationDensity μ e z ![x] ∈ Set.Icc 0 z := by
  simpa [boltzmannWeight] using density_le (μ := μ) h hz ![x]

/-- **The density of pairs**: `0 ≤ ρ₂(x, y) ≤ z² e(x - y)`. -/
theorem pairDensity_le (h : IsRepulsive e) (hz : 0 ≤ z) (x y : X) :
    correlationDensity μ e z ![x, y] ∈ Set.Icc 0 (z ^ 2 * e (x - y)) := by
  simpa [boltzmannWeight, Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
    show Finset.Ioi (1 : Fin 2) = ∅ by decide] using density_le (μ := μ) h hz ![x, y]

/-- Bounds of `Ξ_x` by sums over one and two of the other particles. -/
private theorem grandSum_one_bounds (h : IsRepulsive e) (hz : 0 ≤ z) (x : X) :
    partitionSum μ e z - z * ∫ t, (1 - e (x - t)) * grandSum μ e z ![t] ∂μ
        ≤ grandSum μ e z ![x] ∧
      grandSum μ e z ![x]
        ≤ partitionSum μ e z - z * (∫ t, (1 - e (x - t)) * grandSum μ e z ![t] ∂μ)
          + z ^ 2 / 2 * (∫ t, (1 - e (x - t)) ∂μ) ^ 2 * partitionSum μ e z := by
  have hs := h.isStableFactor
  set a : X → ℝ := fun t => 1 - e (x - t) with ha
  have ham : Measurable a := measurable_const.sub (h.measurable.comp
    (measurable_const.sub measurable_id))
  have ha0 : ∀ t, 0 ≤ a t := fun t => sub_nonneg.2 (h.le_one _)
  have ha1 : ∀ t, a t ≤ 1 := fun t => sub_le_self _ (h.nonneg _)
  have haM : ∀ t, |a t| ≤ 1 := fun t => (abs_of_nonneg (ha0 t)).trans_le (ha1 t)
  set A : ℝ := ∫ t, a t ∂μ with hA
  set S1 : ℕ → ℝ := fun N => ∫ q, (∑ i, a (q i)) * boltzmannWeight e q
    ∂(Measure.pi fun _ : Fin N => μ) with hS1
  set S2 : ℕ → ℝ := fun N => ∫ q, (∑ i, ∑ j ∈ Finset.Ioi i, a (q i) * a (q j)) * boltzmannWeight e q
    ∂(Measure.pi fun _ : Fin N => μ) with hS2
  have hint : ∀ (N : ℕ) (F : (Fin N → X) → ℝ), Measurable F → ∀ M : ℝ, (∀ q, |F q| ≤ M) →
      Integrable (fun q => F q * boltzmannWeight e q) (Measure.pi fun _ => μ) :=
    fun N F hF M hM => hs.integrable_weight.bdd_mul hF.aestronglyMeasurable (ae_of_all _ hM)
  have hm1 : ∀ N, Measurable fun q : Fin N → X => ∑ i, a (q i) := fun N =>
    Finset.measurable_sum _ fun i _ => ham.comp (measurable_pi_apply i)
  have hm2 : ∀ N, Measurable fun q : Fin N → X => ∑ i, ∑ j ∈ Finset.Ioi i, a (q i) * a (q j) :=
    fun N => Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (ham.comp (measurable_pi_apply i)).mul (ham.comp (measurable_pi_apply j))
  have hi1 : ∀ N, Integrable (fun q : Fin N → X => (∑ i, a (q i)) * boltzmannWeight e q)
      (Measure.pi fun _ => μ) := fun N =>
    hint N _ (hm1 N) (∑ _i : Fin N, 1) fun q =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => haM _)
  have hi2 : ∀ N, Integrable (fun q : Fin N → X =>
      (∑ i, ∑ j ∈ Finset.Ioi i, a (q i) * a (q j)) * boltzmannWeight e q) (Measure.pi fun _ => μ) :=
    fun N => hint N _ (hm2 N) (∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, 1) fun q =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun j _ => by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (haM _)).trans (haM _)))
  -- the two Bonferroni bounds, integrated
  have hI : ∀ N, insertion μ e N ![x]
      = ∫ q, (∏ i, (1 - a (q i))) * boltzmannWeight e q ∂(Measure.pi fun _ : Fin N => μ) := by
    intro N
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [insertionWeight_one, ha, sub_sub_cancel]
  have hip : ∀ N, Integrable (fun q : Fin N → X => (∏ i, (1 - a (q i))) * boltzmannWeight e q)
      (Measure.pi fun _ => μ) := fun N => by
    refine (hs.integrable_insertion ![x]).congr (ae_of_all _ fun q => ?_)
    simp only [insertionWeight_one, ha, sub_sub_cancel]
  have hlow : ∀ N, configIntegral μ e N - S1 N ≤ insertion μ e N ![x] := by
    intro N
    rw [hI, configIntegral, ← integral_sub hs.integrable_weight (hi1 N)]
    refine integral_mono (hs.integrable_weight.sub (hi1 N)) (hip N) fun q => ?_
    have := mul_le_mul_of_nonneg_right
      (one_sub_sum_le_prod_one_sub (a := fun i => a (q i)) (fun i => ha0 _) fun i => ha1 _)
      (boltzmannWeight_nonneg h.nonneg q)
    linarith
  have hup : ∀ N, insertion μ e N ![x] ≤ configIntegral μ e N - S1 N + S2 N := by
    intro N
    simp only [hS1, hS2]
    have hadd := integral_add (hs.integrable_weight.sub (hi1 N)) (hi2 N)
    simp only [Pi.sub_apply] at hadd
    rw [hI, configIntegral, ← integral_sub hs.integrable_weight (hi1 N), ← hadd]
    refine integral_mono (hip N) ((hs.integrable_weight.sub (hi1 N)).add (hi2 N)) fun q => ?_
    have := mul_le_mul_of_nonneg_right
      (prod_one_sub_le (a := fun i => a (q i)) (fun i => ha0 _) fun i => ha1 _)
      (boltzmannWeight_nonneg h.nonneg q)
    linarith
  -- the series of the one-body sums
  have hS1succ : ∀ N, S1 (N + 1) = (N + 1) * ∫ t, a t * insertion μ e N ![t] ∂μ := fun N =>
    integral_sum_mul_weight hs ham haM
  have hS10 : S1 0 = 0 := by simp [hS1]
  have hterm1 : ∀ N, z ^ (N + 1) / (N + 1)! * S1 (N + 1)
      = z * (z ^ N / N ! * ∫ t, a t * insertion μ e N ![t] ∂μ) := fun N => by
    rw [hS1succ, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have hm : ∀ N, Measurable fun t : X => insertion μ e N ![t] := fun N =>
    hs.measurable_insertion.comp (Measurable.of_eval fun i => by
      simpa [Fin.fin_one_eq_zero i] using measurable_id')
  have hbound : ∀ N t, |a t * insertion μ e N ![t]|
      ≤ 1 * (exp (0 * 2) ^ 1 * exp 0 * μ.real Set.univ) ^ N := fun N t => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (haM t)).trans (hs.abs_insertion_le _ _)
  have hseries1 : ∑' N, z ^ N / N ! * ∫ t, a t * insertion μ e N ![t] ∂μ
      = ∫ t, a t * grandSum μ e z ![t] ∂μ := by
    rw [← integral_tsum_pow_div_factorial_mul (f := fun N t => a t * insertion μ e N ![t])
      (fun N => (ham.mul (hm N)).aestronglyMeasurable) hbound z]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [grandSum, ← tsum_mul_left]
    exact tsum_congr fun N => by ring
  have hsum1' : Summable fun N => z ^ (N + 1) / (N + 1)! * S1 (N + 1) := by
    simp only [hterm1]
    refine (summable_pow_div_factorial_mul (C := 1 * μ.real Set.univ)
      (K := exp (0 * 2) ^ 1 * exp 0 * μ.real Set.univ) (fun N => ?_) z).mul_left z
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun t => hbound N t)).trans_eq ?_
    ring
  have hsum1 : Summable fun N => z ^ N / N ! * S1 N := (summable_nat_add_iff 1).1 hsum1'
  have htot1 : ∑' N, z ^ N / N ! * S1 N = z * ∫ t, a t * grandSum μ e z ![t] ∂μ := by
    rw [hsum1.tsum_eq_zero_add]
    simp only [hterm1, hS10, mul_zero, zero_add]
    rw [tsum_mul_left, hseries1]
  -- the two-body sums are bounded term by term
  have hS2le : ∀ N, S2 (N + 2)
      ≤ (N + 2) * (N + 1) / 2 * (A ^ 2 * configIntegral μ e N) := by
    intro N
    have h2 := integral_sum_pair_mul_weight (μ := μ) (N := N) hs (g := fun t s => a t * a s)
      (M := 1) ((ham.comp measurable_fst).mul (ham.comp measurable_snd)) fun t s => by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (h.nonneg _)
          ((mul_le_of_le_one_left (abs_nonneg _) (haM _)).trans (haM _))).trans (h.le_one _)
    have h3 : ∀ q : Fin (N + 2) → X, ∑ i, ∑ j ∈ Finset.Ioi i, a (q i) * a (q j)
        = (∑ i, ∑ j ∈ univ.erase i, a (q i) * a (q j)) / 2 := fun q =>
      sum_Ioi_eq_half_sum_erase fun i j => mul_comm _ _
    have h4 : S2 (N + 2)
        = (N + 2) * (N + 1) / 2
          * ∫ t, ∫ s, a t * a s * e (t - s) * insertion μ e N ![s, t] ∂μ ∂μ := by
      simp only [hS2, h3, div_mul_eq_mul_div, integral_div, h2]
    rw [h4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hQ := configIntegral_nonneg (μ := μ) (N := N) h.nonneg
    have hin : ∀ t s, a t * a s * e (t - s) * insertion μ e N ![s, t]
        ∈ Set.Icc 0 (a t * a s * configIntegral μ e N) := by
      intro t s
      have h5 := insertion_nonneg (μ := μ) (N := N) h.nonneg ![s, t]
      have h6 := mul_nonneg (ha0 t) (ha0 s)
      refine ⟨mul_nonneg (mul_nonneg h6 (h.nonneg _)) h5, ?_⟩
      exact mul_le_mul (mul_le_of_le_one_right h6 (h.le_one _))
        (insertion_le_configIntegral h _ _) h5 h6
    have hai : Integrable a μ := .of_bound ham.aestronglyMeasurable 1 (ae_of_all _ haM)
    have hinner : ∀ t, ∫ s, a t * a s * e (t - s) * insertion μ e N ![s, t] ∂μ
        ≤ a t * A * configIntegral μ e N := by
      intro t
      refine (integral_mono_of_nonneg (ae_of_all _ fun s => (hin t s).1)
        ((hai.const_mul (a t)).mul_const _) (ae_of_all _ fun s => (hin t s).2)).trans_eq ?_
      rw [integral_mul_const, integral_const_mul, hA]
    refine (integral_mono_of_nonneg (ae_of_all _ fun t => integral_nonneg fun s => (hin t s).1)
      ((hai.mul_const A).mul_const _) (ae_of_all _ hinner)).trans_eq ?_
    rw [integral_mul_const, integral_mul_const, ← hA, sq]
  have hS20 : S2 0 = 0 := by simp [hS2]
  have hS21 : S2 1 = 0 := by simp [hS2]
  have hS2nn : ∀ N, 0 ≤ S2 N := fun N => integral_nonneg fun q =>
    mul_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (ha0 _) (ha0 _))
      (boltzmannWeight_nonneg h.nonneg q)
  set c : ℝ := z ^ 2 / 2 * A ^ 2 with hc
  have hterm2 : ∀ N, z ^ (N + 2) / (N + 2)! * S2 (N + 2)
      ≤ c * (z ^ N / N ! * configIntegral μ e N) := fun N => by
    refine (mul_le_mul_of_nonneg_left (hS2le N) (by positivity)).trans_eq ?_
    rw [hc, Nat.factorial_succ, Nat.factorial_succ, pow_add]
    push_cast
    field_simp
    ring
  have hsZ := hs.summable_partitionSum (μ := μ) z
  have hsum2' : Summable fun N => z ^ (N + 2) / (N + 2)! * S2 (N + 2) :=
    .of_nonneg_of_le (fun N => mul_nonneg (by positivity) (hS2nn _)) hterm2 (hsZ.mul_left c)
  have hsum2 : Summable fun N => z ^ N / N ! * S2 N := (summable_nat_add_iff 2).1 hsum2'
  have htot2 : ∑' N, z ^ N / N ! * S2 N ≤ c * partitionSum μ e z := by
    rw [← hsum2.sum_add_tsum_nat_add 2]
    simp only [sum_range_succ, Finset.range_one, sum_singleton, hS20, hS21, mul_zero, add_zero,
      zero_add]
    rw [partitionSum, ← tsum_mul_left]
    exact hsum2'.tsum_le_tsum hterm2 (hsZ.mul_left c)
  have hsx := hs.summable_grandSum (μ := μ) ![x] z
  have hsd := hsZ.sub hsum1
  have hz' : ∀ N : ℕ, 0 ≤ z ^ N / (N ! : ℝ) := fun N => by positivity
  have hdiff : ∑' N, (z ^ N / N ! * configIntegral μ e N - z ^ N / N ! * S1 N)
      = partitionSum μ e z - z * ∫ t, a t * grandSum μ e z ![t] ∂μ := by
    rw [hsZ.tsum_sub hsum1, htot1, partitionSum]
  constructor
  · rw [← hdiff]
    refine hsd.tsum_le_tsum (fun N => ?_) hsx
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hlow N) (hz' N)
  · have hle : grandSum μ e z ![x] ≤ ∑' N, (z ^ N / N ! * configIntegral μ e N
        - z ^ N / N ! * S1 N + z ^ N / N ! * S2 N) := by
      refine hsx.tsum_le_tsum (fun N => ?_) (hsd.add hsum2)
      rw [← mul_sub, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hup N) (hz' N)
    rw [hsd.tsum_add hsum2, hdiff] at hle
    linarith

end Bounds

/-! ### Translation invariance -/

variable [MeasurableSub₂ X] [SigmaFinite (volume : Measure X)] [MeasurableAdd₂ X] [MeasurableNeg X]
  [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant]

omit [MeasurableSub₂ X] [SigmaFinite (volume : Measure X)] in
private theorem IsRepulsive.integrable_abs_sub (h : IsRepulsive e) (x : X) :
    Integrable fun y => |e (x - y) - 1| :=
  (h.integrable.abs).comp_sub_left x

omit [MeasurableSub₂ X] [SigmaFinite (volume : Measure X)] in
/-- `∫_Λ |f(x - y)| dy ≤ C`, in every region. -/
theorem IsRepulsive.setIntegral_le (h : IsRepulsive e) (x : X) :
    ∫ y in Λ, |e (x - y) - 1| ≤ mayerIntegral e := by
  refine (setIntegral_le_integral (h.integrable_abs_sub x)
    (ae_of_all _ fun y => abs_nonneg _)).trans_eq ?_
  exact integral_sub_left_eq_self (fun t => |e t - 1|) volume x

/-! ### The density -/

omit [MeasurableSub₂ X] [SigmaFinite (volume : Measure X)] [MeasurableAdd₂ X] [MeasurableNeg X]
  [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant] in
private theorem IsRepulsive.integral_eq (h : IsRepulsive e) (x : X) :
    ∫ y in Λ, (1 - e (x - y)) = ∫ y in Λ, |e (x - y) - 1| :=
  integral_congr_ae (ae_of_all _ fun y => by
    simp only
    rw [abs_of_nonpos (sub_nonpos.2 (h.le_one _)), neg_sub])

omit [SigmaFinite (volume : Measure X)] in
/-- **The density to second order**: `ρ(x) = z - z² ∫_Λ |f(x - y)| dy + r` with
`0 ≤ r ≤ (3/2) C² z³`, for every region and every fugacity; and `z (1 - z C) ≤ ρ(x)`. -/
theorem density_expansion (h : IsRepulsive e) (hz : 0 ≤ z) (hΛ : volume Λ ≠ ⊤) (x : X) :
    correlationDensity (volume.restrict Λ) e z ![x]
        - (z - z ^ 2 * ∫ y in Λ, |e (x - y) - 1|)
          ∈ Set.Icc 0 (3 / 2 * mayerIntegral e ^ 2 * z ^ 3) ∧
      z * (1 - z * mayerIntegral e) ≤ correlationDensity (volume.restrict Λ) e z ![x] := by
  have : Fact (volume Λ < ⊤) := ⟨hΛ.lt_top⟩
  set μ := volume.restrict Λ with hμ
  set C := mayerIntegral e with hC
  have hC0 : 0 ≤ C := mayerIntegral_nonneg e
  have hs := h.isStableFactor
  have hZ := hs.partitionSum_pos (μ := μ) hz
  have hρ : ∀ t, correlationDensity μ e z ![t] = z * grandSum μ e z ![t] / partitionSum μ e z :=
    fun t => by simp [correlationDensity, boltzmannWeight]
  -- the bounds of `ρ(x)/z` in terms of the density itself
  have key : ∀ x, z * (1 - ∫ t, (1 - e (x - t)) * correlationDensity μ e z ![t] ∂μ)
        ≤ correlationDensity μ e z ![x] ∧
      correlationDensity μ e z ![x]
        ≤ z * (1 - (∫ t, (1 - e (x - t)) * correlationDensity μ e z ![t] ∂μ)
          + z ^ 2 / 2 * (∫ t, (1 - e (x - t)) ∂μ) ^ 2) := by
    intro x
    have hb := grandSum_one_bounds (μ := μ) h hz x
    have hint : ∫ t, (1 - e (x - t)) * correlationDensity μ e z ![t] ∂μ
        = z * (∫ t, (1 - e (x - t)) * grandSum μ e z ![t] ∂μ) / partitionSum μ e z := by
      rw [← integral_const_mul, ← integral_div]
      exact integral_congr_ae (ae_of_all _ fun t => by simp only [hρ]; ring)
    rw [hint, hρ x]
    set S := ∫ t, (1 - e (x - t)) * grandSum μ e z ![t] ∂μ
    set A := ∫ t, (1 - e (x - t)) ∂μ
    set Z := partitionSum μ e z
    rw [mul_div_assoc z (grandSum μ e z ![x])]
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ hz
      rw [le_div_iff₀ hZ, sub_mul, one_mul, div_mul_cancel₀ _ hZ.ne']
      exact hb.1
    · refine mul_le_mul_of_nonneg_left ?_ hz
      rw [div_le_iff₀ hZ, add_mul, sub_mul, one_mul, div_mul_cancel₀ _ hZ.ne']
      exact hb.2
  have hA : ∀ x, ∫ t, (1 - e (x - t)) ∂μ = ∫ y in Λ, |e (x - y) - 1| := fun x =>
    h.integral_eq x
  have hAC : ∀ x, ∫ y in Λ, |e (x - y) - 1| ≤ C := fun x => h.setIntegral_le x
  have hA0 : ∀ x, 0 ≤ ∫ y in Λ, |e (x - y) - 1| := fun x => integral_nonneg fun _ => abs_nonneg _
  have hmem := fun t => density_mem_Icc (μ := μ) h hz t
  have hai : ∀ x, Integrable (fun t => 1 - e (x - t)) μ := fun x =>
    .of_bound (measurable_const.sub (h.measurable.comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable 1 (ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (sub_nonneg.2 (h.le_one _))]
        exact sub_le_self _ (h.nonneg _))
  have hρm : Measurable fun t => correlationDensity μ e z ![t] := by
    simp only [hρ]
    exact (((hs.measurable_grandSum z).comp (Measurable.of_eval fun i => by
      simpa [Fin.fin_one_eq_zero i] using measurable_id')).const_mul z).div_const _
  have haρ : ∀ x, Integrable (fun t => (1 - e (x - t)) * correlationDensity μ e z ![t]) μ :=
    fun x => (hai x).mul_bdd (c := z) hρm.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (hmem t).1]; exact (hmem t).2)
  have haρ_le : ∀ x, ∫ t, (1 - e (x - t)) * correlationDensity μ e z ![t] ∂μ
      ≤ z * ∫ y in Λ, |e (x - y) - 1| := by
    intro x
    rw [← hA, ← integral_const_mul]
    refine integral_mono (haρ x) ((hai x).const_mul z) fun t => ?_
    rw [mul_comm z]
    exact mul_le_mul_of_nonneg_left (hmem t).2 (sub_nonneg.2 (h.le_one _))
  have hlow : ∀ t, z * (1 - z * C) ≤ correlationDensity μ e z ![t] := fun t =>
    (mul_le_mul_of_nonneg_left (sub_le_sub_left
      ((haρ_le t).trans (mul_le_mul_of_nonneg_left (hAC t) hz)) 1) hz).trans (key t).1
  have haρ_ge : ∀ x, z * (1 - z * C) * (∫ y in Λ, |e (x - y) - 1|)
      ≤ ∫ t, (1 - e (x - t)) * correlationDensity μ e z ![t] ∂μ := by
    intro x
    rw [← hA, ← integral_const_mul]
    refine integral_mono ((hai x).const_mul _) (haρ x) fun t => ?_
    rw [mul_comm (1 - e (x - t))]
    exact mul_le_mul_of_nonneg_right (hlow t) (sub_nonneg.2 (h.le_one _))
  refine ⟨⟨?_, ?_⟩, hlow x⟩
  · have := mul_le_mul_of_nonneg_left (haρ_le x) hz
    nlinarith [(key x).1]
  · have h1 := (key x).2
    rw [hA] at h1
    set A := ∫ y in Λ, |e (x - y) - 1| with hAdef
    have h2 := haρ_ge x
    rw [← hAdef] at h2
    have h3 : A ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (hA0 x) (hAC x) 2
    have h4 : z * C * A ≤ z * C * C := mul_le_mul_of_nonneg_left (hAC x) (mul_nonneg hz hC0)
    have h5 : (∫ t, (1 - e (x - t)) * correlationDensity μ e z ![t] ∂μ)
        ≥ z * A - z ^ 2 * C ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h4 hz]
    have h6 : 1 - (∫ t, (1 - e (x - t)) * correlationDensity μ e z ![t] ∂μ) + z ^ 2 / 2 * A ^ 2
        ≤ 1 - z * A + 3 / 2 * C ^ 2 * z ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg z)]
    have := h1.trans (mul_le_mul_of_nonneg_left h6 hz)
    nlinarith

end PhysicsMath.StatisticalMechanics.Fluids
