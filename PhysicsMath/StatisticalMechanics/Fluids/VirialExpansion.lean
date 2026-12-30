module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
- `virialCoefficient`: `b₂(Λ) = (1/2V) ∫∫_{Λ²} f`

## Main results
- `density_mem_Icc`, `pairDensity_le`: `0 ≤ ρ(x) ≤ z` and `0 ≤ ρ₂(x, y) ≤ z² e(x - y)`
- `density_expansion`: `ρ(x) = z - z² ∫_Λ |f(x - y)| dy + r` with `0 ≤ r ≤ (3/2) C² z³`
- `meanDensity_expansion`, `pressure_expansion`: `N̄/V = z + 2 b₂ z² + r`, `p/T = z + b₂ z² + s`
  with `0 ≤ r ≤ (3/2) C² z³`, `0 ≤ s ≤ ½ C² z³`
- `abs_virial_le`: `|p/T - ρ + b₂(Λ) ρ²| ≤ 12 C² ρ³` for `z C ≤ ½`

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

/-- The second virial coefficient of the region `Λ`: `b₂(Λ) = (1/2V) ∫∫_{Λ²} (e(x - y) - 1)`. -/
noncomputable def virialCoefficient (e : X → ℝ) (Λ : Set X) : ℝ :=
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
    simp only [sum_range_succ, Finset.range_one, sum_singleton, hS20, hS21, mul_zero, add_zero, zero_add]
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
private theorem IsRepulsive.setIntegral_le (h : IsRepulsive e) (x : X) :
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
        - (z - z ^ 2 * ∫ y in Λ, |e (x - y) - 1|) ∈ Set.Icc 0 (3 / 2 * mayerIntegral e ^ 2 * z ^ 3) ∧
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
    have h5 : (∫ t, (1 - e (x - t)) * correlationDensity μ e z ![t] ∂μ) ≥ z * A - z ^ 2 * C ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h4 hz]
    have h6 : 1 - (∫ t, (1 - e (x - t)) * correlationDensity μ e z ![t] ∂μ) + z ^ 2 / 2 * A ^ 2
        ≤ 1 - z * A + 3 / 2 * C ^ 2 * z ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg z)]
    have := h1.trans (mul_le_mul_of_nonneg_left h6 hz)
    nlinarith

/-! ### The mean density and the pressure -/

omit [MeasurableAdd₂ X] [MeasurableNeg X]
  [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant] in
private theorem IsRepulsive.integrable_mayer (h : IsRepulsive e) (hΛ : volume Λ ≠ ⊤) :
    Integrable (fun x => ∫ y in Λ, |e (x - y) - 1|) (volume.restrict Λ) := by
  have : Fact (volume Λ < ⊤) := ⟨hΛ.lt_top⟩
  have hm : Measurable fun p : X × X => |e (p.1 - p.2) - 1| :=
    ((h.measurable.comp (measurable_fst.sub measurable_snd)).sub_const 1).norm
  refine .of_bound (StronglyMeasurable.integral_prod_right'
    (f := fun p : X × X => |e (p.1 - p.2) - 1|)
    hm.stronglyMeasurable).aestronglyMeasurable ((volume.restrict Λ).real Set.univ)
    (ae_of_all _ fun x => ?_)
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun y => ?_)).trans_eq
    (one_mul _)
  rw [Real.norm_eq_abs, abs_abs, abs_of_nonpos (sub_nonpos.2 (h.le_one _))]
  linarith [h.nonneg (x - y)]

omit [MeasurableSub₂ X] [SigmaFinite (volume : Measure X)] [MeasurableAdd₂ X] [MeasurableNeg X]
  [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant] in
/-- `∫∫_{Λ²} |f| = -2 b₂(Λ) V`. -/
private theorem IsRepulsive.integral_mayer (h : IsRepulsive e) (hV : volume Λ ≠ 0)
    (hΛ : volume Λ ≠ ⊤) :
    ∫ x in Λ, ∫ y in Λ, |e (x - y) - 1| = -(2 * virialCoefficient e Λ * volume.real Λ) := by
  have hV' : volume.real Λ ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hV, hΛ⟩
  have h1 : ∫ x in Λ, ∫ y in Λ, |e (x - y) - 1| = -∫ x in Λ, ∫ y in Λ, (e (x - y) - 1) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y =>
      abs_of_nonpos (sub_nonpos.2 (h.le_one _)))
  rw [h1, virialCoefficient]
  field_simp

/-- **The virial coefficient is negative and bounded** by the integral of Mayer's function, in
every region: `-C/2 ≤ b₂(Λ) ≤ 0`. -/
theorem virialCoefficient_mem_Icc (h : IsRepulsive e) (hV : volume Λ ≠ 0) (hΛ : volume Λ ≠ ⊤) :
    virialCoefficient e Λ ∈ Set.Icc (-(mayerIntegral e / 2)) 0 := by
  have : Fact (volume Λ < ⊤) := ⟨hΛ.lt_top⟩
  have hV' : 0 < volume.real Λ := ENNReal.toReal_pos hV hΛ
  have h1 := h.integral_mayer hV hΛ
  have h2 : 0 ≤ ∫ x in Λ, ∫ y in Λ, |e (x - y) - 1| :=
    integral_nonneg fun x => integral_nonneg fun y => abs_nonneg _
  have h3 : ∫ x in Λ, ∫ y in Λ, |e (x - y) - 1| ≤ mayerIntegral e * volume.real Λ := by
    refine (integral_mono (h.integrable_mayer hΛ) (integrable_const _)
      fun x => h.setIntegral_le x).trans_eq ?_
    rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
  rw [h1] at h2 h3
  constructor <;> nlinarith

/-- **The mean density to second order**: `N̄/V = z + 2 b₂ z² + r` with
`0 ≤ r ≤ (3/2) C² z³`. -/
theorem meanDensity_expansion (h : IsRepulsive e) (hz : 0 ≤ z) (hV : volume Λ ≠ 0)
    (hΛ : volume Λ ≠ ⊤) :
    meanDensity (volume.restrict Λ) e (volume.real Λ) z
        - (z + 2 * virialCoefficient e Λ * z ^ 2)
      ∈ Set.Icc 0 (3 / 2 * mayerIntegral e ^ 2 * z ^ 3) := by
  have : Fact (volume Λ < ⊤) := ⟨hΛ.lt_top⟩
  have hV' : 0 < volume.real Λ := ENNReal.toReal_pos hV hΛ
  set μ := volume.restrict Λ with hμ
  set V := volume.real Λ with hVdef
  have hs := h.isStableFactor
  have hN : meanNumber μ e z = ∫ x, correlationDensity μ e z ![x] ∂μ :=
    meanNumber_eq_integral hs z
  have hρ := hs.integrable_density (μ := μ) z
  have hm := h.integrable_mayer hΛ
  have hg : Integrable (fun x => z - z ^ 2 * ∫ y in Λ, |e (x - y) - 1|) μ :=
    (integrable_const z).sub (hm.const_mul _)
  have hgi : ∫ x, (z - z ^ 2 * ∫ y in Λ, |e (x - y) - 1|) ∂μ
      = V * (z + 2 * virialCoefficient e Λ * z ^ 2) := by
    rw [integral_sub (integrable_const z) (hm.const_mul _), integral_const, integral_const_mul,
      h.integral_mayer hV hΛ, measureReal_restrict_apply_univ, smul_eq_mul, ← hVdef]
    ring
  have hr : meanNumber μ e z - V * (z + 2 * virialCoefficient e Λ * z ^ 2)
      = ∫ x, (correlationDensity μ e z ![x] - (z - z ^ 2 * ∫ y in Λ, |e (x - y) - 1|)) ∂μ := by
    rw [integral_sub hρ hg, hN, hgi]
  have h0 : 0 ≤ meanNumber μ e z - V * (z + 2 * virialCoefficient e Λ * z ^ 2) := by
    rw [hr]
    exact integral_nonneg fun x => (density_expansion h hz hΛ x).1.1
  have h1 : meanNumber μ e z - V * (z + 2 * virialCoefficient e Λ * z ^ 2)
      ≤ V * (3 / 2 * mayerIntegral e ^ 2 * z ^ 3) := by
    rw [hr]
    refine (integral_mono (hρ.sub hg) (integrable_const _)
      fun x => (density_expansion h hz hΛ x).1.2).trans_eq ?_
    rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  have h2 : meanDensity μ e V z - (z + 2 * virialCoefficient e Λ * z ^ 2)
      = (meanNumber μ e z - V * (z + 2 * virialCoefficient e Λ * z ^ 2)) / V := by
    rw [meanDensity]; field_simp
  rw [h2]
  exact ⟨div_nonneg h0 hV'.le, (div_le_iff₀ hV').2 (h1.trans_eq (mul_comm _ _))⟩

/-- **The pressure to second order**: `p/T = log Ξ/V = z + b₂ z² + s` with
`0 ≤ s ≤ ½ C² z³`. -/
theorem pressure_expansion (h : IsRepulsive e) (hz : 0 ≤ z) (hV : volume Λ ≠ 0)
    (hΛ : volume Λ ≠ ⊤) :
    log (partitionSum (volume.restrict Λ) e z) / volume.real Λ
        - (z + virialCoefficient e Λ * z ^ 2) ∈ Set.Icc 0 (1 / 2 * mayerIntegral e ^ 2 * z ^ 3) := by
  have : Fact (volume Λ < ⊤) := ⟨hΛ.lt_top⟩
  have hV' : 0 < volume.real Λ := ENNReal.toReal_pos hV hΛ
  set μ := volume.restrict Λ with hμ
  set V := volume.real Λ with hVdef
  set b := virialCoefficient e Λ with hb
  set C := mayerIntegral e with hC
  have hs := h.isStableFactor
  set g : ℝ → ℝ := fun t => log (partitionSum μ e t) - V * (t + b * t ^ 2) with hg
  set g' : ℝ → ℝ := fun t => (∫ s, grandSum μ e t ![s] ∂μ) / partitionSum μ e t
    - V * (1 + b * (2 * t)) with hg'
  have hd : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t := by
    intro t ht
    refine ((hasDerivAt_partitionSum hs t).log (hs.partitionSum_pos ht).ne').sub ?_
    refine (((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).const_mul b)).const_mul V).congr_deriv ?_
    simp
  have hb' : ∀ t, 0 < t → g' t ∈ Set.Icc 0 (V * (3 / 2 * C ^ 2 * t ^ 2)) := by
    intro t ht
    have h1 := meanDensity_expansion h ht.le hV hΛ
    rw [← hμ, ← hVdef, ← hb, ← hC, meanDensity] at h1
    have h2 : g' t = V / t * (meanNumber μ e t / V - (t + 2 * b * t ^ 2)) := by
      have h3 : meanNumber μ e t
          = t * ((∫ s, grandSum μ e t ![s] ∂μ) / partitionSum μ e t) := by
        rw [meanNumber_eq_deriv hs ht.le,
          ((hasDerivAt_partitionSum hs t).log (hs.partitionSum_pos ht.le).ne').deriv]
      simp only [hg', h3]
      have := ht.ne'
      have := hV'.ne'
      field_simp
    have h4 : 0 ≤ V / t := (div_pos hV' ht).le
    rw [h2]
    refine ⟨mul_nonneg h4 h1.1, (mul_le_mul_of_nonneg_left h1.2 h4).trans_eq ?_⟩
    have := ht.ne'
    field_simp
  have h0 : g 0 = 0 := by
    have : partitionSum μ e 0 = 1 := by
      rw [partitionSum, tsum_eq_single 0 fun N hN => by rw [zero_pow hN, zero_div, zero_mul]]
      simp [configIntegral_zero]
    simp [hg, this]
  have hcont : ∀ t ∈ Ici (0 : ℝ), ContinuousAt g t := fun t ht => (hd t ht).continuousAt
  -- `g` increases, and `g - (V/2) C² t³` decreases
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Ici 0)
      (fun t ht => (hcont t ht).continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht ⊢
      exact (hd t (mem_Ioi.1 ht).le).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact (hb' t ht).1
  have hanti : AntitoneOn (fun t => g t - V * (1 / 2 * C ^ 2 * t ^ 3)) (Ici 0) := by
    have hd' : ∀ t, HasDerivAt (fun t : ℝ => V * (1 / 2 * C ^ 2 * t ^ 3))
        (V * (3 / 2 * C ^ 2 * t ^ 2)) t := fun t => by
      refine (((hasDerivAt_pow 3 t).const_mul (1 / 2 * C ^ 2)).const_mul V).congr_deriv ?_
      push_cast
      ring
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => g' t - V * (3 / 2 * C ^ 2 * t ^ 2))
      (convex_Ici 0)
      (fun t ht => ((hcont t ht).sub (hd' t).continuousAt).continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht ⊢
      exact ((hd t (mem_Ioi.1 ht).le).sub (hd' t)).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact sub_nonpos.2 (hb' t ht).2
  have h1 : 0 ≤ g z := h0.symm.trans_le (hmono self_mem_Ici hz hz)
  have h2 : g z ≤ V * (1 / 2 * C ^ 2 * z ^ 3) := by
    have := hanti self_mem_Ici hz hz
    simp only [h0] at this
    nlinarith
  have h3 : log (partitionSum μ e z) / V - (z + b * z ^ 2) = g z / V := by
    simp only [hg]; field_simp
  rw [h3]
  exact ⟨div_nonneg h1 hV'.le, (div_le_iff₀ hV').2 (h2.trans_eq (mul_comm _ _))⟩

/-- **The second virial coefficient with an error bound**: with `ρ = N̄/V` and
`p/T = log Ξ/V`, `|p/T - ρ + b₂(Λ) ρ²| ≤ 12 C² ρ³` for `z C ≤ ½`. The constant does not depend
on the region. -/
theorem abs_virial_le (h : IsRepulsive e) (hz : 0 ≤ z) (hzC : z * mayerIntegral e ≤ 1 / 2)
    (hV : volume Λ ≠ 0) (hΛ : volume Λ ≠ ⊤) :
    |log (partitionSum (volume.restrict Λ) e z) / volume.real Λ
        - meanDensity (volume.restrict Λ) e (volume.real Λ) z
        + virialCoefficient e Λ * meanDensity (volume.restrict Λ) e (volume.real Λ) z ^ 2|
      ≤ 12 * mayerIntegral e ^ 2 * meanDensity (volume.restrict Λ) e (volume.real Λ) z ^ 3 := by
  have : Fact (volume Λ < ⊤) := ⟨hΛ.lt_top⟩
  have hV' : 0 < volume.real Λ := ENNReal.toReal_pos hV hΛ
  have hr := meanDensity_expansion h hz hV hΛ
  have hsP := pressure_expansion h hz hV hΛ
  have hb := virialCoefficient_mem_Icc h hV hΛ
  have hs := h.isStableFactor
  -- `z (1 - z C) ≤ ρ ≤ z`
  have hρm := hs.integrable_density (μ := volume.restrict Λ) z
  have hmean : meanDensity (volume.restrict Λ) e (volume.real Λ) z ∈
      Set.Icc (z * (1 - z * mayerIntegral e)) z := by
    rw [meanDensity, meanNumber_eq_integral hs, Set.mem_Icc, le_div_iff₀ hV', div_le_iff₀ hV']
    constructor
    · refine le_trans (le_of_eq ?_) (integral_mono (integrable_const _) hρm
        fun x => (density_expansion h hz hΛ x).2)
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
    · refine (integral_mono hρm (integrable_const z)
        fun x => (density_mem_Icc h hz x).2).trans_eq ?_
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
  set ρ := meanDensity (volume.restrict Λ) e (volume.real Λ) z with hρ
  set P := log (partitionSum (volume.restrict Λ) e z) / volume.real Λ with hP
  set b := virialCoefficient e Λ with hbdef
  set C := mayerIntegral e with hC
  have hC0 : 0 ≤ C := mayerIntegral_nonneg e
  have hzρ : z ≤ 2 * ρ := by nlinarith [hmean.1, mul_le_mul_of_nonneg_left hzC hz]
  have hρ0 : 0 ≤ ρ := by linarith
  have h1 : 0 ≤ b * (ρ ^ 2 - z ^ 2) :=
    mul_nonneg_of_nonpos_of_nonpos hb.2 (sub_nonpos.2 (pow_le_pow_left₀ hρ0 hmean.2 2))
  have h2 : b * (ρ ^ 2 - z ^ 2) ≤ C ^ 2 * z ^ 3 := by
    have h3 : z ^ 2 - ρ ^ 2 ≤ 2 * C * z ^ 3 := by
      have h4 : z - ρ ≤ z ^ 2 * C := by nlinarith [hmean.1]
      have h5 := mul_le_mul h4 (show z + ρ ≤ 2 * z by linarith [hmean.2]) (by linarith)
        (mul_nonneg (sq_nonneg z) hC0)
      nlinarith
    have h6 := mul_le_mul (show -b ≤ C / 2 by linarith [hb.1]) h3
      (sub_nonneg.2 (pow_le_pow_left₀ hρ0 hmean.2 2)) (by positivity)
    nlinarith
  have h7 : z ^ 3 ≤ 8 * ρ ^ 3 :=
    (pow_le_pow_left₀ hz hzρ 3).trans_eq (by ring)
  have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg C)
  rw [abs_le]
  constructor <;> nlinarith [hr.1, hr.2, hsP.1, hsP.2]

end PhysicsMath.StatisticalMechanics.Fluids
