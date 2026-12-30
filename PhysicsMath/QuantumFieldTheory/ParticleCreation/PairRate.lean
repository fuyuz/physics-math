module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Mathematics.GaussianLatticeSum
public import PhysicsMath.QuantumFieldTheory.ParticleCreation.ElectricField

/-!
# The rate of pair creation in a constant electric field (Schwinger)

Every momentum `k` along the field passes the crossing of its two levels once, at the time
`t = -k/(e E)`. In a box of the length `L` with periodic boundary conditions, `k ∈ (2π/L) ℤ`,
so that `⌈L e E T/(2π)⌉` of these crossings take place during the time `0 ≤ t < T`. With the
probability `n = e^(-π (m² + k_⊥²)/(e E))` of a pair in each crossing this gives the number of
pairs per volume and time: `(eE/2π) e^(-π m²/eE)` on a line, `(eE)²/(4π³) e^(-π m²/eE)` in three
dimensions with two spin states, and `(eE)^(3/2)/π²` for massless electrons in the plane with four
species (graphene, velocity `1`). The vacuum stays with the probability given by the product of
`1 - n` over the modes; its logarithm per volume and time is Schwinger's series
`-(eE)²/(4π³) ∑ n^(-2) e^(-n π m²/eE)`, which is smaller than every power of `E`: no order of
perturbation theory in the field contains it.

## Physical assumptions
The probability of one mode of `ElectricField.lean`, independent modes, and periodic boundary
conditions in the box. That a momentum counts for the time `T` if its crossing falls into that time
is how the rate is defined here. The field is given and not changed by the pairs (an input). The
four species of graphene are an input. Units `ħ = c = 1`, `F = e E`.

## Main definitions
- `crossingModes L T F`: the momenta `2π j/L` that cross during `0 ≤ t < T`
- `pairRateLine F m`, `pairRateSpace F m`, `pairRatePlane F`
- `vacuumExponent F m`: the logarithm of the probability of the vacuum per volume and time
- `boxVacuumProbability L T F m`: the product of `1 - n` over the modes of a box

## Main results
- `ncard_crossingModes`, `tendsto_ncard_crossingModes`
- `pairRateLine_eq`, `pairRateSpace_eq`, `pairRatePlane_eq`
- `vacuumExponent_eq`: **Schwinger's series**
- `tendsto_log_boxVacuumProbability`: the product over the modes of a box
- `tendsto_vacuumExponent_div_pow`, `tendsto_pairRateSpace_div_pow`

## Not covered
The effective Lagrangian of Heisenberg and Euler; the reaction of the pairs on the field.

## References
- J. Schwinger, *On Gauge Invariance and Vacuum Polarization*, Phys. Rev. 82, 664 (1951)
- D. Allor, T. D. Cohen, D. A. McGady, *Schwinger mechanism and graphene*, Phys. Rev. D 78,
  096009 (2008)
-/

@[expose] public section

open Real Set Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

/-! ### Counting the crossings -/

/-- The momenta `2π j/L` whose crossing `t = -(2π j/L)/F` falls into the time `0 ≤ t < T`. -/
def crossingModes (L T F : ℝ) : Set ℤ := {j | -(2 * π * j / L) / F ∈ Ico 0 T}

variable {L T F m : ℝ}

/-- **The number of crossings** during the time `T` in the length `L` is `⌈L F T/(2π)⌉`. -/
theorem ncard_crossingModes (hL : 0 < L) (hT : 0 ≤ T) (hF : 0 < F) :
    (crossingModes L T F).ncard = ⌈L * F * T / (2 * π)⌉₊ := by
  set x := L * F * T / (2 * π) with hx
  have hx0 : 0 ≤ x := by positivity
  have h : crossingModes L T F = Finset.Ioc (-⌈x⌉) 0 := by
    ext j
    have e : -(2 * π * j / L) / F = (-j : ℝ) * (2 * π / (L * F)) := by
      field_simp
    have hc : 0 < 2 * π / (L * F) := by positivity
    have h1 : 0 ≤ (-j : ℝ) * (2 * π / (L * F)) ↔ j ≤ 0 := by
      rw [mul_nonneg_iff_of_pos_right hc, neg_nonneg, Int.cast_nonpos]
    have h2 : (-j : ℝ) * (2 * π / (L * F)) < T ↔ -⌈x⌉ < j := by
      have e2 : T = x * (2 * π / (L * F)) := by
        rw [hx]
        field_simp
      conv_lhs => rw [e2]
      rw [mul_lt_mul_iff_left₀ hc, ← Int.cast_neg, ← Int.lt_ceil]
      exact neg_lt
    rw [crossingModes, mem_ofPred_eq, e, mem_Ico, h1, h2, Finset.coe_Ioc, mem_Ioc, and_comm]
  rw [h, ncard_coe_finset, Int.card_Ioc, zero_sub, neg_neg, Int.ceil_toNat]

/-- **Crossings per length and time**: `F/(2π)`, for large boxes. -/
theorem tendsto_ncard_crossingModes (hT : 0 < T) (hF : 0 < F) :
    Tendsto (fun L => ((crossingModes L T F).ncard : ℝ) / (L * T)) atTop (𝓝 (F / (2 * π))) := by
  have hc : 0 < F * T / (2 * π) := by positivity
  have h := (tendsto_nat_ceil_mul_div_atTop (R := ℝ) hc.le).div_const T
  have e : F * T / (2 * π) / T = F / (2 * π) := by field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [ncard_crossingModes hL hT.le hF, div_div]
  ring_nf

/-! ### The rates -/

/-- Pairs per length and time on a line: the crossings times the probability of a pair. -/
noncomputable def pairRateLine (F m : ℝ) : ℝ := F / (2 * π) * pairProbability F m

/-- Pairs per volume and time in three dimensions: two spin states, the crossings along the field,
and the integral over the transverse momenta. -/
noncomputable def pairRateSpace (F m : ℝ) : ℝ :=
  2 * (F / (2 * π)) * ∫ k : ℝ × ℝ, pairProbability F (transverseMass m k.1 k.2) / (2 * π) ^ 2

/-- Pairs per area and time for massless electrons in the plane with four species. -/
noncomputable def pairRatePlane (F : ℝ) : ℝ :=
  4 * (F / (2 * π)) * ∫ k : ℝ, pairProbability F |k| / (2 * π)

theorem pairRateLine_eq (F m : ℝ) :
    pairRateLine F m = F / (2 * π) * Real.exp (-(π * m ^ 2 / F)) := by
  rw [pairRateLine, pairProbability]

private theorem pairProbability_transverseMass (F m k₁ k₂ : ℝ) :
    pairProbability F (transverseMass m k₁ k₂)
      = Real.exp (-(π * m ^ 2 / F)) *
        (Real.exp (-(π / F) * k₁ ^ 2) * Real.exp (-(π / F) * k₂ ^ 2)) := by
  rw [pairProbability, transverseMass, Real.sq_sqrt (by positivity), ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

private theorem integrable_gaussian_prod {a : ℝ} (ha : 0 < a) :
    Integrable fun k : ℝ × ℝ => Real.exp (-a * k.1 ^ 2) * Real.exp (-a * k.2 ^ 2) :=
  (integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)

private theorem integral_gaussian_prod {a : ℝ} (ha : 0 < a) :
    ∫ k : ℝ × ℝ, Real.exp (-a * k.1 ^ 2) * Real.exp (-a * k.2 ^ 2) = π / a := by
  rw [Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ => Real.exp (-a * x ^ 2)) (fun x : ℝ => Real.exp (-a * x ^ 2)),
    integral_gaussian, Real.mul_self_sqrt (by positivity)]

/-- **The rate of Schwinger's process**: `(eE)²/(4π³) e^(-π m²/eE)` pairs per volume and time. -/
theorem pairRateSpace_eq (hF : 0 < F) (m : ℝ) :
    pairRateSpace F m = F ^ 2 / (4 * π ^ 3) * Real.exp (-(π * m ^ 2 / F)) := by
  simp only [pairRateSpace, pairProbability_transverseMass]
  rw [integral_div, integral_const_mul, integral_gaussian_prod (div_pos pi_pos hF)]
  field_simp
  ring

/-- **Massless electrons in the plane** (graphene): `(eE)^(3/2)/π²` pairs per area and time. -/
theorem pairRatePlane_eq (hF : 0 < F) : pairRatePlane F = F * √F / π ^ 2 := by
  have h : ∀ k : ℝ, pairProbability F |k| = Real.exp (-(π / F) * k ^ 2) := fun k => by
    rw [pairProbability, sq_abs]
    congr 1
    ring
  have e : π / (π / F) = F := by field_simp
  simp only [pairRatePlane, h]
  rw [integral_div, integral_gaussian, e]
  field_simp
  ring

/-! ### The probability that the vacuum stays -/

/-- The logarithm of the probability that the vacuum stays, per volume and time: two spin states,
the crossings along the field, and the integral of `log (1 - n)` over the transverse momenta. -/
noncomputable def vacuumExponent (F m : ℝ) : ℝ :=
  2 * (F / (2 * π)) *
    ∫ k : ℝ × ℝ, Real.log (1 - pairProbability F (transverseMass m k.1 k.2)) / (2 * π) ^ 2

private theorem pairProbability_zero_lt_one (hF : 0 < F) (hm : 0 < m) :
    Real.exp (-(π * m ^ 2 / F)) < 1 :=
  Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))

private theorem summable_inv_succ_sq : Summable fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  simpa only [Nat.cast_add, Nat.cast_one] using this

/-- **Schwinger's series**: the logarithm of the probability of the vacuum per volume and time is
`-(eE)²/(4π³) ∑_{n ≥ 1} n^(-2) e^(-n π m²/eE)`. -/
theorem vacuumExponent_eq (hF : 0 < F) (hm : 0 < m) :
    vacuumExponent F m = -(F ^ 2 / (4 * π ^ 3)) *
      ∑' n : ℕ, Real.exp (-(π * m ^ 2 / F)) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
  set q := Real.exp (-(π * m ^ 2 / F)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := pairProbability_zero_lt_one hF hm
  have ha : 0 < π / F := div_pos pi_pos hF
  set g : ℕ → ℝ × ℝ → ℝ := fun n k => q ^ (n + 1) / ((n : ℝ) + 1) *
    (Real.exp (-(((n : ℝ) + 1) * (π / F)) * k.1 ^ 2)
      * Real.exp (-(((n : ℝ) + 1) * (π / F)) * k.2 ^ 2)) with hg
  have hna : ∀ n : ℕ, 0 < ((n : ℝ) + 1) * (π / F) := fun n => mul_pos (by positivity) ha
  have hint : ∀ n, Integrable (g n) := fun n =>
    (integrable_gaussian_prod (hna n)).const_mul _
  have hval : ∀ n, ∫ k, g n k = F * (q ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := fun n => by
    rw [integral_const_mul, integral_gaussian_prod (hna n)]
    field_simp
  have hnorm : ∀ n, ∫ k, ‖g n k‖ = F * (q ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := fun n => by
    rw [← hval]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    exact Real.norm_of_nonneg (by positivity)
  have hsum : Summable fun n => ∫ k, ‖g n k‖ := by
    simp only [hnorm]
    refine (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      summable_inv_succ_sq).mul_left F
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hq0 hq1.le)
  have hlog : ∀ k : ℝ × ℝ,
      Real.log (1 - pairProbability F (transverseMass m k.1 k.2)) = -∑' n, g n k := by
    intro k
    rw [pairProbability_transverseMass, ← hq]
    set x := q * (Real.exp (-(π / F) * k.1 ^ 2) * Real.exp (-(π / F) * k.2 ^ 2)) with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x < 1 := by
      refine lt_of_le_of_lt (mul_le_of_le_one_right hq0 ?_) hq1
      have h1 : ∀ y : ℝ, Real.exp (-(π / F) * y ^ 2) ≤ 1 := fun y =>
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (h1 _)).trans (h1 _)
    have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := x)
      (by rwa [abs_of_nonneg hx0])).tsum_eq
    have e : ∀ n : ℕ, g n k = x ^ (n + 1) / ((n : ℝ) + 1) := fun n => by
      have h1 : ∀ y : ℝ, Real.exp (-(((n : ℝ) + 1) * (π / F)) * y ^ 2)
          = Real.exp (-(π / F) * y ^ 2) ^ (n + 1) := fun y => by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [hg, hx]
      simp only [h1, mul_pow]
      ring
    simp only [e, h, neg_neg]
  have hI := (hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq
  simp only [hval, tsum_mul_left] at hI
  simp only [vacuumExponent, hlog]
  rw [integral_div, integral_neg, ← hI]
  field_simp
  ring

/-! ### The product over the modes of a box -/

/-- The probability of the vacuum in a box of the size `L` during the time `T`: the product of
`1 - n` over the transverse momenta `2π j/L`, for every crossing and both spin states. -/
noncomputable def boxVacuumProbability (L T F m : ℝ) : ℝ :=
  (∏' j : ℤ × ℤ, (1 - pairProbability F (transverseMass m (2 * π * j.1 / L) (2 * π * j.2 / L))))
    ^ (2 * (crossingModes L T F).ncard)

private theorem hasSum_latticeTheta_sq {s : ℝ} (hs : 0 < s) :
    HasSum (fun j : ℤ × ℤ => Real.exp (-s * (j.1 : ℝ) ^ 2) * Real.exp (-s * (j.2 : ℝ) ^ 2))
      (latticeTheta s ^ 2) := by
  have h := summable_latticeTheta hs
  have hp : Summable fun j : ℤ × ℤ =>
      Real.exp (-s * (j.1 : ℝ) ^ 2) * Real.exp (-s * (j.2 : ℝ) ^ 2) :=
    h.mul_of_nonneg h (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le
  rw [sq]
  exact h.hasSum.mul h.hasSum hp

/-- The sum of `log (1 - n)` over the transverse momenta, as a series of squares of theta
functions. -/
private theorem hasSum_log_box (hF : 0 < F) (hm : 0 < m) (hL : 0 < L) :
    Summable (fun j : ℤ × ℤ => Real.log (1 - pairProbability F
      (transverseMass m (2 * π * j.1 / L) (2 * π * j.2 / L)))) ∧
    ∑' j : ℤ × ℤ, Real.log (1 - pairProbability F
      (transverseMass m (2 * π * j.1 / L) (2 * π * j.2 / L)))
      = -∑' n : ℕ, Real.exp (-(π * m ^ 2 / F)) ^ (n + 1) / ((n : ℝ) + 1) *
          latticeTheta (((n : ℝ) + 1) * (4 * π ^ 3 / (F * L ^ 2))) ^ 2 := by
  set q := Real.exp (-(π * m ^ 2 / F)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := pairProbability_zero_lt_one hF hm
  set t := 4 * π ^ 3 / (F * L ^ 2) with ht
  have ht0 : 0 < t := by positivity
  set e : ℤ × ℤ → ℝ := fun j =>
    Real.exp (-t * (j.1 : ℝ) ^ 2) * Real.exp (-t * (j.2 : ℝ) ^ 2) with he
  have he1 : ∀ j, e j ≤ 1 := fun j => by
    have h1 : ∀ y : ℝ, Real.exp (-t * y ^ 2) ≤ 1 := fun y =>
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (h1 _)).trans (h1 _)
  have he0 : ∀ j, 0 ≤ e j := fun j => by positivity
  have hterm : ∀ j : ℤ × ℤ, pairProbability F
      (transverseMass m (2 * π * j.1 / L) (2 * π * j.2 / L)) = q * e j := fun j => by
    have h1 : ∀ y : ℝ, -(π / F) * (2 * π * y / L) ^ 2 = -t * y ^ 2 := fun y => by
      rw [ht]
      field_simp
      ring
    rw [pairProbability_transverseMass, h1, h1]
  set g : ℕ → ℤ × ℤ → ℝ := fun n j => (q * e j) ^ (n + 1) / ((n : ℝ) + 1) with hg
  have hg0 : ∀ n j, 0 ≤ g n j := fun n j =>
    div_nonneg (pow_nonneg (mul_nonneg hq0 (he0 j)) _) (by positivity)
  have hlog : ∀ j, HasSum (fun n => g n j) (-Real.log (1 - q * e j)) := fun j => by
    refine Real.hasSum_pow_div_log_of_abs_lt_one ?_
    rw [abs_of_nonneg (mul_nonneg hq0 (he0 j))]
    exact (mul_le_of_le_one_right hq0 (he1 j)).trans_lt hq1
  have hrow : ∀ n, HasSum (g n) (q ^ (n + 1) / ((n : ℝ) + 1) *
      latticeTheta (((n : ℝ) + 1) * t) ^ 2) := fun n => by
    refine ((hasSum_latticeTheta_sq (mul_pos (by positivity) ht0)).mul_left
      (q ^ (n + 1) / ((n : ℝ) + 1))).congr_fun fun j => ?_
    have h1 : ∀ y : ℝ, Real.exp (-(((n : ℝ) + 1) * t) * y ^ 2)
        = Real.exp (-t * y ^ 2) ^ (n + 1) := fun y => by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    simp only [hg, he, h1, mul_pow]
    ring
  -- exchange of the two sums of nonnegative terms
  have hbound : Summable fun n : ℕ =>
      q ^ (n + 1) / ((n : ℝ) + 1) * latticeTheta (((n : ℝ) + 1) * t) ^ 2 := by
    have hs : Summable fun n : ℕ => q ^ (n + 1) * latticeTheta t ^ 2 :=
      (((summable_geometric_of_lt_one hq0 hq1).mul_left q).congr
        fun n => (pow_succ' q n).symm).mul_right _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left n.cast_nonneg
    have hθ : latticeTheta (((n : ℝ) + 1) * t) ≤ latticeTheta t := by
      refine Summable.tsum_le_tsum (fun i => Real.exp_le_exp.2 ?_)
        (summable_latticeTheta (mul_pos (by positivity) ht0)) (summable_latticeTheta ht0)
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht0.le hn) (sq_nonneg _)
    refine mul_le_mul (div_le_self (pow_nonneg hq0 _) hn) (pow_le_pow_left₀ ?_ hθ 2)
      (sq_nonneg _) (pow_nonneg hq0 _)
    exact tsum_nonneg fun _ => (Real.exp_pos _).le
  have hprod : Summable fun x : ℕ × (ℤ × ℤ) => g x.1 x.2 := by
    refine (summable_prod_of_nonneg fun x => hg0 x.1 x.2).2 ⟨fun n => (hrow n).summable, ?_⟩
    exact hbound.congr fun n => (hrow n).tsum_eq.symm
  have hcol : Summable fun j => -Real.log (1 - q * e j) :=
    hprod.prod_symm.prod.congr fun j => (hlog j).tsum_eq
  have hex : ∑' j, -Real.log (1 - q * e j)
      = ∑' n : ℕ, q ^ (n + 1) / ((n : ℝ) + 1) * latticeTheta (((n : ℝ) + 1) * t) ^ 2 := by
    have hc : Summable (Function.uncurry g) := hprod
    exact (tsum_congr fun j => (hlog j).tsum_eq.symm).trans
      (hc.tsum_comm.trans (tsum_congr fun n => (hrow n).tsum_eq))
  simp only [hterm]
  refine ⟨by simpa using hcol.neg, ?_⟩
  rw [← hex, tsum_neg, neg_neg]

/-- **The product over the modes of a box**: its logarithm, divided by the volume and the time,
tends to `vacuumExponent` for large boxes. -/
theorem tendsto_log_boxVacuumProbability (hF : 0 < F) (hm : 0 < m) (hT : 0 < T) :
    Tendsto (fun L => Real.log (boxVacuumProbability L T F m) / (L ^ 3 * T)) atTop
      (𝓝 (vacuumExponent F m)) := by
  set q := Real.exp (-(π * m ^ 2 / F)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := pairProbability_zero_lt_one hF hm
  set c := 4 * π ^ 3 / F with hc
  have hc0 : 0 < c := by positivity
  have htc : ∀ L : ℝ, 4 * π ^ 3 / (F * L ^ 2) = c / L ^ 2 := fun L => by
    rw [hc, div_div]
  -- the sum over the transverse momenta, per area
  set S : ℝ → ℝ := fun L => ∑' n : ℕ, q ^ (n + 1) / ((n : ℝ) + 1) *
    (latticeTheta (((n : ℝ) + 1) * (c / L ^ 2)) ^ 2 / L ^ 2) with hS
  have hSlim : Tendsto S atTop
      (𝓝 (∑' n : ℕ, q ^ (n + 1) / ((n : ℝ) + 1) * (π / (((n : ℝ) + 1) * c)))) := by
    obtain ⟨C, hC0, hC⟩ := exists_latticeTheta_pow_sub_one_le 2
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ => q ^ (n + 1) * (1 + C / c)) ?_ (fun n => ?_) ?_
    · exact (((summable_geometric_of_lt_one hq0 hq1).mul_left q).congr
        fun n => (pow_succ' q n).symm).mul_right _
    · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine Tendsto.const_mul _ ?_
      have hsmall : Tendsto (fun L : ℝ => ((n : ℝ) + 1) * (c / L ^ 2)) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · simpa using ((tendsto_const_nhds (x := c)).div_atTop
            (tendsto_pow_atTop two_ne_zero)).const_mul ((n : ℝ) + 1)
        · filter_upwards [eventually_gt_atTop 0] with L hL
          exact mul_pos hn (div_pos hc0 (pow_pos hL 2))
      have h := ((tendsto_sqrt_mul_latticeTheta.comp hsmall).pow 2).mul_const
        (π / (((n : ℝ) + 1) * c))
      rw [one_pow, one_mul] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with L hL
      rw [Function.comp_apply, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    · filter_upwards [eventually_ge_atTop 1] with L hL n
      have hL0 : 0 < L := one_pos.trans_le hL
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left n.cast_nonneg
      have hs : 0 < ((n : ℝ) + 1) * (c / L ^ 2) :=
        mul_pos (by positivity) (div_pos hc0 (pow_pos hL0 2))
      have hθ := hC _ hs
      rw [Real.sq_sqrt hs.le] at hθ
      have h1 : latticeTheta (((n : ℝ) + 1) * (c / L ^ 2)) ^ 2 / L ^ 2 ≤ 1 + C / c := by
        rw [div_le_iff₀ (pow_pos hL0 2)]
        have h2 : C / (((n : ℝ) + 1) * (c / L ^ 2)) ≤ C / c * L ^ 2 := by
          have e : C / (((n : ℝ) + 1) * (c / L ^ 2)) = C / c * L ^ 2 / ((n : ℝ) + 1) := by
            field_simp
          rw [e]
          exact div_le_self (by positivity) hn
        have h3 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL
        linear_combination hθ + h2 + h3
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (div_le_self (pow_nonneg hq0 _) hn) h1 (by positivity) (pow_nonneg hq0 _)
  have hcount := tendsto_ncard_crossingModes hT hF
  have h := (hcount.const_mul 2).mul hSlim.neg
  have hval : 2 * (F / (2 * π)) * -(∑' n : ℕ, q ^ (n + 1) / ((n : ℝ) + 1) *
      (π / (((n : ℝ) + 1) * c))) = vacuumExponent F m := by
    have e : ∀ n : ℕ, q ^ (n + 1) / ((n : ℝ) + 1) * (π / (((n : ℝ) + 1) * c))
        = π / c * (q ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := fun n => by
      field_simp
    rw [vacuumExponent_eq hF hm, ← hq, tsum_congr e, tsum_mul_left, hc]
    field_simp
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  obtain ⟨hs, hsum⟩ := hasSum_log_box hF hm hL
  have hpos : ∀ j : ℤ × ℤ, 0 < 1 - pairProbability F
      (transverseMass m (2 * π * j.1 / L) (2 * π * j.2 / L)) := fun j => by
    refine sub_pos.2 (lt_of_le_of_lt ?_ hq1)
    rw [pairProbability, hq]
    refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ pi_pos.le) hF.le))
    rw [transverseMass, Real.sq_sqrt (by positivity), add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have hSL : S L = (∑' n : ℕ, q ^ (n + 1) / ((n : ℝ) + 1) *
      latticeTheta (((n : ℝ) + 1) * (4 * π ^ 3 / (F * L ^ 2))) ^ 2) / L ^ 2 := by
    rw [hS, ← tsum_div_const]
    exact tsum_congr fun n => by rw [htc, mul_div_assoc]
  rw [boxVacuumProbability, Real.log_pow, ← Real.rexp_tsum_eq_tprod hpos hs, Real.log_exp, hsum,
    ← hq, hSL]
  push_cast
  ring

/-! ### No order of perturbation theory -/

private theorem tendsto_exp_neg_inv_div_pow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun F : ℝ => F ^ 2 * Real.exp (-(a / F)) / F ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) - 2) a ha).comp
    tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with F (hF : 0 < F)
  rw [Function.comp_apply, Real.rpow_sub (inv_pos.2 hF), Real.rpow_natCast,
    Real.rpow_two, inv_pow, inv_pow]
  have e : -a * F⁻¹ = -(a / F) := by ring
  rw [e]
  field_simp

/-- **The rate is smaller than every power of the field.** -/
theorem tendsto_pairRateSpace_div_pow (hm : 0 < m) (n : ℕ) :
    Tendsto (fun F => pairRateSpace F m / F ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_exp_neg_inv_div_pow (mul_pos pi_pos (pow_pos hm 2)) n).const_mul
    (4 * π ^ 3)⁻¹
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with F (hF : 0 < F)
  rw [pairRateSpace_eq hF]
  ring

/-- **Schwinger's series is smaller than every power of the field**: all its Taylor coefficients
at `E = 0` vanish, so that no order of perturbation theory in the field contains it. -/
theorem tendsto_vacuumExponent_div_pow (hm : 0 < m) (n : ℕ) :
    Tendsto (fun F => vacuumExponent F m / F ^ n) (𝓝[>] 0) (𝓝 0) := by
  set Z := ∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ with hZ
  have h := (tendsto_pairRateSpace_div_pow hm n).abs.mul_const Z
  rw [abs_zero, zero_mul] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [self_mem_nhdsWithin] with F (hF : 0 < F)
  set q := Real.exp (-(π * m ^ 2 / F)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := pairProbability_zero_lt_one hF hm
  have hle : ∀ k : ℕ, q ^ (k + 1) / ((k : ℝ) + 1) ^ 2 ≤ q * (((k : ℝ) + 1) ^ 2)⁻¹ := fun k => by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one hq0 hq1.le (Nat.le_add_left 1 k)).trans_eq (pow_one q))
      (by positivity)
  have hs : Summable fun k : ℕ => q ^ (k + 1) / ((k : ℝ) + 1) ^ 2 :=
    Summable.of_nonneg_of_le (fun k => by positivity) hle (summable_inv_succ_sq.mul_left q)
  have hsum : ∑' k : ℕ, q ^ (k + 1) / ((k : ℝ) + 1) ^ 2 ≤ q * Z := by
    rw [hZ, ← tsum_mul_left]
    exact hs.tsum_le_tsum hle (summable_inv_succ_sq.mul_left q)
  have h0 : 0 ≤ ∑' k : ℕ, q ^ (k + 1) / ((k : ℝ) + 1) ^ 2 := tsum_nonneg fun k => by positivity
  have hF2 : 0 ≤ F ^ 2 / (4 * π ^ 3) := by positivity
  have key : ∀ a S : ℝ, 0 ≤ a → 0 ≤ S → S ≤ q * Z →
      ‖-a * S / F ^ n‖ ≤ |a * q / F ^ n| * Z := by
    intro a S ha hS hSq
    rw [Real.norm_eq_abs, neg_mul, neg_div, abs_neg, abs_div, abs_div, abs_mul, abs_mul,
      abs_of_nonneg ha, abs_of_nonneg hS, abs_of_nonneg hq0, div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq ha) (abs_nonneg _)
  rw [vacuumExponent_eq hF hm, pairRateSpace_eq hF, ← hq]
  exact key _ _ hF2 h0 hsum

end PhysicsMath.QuantumFieldTheory.ParticleCreation
