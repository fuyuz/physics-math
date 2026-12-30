module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PhysicsMath.Mathematics.FairSigns
public import PhysicsMath.StatisticalMechanics.NeuralNetworks.Hebb

/-!
# The capacity of Hebb's rule for random patterns

`p` patterns of `N` independent fair signs are stored by Hebb's rule. A neuron of a stored pattern
is out of agreement with its local field if the other patterns disturb it enough. The disturbance is
a sum of `(p - 1)(N - 1)` independent fair signs, and Hoeffding's inequality bounds the probability
of this by `exp (-(N - 1) / (2 (p - 1)))`. Hence for `p ≤ N / (c log N)` a given pattern is a
stable state with probability tending to one if `c > 2`, and all patterns at once if `c ≥ 4`.
McEliece, Posner, Rodemich and Venkatesh show that the constants `2` and `4` are sharp; this
converse is not proved here.

## Physical assumptions
Those of `NeuralNetworks/Hebb.lean`. The patterns are independent fair signs: an input, and an
idealization (real memories are correlated).

## Main definitions
- `IsStrictlyStable J σ`: every neuron has `s_i h_i > 0`

## Main results
- `uniformProbability_gauge`: the terms of the disturbance are independent fair signs
- `uniformProbability_unstable_bit_le`: the bound for one neuron of one pattern
- `uniformProbability_not_isStrictlyStable_le`,
  `uniformProbability_exists_not_isStrictlyStable_le`: for one pattern and for all patterns
- `eventually_one_sub_le_isStrictlyStable`: `c > 2`, one pattern
- `tendsto_uniformProbability_forall_isStrictlyStable`: `c ≥ 4`, all patterns

## Not covered
The converse bounds; the capacity `p ≈ 0.14 N` of the statistical mechanics of Amit, Gutfreund and
Sompolinsky, which allows a small fraction of errors.

## References
- R. J. McEliece, E. C. Posner, E. R. Rodemich, S. S. Venkatesh, *The capacity of the Hopfield
  associative memory*, IEEE Trans. Inf. Theory **33**, 461 (1987), doi 10.1109/TIT.1987.1057328
- D. J. Amit, H. Gutfreund, H. Sompolinsky, *Spin-glass models of neural networks*, Phys. Rev. A
  **32**, 1007 (1985), doi 10.1103/PhysRevA.32.1007
-/

@[expose] public section

open Real Finset Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.NeuralNetworks

open Mathematics OrderingDynamics

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

/-- A state is **strictly stable** if every neuron agrees with a local field that does not
vanish. -/
def IsStrictlyStable (J : V → V → ℝ) (σ : V → ℤˣ) : Prop :=
  ∀ i, 0 < spin σ i * localField J 0 σ i

omit [DecidableEq P] [Fintype P] in
theorem IsStrictlyStable.isStable {J : V → V → ℝ} {σ : V → ℤˣ} (h : IsStrictlyStable J σ) :
    IsStable J σ := fun i => (h i).le

/-- The change of variables that turns the terms `ξ^ν_i ξ^μ_i ξ^μ_j ξ^ν_j` with `ν ≠ μ`, `j ≠ i`
into signs of the patterns themselves. -/
def crosstalkGauge (μ : P) (i : V) (ξ : P → V → ℤˣ) : P → V → ℤˣ :=
  fun ν j => if ν ≠ μ ∧ j ≠ i then ξ ν i * ξ μ i * ξ μ j * ξ ν j else ξ ν j

omit [Fintype V] [Fintype P] in
theorem crosstalkGauge_involutive (μ : P) (i : V) :
    Function.Involutive (crosstalkGauge μ i) := fun ξ => by
  funext ν j
  have hμ : ∀ k, crosstalkGauge μ i ξ μ k = ξ μ k := fun k => by simp [crosstalkGauge]
  have hi : ∀ ν, crosstalkGauge μ i ξ ν i = ξ ν i := fun ν => by simp [crosstalkGauge]
  rw [crosstalkGauge, hμ, hμ, hi]
  split_ifs with h
  · rw [crosstalkGauge, ite_eq_left h, ← mul_assoc, Int.units_mul_self, one_mul]
  · rw [crosstalkGauge, ite_eq_right h]

/-- **The terms of the disturbance are independent fair signs**: the change of variables that makes
them coordinates of the array of signs does not change the law of the array. -/
theorem uniformProbability_gauge (μ : P) (i : V) (A : (P → V → ℤˣ) → Prop) :
    uniformProbability (fun ξ => A (crosstalkGauge μ i ξ)) = uniformProbability A :=
  uniformProbability_comp_equiv ((crosstalkGauge_involutive μ i).toPerm _) A

/-- The field at a neuron of a stored pattern: the signal `N - 1` and the sum of the disturbing
terms. -/
theorem spin_mul_localField_hebb_self (ξ : P → V → ℤˣ) (μ : P) (i : V) :
    spin (ξ μ) i * localField (hebb ξ) 0 (ξ μ) i
      = (((Fintype.card V : ℝ) - 1)
          + ∑ k ∈ univ.erase μ ×ˢ univ.erase i, signValue (crosstalkGauge μ i ξ k.1 k.2))
        / Fintype.card V := by
  have h : ∀ j ∈ univ.erase i, hebb ξ i j * spin (ξ μ) j
      = (∑ ν, spin (ξ ν) i * spin (ξ ν) j * spin (ξ μ) j) / Fintype.card V := fun j hj => by
    rw [hebb, ite_eq_right (ne_of_mem_erase hj).symm, div_mul_eq_mul_div, sum_mul]
  have hterm : ∀ j ∈ univ.erase i,
      spin (ξ μ) i * ∑ ν, spin (ξ ν) i * spin (ξ ν) j * spin (ξ μ) j
        = 1 + ∑ ν ∈ univ.erase μ, signValue (crosstalkGauge μ i ξ ν j) := fun j hj => by
    rw [mul_sum, ← add_sum_erase _ _ (mem_univ μ)]
    congr 1
    · rw [show spin (ξ μ) i * (spin (ξ μ) i * spin (ξ μ) j * spin (ξ μ) j)
          = (spin (ξ μ) i * spin (ξ μ) i) * (spin (ξ μ) j * spin (ξ μ) j) by ring,
        spin_mul_self, spin_mul_self, one_mul]
    · refine sum_congr rfl fun ν hν => ?_
      rw [crosstalkGauge, ite_eq_left ⟨ne_of_mem_erase hν, ne_of_mem_erase hj⟩]
      simp only [map_mul, spin]
      ring
  have hcard : (∑ _j ∈ univ.erase i, (1 : ℝ)) = (Fintype.card V : ℝ) - 1 := by
    rw [sum_erase_eq_sub (mem_univ i), sum_const, card_univ, nsmul_one]
  rw [localField, Pi.zero_apply, add_zero, sum_congr rfl h, ← sum_div, ← mul_div_assoc, mul_sum,
    sum_congr rfl hterm, sum_add_distrib, hcard, sum_product_right]

/-- **The probability that a given neuron of a given pattern is not strictly stable** is at most
`exp (-(N - 1) / (2 (p - 1)))`. -/
theorem uniformProbability_unstable_bit_le (μ : P) (i : V) :
    uniformProbability (fun ξ : P → V → ℤˣ => spin (ξ μ) i * localField (hebb ξ) 0 (ξ μ) i ≤ 0)
      ≤ exp (-((Fintype.card V : ℝ) - 1) / (2 * ((Fintype.card P : ℝ) - 1))) := by
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  have hN1 : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  set S : Finset (P × V) := univ.erase μ ×ˢ univ.erase i with hS
  have hScard : (S.card : ℝ) = ((Fintype.card P : ℝ) - 1) * ((Fintype.card V : ℝ) - 1) := by
    rw [hS, card_product, card_erase_of_mem (mem_univ μ), card_erase_of_mem (mem_univ i),
      card_univ, card_univ, Nat.cast_mul,
      Nat.cast_pred (Fintype.card_pos_iff.2 ⟨μ⟩), Nat.cast_pred (Fintype.card_pos_iff.2 ⟨i⟩)]
  have h1 : uniformProbability (fun ξ : P → V → ℤˣ =>
        spin (ξ μ) i * localField (hebb ξ) 0 (ξ μ) i ≤ 0)
      ≤ uniformProbability (fun η : P → V → ℤˣ =>
        ∑ k ∈ S, signValue (η k.1 k.2) ≤ -((Fintype.card V : ℝ) - 1)) := by
    refine le_trans ?_ (uniformProbability_gauge μ i _).le
    refine uniformProbability_mono fun ξ h => ?_
    rw [spin_mul_localField_hebb_self, div_le_iff₀ hN, zero_mul] at h
    linarith
  have h2 : uniformProbability (fun η : P → V → ℤˣ =>
        ∑ k ∈ S, signValue (η k.1 k.2) ≤ -((Fintype.card V : ℝ) - 1))
      = uniformProbability (fun σ : P × V → ℤˣ =>
        ∑ k ∈ S, signValue (σ k) ≤ -((Fintype.card V : ℝ) - 1)) :=
    uniformProbability_comp_equiv (Equiv.curry P V ℤˣ).symm
      (fun σ : P × V → ℤˣ => ∑ k ∈ S, signValue (σ k) ≤ -((Fintype.card V : ℝ) - 1))
  refine h1.trans (h2.trans_le ?_)
  refine (uniformProbability_sum_signValue_le S (sub_nonneg.2 hN1)).trans (le_of_eq ?_)
  congr 1
  rw [hScard]
  rcases eq_or_ne ((Fintype.card V : ℝ) - 1) 0 with h | h
  · rw [h]
    simp
  · field_simp

/-- With a single pattern and at least two neurons no neuron is disturbed. -/
theorem uniformProbability_unstable_bit_of_card_eq_one (μ : P) (i : V)
    (hP : Fintype.card P = 1) (hV : 2 ≤ Fintype.card V) :
    uniformProbability (fun ξ : P → V → ℤˣ => spin (ξ μ) i * localField (hebb ξ) 0 (ξ μ) i ≤ 0)
      = 0 := by
  refine uniformProbability_eq_zero fun ξ => not_le.2 ?_
  have h : (univ.erase μ : Finset P) = ∅ := by
    rw [← card_eq_zero, card_erase_of_mem (mem_univ μ), card_univ, hP]
  have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  rw [spin_mul_localField_hebb_self, h, empty_product, sum_empty, add_zero]
  exact div_pos (by linarith) (by linarith)

private theorem uniformProbability_not_isStrictlyStable_le_sum (μ : P) :
    uniformProbability (fun ξ : P → V → ℤˣ => ¬IsStrictlyStable (hebb ξ) (ξ μ))
      ≤ ∑ i : V, uniformProbability
          (fun ξ : P → V → ℤˣ => spin (ξ μ) i * localField (hebb ξ) 0 (ξ μ) i ≤ 0) := by
  refine le_trans (uniformProbability_mono fun ξ h => ?_) (uniformProbability_exists_le _)
  simpa [IsStrictlyStable] using h

/-- **One pattern**: the probability that it is not strictly stable is at most `N` times the bound
for one neuron. -/
theorem uniformProbability_not_isStrictlyStable_le (μ : P) :
    uniformProbability (fun ξ : P → V → ℤˣ => ¬IsStrictlyStable (hebb ξ) (ξ μ))
      ≤ Fintype.card V
        * exp (-((Fintype.card V : ℝ) - 1) / (2 * ((Fintype.card P : ℝ) - 1))) := by
  refine (uniformProbability_not_isStrictlyStable_le_sum μ).trans ?_
  refine (sum_le_sum fun i _ => uniformProbability_unstable_bit_le μ i).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- **All patterns at once**: the probability that some pattern is not strictly stable is at most
`p N` times the bound for one neuron. -/
theorem uniformProbability_exists_not_isStrictlyStable_le :
    uniformProbability (fun ξ : P → V → ℤˣ => ∃ μ, ¬IsStrictlyStable (hebb ξ) (ξ μ))
      ≤ Fintype.card P * (Fintype.card V
        * exp (-((Fintype.card V : ℝ) - 1) / (2 * ((Fintype.card P : ℝ) - 1)))) := by
  refine (uniformProbability_exists_le _).trans ?_
  refine (sum_le_sum fun μ _ => uniformProbability_not_isStrictlyStable_le μ).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

/-! ### Large networks -/

/-- For `p ≤ N / (c log N)` patterns, the probability that a given neuron is not strictly stable
is at most `N^(-(c/2)(1 - 1/N))`. -/
private theorem uniformProbability_unstable_bit_le_of_le {N p : ℕ} {c : ℝ} (hc : 0 < c)
    (hN : 2 ≤ N) (hp : (p : ℝ) ≤ N / (c * log N)) (μ : Fin p) (i : Fin N) :
    uniformProbability (fun ξ : Fin p → Fin N → ℤˣ =>
        spin (ξ μ) i * localField (hebb ξ) 0 (ξ μ) i ≤ 0)
      ≤ exp (-(c / 2) * log N + c / 2 * (log N / N)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < log N := log_pos (by linarith)
  rcases (show 1 ≤ p from μ.pos).eq_or_lt with h1 | h1
  · rw [uniformProbability_unstable_bit_of_card_eq_one μ i (by simp [← h1]) (by simpa using hN)]
    exact (exp_pos _).le
  refine (uniformProbability_unstable_bit_le μ i).trans (exp_le_exp.2 ?_)
  simp only [Fintype.card_fin]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast h1
  have hpc : (p : ℝ) * (c * log N) ≤ N := (le_div_iff₀ (mul_pos hc hlog)).1 hp
  have hN0 : (0 : ℝ) < N := by linarith
  have e : -(c / 2) * log N + c / 2 * (log N / N) = -(c * log N * (N - 1) / (2 * N)) := by
    field_simp
    ring
  rw [e, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by linarith) (by linarith)]
  have h3 : ((p : ℝ) - 1) * (c * log N) ≤ N := by nlinarith [mul_pos hc hlog]
  nlinarith [mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 * (N - 1) by linarith)]

private theorem tendsto_log_natCast_div :
    Tendsto (fun N : ℕ => log N / N) atTop (𝓝 0) :=
  (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

private theorem tendsto_log_natCast : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- **Capacity for one pattern**: if `p ≤ N / (c log N)` with `c > 2`, every given one of the
patterns is strictly stable with a probability that tends to one, uniformly in the pattern. -/
theorem eventually_one_sub_le_isStrictlyStable {p : ℕ → ℕ} {c : ℝ} (hc : 2 < c)
    (hp : ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ N / (c * log N)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ μ : Fin (p N),
      1 - ε ≤ uniformProbability
        (fun ξ : Fin (p N) → Fin N → ℤˣ => IsStrictlyStable (hebb ξ) (ξ μ)) := by
  have hlim : Tendsto (fun N : ℕ => exp ((1 - c / 2) * log N + c / 2 * (log N / N))) atTop
      (𝓝 0) := by
    refine tendsto_exp_atBot.comp ?_
    exact (tendsto_log_natCast.const_mul_atTop_of_neg (by linarith)).atBot_add
      (tendsto_log_natCast_div.const_mul _)
  filter_upwards [hp, eventually_ge_atTop 2, hlim.eventually_le_const hε] with N hpN hN hsmall μ
  have h := (uniformProbability_not_isStrictlyStable_le_sum (V := Fin N) μ).trans
    (sum_le_sum fun i _ => uniformProbability_unstable_bit_le_of_le (by linarith) hN hpN μ i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, uniformProbability_not] at h
  have e : (N : ℝ) * exp (-(c / 2) * log N + c / 2 * (log N / N))
      = exp ((1 - c / 2) * log N + c / 2 * (log N / N)) := by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    conv_lhs => enter [1]; rw [← exp_log hN0]
    rw [← exp_add]
    congr 1
    ring
  rw [e] at h
  linarith

/-- **Capacity for all patterns**: if `p ≤ N / (c log N)` with `c ≥ 4`, the probability that all
patterns are strictly stable at once tends to one. -/
theorem tendsto_uniformProbability_forall_isStrictlyStable {p : ℕ → ℕ} {c : ℝ} (hc : 4 ≤ c)
    (hp : ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ N / (c * log N)) :
    Tendsto (fun N => uniformProbability
      (fun ξ : Fin (p N) → Fin N → ℤˣ => ∀ μ, IsStrictlyStable (hebb ξ) (ξ μ))) atTop (𝓝 1) := by
  have hlim : Tendsto (fun N : ℕ => 1 - exp (c / 2 * (log N / N)) / (c * log N)) atTop
      (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => exp (c / 2 * (log N / N))) atTop (𝓝 1) := by
      have h := (continuous_exp.tendsto _).comp (tendsto_log_natCast_div.const_mul (c / 2))
      rw [mul_zero, exp_zero] at h
      exact h
    simpa using (h1.div_atTop
      (tendsto_log_natCast.const_mul_atTop (by linarith : (0 : ℝ) < c))).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => uniformProbability_le_one _)
  filter_upwards [hp, eventually_ge_atTop 2] with N hpN hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hlog : 0 < log N := log_pos (by exact_mod_cast hN)
  have h := (uniformProbability_exists_le (fun (μ : Fin (p N)) (ξ : Fin (p N) → Fin N → ℤˣ) =>
      ¬IsStrictlyStable (hebb ξ) (ξ μ))).trans
    (sum_le_sum fun μ _ => (uniformProbability_not_isStrictlyStable_le_sum (V := Fin N) μ).trans
      (sum_le_sum fun i _ =>
        uniformProbability_unstable_bit_le_of_le (by linarith) hN hpN μ i))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hnot := uniformProbability_not (fun ξ : Fin (p N) → Fin N → ℤˣ =>
    ∀ μ, IsStrictlyStable (hebb ξ) (ξ μ))
  simp only [not_forall] at hnot
  rw [hnot] at h
  have hbound : (p N : ℝ) * ((N : ℝ) * exp (-(c / 2) * log N + c / 2 * (log N / N)))
      ≤ exp (c / 2 * (log N / N)) / (c * log N) := by
    have hc0 : 0 < c * log N := mul_pos (by linarith) hlog
    have h4 : (N : ℝ) * N * exp (-(c / 2) * log N) ≤ 1 := by
      have e : (N : ℝ) * N = exp (2 * log N) := by
        rw [two_mul, exp_add, exp_log hN0]
      rw [e, ← exp_add]
      exact exp_le_one_iff.2 (by nlinarith)
    calc (p N : ℝ) * ((N : ℝ) * exp (-(c / 2) * log N + c / 2 * (log N / N)))
        ≤ N / (c * log N) * ((N : ℝ) * exp (-(c / 2) * log N + c / 2 * (log N / N))) :=
          mul_le_mul_of_nonneg_right hpN (by positivity)
      _ = (N * N * exp (-(c / 2) * log N)) * (exp (c / 2 * (log N / N)) / (c * log N)) := by
          rw [exp_add]
          ring
      _ ≤ 1 * (exp (c / 2 * (log N / N)) / (c * log N)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := one_mul _
  linarith

end PhysicsMath.StatisticalMechanics.NeuralNetworks
