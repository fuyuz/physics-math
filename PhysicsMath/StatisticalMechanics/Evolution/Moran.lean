module

public import PhysicsMath.StatisticalMechanics.EnzymeKinetics.Absorption
public import PhysicsMath.StatisticalMechanics.EscapeRates.Chain

/-!
# Moran's process: chance and selection in a finite population

A population of `N` individuals, `i` of them mutants of relative fitness `r`. In one event an
individual reproduces, chosen with a probability proportional to its fitness, and its offspring
replaces an individual chosen at random. The events happen at the rate `1`.

The probability that the mutants take over is the only solution of the harmonic equation with the
values `0` and `1` at the ends, `(1 - r^{-i})/(1 - r^{-N})`, and `i/N` for `r = 1`. It is the limit
`t → ∞` of the probability to be in the state `N`. A single better mutant in a large population
takes over only with the probability `1 - 1/r`.

## Physical assumptions
The number of mutants is a Markov jump process (`StochasticThermodynamics/Postulates.lean`). The
rules of reproduction are inputs that describe the population.

## Main definitions
- `moranRates N r`, `fixationProbability N r i`

## Main results
- `fixationProbability_harmonic`, `eq_fixationProbability_of_harmonic`
- `tendsto_probability_fixation`: **the probability that the mutants take over**
- `tendsto_fixationProbability_one`: it tends to `1 - 1/r` for `N → ∞`
- `neutral_substitution_rate`: **Kimura**: neutral mutations take over at the rate at which they
  arise in one individual

Not covered: the time to fixation, mutations during the fixation, several types.

## References
- P. A. P. Moran, *Random processes in genetics*, Math. Proc. Camb. Philos. Soc. **54**, 60
  (1958), doi 10.1017/S0305004100033193
- M. Kimura, *Evolutionary Rate at the Molecular Level*, Nature **217**, 624 (1968),
  doi 10.1038/217624a0
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Evolution

open StochasticThermodynamics EscapeRates EnzymeKinetics

variable {N : ℕ} {r : ℝ}

/-- The rate of `i → i + 1`: a mutant reproduces and replaces a resident. -/
noncomputable def moranUp (N : ℕ) (r : ℝ) (i : ℕ) : ℝ :=
  r * i / (r * i + (N - i)) * ((N - i) / N)

/-- The rate of `i → i - 1`: a resident reproduces and replaces a mutant. -/
noncomputable def moranDown (N : ℕ) (r : ℝ) (i : ℕ) : ℝ :=
  (N - i) / (r * i + (N - i)) * (i / N)

/-- The rates of Moran's process on the numbers `0, …, N` of mutants. -/
noncomputable def moranRates (N : ℕ) (r : ℝ) : Fin (N + 1) → Fin (N + 1) → ℝ :=
  chainRates N (moranUp N r) (moranDown N r)

/-- **The fixation probability** of `i` mutants of relative fitness `r`. -/
noncomputable def fixationProbability (N : ℕ) (r : ℝ) (i : ℕ) : ℝ :=
  if r = 1 then i / N else (1 - r⁻¹ ^ i) / (1 - r⁻¹ ^ N)

private theorem sum_chainRates_mul (n : ℕ) (u v g : ℕ → ℝ) (i : Fin (n + 1)) (h0 : 0 < (i : ℕ))
    (hn : (i : ℕ) < n) :
    ∑ j : Fin (n + 1), chainRates n u v i j * (g j - g i)
      = u i * (g (i + 1) - g i) + v i * (g (i - 1) - g i) := by
  have hsplit : ∀ j : Fin (n + 1), chainRates n u v i j * (g j - g i)
      = (if j = ⟨i + 1, by omega⟩ then u i * (g (i + 1) - g i) else 0)
        + if j = ⟨i - 1, by omega⟩ then v i * (g (i - 1) - g i) else 0 := by
    intro j
    simp only [chainRates, Fin.ext_iff]
    split_ifs with h1 h2 h3 h4 h5 <;> first
      | omega
      | (rw [h1, add_zero])
      | (rw [show (j : ℕ) = i - 1 by omega, zero_add])
      | (rw [zero_mul, add_zero])
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem denom_pos (hr : 0 < r) {i : ℕ} (hi : i < N) : 0 < r * i + (N - i) := by
  have : (i : ℝ) < N := by exact_mod_cast hi
  exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le (Nat.cast_nonneg _)) (sub_pos.2 this)

/-- A resident reproduces `r` times less often than a mutant: `up = r · down`. -/
private theorem moranUp_eq (i : ℕ) : moranUp N r i = r * moranDown N r i := by
  unfold moranUp moranDown
  ring

private theorem moranDown_pos (hr : 0 < r) {i : ℕ} (h0 : 0 < i) (hi : i < N) :
    0 < moranDown N r i := by
  have h1 : (i : ℝ) < N := by exact_mod_cast hi
  have h2 : (0 : ℝ) < i := by exact_mod_cast h0
  exact mul_pos (div_pos (sub_pos.2 h1) (denom_pos hr hi)) (div_pos h2 (h2.trans h1))

private theorem moranDown_nonneg (hr : 0 < r) {i : ℕ} (hi : i ≤ N) : 0 ≤ moranDown N r i := by
  have h1 : (i : ℝ) ≤ N := by exact_mod_cast hi
  have h2 := sub_nonneg.2 h1
  exact mul_nonneg (div_nonneg h2 (add_nonneg (mul_nonneg hr.le (Nat.cast_nonneg _)) h2))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem isRateMatrix_moranRates (hr : 0 < r) : IsRateMatrix (moranRates N r) := by
  intro i j _
  have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.isLt
  unfold moranRates chainRates
  split_ifs
  · rw [moranUp_eq]
    exact mul_nonneg hr.le (moranDown_nonneg hr hi)
  · exact moranDown_nonneg hr hi
  · exact le_rfl

/-- The states without mutants and with mutants only are never left. -/
theorem moranRates_absorbing {i : Fin (N + 1)} (hi : i ∈ ({0, Fin.last N} : Finset (Fin (N + 1))))
    (j : Fin (N + 1)) : moranRates N r i j = 0 := by
  rw [Finset.mem_insert, Finset.mem_singleton] at hi
  unfold moranRates chainRates moranUp moranDown
  rcases hi with rfl | rfl <;> simp

private theorem interior_of_notMem {i : Fin (N + 1)}
    (hi : i ∉ ({0, Fin.last N} : Finset (Fin (N + 1)))) : 0 < (i : ℕ) ∧ (i : ℕ) < N := by
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  exact ⟨Nat.pos_of_ne_zero fun h => hi.1 (Fin.ext h), Fin.val_lt_last hi.2⟩

private theorem canReach_moran (hr : 0 < r) :
    CanReach (moranRates N r) {0, Fin.last N} := by
  set R : Fin (N + 1) → Fin (N + 1) → Prop := fun x y => x ≠ y ∧ 0 < moranRates N r x y with hR
  -- from a state with both types the number of mutants can fall to zero
  have down : ∀ k (hk : k < N), Relation.ReflTransGen R ⟨k, by omega⟩ 0 := by
    intro k
    induction k with
    | zero => exact fun _ => Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      have h1 : ¬ k = k + 1 + 1 := by omega
      refine Relation.ReflTransGen.head (b := ⟨k, by omega⟩) ⟨by simp [Fin.ext_iff], ?_⟩
        (ih (by omega))
      simp only [moranRates, chainRates, h1, ite_false, ite_true]
      exact moranDown_pos hr (Nat.succ_pos k) hk
  intro i
  rcases eq_or_lt_of_le (Fin.le_last i) with h | h
  · exact ⟨i, by simp [h], Relation.ReflTransGen.refl⟩
  · exact ⟨0, Finset.mem_insert_self _ _, down i (by exact_mod_cast h)⟩

theorem fixationProbability_zero : fixationProbability N r 0 = 0 := by
  unfold fixationProbability
  split_ifs <;> simp

private theorem one_sub_inv_pow_ne_zero (hr : 0 < r) (h1 : r ≠ 1) (hN : N ≠ 0) :
    1 - r⁻¹ ^ N ≠ 0 := by
  rw [sub_ne_zero, ne_comm, Ne, pow_eq_one_iff_of_nonneg (inv_nonneg.2 hr.le) hN, inv_eq_one]
  exact h1

theorem fixationProbability_self (hr : 0 < r) (hN : N ≠ 0) : fixationProbability N r N = 1 := by
  unfold fixationProbability
  split_ifs with h
  · exact div_self (Nat.cast_ne_zero.2 hN)
  · exact div_self (one_sub_inv_pow_ne_zero hr h hN)

/-- The increments of the fixation probability decrease by the factor `r`. -/
private theorem fixationProbability_increments (hr : 0 < r) (k : ℕ) :
    r * (fixationProbability N r (k + 2) - fixationProbability N r (k + 1))
      = fixationProbability N r (k + 1) - fixationProbability N r k := by
  unfold fixationProbability
  split_ifs with h
  · rw [h, one_mul]
    push_cast
    ring
  · have e : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    rw [pow_succ r⁻¹ (k + 1), pow_succ r⁻¹ k]
    linear_combination (r⁻¹ ^ k * (1 - r⁻¹) / (1 - r⁻¹ ^ N)) * e

/-- **The fixation probability solves the harmonic equation.** -/
theorem fixationProbability_harmonic (hr : 0 < r) (i : Fin (N + 1))
    (hi : i ∉ ({0, Fin.last N} : Finset (Fin (N + 1)))) :
    ∑ j : Fin (N + 1), moranRates N r i j
      * (fixationProbability N r j - fixationProbability N r i) = 0 := by
  obtain ⟨h0, hn⟩ := interior_of_notMem hi
  unfold moranRates
  rw [sum_chainRates_mul N _ _ (fun k => fixationProbability N r k) i h0 hn, moranUp_eq]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h0
  have h := fixationProbability_increments (N := N) hr k
  rw [hk, Nat.add_sub_cancel]
  linear_combination moranDown N r (k + 1) * h

/-- **It is the only solution** with the value `0` without mutants and `1` with mutants only. -/
theorem eq_fixationProbability_of_harmonic (hr : 0 < r) {h : Fin (N + 1) → ℝ}
    (hh : ∀ i ∉ ({0, Fin.last N} : Finset (Fin (N + 1))),
      ∑ j, moranRates N r i j * (h j - h i) = 0) (h0 : h 0 = 0) (h1 : h (Fin.last N) = 1) :
    h = fun i : Fin (N + 1) => fixationProbability N r i := by
  -- the two boundary values force `N ≠ 0`
  have hN : N ≠ 0 := by
    rintro rfl
    rw [Fin.last_zero, h0] at h1
    exact zero_ne_one h1
  refine eq_of_harmonic (isRateMatrix_moranRates hr)
    (fun i hi => moranRates_absorbing hi) (canReach_moran hr) hh
    (fixationProbability_harmonic hr) fun a ha => ?_
  rw [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · rw [h0, Fin.val_zero, fixationProbability_zero]
  · rw [h1, Fin.val_last, fixationProbability_self hr hN]

/-- **The probability that the mutants take over**: for a population that starts with `i` mutants,
the probability to consist of mutants at the time `t` tends to the fixation probability. -/
theorem tendsto_probability_fixation (hr : 0 < r) (hN : N ≠ 0) (i : Fin (N + 1))
    {p : ℝ → Fin (N + 1) → ℝ}
    (hp : SolvesMasterEquation (fun _ => moranRates N r) p (Ici 0)) (h0 : p 0 = Pi.single i 1) :
    Tendsto (fun t => p t (Fin.last N)) atTop (𝓝 (fixationProbability N r i)) := by
  have h := tendsto_probability_absorbed (h := fun j : Fin (N + 1) => fixationProbability N r j)
    (isRateMatrix_moranRates hr) (fun j hj => moranRates_absorbing hj) (canReach_moran hr)
    (fixationProbability_harmonic hr) (T := Fin.last N) (by simp)
    (by rw [Fin.val_last, fixationProbability_self hr hN])
    (fun a ha hne => by
      rw [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact fixationProbability_zero
      · exact absurd rfl hne)
    hp (fun j => by
      rw [h0]
      exact (Pi.single_nonneg.2 zero_le_one : (0 : Fin (N + 1) → ℝ) ≤ Pi.single i 1) j)
  have e : ∑ j : Fin (N + 1), p 0 j * fixationProbability N r j = fixationProbability N r i := by
    simp [h0, Pi.single_apply]
  rwa [e] at h

/-- **A single better mutant in a large population** takes over with the probability
`1 - 1/r`. -/
theorem tendsto_fixationProbability_one (hr : 1 < r) :
    Tendsto (fun N => fixationProbability N r 1) atTop (𝓝 (1 - r⁻¹)) := by
  have h0 : Tendsto (fun N => r⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (zero_le_one.trans hr.le))
      (inv_lt_one_of_one_lt₀ hr)
  have h := (tendsto_const_nhds (x := 1 - r⁻¹)).div (h0.const_sub 1) (by norm_num)
  rw [sub_zero, div_one] at h
  refine h.congr fun N => ?_
  simp [fixationProbability, hr.ne']

/-- **Kimura**: if each of `N` individuals gets a new neutral mutation at the rate `u`, then
`N u` mutants arise per unit time and each takes over with the probability `1/N`, so neutral
mutations are fixed at the rate `u`, whatever the size of the population. -/
theorem neutral_substitution_rate (hN : N ≠ 0) (u : ℝ) :
    N * u * fixationProbability N 1 1 = u := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [fixationProbability, ite_true, Nat.cast_one]
  field_simp

end PhysicsMath.StatisticalMechanics.Evolution
