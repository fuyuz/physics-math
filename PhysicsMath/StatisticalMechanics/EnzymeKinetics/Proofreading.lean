module

public import PhysicsMath.StatisticalMechanics.EnzymeKinetics.Absorption
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary

/-!
# Kinetic proofreading

Two kinds of molecules, right and wrong, differ only in the rate at which they leave an enzyme:
`kR < kW`.

**In equilibrium.** The site is free (`0`), has the molecule bound (`1`) or bound and activated
(`2`), with jumps in both directions along the triangle. Binding and activation have the same rates
for both kinds, and both rates of leaving are proportional to the off-rate `κ` of the kind. If the
rates have detailed balance, the activated state is occupied, relative to the free state, in the
ratio `kR/kW` for the wrong kind compared with the right one: fixed by the binding energies,
whatever the other rates are.

**With driven steps.** A molecule passes `n` stages one after the other. At stage `i` it goes on at
the rate `q i` and never comes back, or leaves at the rate `κ`. It passes all stages with the
probability `∏ q i/(q i + κ)`, so the ratio of wrong to right is `∏ (q i + kR)/(q i + kW)`. This
is larger than `(kR/kW)^n` and tends to it for `q → 0`, but then also the right molecule hardly
arrives.

## Physical assumptions
The molecule and the site are a Markov jump process (`StochasticThermodynamics/Postulates.lean`).
The rates are inputs that describe the system. The stages of the driven process are irreversible;
this needs a source of free energy that is not described here.

## Main definitions
- `triangleRates`: the three states in equilibrium
- `stageRates q κ`: the driven stages; `passProbability q κ = ∏ q i/(q i + κ)`
- `errorFraction q kR kW = ∏ (q i + kR)/(q i + kW)`

## Main results
- `activated_ratio_eq`: **in equilibrium the discrimination is `kR/kW`**
- `tendsto_probability_passed`: the probability that the molecule passes all stages
- `passProbability_div`: the ratio of wrong to right
- `pow_lt_errorFraction`, `tendsto_errorFraction`, `tendsto_passProbability_zero`: **the bound
  `(kR/kW)^n` is approached only when nothing arrives**
- `proofreading_one_stage`: one stage of proofreading after equilibrium binding

Not covered: the free energy that drives the stages, the mean time, stages that are partly
reversible.

## References
- J. J. Hopfield, *Kinetic Proofreading: A New Mechanism for Reducing Errors in Biosynthetic
  Processes Requiring High Specificity*, Proc. Natl. Acad. Sci. **71**, 4135 (1974),
  doi 10.1073/pnas.71.10.4135
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.EnzymeKinetics

open StochasticThermodynamics EscapeRates Canonical

/-! ### Equilibrium -/

/-- The rates of the triangle free `0` – bound `1` – activated `2`: binding `a`, leaving from the
bound state `κ`, activation `m` and its reverse `m'`, leaving from the activated state `g κ`, and
the direct way from the free to the activated state `a'`. -/
def triangleRates (a a' m m' g κ : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, a, a'], ![κ, 0, m], ![g * κ, m', 0]]

variable {a a' m m' g κ kR kW : ℝ}

/-- With `a m g = a' m'` the stationary state has detailed balance. -/
theorem stationary_triangle_ratio (ha : 0 < a) (ha' : 0 < a') (hm : 0 < m) (hm' : 0 < m')
    (hg : 0 < g) (hκ : 0 < κ) (hdb : a * m * g = a' * m') {p : Fin 3 → ℝ}
    (hp : IsDistribution p) (hs : IsStationaryDistribution (triangleRates a a' m m' g κ) p) :
    p 2 / p 0 = a * m / (κ * m') := by
  have hr : IsRateMatrix (triangleRates a a' m m' g κ) := by
    intro i j _
    fin_cases i <;> fin_cases j <;> simp [triangleRates] <;> positivity
  have hirr : IsIrreducible (triangleRates a a' m m' g κ) := by
    have h : ∀ i j : Fin 3, i ≠ j →
        Relation.ReflTransGen (fun x y => x ≠ y ∧ 0 < triangleRates a a' m m' g κ x y) i j := by
      intro i j hij
      refine Relation.ReflTransGen.single ⟨hij, ?_⟩
      fin_cases i <;> fin_cases j <;> simp [triangleRates] at hij ⊢ <;> positivity
    intro i j
    rcases eq_or_ne i j with rfl | hij
    exacts [Relation.ReflTransGen.refl, h i j hij]
  set w : Fin 3 → ℝ := ![1, a / κ, a * m / (κ * m')] with hw
  have hw0 : ∀ i, 0 < w i := fun i => by fin_cases i <;> simp [hw] <;> positivity
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw0 i) Finset.univ_nonempty
  have hdet : ∀ i j : Fin 3, w i * triangleRates a a' m m' g κ i j
      = w j * triangleRates a a' m m' g κ j i := by
    have h2 : a * m / (κ * m') * (g * κ) = a' := by
      field_simp
      linear_combination hdb
    have h1 : a / κ * m = a * m / (κ * m') * m' := by field_simp
    have h0 : a / κ * κ = a := by field_simp
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hw, triangleRates, h0, h1, h2]
  have hq : IsDistribution fun i => w i / ∑ j, w j :=
    ⟨fun i => div_nonneg (hw0 i).le hW.le, by rw [← Finset.sum_div, div_self hW.ne']⟩
  have hqs : IsStationaryDistribution (triangleRates a a' m m' g κ) fun i => w i / ∑ j, w j := by
    intro i
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold flux
    rcases eq_or_ne j i with rfl | hji
    · simp
    rw [ite_eq_right hji, ite_eq_right hji.symm, div_mul_eq_mul_div, div_mul_eq_mul_div, hdet,
      sub_self]
  rw [eq_stationaryDistribution hr hirr hp hs, ← eq_stationaryDistribution hr hirr hq hqs,
    div_div_div_cancel_right₀ hW.ne']
  simp [hw]

/-- **In equilibrium the discrimination is fixed by the off-rates**: the occupation of the
activated state relative to the free one, wrong compared with right, is `kR/kW`, whatever the
other rates are. -/
theorem activated_ratio_eq (ha : 0 < a) (ha' : 0 < a') (hm : 0 < m) (hm' : 0 < m') (hg : 0 < g)
    (hR : 0 < kR) (hW : 0 < kW) (hdb : a * m * g = a' * m') {pR pW : Fin 3 → ℝ}
    (hpR : IsDistribution pR) (hsR : IsStationaryDistribution (triangleRates a a' m m' g kR) pR)
    (hpW : IsDistribution pW) (hsW : IsStationaryDistribution (triangleRates a a' m m' g kW) pW) :
    pW 2 / pW 0 / (pR 2 / pR 0) = kR / kW := by
  rw [stationary_triangle_ratio ha ha' hm hm' hg hR hdb hpR hsR,
    stationary_triangle_ratio ha ha' hm hm' hg hW hdb hpW hsW]
  field_simp

/-! ### Driven stages -/

variable {n : ℕ} {q : Fin n → ℝ}

/-- The rates of the driven stages. The states are `some i`, at stage `i` (with `some n` passed),
and `none`, left. -/
def stageRates (q : Fin n → ℝ) (κ : ℝ) : Option (Fin (n + 1)) → Option (Fin (n + 1)) → ℝ
  | some i, some j => if h : (i : ℕ) < n then (if (j : ℕ) = i + 1 then q ⟨i, h⟩ else 0) else 0
  | some i, none => if (i : ℕ) < n then κ else 0
  | none, _ => 0

/-- **The probability to pass all stages**, `∏ q i/(q i + κ)`. -/
noncomputable def passProbability (q : Fin n → ℝ) (κ : ℝ) : ℝ := ∏ i, q i / (q i + κ)

/-- The probability to pass the stages from `i` on. -/
private noncomputable def passFrom (q : Fin n → ℝ) (κ : ℝ) : Option (Fin (n + 1)) → ℝ
  | some i => ∏ j ∈ Finset.univ.filter (fun j : Fin n => (i : ℕ) ≤ j.val), q j / (q j + κ)
  | none => 0

private theorem passFrom_step (q : Fin n → ℝ) (κ : ℝ) (i : Fin (n + 1)) (hi : (i : ℕ) < n) :
    passFrom q κ (some i)
      = q ⟨i, hi⟩ / (q ⟨i, hi⟩ + κ) * passFrom q κ (some (Fin.succ ⟨i, hi⟩)) := by
  have h : Finset.univ.filter (fun j : Fin n => (i : ℕ) ≤ j)
      = insert ⟨i, hi⟩ (Finset.univ.filter fun j : Fin n => (i : ℕ) + 1 ≤ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  simp only [passFrom, Fin.val_succ]
  rw [h, Finset.prod_insert (by simp)]

private theorem passFrom_harmonic (hq : ∀ i, q i + κ ≠ 0) (i : Fin (n + 1)) (hi : (i : ℕ) < n) :
    ∑ y, stageRates q κ (some i) y * (passFrom q κ y - passFrom q κ (some i)) = 0 := by
  have hs : ∑ j : Fin (n + 1), stageRates q κ (some i) (some j)
      * (passFrom q κ (some j) - passFrom q κ (some i))
      = q ⟨i, hi⟩ * (passFrom q κ (some (Fin.succ ⟨i, hi⟩)) - passFrom q κ (some i)) := by
    rw [Finset.sum_eq_single (Fin.succ ⟨i, hi⟩)]
    · simp [stageRates, hi]
    · intro j _ hj
      have : (j : ℕ) ≠ i + 1 := fun h => hj (Fin.ext h)
      simp [stageRates, this]
    · simp
  have hn : stageRates q κ (some i) none = κ := by simp [stageRates, hi]
  rw [Fintype.sum_option, hs, hn, passFrom_step q κ i hi]
  simp only [passFrom]
  have := hq ⟨i, hi⟩
  field_simp
  ring

/-- **The probability that a molecule passes all stages**: for a molecule that starts at the first
stage, the probability to have passed them tends to `∏ q i/(q i + κ)`. -/
theorem tendsto_probability_passed (hq : ∀ i, 0 < q i) (hκ : 0 < κ)
    {p : ℝ → Option (Fin (n + 1)) → ℝ}
    (hp : SolvesMasterEquation (fun _ => stageRates q κ) p (Ici 0))
    (h0 : p 0 = Pi.single (some 0) 1) :
    Tendsto (fun t => p t (some (Fin.last n))) atTop (𝓝 (passProbability q κ)) := by
  set A : Finset (Option (Fin (n + 1))) := {none, some (Fin.last n)} with hA
  have hr : IsRateMatrix (stageRates q κ) := by
    rintro (_ | i) (_ | j) _ <;> simp only [stageRates, le_refl]
    · split_ifs
      exacts [hκ.le, le_rfl]
    · split_ifs
      exacts [(hq _).le, le_rfl, le_rfl]
  have habs : ∀ x ∈ A, ∀ y, stageRates q κ x y = 0 := by
    intro x hx y
    rw [hA, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [stageRates]
    · cases y <;> simp [stageRates]
  have hlt : ∀ i : Fin (n + 1), some i ∉ A → (i : ℕ) < n := fun i hi => by
    refine Fin.val_lt_last fun h => hi ?_
    simp [hA, h]
  have hc : CanReach (stageRates q κ) A := by
    rintro (_ | i)
    · exact ⟨none, by simp [hA], Relation.ReflTransGen.refl⟩
    by_cases hi : some i ∈ A
    · exact ⟨_, hi, Relation.ReflTransGen.refl⟩
    refine ⟨none, by simp [hA], Relation.ReflTransGen.single ⟨by simp, ?_⟩⟩
    simpa [stageRates, hlt i hi] using hκ
  have hh : ∀ x ∉ A,
      ∑ y, stageRates q κ x y * (passFrom q κ y - passFrom q κ x) = 0 := by
    rintro (_ | i) hx
    · simp [hA] at hx
    exact passFrom_harmonic (fun j => (add_pos (hq j) hκ).ne') i (hlt i hx)
  have h := tendsto_probability_absorbed hr habs hc hh (T := some (Fin.last n)) (by simp [hA])
    (by
      have : Finset.univ.filter (fun j : Fin n => n ≤ (j : ℕ)) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun j _ => not_le.2 j.isLt
      simp [passFrom, this])
    (by
      intro x hx hne
      rw [hA, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [rfl, absurd rfl hne])
    hp (fun x => by
      rw [h0]
      exact (Pi.single_nonneg.2 zero_le_one :
        (0 : Option (Fin (n + 1)) → ℝ) ≤ Pi.single (some 0) 1) x)
  have e : ∑ x, p 0 x * passFrom q κ x = passProbability q κ := by
    simp [h0, Pi.single_apply, passFrom, passProbability]
  rwa [e] at h

/-! ### The error -/

/-- **The fraction of errors** `∏ (q i + kR)/(q i + kW)`. -/
noncomputable def errorFraction (q : Fin n → ℝ) (kR kW : ℝ) : ℝ := ∏ i, (q i + kR) / (q i + kW)

/-- The error fraction is the ratio of the probabilities to pass, wrong to right. -/
theorem passProbability_div (hq : ∀ i, q i ≠ 0) :
    passProbability q kW / passProbability q kR = errorFraction q kR kW := by
  unfold passProbability errorFraction
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := hq i
  field_simp

private theorem div_lt_factor {x : ℝ} (hx : 0 < x) (hR : 0 < kR) (h : kR < kW) :
    kR / kW < (x + kR) / (x + kW) := by
  rw [div_lt_div_iff₀ (hR.trans h) (add_pos hx (hR.trans h))]
  linear_combination mul_lt_mul_of_pos_left h hx

/-- **The error is always above `(kR/kW)^n`.** -/
theorem pow_lt_errorFraction (hn : n ≠ 0) (hq : ∀ i, 0 < q i) (hR : 0 < kR) (h : kR < kW) :
    (kR / kW) ^ n < errorFraction q kR kW := by
  have hb : (kR / kW) ^ n = ∏ _i : Fin n, kR / kW := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hb, errorFraction]
  exact Finset.prod_lt_prod₀ (fun _ _ => div_pos hR (hR.trans h))
    (fun i _ => (div_lt_factor (hq i) hR h).le)
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _, div_lt_factor (hq _) hR h⟩

/-- The error tends to the bound `(kR/kW)^n` when the steps are slow. -/
theorem tendsto_errorFraction (hW : kW ≠ 0) :
    Tendsto (fun q : Fin n → ℝ => errorFraction q kR kW) (𝓝 0) (𝓝 ((kR / kW) ^ n)) := by
  have h : ContinuousAt (fun q : Fin n → ℝ => errorFraction q kR kW) 0 := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have hi := (continuous_apply (A := fun _ : Fin n => ℝ) i).continuousAt (x := 0)
    exact (hi.add continuousAt_const).div (hi.add continuousAt_const) (by simpa using hW)
  have e : errorFraction (0 : Fin n → ℝ) kR kW = (kR / kW) ^ n := by
    simp only [errorFraction, Pi.zero_apply, zero_add, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  exact e ▸ h.tendsto

/-- **But then the right molecule hardly arrives.** -/
theorem tendsto_passProbability_zero (hn : n ≠ 0) (hR : kR ≠ 0) :
    Tendsto (fun q : Fin n → ℝ => passProbability q kR) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun q : Fin n → ℝ => passProbability q kR) 0 := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have hi := (continuous_apply (A := fun _ : Fin n => ℝ) i).continuousAt (x := 0)
    exact hi.div (hi.add continuousAt_const) (by simpa using hR)
  have e : passProbability (0 : Fin n → ℝ) kR = 0 := by
    simp [passProbability, hn]
  have := h.tendsto
  rwa [e] at this

/-- **One stage of proofreading** after equilibrium binding, whose discrimination is `kR/kW`
(`activated_ratio_eq`): the error is below the bound without proofreading, `kR/kW`, and above
`(kR/kW)²`. -/
theorem proofreading_one_stage {x : ℝ} (hx : 0 < x) (hR : 0 < kR) (h : kR < kW) :
    (kR / kW) ^ 2 < kR / kW * ((x + kR) / (x + kW))
      ∧ kR / kW * ((x + kR) / (x + kW)) < kR / kW := by
  have h0 : 0 < kR / kW := div_pos hR (hR.trans h)
  refine ⟨?_, mul_lt_of_lt_one_right h0 ?_⟩
  · rw [sq]
    exact mul_lt_mul_of_pos_left (div_lt_factor hx hR h) h0
  · rw [div_lt_one (add_pos hx (hR.trans h))]
    linarith

end PhysicsMath.StatisticalMechanics.EnzymeKinetics
