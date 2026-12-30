module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.MeanInequalitiesPow
public import PhysicsMath.Mathematics.SignSums
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution

/-!
# Gauge symmetry of random-bond models and Nishimori's line

A finite set `V` of sites with spins `±1`, and a finite set `B` of bonds, each a set of sites (a
pair for the Edwards–Anderson model on any graph; more sites are allowed). The couplings
`J b = ±1` are drawn independently with `P(J b = 1) = e^K / (2 cosh K)`, and do not change while
the spins move (*quenched* disorder). The energy is `H_J(σ) = -∑ J b σ_b`, with `σ_b` the product
of the spins of the bond, and `⟨·⟩_β` is the canonical distribution of `Canonical/`. Averages over
the disorder are written `E`.

The energy does not change under the *gauge transformation* `σ i → σ i ε i`,
`J b → J b ∏_{i ∈ b} ε i`. On the line `β = K` (Nishimori) this gives exact results for every
geometry and every dimension.

## Physical assumptions
No new postulate. The bonds and the distribution of the couplings are inputs that describe the
system.

## Not covered
Where the phase transitions are and whether the line crosses them; the multicritical point;
Gaussian couplings (for which the same identities hold with `β = J₀ / J²`).

## Main definitions
- `bondEnergy`: `H_J(σ)`
- `bondWeight`, `disorderAverage`: the distribution of the couplings and the average over it
- `thermalMean`: `⟨f⟩_β` for given couplings
- `gaugeCoupling`: the gauge transformation of the couplings

## Main results
- `disorderAverage_eq_sum_gauge`: averaging over the gauges turns the distribution of the
  couplings into `Z(K) / (2^|V| (2 cosh K)^|B|)`
- `disorderAverage_bondSum`: on the line `β = K` the mean energy is exactly `-|B| tanh K`
- `disorderAverage_energyVariance_le`: a bound for the specific heat on the line
- `disorderAverage_thermalMean`: `E⟨σ_A⟩_β = E[⟨σ_A⟩_β ⟨σ_A⟩_K]`
- `disorderAverage_thermalMean_sq`: `E⟨σ_A⟩² = E⟨σ_A⟩` on the line, so the correlations that
  measure magnetic order and those that measure spin glass order are equal there
- `abs_disorderAverage_thermalMean_le`: `|E⟨σ_A⟩_β| ≤ E|⟨σ_A⟩_K|`

## References
- S. F. Edwards, P. W. Anderson, *Theory of spin glasses*, J. Phys. F: Met. Phys. **5**, 965
  (1975)
- H. Nishimori, *Internal energy, specific heat and correlation function of the bond-random Ising
  model*, Prog. Theor. Phys. **66**, 1169 (1981)
-/

@[expose] public section

open Real Finset PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.SpinGlasses

variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] (supp : B → Finset V)

/-- The energy `H_J(σ) = -∑ J b σ_b` for the couplings `J`. -/
def bondEnergy (J : B → ℤˣ) (σ : V → ℤˣ) : ℝ :=
  -∑ b, signValue (J b) * signValue (setChar (supp b) σ)

/-- The probability `∏ e^{K J b} / (2 cosh K)` of the couplings `J`: the couplings are
independent. -/
noncomputable def bondWeight (K : ℝ) (J : B → ℤˣ) : ℝ :=
  ∏ b, exp (K * signValue (J b)) / (2 * cosh K)

/-- The average `E F` over the couplings. -/
noncomputable def disorderAverage [DecidableEq B] (K : ℝ) (F : (B → ℤˣ) → ℝ) : ℝ :=
  ∑ J, bondWeight K J * F J

/-- The thermal expectation value `⟨f⟩_β` for the couplings `J`. -/
noncomputable def thermalMean (β : ℝ) (J : B → ℤˣ) (f : (V → ℤˣ) → ℝ) : ℝ :=
  characterExpect (fun b => β * signValue (J b)) (fun b => setChar (supp b)) f

/-- The gauge transformation of the couplings, `J b → J b ∏_{i ∈ b} ε i`. -/
def gaugeCoupling (ε : V → ℤˣ) (J : B → ℤˣ) (b : B) : ℤˣ :=
  J b * setChar (supp b) ε

variable {supp}

omit [Fintype V] [DecidableEq V] in
theorem characterWeight_eq_exp_bondEnergy (β : ℝ) (J : B → ℤˣ) (σ : V → ℤˣ) :
    characterWeight (fun b => β * signValue (J b)) (fun b => setChar (supp b)) σ
      = exp (-β * bondEnergy supp J σ) := by
  rw [characterWeight, bondEnergy, neg_mul_neg, mul_sum]
  exact congrArg exp (sum_congr rfl fun b _ => mul_assoc _ _ _)

/-- `thermalMean` is the mean in the canonical distribution of `bondEnergy`. -/
theorem thermalMean_eq_sum_canonical (β : ℝ) (J : B → ℤˣ) (f : (V → ℤˣ) → ℝ) :
    thermalMean supp β J f = ∑ σ, canonical (bondEnergy supp J) β σ * f σ := by
  simp only [thermalMean, characterExpect, characterWeight_eq_exp_bondEnergy, canonical,
    partitionFunction, sum_div]
  exact sum_congr rfl fun σ _ => by ring

omit [Fintype V] [DecidableEq V] in
/-- **Gauge invariance**: the energy does not change if spins and couplings are transformed
together. -/
theorem bondEnergy_gauge (ε σ : V → ℤˣ) (J : B → ℤˣ) :
    bondEnergy supp (gaugeCoupling supp ε J) (σ * ε) = bondEnergy supp J σ := by
  refine congrArg _ (sum_congr rfl fun b _ => ?_)
  rw [← map_mul, ← map_mul, gaugeCoupling, map_mul (setChar (supp b)), mul_mul_mul_comm,
    Int.units_mul_self, mul_one]

omit [Fintype V] [DecidableEq V] [Fintype B] in
theorem gaugeCoupling_gaugeCoupling (ε : V → ℤˣ) (J : B → ℤˣ) :
    gaugeCoupling supp ε (gaugeCoupling supp ε J) = J := by
  funext b
  rw [gaugeCoupling, gaugeCoupling, mul_assoc, Int.units_mul_self, mul_one]

omit [Fintype V] [DecidableEq V] in
/-- A gauge transformation permutes the couplings. -/
theorem sum_comp_gaugeCoupling [DecidableEq B] (ε : V → ℤˣ) (G : (B → ℤˣ) → ℝ) :
    ∑ J, G (gaugeCoupling supp ε J) = ∑ J, G J :=
  Equiv.sum_comp (Function.Involutive.toPerm (gaugeCoupling supp ε)
    (gaugeCoupling_gaugeCoupling ε)) G

theorem thermalMean_gauge (β : ℝ) (ε : V → ℤˣ) (J : B → ℤˣ) (f : (V → ℤˣ) → ℝ) :
    thermalMean supp β (gaugeCoupling supp ε J) f
      = thermalMean supp β J (fun σ => f (σ * ε)) := by
  have hw : ∀ σ, characterWeight (fun b => β * signValue (gaugeCoupling supp ε J b))
        (fun b => setChar (supp b)) (σ * ε)
      = characterWeight (fun b => β * signValue (J b)) (fun b => setChar (supp b)) σ := fun σ => by
    rw [characterWeight_eq_exp_bondEnergy, characterWeight_eq_exp_bondEnergy, bondEnergy_gauge]
  unfold thermalMean characterExpect
  rw [← Equiv.sum_comp (Equiv.mulRight ε), ← Equiv.sum_comp (Equiv.mulRight ε)
    (characterWeight (fun b => β * signValue (gaugeCoupling supp ε J b))
      (fun b => setChar (supp b)))]
  simp only [Equiv.coe_mulRight, hw]

/-- Under a gauge transformation `⟨σ_A⟩` changes by the factor `ε_A`. -/
theorem thermalMean_gauge_setChar (β : ℝ) (ε : V → ℤˣ) (J : B → ℤˣ) (A : Finset V) :
    thermalMean supp β (gaugeCoupling supp ε J) (fun σ => signValue (setChar A σ))
      = signValue (setChar A ε)
        * thermalMean supp β J (fun σ => signValue (setChar A σ)) := by
  rw [thermalMean_gauge, thermalMean, thermalMean, ← characterExpect_const_mul]
  congr 1
  funext σ
  rw [map_mul, map_mul, mul_comm]

theorem abs_thermalMean_setChar_le_one (β : ℝ) (J : B → ℤˣ) (A : Finset V) :
    |thermalMean supp β J (fun σ => signValue (setChar A σ))| ≤ 1 := by
  have h : ∀ σ : V → ℤˣ, |signValue (setChar A σ)| ≤ 1 := fun σ => (abs_signValue _).le
  unfold thermalMean
  refine abs_le.2 ⟨?_, ?_⟩
  · refine (characterExpect_const (-1)).symm.le.trans
      (characterExpect_mono_fun fun σ => (abs_le.1 (h σ)).1)
  · exact (characterExpect_mono_fun fun σ => (abs_le.1 (h σ)).2).trans_eq
      (characterExpect_const 1)

theorem bondWeight_pos (K : ℝ) (J : B → ℤˣ) : 0 < bondWeight K J :=
  prod_pos fun _ _ => div_pos (exp_pos _) (mul_pos two_pos (cosh_pos _))

omit [Fintype V] [DecidableEq V] in
/-- The probability of the gauge transform of `J` by `σ` is proportional to the Boltzmann factor of
`σ` for the couplings `J` at `β = K`. -/
theorem bondWeight_gaugeCoupling (K : ℝ) (σ : V → ℤˣ) (J : B → ℤˣ) :
    bondWeight K (gaugeCoupling supp σ J)
      = exp (-K * bondEnergy supp J σ) / (2 * cosh K) ^ Fintype.card B := by
  rw [bondWeight, prod_div_distrib, prod_const, card_univ, ← exp_sum,
    ← characterWeight_eq_exp_bondEnergy, characterWeight]
  refine congrArg₂ _ (congrArg _ (sum_congr rfl fun b _ => ?_)) rfl
  rw [gaugeCoupling, map_mul, mul_assoc]

/-- The mean of a product over the bonds of functions of one coupling is the product of the
means. -/
theorem sum_bondWeight_mul_prod [DecidableEq B] (K : ℝ) (f : B → ℤˣ → ℝ) :
    ∑ J : B → ℤˣ, bondWeight K J * ∏ b, f b (J b)
      = ∏ b, (exp K * f b 1 + exp (-K) * f b (-1)) / (2 * cosh K) := by
  have h : ∀ b, (exp K * f b 1 + exp (-K) * f b (-1)) / (2 * cosh K)
      = ∑ u : ℤˣ, exp (K * signValue u) / (2 * cosh K) * f b u := fun b => by
    rw [sum_units_int, signValue_one, signValue_neg_one, mul_one, mul_neg_one]
    ring
  simp only [h, Fintype.prod_sum, bondWeight, ← prod_mul_distrib]

theorem sum_bondWeight [DecidableEq B] (K : ℝ) : ∑ J : B → ℤˣ, bondWeight K J = 1 := by
  have h := sum_bondWeight_mul_prod (B := B) K (fun _ _ => 1)
  simp only [prod_const_one, mul_one] at h
  rw [h]
  refine prod_eq_one fun _ _ => ?_
  rw [div_eq_one_iff_eq (mul_pos two_pos (cosh_pos K)).ne', cosh_eq]
  ring

/-- The couplings of different bonds are independent with mean `tanh K`:
`E ∏_{b ∈ S} J b = tanh^|S| K`. -/
theorem disorderAverage_prod [DecidableEq B] (K : ℝ) (S : Finset B) :
    disorderAverage K (fun J => ∏ b ∈ S, signValue (J b)) = tanh K ^ S.card := by
  have h := sum_bondWeight_mul_prod K (fun b u => if b ∈ S then signValue u else 1)
  have e : ∀ J : B → ℤˣ, ∏ b, (if b ∈ S then signValue (J b) else 1)
      = ∏ b ∈ S, signValue (J b) := fun J => by
    rw [prod_ite_mem, univ_inter]
  simp only [e] at h
  have h2 : 2 * cosh K ≠ 0 := (mul_pos two_pos (cosh_pos K)).ne'
  have e2 : ∀ b, (exp K * (if b ∈ S then signValue 1 else 1)
        + exp (-K) * (if b ∈ S then signValue (-1) else 1)) / (2 * cosh K)
      = if b ∈ S then tanh K else 1 := by
    intro b
    split_ifs
    · rw [signValue_one, signValue_neg_one, tanh_eq_sinh_div_cosh, sinh_eq, div_eq_div_iff h2
        (cosh_pos K).ne']
      ring
    · rw [div_eq_one_iff_eq h2, cosh_eq]
      ring
  rw [disorderAverage, h]
  simp only [e2, prod_ite_mem, univ_inter, prod_const]

/-- **The average over the gauges**: the mean over the couplings of any `F` is obtained by first
averaging `F` over the gauge transforms of `J` with the thermal weights at `β = K`, and then `J`
with the probability `Z(K, J) / (2^|V| (2 cosh K)^|B|)`. -/
theorem disorderAverage_eq_sum_gauge [DecidableEq B] (K : ℝ) (F : (B → ℤˣ) → ℝ) :
    disorderAverage K F
      = ∑ J, partitionFunction (bondEnergy supp J) K
          / (2 ^ Fintype.card V * (2 * cosh K) ^ Fintype.card B)
          * thermalMean supp K J (fun ε => F (gaugeCoupling supp ε J)) := by
  have hreindex : ∀ ε : V → ℤˣ, ∑ J, bondWeight K (gaugeCoupling supp ε J)
      * F (gaugeCoupling supp ε J) = disorderAverage K F := fun ε =>
    sum_comp_gaugeCoupling ε (fun J => bondWeight K J * F J)
  have hcard : (Fintype.card (V → ℤˣ) : ℝ) = 2 ^ Fintype.card V := by simp
  have h2 : (2 : ℝ) ^ Fintype.card V * disorderAverage K F
      = ∑ ε : V → ℤˣ, ∑ J, bondWeight K (gaugeCoupling supp ε J)
          * F (gaugeCoupling supp ε J) := by
    simp only [hreindex, sum_const, card_univ, nsmul_eq_mul, hcard]
  rw [eq_comm, ← mul_right_inj' (pow_ne_zero (Fintype.card V) (two_ne_zero' ℝ)), h2, sum_comm,
    mul_sum]
  refine sum_congr rfl fun J _ => ?_
  have hZ := (partitionFunction_pos (bondEnergy supp J) K).ne'
  have h2c : (2 * cosh K) ^ Fintype.card B ≠ 0 :=
    pow_ne_zero _ (mul_pos two_pos (cosh_pos K)).ne'
  have h2v : (2 : ℝ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [thermalMean_eq_sum_canonical, mul_sum, mul_sum]
  refine sum_congr rfl fun ε _ => ?_
  rw [bondWeight_gaugeCoupling, canonical]
  field_simp

/-- For a gauge invariant quantity, the couplings may be drawn with the probability
`Z(K, J) / (2^|V| (2 cosh K)^|B|)`. -/
theorem disorderAverage_of_gauge_invariant [DecidableEq B] (K : ℝ) {F : (B → ℤˣ) → ℝ}
    (hF : ∀ ε J, F (gaugeCoupling supp ε J) = F J) :
    disorderAverage K F
      = ∑ J, partitionFunction (bondEnergy supp J) K
          / (2 ^ Fintype.card V * (2 * cosh K) ^ Fintype.card B) * F J := by
  rw [disorderAverage_eq_sum_gauge (supp := supp) K F]
  refine sum_congr rfl fun J _ => ?_
  simp only [hF, thermalMean, characterExpect_const]

/-! ### The energy on Nishimori's line -/

/-- The mean of `(∑ J b σ_b)^n` on the line `β = K` is that of `(∑ J b)^n` over the couplings. -/
theorem disorderAverage_bondSum_pow [DecidableEq B] (K : ℝ) (n : ℕ) :
    disorderAverage K (fun J => thermalMean supp K J (fun σ => (-bondEnergy supp J σ) ^ n))
      = disorderAverage K (fun J : B → ℤˣ => (∑ b, signValue (J b)) ^ n) := by
  have hinv : ∀ ε J, thermalMean supp K (gaugeCoupling supp ε J)
        (fun σ => (-bondEnergy supp (gaugeCoupling supp ε J) σ) ^ n)
      = thermalMean supp K J (fun σ => (-bondEnergy supp J σ) ^ n) := fun ε J => by
    rw [thermalMean_gauge]
    simp only [bondEnergy_gauge]
  have hsum : ∀ ε J, ∑ b, signValue (gaugeCoupling supp ε J b) = -bondEnergy supp J ε :=
    fun ε J => by
      rw [bondEnergy, neg_neg]
      exact sum_congr rfl fun b _ => map_mul _ _ _
  rw [disorderAverage_of_gauge_invariant K hinv,
    disorderAverage_eq_sum_gauge (supp := supp) K (fun J => (∑ b, signValue (J b)) ^ n)]
  simp only [hsum]

/-- **The exact energy on Nishimori's line**: `E⟨∑ J b σ_b⟩ = |B| tanh K` at `β = K`, so the mean
energy `-|B| tanh K` has no singularity, whatever the lattice and wherever its phase transitions
are. -/
theorem disorderAverage_bondSum [DecidableEq B] (K : ℝ) :
    disorderAverage K (fun J => thermalMean supp K J (fun σ => -bondEnergy supp J σ))
      = Fintype.card B * tanh K := by
  have h := disorderAverage_bondSum_pow (supp := supp) K 1
  simp only [pow_one] at h
  have h1 : ∀ b : B, ∑ J : B → ℤˣ, bondWeight K J * signValue (J b) = tanh K := fun b => by
    have := disorderAverage_prod K {b}
    simpa [disorderAverage] using this
  rw [h]
  simp only [disorderAverage, mul_sum]
  rw [sum_comm]
  simp only [h1, sum_const, card_univ, nsmul_eq_mul]

/-- The mean square of the sum of the couplings. -/
theorem disorderAverage_sum_sq [DecidableEq B] (K : ℝ) :
    disorderAverage K (fun J : B → ℤˣ => (∑ b, signValue (J b)) ^ 2)
      = (Fintype.card B * tanh K) ^ 2 + Fintype.card B * (1 - tanh K ^ 2) := by
  have h2 : ∀ b c : B, ∑ J : B → ℤˣ, bondWeight K J * (signValue (J b) * signValue (J c))
      = tanh K ^ 2 + if b = c then 1 - tanh K ^ 2 else 0 := by
    intro b c
    split_ifs with h
    · subst h
      simp only [signValue_mul_self, mul_one, sum_bondWeight]
      ring
    · classical
      have := disorderAverage_prod K {b, c}
      rw [card_pair h] at this
      simp only [disorderAverage, prod_pair h] at this
      rw [this, add_zero]
  have e : ∀ J : B → ℤˣ, bondWeight K J * (∑ b, signValue (J b)) ^ 2
      = ∑ b, ∑ c, bondWeight K J * (signValue (J b) * signValue (J c)) := fun J => by
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun b _ => mul_sum _ _ _
  simp only [disorderAverage, e]
  rw [sum_comm]
  simp only [sum_comm (s := (univ : Finset (B → ℤˣ))), h2, sum_add_distrib, sum_ite_eq, mem_univ,
    ite_true, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **A bound for the specific heat on Nishimori's line**: the mean over the disorder of the
variance of the energy is at most `|B| / cosh² K`, hence that of the specific heat
`K² (⟨H²⟩ - ⟨H⟩²)` at most `|B| K² / cosh² K`. -/
theorem disorderAverage_energyVariance_le [DecidableEq B] (K : ℝ) :
    disorderAverage K (fun J => energyVariance (bondEnergy supp J)
        (canonical (bondEnergy supp J) K))
      ≤ Fintype.card B / cosh K ^ 2 := by
  set U : (B → ℤˣ) → ℝ := fun J => thermalMean supp K J (fun σ => -bondEnergy supp J σ) with hU
  have hvar : ∀ J, energyVariance (bondEnergy supp J) (canonical (bondEnergy supp J) K)
      = thermalMean supp K J (fun σ => (-bondEnergy supp J σ) ^ 2) - U J ^ 2 := by
    intro J
    have hm : meanEnergy (bondEnergy supp J) (canonical (bondEnergy supp J) K) = -U J := by
      simp only [hU, thermalMean_eq_sum_canonical, meanEnergy, mul_neg, sum_neg_distrib, neg_neg]
    have h1 : ∑ σ, canonical (bondEnergy supp J) K σ * bondEnergy supp J σ = -U J := hm
    have e : ∀ σ, canonical (bondEnergy supp J) K σ * (bondEnergy supp J σ - -U J) ^ 2
        = canonical (bondEnergy supp J) K σ * (-bondEnergy supp J σ) ^ 2
          + 2 * U J * (canonical (bondEnergy supp J) K σ * bondEnergy supp J σ)
          + U J ^ 2 * canonical (bondEnergy supp J) K σ := fun σ => by ring
    rw [energyVariance, hm, thermalMean_eq_sum_canonical]
    simp only [e, sum_add_distrib, ← mul_sum, h1, sum_canonical]
    ring
  have hmean : disorderAverage K U = Fintype.card B * tanh K := disorderAverage_bondSum K
  -- the mean of `U²` is at least the square of the mean of `U`
  have hsq : (Fintype.card B * tanh K) ^ 2 ≤ disorderAverage K (fun J => U J ^ 2) := by
    rw [← hmean]
    exact pow_arith_mean_le_arith_mean_pow_of_even _ _ _ (fun J _ => (bondWeight_pos K J).le)
      (sum_bondWeight K) even_two
  have htot : disorderAverage K (fun J => energyVariance (bondEnergy supp J)
        (canonical (bondEnergy supp J) K))
      = disorderAverage K (fun J => thermalMean supp K J (fun σ => (-bondEnergy supp J σ) ^ 2))
        - disorderAverage K (fun J => U J ^ 2) := by
    simp only [disorderAverage, hvar, mul_sub, sum_sub_distrib]
  rw [htot, disorderAverage_bondSum_pow, disorderAverage_sum_sq]
  have e : 1 - tanh K ^ 2 = 1 / cosh K ^ 2 := by
    have := (cosh_pos K).ne'
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    exact cosh_sq_sub_sinh_sq K
  rw [e, mul_one_div]
  linarith

/-! ### Correlations -/

/-- **Nishimori's identity**: `E⟨σ_A⟩_β = E[⟨σ_A⟩_β ⟨σ_A⟩_K]` for every `β`, where the couplings
are drawn with the parameter `K`. -/
theorem disorderAverage_thermalMean [DecidableEq B] (K β : ℝ) (A : Finset V) :
    disorderAverage K (fun J => thermalMean supp β J (fun σ => signValue (setChar A σ)))
      = disorderAverage K (fun J => thermalMean supp β J (fun σ => signValue (setChar A σ))
          * thermalMean supp K J (fun σ => signValue (setChar A σ))) := by
  have hinv : ∀ ε J,
      thermalMean supp β (gaugeCoupling supp ε J) (fun σ => signValue (setChar A σ))
        * thermalMean supp K (gaugeCoupling supp ε J) (fun σ => signValue (setChar A σ))
      = thermalMean supp β J (fun σ => signValue (setChar A σ))
        * thermalMean supp K J (fun σ => signValue (setChar A σ)) := fun ε J => by
    rw [thermalMean_gauge_setChar, thermalMean_gauge_setChar, mul_mul_mul_comm, ← map_mul,
      Int.units_mul_self, map_one, one_mul]
  conv_rhs => rw [disorderAverage_of_gauge_invariant K hinv]
  rw [disorderAverage_eq_sum_gauge (supp := supp)]
  refine sum_congr rfl fun J _ => ?_
  simp only [thermalMean_gauge_setChar]
  rw [mul_comm (thermalMean supp β J _)]
  congr 1
  simp only [thermalMean, mul_comm (signValue (setChar A _))
    (characterExpect _ _ fun σ => signValue (setChar A σ)), characterExpect_const_mul]
  rw [mul_comm]

/-- **On Nishimori's line `E⟨σ_A⟩² = E⟨σ_A⟩`**: the correlations that measure spin glass order are
equal to those that measure magnetic order. This is the reason why one expects no phase with spin
glass order alone on this line; the theorem is about finite systems. -/
theorem disorderAverage_thermalMean_sq [DecidableEq B] (K : ℝ) (A : Finset V) :
    disorderAverage K (fun J => thermalMean supp K J (fun σ => signValue (setChar A σ)) ^ 2)
      = disorderAverage K (fun J => thermalMean supp K J (fun σ => signValue (setChar A σ))) := by
  simp only [sq]
  exact (disorderAverage_thermalMean K K A).symm

/-- For the same disorder, **the mean correlation at any `β` is bounded by the mean modulus of the
correlation on Nishimori's line**. For infinite systems this suggests that lower temperatures do
not give magnetic order at a disorder that has none on the line. -/
theorem abs_disorderAverage_thermalMean_le [DecidableEq B] (K β : ℝ) (A : Finset V) :
    |disorderAverage K (fun J => thermalMean supp β J (fun σ => signValue (setChar A σ)))|
      ≤ disorderAverage K (fun J =>
          |thermalMean supp K J (fun σ => signValue (setChar A σ))|) := by
  rw [disorderAverage_thermalMean]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J _ => ?_)
  rw [abs_mul, abs_of_pos (bondWeight_pos K J), abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) (abs_thermalMean_setChar_le_one β J A))
    (bondWeight_pos K J).le

end PhysicsMath.StatisticalMechanics.SpinGlasses
