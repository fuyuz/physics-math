module

public import PhysicsMath.StatisticalMechanics.SpinGlasses.Nishimori

/-!
# Nishimori's line and the decoding of a noisy message

A message of spins `σ i = ±1`, all equally likely, is not sent itself: what is sent are the
products `σ_b` over the sets `b` of a family of bonds, and each arrives with the wrong sign with a
probability `1 / (1 + e^{2K})`. The received signs `J b` are the couplings of a random-bond model,
and Bayes' rule says that the distribution of the message given `J` is the Gibbs distribution of
that model *at `β = K`* (Sourlas). Hence among all estimates of `σ_A` from `J`, the sign of the
thermal mean `⟨σ_A⟩_K` has the smallest probability of error: decoding at any other temperature is
not better.

For `σ = 1` the channel gives the distribution `bondWeight K` of `Nishimori.lean`; the other
messages are its gauge transforms.

## Physical assumptions
No new postulate. The uniform distribution of the messages and the errors of the channel are
inputs that describe the system.

## Not covered
The capacity of the channel, codes that reach it, the decoding of the whole message at once (the
ground state of the model is the most likely message).

## Main definitions
- `channelProb`: the probability of receiving `J` if `σ` was sent
- `errorProb`: the probability that an estimate of `σ_A` is wrong
- `signDecoder`: the estimate given by the sign of `⟨σ_A⟩_K`

## Main results
- `posterior_eq_canonical`: Bayes' rule gives the Gibbs distribution at `β = K`
- `errorProb_signDecoder_le`: the sign of the thermal mean is the best estimate
- `errorProb_signDecoder`: its probability of error is `(1 - E|⟨σ_A⟩_K|) / 2`

## References
- H. Nishimori, *Internal energy, specific heat and correlation function of the bond-random Ising
  model*, Prog. Theor. Phys. **66**, 1169 (1981)
- N. Sourlas, *Spin-glass models as error-correcting codes*, Nature **339**, 693 (1989)
-/

@[expose] public section

open Real Finset PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.SpinGlasses

variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] {supp : B → Finset V}

/-- The probability of receiving the signs `J` if the message `σ` was sent: each product `σ_b`
arrives unchanged with the probability `e^K / (2 cosh K)`. -/
noncomputable def channelProb (supp : B → Finset V) (K : ℝ) (σ : V → ℤˣ) (J : B → ℤˣ) : ℝ :=
  bondWeight K (gaugeCoupling supp σ J)

/-- The probability that the estimate `s J` of `σ_A` is wrong, for a message chosen uniformly. -/
noncomputable def errorProb [DecidableEq B] (supp : B → Finset V) (K : ℝ) (A : Finset V)
    (s : (B → ℤˣ) → ℤˣ) : ℝ :=
  ∑ σ : V → ℤˣ, (1 / 2 ^ Fintype.card V) *
    ∑ J, channelProb supp K σ J * (if s J = setChar A σ then 0 else 1)

/-- The estimate of `σ_A` given by the sign of its thermal mean at `β = K`. -/
noncomputable def signDecoder (supp : B → Finset V) (K : ℝ) (A : Finset V) (J : B → ℤˣ) : ℤˣ :=
  if 0 ≤ thermalMean supp K J (fun σ => signValue (setChar A σ)) then 1 else -1

omit [Fintype V] [DecidableEq V] in
/-- The channel is a probability distribution of the received signs for every message. -/
theorem sum_channelProb [DecidableEq B] (K : ℝ) (σ : V → ℤˣ) :
    ∑ J, channelProb supp K σ J = 1 := by
  rw [← sum_bondWeight (B := B) K]
  exact Equiv.sum_comp (Function.Involutive.toPerm (gaugeCoupling supp σ)
    (gaugeCoupling_gaugeCoupling σ)) (bondWeight K)

omit [Fintype V] [DecidableEq V] in
theorem channelProb_eq (K : ℝ) (σ : V → ℤˣ) (J : B → ℤˣ) :
    channelProb supp K σ J
      = exp (-K * bondEnergy supp J σ) / (2 * cosh K) ^ Fintype.card B := by
  rw [channelProb, bondWeight, prod_div_distrib, prod_const, card_univ, ← exp_sum,
    ← characterWeight_eq_exp_bondEnergy, characterWeight]
  refine congrArg₂ _ (congrArg _ (sum_congr rfl fun b _ => ?_)) rfl
  rw [gaugeCoupling, map_mul, mul_assoc]

/-- **Bayes' rule**: the conditional probability of the message, given the received signs, is the
Gibbs distribution of the random-bond model at `β = K`. -/
theorem posterior_eq_canonical (K : ℝ) (J : B → ℤˣ) (σ : V → ℤˣ) :
    (1 / 2 ^ Fintype.card V) * channelProb supp K σ J
        / ∑ τ : V → ℤˣ, (1 / 2 ^ Fintype.card V) * channelProb supp K τ J
      = canonical (bondEnergy supp J) K σ := by
  have h2 : (2 * cosh K) ^ Fintype.card B ≠ 0 :=
    pow_ne_zero _ (mul_pos two_pos (cosh_pos K)).ne'
  have hZ := (partitionFunction_pos (bondEnergy supp J) K).ne'
  simp only [← mul_sum, channelProb_eq, ← sum_div]
  rw [canonical, ← partitionFunction]
  field_simp

/-- The probability of error in terms of the thermal means: the marginal distribution of the
received signs is `Z(K, J) / (2^|V| (2 cosh K)^|B|)`. -/
theorem errorProb_eq [DecidableEq B] (K : ℝ) (A : Finset V) (s : (B → ℤˣ) → ℤˣ) :
    errorProb supp K A s
      = (1 - ∑ J, partitionFunction (bondEnergy supp J) K
          / (2 ^ Fintype.card V * (2 * cosh K) ^ Fintype.card B)
          * (signValue (s J) * thermalMean supp K J (fun σ => signValue (setChar A σ)))) / 2 := by
  have h2 : (2 * cosh K) ^ Fintype.card B ≠ 0 :=
    pow_ne_zero _ (mul_pos two_pos (cosh_pos K)).ne'
  have h2v : (2 : ℝ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ two_ne_zero
  have hind : ∀ u v : ℤˣ, (if u = v then (0 : ℝ) else 1)
      = (1 - signValue u * signValue v) / 2 := by
    intro u v
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      norm_num [signValue_neg_one, show (1 : ℤˣ) ≠ -1 by decide,
        show (-1 : ℤˣ) ≠ 1 by decide]
  -- the total probability is one
  have htot : ∑ σ : V → ℤˣ, ∑ J, (1 / 2 ^ Fintype.card V) * channelProb supp K σ J = 1 := by
    simp only [← mul_sum, sum_channelProb, mul_one, sum_const, card_univ, nsmul_eq_mul]
    simp
  have hJ : ∀ J, ∑ σ : V → ℤˣ, (1 / 2 ^ Fintype.card V) * channelProb supp K σ J
        * signValue (setChar A σ)
      = partitionFunction (bondEnergy supp J) K
          / (2 ^ Fintype.card V * (2 * cosh K) ^ Fintype.card B)
          * thermalMean supp K J (fun σ => signValue (setChar A σ)) := by
    intro J
    have hZ := (partitionFunction_pos (bondEnergy supp J) K).ne'
    rw [thermalMean_eq_sum_canonical, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [channelProb_eq, canonical]
    field_simp
  have e : errorProb supp K A s
      = (∑ σ : V → ℤˣ, ∑ J, (1 / 2 ^ Fintype.card V) * channelProb supp K σ J
          - ∑ J, signValue (s J) * ∑ σ : V → ℤˣ, (1 / 2 ^ Fintype.card V)
              * channelProb supp K σ J * signValue (setChar A σ)) / 2 := by
    simp only [errorProb, mul_sum]
    rw [sum_comm (f := fun J σ => signValue (s J) * _), ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun J _ => ?_
    rw [hind]
    ring
  rw [e, htot]
  simp only [hJ]
  congr 2
  exact sum_congr rfl fun J _ => by ring

private theorem signValue_signDecoder_mul (K : ℝ) (A : Finset V) (J : B → ℤˣ) :
    signValue (signDecoder supp K A J)
        * thermalMean supp K J (fun σ => signValue (setChar A σ))
      = |thermalMean supp K J (fun σ => signValue (setChar A σ))| := by
  unfold signDecoder
  split_ifs with h
  · rw [signValue_one, one_mul, abs_of_nonneg h]
  · rw [signValue_neg_one, neg_one_mul, abs_of_neg (not_le.1 h)]

/-- The probability of error of the sign of `⟨σ_A⟩_K` is `(1 - E|⟨σ_A⟩_K|) / 2`. -/
theorem errorProb_signDecoder [DecidableEq B] (K : ℝ) (A : Finset V) :
    errorProb supp K A (signDecoder supp K A)
      = (1 - disorderAverage K (fun J =>
          |thermalMean supp K J (fun σ => signValue (setChar A σ))|)) / 2 := by
  have hinv : ∀ ε J,
      |thermalMean supp K (gaugeCoupling supp ε J) (fun σ => signValue (setChar A σ))|
        = |thermalMean supp K J (fun σ => signValue (setChar A σ))| := fun ε J => by
    rw [thermalMean_gauge_setChar, abs_mul]
    rcases signValue_eq_or (setChar A ε) with h | h <;> simp [h]
  rw [errorProb_eq, disorderAverage_of_gauge_invariant K hinv]
  simp only [signValue_signDecoder_mul]

/-- **The best estimate of `σ_A` from the received signs is the sign of `⟨σ_A⟩_K`**, the thermal
mean on Nishimori's line. -/
theorem errorProb_signDecoder_le [DecidableEq B] (K : ℝ) (A : Finset V)
    (s : (B → ℤˣ) → ℤˣ) :
    errorProb supp K A (signDecoder supp K A) ≤ errorProb supp K A s := by
  rw [errorProb_eq, errorProb_eq]
  simp only [signValue_signDecoder_mul]
  refine div_le_div_of_nonneg_right (sub_le_sub_left (sum_le_sum fun J _ => ?_) 1) two_pos.le
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (partitionFunction_pos _ _).le
    (mul_nonneg (by positivity) (pow_nonneg (mul_pos two_pos (cosh_pos K)).le _)))
  rcases signValue_eq_or (s J) with h | h <;> rw [h]
  · rw [one_mul]
    exact le_abs_self _
  · rw [neg_one_mul]
    exact neg_le_abs _

end PhysicsMath.StatisticalMechanics.SpinGlasses
