module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.BinomialMoments

/-!
# Cooperative binding and Hill's slope

A molecule with `n` sites for a ligand of concentration (activity) `x`. The states with `i` sites
occupied have the total weight `c i x^i`, and `Z(x) = ∑ c i x^i` is the **binding polynomial**. The
**occupation** `Y = ⟨N⟩/n` is the mean fraction of occupied sites, and **Hill's slope** is
`d ln (Y/(1 - Y))/d ln x`.

## Physical assumptions
The molecule is in equilibrium with a ligand of fixed activity, so the number of bound ligands has
the probabilities `c i x^i/Z(x)`. The binding polynomial, that is the coefficients `c i ≥ 0`, is an
input that describes the system. In the model of Monod, Wyman and Changeux the molecule has two
states, in each of which the `n` sites are equal and independent; `L` is the ratio of their
weights without ligand and `c` the ratio of the affinities.

## Main definitions
- `bindingPolynomial`, `bindingProb`, `meanBound`, `boundVariance`, `occupation`
- `hillSlope c x`: the derivative of `ln (Y/(1 - Y))` with respect to `ln x`
- `mwcCoeff n L c`: the model of Monod, Wyman and Changeux

## Main results
- `hillSlope_eq`: **the slope is `Var(N)/(n Y (1 - Y))`**
- `hillSlope_le`, `hillSlope_eq_card_iff`: it is at most `n`, with equality exactly if only the
  empty and the full state occur
- `hillSlope_independent`: independent equal sites have slope `1`
- `bindingPolynomial_mwc`, `hillSlope_mwc`, `one_le_hillSlope_mwc`: in the model of Monod, Wyman
  and Changeux the slope is `1 + (n - 1) V/(Y (1 - Y))`, with the variance `V` of the occupation
  between the two states, so it is at least `1`

Not covered: sites that are distinguished, several kinds of ligand, the kinetics of binding.

## References
- J. Monod, J. Wyman, J.-P. Changeux, *On the nature of allosteric transitions: A plausible
  model*, J. Mol. Biol. **12**, 88 (1965), doi 10.1016/S0022-2836(65)80285-6
-/

@[expose] public section

open Real Finset

namespace PhysicsMath.StatisticalMechanics.EnzymeKinetics

open Mathematics

variable {n : ℕ} {c : Fin (n + 1) → ℝ} {x : ℝ}

/-- **The binding polynomial** `Z(x) = ∑ c i x^i`. -/
def bindingPolynomial (c : Fin (n + 1) → ℝ) (x : ℝ) : ℝ := ∑ i, c i * x ^ (i : ℕ)

/-- The probability `c i x^i/Z` that `i` sites are occupied. -/
noncomputable def bindingProb (c : Fin (n + 1) → ℝ) (x : ℝ) (i : Fin (n + 1)) : ℝ :=
  c i * x ^ (i : ℕ) / bindingPolynomial c x

/-- The mean number `⟨N⟩` of occupied sites. -/
noncomputable def meanBound (c : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), (i : ℝ) * bindingProb c x i

/-- The variance `Var(N)` of the number of occupied sites. -/
noncomputable def boundVariance (c : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), ((i : ℝ) - meanBound c x) ^ 2 * bindingProb c x i

/-- **The occupation** `Y = ⟨N⟩/n`, the mean fraction of occupied sites. -/
noncomputable def occupation (c : Fin (n + 1) → ℝ) (x : ℝ) : ℝ := meanBound c x / n

/-- **Hill's slope** `d ln (Y/(1 - Y))/d ln x`. -/
noncomputable def hillSlope (c : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  deriv (fun u => log (occupation c (exp u) / (1 - occupation c (exp u)))) (log x)

theorem bindingPolynomial_ne_zero_of_occupation_ne_zero (h : occupation c x ≠ 0) :
    bindingPolynomial c x ≠ 0 := fun hZ => h <| by
  simp [occupation, meanBound, bindingProb, hZ]

theorem sum_bindingProb (hZ : bindingPolynomial c x ≠ 0) : ∑ i, bindingProb c x i = 1 := by
  simp only [bindingProb]
  rw [← sum_div, ← bindingPolynomial, div_self hZ]

theorem bindingProb_nonneg (hc : ∀ i, 0 ≤ c i) (hx : 0 ≤ x) (i : Fin (n + 1)) :
    0 ≤ bindingProb c x i :=
  div_nonneg (mul_nonneg (hc i) (pow_nonneg hx _))
    (sum_nonneg fun j _ => mul_nonneg (hc j) (pow_nonneg hx _))

/-- `Var(N) = ⟨N²⟩ - ⟨N⟩²`. -/
theorem boundVariance_eq (hZ : bindingPolynomial c x ≠ 0) :
    boundVariance c x = ∑ i : Fin (n + 1), (i : ℝ) ^ 2 * bindingProb c x i - meanBound c x ^ 2 := by
  have h : ∀ i : Fin (n + 1), ((i : ℝ) - meanBound c x) ^ 2 * bindingProb c x i
      = (i : ℝ) ^ 2 * bindingProb c x i - 2 * meanBound c x * ((i : ℝ) * bindingProb c x i)
        + meanBound c x ^ 2 * bindingProb c x i := fun i => by ring
  rw [boundVariance, sum_congr rfl fun i _ => h i, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, sum_bindingProb hZ, ← meanBound]
  ring

private theorem hasDerivAt_moment (c : Fin (n + 1) → ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (fun u => ∑ i : Fin (n + 1), (i : ℝ) ^ k * (c i * exp u ^ (i : ℕ)))
      (∑ i : Fin (n + 1), (i : ℝ) ^ (k + 1) * (c i * exp u ^ (i : ℕ))) u := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine ((((hasDerivAt_exp u).fun_pow i).const_mul (c i)).const_mul _).congr_deriv ?_
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · have e : exp u ^ ((i : ℕ) - 1) * exp u = exp u ^ (i : ℕ) := pow_sub_one_mul h.ne' _
    rw [← e]
    ring

/-- The derivative of `⟨N⟩` with respect to `ln x` is `Var(N)`. -/
theorem hasDerivAt_meanBound {u : ℝ} (hZ : bindingPolynomial c (exp u) ≠ 0) :
    HasDerivAt (fun u => meanBound c (exp u)) (boundVariance c (exp u)) u := by
  have hfun : (fun u => meanBound c (exp u))
      = fun u => (∑ i : Fin (n + 1), (i : ℝ) ^ 1 * (c i * exp u ^ (i : ℕ)))
        / ∑ i : Fin (n + 1), (i : ℝ) ^ 0 * (c i * exp u ^ (i : ℕ)) := by
    funext v
    simp only [meanBound, bindingProb, bindingPolynomial, pow_one, pow_zero, one_mul,
      mul_div_assoc', sum_div]
  have h0 : ∑ i : Fin (n + 1), (i : ℝ) ^ 0 * (c i * exp u ^ (i : ℕ))
      = bindingPolynomial c (exp u) := by
    simp only [pow_zero, one_mul, bindingPolynomial]
  have h := (hasDerivAt_moment c 1 u).fun_div (hasDerivAt_moment c 0 u) (h0 ▸ hZ)
  rw [hfun]
  refine h.congr_deriv ?_
  have hm : ∀ k : ℕ, ∑ i : Fin (n + 1), (i : ℝ) ^ k * (c i * exp u ^ (i : ℕ))
      = bindingPolynomial c (exp u) * ∑ i : Fin (n + 1), (i : ℝ) ^ k * bindingProb c (exp u) i :=
    fun k => by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold bindingProb
      field_simp
  rw [boundVariance_eq hZ, hm (1 + 1), hm (0 + 1), h0]
  simp only [meanBound, pow_one, one_add_one_eq_two, zero_add]
  field_simp

/-- **Hill's slope** is the derivative of `ln (Y/(1 - Y))` with respect to `ln x`, and equals
`Var(N)/(n Y (1 - Y))`. -/
theorem hasDerivAt_logit_occupation (hx : 0 < x) (h0 : 0 < occupation c x)
    (h1 : occupation c x < 1) :
    HasDerivAt (fun u => log (occupation c (exp u) / (1 - occupation c (exp u))))
      (boundVariance c x / (n * occupation c x * (1 - occupation c x))) (log x) := by
  have hZ := bindingPolynomial_ne_zero_of_occupation_ne_zero h0.ne'
  have hY : HasDerivAt (fun u => occupation c (exp u)) (boundVariance c x / n) (log x) := by
    have h := hasDerivAt_meanBound (c := c) (u := log x) (by rwa [exp_log hx])
    rw [exp_log hx] at h
    exact h.div_const _
  have hv : occupation c (exp (log x)) = occupation c x := by rw [exp_log hx]
  have h2 : 1 - occupation c x ≠ 0 := (sub_pos.2 h1).ne'
  have hq := hY.fun_div (hY.const_sub 1) (by rwa [hv])
  refine (hq.log ?_).congr_deriv ?_
  · rw [hv]
    exact div_ne_zero h0.ne' h2
  have hn : (n : ℝ) ≠ 0 := fun h => h0.ne' (by rw [occupation, h, div_zero])
  have h3 := h0.ne'
  rw [hv]
  field_simp
  ring

theorem hillSlope_eq (hx : 0 < x) (h0 : 0 < occupation c x) (h1 : occupation c x < 1) :
    hillSlope c x = boundVariance c x / (n * occupation c x * (1 - occupation c x)) :=
  (hasDerivAt_logit_occupation hx h0 h1).deriv

/-- `Var(N) = ⟨N⟩ (n - ⟨N⟩) - ⟨N (n - N)⟩`. -/
private theorem boundVariance_eq_sub (hZ : bindingPolynomial c x ≠ 0) :
    boundVariance c x = meanBound c x * (n - meanBound c x)
      - ∑ i : Fin (n + 1), (i : ℝ) * (n - i) * bindingProb c x i := by
  have h : ∑ i : Fin (n + 1), (i : ℝ) * (n - i) * bindingProb c x i
      = n * meanBound c x - ∑ i : Fin (n + 1), (i : ℝ) ^ 2 * bindingProb c x i := by
    rw [meanBound, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [boundVariance_eq hZ, h]
  ring

private theorem occupation_mul (h0 : 0 < occupation c x) :
    meanBound c x = n * occupation c x := by
  have hn : (n : ℝ) ≠ 0 := fun h => h0.ne' (by rw [occupation, h, div_zero])
  rw [occupation]
  field_simp

private theorem hillSlope_eq_sub (hx : 0 < x) (h0 : 0 < occupation c x)
    (h1 : occupation c x < 1) :
    hillSlope c x = n - (∑ i : Fin (n + 1), (i : ℝ) * (n - i) * bindingProb c x i)
      / (n * occupation c x * (1 - occupation c x)) := by
  have hn : (n : ℝ) ≠ 0 := fun h => h0.ne' (by rw [occupation, h, div_zero])
  have h2 : 1 - occupation c x ≠ 0 := (sub_pos.2 h1).ne'
  have h3 := h0.ne'
  rw [hillSlope_eq hx h0 h1,
    boundVariance_eq_sub (bindingPolynomial_ne_zero_of_occupation_ne_zero h3), occupation_mul h0]
  field_simp

private theorem defect_term_nonneg (hc : ∀ i, 0 ≤ c i) (hx : 0 ≤ x) (i : Fin (n + 1)) :
    0 ≤ (i : ℝ) * (n - i) * bindingProb c x i :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast i.is_le)))
    (bindingProb_nonneg hc hx i)

private theorem scale_pos (h0 : 0 < occupation c x) (h1 : occupation c x < 1) :
    0 < n * occupation c x * (1 - occupation c x) := by
  have hn : (n : ℝ) ≠ 0 := fun h => h0.ne' (by rw [occupation, h, div_zero])
  exact mul_pos (mul_pos (lt_of_le_of_ne (Nat.cast_nonneg n) hn.symm) h0) (sub_pos.2 h1)

/-- **Hill's slope is at most the number of sites.** -/
theorem hillSlope_le (hc : ∀ i, 0 ≤ c i) (hx : 0 < x) (h0 : 0 < occupation c x)
    (h1 : occupation c x < 1) : hillSlope c x ≤ n := by
  rw [hillSlope_eq_sub hx h0 h1]
  exact sub_le_self _ (div_nonneg (sum_nonneg fun i _ => defect_term_nonneg hc hx.le i)
    (scale_pos h0 h1).le)

/-- **The slope reaches the number of sites exactly if there are no partly occupied states.** -/
theorem hillSlope_eq_card_iff (hc : ∀ i, 0 ≤ c i) (hx : 0 < x) (h0 : 0 < occupation c x)
    (h1 : occupation c x < 1) :
    hillSlope c x = n ↔ ∀ i : Fin (n + 1), (i : ℕ) ≠ 0 → (i : ℕ) ≠ n → c i = 0 := by
  have hZ := bindingPolynomial_ne_zero_of_occupation_ne_zero h0.ne'
  rw [hillSlope_eq_sub hx h0 h1, sub_eq_self, div_eq_zero_iff,
    or_iff_left (scale_pos h0 h1).ne',
    sum_eq_zero_iff_of_nonneg fun i _ => defect_term_nonneg hc hx.le i]
  refine ⟨fun h i hi0 hin => ?_, fun h i _ => ?_⟩
  · have hlt : (i : ℝ) < n := by exact_mod_cast lt_of_le_of_ne i.is_le hin
    have h2 := h i (mem_univ i)
    rw [mul_eq_zero, mul_eq_zero] at h2
    rcases h2 with (h2 | h2) | h2
    · exact absurd (Nat.cast_eq_zero.1 h2) hi0
    · exact absurd h2 (sub_pos.2 hlt).ne'
    · rw [bindingProb, div_eq_zero_iff, or_iff_left hZ, mul_eq_zero] at h2
      exact h2.resolve_right (pow_ne_zero _ hx.ne')
  · rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · simp [hi0]
    rcases eq_or_ne (i : ℕ) n with hin | hin
    · simp [hin]
    simp [bindingProb, h i hi0 hin]

/-! ### The model of Monod, Wyman and Changeux -/

/-- The coefficients `C(n, i) (1 + L c^i)` of the model of Monod, Wyman and Changeux. -/
def mwcCoeff (n : ℕ) (L c : ℝ) (i : Fin (n + 1)) : ℝ := n.choose i * (1 + L * c ^ (i : ℕ))

/-- The probability of the first of the two states. -/
noncomputable def mwcWeight (n : ℕ) (L c α : ℝ) : ℝ :=
  (1 + α) ^ n / ((1 + α) ^ n + L * (1 + c * α) ^ n)

/-- **The variance of the occupation between the two states**: `P (1 - P) (θ₁ - θ₂)²` with the
occupations `θ₁ = α/(1 + α)` and `θ₂ = c α/(1 + c α)` of a site in the two states. -/
noncomputable def mwcStateVariance (n : ℕ) (L c α : ℝ) : ℝ :=
  mwcWeight n L c α * (1 - mwcWeight n L c α) * (α / (1 + α) - c * α / (1 + c * α)) ^ 2

private theorem sum_mwc (f : ℕ → ℝ) (L c α : ℝ) :
    ∑ i : Fin (n + 1), f i * (mwcCoeff n L c i * α ^ (i : ℕ))
      = ∑ i : Fin (n + 1), f i * ((n.choose i : ℝ) * α ^ (i : ℕ))
        + L * ∑ i : Fin (n + 1), f i * ((n.choose i : ℝ) * (c * α) ^ (i : ℕ)) := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mwcCoeff, mul_pow]
  ring

/-- `Z = (1 + α)^n + L (1 + c α)^n`. -/
theorem bindingPolynomial_mwc (L c α : ℝ) :
    bindingPolynomial (mwcCoeff n L c) α = (1 + α) ^ n + L * (1 + c * α) ^ n := by
  have h := sum_mwc (n := n) (fun _ => 1) L c α
  simp only [one_mul] at h
  rw [bindingPolynomial, h, sum_choose_mul_pow, sum_choose_mul_pow]

variable {L q α : ℝ}

private theorem mwc_pos (hL : 0 ≤ L) (hq : 0 ≤ q) (hα : 0 < α) :
    0 < (1 + α) ^ n + L * (1 + q * α) ^ n := by
  have : 0 ≤ q * α := mul_nonneg hq hα.le
  positivity

/-- The mean number of occupied sites is `n` times the mean occupation of a site over the two
states. -/
theorem meanBound_mwc (hL : 0 ≤ L) (hq : 0 ≤ q) (hα : 0 < α) :
    meanBound (mwcCoeff n L q) α = n * (mwcWeight n L q α * (α / (1 + α))
      + (1 - mwcWeight n L q α) * (q * α / (1 + q * α))) := by
  have hZ := (mwc_pos (n := n) hL hq hα).ne'
  have h1 : 1 + α ≠ 0 := by positivity
  have h2 : 1 + q * α ≠ 0 := by
    have : 0 ≤ q * α := mul_nonneg hq hα.le
    positivity
  have h : meanBound (mwcCoeff n L q) α
      = (∑ i : Fin (n + 1), (i : ℝ) * (mwcCoeff n L q i * α ^ (i : ℕ)))
        / bindingPolynomial (mwcCoeff n L q) α := by
    simp only [meanBound, bindingProb, mul_div_assoc', sum_div]
  rw [h, sum_mwc (fun i => (i : ℝ)), sum_val_mul_choose_mul_pow n h1,
    sum_val_mul_choose_mul_pow n h2, bindingPolynomial_mwc, mwcWeight]
  field_simp
  ring

/-- **The variance of the number of occupied sites** is that within the states,
`n (Y (1 - Y) - V)`, plus that between them, `n² V`. -/
theorem boundVariance_mwc (hL : 0 ≤ L) (hq : 0 ≤ q) (hα : 0 < α) :
    boundVariance (mwcCoeff n L q) α
      = n * occupation (mwcCoeff n L q) α * (1 - occupation (mwcCoeff n L q) α)
        + n * (n - 1) * mwcStateVariance n L q α := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [boundVariance, meanBound]
  have hZ := (mwc_pos (n := n) hL hq hα).ne'
  have h1 : 1 + α ≠ 0 := by positivity
  have h2 : 1 + q * α ≠ 0 := by
    have : 0 ≤ q * α := mul_nonneg hq hα.le
    positivity
  have h : ∑ i : Fin (n + 1), (i : ℝ) ^ 2 * bindingProb (mwcCoeff n L q) α i
      = (∑ i : Fin (n + 1), (i : ℝ) ^ 2 * (mwcCoeff n L q i * α ^ (i : ℕ)))
        / bindingPolynomial (mwcCoeff n L q) α := by
    simp only [bindingProb, mul_div_assoc', sum_div]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [boundVariance_eq (by rwa [bindingPolynomial_mwc]), h, sum_mwc (fun i => (i : ℝ) ^ 2),
    sum_val_sq_mul_choose_mul_pow n h1, sum_val_sq_mul_choose_mul_pow n h2,
    bindingPolynomial_mwc, occupation, meanBound_mwc hL hq hα, mwcStateVariance, mwcWeight]
  field_simp
  ring

/-- **Hill's slope of the model of Monod, Wyman and Changeux** is
`1 + (n - 1) V/(Y (1 - Y))`. -/
theorem hillSlope_mwc (hL : 0 ≤ L) (hq : 0 ≤ q) (hα : 0 < α)
    (h0 : 0 < occupation (mwcCoeff n L q) α) (h1 : occupation (mwcCoeff n L q) α < 1) :
    hillSlope (mwcCoeff n L q) α = 1 + (n - 1) * mwcStateVariance n L q α
      / (occupation (mwcCoeff n L q) α * (1 - occupation (mwcCoeff n L q) α)) := by
  have hn : (n : ℝ) ≠ 0 := fun h => h0.ne' (by rw [occupation, h, div_zero])
  have h2 : 1 - occupation (mwcCoeff n L q) α ≠ 0 := (sub_pos.2 h1).ne'
  have h3 := h0.ne'
  rw [hillSlope_eq hα h0 h1, boundVariance_mwc hL hq hα]
  field_simp

/-- **The model of Monod, Wyman and Changeux is never negatively cooperative.** -/
theorem one_le_hillSlope_mwc (hL : 0 ≤ L) (hq : 0 ≤ q) (hα : 0 < α)
    (h0 : 0 < occupation (mwcCoeff n L q) α) (h1 : occupation (mwcCoeff n L q) α < 1) :
    1 ≤ hillSlope (mwcCoeff n L q) α := by
  have hn : (n : ℝ) ≠ 0 := fun h => h0.ne' (by rw [occupation, h, div_zero])
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 hn)
  have hZ := mwc_pos (n := n) hL hq hα
  have hP0 : 0 ≤ mwcWeight n L q α := div_nonneg (by positivity) hZ.le
  have hP1 : mwcWeight n L q α ≤ 1 := by
    rw [mwcWeight, div_le_one hZ]
    have : 0 ≤ q * α := mul_nonneg hq hα.le
    exact le_add_of_nonneg_right (by positivity)
  have hV : 0 ≤ mwcStateVariance n L q α :=
    mul_nonneg (mul_nonneg hP0 (sub_nonneg.2 hP1)) (sq_nonneg _)
  rw [hillSlope_mwc hL hq hα h0 h1]
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.2 hn1) hV)
    (mul_nonneg h0.le (sub_pos.2 h1).le))

/-! ### Independent equal sites -/

/-- With `L = 0` the model is that of `n` independent equal sites. -/
theorem occupation_independent (hn : n ≠ 0) (hα : 0 < α) :
    occupation (mwcCoeff n 0 0) α = α / (1 + α) := by
  have hZ : (1 + α) ^ n ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [occupation, meanBound_mwc le_rfl le_rfl hα, mwcWeight, zero_mul, add_zero, div_self hZ]
  field_simp
  ring

/-- **Independent equal sites have Hill's slope `1`**: here each site has the binding constant `1`,
that is `α` is the concentration in units of the dissociation constant. -/
theorem hillSlope_independent (hn : n ≠ 0) (hα : 0 < α) : hillSlope (mwcCoeff n 0 0) α = 1 := by
  have hY := occupation_independent hn hα
  have h0 : 0 < occupation (mwcCoeff n 0 0) α := by
    rw [hY]
    positivity
  have h1 : occupation (mwcCoeff n 0 0) α < 1 := by
    rw [hY, div_lt_one (by positivity)]
    linarith
  have hZ : (1 + α) ^ n ≠ 0 := by positivity
  have hV : mwcStateVariance n 0 0 α = 0 := by
    rw [mwcStateVariance, mwcWeight, zero_mul, add_zero, div_self hZ]
    ring
  rw [hillSlope_mwc le_rfl le_rfl hα h0 h1, hV, mul_zero, zero_div, add_zero]

end PhysicsMath.StatisticalMechanics.EnzymeKinetics
